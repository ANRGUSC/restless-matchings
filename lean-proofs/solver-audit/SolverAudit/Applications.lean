import OAI.Optimization.LinearProgramming.Specification
import SolverAudit.Addresses
import Proofs.CostedLPBridge
import Proofs.RedrawLP

namespace RestlessMatchings.NativeSolver
open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM
open RestlessMatchings.CostedLP
open scoped BigOperators

variable {I V : Type} [Fintype I] [Fintype V]

def realFeasible (A : Matrix I V ℚ) (b : I → ℚ) (z : V → ℝ) : Prop :=
  ∀ i, (∑ j, (A i j : ℝ) * z j) ≤ (b i : ℝ)

def domain (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ) : Prop :=
  (∃ z, realFeasible A b z) ∧ ∃ u : ℝ, ∀ z, realFeasible A b z →
      (∑ j, (c j : ℝ) * z j) ≤ u

private theorem move_sum {d : ℕ} (cols : V ≃ Fin d) (a : V → ℚ) (z : Fin d → ℝ) :
    (∑ j, (a (cols.symm j) : ℝ) * z j) = ∑ j, (a j : ℝ) * z (cols j) := by
  rw [← cols.sum_comp (fun j => (a (cols.symm j) : ℝ) * z j)]
  simp

omit [Fintype I] in
private theorem domain_reindex {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d)
    {A : Matrix I V ℚ} {b : I → ℚ} {c : V → ℚ} (h : domain A b c) :
    domain (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) (c ∘ cols.symm) := by
  obtain ⟨⟨z,hz⟩,u,hu⟩ := h
  constructor
  · refine ⟨z ∘ cols.symm, fun i => ?_⟩
    simpa only [Matrix.submatrix_apply,Function.comp_apply,move_sum cols,
      Equiv.symm_apply_apply] using (show (∑ j, (A (rows.symm i) (cols.symm j) : ℝ) *
        (z ∘ cols.symm) j) ≤ b (rows.symm i) by
          rw [move_sum]; simpa using hz (rows.symm i))
  · refine ⟨u,fun z hz => ?_⟩
    rw [show (∑ j, ((c ∘ cols.symm) j : ℝ) * z j) = _ from move_sum cols c z]
    apply hu (z ∘ cols)
    intro i
    have hi := hz (rows i)
    simpa only [Matrix.submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply,move_sum cols]
      using hi

private theorem finiteRealOutput {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (c : Fin d → ℚ) (s : State ℚ) (valid : domain A b c) (result : OptimizationOutput A b c s) :
    s.output = some 1 ∧ OptimalOutput A b c (readVector s 0 d) (readVector s d m) := by
  let ar := A.map (Rat.cast : ℚ → ℝ)
  let br := fun i => (b i : ℝ)
  let cr := fun j => (c j : ℝ)
  rcases result with ⟨_,pos,null,neg,_⟩ | ⟨tag,feas,pos,dual,h₁,h₂,_⟩ | ⟨_,feas,ray,gain⟩
  · obtain ⟨z,hz⟩ := valid.1
    let y := readVector s 0 m
    let yr := fun i => (y i : ℝ)
    have hn : 0 ≤ yr := by
      intro i
      change 0 ≤ ((readVector s 0 m i : ℚ) : ℝ)
      exact_mod_cast (show 0 ≤ readVector s 0 m i from pos i)
    have hnull : ar.transpose *ᵥ yr = 0 := by
      funext j
      change (∑ i, (A i j : ℝ) * (y i : ℝ)) = 0
      rw [← cast_dot]
      exact_mod_cast (show (∑ i, A i j * y i) = 0 from congrFun null j)
    have h := feasible_excludes_farkas (A := ar) (b := br) hz hn hnull
    change 0 ≤ ∑ i, (b i : ℝ) * (y i : ℝ) at h
    rw [← cast_dot] at h
    have hq : 0 ≤ b ⬝ᵥ y := by exact_mod_cast h
    exact False.elim (neg.not_ge hq)
  · exact ⟨tag,feas,pos,dual,h₁.trans h₂.symm⟩
  · obtain ⟨u,hu⟩ := valid.2
    let x := readVector s 0 d
    let v := readVector s d d
    have xf : ar *ᵥ (fun j => (x j : ℝ)) ≤ br := by
      intro i
      change (∑ j, (A i j : ℝ) * (x j : ℝ)) ≤ (b i : ℝ)
      rw [← cast_dot]
      exact_mod_cast (show (∑ j, A i j * x j) ≤ b i from feas i)
    have vf : ar *ᵥ (fun j => (v j : ℝ)) ≤ 0 := by
      intro i
      change (∑ j, (A i j : ℝ) * (v j : ℝ)) ≤ 0
      rw [← cast_dot]
      exact_mod_cast (show (∑ j, A i j * v j) ≤ 0 from ray i)
    have vg : cr ⬝ᵥ (fun j => (v j : ℝ)) = 1 := by
      change (∑ j, (c j : ℝ) * (v j : ℝ)) = 1
      rw [← cast_dot]
      exact_mod_cast (show (∑ j, c j * v j) = 1 from gain)
    exact False.elim (finite_excludes_ray (A := ar) (b := br) (c := cr) hu xf vf vg)

/-- Exact input tape, run, complexity bounds and decoded registers for one
    call. The conversion from instruction counts to binary running time is
    a separate obligation. -/
def returns {m d : ℕ} (p : Program) (C e B E : ℕ) (rows : I ≃ Fin m) (cols : V ≃ Fin d)
    (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ) (good : (V → ℚ) → Prop) : Prop :=
  let input := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  ∃ (k : ℕ) (t : Fin (k+1) → State ℚ),
    Trace p (start [m,d] input) k t ∧ k ≤ polyBound C e (m+d) ∧
    (∀ i, scalarBound (polyBound B E (totalBits input)) (t i)) ∧
    (∀ i j, (t i).index j ≤ programAddressBound p + m + d + i.val) ∧
    (t (Fin.last k)).output = some 1 ∧
    OptimalOutput A b c (readVector (t (Fin.last k)) 0 d ∘ cols)
      (readVector (t (Fin.last k)) d m ∘ rows) ∧
    good (readVector (t (Fin.last k)) 0 d ∘ cols)

private theorem useRun {p : Program} {C e B E : ℕ}
    (solve : ∀ m d, 0 < m → 0 < d → ∀ (A : Matrix (Fin m) (Fin d) ℚ) b obj,
      let input := lpInput A b ++ List.ofFn obj
      ∃ (k : ℕ) (t : Fin (k+1) → State ℚ), Trace p (start [m,d] input) k t ∧
        k ≤ polyBound C e (m+d) ∧ (∀ i, scalarBound (polyBound B E (totalBits input)) (t i)) ∧
        OptimizationOutput A b obj (t (Fin.last k)))
    {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d) (hm : 0 < m) (hd : 0 < d)
    (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ) (valid : domain A b c)
    (good : (V → ℚ) → Prop) (decode : ∀ x y, OptimalOutput A b c x y → good x) :
    returns p C e B E rows cols A b c good := by
  obtain ⟨k,t,run,time,space,out⟩ := solve m d hm hd (A.submatrix rows.symm cols.symm)
    (b ∘ rows.symm) (c ∘ cols.symm)
  obtain ⟨tag,cert⟩ := finiteRealOutput _ _ _ _ (domain_reindex rows cols valid) out
  have full := cert.decode rows cols
  exact ⟨k,t,run,time,space,addressBound run,tag,full,decode _ _ full⟩

private theorem priceDomain {S D : Type} [Fintype S] [Fintype D] [DecidableEq S]
    (m : Planning.LocalLP.Input S D) (c : ℚ) (age : ∀ d, 1 ≤ m.age d)
    (reward : ∀ i, m.reward i ≤ 1) (charge : 0 ≤ c) :
    domain (priceMatrix m c) (priceRhs m c) (minimize none) := by
  constructor
  · let z : Option S → ℝ := fun j => j.elim 1 (fun _ => 0)
    refine ⟨z,fun i => ?_⟩
    cases i with
    | none => norm_num [priceMatrix,priceRhs,Planning.LocalLP.row,Fintype.sum_option,z]
    | some id =>
      rcases id with ⟨i,d⟩
      simp [priceMatrix,priceRhs,Planning.LocalLP.row,Fintype.sum_option,z]
      have ha : (1 : ℝ) ≤ m.age d := by exact_mod_cast age d
      have hr : (m.reward i : ℝ) ≤ 1 := by exact_mod_cast reward i
      have hc : 0 ≤ (c : ℝ) := by exact_mod_cast charge
      linarith
  · refine ⟨0,fun z hz => ?_⟩
    rw [minimize_value]
    simpa [priceMatrix,priceRhs,Planning.LocalLP.row,Fintype.sum_option] using hz none

private theorem fitDomain {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (data : S → S → ℚ) (ρ p₀ : ℚ)
    (regular : ∃ (t : ℝ) (w : S → ℝ), RedrawFit.Regular ρ p₀ t w) :
    domain (fitMatrix data ρ p₀) (fitRhs data ρ p₀) (minimize RedrawFit.radius) := by
  obtain ⟨t,w,hw⟩ := regular
  obtain ⟨u,hu⟩ := (RedrawFit.slice data ρ p₀ t w _).mp ⟨hw,le_rfl⟩
  refine ⟨⟨_,hu⟩,0,?_⟩
  intro z hz
  rw [minimize_value, neg_nonpos]
  have eqn := RedrawFit.coordinates z
  have h := (RedrawFit.slice data ρ p₀ (z RedrawFit.theta) (fun j => z (RedrawFit.weight j))
    (z RedrawFit.radius)).mpr ⟨fun i j => z (RedrawFit.error i j), eqn ▸ hz⟩
  let i : S := Classical.choice inferInstance
  have nonneg : 0 ≤ RedrawFit.rowTV data (z RedrawFit.theta) (fun j => z (RedrawFit.weight j)) i :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  exact nonneg.trans ((Finset.le_sup' _ (Finset.mem_univ i)).trans h.2)

/-- One fixed solver, selected before the data, runs on the paper's two
    concrete matrices. A real admissible redraw parameter suffices. -/
def PricingAndFittingRuns : Prop :=
  ∃ (p : Program) (C e B E : ℕ),
    (∀ (S D : Type) [Fintype S] [Fintype D] [DecidableEq S]
      (m : Planning.LocalLP.Input S D) (c : ℚ), (∀ d, 1 ≤ m.age d) →
      (∀ i, m.reward i ≤ 1) → 0 ≤ c →
      ∀ (rows : Option (S × D) ≃ Fin (Fintype.card (Option (S × D))))
        (cols : Option S ≃ Fin (Fintype.card (Option S))),
      returns p C e B E rows cols (priceMatrix m c) (priceRhs m c) (minimize none)
        (fun x => Planning.LocalLP.LPFeasible m c (x none : ℝ) (fun j => (x (some j) : ℝ)) ∧
          ∀ w v, Planning.LocalLP.LPFeasible m c w v → (x none : ℝ) ≤ w)) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
      (data : S → S → ℚ) (ρ p₀ : ℚ),
      (∃ (t : ℝ) (w : S → ℝ), RedrawFit.Regular ρ p₀ t w) →
      ∀ (rows : RedrawFit.Row S ≃ Fin (Fintype.card (RedrawFit.Row S)))
        (cols : RedrawFit.Var S ≃ Fin (Fintype.card (RedrawFit.Var S))),
      returns p C e B E rows cols (fitMatrix data ρ p₀) (fitRhs data ρ p₀)
        (minimize RedrawFit.radius) (fun x => RedrawFit.Optimal data ρ p₀ (fun j => (x j : ℝ)))

theorem applications (solver : StronglyPolynomialOptimization) : PricingAndFittingRuns := by
  rcases solver with ⟨p,C,e,B,E,solve⟩
  refine ⟨p,C,e,B,E,?_,?_⟩
  · intro S D _ _ _ m c age reward charge rows cols
    exact useRun solve rows cols Fintype.card_pos Fintype.card_pos _ _ _
      (priceDomain m c age reward charge) _ (fun _ _ => priceOutput m c)
  · intro S _ _ _ data ρ p₀ valid rows cols
    exact useRun solve rows cols Fintype.card_pos Fintype.card_pos _ _ _
      (fitDomain data ρ p₀ valid) _ (fun _ _ => fitOutput data ρ p₀)

#print axioms applications
end RestlessMatchings.NativeSolver
