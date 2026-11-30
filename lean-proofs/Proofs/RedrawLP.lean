import Statements.RedrawLP
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings.RedrawFit
open scoped BigOperators
variable {S : Type} [Fintype S] [DecidableEq S]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

@[simp] theorem eval_basis (i : Var S) (x : Var S → K) :
    evaluate (basis i) x = x i := by
  unfold evaluate
  rw [Finset.sum_eq_single i]
  · simp [basis]
  · intro j _ hj
    simp [basis,hj]
  · simp

@[simp] private theorem eval_neg (a : Var S → ℚ) (x : Var S → K) :
    evaluate (-a) x = -evaluate a x := by simp [evaluate]

@[simp] private theorem eval_add (a b : Var S → ℚ) (x : Var S → K) :
    evaluate (a+b) x = evaluate a x + evaluate b x := by
  simp [evaluate,add_mul,Finset.sum_add_distrib]

@[simp] private theorem eval_sub (a b : Var S → ℚ) (x : Var S → K) :
    evaluate (a-b) x = evaluate a x - evaluate b x := by
  simp [evaluate,sub_mul,Finset.sum_sub_distrib]

@[simp] private theorem eval_sum (a : S → Var S → ℚ) (x : Var S → K) :
    evaluate (∑ i, a i) x = ∑ i, evaluate (a i) x := by
  simp only [evaluate,Finset.sum_apply]
  calc
    _ = ∑ j, ∑ i, (a i j : K)*x j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      congr 1
      exact map_sum (Rat.castHom K) _ _
    _ = _ := Finset.sum_comm

@[simp] private theorem eval_cell (i j : S) (x : Var S → K) :
    evaluate (cell i j) x = entry (x theta) (fun k => x (weight k)) i j := by
  by_cases h : i=j
  · simp only [cell,entry,if_pos h,eval_add,eval_basis]
  · have zr : evaluate (0 : Var S → ℚ) x = 0 := by simp [evaluate]
    simp only [cell,entry,if_neg h,eval_add,eval_basis,zr]

/-- Coordinate form of the matrix inequalities, with no absolute values or maximization. -/
private theorem unpack (data : S → S → ℚ) (ρ p₀ : ℚ) (t b : K) (ω : S → K) (u : S → S → K) :
    Feasible data ρ p₀ (extend t ω b u) ↔ Regular ρ p₀ t ω ∧
      (∀ i j, |entry t ω i j - (data i j:K)| ≤ u i j) ∧ (∀ i, (∑ j, u i j) ≤ 2*b) := by
  constructor
  · intro f
    have c₀ := f (.inl 0)
    have c₁ := f (.inl 1)
    have c₂ := f (.inl 2)
    have c₃ := f (.inl 3)
    simp [row,extend,theta,weight] at c₀ c₁ c₂ c₃
    have w (j : S) := f (.inr (.inl (false,j)))
    have upper (i j : S) := f (.inr (.inr (1,i,j)))
    have lower (i j : S) := f (.inr (.inr (2,i,j)))
    refine ⟨⟨c₀,c₁,fun j => ?_,by linarith,fun i j => ?_⟩,fun i j => ?_,fun i => ?_⟩
    · simpa [row,weight,extend] using w j
    · simpa [row,theta,weight,extend] using f (.inr (.inr (0,i,j)))
    · specialize upper i j
      specialize lower i j
      simp [row,theta,weight,extend,error] at upper lower
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · have hi := f (.inr (.inl (true,i)))
      simp [row,error,radius,extend] at hi
      linarith
  · rintro ⟨⟨h₀,h₁,hw,hs,hp⟩,hu,hr⟩ idx
    rcases idx with k | (⟨tag,i⟩ | ⟨k,i,j⟩)
    · fin_cases k <;> simp [row,extend,theta,weight] <;> linarith
    · cases tag
      · simpa [row,weight,extend] using hw i
      · simp [row,error,radius,extend]
        linarith [hr i]
    · have h := abs_le.mp (hu i j)
      fin_cases k <;> simp [row,theta,weight,error,extend] <;> linarith [hp i j]

theorem slice [Nonempty S] (data : S → S → ℚ) (ρ p₀ : ℚ) (t : K) (ω : S → K) (b : K) :
    (Regular ρ p₀ t ω ∧ maxTV data t ω ≤ b) ↔ ∃ u, Feasible data ρ p₀ (extend t ω b u) := by
  constructor
  · rintro ⟨reg,ht⟩
    refine ⟨fun i j => |entry t ω i j-(data i j:K)|,
      (unpack _ _ _ _ _ _ _).mpr ⟨reg,fun _ _ => le_rfl,fun i => ?_⟩⟩
    have hi := (Finset.le_sup' (rowTV data t ω) (Finset.mem_univ i)).trans ht
    unfold rowTV at hi
    linarith
  · rintro ⟨u,hu⟩
    obtain ⟨reg,he,hr⟩ := (unpack _ _ _ _ _ _ _).mp hu
    refine ⟨reg,Finset.sup'_le _ _ (fun i _ => ?_)⟩
    have hsum := (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => he i j)).trans (hr i)
    unfold rowTV
    linarith

theorem coordinates (y : Var S → K) :
    extend (y theta) (fun j => y (weight j)) (y radius) (fun i j => y (error i j)) = y := by
  funext j
  rcases j with tag | (i | ⟨i,j⟩)
  · cases tag <;> rfl
  · rfl
  · rfl

/-- Recover regular redraw parameters from any optimal LP vector. Its radius
is exactly the TV objective, even when its deviation coordinates have slack. -/
theorem decodeOptimal [Nonempty S] (data : S → S → ℚ) (ρ p₀ : ℚ) (y : Var S → K)
    (opt : Optimal data ρ p₀ y) :
    let t := y theta
    let ω := fun j => y (weight j)
    Regular ρ p₀ t ω ∧ maxTV data t ω = y radius ∧
    ∀ t' ω', Regular ρ p₀ t' ω' → maxTV data t ω ≤ maxTV data t' ω' := by
  let t := y theta
  let ω := fun j => y (weight j)
  have bound := (slice data ρ p₀ t ω (y radius)).mpr
    ⟨fun i j => y (error i j), coordinates y ▸ opt.1⟩
  have minimal (t' : K) (ω' : S → K) (reg : Regular ρ p₀ t' ω') : y radius ≤ maxTV data t' ω' := by
    obtain ⟨u,hu⟩ := (slice data ρ p₀ t' ω' _).mp ⟨reg,le_rfl⟩
    exact opt.2 _ hu
  exact ⟨bound.1,le_antisymm bound.2 (minimal t ω bound.1),fun t' ω' h => bound.2.trans (minimal t' ω' h)⟩

theorem redrawLP : RedrawLP := by
  intro S _ _ _ K _ _ _ data ρ p₀ t ω
  refine ⟨slice data ρ p₀ t ω,?_,?_,?_⟩
  · constructor
    · rintro ⟨reg,best⟩
      obtain ⟨u,fu⟩ := (slice data ρ p₀ t ω _).mp ⟨reg,le_rfl⟩
      refine ⟨u,fu,fun y fy => ?_⟩
      have witness := (slice data ρ p₀ (y theta) (fun j => y (weight j)) (y radius)).mpr
        ⟨fun i j => y (error i j), coordinates y ▸ fy⟩
      exact (best _ _ witness.1).trans witness.2
    · rintro ⟨u,fu,minimal⟩
      refine ⟨((slice data ρ p₀ t ω _).mpr ⟨u,fu⟩).1,fun t' ω' reg => ?_⟩
      obtain ⟨w,fw⟩ := (slice data ρ p₀ t' ω' _).mp ⟨reg,le_rfl⟩
      exact minimal _ fw
  · simp [Var,Fintype.card_sum,Fintype.card_prod]
    ring
  · simp [Row,Fintype.card_sum,Fintype.card_prod]
    ring

#print axioms redrawLP

private theorem kernelEntry (t : ℝ) (π : S → ℝ) (i j : S) :
    redrawKernel t π i j = entry t (fun k => (1-t)*π k) i j := by
  by_cases h : i=j <;> simp [redrawKernel,entry,Matrix.one_apply,h]

theorem redrawParameterization : RedrawParameterization := by
  intro S _ _ _ data ρ p₀ hρ t ω
  have hρ' : (ρ:ℝ) < 1 := by exact_mod_cast hρ
  constructor
  · rintro ⟨ht,htρ,hw,hs,hp⟩
    have den : 0 < 1-t := sub_pos.mpr (htρ.trans_lt hρ')
    let π := fun j => ω j / (1-t)
    have factor (j : S) : ω j = (1-t)*π j := by dsimp [π]; field_simp
    have eqw : ω = fun j => (1-t)*π j := funext factor
    refine ⟨π,ht,htρ,fun j => div_nonneg (hw j) den.le,?_,factor,?_,?_⟩
    · dsimp [π]
      simp only [div_eq_mul_inv,← Finset.sum_mul,hs,mul_inv_cancel₀ den.ne']
    · intro i j
      simpa only [kernelEntry,← eqw] using hp i j
    · intro i
      simp [rowTV,finiteRowTV,kernelEntry,← eqw]
  · rintro ⟨π,ht,htρ,hπ,hπs,factor,hp,_⟩
    have eqw : ω = fun j => (1-t)*π j := funext factor
    refine ⟨ht,htρ,fun j => ?_,?_,fun i j => ?_⟩
    · rw [factor]
      exact mul_nonneg (sub_nonneg.mpr (htρ.trans hρ'.le)) (hπ j)
    · rw [eqw,← Finset.mul_sum,hπs,mul_one]
    · simpa only [kernelEntry,← eqw] using hp i j

#print axioms redrawParameterization

/-- Building the fitting LP introduces no large rational coefficients. The
matrix coefficients belong to five integers. A right-hand side is an input
number (possibly negated), zero, or a signed unit. -/
theorem coefficientEncoding (data : S → S → ℚ) (ρ p₀ : ℚ) (r : Row S) :
    (∀ j, (row data ρ p₀ r).1 j ∈ ({-2,-1,0,1,2} : Finset ℚ)) ∧
    ((row data ρ p₀ r).2 ∈ ({0,1,-1,ρ,-p₀} : Finset ℚ) ∨
      ∃ i j, (row data ρ p₀ r).2 = data i j ∨ (row data ρ p₀ r).2 = -(data i j)) := by
  have weights (v : Var S) : (∑ j, basis (weight j)) v =
      (match v with | .inr (.inl _) => (1:ℚ) | _ => 0) := by
    rcases v with t | (i | ⟨i,j⟩) <;> simp [Finset.sum_apply,basis,weight]
  have errors (i : S) (v : Var S) : (∑ j, basis (error i j)) v =
      (match v with | .inr (.inr (k,_)) => (if k=i then (1:ℚ) else 0) | _ => 0) := by
    rcases v with t | (k | ⟨k,l⟩)
    · simp [Finset.sum_apply,basis,error]
    · simp [Finset.sum_apply,basis,error]
    · by_cases hk : k=i <;> simp [Finset.sum_apply,basis,error,Prod.ext_iff,hk]
  constructor
  · intro v
    rcases r with k | (⟨tag,i⟩ | ⟨k,i,j⟩)
    · fin_cases k <;> rcases v with tag | (l | ⟨l,m⟩) <;>
        simp [row,weights,basis,theta] <;> split <;> norm_num
    · cases tag <;> rcases v with tag | (l | ⟨l,m⟩) <;>
        simp [row,errors,basis,radius,weight] <;> split <;> norm_num <;> tauto
    · fin_cases k <;> by_cases eq : i=j <;>
        rcases v with tag | (l | ⟨l,m⟩) <;> simp [row,cell,basis,weight,theta,error,eq] <;>
        repeat' split <;> norm_num <;> tauto
  · rcases r with k | (⟨tag,i⟩ | ⟨k,i,j⟩)
    · fin_cases k <;> simp [row]
    · cases tag <;> simp [row]
    · fin_cases k
      · simp [row]
      · right; exact ⟨i,j,Or.inl rfl⟩
      · right; exact ⟨i,j,Or.inr rfl⟩

#print axioms coefficientEncoding
end RestlessMatchings.RedrawFit
