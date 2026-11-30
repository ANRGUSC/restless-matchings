import SolverAudit.BinaryOutput
import SolverAudit.Applications

namespace RestlessMatchings.NativeSolver.Binary
open Matrix Polynomial OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming (lpInput readVector)
open OAI.Optimization.LinearProgramming.RAM (totalBits)
open RestlessMatchings.CostedLP

variable {I V : Type} [Fintype I] [Fintype V]

/-- On the actual row-major matrix, right-hand side and objective, the
    bit program halts with two serialized rational vectors. Its step
    count is bounded in terms of dimensions and rational input bits. -/
def bitReturns {f : Input → Solution} (machine : P inputCode solutionCode f) (bound : Polynomial ℕ)
    {m d : ℕ} (rows : I ≃ Fin m) (cols : V ≃ Fin d) (A : Matrix I V ℚ) (b : I → ℚ)
    (c : V → ℚ) (good : (V → ℚ) → Prop) : Prop :=
  let tape := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  let result := f (m,d,tape)
  let x := fun j => readTable 0 result.1 (cols j)
  let y := fun i => readTable 0 result.2 (rows i)
  ∃ ticks, ticks ≤ bound.eval (m+d+totalBits tape) ∧
    Runs machine.program (singletonStore machine.input (inputCode (m,d,tape)))
      (singletonStore machine.output (solutionCode result)) ticks ∧
    result.1.length=d ∧ result.2.length=m ∧ OptimalOutput A b c x y ∧ good x

noncomputable def bitBound {f : Input → Solution} (mach : P inputCode solutionCode f) :
    Polynomial ℕ := mach.bound.comp (C 12*(X+1))

theorem binaryRun {p : OAI.Optimization.LinearProgramming.RAM.Program} {C e B E m d : ℕ}
    (rows : I ≃ Fin m) (cols : V ≃ Fin d) (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ)
    (good : (V → ℚ) → Prop) (h : returns p C e B E rows cols A b c good) :
    let mach := solverProgram p C e B E
    bitReturns mach (bitBound mach) rows cols A b c good := by
  let tape := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  let mach := solverProgram p C e B E
  let raw : Input := (m,d,tape)
  let n := (inputCode raw).length
  obtain ⟨k,t,trace,time,width,_,halt,cert,goodx⟩ := h
  have fin := compute_correct trace time width halt
  change compute p C e B E raw = snapshot ((capacityPoly p C e).eval n) (t (Fin.last k)) at fin
  have hsize := inputWidths m d tape
  have cap : m+d ≤ (capacityPoly p C e).eval n := by
    rw [capacity_eval]
    have hn : m+d ≤ n := hsize.1
    omega
  have primal : (fun j => readTable 0 (solve p C e B E raw).1 (cols j)) =
      readVector (t (Fin.last k)) 0 d ∘ cols := by
    funext j
    change readTable 0 (readVectorList (compute p C e B E raw) 0 d) (cols j) = _
    rw [readVectorList_at,fin,snapData]
    · rfl
    · have := (cols j).isLt; omega
  have dual : (fun j => readTable 0 (solve p C e B E raw).2 (rows j)) =
      readVector (t (Fin.last k)) d m ∘ rows := by
    funext j
    change readTable 0 (readVectorList (compute p C e B E raw) d m) (rows j) = _
    rw [readVectorList_at,fin,snapData]
    · rfl
    · have := (rows j).isLt; omega
  obtain ⟨ticks,clock,run⟩ := mach.runs raw
  refine ⟨ticks,clock.trans ?_,run,?_,?_,?_,?_⟩
  · simpa [bitBound, Polynomial.eval_comp] using
      (Procedure.eval_nat_mono (p:=mach.bound) hsize.2.2)
  · simp [solve,readVectorList]
  · simp [solve,readVectorList]
  · exact primal.symm ▸ dual.symm ▸ cert
  · exact primal.symm ▸ goodx

/-- Canonical bit width of each actual returned primal coordinate. The
    bound uses only the input LP's rational data. -/
theorem binaryRunCoordinateWidth {p : OAI.Optimization.LinearProgramming.RAM.Program} {C e B E m d : ℕ}
    (rows : I ≃ Fin m) (cols : V ≃ Fin d) (A : Matrix I V ℚ) (b : I → ℚ) (c : V → ℚ)
    (good : (V → ℚ) → Prop) (h : returns p C e B E rows cols A b c good) :
    let tape := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
    ∀ j, OAI.Optimization.LinearProgramming.RAM.ratBits
      (readTable 0 (solve p C e B E (m,d,tape)).1 (cols j)) ≤
      OAI.Optimization.LinearProgramming.RAM.polyBound B E (totalBits tape) := by
  let tape := lpInput (A.submatrix rows.symm cols.symm) (b ∘ rows.symm) ++ List.ofFn (c ∘ cols.symm)
  let n := (inputCode (m,d,tape)).length
  obtain ⟨k,t,trace,time,width,_,halt,_,_⟩ := h
  have fin := compute_correct trace time width halt
  dsimp only
  intro j
  have hn : m+d≤n := (inputWidths m d tape).1
  have hj := (cols j).isLt
  change OAI.Optimization.LinearProgramming.RAM.ratBits
    (readTable 0 (readVectorList (compute p C e B E (m,d,tape)) 0 d) (cols j)) ≤ _
  rw [readVectorList_at,fin,snapData]
  · exact width _ _
  · change 0+(cols j).val < (capacityPoly p C e).eval n
    rw [capacity_eval]
    omega

/-- One fixed polynomial-time binary machine for both LP families.
    On every admitted instance it returns optimal primal and dual vectors. -/
def BinaryPricingAndFitting : Prop :=
  ∃ (f : Input → Solution) (machine : P inputCode solutionCode f) (bound : Polynomial ℕ),
    (∀ (S D : Type) [Fintype S] [Fintype D] [DecidableEq S]
      (m : Planning.LocalLP.Input S D) (c : ℚ), (∀ d, 1 ≤ m.age d) →
      (∀ i, m.reward i ≤ 1) → 0 ≤ c →
      ∀ (rows : Option (S × D) ≃ Fin (Fintype.card (Option (S × D))))
        (cols : Option S ≃ Fin (Fintype.card (Option S))),
      bitReturns machine bound rows cols (priceMatrix m c) (priceRhs m c) (minimize none)
        (fun x => Planning.LocalLP.LPFeasible m c (x none : ℝ) (fun j => (x (some j) : ℝ)) ∧
          ∀ w v, Planning.LocalLP.LPFeasible m c w v → (x none : ℝ) ≤ w)) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
      (data : S → S → ℚ) (ρ p₀ : ℚ),
      (∃ (t : ℝ) (w : S → ℝ), RedrawFit.Regular ρ p₀ t w) →
      ∀ (rows : RedrawFit.Row S ≃ Fin (Fintype.card (RedrawFit.Row S)))
        (cols : RedrawFit.Var S ≃ Fin (Fintype.card (RedrawFit.Var S))),
      bitReturns machine bound rows cols (fitMatrix data ρ p₀) (fitRhs data ρ p₀)
        (minimize RedrawFit.radius) (fun x => RedrawFit.Optimal data ρ p₀ (fun j => (x j : ℝ)))

theorem binaryApplications (h : PricingAndFittingRuns) : BinaryPricingAndFitting := by
  obtain ⟨p,C,e,B,E,price,fit⟩ := h
  let mach := solverProgram p C e B E
  refine ⟨_,mach,bitBound mach,?_,?_⟩
  · intro S D _ _ _ m c age reward charge rows cols
    exact binaryRun _ _ _ _ _ _ (price S D m c age reward charge rows cols)
  · intro S _ _ _ data ρ p₀ reg rows cols
    exact binaryRun _ _ _ _ _ _ (fit S data ρ p₀ reg rows cols)

#print axioms binaryApplications
end RestlessMatchings.NativeSolver.Binary
