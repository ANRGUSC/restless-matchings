import SolverAudit.FitPhase

namespace RestlessMatchings.NativeSolver.Binary.FitMachine
open OAI.ExactQuantumFactoring.BitStackProgram
open RedrawRuntime RedrawFit RedrawRegret MainRegret Polynomial

/-- The input flag selects the persistence register or a state weight.
    The two leading optimizer coordinates are persistence and radius. -/
abbrev FieldRequest := Bool × ℕ × Solution
def fieldRequestCode : FieldRequest → List Bool :=
  prodCode Procedure.boolCode (prodCode unaryCode solutionCode)
def fieldValue (r : FieldRequest) : ℚ := readTable 0 r.2.2.1 (if r.1 then 2+r.2.1 else 0)

noncomputable def fieldReader : P fieldRequestCode ratCode fieldValue := by
  let flag := Procedure.first Procedure.boolCode (prodCode unaryCode solutionCode)
  let payload := Procedure.second Procedure.boolCode (prodCode unaryCode solutionCode)
  let ix := (Procedure.first unaryCode solutionCode).comp payload
  let bank := (Procedure.first (listCode ratCode) (listCode ratCode)).comp
    ((Procedure.second unaryCode solutionCode).comp payload)
  let plus := Procedure.unaryAdd.comp ((Procedure.constant fieldRequestCode unaryCode 2).pair ix)
  let addr := chooseIf flag plus (Procedure.constant fieldRequestCode unaryCode 0)
  exact read 0 addr bank

noncomputable def fieldTicks (r : FieldRequest) := (fieldReader.runs r).choose
noncomputable def readPolynomial (g : Engine) : Polynomial ℕ :=
  fieldReader.bound.comp (2*X+sourceBudget+fitWork g+5)
noncomputable def allReadsPolynomial (g : Engine) : Polynomial ℕ := X*X*(1+X)*readPolynomial g

noncomputable def fieldRequest {m n q : ℕ} {s : Edge m n → ℕ} (g : Engine) (ρ p₀ : ℚ)
    (hist : Data (fun e => Fin (s e+1)) q) (e : Edge m n) (state : Option (Fin (s e+1))) : FieldRequest :=
  (state.isSome,state.elim 0 Fin.val,historyOutput g ρ p₀ hist e)

theorem indexedFitValue {n : ℕ} (result : Solution) (state : Option (Fin n)) :
    fieldValue (state.isSome,state.elim 0 Fin.val,result) =
      readTable 0 result.1 (fitCols n (state.elim theta weight)).val := by
  cases state with
  | none => rfl
  | some j =>
    simp only [fitColRank,Option.elim,weight,fieldValue,Option.isSome_some,if_true]

/-- Each lookup starts with the same serialized primal/dual output written by
    the fitting run, and returns the canonical rational consumed by loadScalar. -/
theorem readObservedFit (g : Engine) (m n S R T : ℕ) (hn : 0 < n)
    (ρ p₀ : ℚ) (s : Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S)
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :
    let x := learnerInputSize m n S R T ρ p₀
    ∀ e (state : Option (Fin (s e+1))), let r := fieldRequest g ρ p₀ hist e state
      fieldTicks r ≤ (readPolynomial g).eval x ∧
      Runs fieldReader.program (singletonStore fieldReader.input (fieldRequestCode r))
        (singletonStore fieldReader.output (ratCode (readTable 0 (historyOutput g ρ p₀ hist e).1
          (fitCols _ (state.elim theta weight)).val))) (fieldTicks r) := by
  intro x e state r
  let src := historyInput ρ p₀ hist e
  let machine := execute g
  let out := historyOutput g ρ p₀ hist e
  have dims : s e+1 ≤ x ∧ 1+Nat.clog 2 (2*T) ≤ x ∧ scalarDigits ρ ≤ x ∧ scalarDigits p₀ ≤ x := by
    have := hs e
    dsimp only [x,learnerInputSize]; omega
  obtain ⟨se,w,hr,hp⟩ := dims
  have source := observedSourceSize _ n T hn ρ p₀ (hist e).1 (hist e).2 x se w hr hp
  change (srcCode src).length ≤ sourceBudget.eval x at source
  have fit := (observedFitRun g _ n T hn ρ p₀ (hist e).1 (hist e).2 x se w hr hp).2.1
  change ticks g src ≤ (fitWork g).eval x at fit
  have run := (observedFitsForHistory g m n S R T hn ρ p₀ s hs hist).2 e
  have len := run.length_le machine.output
  change (singletonStore machine.output (solutionCode out) machine.output).length ≤ 
    (singletonStore machine.input (srcCode src) machine.output).length+ticks g src at len
  have written : (solutionCode out).length ≤ sourceBudget.eval x+(fitWork g).eval x := by
    by_cases h : machine.output=machine.input
    · simp only [singletonStore,Function.update_self,h] at len; omega
    · simp only [singletonStore,Function.update_self,Function.update_of_ne h,List.length_nil] at len; omega
  have idx : state.elim 0 Fin.val ≤ x := by cases state <;> simp [Option.elim] <;> omega
  have size : (fieldRequestCode r).length ≤ 2*x+sourceBudget.eval x+(fitWork g).eval x+5 := by
    change (fieldRequestCode (state.isSome,state.elim 0 Fin.val,out)).length ≤ _
    simp only [fieldRequestCode,prodCode,pairBits_length,Procedure.boolCode,unaryCode,
      List.length_cons,List.length_nil,List.length_replicate]
    omega
  obtain ⟨bound,trace⟩ := (fieldReader.runs r).choose_spec
  constructor
  · apply bound.trans
    simpa [readPolynomial,Polynomial.eval_comp] using Procedure.eval_nat_mono (p:=fieldReader.bound) size
  · change Runs _ _ (singletonStore fieldReader.output (ratCode (fieldValue r))) (fieldTicks r) at trace
    simpa only [r,fieldRequest,indexedFitValue] using trace

noncomputable def historyReadCost {m n q : ℕ} {s : Edge m n → ℕ} (g : Engine) (ρ p₀ : ℚ)
    (hist : Data (fun e => Fin (s e+1)) q) :=
  ∑ e, (fieldTicks (fieldRequest g ρ p₀ hist e none) +
    ∑ i : Fin (s e+1), fieldTicks (fieldRequest g ρ p₀ hist e (some i)))

theorem historyReadCost_le (g : Engine) (m n S R T : ℕ) (hn : 0 < n)
    (ρ p₀ : ℚ) (s : Edge m n → ℕ) (hs : ∀ e, s e+1 ≤ S)
    (hist : Data (fun e => Fin (s e+1)) (executableCover n T).1) :
    historyReadCost g ρ p₀ hist ≤ (allReadsPolynomial g).eval (learnerInputSize m n S R T ρ p₀) := by
  let x := learnerInputSize m n S R T ρ p₀
  let F := (readPolynomial g).eval x
  have dims : m ≤ x ∧ n ≤ x ∧ S ≤ x := by dsimp only [x,learnerInputSize]; omega
  have cap (e z) : fieldTicks (fieldRequest g ρ p₀ hist e z) ≤ F :=
    (readObservedFit g m n S R T hn ρ p₀ s hs hist e z).1
  have each (e) : fieldTicks (fieldRequest g ρ p₀ hist e none)+
      (∑ i : Fin (s e+1), fieldTicks (fieldRequest g ρ p₀ hist e (some i))) ≤ (1+x)*F := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cap e (some i))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at t
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (cap e none) (t.trans (Nat.mul_le_mul_right F ((hs e).trans dims.2.2)))
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => each e)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at total
  simpa only [historyReadCost,allReadsPolynomial,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_add,Polynomial.eval_one,Nat.mul_assoc] using
    total.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul dims.1 dims.2.1))

#print axioms readObservedFit
#print axioms historyReadCost_le
end RestlessMatchings.NativeSolver.Binary.FitMachine
