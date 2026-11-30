import SolverAudit.Statements.FitPhase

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

noncomputable def historyReadCost {m n q : ℕ} {s : Edge m n → ℕ} (g : Engine) (ρ p₀ : ℚ)
    (hist : Data (fun e => Fin (s e+1)) q) :=
  ∑ e, (fieldTicks (fieldRequest g ρ p₀ hist e none) +
    ∑ i : Fin (s e+1), fieldTicks (fieldRequest g ρ p₀ hist e (some i)))

end RestlessMatchings.NativeSolver.Binary.FitMachine
