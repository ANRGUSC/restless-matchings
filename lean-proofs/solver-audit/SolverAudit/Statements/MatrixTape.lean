import SolverAudit.Statements.PolicyWords
import SolverAudit.Statements.SignedWords

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram

abbrev RawInput := ℕ × ℕ × List SignedPair
abbrev RawWordRequest := ℕ × ℕ × RawInput
def rawInputCode : RawInput → List Bool :=
  prodCode unaryCode (prodCode unaryCode (listCode signedPairCode))
def rawWordCode : RawWordRequest → List Bool :=
  prodCode unaryCode (prodCode unaryCode rawInputCode)
def normalizedInput (x : RawInput) : Input := (x.1,x.2.1,x.2.2.map normalizedValue)
def normalizedRequest (x : RawWordRequest) : WordRequest := (x.1,x.2.1,normalizedInput x.2.2)

/-- A complete matrix tape, with signed, possibly unreduced fractions,
    is normalized in order with all resulting cells serialized. -/
noncomputable def normalizeTape :
    P (listCode signedPairCode) (listCode ratCode) (List.map normalizedValue) :=
  Procedure.listMap (false,[],[]) 0 normalizeWords

noncomputable def prepareInput : P rawInputCode inputCode normalizedInput := by
  let m := Procedure.first unaryCode (prodCode unaryCode (listCode signedPairCode))
  let tail := Procedure.second unaryCode (prodCode unaryCode (listCode signedPairCode))
  let d := (Procedure.first unaryCode (listCode signedPairCode)).comp tail
  let tape := (Procedure.second unaryCode (listCode signedPairCode)).comp tail
  exact m.pair (d.pair (normalizeTape.comp tape))

noncomputable def prepareRequest : P rawWordCode wordRequestCode normalizedRequest := by
  let w := Procedure.first unaryCode (prodCode unaryCode rawInputCode)
  let tail := Procedure.second unaryCode (prodCode unaryCode rawInputCode)
  let i := (Procedure.first unaryCode rawInputCode).comp tail
  let lp := (Procedure.second unaryCode rawInputCode).comp tail
  exact w.pair (i.pair (prepareInput.comp lp))

noncomputable def rawSolver (g : Engine) : P rawInputCode solutionCode (g.result ∘ normalizedInput) :=
  g.machine.comp prepareInput
noncomputable def rawWordOracle (g : Engine) : P rawWordCode wordResultCode (asWords g ∘ normalizedRequest) :=
  (wordOracle g).comp prepareRequest

noncomputable def rawWordTicks (g : Engine) (x : RawWordRequest) := ((rawWordOracle g).runs x).choose
noncomputable def rawClock (g : Engine) := (rawSolver g).bound.comp (Polynomial.C 20*Polynomial.X)
noncomputable def rawWordClock (g : Engine) := (rawWordOracle g).bound.comp (Polynomial.C 20*Polynomial.X)

end RestlessMatchings.NativeSolver.Binary
