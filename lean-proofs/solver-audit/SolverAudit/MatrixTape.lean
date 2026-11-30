import SolverAudit.PolicyWords
import SolverAudit.SignedWords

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

def fieldsFit (w : ℕ) (tape : List SignedPair) : Prop :=
  ∀ a ∈ tape, a.2.1.length ≤ w ∧ a.2.2.length ≤ w

private theorem matrixWidth (tape : List SignedPair) (w : ℕ) (h : fieldsFit w tape) :
    (listCode signedPairCode tape).length ≤ 1+tape.length*(8*w+16) := by
  induction tape with
  | nil => simp [listCode]
  | cons a xs ih =>
    have rest := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨hn,hd⟩ := h a List.mem_cons_self
    unfold signedPairCode at rest
    simp only [listCode_length_cons,List.length_cons,Nat.add_mul,Nat.one_mul,
      signedPairCode,prodCode,pairBits_length,id_eq,Procedure.boolCode,List.length_cons,List.length_nil]
    omega

def encodingSize (w i m d u : ℕ) (tape : List SignedPair) :=
  w+i+m+d+tape.length*(u+1)+1

theorem rawWidth (w i m d u : ℕ) (tape : List SignedPair) (fit : fieldsFit u tape) :
    (rawInputCode (m,d,tape)).length ≤ 20*encodingSize 0 0 m d u tape ∧
    (rawWordCode (w,i,m,d,tape)).length ≤ 20*encodingSize w i m d u tape := by
  have table := matrixWidth tape u fit
  have algebra : tape.length*(8*u+16) ≤ 16*(tape.length*(u+1)) := by nlinarith
  simp only [rawWordCode,rawInputCode,prodCode,pairBits_length,unaryCode,List.length_replicate,encodingSize]
  omega

noncomputable def rawTicks (g : Engine) (x : RawInput) := ((rawSolver g).runs x).choose
noncomputable def rawWordTicks (g : Engine) (x : RawWordRequest) := ((rawWordOracle g).runs x).choose
noncomputable def rawClock (g : Engine) := (rawSolver g).bound.comp (Polynomial.C 20*Polynomial.X)
noncomputable def rawWordClock (g : Engine) := (rawWordOracle g).bound.comp (Polynomial.C 20*Polynomial.X)

theorem rawTicks_spec (g : Engine) (m d u : ℕ) (xs : List SignedPair) (fit : fieldsFit u xs) :
    let x : RawInput := (m,d,xs)
    rawTicks g x ≤ (rawClock g).eval (encodingSize 0 0 m d u xs) ∧
    Runs (rawSolver g).program (singletonStore (rawSolver g).input (rawInputCode x))
      (singletonStore (rawSolver g).output (solutionCode (g.result (m,d,xs.map normalizedValue)))) (rawTicks g x) := by
  obtain ⟨clk,run⟩ := ((rawSolver g).runs (m,d,xs)).choose_spec
  refine ⟨clk.trans ?_,run⟩
  simpa [rawClock,Polynomial.eval_comp] using
    (Procedure.eval_nat_mono (p:=(rawSolver g).bound) (rawWidth 0 0 m d u xs fit).1)

theorem rawWordTicks_spec (g : Engine) (w i m d u : ℕ) (xs : List SignedPair) (fit : fieldsFit u xs) :
    let x : RawWordRequest := (w,i,m,d,xs)
    rawWordTicks g x ≤ (rawWordClock g).eval (encodingSize w i m d u xs) ∧
    Runs (rawWordOracle g).program (singletonStore (rawWordOracle g).input (rawWordCode x))
      (singletonStore (rawWordOracle g).output (wordResultCode (asWords g (w,i,m,d,xs.map normalizedValue))))
      (rawWordTicks g x) := by
  obtain ⟨clk,run⟩ := ((rawWordOracle g).runs (w,i,m,d,xs)).choose_spec
  refine ⟨clk.trans ?_,run⟩
  simpa [rawWordClock,Polynomial.eval_comp] using
    (Procedure.eval_nat_mono (p:=(rawWordOracle g).bound) (rawWidth w i m d u xs fit).2)

#print axioms rawWordTicks_spec
end RestlessMatchings.NativeSolver.Binary
