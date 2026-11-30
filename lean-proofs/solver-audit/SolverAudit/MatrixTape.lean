import SolverAudit.PolicyWords
import SolverAudit.SignedWords
import SolverAudit.Statements.MatrixTape

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram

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
