import SolverAudit.GraphWords
import SolverAudit.Statements.EngineBank

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram
open Planning.BPMRuntime

theorem bankTicks_spec (g : Engine) (w m d u : ℕ) (xs : List SignedPair) (fit : fieldsFit u xs) :
    let x := (w,0,m,d,xs)
    bankTicks g x ≤ (bankClock g).eval (encodingSize w 0 m d u xs) ∧
    Runs (finalBank g).program (singletonStore (finalBank g).input (rawWordCode x))
      (singletonStore (finalBank g).output (bankCode (bankOutput g x))) (bankTicks g x) := by
  obtain ⟨time,run⟩ := ((finalBank g).runs (w,0,m,d,xs)).choose_spec
  refine ⟨time.trans ?_,run⟩
  simpa [bankClock,Polynomial.eval_comp] using
    (Procedure.eval_nat_mono (p:=(finalBank g).bound) (rawWidth w 0 m d u xs fit).2)

theorem copiedRegister (w : ℕ) (q : ℚ) :
    let out := copySigned (decide (q.num<0)) (Word.ofNat w q.num.natAbs) (Word.ofNat w q.den)
    out.1 = encodeFraction w (Fraction.ofRat q) ∧ out.2 ≤ 15*w+6 := by
  obtain h := (Word.binaryArithmetic w (Word.zero w) (Word.ofNat w q.num.natAbs)).2.2.2.2.1
  by_cases neg : q.num<0 <;> simp [copySigned,encodeFraction,Word.ofInt,Fraction.ofRat,neg] <;> omega

theorem registerAt {w d : ℕ} (sol : Solution) (j : Fin d) :
    (signedBank (w,d,sol))[j.val]'(by simp [signedBank]) = signedRegister w (readTable 0 sol.1 j.val) := by
  simp [signedBank]

#print axioms bankTicks_spec
end RestlessMatchings.NativeSolver.Binary
