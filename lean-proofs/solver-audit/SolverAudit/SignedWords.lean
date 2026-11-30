import OAI.Computability.QuantumFactoring.BitStackRationals
import SolverAudit.Statements.SignedWords

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram

theorem normalizeWords_bound (a : SignedPair) (w : ℕ)
    (hn : a.2.1.length ≤ w) (hd : a.2.2.length ≤ w) :
    ∃ ticks, ticks ≤ normalizeWords.bound.eval (8*w+12) ∧
      Runs normalizeWords.program (singletonStore normalizeWords.input (signedPairCode a))
        (singletonStore normalizeWords.output (ratCode (normalizedValue a))) ticks := by
  obtain ⟨ticks,bound,trace⟩ := normalizeWords.runs a
  refine ⟨ticks,bound.trans (Procedure.eval_nat_mono (p:=normalizeWords.bound) ?_),trace⟩
  simp only [signedPairCode,prodCode,pairBits_length,Procedure.boolCode,List.length_cons,
    List.length_nil,id_eq]
  omega

#print axioms normalizeWords_bound
end RestlessMatchings.NativeSolver.Binary
