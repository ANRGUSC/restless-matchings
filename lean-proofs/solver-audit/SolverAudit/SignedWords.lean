import OAI.Computability.QuantumFactoring.BitStackRationals

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram

abbrev SignedPair := Bool × List Bool × List Bool
def signedPairCode : SignedPair → List Bool :=
  prodCode Procedure.boolCode (prodCode id id)

def normalizedValue (a : SignedPair) : ℚ :=
  mkRat (intOfSign (a.1,binaryValue a.2.1)) (binaryValue a.2.2)

/-- Read the little-endian words exactly as stored (including high zeroes),
decode the sign, then divide out the gcd on the native bit-stack machine. -/
noncomputable def normalizeWords : Procedure signedPairCode ratCode normalizedValue := by
  let sign := Procedure.first Procedure.boolCode (prodCode id id)
  let cells := Procedure.second Procedure.boolCode (prodCode id id)
  let num := Procedure.normalize.comp ((Procedure.first id id).comp cells)
  let den := Procedure.normalize.comp ((Procedure.second id id).comp cells)
  exact Procedure.makeRat.comp ((Procedure.signedInt.comp (sign.pair num)).pair den)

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
