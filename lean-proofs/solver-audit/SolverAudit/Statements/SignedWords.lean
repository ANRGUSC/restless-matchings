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

end RestlessMatchings.NativeSolver.Binary
