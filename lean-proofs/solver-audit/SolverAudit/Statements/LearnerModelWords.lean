import Mathlib.Algebra.Polynomial.Eval.Defs
import SolverAudit.Statements.EngineBank
import Statements.RedrawRuntimeModelBits

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram OAI.Optimization.LinearProgramming.RAM
open Planning Planning.BPMRuntime RedrawFit RedrawRuntime Polynomial

noncomputable def loadScalar (w : ℕ) (q : ℚ) :=
  let copied := copySigned (decide (q.num<0)) (Word.ofNat w q.num.natAbs) (Word.ofNat w q.den)
  (copied.1,(signedRegisterProgram.runs (w,q)).choose+copied.2)

def modelSigned {B} (x : EncodedFraction (B+2)) : SignedPair × ℕ :=
  let w := B+2
  let p := signedParts (Word.ofNat w (2^(B+1))) x
  ((p.1.1,wordCells p.1.2.1,wordCells p.1.2.2),p.2+4*w+5)

noncomputable def normalizeField {B} (x : EncodedFraction (B+2)) : ℚ × ℕ :=
  let req := modelSigned x
  (normalizedValue req.1,req.2+(normalizeWords.runs req.1).choose)

/-- Produce the two canonical rational fields needed by the price LP,
including measured copies from the fitted rational coordinates and both
canonicalization programs. -/
noncomputable def modelEntry {s : ℕ} [NeZero s] {ρ p₀ : ℚ} (fit : Fit (Fin s) ρ p₀) (j : Fin s) (D b t : ℕ) :=
  let B := modelFieldWidth b D
  let w := B+2
  let theta := loadScalar w fit.persistence
  let weight := loadScalar w (fit.weights j)
  let f := modelFieldWords (encodeFraction w (.ofNat 1)) theta.1 weight.1 t
  let sw := normalizeField f.switch
  let mass := normalizeField f.weight
  (sw.1,mass.1,theta.2+weight.2+f.cost+sw.2+mass.2+4*w+4)

noncomputable def modelEntryPolynomial : Polynomial ℕ :=
  let h : Polynomial ℕ := X
  let w := (h+2)*h+h+4
  let prim := 2*w+1+w*(20*w+4)+13*w+2
  let load := signedRegisterProgram.bound.comp (2*w+8*h+4)+15*w+6
  let norm := 32*w+14+normalizeWords.bound.comp (8*w+12)
  2*load + (4+h*(2*prim+1)+10*prim)+2*norm+4*w+4

end RestlessMatchings.NativeSolver.Binary
