import SolverAudit.EngineBank
import Proofs.RedrawRuntimeModelBits
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace RestlessMatchings.NativeSolver.Binary
open OAI.ExactQuantumFactoring.BitStackProgram OAI.Optimization.LinearProgramming.RAM
open Planning Planning.BPMRuntime RedrawFit RedrawRuntime Polynomial

noncomputable def loadScalar (w : ℕ) (q : ℚ) :=
  let copied := copySigned (decide (q.num<0)) (Word.ofNat w q.num.natAbs) (Word.ofNat w q.den)
  (copied.1,(signedRegisterProgram.runs (w,q)).choose+copied.2)

theorem loadScalar_spec (w b : ℕ) (q : ℚ) (digits : scalarDigits q ≤ b) :
    (loadScalar w q).1 = encodeFraction w (Fraction.ofRat q) ∧
      (loadScalar w q).2 ≤ signedRegisterProgram.bound.eval (2*w+8*b+4)+15*w+6 := by
  obtain ⟨cp,cm⟩ := copiedRegister w q
  have run := (signedRegisterProgram.runs (w,q)).choose_spec.1
  have size := (rationalCode_length q).trans (Nat.mul_le_mul_left 4 digits)
  have clock := run.trans (Procedure.eval_nat_mono (p:=signedRegisterProgram.bound)
    (show (prodCode unaryCode ratCode (w,q)).length ≤ 2*w+8*b+4 by
      simp [prodCode,pairBits_length,unaryCode]; omega))
  change _ ≤ signedRegisterProgram.bound.eval (2*w+8*b+4) at clock
  exact ⟨cp,by dsimp only [loadScalar]; omega⟩

def modelSigned {B} (x : EncodedFraction (B+2)) : SignedPair × ℕ :=
  let w := B+2
  let p := signedParts (Word.ofNat w (2^(B+1))) x
  ((p.1.1,wordCells p.1.2.1,wordCells p.1.2.2),p.2+4*w+5)

noncomputable def normalizeField {B} (x : EncodedFraction (B+2)) : ℚ × ℕ :=
  let req := modelSigned x
  (normalizedValue req.1,req.2+(normalizeWords.runs req.1).choose)

theorem normalizeField_spec {B} (x : EncodedFraction (B+2)) (f : Fraction) (exactBits : x.Encodes f) (fits : f.Fits B) :
    (normalizeField x).1 = f.value ∧
      (normalizeField x).2 ≤ 32*(B+2)+14+normalizeWords.bound.eval (8*(B+2)+12) := by
  let w := B+2
  let sign := signedParts (Word.ofNat w (2^(B+1))) x
  obtain ⟨num,den,cost⟩ := signedParts_correct x f exactBits fits
  have nbits := wordCells_spec sign.1.2.1
  have dbits := wordCells_spec sign.1.2.2
  have identity : (normalizeField x).1=f.value := by
    change mkRat (intOfSign (sign.1.1,binaryValue (wordCells sign.1.2.1))) (binaryValue (wordCells sign.1.2.2))=_
    rw [nbits.1,dbits.1]
    change mkRat (signedInteger sign.1) sign.1.2.2.value=_
    rw [show signedInteger sign.1=f.numerator from num,show sign.1.2.2.value=f.denominator from den,Rat.mkRat_eq_div]
    rfl
  let req := (modelSigned x).1
  have clk := (normalizeWords.runs req).choose_spec.1
  have size : (signedPairCode req).length ≤ 8*w+12 := by
    simp only [signedPairCode,prodCode,pairBits_length,Procedure.boolCode,List.length_cons,List.length_nil,id_eq]
    have wl : req.2.1.length=w := nbits.2
    have dl : req.2.2.length=w := dbits.2
    rw [wl,dl]; omega
  have norm := clk.trans (Procedure.eval_nat_mono (p:=normalizeWords.bound) size)
  change _ ≤ normalizeWords.bound.eval (8*w+12) at norm
  change sign.2 ≤ 28*w+9 at cost
  exact ⟨identity,by change sign.2+4*w+5+(normalizeWords.runs req).choose ≤ 32*w+14+normalizeWords.bound.eval (8*w+12); omega⟩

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

theorem modelEntry_spec {s D b h : ℕ} [NeZero s] {ρ p₀ : ℚ} (f : Fit (Fin s) ρ p₀)
    (r : Fin s → ℚ) (i j : Fin s) (d : Fin D) (hρ : ρ < 1)
    (theta : scalarDigits f.persistence ≤ b) (weight : scalarDigits (f.weights j) ≤ b) (hb : b ≤ h) (hd : D ≤ h) :
    let out := modelEntry f j D b (d.val+1)
    out.1 = (fittedPriceInput f r D).switch i d ∧ out.2.1 = (fittedPriceInput f r D).weight i j ∧
      out.2.2 ≤ modelEntryPolynomial.eval h := by
  let B := modelFieldWidth b D
  let w := B+2
  let w' := (h+2)*h+h+4
  have size : w ≤ w' := by
    have prod := Nat.mul_le_mul (Nat.add_le_add_right hd 2) hb
    dsimp only [w,B,modelFieldWidth,w']; omega
  obtain ⟨tp,tc⟩ := loadScalar_spec w b f.persistence theta
  obtain ⟨wp,wc⟩ := loadScalar_spec w b (f.weights j) weight
  obtain ⟨sw,mass,sv,mv,sf,mf,_,_,_,cost⟩ := fittedModelEncoding s D b ρ p₀ f hρ r i j d theta weight
  obtain ⟨sl,sc⟩ := normalizeField_spec _ _ sw sf
  obtain ⟨ml,mc⟩ := normalizeField_spec _ _ mass mf
  dsimp only [modelEntry]
  rw [tp,wp]
  refine ⟨sl.trans sv,ml.trans mv,?_⟩
  let load := signedRegisterProgram.bound.eval (2*w+8*b+4)+15*w+6
  let norm := 32*w+14+normalizeWords.bound.eval (8*w+12)
  let prim := wordPrimitiveBudget w
  apply le_trans (b:=2*load+(4+D*(2*prim+1)+10*prim)+2*norm+4*w+4)
  · have v := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add tc wc) cost) sc) mc
    change _ ≤ load+load+(4+D*(2*prim+1)+10*prim)+norm+norm at v
    apply (Nat.add_le_add_right (Nat.add_le_add_right v (4*w)) 4).trans
    omega
  simp only [modelEntryPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_one]
  dsimp only [load,norm,prim,wordPrimitiveBudget]
  gcongr <;> first | apply Procedure.eval_nat_mono <;> gcongr | exact size | exact hd | exact hb

#print axioms modelEntry_spec
end RestlessMatchings.NativeSolver.Binary
