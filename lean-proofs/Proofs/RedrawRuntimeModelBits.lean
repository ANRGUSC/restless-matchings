import Statements.RedrawRuntimeModelBits
import Proofs.BPMRuntimeExtraction
import Proofs.BPMRuntimeMatrix

namespace RestlessMatchings.RedrawRuntime
open Planning BPMRuntime RedrawFit

theorem scalarFits (q : ℚ) : (Fraction.ofRat q).Fits (scalarDigits q) := by
  have digits (z : ℕ) : z ≤ 2^(z.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  exact ⟨q.den_pos,(digits q.num.natAbs).trans (Nat.pow_le_pow_right (by decide) (by dsimp [scalarDigits]; omega)),
    (digits q.den).trans (Nat.pow_le_pow_right (by decide) (by dsimp [scalarDigits]; omega))⟩

private theorem powers {w b : ℕ} {x : Fraction} {one theta : EncodedFraction w}
    (h : x.Fits b) (h1 : one.Encodes (.ofNat 1)) (hx : theta.Encodes x) (d : ℕ) :
    (wordPower one theta d).1.Encodes (rawPower x d) ∧
    (rawPower x d).value = x.value^d ∧ (rawPower x d).Fits (d*b) ∧
    (wordPower one theta d).2 ≤ 1+d*(2*wordPrimitiveBudget w+1) := by
  induction d with
  | zero => exact ⟨h1,by simp [rawPower,Fraction.ofNat_value],Fraction.ofNat_fits 1 _ (by simp),by simp [wordPower]⟩
  | succ d ih =>
    obtain ⟨e,c⟩ := product_spec ih.1 hx
    refine ⟨e,by simp [rawPower,Fraction.value_mul,ih.2.1,pow_succ],
      by simpa only [Nat.succ_mul,rawPower] using ih.2.2.1.mul h,?_⟩
    dsimp only [wordPower]
    rw [Nat.succ_mul]
    linarith only [c,ih.2.2.2]

private theorem inverse {x : Fraction} {b w : ℕ} {bits : EncodedFraction w}
    (hx : x.Fits b) (pos : 0 < x.value) (h : bits.Encodes x) :
    (rawInverse x).Fits b ∧ (rawInverse x).value = x.value⁻¹ ∧
    (⟨bits.den,bits.num⟩ : EncodedFraction w).Encodes (rawInverse x) := by
  have hp : (0:ℚ) < x.numerator := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hx.1)).mp pos
  have pn : 0 < x.numerator := by exact_mod_cast hp
  have abs : (x.numerator.natAbs:ℤ) = x.numerator := Int.natAbs_of_nonneg pn.le
  have absQ : (x.numerator.natAbs:ℚ) = (x.numerator:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) abs
  refine ⟨⟨Int.natAbs_pos.mpr pn.ne',by simpa only [rawInverse,Int.natAbs_natCast] using hx.2.2,
     hx.2.1⟩,?_,⟨h.2,?_⟩⟩
  · simp [rawInverse,Fraction.value,absQ,inv_div]
  · change (2^w:ℤ) ∣ (bits.num.value:ℤ) - (x.numerator.natAbs:ℤ)
    rw [abs]; exact h.1

private theorem widthPower {a b D : ℕ} (h : a ≤ D) : 0+a*b+1 ≤ modelFieldWidth b D := by
  have := Nat.mul_le_mul_right b h
  dsimp only [modelFieldWidth]; rw [Nat.add_mul D 2 b]; omega

private theorem widthWeight (b D : ℕ) : b+(0+b+1) ≤ modelFieldWidth b D := by
  dsimp only [modelFieldWidth]; rw [Nat.add_mul D 2 b]; omega

private theorem ageBound {a D : ℕ} (b : ℕ) (h : a ≤ D) : a ≤ 2^(modelFieldWidth b D) :=
  h.trans ((Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [modelFieldWidth]; omega)))

private theorem costBound {a D P c₁ c₂ c₃ c₄ : ℕ} (h : a ≤ D)
    (h₁ : c₁ ≤ 1+a*(2*P+1)) (h₂ : c₂ ≤ 4*P) (h₃ : c₃ ≤ 4*P) (h₄ : c₄ ≤ 2*P) :
    c₁+c₂+c₃+c₄+3 ≤ 4+D*(2*P+1)+10*P := by
  have := Nat.mul_le_mul_right (2*P+1) h
  omega

-- The verified word operations are opaque here so elaboration does not
-- expand the bit-level multipliers while matching the interface.
attribute [local irreducible] encodeFraction wordPower EncodedFraction.product EncodedFraction.combine

set_option maxHeartbeats 200000 in
theorem fittedModelEncoding : FittedModelEncoding := by
  intro s D b _ ρ p₀ fit hρ r i j d ht hw
  let B := modelFieldWidth b D
  let w := B+2
  let a := d.val+1
  let t := Fraction.ofRat fit.persistence
  let u := Fraction.ofRat (fit.weights j)
  let one := Fraction.ofNat 1
  have h1 : one.Fits 0 := Fraction.ofNat_fits 1 _ (by decide)
  have tf : t.Fits b := (scalarFits _).mono ht
  have uf : u.Fits b := (scalarFits _).mono hw
  have dw : b < w := by dsimp [w,B,modelFieldWidth]; rw [Nat.add_mul]; omega
  have hOne := encodeFraction_spec h1 (show 0 < w by dsimp [w]; omega)
  have ⟨ep,vp,hp,cp⟩ := powers tf hOne (encodeFraction_spec tf dw) a
  have ⟨es,cs⟩ := combine_spec true hOne ep
  have ⟨eg,cg⟩ := combine_spec true hOne (encodeFraction_spec tf dw)
  let gap := one.sub t
  have gf : gap.Fits (0+b+1) := h1.sub tf
  have val : gap.value = 1-fit.persistence := by
    simp [gap,Fraction.value_sub h1.1 tf.1,one,t,Fraction.ofNat_value,Fraction.ofRat_value]
  have pos : 0 < gap.value := by
    have upper := fit.regular.2.1.trans_lt (by exact_mod_cast hρ : (ρ:ℝ)<1)
    rw [val,sub_pos]; exact_mod_cast upper
  have ⟨hf,vf,ef⟩ := inverse gf pos eg
  have ⟨em,cm⟩ := product_spec (encodeFraction_spec uf dw) ef
  have ha : a ≤ D := by dsimp [a]; exact d.isLt
  have hfit : (rawSwitch t a).Fits B := (h1.sub hp).mono (widthPower ha)
  have mfit : (rawWeight t u).Fits B := (uf.mul hf).mono (widthWeight b D)
  have svalue : (rawSwitch t a).value = (fittedPriceInput fit r D).switch i d := by
    change (one.sub (rawPower t a)).value = 1-fit.persistence^a
    rw [Fraction.value_sub h1.1 hp.1,vp]
    simp only [one,t,Fraction.ofNat_value,Fraction.ofRat_value,Nat.cast_one]
  have mvalue : (rawWeight t u).value = (fittedPriceInput fit r D).weight i j := by
    change (u.mul (rawInverse gap)).value = _
    rw [Fraction.value_mul,vf,val]
    simp only [u,Fraction.ofRat_value,fittedPriceInput,div_eq_mul_inv]
  have swcanon := fraction_canonical_fits hfit
  have wtcanon := fraction_canonical_fits mfit
  rw [svalue] at swcanon
  rw [mvalue] at wtcanon
  dsimp only [modelFieldWords]
  exact ⟨es,em,svalue,mvalue,hfit,mfit,swcanon,wtcanon,ageBound b ha,costBound ha cp cs cg cm⟩

#print axioms fittedModelEncoding
end RestlessMatchings.RedrawRuntime
