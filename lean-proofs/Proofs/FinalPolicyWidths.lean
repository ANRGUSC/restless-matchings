import Proofs.BPMRuntimeWordLP
import Proofs.BPMRuntimeMatrix
import Proofs.BPMRuntimeOutput
import Proofs.BPMRuntimeDeploy
import Proofs.PricingEnvelope

namespace RestlessMatchings.Planning.BPMRuntime
open Polynomial
open scoped BigOperators

theorem exactVertexFits {p : ℚ} {e h P : ℕ} (lo : 0 ≤ p) (hi : p ≤ e)
    (dim : e ≤ h) (den : p.den ≤ 2^P) : (Fraction.ofRat p).Fits (h+P) := by
  have num : p.num ≤ (e:ℤ)*p.den := by
    rw [←p.num_div_den,div_le_iff₀ (Nat.cast_pos.mpr p.den_pos)] at hi
    exact_mod_cast hi
  have signed := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr lo)
  have mag : p.num.natAbs ≤ e*p.den := by exact_mod_cast (signed ▸ num : (p.num.natAbs:ℤ) ≤ (e:ℤ)*p.den)
  refine ⟨p.den_pos,?_,den.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))⟩
  rw [pow_add]
  exact mag.trans (Nat.mul_le_mul (dim.trans (Nat.lt_two_pow_self.le)) den)

theorem exactEdgeFits {x y : ℚ} {e h P : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : x ≤ e) (ey : y ≤ e) (dim : e ≤ h) (dx : x.den ≤ 2^P) (dy : y.den ≤ 2^P) :
    (Fraction.ofRat (x+y)).Fits (2*(h+P)+1) := by
  have a := exactVertexFits hx ex dim dx
  have b := exactVertexFits hy ey dim dy
  have v := fraction_canonical_fits (a.add b)
  rw [Fraction.value_add a.1 b.1,Fraction.ofRat_value,Fraction.ofRat_value] at v
  convert v using 1 <;> ring

theorem sumOfRepresentedPrices {x y : ℚ} {k : ℕ} (a : (Fraction.ofRat x).Fits k)
    (b : (Fraction.ofRat y).Fits k) : (Fraction.ofRat (x+y)).Fits (2*k+1) := by
  have f := fraction_canonical_fits (a.add b)
  rw [Fraction.value_add a.1 b.1,Fraction.ofRat_value,Fraction.ofRat_value] at f
  rw [two_mul]
  exact f

theorem vertexUnitBound {n e : ℕ} (M : Fin n → Fin e → ℚ) (p : Fin n → ℚ)
    (F : Fin e → ℚ) (inc : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) (hi : ∀ j, F j ≤ 1)
    (bal : ∀ i, p i = ∑ j, M i j*F j) (i) : p i ≤ e := by
  rw [bal]
  calc _ ≤ ∑ _j : Fin e, (1:ℚ) := Finset.sum_le_sum fun j _ =>
         (mul_le_mul_of_nonneg_left (hi j) (inc i j).1).trans (by simpa using (inc i j).2)
       _ = _ := by simp

theorem rationalWidthOfFits {q : ℚ} {b : ℕ} (x : (Fraction.ofRat q).Fits b) :
    rationalWidth q ≤ 2*b := by
  have a := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr x.2.1
  have c := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr x.2.2
  change Nat.clog 2 q.num.natAbs ≤ b at a
  change Nat.clog 2 q.den ≤ b at c
  unfold rationalWidth
  omega

def edgeWidths (h b B : ℕ) := 2*b+(h+2)*(2*B)+(h+1)*(2*b)+
  (h+1)*((h+1)*(2*b))+(h+1)*(h*(2*b))+h*b

theorem outputWidthBound {s d h b B : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (c : ℚ) (x : Option (Fin (s+1)) → ℚ) (hs : s ≤ h) (hd : d ≤ h)
    (price : (Fraction.ofRat c).Fits b) (output : ∀ i, (Fraction.ofRat (x i)).Fits B)
    (reward : ∀ i, (Fraction.ofRat (m.reward i)).Fits b)
    (weight : ∀ i j, (Fraction.ofRat (m.weight i j)).Fits b)
    (factor : ∀ i t, (Fraction.ofRat (m.switch i t)).Fits b) (age : ∀ t, m.age t ≤ 2^b) :
    outputWidth m c x ≤ edgeWidths h b B := by
  have sum {I : Type} [Fintype I] (f : I → ℕ) {k} (bound : ∀ i, f i ≤ k) :
      ∑ i, f i ≤ Fintype.card I*k := by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  have xo := sum _ (fun i => rationalWidthOfFits (output i))
  have rr := sum _ (fun i => rationalWidthOfFits (reward i))
  have ww := sum _ (fun i => sum _ (fun j => rationalWidthOfFits (weight i j)))
  have ff := sum _ (fun i => sum _ (fun t => rationalWidthOfFits (factor i t)))
  have aa := sum _ (fun t => (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (age t))
  simp only [Fintype.card_option,Fintype.card_fin] at xo rr ww ff aa
  have known := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (rationalWidthOfFits price) xo) rr) ww) ff) aa
  apply known.trans
  have sc : s+1 ≤ h+1 := by omega
  have vc : s+1+1 ≤ h+2 := by omega
  unfold edgeWidths
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ vc) _)
    (Nat.mul_le_mul_right _ sc)) (Nat.mul_le_mul sc (Nat.mul_le_mul_right _ sc)))
    (Nat.mul_le_mul sc (Nat.mul_le_mul_right _ hd))) (Nat.mul_le_mul_right _ hd)

#print axioms exactEdgeFits
#print axioms outputWidthBound
end RestlessMatchings.Planning.BPMRuntime
