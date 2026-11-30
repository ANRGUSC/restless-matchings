import Statements.BPMRuntimeBinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RestlessMatchings.Planning.BPMRuntime
namespace Word

theorem ripple_spec {w : ℕ} (x y : Word w) (cin : Bool) :
    (ripple x y cin).1.value + 2^w*(ripple x y cin).2.1.toNat =
      x.value + y.value + cin.toNat ∧ (ripple x y cin).2.2 = 10*w+1 := by
  induction x generalizing cin with
  | nil => cases y; simp [ripple, value]
  | @cons n a xs ih =>
    cases y with
    | cons b ys =>
      let c := (a && b) || ((xor a b) && cin)
      have carry : (xor (xor a b) cin).toNat + 2*c.toNat =
          a.toNat + b.toNat + cin.toNat := by cases a <;> cases b <;> cases cin <;> decide
      obtain ⟨sum, count⟩ := ih ys c
      cases hh : ripple xs ys c with
      | mk high p =>
        obtain ⟨endBit,cost⟩ := p
        simp only [hh, Prod.fst, Prod.snd] at sum count
        dsimp only [c] at hh
        simp only [ripple, hh, Prod.fst, Prod.snd, value, pow_succ]
        constructor
        · linarith only [sum,carry]
        · omega

theorem invert_spec {w : ℕ} (x : Word w) :
    x.invert.value + x.value + 1 = 2^w := by
  induction x with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [invert,value,Bool.not_true,Bool.not_false,
      Bool.toNat_true,Bool.toNat_false,pow_succ] <;> omega

theorem zero_value (w : ℕ) : (zero w).value = 0 := by
  induction w with | zero => rfl | succ k ih => simp [zero,value,ih]

private theorem ripple_div {w : ℕ} (x y : Word w) (cin : Bool) :
    (2^w : ℤ) ∣ ((ripple x y cin).1.value : ℤ) -
      ((x.value : ℤ)+y.value+cin.toNat) := by
  have h : ((ripple x y cin).1.value:ℤ) + 2^w*(ripple x y cin).2.1.toNat =
      (x.value:ℤ)+y.value+cin.toNat := by exact_mod_cast (ripple_spec x y cin).1
  exact ⟨-((ripple x y cin).2.1.toNat : ℤ), by linarith⟩

private theorem times_spec {v w : ℕ} (x : Word w) (y : Word v) :
    (2^w : ℤ) ∣ ((times x y).1.value : ℤ) - (x.value:ℤ)*y.value ∧
    (times x y).2 ≤ 2*w+1+v*(20*w+4) := by
  induction y with
  | nil => simp [times,value,zero_value]
  | @cons v b ys ih =>
    obtain ⟨⟨a,ha⟩,cost⟩ := ih
    cases hprev : times x ys with
    | mk acc prior =>
      simp only [hprev,Prod.fst,Prod.snd] at ha cost
      obtain ⟨c,hc⟩ := ripple_div acc acc false
      have cc := (ripple_spec acc acc false).2
      cases h₂ : ripple acc acc false with
      | mk twice p =>
        obtain ⟨out,k⟩ := p
        simp only [h₂,Prod.fst,Prod.snd,Bool.toNat_false,Nat.cast_zero,add_zero] at hc cc
        cases b with
        | false =>
          simp only [times,hprev,h₂,Bool.false_eq_true,↓reduceIte,Prod.fst,Prod.snd,value,
            Bool.toNat_false,zero_add,Nat.cast_mul,Nat.cast_ofNat,Nat.add_mul,Nat.one_mul]
          exact ⟨⟨2*a+c,by linarith only [hc,ha]⟩, by omega⟩
        | true =>
          obtain ⟨e,he⟩ := ripple_div twice x false
          have ce := (ripple_spec twice x false).2
          cases h₃ : ripple twice x false with
          | mk total p =>
            obtain ⟨carry,k'⟩ := p
            simp only [h₃,Prod.fst,Prod.snd,Bool.toNat_false,Nat.cast_zero,add_zero] at he ce
            simp only [times,hprev,h₂,h₃,↓reduceIte,Prod.fst,Prod.snd,value,
              Bool.toNat_true,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.add_mul,Nat.one_mul]
            exact ⟨⟨2*a+c+e,by linarith only [hc,ha,he]⟩, by omega⟩

private theorem zero_spec {w : ℕ} (x : Word w) :
    (x.isZero.1 = true ↔ x.value = 0) ∧ x.isZero.2 = 3*w+1 := by
  induction x with
  | nil => decide
  | cons b bs ih =>
    cases h : isZero bs with
    | mk val cost =>
      simp only [h,Prod.fst,Prod.snd] at ih
      cases b <;> simp [isZero,h,value,ih.1,ih.2,Nat.mul_add]

theorem binaryArithmetic : BinaryArithmetic := by
  intro w x y
  obtain ⟨sum, cs⟩ := ripple_spec x y false
  have hd := ripple_div x y false
  have hm := times_spec x y
  have hi : (y.invert.value:ℤ) + y.value + 1 = 2^w := by exact_mod_cast invert_spec y
  obtain ⟨z,hz⟩ := ripple_div x y.invert true
  have cd := (ripple_spec x y.invert true).2
  refine ⟨?_,?_,hm.1,?_,?_,hm.2,(zero_spec x).1,(zero_spec x).2⟩
  · simpa [plus] using hd
  · refine ⟨z+1, ?_⟩
    simp only [minus,Prod.fst,Bool.toNat_true,Nat.cast_one] at *
    linarith only [hz, hi]
  · simp [plus, cs]
  · simp [minus,cd]; omega

#print axioms binaryArithmetic

end Word
end RestlessMatchings.Planning.BPMRuntime
