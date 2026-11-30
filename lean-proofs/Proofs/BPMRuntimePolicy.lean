import Statements.BPMRuntimePolicy
import Proofs.BPMRuntimeSlack
import Mathlib.Data.Nat.ModEq

namespace RestlessMatchings.Planning.BPMRuntime

theorem word_compare {w : ℕ} (x y : Word w) :
    (x.atLeast y).1 = decide (y.value ≤ x.value) ∧ (x.atLeast y).2 ≤ 13*w+2 := by
  obtain ⟨sum, cost⟩ := Word.ripple_spec x y.invert true
  have inv := Word.invert_spec y
  have bound := word_bound (Word.ripple x y.invert true).1
  cases h : Word.ripple x y.invert true with
  | mk out p =>
    obtain ⟨carry,k⟩ := p
    simp only [h, Prod.fst, Prod.snd, Bool.toNat_true] at sum cost bound
    simp only [Word.atLeast,h,Prod.fst,Prod.snd]
    constructor
    · cases carry with
      | false =>
        simp only [Bool.toNat_false,Nat.mul_zero] at sum
        have hno : ¬y.value ≤ x.value := by omega
        simp [hno]
      | true =>
        simp only [Bool.toNat_true,Nat.mul_one] at sum
        have hy : y.value ≤ x.value := by omega
        simp [hy]
    · omega

private theorem least_spec {w : ℕ} {A : Type} (flag : A → Bool)
    (age : A → ℕ) (encoded : A → Word w) (h : ∀ t, (encoded t).value = age t)
    (xs : List A) :
    (leastWord ((xs.map flag).zip (xs.map encoded))).1.map Word.value =
      (scanThresholds age flag xs).1 ∧
    (leastWord ((xs.map flag).zip (xs.map encoded))).2 ≤ 1+xs.length*(14*w+5) := by
  induction xs with
  | nil => simp [leastWord,scanThresholds]
  | cons x xs ih =>
    cases hn : leastWord ((xs.map flag).zip (xs.map encoded)) with
    | mk best cost =>
      cases hq : scanThresholds age flag xs with
      | mk expected k =>
        simp only [hn,hq,Prod.fst,Prod.snd] at ih
        simp only [List.map_cons,List.zip_cons_cons,leastWord,hn,scanThresholds,hq,List.length_cons,
          Nat.add_mul,Nat.one_mul]
        rcases ih with ⟨rfl,cb⟩
        cases hf : flag x with
        | false => simp [hf]; omega
        | true =>
          cases best with
          | none => simp [hf,h]; omega
          | some y =>
            obtain ⟨cmp,cc⟩ := word_compare y (encoded x)
            by_cases take : (encoded x).value ≤ y.value
            · have htake : (y.atLeast (encoded x)).1 = true := by simp [cmp,take]
              simp [htake,h,min_eq_left (by simpa [h] using take : age x ≤ y.value)]
              linarith only [cc,cb]
            · have lo : y.value ≤ age x := by rw [← h]; omega
              have hskip : (y.atLeast (encoded x)).1 = false := by simp [cmp,take]
              simp [hskip,h,min_eq_right lo]
              linarith only [cc,cb]

theorem bitCostedThresholdPolicy : BitCostedThresholdPolicy := by
  intro s d b m c q v i hc hq hr hweight hv ht w z localV C Q R rows endpoints
    hz hl hC hQ hR hrows hend
  obtain ⟨flags,cost⟩ := bitCostedThresholdTests s d b m c q v i hc hq hr hweight hv ht
    z localV C Q R rows endpoints hz hl hC hQ hR hrows hend
  have hval (t : Fin d) : (endpoints t).age.num.value = m.age t := by
    have enc := (hend t).1.1
    have congr : Nat.ModEq (2^w) (m.age t) (endpoints t).age.num.value := by
      apply Nat.modEq_iff_dvd.mpr
      simpa [Fraction.ofNat] using enc
    have lt : b < w := by dsimp [w]; omega
    exact (congr.eq_of_lt_of_lt ((ht t).2.trans_lt (Nat.pow_lt_pow_right (by decide) lt))
      (word_bound _)).symm
  let flag := fun t => decide ((integerSlack m c q i (integerDrift m v i) t).numerator = 0)
  have least := least_spec flag m.age (fun t => (endpoints t).age.num) hval (List.finRange d)
  have sel := (integerThresholdRows s d b m c q v i hc hq hr hweight hv ht).2.2.2
  change scanThresholds m.age flag (List.finRange d) = _ at sel
  rw [sel] at least
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.length_ofFn] at least
  simp only [thresholdPolicy,flags,List.map_ofFn,Function.comp_def,List.length_ofFn]
  exact ⟨least.1, by linarith only [cost,least.2]⟩

#print axioms bitCostedThresholdPolicy

end RestlessMatchings.Planning.BPMRuntime
