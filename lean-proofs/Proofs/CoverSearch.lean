import Statements.CoverSearch
import Proofs.CorrectedRedrawCover
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace RestlessMatchings.RedrawRegret

private theorem search_spec (test : ℕ → Bool) (q : ℕ)
    (decides : ∀ x : ℕ, 0 < x → (test x = true ↔ q ≤ x)) (k : ℕ) :
    ∀ lo, lo < q → q ≤ lo+2^k → binaryCoverSearch test k lo = (q,k) := by
  induction k with
  | zero =>
    intro lo hl hu
    simp only [pow_zero] at hu
    simp [binaryCoverSearch,show lo+1=q by omega]
  | succ k ih =>
    intro lo hl hu
    let mid := lo+2^k
    have mp : 0 < mid := by dsimp only [mid]; positivity
    have up : q ≤ mid+2^k := by
      simpa only [mid,pow_succ,Nat.mul_two,Nat.add_assoc] using hu
    change (let result := binaryCoverSearch test k (if test mid then lo else mid)
            (result.1,result.2+1)) = _
    by_cases h : test mid = true
    · rw [if_pos h,ih lo hl ((decides mid mp).mp h)]
    · rw [if_neg h,ih mid (Nat.lt_of_not_ge (fun ge => h ((decides mid mp).mpr ge))) up]

theorem coverSearchCorrect : CoverSearchCorrect := by
  intro n T hn
  let k := Nat.clog 2 (2*T)
  let b := Nat.clog 2 n
  let hi := 2^k
  let q := cubicCover n T
  have hk : coverLog T = k := by
    simpa [coverLog,k,Real.logb] using Real.natCeil_logb_natCast 2 (2*T)
  have qspec := cubicCover_spec n T hn
  have tbound : T ≤ hi := (show T ≤ 2*T by omega).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have kbound : k ≤ hi := Nat.le_of_lt (Nat.lt_two_pow_self)
  have target : T^2*k ≤ hi^3 := by
    calc
      _ ≤ hi^2*hi := Nat.mul_le_mul (Nat.pow_le_pow_left tbound 2) kbound
      _ = hi^3 := by ring
  have hip : 0 < hi := by dsimp only [hi]; positivity
  have qb : q ≤ hi := qspec.2 hi ⟨hip,by
    rw [hk]; exact target.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hn))⟩
  let test := fun mid : ℕ => decide (T^2*k ≤ n^2*mid^3)
  have decides (x : ℕ) (hx : 0 < x) : test x = true ↔ q ≤ x := by
    simp only [test,decide_eq_true_eq]
    constructor
    · intro h
      exact qspec.2 x ⟨hx,by simpa only [hk] using h⟩
    · intro h
      have hq := qspec.1.2
      rw [hk] at hq
      exact hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))
  have result : executableCover n T = (q,k) :=
    search_spec test q decides k 0 qspec.1.1 (by simpa only [Nat.zero_add] using qb)
  refine ⟨result,by simpa only [result] using qspec.1.1,
    by simpa only [result] using qb,?_,?_⟩
  · simpa only [hk,hi,← pow_mul,Nat.mul_comm k 3] using target
  · intro x hx
    have hb := Nat.le_pow_clog Nat.one_lt_two n
    have H := Nat.mul_le_mul (Nat.pow_le_pow_left hb 2) (Nat.pow_le_pow_left hx 3)
    simpa only [b,k,← pow_mul,Nat.mul_comm (Nat.clog 2 n) 2,
      Nat.mul_comm (Nat.clog 2 (2*T)) 3,pow_add] using H

#print axioms coverSearchCorrect

end RestlessMatchings.RedrawRegret
