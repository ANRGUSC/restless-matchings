import Statements.RedrawRuntime
import Proofs.RedrawCutoff
import Mathlib.Tactic.Linarith

namespace RestlessMatchings.RedrawRuntime

private theorem loop_hits {a b T D : ℕ} (hit : T*a^D ≤ b^D)
    (first : ∀ i, 0 < i → T*a^i ≤ b^i → D ≤ i) (r age fuel : ℕ)
    (ha : 0 < age) (finish : age+r = D) (hf : r < fuel) :
    cutoffLoop a b fuel (T*a^age) (b^age) = (r+1,r+1) := by
  induction r generalizing age fuel with
  | zero =>
    simp only [Nat.add_zero] at finish
    subst age
    cases fuel with
    | zero => omega
    | succ k => simp [cutoffLoop,hit]
  | succ r ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have miss : ¬ T*a^age ≤ b^age := fun h => by have := first age ha h; omega
      have next := ih (age+1) k (by omega) (by omega) (by omega)
      simp only [pow_succ,← Nat.mul_assoc] at next
      simp [cutoffLoop,miss,next]

private theorem test_iff {a b T d : ℕ} (hb : 0 < b) (ht : 0 < T) :
    ((a:ℝ)/b)^d ≤ 1/(T:ℝ) ↔ T*a^d ≤ b^d := by
  have hbr : 0 < (b:ℝ)^d := pow_pos (Nat.cast_pos.mpr hb) _
  rw [div_pow,div_le_div_iff₀ hbr (Nat.cast_pos.mpr ht)]
  simpa only [one_mul,mul_one,Nat.cast_mul,Nat.cast_pow,mul_comm] using
    (Nat.cast_le (α:=ℝ) (m:=T*a^d) (n:=b^d))

private theorem count_bound {S : Type} [Fintype S] [DecidableEq S] (x i : S)
    (q : ℕ) (ys : Estimation.Steps S q) :
    (∑ j, RedrawFit.count i j x q ys) ≤ q := by
  induction q generalizing x with
  | zero => simp [RedrawFit.count]
  | succ q ih =>
    rcases ys with ⟨y,ys⟩
    have h := ih y ys
    by_cases hi : x = i <;>
      simp [RedrawFit.count,hi,Finset.sum_add_distrib] <;> omega

theorem cutoffAndEmpiricalEncoding : CutoffAndEmpiricalEncoding := by
  constructor
  · intro a b T hab ht
    let ρ := (a:ℝ)/b
    have hb : 0 < b := by omega
    have hrb := (Nat.cast_pos (α:=ℝ)).mpr hb
    have hrab := (Nat.cast_lt (α:=ℝ)).mpr hab
    have hρ : ρ < 1 := (div_lt_one hrb).mpr hrab
    obtain ⟨D,hD,hit,first,analytic⟩ := redrawCutoff ρ T (div_nonneg (Nat.cast_nonneg _) hrb.le) hρ ht
    have gap : 1 ≤ (b:ℝ)-a := by
      have h : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      linarith
    have hfrac : (1-ρ)⁻¹ ≤ (b:ℝ) := by
      dsimp [ρ]; rw [one_sub_div (ne_of_gt hrb),inv_div]
      exact (div_le_iff₀ (by linarith : 0 < (b:ℝ)-a)).mpr (by nlinarith)
    have safe : D ≤ 1+b*T := by
      have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast ht)
      have htime := Real.log_le_self (Nat.cast_nonneg (α:=ℝ) T)
      have := analytic.trans (add_le_add_right (mul_le_mul hfrac htime hlog hrb.le) 1)
      exact_mod_cast this
    have val := loop_hits ((test_iff hb ht).mp hit)
      (fun i hi hx => first i hi ((test_iff hb ht).mpr hx)) (D-1) 1 (1+b*T) (by decide)
        (by omega) (by omega)
    have run : executableCutoff a b T = (D,D) := by
      simpa only [executableCutoff,pow_one,Nat.sub_add_cancel hD] using val
    simp only [run]
    refine ⟨hD,True.intro,hit,first,analytic,?_⟩
    intro d hd
    have powB : b^d ≤ 2^(D*Nat.clog 2 b) := by
      have bound := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two b) d
      rw [← pow_mul,Nat.mul_comm] at bound
      exact bound.trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right _ hd))
    refine ⟨?_,powB⟩
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two T)
      ((Nat.pow_le_pow_left (Nat.le_of_lt hab) d).trans powB)
  · intro S _ _ _ x q ys i j
    let n := ∑ k, RedrawFit.count i k x q ys
    by_cases hn : n=0
    · have hs : 0 < Fintype.card S := Fintype.card_pos
      refine ⟨1,Fintype.card S,hs,hs,le_max_right _ _,?_⟩
      change (if n=0 then _ else _) = _
      rw [if_pos hn]
      simp
    · refine ⟨RedrawFit.count i j x q ys,n,Nat.pos_of_ne_zero hn,
        Finset.single_le_sum (fun k _ => Nat.zero_le (RedrawFit.count i k x q ys))
          (Finset.mem_univ j),(count_bound x i q ys).trans (le_max_left _ _),?_⟩
      change (if n=0 then _ else _) = _
      simp only [if_neg hn,RedrawFit.empiricalMatrix]
      exact if_neg hn

#print axioms cutoffAndEmpiricalEncoding
end RestlessMatchings.RedrawRuntime
