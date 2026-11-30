import Statements.RedrawBits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RestlessMatchings.RedrawBits

private theorem mul {x y : ℚ} {n m : ℕ} (hx : Fits x n) (hy : Fits y m) :
    Fits (x*y) (n+m) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := hx
  obtain ⟨c,d,hd,hc,hd',rfl⟩ := hy
  refine ⟨a*c,b*d,Nat.mul_pos hb hd,?_,?_,?_⟩
  · simpa [pow_add] using Nat.mul_le_mul ha hc
  · simpa [pow_add] using Nat.mul_le_mul hb' hd'
  · push_cast; ring

private theorem complement {x : ℚ} {n : ℕ} (hx : Fits x n) (h : x≤1) : Fits (1-x) n := by
  obtain ⟨a,b,hb,_,hb',rfl⟩ := hx
  have bp : 0 < (b:ℚ) := Nat.cast_pos.mpr hb
  have h' := (div_le_iff₀ bp).mp h
  have ab : a≤b := by exact_mod_cast (show (a:ℚ) ≤ b by linarith)
  refine ⟨b-a,b,hb,(Nat.sub_le _ _).trans hb',hb',?_⟩
  rw [Nat.cast_sub ab,sub_div,div_self bp.ne']

private theorem power {x : ℚ} {t : ℕ} (h : Fits x t) (d : ℕ) : Fits (x^d) (t*d) := by
  induction d with
  | zero => simpa only [pow_zero,Nat.mul_zero] using (show Fits 1 0 from ⟨1,1,by decide,by decide,by decide,by norm_num⟩)
  | succ n ih => simpa only [pow_succ,Nat.mul_succ] using mul ih h

private theorem divide {x y : ℚ} {n m : ℕ} (hx : Fits x n) (hy : Fits y m) (pos : 0<y) :
    Fits (x/y) (n+m) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := hx
  obtain ⟨c,d,hd,hc,hd',rfl⟩ := hy
  have cp : 0 < c := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at pos
  refine ⟨a*d,b*c,Nat.mul_pos hb cp,?_,?_,?_⟩
  · simpa [pow_add] using Nat.mul_le_mul ha hd'
  · simpa [pow_add] using Nat.mul_le_mul hb' hc
  · push_cast; simp [div_eq_mul_inv]; ring

private theorem difference {x y : ℚ} {n m : ℕ} (hx : Fits x n) (hy : Fits y m) (ge : y≤x) :
    Fits (x-y) (n+m) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := hx
  obtain ⟨c,d,hd,hc,hd',rfl⟩ := hy
  have bp : 0 < (b:ℚ) := Nat.cast_pos.mpr hb
  have dp : 0 < (d:ℚ) := Nat.cast_pos.mpr hd
  have le : c*b ≤ a*d := by exact_mod_cast (div_le_div_iff₀ dp bp).mp ge
  refine ⟨a*d-c*b,b*d,Nat.mul_pos hb hd,?_,?_,?_⟩
  · exact (Nat.sub_le _ _).trans (by simpa [pow_add] using Nat.mul_le_mul ha hd')
  · simpa [pow_add] using Nat.mul_le_mul hb' hd'
  · rw [Nat.cast_sub le]; push_cast; field_simp

theorem localCoefficientBits : LocalCoefficientBits := by
  intro θ ω price r t w p b d ht h0 h1 hw hω hp hr
  have hπ := divide hw (complement ht h1.le) (sub_pos.mpr h1)
  have hπ1 : ω/(1-θ) ≤ 1 := (div_le_iff₀ (sub_pos.mpr h1)).mpr (by simpa using hω)
  have hf := complement (power ht d) (pow_le_one₀ h0 h1.le)
  refine ⟨hπ,hf,mul hf hπ,mul hf (complement hπ hπ1),?_⟩
  rcases le_total r price with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact difference hp hr h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    simpa only [Nat.add_comm b p] using difference hr hp h

#print axioms localCoefficientBits
end RestlessMatchings.RedrawBits
