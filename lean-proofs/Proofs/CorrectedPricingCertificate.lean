import Statements.CorrectedPricingCertificate
import Proofs.CorrectedPricingCell
import Proofs.CorrectedPricingEncoding
import Proofs.CorrectedPricingIteration

namespace RestlessMatchings.CorrectedPricing
open Matrix
open scoped BigOperators

private theorem scaledRational {q : ℚ} {Z : ℕ} (h : q.den ∣ Z) :
    ∃ a : ℤ, (a:ℚ) = Z*q := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨(k:ℤ)*q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num q]
  ring

theorem occupationBasisPrices : OccupationBasisPrices := by
  intro n e d A R Δ M U b vertex I _ col reward F p hR inc degree hn entries sys rew
  dsimp only
  intro mass bal active
  let D := fun j => (U j).det.natAbs
  let K := (d*A)^d
  let Z := R*∏ j, D j
  have dets (j) : D j ≤ K := (integerPriceSystem d A (U j) (b j) (entries j) (hn j)).1
  have basis (j l) := (integerPriceSystem d A (U j) (b j) (entries j) (hn j)).2
    (vertex j) (sys j) l
  choose x xb xd _ using basis
  let occ := fun j k => (col j k).elim 0 (x j)
  have realOcc (j k) : (occ j k : ℝ) = (col j k).elim 0 (vertex j) := by
    dsimp only [occ]
    cases col j k with
    | none => simp
    | some l => exact xb j l
  have denOcc (j k) : (occ j k).den ∣ D j := by
    dsimp only [occ]
    cases col j k with
    | none => simp
    | some l => exact xd j l
  have common := (activeCellEncoding e n Δ d A R D I reward occ dets rew denOcc).1
  choose s hs using fun j => scaledRational (common j).1
  choose a ha using fun j => scaledRational (common j).2
  have zpos : 0 < Z := Nat.mul_pos hR (Finset.prod_pos fun j _ => Int.natAbs_pos.mpr (hn j))
  have realS (j) : (s j:ℝ) = (Z:ℝ) * ∑ k, (occ j k:ℝ) := by exact_mod_cast hs j
  have realA (j) : (a j:ℝ) = (Z:ℝ) * ∑ k, (reward j k:ℝ) * (occ j k:ℝ) := by exact_mod_cast ha j
  have slope (j) : 0 ≤ s j ∧ s j ≤ (Z:ℤ) := by
    have lo := (mass j).1
    have hi := (mass j).2
    simp_rw [← realOcc] at lo hi
    constructor
    · exact_mod_cast (show (0:ℝ) ≤ s j by rw [realS]; positivity)
    · exact_mod_cast (show (s j:ℝ) ≤ Z by
        rw [realS]; exact mul_le_of_le_one_right (by positivity) hi)
  let m := M.map (Int.cast : ℤ → ℝ)
  have cell (j) : F j (endpointPrice m p j) =
      ((a j:ℝ)-(s j:ℝ)*endpointPrice m p j)/Z := by
    rw [realA,realS]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr zpos.ne')).mpr
    have act := active j
    change F j (endpointPrice m p j) = ∑ k, ((reward j k:ℝ)-endpointPrice m p j)*_ at act
    simp_rw [← realOcc,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at act
    rw [act]
    ring
  have cert := activeCellPriceRecovery n e Z Δ M a s F p zpos inc degree slope bal cell
  have cap : (∏ j, D j) ≤ K^e := by
    simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun j _ => dets j)
  intro i
  obtain ⟨q,hq,hd,_⟩ := cert i
  refine ⟨q,hq,hd.trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left n
    (Nat.mul_le_mul_right (1+Δ) (Nat.mul_le_mul_left R cap))) n

theorem correctedPriceAppendix : CorrectedPriceAppendix :=
  ⟨integerPriceSystem,exactPriceReconstruction,activeCellEncoding,
    activeCellPriceRecovery,occupationBasisPrices,roundedExactPriceRecovery⟩

#print axioms occupationBasisPrices
#print axioms correctedPriceAppendix
end RestlessMatchings.CorrectedPricing
