import Statements.RedrawApprox
import Proofs.Redraw

namespace RestlessMatchings

open scoped BigOperators
open Matrix

private theorem finiteRowTV_triangle {S : Type*} [Fintype S] (p q r : S → ℝ) :
    finiteRowTV p r ≤ finiteRowTV p q + finiteRowTV q r := by
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset S))
    (fun j _ => (abs_sub_le (p j) (q j) (r j)))
  rw [Finset.sum_add_distrib] at hh
  unfold finiteRowTV
  linarith

private theorem redrawDistance {S : Type*} [Fintype S] [DecidableEq S]
    (a b : ℝ) (π : S → ℝ) (hπ : ∀ j, 0 ≤ π j) (hs : ∑ j, π j = 1) (i : S) :
    finiteRowTV (redrawKernel a π i) (redrawKernel b π i) ≤ |a-b| := by
  classical
  let δ : S → ℝ := (1 : Matrix S S ℝ) i
  have hδ (j : S) : 0 ≤ δ j := by
    by_cases hij : i = j <;> simp [δ, Matrix.one_apply, hij]
  have hsδ : ∑ j, δ j = 1 := by simp [δ, Matrix.one_apply]
  have hdiff (j : S) : |redrawKernel a π i j - redrawKernel b π i j| =
      |a - b| * |δ j - π j| := by
    rw [← abs_mul]
    congr 1
    change a * δ j + (1-a) * π j - (b * δ j + (1-b) * π j) =
      (a-b) * (δ j - π j)
    ring
  have hsum : (∑ j, |δ j - π j|) ≤ 2 := by
    calc
      _ ≤ ∑ j, (δ j + π j) := by
        apply Finset.sum_le_sum
        intro j _
        exact abs_le.mpr ⟨by linarith [hδ j], by linarith [hπ j]⟩
      _ = 2 := by rw [Finset.sum_add_distrib, hsδ, hs]; norm_num
  unfold finiteRowTV
  simp_rw [hdiff]
  rw [← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg (a-b))]

theorem redrawAgeTruncation : RedrawAgeTruncation := by
  intro S _ _ θ ρ π hθ hθρ hρ hπ hs D
  refine ⟨?_, fun y h => by rw [min_eq_right h], ?_⟩
  · intro a b hab
    exact sub_le_sub_left (pow_le_pow_of_le_one hθ (hθρ.trans hρ.le)
      (min_le_min_right D hab)) 1
  · intro i y
    let Q := redrawKernel θ π
    have hc : finiteRowTV ((Q ^ y) i) ((Q ^ min y D) i) ≤ ρ ^ D := by
      by_cases hy : y ≤ D
      · simp [min_eq_left hy, finiteRowTV, pow_nonneg (hθ.trans hθρ)]
      · have hDy := le_of_lt (lt_of_not_ge hy)
        rw [min_eq_right hDy]
        dsimp [Q]
        rw [redrawKernel_pow θ π hs y, redrawKernel_pow θ π hs D]
        apply (redrawDistance _ _ π hπ hs i).trans
        have hpow := pow_le_pow_of_le_one hθ (hθρ.trans hρ.le) hDy
        rw [abs_of_nonpos (sub_nonpos.mpr hpow)]
        linarith [pow_nonneg hθ y, pow_le_pow_left₀ hθ hθρ D]
    refine ⟨hc, ?_⟩
    intro p d hp
    exact (finiteRowTV_triangle p ((Q ^ y) i) ((Q ^ min y D) i)).trans (add_le_add hp hc)

theorem redrawPowerCoefficients : RedrawPowerCoefficients := by
  intro a b k n _ ha hb
  refine ⟨?_, ?_, ?_⟩
  · simp [div_pow]
  · rw [pow_mul]
    exact Nat.pow_le_pow_left ha.le _
  · rw [pow_mul]
    exact Nat.pow_le_pow_left hb.le _

theorem redrawRoundingBound : RedrawRoundingBound := by
  intro N L Δ ξ e x hN hL he hx hstep
  have hL' : 0 < L := by linarith
  have hr : 0 ≤ 1 - 1/L := sub_nonneg.mpr ((div_le_one hL').mpr hL)
  have herr : (1 - 1/L) * (L*e) + e = L*e := by field_simp [hL'.ne'] <;> ring
  have hall (k : ℕ) : x k ≤ (1 - 1/L)^k * Real.sqrt N * Δ + L*e := by
    induction k with
    | zero => simpa using hx.trans (le_add_of_nonneg_right (mul_nonneg hL'.le he))
    | succ k ih =>
      have hi := add_le_add (mul_le_mul_of_nonneg_left ih hr) (le_refl e)
      calc
        _ ≤ _ := (hstep k).trans hi
        _ = (1 - 1/L) * ((1 - 1/L)^k * Real.sqrt N * Δ) +
            ((1 - 1/L) * (L*e) + e) := by ring
        _ = _ := by rw [herr, pow_succ]; ring
  refine ⟨hall, ?_⟩
  intro k hk hround
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := Real.sqrt_pos.2 hN'
  have hsq := Real.sq_sqrt hN'.le
  have h := (hall k).trans (add_le_add hk (mul_le_mul_of_nonneg_left hround hL'.le))
  have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hL'.le hs.le)
  apply hmul.trans
  apply le_of_eq
  have first : L * Real.sqrt N * (ξ / (2 * L * Real.sqrt N)) = ξ/2 := by
    field_simp [hL'.ne', hs.ne'] <;> ring
  have second : L * Real.sqrt N * (L * (Real.sqrt N * (ξ / (2 * L^2 * N)))) = ξ/2 := by
    calc
      _ = ((Real.sqrt N)^2 / N) * (ξ/2) := by
        field_simp [hL'.ne', hN'.ne'] <;> ring
      _ = _ := by rw [hsq, div_self hN'.ne', one_mul]
  rw [mul_add, first, second]
  ring

theorem redrawCoordinateNorms : RedrawCoordinateNorms := by
  intro N r δ hδ hr
  constructor
  · have h : (∑ i, r i ^ 2) ≤ ∑ _ : Fin N, δ ^ 2 := by
      exact Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (hr i)).1 (abs_le.mp (hr i)).2
    have h' : (∑ i, r i ^ 2) ≤ (N : ℝ) * δ^2 := by simpa [nsmul_eq_mul] using h
    calc
      _ ≤ _ := Real.sqrt_le_sqrt h'
      _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hδ]
  · simpa [sq_abs, nsmul_eq_mul] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin N => (1 : ℝ)) (fun i => |r i|)

#print axioms redrawAgeTruncation
#print axioms redrawPowerCoefficients
#print axioms redrawRoundingBound
#print axioms redrawCoordinateNorms

end RestlessMatchings
