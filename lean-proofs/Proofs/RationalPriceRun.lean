import Statements.RationalPriceRun
import Proofs.DyadicPrices

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

theorem budgetCast {n e : ℕ} (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (F : Fin e → ℝ → ℝ) (spec : ∀ j q, (oracle j q : ℝ) = F j q)
    (p : Vector ℚ n) (i : Fin n) :
    ((priceBudgets M oracle p)[i] : ℝ) =
      localBudget (fun v j => (M v j:ℝ)) F (fun v => (p[v]:ℝ)) i := by
  simp [priceBudgets,localBudget,endpointPrice,Rat.cast_sum,spec]

private theorem roundCast {n : ℕ} (L den : ℕ) (p b : Vector ℚ n) (i : Fin n) :
    ((priceRound L den p b)[i] : ℝ) =
      gridPrice den (max ((p[i]:ℝ)-((p[i]:ℝ)-(b[i]:ℝ))/L) 0) := by
  let z := max (p[i]-(p[i]-b[i])/L) 0 * (den:ℚ)
  have floors : ⌊(z:ℝ)⌋₊ = ⌊z⌋₊ := by simp only [← Int.floor_toNat,Rat.floor_cast]
  have castZ : (z:ℝ) = max ((p[i]:ℝ)-((p[i]:ℝ)-(b[i]:ℝ))/L) 0 * den := by
    simp [z]
  rw [castZ] at floors
  simp [priceRound,gridPrice]
  exact congrArg (fun w : ℕ => (w:ℝ)/den) floors.symm

private theorem boundedSearch {n e : ℕ} (M : Fin n → Fin e → ℚ) (oracle : Fin e → ℚ → ℚ)
    (L den u : ℕ) (xs : ℕ → Vector ℚ n)
    (step : ∀ t, xs (t+1) = priceRound L den (xs t) (priceBudgets M oracle (xs t)))
    (fuel start : ℕ) (hit : ∃ j ≤ fuel,
      (∑ i : Fin n, |(xs (start+j))[i]-(priceBudgets M oracle (xs (start+j)))[i]|) ≤ 1/(u:ℚ)) :
    ∃ p, runPriceLoop M oracle L den u fuel (xs start) = some p ∧
      (∑ i : Fin n, |p[i]-(priceBudgets M oracle p)[i]|) ≤ 1/(u:ℚ) := by
  induction fuel generalizing start with
  | zero =>
    obtain ⟨j,hj,ok⟩ := hit
    simp only [Nat.le_zero.mp hj,add_zero] at ok
    exact ⟨_,by simp only [runPriceLoop,if_pos ok],ok⟩
  | succ fuel ih =>
    by_cases ok : (∑ i : Fin n, |(xs start)[i]-(priceBudgets M oracle (xs start))[i]|) ≤ 1/(u:ℚ)
    · exact ⟨_,by simp only [runPriceLoop,if_pos ok],ok⟩
    · obtain ⟨j,hj,hv⟩ := hit
      cases j with
      | zero => exact (ok (by simpa using hv)).elim
      | succ j =>
        obtain ⟨p,found,res⟩ := ih (start+1)
          ⟨j,Nat.le_of_succ_le_succ hj,by simpa [Nat.add_assoc,Nat.add_comm 1 j] using hv⟩
        exact ⟨p,by simpa only [runPriceLoop,if_neg ok,← step] using found,res⟩

theorem rationalPriceRun : RationalPriceRun := by
  intro n e Δ u M oracle F hn hu hm hr hc hf hs spec
  let m := fun (v : Fin n) (j : Fin e) => (M v j:ℝ)
  let L := 1+2*Δ
  let den := 2^(Nat.clog 2 (2*L^2*n*u))
  let t := 2*L*n*Δ*u+1
  let xs : ℕ → Vector ℚ n := Nat.rec (Vector.replicate n 0)
    (fun _ p => priceRound L den p (priceBudgets M oracle p))
  have next (k) : xs (k+1) = priceRound L den (xs k) (priceBudgets M oracle (xs k)) := rfl
  have xs_eq (k : ℕ) (i : Fin n) : (((xs k)[i] : ℚ) : ℝ) = roundedPrices m F L den k i := by
    induction k generalizing i with
    | zero => simp [xs,roundedPrices]
    | succ k ih =>
      change _ = gridPrice den (priceStep m F L (roundedPrices m F L den k) i)
      rw [next,roundCast,budgetCast M oracle F spec]
      simp only [priceStep,ih,m]
  have hL : (L : ℝ) = 1+2*(Δ:ℝ) := by simp [L]
  obtain ⟨_,k,steps,hit⟩ := dyadicPrices n (Fin e) m F (Δ:ℝ) (1/(u:ℝ)) hn (by positivity)
    (by positivity) (by intro i j; dsimp [m]; exact_mod_cast hm i j)
    (by intro i; simpa [m,← Rat.cast_sum] using (Rat.cast_le (K:=ℝ)).mpr (hr i))
    (by intro j; simpa [m,← Rat.cast_sum] using congrArg (Rat.castHom ℝ) (hc j)) hf hs
  have tEq : (⌈2*(1+2*(Δ:ℝ))*n*Δ/(1/(u:ℝ))⌉₊+1) = t := by
    rw [← hL, div_div_eq_mul_div,div_one]
    exact_mod_cast (Nat.ceil_natCast (R:=ℝ) (2*L*n*Δ*u)) |> congrArg (· + 1)
  have denEq : 2^(priceBits (1+2*(Δ:ℝ)) n (1/(u:ℝ))) = den := by
    unfold priceBits
    rw [← hL,div_div_eq_mul_div,div_one]
    congr 2
    exact_mod_cast Nat.ceil_natCast (R:=ℝ) (2*L^2*n*u)
  rw [tEq,← hL] at steps
  have logBound : Real.log (t:ℝ) ≤ t.size := by
    have pos : 0 < (t:ℝ) := by dsimp [t]; positivity
    have bnd : (t:ℝ) ≤ (2:ℝ)^t.size := by exact_mod_cast (Nat.lt_size_self t).le
    calc
      _ ≤ Real.log ((2:ℝ)^t.size) := Real.log_le_log pos bnd
      _ = (t.size:ℝ)*Real.log 2 := Real.log_pow _ _
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have bound : k ≤ 1+L*t.size := by
    exact_mod_cast steps.trans (add_le_add_right (mul_le_mul_of_nonneg_left logBound (Nat.cast_nonneg L)) 1)
  have good : (∑ i : Fin n, |(xs k)[i]-(priceBudgets M oracle (xs k))[i]|) ≤ 1/(u:ℚ) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    simp_rw [budgetCast M oracle F spec,xs_eq]
    have denL : 2^(priceBits (L:ℝ) n (1/(u:ℝ))) = den := hL.symm ▸ denEq
    simpa only [← hL,denL,m] using hit
  exact boundedSearch M oracle L den u xs next (1+L*t.size) 0 ⟨k,bound,by simpa using good⟩

theorem priceRunNonnegative {n e Δ u : ℕ} {M : Fin n → Fin e → ℚ} {oracle : Fin e → ℚ → ℚ}
    {p : Vector ℚ n} (success : priceRun M oracle Δ u = some p) : ∀ i : Fin n, 0 ≤ p[i] := by
  have loop (k L den : ℕ) (q : Vector ℚ n) (hq : ∀ i : Fin n, 0 ≤ q[i])
      (h : runPriceLoop M oracle L den u k q = some p) : ∀ i : Fin n, 0 ≤ p[i] := by
    induction k generalizing q with
    | zero =>
      simp only [runPriceLoop] at h
      split at h
      · exact Option.some.inj h ▸ hq
      · cases h
    | succ k ih =>
      simp only [runPriceLoop] at h
      split at h
      · exact Option.some.inj h ▸ hq
      · exact ih _ (fun i => by simp [priceRound]; positivity) h
  exact loop _ _ _ (Vector.replicate n 0) (fun _ => by simp) success

#print axioms rationalPriceRun
end RestlessMatchings.CorrectedPricing
