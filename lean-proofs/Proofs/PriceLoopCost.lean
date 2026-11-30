import Statements.PriceLoopCost

namespace RestlessMatchings.CorrectedPricing
open scoped BigOperators

private theorem simulate {S : Type} {n e : ℕ} (repr : S → Vector ℚ n) (valid : S → Prop)
    (pass : S → Bool × S × ℕ) (K L den u : ℕ) (M : Fin n → Fin e → ℚ)
    (oracle : Fin e → ℚ → ℚ)
    (spec : ∀ s, valid s →
      let b := priceBudgets M oracle (repr s)
      (pass s).1 = decide ((∑ i : Fin n, |(repr s)[i]-b[i]|) ≤ 1/(u:ℚ)) ∧
      repr (pass s).2.1 = priceRound L den (repr s) b ∧
      valid (pass s).2.1 ∧ (pass s).2.2 ≤ K)
    (k : ℕ) (s : S) (h : valid s) :
    let out := timedPriceLoop pass k s
    out.1.map repr = runPriceLoop M oracle L den u k (repr s) ∧ out.2 ≤ (k+1)*(K+2) := by
  induction k generalizing s with
  | zero =>
    obtain ⟨test,_,_,cost⟩ := spec s h
    simp only [timedPriceLoop,runPriceLoop,test,Bool.decide_coe,decide_eq_true_eq,zero_add,one_mul]
    split <;> simp_all
  | succ k ih =>
    obtain ⟨test,step,live,cost⟩ := spec s h
    obtain ⟨result,rest⟩ := ih _ live
    simp only [timedPriceLoop,runPriceLoop,test,decide_eq_true_eq]
    split
    · refine ⟨rfl,?_⟩
      exact (Nat.add_le_add_right cost 2).trans (Nat.le_mul_of_pos_left _ (by omega))
    · rw [← step]
      exact ⟨result,by nlinarith only [rest,cost]⟩

theorem priceLoopCost : PriceLoopCost := by
  intro n e Δ u U hu L d den fuel width
  have inputs := Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_size_self L).le (Nat.lt_size_self n).le)
    (Nat.mul_le_mul (Nat.lt_size_self Δ).le hu)
  have grid := Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_size_self L).le (Nat.lt_size_self L).le)
    (Nat.mul_le_mul (Nat.lt_size_self n).le hu)
  have hd : d ≤ width := by
    apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    calc
      _ ≤ 2 * ((2^L.size*2^L.size)*(2^n.size*2^U)) := by nlinarith only [grid]
      _ = 2^(1+L.size+L.size+n.size+U) := by simp only [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by dsimp [width]; omega)
  have height : Δ*den ≤ 2^(Δ.size+width) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le (Nat.pow_le_pow_right Nat.zero_lt_two hd)
  let W := L.size+n.size+Δ.size+U
  have mag : L*n*(Δ*u) ≤ 2^W := by simpa [W,pow_add,Nat.mul_assoc] using inputs
  have bs : (2*L*n*Δ*u+1).size ≤ W+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]; have pos := Nat.two_pow_pos W
    nlinarith only [mag,pos]
  have count : fuel+1 ≤ 2+L*width := by
    have b := bs.trans (show W+2 ≤ width by dsimp [W,width]; omega)
    dsimp only [fuel]
    have := Nat.mul_le_mul_left L b
    omega
  refine ⟨hd,height,count,?_⟩
  intro S repr valid pass K M oracle spec s hs init
  have h := simulate repr valid pass K L den u M oracle spec fuel s hs
  rw [init] at h
  exact ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ count)⟩

#print axioms priceLoopCost
end RestlessMatchings.CorrectedPricing
