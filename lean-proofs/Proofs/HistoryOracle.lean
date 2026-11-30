import Statements.HistoryOracle

namespace RestlessMatchings.Planning
open Prediction

theorem finiteHistoryOptimum : FiniteHistoryOptimum := by
  intro Z A p v n initial
  let π : HistoryPolicy Z A := fun hist z => Law.point (v.select (n-hist.length-1) z)
  have att (k : ℕ) (hist : List (Z × A)) (z : Z) (hk : hist.length+k=n) :
      historyReward p π k hist z = v.value k z := by
    induction k generalizing hist z with
    | zero => exact (v.zero z).symm
    | succ k ih =>
      have time : n-hist.length-1 = k := by omega
      let a := v.select k z
      change p.reward z (v.select (n-hist.length-1) z) + _ = _
      simp only [time]
      rw [v.equality]
      change p.reward z a + (p.next z a).mean (historyReward p π k ((z,a)::hist)) =
        p.reward z a + (p.next z a).mean (v.value k)
      congr 2
      funext y
      exact ih _ y (by simp; omega)
  constructor
  · exact ⟨π, att n [] initial (by simp)⟩
  · rintro _ ⟨policy,rfl⟩
    have upper (k : ℕ) (hist : List (Z × A)) (z : Z) :
        historyReward p policy k hist z ≤ v.value k z := by
      induction k generalizing hist z with
      | zero => exact (v.zero z).symm.le
      | succ k ih =>
        calc
          _ ≤ (policy hist z).mean (fun _ => v.value (k+1) z) := by
            apply (policy hist z).mono
            intro a
            exact (add_le_add (le_refl (p.reward z a))
              ((p.next z a).mono _ _ (ih ((z,a)::hist)))).trans (v.upper k z a)
          _ = _ := (policy hist z).constant _
    exact upper n [] initial

#print axioms finiteHistoryOptimum
end RestlessMatchings.Planning
