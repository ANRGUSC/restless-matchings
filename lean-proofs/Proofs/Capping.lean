import Statements.Capping
import Proofs.Prediction

namespace RestlessMatchings.Capping
open Prediction

private theorem predict_add {S : Type} (Q : S → Law S) (μ : Law S) (a b : ℕ) :
    predict Q μ (a+b) = predict Q (predict Q μ a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun v : Law S => v.bind Q) ih

theorem predictionError : PredictionError := by
  intro S _ _ P Q μ ρ Δ hρ hρ' hΔ hrow herr y D
  have hc := contracts_of_row_diameter Q ρ hρ hrow
  have step (v w : Law S) (n : ℕ) : TVLe (predict Q v n) (predict Q w n) (ρ^n) := by
    induction n with
    | zero =>
      intro f hf
      have hv := mean_unit v hf
      have hw := mean_unit w hf
      simp only [predict, pow_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | succ n ih => simpa only [predict, pow_succ, mul_comm ρ] using hc _ _ _ ih
  have cap : TVLe (predict Q μ y) (predict Q μ (min y D)) (ρ^D) := by
    by_cases hy : y ≤ D
    · intro f _
      simpa [min_eq_left hy] using pow_nonneg hρ D
    · have hD := le_of_lt (lt_of_not_ge hy)
      rw [min_eq_right hD]
      have split : predict Q μ y = predict Q (predict Q μ (y-D)) D := by
        simpa only [Nat.sub_add_cancel hD] using predict_add Q μ (y-D) D
      rw [split]
      exact step _ _ D
  refine ⟨cap, ?_⟩
  have est := prediction_power P Q μ hρ hρ' hΔ hc herr y
  intro f hf
  calc
    _ ≤ |(predict P μ y).mean f - (predict Q μ y).mean f| +
        |(predict Q μ y).mean f - (predict Q μ (min y D)).mean f| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (est f hf) (cap f hf)

#print axioms predictionError
end RestlessMatchings.Capping
