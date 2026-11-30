import Statements.RedrawRuntimePrice
import Statements.BPMRuntimeOutput
import Statements.CorrectedRedraw

namespace RestlessMatchings.RedrawRuntime
open MainRegret Prediction Planning BPM RedrawFit RedrawRegret

/-- Rational prices after rounded iteration and the final primal/dual
vectors. The residual is checked using their actual time-price coordinates. -/
structure FinalPriceOutputs {m n : ℕ} (s : Edge m n → ℕ) {ρ p₀ : ℚ}
    (fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀)
    (r : (e : Edge m n) → Fin (s e+1) → ℚ) (D : ℕ) (ξ : ℝ) where
  left : Fin m → ℚ
  right : Fin n → ℚ
  left_nonneg : ∀ i, 0 ≤ left i
  right_nonneg : ∀ j, 0 ≤ right j
  primal : (e : Edge m n) → Option (Fin (s e+1)) → ℚ
  dual : (e : Edge m n) → Option (Fin (s e+1) × Fin D) → ℚ
  best : ∀ e, let model := fittedPriceInput (fit e) (r e) D
    let c := left e.1+right e.2
    CostedLP.OptimalOutput (CostedLP.priceMatrix model c) (CostedLP.priceRhs model c)
      (CostedLP.minimize none) (primal e) (dual e)
  residual : residualNorm Prod.fst Prod.snd (fun e => (primal e none : ℝ))
    (fun i => (left i : ℝ)) (fun j => (right j : ℝ)) ≤ ξ

def FinalPriceOutputs.threshold {m n : ℕ} {s : Edge m n → ℕ} {ρ p₀ : ℚ}
    {fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀} {r : (e : Edge m n) → Fin (s e+1) → ℚ}
    {D : ℕ} {ξ : ℝ} (out : FinalPriceOutputs s fit r D ξ) (e : Edge m n) (i : Fin (s e+1)) :=
  let model := fittedPriceInput (fit e) (r e) D
  let c := out.left e.1+out.right e.2
  let x := out.primal e
  if 0 < x none then
    ((BPMRuntime.extractWord (BPMRuntime.outputWidth model c x) model c (x none)
      (fun j => x (some j)) i).1.map BPMRuntime.Word.value).getD 1
  else 1

/-- The actual LP vectors and rounded prices suffice to build the whole
fitted policy. Its weights, thresholds, and both sides' vertex prices
agree with the returned binary data. -/
def LearnerScheduleAssembly : Prop :=
  ∀ m n [NeZero m] [NeZero n] (hmn : m ≤ n) (s : Edge m n → ℕ) (ρ p₀ : ℚ)
    (fit : (e : Edge m n) → Fit (Fin (s e+1)) ρ p₀) (r : (e : Edge m n) → Fin (s e+1) → ℚ)
    (hr : ∀ e, UnitTest (fun i => (r e i:ℝ))) (D : ℕ) (ξ : ℝ),
    0 < D → ρ < 1 → 0 < p₀ → ∀ out : FinalPriceOutputs s fit r D ξ,
    ∃ policy : FittedSchedule (fittedChannels (fun e => (fit e).law) (fun e i => (r e i:ℝ)) hr D) (p₀:ℝ) ξ,
      (∀ e, policy.price.w e = (out.primal e none:ℝ)) ∧
      (∀ e i, policy.price.threshold e i = out.threshold e i) ∧
      (∀ e i, policy.price.v e i = (BPMRuntime.normalizedPotential (fun j => out.primal e (some j)) i:ℝ)) ∧
      (∀ e i, policy.price.drift e i = (BPMRuntime.edgeDrift (fittedPriceInput (fit e) (r e) D)
        (BPMRuntime.normalizedPotential (fun j => out.primal e (some j))) i:ℝ)) ∧
      (∀ i, policy.left i = (out.left i:ℝ)) ∧ (∀ j, policy.right j = (out.right j:ℝ)) ∧
      (∀ e, 0 < policy.price.w e → ∀ i, 0 < policy.price.factor e i 1) ∧
      ImplementsGreedy policy.selector

end RestlessMatchings.RedrawRuntime
