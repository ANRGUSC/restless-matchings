import Statements.RedrawRegret
import Statements.BPMTrueSlot

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation BiasPerturbation
noncomputable section

def edgeList {m n : ℕ} (a : Assignment m n) : List (Edge m n) :=
  (List.finRange m).map fun i => (i,a i)

def assignmentEdges {m n : ℕ} (a : Assignment m n) : Finset (Edge m n) :=
  (edgeList a).toFinset

def trueChannels {E : Type} {S : E → Type} (P : Kernel S)
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) : Channels E S where
  reward := r
  bounded := hr
  row e x t := predict (P e) (Law.point x) t

def fittedChannels {E : Type} {S : E → Type} (Q : Kernel S)
    (r : (e : E) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (c : ℕ) : Channels E S where
  reward := r
  bounded := hr
  row e x t := predict (Q e) (Law.point x) (min t c)

/-- The price routine's output for a fitted, age-capped transition kernel. -/
structure FittedSchedule {m n : ℕ} {S : Edge m n → Type} (ch : Channels (Edge m n) S)
    (p₀ ξ : ℝ) where
  price : Prices S
  left : Fin m → ℝ
  right : Fin n → ℝ
  selector : Schedule price Prod.fst Prod.snd
  left_nonneg : ∀ i, 0 ≤ left i
  right_nonneg : ∀ j, 0 ≤ right j
  rules : LocalRules ch price Prod.fst Prod.snd left right
  bias_span : ∀ e, 0 < price.w e → ∀ i j, |price.v e i-price.v e j| ≤ 1/p₀
  residual : residualNorm Prod.fst Prod.snd price.w left right ≤ ξ

abbrev ReadyState {m n : ℕ} {S : Edge m n → Type} {ch : Channels (Edge m n) S}
    {p₀ ξ : ℝ} (f : FittedSchedule ch p₀ ξ) :=
  {z : Labels S // f.price.Valid Prod.fst Prod.snd z}

/-- Learned padded scheduler under the true kernel, uniform over every output
of the price routine satisfying its local threshold and residual guarantees. -/
def ScheduledRedrawRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T q c : ℕ), (∀ e, Fintype.card (S e) ≤ D) →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (fit : Data S q → Kernel S) (p₀ ρ δ ξ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 →
      0 < δ → δ < 1 → 0 ≤ ξ →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) → ∀ (hr : ∀ e, UnitTest (r e)),
      (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      n*(q+1) ≤ T →
      let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
      32*p₀⁻¹*X ≤ q →
      let Λ := (1-ρ)⁻¹
      let E := (Fintype.card (Edge m n) : ℝ)
      let β := 12*Real.sqrt ((D+X)/(p₀*q))
      let p := informationModel (design prior r) P
      ∀ (sp : Solution p) (v : Horizon.Optimum (CCM.horizonModel p)),
        SpanAtMost sp.bias (E*Λ) → LabelOscillation sp.bias Λ →
      ∀ (f : (ω : Data S q) → FittedSchedule (fittedChannels (fit ω) r hr c) p₀ ξ)
        (Y : Data S q → Type) (clear : (ω : Data S q) → Clearing (Y ω) (ReadyState (f ω)))
        (start : (ω : Data S q) → Y ω),
        (∀ ω, (clear ω).remaining (start ω) ≤ Fintype.card (Edge m n)) →
        (∀ ω, HasHazard (clear ω) p₀) → (∀ ω y, 0 ≤ (clear ω).reward y) →
        (∀ ω, initSlots (clear ω) (T-n*(q+1)) (start ω) ≤ E/p₀) ∧
        v.value T (fun _ => .unseen 0)/3 -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            totalEarned (clear ω) ((f ω).selector.model (trueChannels P r hr))
              (T-n*(q+1)) (start ω)) ≤
        m*T*((1+Λ)/3+1/p₀)*(Λ*β+ρ^c) + 4*T*ξ/3 +
        (m*n*(q+1)+E*Λ+m*E/p₀)/3 + E*(2+2/p₀) + δ*m*T

end
end RestlessMatchings.RedrawRegret
