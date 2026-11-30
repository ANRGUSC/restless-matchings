import Statements.RedrawAsymptotics
import Statements.GreedyFactor

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

/-- Ceiling of the base-two logarithm used in the corrected cyclic cover. -/
def coverLog (T : ℕ) : ℕ := ⌈Real.log (2*(T:ℝ))/Real.log 2⌉₊

def CoverQualifies (n T q : ℕ) : Prop := 0 < q ∧ T^2*coverLog T ≤ n^2*q^3

/-- The least positive block satisfying the cubic test in Theorem 3. -/
def cubicCover (n T : ℕ) : ℕ := by
  classical
  exact if h : ∃ q, CoverQualifies n T q then Nat.find h else 1

def correctedGrowth (T : ℕ) : ℝ := (T:ℝ)^(2/3:ℝ)*(Real.log (2*(T:ℝ)))^(1/3:ℝ)

/-- The uniform row at an unvisited origin, as in the corrected appendix. -/
def uniformEmpirical {S : Type} [Fintype S] [DecidableEq S] (x : S) (q : ℕ) (ys : Steps S q)
    (i j : S) : ℚ :=
  if (∑ k, count i k x q ys)=0 then (Fintype.card S : ℚ)⁻¹ else empiricalMatrix x q ys i j

def FitsUniformRows {m n : ℕ} {S : Edge m n → Type} [∀ e,Fintype (S e)]
    [∀ e,Nonempty (S e)] [∀ e,DecidableEq (S e)] {p₀ ρ : ℚ} {q : ℕ}
    (fit : Data S q → (e : Edge m n) → Fit (S e) ρ p₀) : Prop :=
  ∀ ω e θ w, Regular ρ p₀ θ (w : S e → ℝ) →
    let a := uniformEmpirical (ω e).1 q (ω e).2
    maxTV a ((fit ω e).persistence:ℝ) (fun j => ((fit ω e).weights j:ℝ)) ≤ maxTV a θ w

/-- Count just the physically played prefix of an exploration block. -/
def prefixPaid {S : Type} (r : S → ℝ) (slots : ℕ) (x : S) :
    (q : ℕ) → Steps S q → ℝ
  | 0, _ => if slots=0 then 0 else r x
  | q+1, (y,ys) => if slots=0 then 0 else r x + prefixPaid r (slots-1) y q ys

def truncatedCoverReward {m n : ℕ} [NeZero n] {S : Edge m n → Type}
    (hmn : m ≤ n) (r : (e : Edge m n) → S e → ℝ) (T q : ℕ) (ω : Data S q) : ℝ :=
  ∑ e, prefixPaid (r e) (T-(coverIndex hmn e).val*(q+1)) (ω e).1 q (ω e).2

/-- Retain the observed rewards when the horizon ends during the cover.
When the full cover fits use its complete reward, then clear and exploit
on the true channels with the fitted schedule's designated feedback. -/
def correctedReward {m n : ℕ} [NeZero m] [NeZero n] {S : Edge m n → Type}
    [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)]
    (hmn : m ≤ n) (P : Kernel S) (prior : (e : Edge m n) → Law (S e))
    (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e))
    (T q c : ℕ) {p₀ ρ : ℚ} (fit : Data S q → (e : Edge m n) → Fit (S e) ρ p₀)
    (f : (ω : Data S q) → FittedSchedule
      (fittedChannels (fun e => (fit ω e).law) r hr c) p₀ (T:ℝ)⁻¹) : ℝ :=
  (explorationLaw hmn q P prior).mean fun ω =>
    if n*(q+1) ≤ T then explorationReward r q ω +
      totalEarned (queueClearing hmn P r hr (f ω)) ((f ω).selector.model (trueChannels P r hr))
        (T-n*(q+1)) (initState hmn (f ω).price q ω)
    else truncatedCoverReward hmn r T q ω

/-- The corrected statistical theorem, for positive horizons and the supplied
rational regularity bounds. C₀ is chosen before rewards, state-space models,
unknown transition laws and priors. The selected learner depends only on the
known design, horizon and its observations. -/
def CorrectedRedrawStatistical : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) (D : ℕ) (p₀ ρ : ℚ),
    0 < D → 0 < p₀ → 0 ≤ ρ → ρ < 1 →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (S : Edge m n → Type)
      [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)],
      (∀ e, Fintype.card (S e) ≤ D) →
      (∀ e, ∃ θ w, Regular ρ p₀ θ (w : S e → ℝ)) →
      ∀ (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (T : ℕ), 0 < T →
      let q := cubicCover n T
      CoverQualifies n T q ∧ (∀ k, CoverQualifies n T k → q ≤ k) ∧
      ∃ c : ℕ, 1 ≤ c ∧ (c:ℝ) ≤ 1+(1-(ρ:ℝ))⁻¹*Real.log T ∧
      (∀ d : ℕ, 1 ≤ d → (ρ:ℝ)^d ≤ (T:ℝ)⁻¹ → c ≤ d) ∧ (ρ:ℝ)^c ≤ (T:ℝ)⁻¹ ∧
      ∃ (fit : Data S q → (e : Edge m n) → Fit (S e) ρ p₀)
        (f : (ω : Data S q) → FittedSchedule
          (fittedChannels (fun e => (fit ω e).law) r hr c) (p₀:ℝ) (T:ℝ)⁻¹),
        FitsUniformRows fit ∧ (∀ ω, ImplementsGreedy (f ω).selector) ∧
        ∀ (P : Kernel S) (θ : Edge m n → ℝ) (w : (e : Edge m n) → S e → ℝ),
        (∀ e, Regular ρ p₀ (θ e) (w e)) →
        (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
        ∀ (prior : (e : Edge m n) → Law (S e))
          (v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P))),
        v.value T (fun _ => .unseen 0)/3 - correctedReward hmn P prior r hr T q c fit f
          ≤ C₀*correctedGrowth T

end
end RestlessMatchings.RedrawRegret
