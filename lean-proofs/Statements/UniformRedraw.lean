import Statements.RedrawLearning

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning BPM Estimation RedrawFit
noncomputable section

def redrawLog (m n D T : ℕ) :=
  Real.log (4*(Fintype.card (Edge m n):ℝ)*D/(T:ℝ)⁻¹)

def redrawA (m n : ℕ) := (m:ℝ)*n/3
def redrawC (p₀ ρ : ℝ) := (1+(1-ρ)⁻¹)/3+1/p₀
def redrawB (m n D T : ℕ) (p₀ ρ : ℝ) :=
  12*m*redrawC p₀ ρ*(1-ρ)⁻¹*Real.sqrt ((D+redrawLog m n D T)/p₀)

def redrawQ (m n D T : ℕ) (p₀ ρ : ℝ) :=
  explorationChoice (redrawA m n) (redrawB m n D T p₀ ρ) T ⌈32*p₀⁻¹*redrawLog m n D T⌉₊

def redrawRate (m n D T : ℕ) (p₀ ρ : ℝ) :=
  let E := (Fintype.card (Edge m n):ℝ)
  let Λ := (1-ρ)⁻¹
  let a := redrawA m n
  let b := redrawB m n D T p₀ ρ
  let qmin := ⌈32*p₀⁻¹*redrawLog m n D T⌉₊
  2*(a*b^2)^(1/3 : ℝ)*(T:ℝ)^(2/3 : ℝ)+a*(qmin+2)+m*redrawC p₀ ρ+4/3+
    (E*Λ+m*E/p₀)/3+E*(2+2/p₀)+m

/-- A single fit and schedule for each possible exploration trace, chosen
before the unknown true transition model, initial priors and oracle. The
nonempty family hypothesis only rules out incompatible regularity bounds. -/
def UniformPersistentRedraw : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)] [∀ e, DecidableEq (S e)]
    (D T : ℕ), (∀ e, Fintype.card (S e) ≤ D) → 1 < T →
    ∀ (r : (e : Edge m n) → S e → ℝ) (hr : ∀ e, UnitTest (r e)) (p₀ ρ : ℚ),
      0 < p₀ → 0 ≤ ρ → ρ < 1 → (∀ e, ∃ θ w, Regular ρ p₀ θ (w : S e → ℝ)) →
      let q := redrawQ m n D T p₀ ρ
      let δ := (T:ℝ)⁻¹
      ∃ c : ℕ, 1 ≤ c ∧ (c:ℝ) ≤ 1+(1-(ρ:ℝ))⁻¹*Real.log T ∧
      (∀ d : ℕ, 1 ≤ d → (ρ:ℝ)^d ≤ δ → c ≤ d) ∧ (ρ:ℝ)^c ≤ δ ∧
      ∃ (fit : Data S q → (e : Edge m n) → Fit (S e) ρ p₀)
        (f : (ω : Data S q) → FittedSchedule
          (fittedChannels (fun e => (fit ω e).law) r hr c) (p₀:ℝ) δ),
        ∀ (P : Kernel S) (θ : Edge m n → ℝ) (w : (e : Edge m n) → S e → ℝ),
          (∀ e, Regular ρ p₀ (θ e) (w e)) →
          (∀ e i j, probability (P e i) (· = j) = entry (θ e) (w e) i j) →
          (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
            RowsWithin (rawRows q ω) (rowProb (fun e => (fit ω e).law)) b) ∧
          (n*(q+1) ≤ T → ∀ prior : (e : Edge m n) → Law (S e),
            ∀ v : Horizon.Optimum (CCM.horizonModel (informationModel (design prior r) P)),
            v.value T (fun _ => .unseen 0)/3 -
              (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
                totalEarned (queueClearing hmn P r hr (f ω)) ((f ω).selector.model (trueChannels P r hr))
                  (T-n*(q+1)) (initState hmn (f ω).price q ω)) ≤ redrawRate m n D T p₀ ρ)

end
end RestlessMatchings.RedrawRegret
