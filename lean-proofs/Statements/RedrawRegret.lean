import Statements.MainRegret
import Statements.Capping
import Statements.BPMCertificate

namespace RestlessMatchings.RedrawRegret
open MainRegret Prediction Planning Estimation
noncomputable section

/-- One clearing play. The current edge is removed from the queue when its
new observation is bad. Previously cleared edges stay cleared. -/
structure Attempt {Y : Type} (remaining : Y → ℕ) (y : Y) where
  next : Y
  success : Bool
  progress : remaining next + (if success then 1 else 0) ≤ remaining y

/-- A truncated, history-dependent clearing phase. Its law may be fitted-data
dependent; the lower bound on the success probability is under the true model. -/
structure Clearing (Y W : Type) where
  remaining : Y → ℕ
  attempt : (y : Y) → 0 < remaining y → Law (Attempt remaining y)
  reward : Y → ℝ
  ready : (y : Y) → remaining y = 0 → W

def HasHazard {Y W : Type} (clear : Clearing Y W) (p : ℝ) : Prop :=
  ∀ y (hy : 0 < clear.remaining y), p ≤ probability (clear.attempt y hy) (fun u => u.success = true)

/-- Sequential clearing at true Markov rows. Its state may include every
observed label and the remaining queue. A successful newly observed state
removes the current edge; progress is pathwise, even at the horizon. -/
def testedClearing {E Y W : Type} {S : E → Type} (P : Kernel S)
    (left : Y → ℕ) (edge : Y → E) (prior : (y : Y) → Law (S (edge y))) (age : Y → ℕ)
    (bad : (e : E) → S e → Bool) (advance : (y : Y) → S (edge y) → Y)
    (progress : ∀ y x, 0 < left y →
      left (advance y x) + (if bad (edge y) x then 1 else 0) ≤ left y)
    (pay : Y → ℝ) (ready : (y : Y) → left y = 0 → W) : Clearing Y W where
  remaining := left
  attempt y hy := (predict (P (edge y)) (prior y) (age y)).map fun x =>
    ⟨advance y x,bad (edge y) x,progress y x hy⟩
  reward := pay
  ready := ready

/-- Expected slots spent initializing, truncated at the remaining budget. -/
def initSlots {Y W : Type} (clear : Clearing Y W) : ℕ → Y → ℝ
  | 0, _ => 0
  | L+1, y => if h : clear.remaining y = 0 then 0 else
    1 + (clear.attempt y (Nat.pos_of_ne_zero h)).mean (fun u => initSlots clear L u.next)

def totalEarned {Y W : Type} (clear : Clearing Y W) (post : Model W Unit) : ℕ → Y → ℝ
  | 0, _ => 0
  | L+1, y => if h : clear.remaining y = 0 then
    blockReward post (fun _ => ()) (L+1) (clear.ready y h) else
    clear.reward y + (clear.attempt y (Nat.pos_of_ne_zero h)).mean
      (fun u => totalEarned clear post L u.next)

/-- Finite-horizon approximation regret from the preceding one-slot BPM
certificate. W is the initialized true scheduler state (including its virtual
labels and any retained-edge bookkeeping); its corrected potential includes
the difference between observed and previously charged rewards. -/
def LearnedBlockRegret : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Edge m n → Type) [∀ e, Fintype (S e)] [∀ e, Nonempty (S e)]
    [∀ e, DecidableEq (S e)] (D T q c : ℕ), (∀ e, Fintype.card (S e) ≤ D) →
    ∀ (P : Kernel S) (prior : (e : Edge m n) → Law (S e)) (r : (e : Edge m n) → S e → ℝ)
      (fit : Data S q → Kernel S) (p₀ ρ δ ξ : ℝ), 0 < p₀ → 0 ≤ ρ → ρ < 1 →
      0 < δ → δ < 1 → 0 ≤ ξ →
      (∀ e x a, p₀ ≤ probability (P e x) (· = a)) →
      (∀ ω e x y, TVLe (fit ω e x) (fit ω e y) ρ) → (∀ e, UnitTest (r e)) →
      (∀ ω b, RowsWithin (rawRows q ω) (rowProb P) b →
        RowsWithin (rawRows q ω) (rowProb (fit ω)) b) →
      n*(q+1) ≤ T →
      let X := Real.log (4*(Fintype.card (Edge m n) : ℝ)*D/δ)
      32*p₀⁻¹*X ≤ q →
      let Λ := (1-ρ)⁻¹
      let E := (Fintype.card (Edge m n) : ℝ)
      let B := E*Λ
      let β := 12*Real.sqrt ((D+X)/(p₀*q))
      let p := informationModel (design prior r) P
      ∀ (sp : Solution p) (v : Horizon.Optimum (CCM.horizonModel p)), SpanAtMost sp.bias B →
      ∀ (Y W : Data S q → Type)
        (clear : (ω : Data S q) → Clearing (Y ω) (W ω))
        (start : (ω : Data S q) → Y ω) (post : (ω : Data S q) → Model (W ω) Unit)
        (φ : (ω : Data S q) → W ω → ℝ),
        (∀ ω, (clear ω).remaining (start ω) ≤ Fintype.card (Edge m n)) →
        (∀ ω, HasHazard (clear ω) p₀) →
        (∀ ω y, 0 ≤ (clear ω).reward y) → (∀ ω w, 0 ≤ (post ω).reward w ()) →
        (∀ ω, SpanAtMost (φ ω) (E*(2+2/p₀))) →
        (∀ ω (u : ℝ), 0 ≤ u →
          (∀ e (μ : Law (S e)) y, TVLe (predict (P e) μ y) (predict (fit ω e) μ (min y c)) u) →
          ∀ w, sp.gain/3 - m*u*((1+Λ)/3+1/p₀) - 4*ξ/3 + φ ω w ≤
            score (post ω) (φ ω) w ()) →
        (∀ ω, initSlots (clear ω) (T-n*(q+1)) (start ω) ≤ E/p₀) ∧
        v.value T (fun _ => .unseen 0)/3 -
          (explorationLaw hmn q P prior).mean (fun ω => explorationReward r q ω +
            totalEarned (clear ω) (post ω) (T-n*(q+1)) (start ω)) ≤
        m*T*((1+Λ)/3+1/p₀)*(Λ*β+ρ^c) + 4*T*ξ/3 +
        (m*n*(q+1)+B+m*E/p₀)/3 + E*(2+2/p₀) + δ*m*T

 /-- Explicit tuning of every term in the finite redraw regret budget. Here
 M is matching size, N is cover length and E is the number of edges. -/
def TunedRedrawBudget : Prop :=
  ∀ (M N E D p₀ ρ : ℝ) (T c : ℕ), 0 < M → 0 < N → 1 ≤ E → 1 ≤ D →
    0 < p₀ → 0 ≤ ρ → ρ < 1 → 1 < T → ρ^c ≤ (T : ℝ)⁻¹ →
    let δ := (T : ℝ)⁻¹
    let X := Real.log (4*E*D/δ)
    let Λ := (1-ρ)⁻¹
    let C := (1+Λ)/3+1/p₀
    let a := M*N/3
    let b := 12*M*C*Λ*Real.sqrt ((D+X)/p₀)
    let qmin := ⌈32*p₀⁻¹*X⌉₊
    let q := explorationChoice a b T qmin
    let β := 12*Real.sqrt ((D+X)/(p₀*q))
    32*p₀⁻¹*X ≤ q ∧ 0 < q ∧
      M*T*C*(Λ*β+ρ^c)+4*T*δ/3+(M*N*(q+1)+E*Λ+M*E/p₀)/3+E*(2+2/p₀)+δ*M*T ≤
        2*(a*b^2)^(1/3 : ℝ)*(T : ℝ)^(2/3 : ℝ)+a*(qmin+2)+M*C+4/3+
        (E*Λ+M*E/p₀)/3+E*(2+2/p₀)+M

end
end RestlessMatchings.RedrawRegret
