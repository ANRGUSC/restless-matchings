import Statements.Planning

namespace RestlessMatchings.Planning

open scoped BigOperators
noncomputable section

/-- The standard integer-endpoint representation of a finite-breakpoint age
function. Interpolation uses the neighboring integer endpoints. Beyond the
last piece the constant tail reuses its last endpoint and a shorter age. -/
structure ThresholdData (S D : Type) [Fintype S] where
  age : D → ℕ
  first : D
  first_age : age first = 1
  age_pos : ∀ d, 1 ≤ age d
  reward : S → ℝ
  factor : S → ℕ → ℝ
  factor_mono : ∀ i, MonotoneOn (factor i) (Set.Ici 1)
  factor_pos : ∀ i, 0 < factor i 1
  weight : S → S → ℝ
  weight_nonneg : ∀ i j, 0 ≤ weight i j
  connected : ∀ i j, Relation.ReflTransGen (fun k l => 0 < weight k l) i j
  endpoints : ∀ (i : S) (n : ℕ), 1 ≤ n → ∃ l u : D, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    (1 - θ) * age l + θ * age u ≤ (n : ℝ) ∧
    factor i n = (1 - θ) * factor i (age l) + θ * factor i (age u)

namespace ThresholdData

variable {S D : Type} [Fintype S]

def drift (K : ThresholdData S D) (v : S → ℝ) (i : S) : ℝ :=
  ∑ j, K.weight i j * (v j - v i)

def slack (K : ThresholdData S D) (c w : ℝ) (v : S → ℝ) (i : S) (n : ℕ) : ℝ :=
  c + (n : ℝ) * w - K.reward i - K.factor i n * K.drift v i

def Feasible (K : ThresholdData S D) (c w : ℝ) (v : S → ℝ) : Prop :=
  ∀ i n, 1 ≤ n → 0 ≤ K.slack c w v i n

/-- The minimum defining the excess value F(c), over all integer ages. -/
def Minimizes (K : ThresholdData S D) (c w : ℝ) : Prop :=
  IsLeast {h : ℝ | 0 ≤ h ∧ ∃ v, K.Feasible c h v} w

end ThresholdData

/-- Lemma “Local thresholds”. The witness is normalized by its minimum.
The threshold minimizes age among all tight candidate endpoints. -/
def LocalThresholdStatement : Prop :=
  ∀ {S D : Type} [Fintype S] [Fintype D] [Nonempty S]
    (K : ThresholdData S D) (c w : ℝ), 0 ≤ c → 0 < w → K.Minimizes c w →
    ∃ v : S → ℝ, (∀ i, 0 ≤ v i) ∧ (∃ i, v i = 0) ∧ K.Feasible c w v ∧
      ∀ i, ∃ t : D, K.slack c w v i (K.age t) = 0 ∧
        (∀ d, K.slack c w v i (K.age d) = 0 → K.age t ≤ K.age d) ∧
        (K.drift v i < 0 → K.age t = 1)

end
end RestlessMatchings.Planning
