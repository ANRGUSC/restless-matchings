import Statements.LocalPriceLP

namespace RestlessMatchings.Planning.BPMRuntime
open scoped BigOperators

/-- One pass over a nonempty potential vector. -/
def minimumPotential {s : ℕ} (v : Fin (s+1) → ℚ) : ℚ :=
  (List.ofFn v).foldr min (v 0)

def normalizedPotential {s : ℕ} (v : Fin (s+1) → ℚ) (i : Fin (s+1)) : ℚ :=
  v i - minimumPotential v

/-- Evaluate the drift once per state, before testing its candidate ages. -/
def edgeDrift {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (v : Fin (s+1) → ℚ) (i : Fin (s+1)) : ℚ :=
  ∑ j, m.weight i j * (v j - v i)

/-- Return the least tight age and the number of candidate tests performed.
Candidate endpoints can arrive in any order and may have repeated ages. -/
def scanThresholds {D : Type} (age : D → ℕ) (tight : D → Bool) :
    List D → Option ℕ × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let (best, tests) := scanThresholds age tight xs
    (if tight x then some (min (age x) (best.getD (age x))) else best, tests+1)

def thresholdFromDrift {s d : ℕ} (m : LocalLP.Input (Fin (s+1)) (Fin d))
    (c w drift : ℚ) (i : Fin (s+1)) : Option ℕ × ℕ :=
  scanThresholds m.age (fun t => decide
    (c + (m.age t : ℚ)*w - m.reward i - m.switch i t * drift = 0)) (List.finRange d)

/-- Starting with any positive, optimal local LP output, normalization and
the rational row tests recover the paper's least tight age at every state.
The scan counts one rational equality test per candidate. -/
def ExtractsThresholds : Prop :=
  ∀ (s d : ℕ) (K : ThresholdData (Fin (s+1)) (Fin d))
    (m : LocalLP.Input (Fin (s+1)) (Fin d)) (c w : ℚ) (v : Fin (s+1) → ℚ),
    K.age = m.age → (∀ i, K.reward i = (m.reward i : ℝ)) →
    (∀ i t, K.factor i (K.age t) = (m.switch i t : ℝ)) →
    (∀ i j, K.weight i j = (m.weight i j : ℝ)) →
    0 < w → K.Minimizes c w → LocalLP.LPFeasible m c w (fun i => (v i : ℝ)) →
    let u := normalizedPotential v
    (∀ i, 0 ≤ u i) ∧ (∃ i, u i = 0) ∧ K.Feasible c w (fun i => (u i : ℝ)) ∧
      ∀ i, ∃ t : Fin d,
        thresholdFromDrift m c w (edgeDrift m u i) i = (some (K.age t), d) ∧
        K.slack c w (fun j => (u j : ℝ)) i (K.age t) = 0 ∧
        (∀ b, K.slack c w (fun j => (u j : ℝ)) i (K.age b) = 0 → K.age t ≤ K.age b) ∧
        (K.drift (fun j => (u j : ℝ)) i < 0 → K.age t = 1)

end RestlessMatchings.Planning.BPMRuntime
