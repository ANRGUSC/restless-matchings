import Statements.CostedLPBridge

namespace RestlessMatchings.RedrawRegret
open RedrawFit CostedLP

/-- A concrete rational vector and its dual certificate for the learner's
fitting LP at the supplied data. -/
structure CertifiedFitVector {S : Type} [Fintype S] [DecidableEq S]
    (data : S → S → ℚ) (ρ p₀ : ℚ) where
  point : Var S → ℚ
  dual : Row S → ℚ
  optimal : OptimalOutput (fitMatrix data ρ p₀) (fitRhs data ρ p₀)
    (minimize radius) point dual

end RestlessMatchings.RedrawRegret
