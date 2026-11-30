import Proofs.RationalLP
import Proofs.RedrawLearning

namespace RestlessMatchings.RedrawRegret

/-- Unconditional statistical conclusion for the optimized redraw learner.
The rational fit is optimal over the real polyhedron and the rounded
prices yield the required finite-schedule residual. -/
theorem statisticalRedrawRegret : StatisticalRedrawRegret :=
  persistentRedrawLearning RedrawFit.rationalLPOptima

#print axioms statisticalRedrawRegret
end RestlessMatchings.RedrawRegret
