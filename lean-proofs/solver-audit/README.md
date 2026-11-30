# Rational LP solver audit

This audit checks the exact rational linear-programming solver used by the
bit-complexity analysis. The external proof pins Lean 4.34.1. The main paper
atlas pins Lean 4.27.0. Both builds use the same paper definitions for the two
input matrices, their objectives and the meaning of their returned solutions.

The audit applies one fixed rational RAM program to the edge-pricing LP and
the empirical redraw-fitting LP. For positive candidate ages, rewards at
most one and a nonnegative charge, it returns an optimal edge value and
attaining state potentials. For a nonempty state space and a true regular
real redraw model, it returns a fit optimal among all regular real
alternatives. The execution bounds cover instruction counts, the size of
every stored rational and every indirect address. Binary simulation and the
cost of the surrounding planners require further proofs.

To reproduce on Linux, install Git, Python 3 and Elan, then choose an empty
build directory on a drive with room for the Mathlib cache. From the
repository root, run

```bash
build_dir=/var/tmp/restless-lp-audit
python3 lean-proofs/solver-audit/prepare.py "$build_dir"
(cd "$build_dir" && lake exe cache get Mathlib)
python3 lean-proofs/solver-audit/check.py "$build_dir"
```

Setup retrieves the solver from its pinned source revision and uses the
corresponding Mathlib revision, Hex dependencies and HexBareiss compatibility
patch. The final check builds the implementation and the two application
proofs, then checks the transitive axiom reports of the optimizer and the
application theorem. [Pinned optimizer](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Optimization.lean) · [Paper application theorem](Audit.lean)
