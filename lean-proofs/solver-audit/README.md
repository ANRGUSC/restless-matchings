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
alternatives. A finite Boolean-stack machine simulates every RAM instruction,
including indirect memory access, exact rational arithmetic and comparisons.
It initializes both register banks and serializes the optimal primal and
dual vectors. One polynomial in the row count, column count and total rational
input bits bounds the number of Boolean-stack steps on either LP.
[Binary runtime theorem](SolverAudit/BinarySolver.lean)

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
patch. The final check builds the implementation and checks the transitive
axiom reports for the optimizer, its applications to the paper and the
binary machine. [Pinned optimizer](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Optimization.lean) · [Paper application theorems](Audit.lean)

## Reproduce a Proof Rosetta receipt

The independent specifications for [Theorem 2](SolverAudit/Statements/BPMStatement.lean)
and [Theorem 3](SolverAudit/Statements/NativeLearner.lean) name the programs whose costs
they bound. Their imports contain the program definitions and the supporting lemmas
needed to construct them. The proofs import these specifications and apply the pinned
optimizer. Proof Rosetta checks the full import boundary, including the
[vendored interface modules](statement-vendor-modules.txt) that are built inside the native
Lake package.

Prepare the Linux build directory using the commands above and check out
the Proof Rosetta revision used by GitHub Pages. From the repository root,
run the auditor on the complete balanced-price and persistent-redraw theorems.

```sh
git clone https://github.com/ANRGUSC/proof-rosetta.git tmp/proof-atlas
git -C tmp/proof-atlas checkout 48ab4a8f1ba60d70d38ab2da83595c20667c278e
python3 lean-proofs/solver-audit/audit_claims.py "$build_dir" tmp/proof-atlas \
    /tmp/restless-proof-receipts thm-gmsmatching thm-redraw
```

The receipt records the exact proposition, declaration, transitive axioms
and hashes of the imported source files. The native propositions refer to
the programs whose running time they bound. Their definitions and code can
be inspected together in the statement review. The independent paper
contracts and their verification records use the manuscript's Lean 4.27
package.

The native audit reconstructs the upstream HexBareiss compatibility patch
as a reproducible Git commit in its own package. Pages reconstructs the
same dependency lock and source files before it renders the receipt.
