# Detailed proof edition

The detailed edition builds to 38 pages locally. See the [editing plan](EXPOSITION.md) for the derivations and checks by section. The linked guide on page 2 leads to each statement. The eight-page WiOpt edition shares both authors, all 13 results and the sharper constants. It gives shorter proofs and summarizes the scaling plot in prose.

## Manuscript and Lean crosswalk

Page numbers refer to the start of each statement. The proof links open the detailed derivations. The final column identifies the corresponding Lean statement or theorem. These links record a source comparison. They do not certify every step of the new exposition.

| WiOpt | Long | Result and proof | Corresponding Lean source |
| --- | --- | --- | --- |
| 3 | 6 | [Lemma 1 · uniform transition estimation](proofs/estimate.tex) | [UniformTransitionEstimation](../lean-proofs/Statements/UniformEstimation.lean) |
| 3 | 8 | [Lemma 2 · prediction and matching tensorization](proofs/predict.tex) | [PredictionAndMatching](../lean-proofs/Statements/Prediction.lean) |
| 3 | 10 | [Lemma 3 · observation-indexed bias span](proofs/span.tex) | [ObservationIndexedBiasSpan](../lean-proofs/Statements/AverageSpan.lean) |
| 4 | 13 | [Lemma 4 · componentwise perturbation](proofs/perturb.tex) | [ComponentwiseBiasPerturbation](../lean-proofs/Statements/BiasPerturbation.lean) |
| 4 | 14 | [Lemma 5 · plug-in policy transfer](proofs/transfer.tex) | [TransferStatement](../lean-proofs/Statements/Planning.lean) |
| 4 | 14 | [Theorem 1 · strong regret](proofs/regret.tex) | [OracleRegretBounds](../lean-proofs/Statements/OracleRegret.lean) |
| 4 | 16 | [Corollary 1 · finite planner](proofs/finite.tex) | [FinitePlannerCorollary](../lean-proofs/Statements/CappedRegret.lean) |
| 5 | 20 | [Lemma 6 · local thresholds](proofs/threshold.tex) | [LocalThresholdStatement](../lean-proofs/Statements/Thresholds.lean) |
| 5 | 22 | [Theorem 2 · balanced-price matching](proofs/bpm.tex) | [nativeBPM](../lean-proofs/solver-audit/SolverAudit/NativeBPM.lean) |
| 6 | 25 | [Lemma 7 · certificate transfer](proofs/certificate.tex) | [BPMCertificateStatement](../lean-proofs/Statements/BPMCertificate.lean) |
| 6 | 27 | [Proposition 1 · redraw characterization](proofs/character.tex) | [PaperRedrawCharacterization](../lean-proofs/Statements/Redraw.lean) |
| 6 | 28 | [Theorem 3 · efficient learning](proofs/redraw.tex) | [nativeLearner](../lean-proofs/solver-audit/SolverAudit/NativeLearner.lean) |
| 7 | 33 | [Proposition 2 · approximate planning](proofs/planning.tex) | [RandomizedPlanningStatement](../lean-proofs/Statements/RandomizedPlanning.lean) · [proof](../lean-proofs/Proofs/RandomizedPlanning.lean) |

## Comparison with Mevan’s notes

The December 22 ten-page notes run through Theorem 1. The paper retains its own numbering so that the Lean crosswalk stays stable. Notes 1–4 correspond to Preliminary Lemmas 1–4. Notes 5–9 correspond to manuscript Lemmas 1–5. The average-reward equation is introduced in the oracle section before the proof sequence.

The paper now separates the TV test-function inequality, numbers the one-edge bias bound, gives the two-bias supremum with its full domain, and reconstructs the product laws at the point of use. Theorem 1 states the integer confidence threshold and exploration rule. The paper retains its conditional expectation calculation, auxiliary horizon, and feasibility argument. The remaining changes are manuscript exposition. The Lean files have not changed.

## Mathematical review

- Lemma 1 uses conditional interval length one and a one-sided union over all subsets, which includes complements. The paper derives a sample coefficient of 16 and a radius coefficient of 4. The archived bound uses 32 and 12. The separate Lean refinement proves [the sharper estimate](../lean-proofs/Proofs/SharpEstimation.lean) and [the corresponding regret bounds](../lean-proofs/Proofs/SharpRegret.lean), including the optimized coefficient 8. Lean uses both signs in the subset union and absorbs the extra factor using the state-count term.
- Lemma 3 explicitly gives finite-horizon sensitivity for any set of differing labels and a two-sided bridge. The lower bridge follows by evaluating the maximizing selector. The archived average-span contract includes a selector rollout bound and an optimal upper bound. The detailed adaptive coupling and diagonal limit are manuscript arguments.
- Lemmas 4–5 keep the single-edge oscillation separate from the global span. Theorem 1 compares the conditional learner return with a fixed oracle value. It does not condition the oracle on the learner's data. The two error terms account separately for deployment and gain comparison.
- The restart discussion distinguishes the original untuned schedule, which gives a square-root logarithm, from the logarithmically adjusted schedule, which gives the cube-root logarithm. The optimized fixed-horizon result is unchanged.
- Theorem 2 requires the designated conditional observation law to survive completion. The price residual is relative to total edge price. Its additive form remains valid at zero total price. Lemma 7 first transfers the benchmark and then the reset potential. Theorem 3 uses the physical semigroup for ignored observations, never the truncated table.
- Proposition 1 treats the singleton case separately before the off-diagonal argument. Proposition 2 explicitly averages over stationary randomized actions. The [randomized theorem](../lean-proofs/Proofs/RandomizedPlanning.lean) permits a separate action distribution at each label and assumes only the averaged Poisson equation. Its point-mass specialization recovers the original recursion. The archived deterministic receipt remains attached to its original statement.
- The optimism argument allows an approximate maximizer when attainment is unavailable. The numerical example now derives the binary edge formula and the endpoint allowance for a finite horizon.

## Reproduction and scope

Run the following from this directory with the repository's TeX dependencies.

```sh
export SOURCE_DATE_EPOCH=1797500000
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex extended.tex
```

The revised local builds produced 8 and 38 pages. Both editions now state projection attainment, conditional observation laws, the LP domains, and the one-step scope of the transfer certificate. The long edition had no unresolved references, missing citations or overfull boxes. All 13 result links in the guide reached the statement pages in the table. Page numbers can vary with the TeX installation.

The exploration optimizer, rounding inequality and age cap were checked on 120 parameter combinations. The relative and additive pricing bounds were checked on 24 cases including zero total price. These are arithmetic checks, not new simulation runs.

## Independent review and numerical checks

Three independent readings covered the full manuscript. They emphasized the occupation relaxation and balanced prices, transfer and pricing complexity, and consistency across proofs, experiments and editions. The principal bounds were retained. The review found a missing projection assumption and an overbroad computation claim. Both editions now separate counting, projection, exact planning and the polynomial redraw construction. The clearing time is random, and the complexity bound concerns preprocessing and individual scheduling decisions.

The occupation variables are nonnegative, the time and vertex prices are nonnegative, and the state potentials are free. Theorem 2 uses an upper limit for the finite-horizon benchmark and a lower limit for the scheduler. Lemma 7 transfers conditional previous-state charge plus expected drift at each initialized decision. Theorem 3 uses a residual at most the prescribed tolerance. The restarted bound charges every initial epoch that fails either the cover or confidence test.

The [reproduction notes](BUILD.md) distinguish the empirical budget from the theoretical budget. The three experiment programs were rerun. The exact rational check uses the stored binary64 inputs, including the proposed prices, and repairs the worst deficit across 4,944 inequalities. The numerical rewards remain Monte Carlo estimates. The numerical checks are separate from the Lean verification.

## Earlier numerical evidence

The earlier edition reported the following check. The binary pricing expression agreed within 1e-7 with 100 direct two-variable LP solves using SciPy HiGHS, NumPy seed 781, caps from 1 through 50, redraw probabilities from 0.01 to 0.99, persistence from 0 to 0.99 and activation prices from 0 to 1.3. This is a numerical consistency check.

The [archived Proof Rosetta manifest](../lean-proofs/project.json) retains its source hashes and pagination for a786931. This edition does not replace the verified snapshot. The Sharp modules extend the original contracts separately. The interactive simulator uses a smaller instance and leaves the reported experiments unchanged.
