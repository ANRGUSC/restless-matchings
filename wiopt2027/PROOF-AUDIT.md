# Detailed proof edition

This edition expands the 14-page long paper at bd0812e into 36 pages. The linked guide on page 2 leads to each statement. The nine-page conference edition still uses its original text. The shared source selects the new files only for the long edition.

## Manuscript and Lean crosswalk

Pages refer to the start of a statement in the compiled detailed edition. Each link in the second column opens its expanded argument. The last column points to the corresponding repository statement or native theorem. These links record a source comparison. They do not certify every step of the new exposition.

| Page | Result and proof | Corresponding Lean source |
| --- | --- | --- |
| 6 | [Lemma 1 · uniform transition estimation](proofs/estimate.tex) | [UniformTransitionEstimation](../lean-proofs/Statements/UniformEstimation.lean) |
| 7 | [Lemma 2 · prediction and matching tensorization](proofs/predict.tex) | [PredictionAndMatching](../lean-proofs/Statements/Prediction.lean) |
| 9 | [Lemma 3 · observation-indexed bias span](proofs/span.tex) | [ObservationIndexedBiasSpan](../lean-proofs/Statements/AverageSpan.lean) |
| 12 | [Lemma 4 · componentwise perturbation](proofs/perturb.tex) | [ComponentwiseBiasPerturbation](../lean-proofs/Statements/BiasPerturbation.lean) |
| 13 | [Lemma 5 · plug-in policy transfer](proofs/transfer.tex) | [TransferStatement](../lean-proofs/Statements/Planning.lean) |
| 14 | [Theorem 1 · strong regret](proofs/regret.tex) | [OracleRegretBounds](../lean-proofs/Statements/OracleRegret.lean) |
| 15 | [Corollary 1 · finite planner](proofs/finite.tex) | [FinitePlannerCorollary](../lean-proofs/Statements/CappedRegret.lean) |
| 19 | [Lemma 6 · local thresholds](proofs/threshold.tex) | [LocalThresholdStatement](../lean-proofs/Statements/Thresholds.lean) |
| 20 | [Theorem 2 · balanced-price matching](proofs/bpm.tex) | [nativeBPM](../lean-proofs/solver-audit/SolverAudit/NativeBPM.lean) |
| 23 | [Lemma 7 · certificate transfer](proofs/certificate.tex) | [BPMCertificateStatement](../lean-proofs/Statements/BPMCertificate.lean) |
| 25 | [Proposition 1 · redraw characterization](proofs/character.tex) | [PaperRedrawCharacterization](../lean-proofs/Statements/Redraw.lean) |
| 26 | [Theorem 3 · efficient learning](proofs/redraw.tex) | [nativeLearner](../lean-proofs/solver-audit/SolverAudit/NativeLearner.lean) |
| 31 | [Proposition 2 · approximate planning](proofs/planning.tex) | [ApproximatePlanningStatement](../lean-proofs/Statements/Planning.lean) |

## Comparison with Mevan’s notes

The seven-page PDF was re-typeset in LaTeX. The three preliminary results are followed by manuscript Lemmas 1–3. All 47 numbered equations appear in their original order as equations 16–62. Add 15 to a number in the notes to locate it in this edition. In particular, the signed-vector contraction and telescoping product proof appear on pages 7–9. The virtual and real policy construction, the discounted comparison and both finite-horizon bounds appear on pages 9–12.

The transcription retains the reasoning and wording with corrections to punctuation, typographical errors and equation references. The conditional Hoeffding proof is an addition. In the coupling, the random seed explicitly supplies independent draws for the simulation and the policy. The unobserved label retains elapsed time so the initial law can be propagated. The statements of the estimation, prediction and span lemmas now display the explicit bounds from the notes. Theorem 1 uses the corresponding numerical coefficients. The remaining proofs are new exposition.

## Mathematical review

- Mevan's seven-page notes end after the observation-indexed bias span. The first three results in the notes appear as separately numbered [preliminary lemmas](proofs/tools.tex). The next three correspond to manuscript Lemmas 1–3. The conditional Hoeffding proof fills in a statement supplied without proof.
- Lemma 1 uses conditional interval length one and a one-sided union over all subsets, which includes complements. The paper derives a sample coefficient of 16 and a radius coefficient of 4. The archived bound uses 32 and 12. The separate Lean refinement proves [the sharper estimate](../lean-proofs/Proofs/SharpEstimation.lean) and [the corresponding regret bounds](../lean-proofs/Proofs/SharpRegret.lean), including the optimized coefficient 8. Lean uses both signs in the subset union and absorbs the extra factor using the state-count term.
- Lemma 3 explicitly gives finite-horizon sensitivity for any set of differing labels and a two-sided bridge. The lower bridge follows by evaluating the maximizing selector. The archived average-span contract includes a selector rollout bound and an optimal upper bound. The detailed adaptive coupling and diagonal limit are manuscript arguments.
- Lemmas 4–5 keep the single-edge oscillation separate from the global span. Theorem 1 compares the conditional learner return with a fixed oracle value. It does not condition the oracle on the learner's data. The two error terms account separately for deployment and gain comparison.
- The restart discussion distinguishes the original untuned schedule, which gives a square-root logarithm, from the logarithmically adjusted schedule, which gives the cube-root logarithm. The optimized fixed-horizon result is unchanged.
- Theorem 2 requires the designated conditional observation law to survive completion. The price residual is relative to total edge price. Its additive form remains valid at zero total price. Lemma 7 first transfers the benchmark and then the reset potential. Theorem 3 uses the physical semigroup for ignored observations, never the truncated table.
- Proposition 1 uses the standing assumption of at least two states. Proposition 2 explicitly averages over stationary randomized actions. The named Lean contract takes a deterministic selector. The extension follows by convex averaging in the paper.
- The optimism argument allows an approximate maximizer when attainment is unavailable. The numerical example now derives the binary edge formula and the endpoint allowance for a finite horizon.

## Reproduction and scope

Run the following from this directory with the repository's TeX dependencies.

```sh
export SOURCE_DATE_EPOCH=1797500000
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex extended.tex
```

A clean build from the committed manuscript reproduced both PDFs locally. With the same engine, directory and fixed epoch, the conference PDF before and after was byte-identical. Its SHA-256 was `3dcb92dcebf46896ad18f3c28637b9774b4b174993a3d7bedce32b1a86c01abb`. The long PDF SHA-256 was `e385cc9da68f2379a26645113dd0ea3cd8e3e01bed08e9db2fbd7ababa63caac`. Other TeX installations can change byte hashes and pagination.

The long build had no unresolved references, missing citations or overfull boxes. All 13 linked statement pages matched the auxiliary labels. The binary pricing expression agreed within 1e-7 with 100 direct two-variable LP solves using SciPy HiGHS, NumPy seed 781, caps from 1 through 50, redraw probabilities from 0.01 to 0.99, persistence from 0 to 0.99 and activation prices from 0 to 1.3. This is a numerical consistency check.

The [archived Proof Rosetta manifest](../lean-proofs/project.json) retains its source hashes and pagination for a786931. This edition does not replace the verified snapshot. The Sharp modules extend the original contracts separately. The interactive simulator uses a smaller instance and leaves the reported experiments unchanged.
