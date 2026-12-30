# Build and reproduce

Run these commands inside this directory. All three editions share main.tex.

    latexmk -pdf main.tex
    latexmk -pdf extended.tex
    latexmk -pdf arxiv.tex
    python3 package_arxiv.py

The extended and arXiv editions include the full proofs and appendices.
The arXiv entry point uses a single column. Run the packager after compiling
to bundle the TeX source with its embedded bibliography, the figure and the
three scripts, license and instructions under anc/. To test the archive,
extract Restless-Matchings-arXiv.tar.gz in a fresh directory and run
pdflatex on main.tex three times there. The main.tex in the repository is
the WiOpt entry point.

To reproduce the numerical calculations with Python 3, NumPy and Matplotlib:

    python experiments/oracle.py
    python experiments/review.py

The second command prints the policy results and uncertainty estimates and
regenerates experiments/regret.pdf. Seeds and tie-breaking rules are in the
script. The original eight-slot oracle uses rational arithmetic; the longer
horizons use double-precision backward induction without age truncation.

The heterogeneous K4,6 experiment requires NumPy and SciPy. Run

    OPENBLAS_NUM_THREADS=1 python experiments/heterogeneous.py

It reports the true-model LP bounds, paired policy rewards, Monte Carlo
standard errors and median planning and scheduling times. Timings depend on
the machine and solver versions.

## Interpreting the reproduction

| Program | What to compare | Reference result |
| --- | --- | --- |
| oracle.py | Eight slots at stay probabilities 0.5, 0.7 and 0.9 | 8, 8.77524948 and 9.80805294 expected successes |
| review.py | Cumulative regret at 1,024 slots on the two small graphs | 35.50104 and 72.19834 |
| heterogeneous.py | Mean successes per slot over 32 shared paths | BPM 2.485451, fitted myopic 2.610916, CLRMR 1.690445 |

Both scripts implement the CLRMR index in Algorithm 1 of Gai, Krishnamachari and Liu (SECON 2012). The clock starts at one and advances once per sampled slot. Each edge contributes its sample mean plus sqrt(2 log(clock) / count). On K2,2 each matching has two equally sampled edges, so its summed index includes two bonuses. The corrected K2,2 CLRMR reward is 1.010841 per slot at T = 1024. The paired BPM advantage over CLRMR on K4,6 is 0.795006 with standard error 0.023821.

The small runs use special estimators. The two-by-two experiment pools 4q binary stay indicators and selects the nearest grid value. The two-by-three experiment estimates each mean from q independent samples and integrates out the cover reward. The fitted log–log slopes 0.6313 and 0.6196 summarize five horizons.

The four-by-six run uses seed 781 for the model, 78 transitions per edge, cap 204 and price residual at most 1/4096. The six blocks take 474 slots. Theorem 3's logarithmic budget would use 183 transitions per edge. The paired advantage of fitted myopic over BPM is 0.125465 per slot with standard error 0.011124. Calculate this difference before rounding the means. Timings in the paper describe the original machine.

## Check only the upper bound

From this directory run

    python -c "from experiments.heterogeneous import upper; print(upper())"

HiGHS proposes vertex prices, edge time prices and potential differences. The verifier converts these and the stored channel parameters to exact fractions, checks nonnegativity, and computes the maximum positive deficit over 24 edges. Each has one good constraint, 204 bad constraints and a tail constraint covering all later ages. Raising every time price by the maximum deficit restores feasibility because each age is at least one. The program fails if the repaired average cost exceeds 3.21490 or the finite-horizon bound exceeds 3.23528. The reference run gave a deficit of about 1.11424e-15 and a finite bound of 3.2352712480. Solver versions can return different feasible prices.

The fraction check certifies a feasible dual bound for these stored model parameters. It does not certify solver optimality, sampling precision or the regret theorem.
