# Build and reproduce

Run these commands inside this directory. The two editions share main.tex.

    latexmk -pdf main.tex
    latexmk -pdf extended.tex

The second entry point enables the additional proofs, replication notes and
appendices. The bibliography, graph, tables, introduction and related work
come from the same files in both editions.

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
