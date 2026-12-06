# Restless Matchings · Proof Rosetta

The [reader](https://anrgusc.github.io/restless-matchings/) maps the 13 numbered results in the long manuscript to source passages, dependencies and Lean files. The [dashboard](https://anrgusc.github.io/restless-matchings/progress.html) distinguishes completed paper contracts, checked parts and work in progress. The site hosts the latest [short paper](https://anrgusc.github.io/restless-matchings/latest/short.pdf) and [long paper](https://anrgusc.github.io/restless-matchings/latest/long.pdf). Page references inside the reader open the edition used to check the proofs.

## Check the Lean source

For Theorem 2, the author specified that total vertex imbalance is measured relative to total edge price. Writing the vertex residuals as `rᵥ` and total edge price as `B`, the proof uses `∑ᵥ |rᵥ| ≤ η B`. At zero total price this requires every vertex residual to vanish.

The corrected edition requires a full completion to preserve the conditional law of the designated observations. The [two-edge example](padding.md) explains why this hypothesis matters and links the proof for autonomous Markov channels.

The computational proof notes identify the pricing, threshold and learning routines used by each theorem and the input sizes governing their costs. The native proofs use the same rational LP engine for pricing and fitting. [Computational proof notes](complexity.md) · [Native proofs and reproduction instructions](solver-audit/README.md)

The two top-level declarations checked by the native toolchain are `nativeBPM` for balanced-price matching and `nativeLearner` for learning persistent-redraw channels. Each combines the manuscript guarantee with the cost of executing its policy. [Theorem 2](solver-audit/SolverAudit/NativeBPM.lean) · [Theorem 3](solver-audit/SolverAudit/NativeLearner.lean)

Run these commands from this directory with Elan installed. The toolchain file selects Lean 4.27.0 and the Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
```

The modules in `Statements/` define the propositions. Modules in `Proofs/` derive them. The small files in `Contracts/` import individual proof modules for independent type and transitive-axiom audits. The [verification runs](https://github.com/ANRGUSC/restless-matchings/actions/workflows/verify-lean.yml) retain a compiler transcript and a separate receipt for each contract that passes. Each published claim has an explicit correspondence note identifying the definitions and assumptions it uses.

## Render the site

From the repository root, use the renderer revision pinned in the Pages workflow.

```sh
git clone https://github.com/ANRGUSC/proof-rosetta.git tmp/proof-atlas
git -C tmp/proof-atlas checkout 48ab4a8f1ba60d70d38ab2da83595c20667c278e
python lean-proofs/build_site.py tmp/proof-atlas
python -m http.server --bind 127.0.0.1 --directory lean-proofs/dist
```

The atlas is bound to the [clarified manuscript](manuscript/a786931/) at source commit `a786931`. The renderer checks the source hashes in `project.json`. For a new edition, review the claim inventory, page numbers and affected proofs before updating those hashes. CI applies `atlas-lean427.patch` to the pinned renderer's metadata inspector to recognize theorem declarations using Lean 4.27's constructor.
