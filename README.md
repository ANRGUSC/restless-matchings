# Learning Restless Matchings

[![cLEANsheet Static: Gold](https://img.shields.io/badge/cLEANsheet_Static-Gold-D4AF37?style=flat-square)](https://anrgusc.github.io/cLEANsheet/?repo=ANRGUSC%2Frestless-matchings&ref=72be785b9c362a2ef70aa24a30fa3ade5138b293&subdir=lean-proofs) [Audit reports](https://anrgusc.github.io/restless-matchings/cleansheet/)

LaTeX source for *Learning Restless Matchings: Dynamic-Oracle Regret and Efficient Approximation* by Bhaskar Krishnamachari and Mevan Wijewardena.

**[Try the simulator](https://anrgusc.github.io/restless-matchings/demo/)** in a browser. It runs 32 paired trials automatically. Change persistence, horizon or seed, share a run or download its CSV. This two-user example illustrates the binary protocol. For the paper's experiments, see [replication instructions](wiopt2027/BUILD.md). To run offline, open `lean-proofs/demo/index.html` from a checkout.

The [detailed proof edition](wiopt2027/PROOF-AUDIT.md) includes a page guide, the 13 proof-to-Lean mappings and notes on the sharper estimates. Build `wiopt2027/extended.tex` on this branch to read the expanded arguments. The published PDFs below follow the main branch.

The [mathematical tutorial](wiopt2027/mathematical-tutorial.md) works from a two-user scheduling example through the estimation, regret, and balanced-price proofs. It includes a short probability refresher, worked calculations, and readings for each technique.

The [public Proof Rosetta site](https://anrgusc.github.io/restless-matchings/) links all 13 numbered results to their manuscript pages. Open the [verification dashboard](https://anrgusc.github.io/restless-matchings/progress.html) for the status and evidence for each result. The [Lean project](lean-proofs/) contains the independent statements, proofs and reproducible checks.

| Edition | Entry point | Contents |
| --- | --- | --- |
| Short | [main.tex](wiopt2027/main.tex) | WiOpt 2027 edition, 8 pages including references |
| Long | [extended.tex](wiopt2027/extended.tex) | Detailed edition with a [section-by-section exposition plan](wiopt2027/EXPOSITION.md), proofs, replication details and appendices |

Read the latest [short PDF](https://anrgusc.github.io/restless-matchings/latest/short.pdf) or [long PDF](https://anrgusc.github.io/restless-matchings/latest/long.pdf) on the project site. A successful build of `main` publishes both files. The [PDF branch](https://github.com/ANRGUSC/restless-matchings/tree/pdfs) also retains the compiled editions.

## Single-column arXiv edition

Build [arxiv.tex](wiopt2027/arxiv.tex) and use the [packaging instructions](wiopt2027/BUILD.md) to include the three ancillary programs. The [randomized Proposition 2 proof](lean-proofs/Proofs/RandomizedPlanning.lean) extends the archived deterministic result.

## Compile locally

With pdfLaTeX, BibTeX, and latexmk installed, run these commands from the repository root.

```sh
cd wiopt2027
latexmk -pdf -halt-on-error main.tex extended.tex
```

The outputs are `wiopt2027/main.pdf` (short) and `wiopt2027/extended.pdf` (long). Both editions use the same main text and bibliography. The [proof files](wiopt2027/proofs/) and [appendices](wiopt2027/additional.tex) are exclusive to the long edition. The figure is included in the repository. To regenerate it or reproduce the numerical experiments, see the [experiment instructions](wiopt2027/BUILD.md).

## Download PDFs from GitHub

Each push and pull request builds both editions. Open **Actions → Build paper PDFs**, select the run for your commit, and download **restless-matchings-pdfs** under **Artifacts**. The archive contains `restless-matchings-short.pdf` and `restless-matchings-long.pdf`. You can also rebuild from the workflow’s **Run workflow** menu.

## Contributing

We welcome contributions, including AI-assisted work. See [CONTRIBUTING.md](CONTRIBUTING.md) for project-specific starting points and review guidelines.

## License

The [BSD 3-Clause License](LICENSE) covers original code, including Lean proofs. Manuscripts, publications, data, and third-party material are excluded and retain their existing terms.
