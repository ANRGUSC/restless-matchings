"""Bundle the built single-column paper and its replication programs for arXiv."""
from io import BytesIO
from pathlib import Path
import re
import tarfile

ROOT = Path(__file__).resolve().parent


def expand(name):
    """Inline local TeX inputs so the submission has a single entry point."""
    source = (ROOT / name).read_text(encoding="utf-8")
    return re.sub(r"\\input\{([^}]+)\}", lambda m: expand(m[1] + ".tex").removesuffix("\n"), source)


def package():
    bbl = ROOT / "arxiv.bbl"
    if not bbl.exists() or bbl.stat().st_mtime < (ROOT / "references.bib").stat().st_mtime:
        raise SystemExit("Run latexmk -pdf arxiv.tex to refresh the bibliography.")
    source = expand("arxiv.tex")
    # Keep only the article class visible to automatic submission scanners.
    source = source.replace(r"\documentclass[conference,letterpaper,10pt]{IEEEtran}", "")
    marker = "\\bibliographystyle{IEEE}\n\\bibliography{references}"
    if source.count(marker) != 1:
        raise ValueError("Cannot locate the paper bibliography")
    source = source.replace(marker, bbl.read_text(encoding="utf-8"))
    files = {
        "experiments/regret.pdf": ROOT / "experiments/regret.pdf",
        "anc/README.txt": ROOT / "REPLICATION.txt",
        "anc/LICENSE": ROOT.parent / "LICENSE",
    }
    for name in ("oracle.py", "review.py", "heterogeneous.py"):
        files["anc/" + name] = ROOT / "experiments" / name
    with tarfile.open(ROOT / "Restless-Matchings-arXiv.tar.gz", "w:gz") as archive:
        for name, data in [("main.tex", source.encode())] + [
            (name, path.read_bytes()) for name, path in files.items()
        ]:
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            archive.addfile(entry, BytesIO(data))


if __name__ == "__main__":
    package()
