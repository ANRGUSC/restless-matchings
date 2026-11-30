"""Materialize the solver's pinned source tree for Proof Atlas.

The native solver and the manuscript share Lean sources but use different
toolchains. Atlas hashes actual files inside each package. This view copies
the audited source files and reuses the prepared native dependency cache.
"""

import argparse
import json
from pathlib import Path
import shutil

from prepare import MATHLIB_PACKAGES, REVISION, SPARSE_DIRS, UPSTREAM, checkout


AUDIT = Path(__file__).resolve().parent
PAPER = AUDIT.parent
PACKAGE = ".native-atlas"


def native_claims():
    project = json.loads((PAPER / "project.json").read_bytes())
    return {
        label: record for label, record in project["work"].items()
        if record.get("closure", {}).get("package") == PACKAGE and record["status"] == "closed"
    }


def destination():
    path = PAPER / PACKAGE
    path.mkdir(exist_ok=True)
    marker = path / ".restless-native-atlas"
    if any(path.iterdir()) and not marker.is_file():
        raise ValueError(f"Unexpected files in {path}")
    marker.touch()
    return path


def copy_source(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    raw = src.read_bytes().replace(b"\r\n", b"\n")
    if not dst.is_file() or dst.read_bytes() != raw:
        dst.write_bytes(raw)


def for_audit(prepared):
    base = prepared.resolve()
    if not (base / ".restless-lp-audit").is_file():
        raise ValueError("Expected the native solver package produced by prepare.py")
    package = destination()
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        copy_source(base / name, package / name)
    for name in ("OAI", "Proofs", "Statements", "SolverAudit", "Contracts"):
        source = AUDIT / name if name == "Contracts" else (base / name).resolve()
        for file in source.rglob("*.lean"):
            copy_source(file, package / name / file.relative_to(source))
    cache = package / ".lake"
    if not cache.exists():
        cache.symlink_to(base / ".lake", target_is_directory=True)
    elif cache.resolve() != (base / ".lake").resolve():
        raise ValueError("Existing Atlas package belongs to a different native build")
    return package


def for_site():
    claims = native_claims()
    if not claims:
        return
    package = destination()
    paths = set()
    for record in claims.values():
        receipt = json.loads((PAPER / record["closure"]["audit"]).read_bytes())
        paths.update(receipt["checked_inputs"])
    upstream = package / ".upstream"
    checkout(upstream, UPSTREAM, REVISION, SPARSE_DIRS)
    source = upstream / "lean"
    manifest = json.loads((source / "lake-manifest.json").read_bytes())
    manifest.update(name="LPSolverCheck", packages=[
        p for p in manifest["packages"] if p["name"] in MATHLIB_PACKAGES or p["name"].startswith("Hex")
    ])
    (package / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    roots = {"OAI": source, "Proofs": PAPER, "Statements": PAPER,
             "SolverAudit": AUDIT, "Contracts": AUDIT}
    for name in sorted(paths):
        if name == "lake-manifest.json":
            continue
        path = Path(name)
        if path.is_absolute() or ".." in path.parts:
            raise ValueError(f"Invalid receipt source path {name}")
        if name in {"lakefile.toml", "lean-toolchain"}:
            root = AUDIT
        else:
            root = roots[path.parts[0]]
        copy_source(root / path, package / path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepared", type=Path)
    args = parser.parse_args()
    if args.prepared:
        for_audit(args.prepared)
    else:
        for_site()
