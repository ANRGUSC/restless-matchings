"""Materialize the solver's pinned source tree for Proof Rosetta.

The native solver and the manuscript share Lean sources but use different
toolchains. Atlas hashes actual files inside each package. This view copies
the audited source files and reuses the prepared native dependency cache.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from prepare import MATHLIB_PACKAGES, REVISION, SPARSE_DIRS, UPSTREAM, checkout


AUDIT = Path(__file__).resolve().parent
PAPER = AUDIT.parent
PACKAGE = ".native-atlas"
HEX_BASE = "fea7d537c14531b3a699530f5c7776f69f0ed9a9"
HEX_PATCHED = "2e797c24be5e0b2c23bed5d253278edcff2e9303"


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


def manifest_with_patch(manifest):
    bareiss, = [p for p in manifest["packages"] if p["name"] == "HexBareiss"]
    if bareiss["rev"] != HEX_BASE:
        raise ValueError("Unexpected HexBareiss base revision")
    bareiss["rev"] = HEX_PATCHED
    return manifest


def link_directory(source, link):
    source.mkdir(parents=True, exist_ok=True)
    if not link.is_symlink() and not link.exists():
        link.symlink_to(source, target_is_directory=True)
    elif link.resolve() != source.resolve():
        raise ValueError(f"Unexpected cache location for {link}")


def link_cache(base, package, manifest):
    cache = package / ".lake"
    if cache.is_symlink() and cache.resolve() == (base / ".lake").resolve():
        cache.unlink()
    cache.mkdir(exist_ok=True)
    packages = cache / "packages"
    packages.mkdir(exist_ok=True)
    link_directory(base / ".lake/build", cache / "build")
    for entry in manifest["packages"]:
        name = entry["name"]
        source = base / ".lake/packages" / name
        local = packages / name
        if name != "HexBareiss":
            link_directory(source, local)
            continue
        if not local.exists():
            subprocess.run(["git", "init", "--quiet", str(local)], check=True)
            subprocess.run(["git", "-C", str(local), "fetch", "--quiet", "--no-tags", "--depth=1",
                            str(source), HEX_BASE], check=True)
            subprocess.run(["git", "-C", str(local), "checkout", "--quiet", "--detach", HEX_BASE], check=True)
            subprocess.run(["git", "-C", str(local), "remote", "add", "origin", entry["url"]], check=True)
        git = ["git", "-C", str(local)]
        if subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() != HEX_PATCHED:
            subprocess.run(git + ["checkout", "--detach", HEX_BASE], check=True)
            patch = base / ".upstream/lean/patches/HexBareiss-lean4341.patch"
            subprocess.run(git + ["apply", "--index", str(patch)], check=True)
            env = os.environ.copy()
            for role in ("AUTHOR", "COMMITTER"):
                env[f"GIT_{role}_NAME"] = "Restless Matchings Audit"
                env[f"GIT_{role}_EMAIL"] = "audit@invalid"
                env[f"GIT_{role}_DATE"] = "2000-01-01T00:00:00Z"
            subprocess.run(git + ["-c", "commit.gpgSign=false", "commit", "-m",
                                  "Apply the pinned Lean 4.34.1 compatibility patch"], env=env, check=True)
        if subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() != HEX_PATCHED:
            raise ValueError("The pinned upstream patch produced a different source revision")
        subprocess.run(git + ["remote", "set-url", "origin", entry["url"]], check=True)
        (local / ".lake").mkdir(exist_ok=True)
        link_directory(source / ".lake/build", local / ".lake/build")


def for_audit(prepared):
    base = prepared.resolve()
    if not (base / ".restless-lp-audit").is_file():
        raise ValueError("Expected the native solver package produced by prepare.py")
    package = destination()
    for name in ("lean-toolchain", "lakefile.toml"):
        copy_source(base / name, package / name)
    manifest = manifest_with_patch(json.loads((base / "lake-manifest.json").read_bytes()))
    (package / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    for name in ("OAI", "Proofs", "Statements", "SolverAudit", "Contracts"):
        source = AUDIT / name if name == "Contracts" else (base / name).resolve()
        for file in source.rglob("*.lean"):
            copy_source(file, package / name / file.relative_to(source))
    link_cache(base, package, manifest)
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
    manifest_with_patch(manifest)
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
