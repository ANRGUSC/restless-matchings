"""Prepare a separate Linux build directory for the pinned LP solver audit."""

import argparse
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


UPSTREAM = "https://github.com/openai/math.git"
REVISION = "3344da59991ed94f9ba711217b29c1d760badfa6"
SPARSE_DIRS = [
    "lean/OAI/Optimization/LinearProgramming",
    "lean/OAI/Computability/QuantumFactoring",
    "lean/patches",
]
MATHLIB_PACKAGES = {
    "mathlib", "batteries", "Cli", "Qq", "aesop", "plausible",
    "importGraph", "LeanSearchClient", "proofwidgets",
}


def git(directory, *args, check=True):
    return subprocess.run(["git", "-C", str(directory), *args], check=check)


def checkout(directory, url, rev, sparse_dirs=()):
    directory.mkdir(parents=True, exist_ok=True)
    if not (directory / ".git").is_dir():
        git(directory, "init", "--quiet")
        git(directory, "remote", "add", "origin", url)
        if sparse_dirs:
            git(directory, "sparse-checkout", "set", "--cone", *sparse_dirs)
    if git(directory, "cat-file", "-e", f"{rev}^{{commit}}", check=False).returncode:
        args = ["fetch", "--quiet", "--depth=1"]
        if sparse_dirs:
            args.append("--filter=blob:none")
        git(directory, *args, "origin", rev)
    git(directory, "checkout", "--quiet", "--detach", rev)


def prepare(build):
    audit = Path(__file__).resolve().parent
    build.mkdir(parents=True, exist_ok=True)
    marker = build / ".restless-lp-audit"
    if any(build.iterdir()) and not marker.is_file():
        raise ValueError("Choose an empty directory or an existing solver-audit build.")
    marker.touch()
    upstream = build / ".upstream"
    checkout(upstream, UPSTREAM, REVISION, SPARSE_DIRS)
    source = upstream / "lean"
    manifest = json.loads((source / "lake-manifest.json").read_text())
    packages = [
        p for p in manifest["packages"]
        if p["name"] in MATHLIB_PACKAGES or p["name"].startswith("Hex")
    ]
    manifest.update(name="LPSolverCheck", packages=packages)
    (build / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    pkgdir = build / ".lake" / "packages"

    def install(p):
        checkout(pkgdir / p["name"], p["url"], p["rev"])

    with ThreadPoolExecutor(max_workers=4) as workers:
        list(workers.map(install, packages))
    patch = source / "patches" / "HexBareiss-lean4341.patch"
    bareiss = pkgdir / "HexBareiss"
    if git(bareiss, "apply", "--reverse", "--check", str(patch), check=False).returncode:
        git(bareiss, "apply", str(patch))
    for name, target in {
        "OAI": source / "OAI",
        "Statements": audit.parent / "Statements",
        "Proofs": audit.parent / "Proofs",
        "SolverAudit": audit / "SolverAudit",
        "Audit.lean": audit / "Audit.lean",
        "lean-toolchain": audit / "lean-toolchain",
        "lakefile.toml": audit / "lakefile.toml",
    }.items():
        link = build / name
        if not link.exists():
            link.symlink_to(target, target_is_directory=target.is_dir())
        elif link.resolve() != target.resolve():
            raise ValueError(f"Unexpected existing path: {link}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_dir", type=Path)
    prepare(parser.parse_args().build_dir.resolve())
