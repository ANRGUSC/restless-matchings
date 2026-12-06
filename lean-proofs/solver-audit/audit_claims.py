"""Generate type and transitive-axiom receipts using the pinned Proof Rosetta."""
import argparse
from pathlib import Path
import subprocess
import sys

from atlas_package import for_audit


TARGETS = {
    "native-learner-policy": ("NativeRedrawPolicy", "NativeBinaryRedraw", "nativeBinaryRedraw", "NativeRedraw"),
    "thm-gmsmatching": ("NativeBPM", "Binary.NativeBPMStatement", "nativeBPM", "NativeBPM"),
    "thm-redraw": ("NativeLearner", "NativeLearner", "nativeLearner", "NativeLearner"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prepared", type=Path)
    parser.add_argument("atlas", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("claims", choices=TARGETS, nargs="+")
    args = parser.parse_args()
    package = for_audit(args.prepared)
    auditor = args.atlas.resolve() / "build-proof-atlas/scripts/audit_lean.py"
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    failed = []
    for label in args.claims:
        contract, expected, decl, target = TARGETS[label]
        prefix = "RestlessMatchings.NativeSolver."
        statement_args = []
        if label in ("thm-gmsmatching", "thm-redraw"):
            # The pinned OAI sources live in this Lake package. Audit the imported
            # interfaces alongside the paper's specification modules.
            vendor = Path(__file__).with_name("statement-vendor-modules.txt")
            for path in ["Statements", "SolverAudit/Statements", *vendor.read_text().splitlines()]:
                statement_args.extend(["--statements", path])
        print(f"Checking {prefix + decl}", flush=True)
        with (output / f"{label}.log").open("w", encoding="utf-8") as log:
            result = subprocess.run([
                sys.executable, str(auditor), str(package), f"Contracts/{contract}.lean",
                prefix + expected, prefix + decl, "--target", "SolverAudit." + target,
                *statement_args, "--output", str(output / f"{label}.json"),
            ], stdout=log, stderr=subprocess.STDOUT)
        if result.returncode:
            failed.append(label)
            print((output / f"{label}.log").read_text()[-4000:], flush=True)
    if failed:
        raise SystemExit("Native audit failed for " + ", ".join(failed))


if __name__ == "__main__":
    main()
