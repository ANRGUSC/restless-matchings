"""Produce Proof Rosetta type, dependency, and axiom receipts per paper target."""
import json
from pathlib import Path
import subprocess
import sys

package = Path(__file__).resolve().parent
auditor = Path(sys.argv[1]).resolve() / "build-proof-atlas/scripts/audit_lean.py"
evidence = Path(sys.argv[2]).resolve()
evidence.mkdir(parents=True, exist_ok=True)
targets = json.loads((package / "targets.json").read_bytes())
failed = []
for label, (module, expected, declaration) in targets.items():
    command = [
        sys.executable, str(auditor), str(package), f"Contracts/{module}.lean",
        "RestlessMatchings." + expected, "RestlessMatchings." + declaration,
        "--target", "Proofs." + module, "--statements", "Statements",
        "--output", str(evidence / (label.replace(":", "-") + ".json")),
    ]
    with (evidence / (label.replace(":", "-") + ".log")).open("w", encoding="utf-8") as log:
        result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        failed.append(label)
if failed:
    sys.exit("Audit failed for " + ", ".join(failed))
