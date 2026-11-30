"""Build the solver and verify the axiom reports for the RAM and binary executions."""

import argparse
import re
import subprocess
from pathlib import Path


SOLVER = "OAI.Optimization.LinearProgramming.strongly_polynomial_optimization"
APPLICATION = "RestlessMatchings.NativeSolver.pricingAndFittingSolver"
BINARY = "RestlessMatchings.NativeSolver.binaryPricingAndFittingSolver"
ENGINE = "RestlessMatchings.NativeSolver.paperEngine_calls"
WORDS = "RestlessMatchings.NativeSolver.Binary.wordTicks_spec"
TAPE = "RestlessMatchings.NativeSolver.Binary.rawWordTicks_spec"
LEARNER = "RestlessMatchings.NativeSolver.nativeBinaryRedraw"
PLANNER = "RestlessMatchings.NativeSolver.nativeBPM"
FULL_LEARNER = "RestlessMatchings.NativeSolver.nativeLearner"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main(build):
    subprocess.run(
        ["lake", "build", "OAI.Optimization.LinearProgramming.Optimization",
         "SolverAudit.MatrixTape", "SolverAudit.NativeBPM", "SolverAudit.NativeLearner", "SolverAudit.NativeRedraw"],
        cwd=build, check=True,
    )
    result = subprocess.run(
        ["lake", "env", "lean", "Audit.lean"], cwd=build, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in [SOLVER, APPLICATION, BINARY, ENGINE, PLANNER, FULL_LEARNER, WORDS, TAPE, LEARNER]:
        pattern = rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]"
        match = re.search(pattern, result.stdout)
        if not match:
            raise RuntimeError(f"No axiom report for {name}")
        axioms = {axiom.strip() for axiom in match.group(1).split(",") if axiom.strip()}
        if not axioms <= ALLOWED:
            raise RuntimeError(f"{name} uses additional axioms: {sorted(axioms - ALLOWED)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_dir", type=Path)
    main(parser.parse_args().build_dir.resolve())
