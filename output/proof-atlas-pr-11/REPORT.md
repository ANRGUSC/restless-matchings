# Restless Matchings verification after Proof Atlas PR #11

**11 of the 13 paper claims passed the updated local audit. The two native solver claims are blocked by the new CI statement-isolation check.**

The audit used [Proof Atlas PR #11](https://github.com/ANRGUSC/proof-atlas/pull/11) at `48ab4a8` and the [paper's verified proof revision](https://github.com/ANRGUSC/restless-matchings/commit/37f03671b5626a2cc8c57368b4540629687df29d). The published Pages commit `7568894` added the cLEANsheet report and has the same proof sources. The Lean 4.27 metadata inspector used the repository’s existing compatibility patch.

For all 11 passing claims, Lean confirmed a theorem declaration with the expected type. The new receipts match the previous statement fingerprints, source-file hashes, and transitive axioms. Proof Atlas also checked source hygiene and the separation of the statements from the proofs.

## The native solver claims

The updated CI selects `Statements/` for the native package. For each claim, the preflight verified every source hash in the original receipt, ran the new hygiene scanner, and compared the defining module recorded by Lean with the modules accepted by the updated CI. Both hygiene scans passed.

- **Theorem 2.** Its expected proposition lives in [SolverAudit/BPMStatement.lean](https://github.com/ANRGUSC/restless-matchings/blob/37f03671b5626a2cc8c57368b4540629687df29d/lean-proofs/solver-audit/SolverAudit/BPMStatement.lean#L92). That module imports proof code, including `Proofs.GraphInputTape`. The preflight checked 1,806 recorded inputs.
- **Theorem 3.** Its expected proposition and proof share [SolverAudit/NativeLearner.lean](https://github.com/ANRGUSC/restless-matchings/blob/37f03671b5626a2cc8c57368b4540629687df29d/lean-proofs/solver-audit/SolverAudit/NativeLearner.lean#L9). The preflight checked 1,858 recorded inputs.

A fresh native build would encounter the same module boundary. The rerun stopped there. To satisfy the new check, isolate the two expected propositions and the definitions they require in modules that import only other statement modules or external libraries. The proof modules can then import those specifications. The earlier GitHub kernel receipts remain available on the [published dashboard](https://anrgusc.github.io/restless-matchings/progress.html).

## Per-claim evidence

| Paper claim | Updated local audit | Evidence |
| --- | --- | --- |
| `lem:tensor` | Passed | [Lean receipt](evidence/lem-tensor.json) |
| `lem:transfer` | Passed | [Lean receipt](evidence/lem-transfer.json) |
| `lem:gmsthreshold` | Passed | [Lean receipt](evidence/lem-gmsthreshold.json) |
| `thm:gmsmatching` | Blocked at statement isolation | [Native preflight](evidence/native-preflight.json) |
| `prop:character` | Passed | [Lean receipt](evidence/prop-character.json) |
| `lem:estimate` | Passed | [Lean receipt](evidence/lem-estimate.json) |
| `lem:span` | Passed | [Lean receipt](evidence/lem-span.json) |
| `lem:biaspert` | Passed | [Lean receipt](evidence/lem-biaspert.json) |
| `thm:main` | Passed | [Lean receipt](evidence/thm-main.json) |
| `cor:finite` | Passed | [Lean receipt](evidence/cor-finite.json) |
| `lem:certificate` | Passed | [Lean receipt](evidence/lem-certificate.json) |
| `thm:redraw` | Blocked at statement isolation | [Native preflight](evidence/native-preflight.json) |
| `prop:planning` | Passed | [Lean receipt](evidence/prop-planning.json) |
