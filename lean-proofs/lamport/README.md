# Lamport proof source companion

These hierarchies follow the extended manuscript at revision `a786931`. Each numbered result below has its own source boundary and step ledger. The conversion follows [WWresearch’s convert-lamport v0.2.0](https://github.com/WWresearch/lamport-proof/tree/v0.2.0/skills/convert-lamport).

<a id="lem-estimate"></a>

## Lemma 1 · Uniform transition estimation

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 206-217](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L206-L217) and its proof is at [main.tex 220-222](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L220-L222). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 221](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L221) | ⟨1⟩1. Control the number of departures from a row. |
| SRC-002 | [main.tex 221](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L221) | ⟨1⟩2. Control the empirical mass of a destination subset. |
| SRC-003 | [main.tex 221](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L221) | ⟨2⟩1. Bound the joint event at that random count. |
| SRC-004 | [main.tex 221](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L221) | ⟨1⟩3. Make the bound simultaneous. |
| SRC-005 | [main.tex 221](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L221) | ⟨1⟩4. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](lem-estimate.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Control the number of departures from a row. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Control the empirical mass of a destination subset. |
| Organization of ⟨1⟩2 | SRC-002 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-003 | NORMALIZED | EXPLICIT | — | Bound the joint event at that random count. |
| ⟨1⟩3 | SRC-004 | NORMALIZED | EXPLICIT | — | Make the bound simultaneous. |
| ⟨1⟩4 | SRC-005 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩4 | SRC-005 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="lem-tensor"></a>

## Lemma 2 · Prediction and matching tensorization

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 226-236](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L226-L236) and its proof is at [main.tex 239-243](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L239-L243). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 240](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L240) | ⟨1⟩1. Compare the predictions at one edge. |
| SRC-002 | [main.tex 240-243](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L240-L243) | ⟨1⟩2. Pass from one edge to a matching. |
| SRC-003 | [main.tex 240](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L240) | ⟨2⟩1. Reward. |
| SRC-004 | [main.tex 241-242](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L241-L242) | ⟨2⟩2. Next label. |
| SRC-005 | [main.tex 240-243](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L240-L243) | ⟨1⟩3. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](lem-tensor.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Compare the predictions at one edge. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Pass from one edge to a matching. |
| Organization of ⟨1⟩2 | SRC-002 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-003 | NORMALIZED | EXPLICIT | — | Reward. |
| ⟨2⟩2 | SRC-004 | NORMALIZED | EXPLICIT | — | Next label. |
| ⟨1⟩3 | SRC-005 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩3 | SRC-005 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="lem-span"></a>

## Lemma 3 · Observation-indexed bias span

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 247-256](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L247-L256) and its proof is at [main.tex 257-269](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L257-L269). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 258-266](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L258-L266) | ⟨1⟩1. Bound disagreement along the observations of each edge. |
| SRC-002 | [main.tex 258](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L258), [main.tex 265](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L265) | ⟨2⟩1. Construct the paired histories. |
| SRC-003 | [main.tex 258-265](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L258-L265) | ⟨2⟩2. Sum disagreements in play order. |
| SRC-004 | [main.tex 263](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L263) | ⟨1⟩2. Obtain uniform oscillation bounds. |
| SRC-005 | [main.tex 268](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L268) | ⟨1⟩3. Pass to the average-reward equation. |
| SRC-006 | [main.tex 268](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L268) | ⟨1⟩4. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](lem-span.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Bound disagreement along the observations of each edge. |
| Organization of ⟨1⟩1 | SRC-001 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-002 | NORMALIZED | EXPLICIT | — | Construct the paired histories. |
| ⟨2⟩2 | SRC-003 | NORMALIZED | EXPLICIT | — | Sum disagreements in play order. |
| ⟨1⟩2 | SRC-004 | NORMALIZED | EXPLICIT | — | Obtain uniform oscillation bounds. |
| ⟨1⟩3 | SRC-005 | NORMALIZED | EXPLICIT | — | Pass to the average-reward equation. |
| ⟨1⟩4 | SRC-006 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩4 | SRC-006 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="lem-biaspert"></a>

## Lemma 4 · Componentwise ACOE perturbation

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 271-284](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L271-L284) and its proof is at [main.tex 286-288](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L286-L288). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 287](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L287) | ⟨1⟩1. Change one observation law. |
| SRC-002 | [main.tex 287](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L287) | ⟨1⟩2. Sum the kernel error. |
| SRC-003 | [main.tex 287](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L287) | ⟨1⟩3. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](lem-biaspert.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Change one observation law. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Sum the kernel error. |
| ⟨1⟩3 | SRC-003 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩3 | SRC-003 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="lem-transfer"></a>

## Lemma 5 · Plug-in policy transfer

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 292-298](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L292-L298) and its proof is at [main.tex 300-302](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L300-L302). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 301](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L301) | ⟨1⟩1. Evaluate the fitted selector under truth. |
| SRC-002 | [main.tex 301](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L301) | ⟨1⟩2. Compare the optimal gains in the other direction. |
| SRC-003 | [main.tex 301](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L301) | ⟨1⟩3. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](lem-transfer.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Evaluate the fitted selector under truth. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Compare the optimal gains in the other direction. |
| ⟨1⟩3 | SRC-003 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩3 | SRC-003 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="thm-main"></a>

## Theorem 1 · Strong regret for restless matching

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 306-322](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L306-L322) and its proof is at [main.tex 323-325](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L323-L325). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 324](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L324) | ⟨1⟩1. Split the horizon at the end of exploration. |
| SRC-002 | [main.tex 324](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L324) | ⟨1⟩2. Bound the shortfall on a successful fit. |
| SRC-003 | [main.tex 324](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L324) | ⟨2⟩1. Bound exploitation from below. |
| SRC-004 | [main.tex 324](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L324) | ⟨2⟩2. Bound the oracle from above. |
| SRC-005 | [main.tex 324](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L324) | ⟨1⟩3. Average over the confidence event. |
| SRC-006 | [main.tex 324](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L324) | ⟨1⟩4. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](thm-main.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Split the horizon at the end of exploration. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Bound the shortfall on a successful fit. |
| Organization of ⟨1⟩2 | SRC-002 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-003 | NORMALIZED | EXPLICIT | — | Bound exploitation from below. |
| ⟨2⟩2 | SRC-004 | NORMALIZED | EXPLICIT | — | Bound the oracle from above. |
| ⟨1⟩3 | SRC-005 | NORMALIZED | EXPLICIT | — | Average over the confidence event. |
| ⟨1⟩4 | SRC-006 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩4 | SRC-006 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="cor-finite"></a>

## Corollary 1 · Finite planner

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 327-329](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L327-L329) and its proof is at [main.tex 332-334](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L332-L334). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 333](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L333) | ⟨1⟩1. Bound the error of one capped prediction. |
| SRC-002 | [main.tex 333](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L333) | ⟨1⟩2. Bound the error of one Bellman step. |
| SRC-003 | [main.tex 333](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L333) | ⟨1⟩3. Pay for the two block comparisons. |
| SRC-004 | [main.tex 333](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L333) | ⟨1⟩4. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](cor-finite.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Bound the error of one capped prediction. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Bound the error of one Bellman step. |
| ⟨1⟩3 | SRC-003 | NORMALIZED | EXPLICIT | — | Pay for the two block comparisons. |
| ⟨1⟩4 | SRC-004 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩4 | SRC-004 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="lem-gmsthreshold"></a>

## Lemma 6 · Local thresholds

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 391-395](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L391-L395) and its proof is at [main.tex 398-400](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L398-L400). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 399](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L399) | ⟨1⟩1. Start from paired local optima. |
| SRC-002 | [main.tex 399](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L399) | ⟨1⟩2. Propagate positive mass to every state. |
| SRC-003 | [main.tex 399](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L399) | ⟨1⟩3. Extract a tight endpoint. |
| SRC-004 | [main.tex 399](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L399) | ⟨1⟩4. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](lem-gmsthreshold.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Start from paired local optima. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Propagate positive mass to every state. |
| ⟨1⟩3 | SRC-003 | NORMALIZED | EXPLICIT | — | Extract a tight endpoint. |
| ⟨1⟩4 | SRC-004 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩4 | SRC-004 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="thm-gmsmatching"></a>

## Theorem 2 · Balanced-price matching with a known model

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 427-429](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L427-L429) and its proof is at [main.tex 430-454](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L430-L454). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 431-432](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L431-L432) | ⟨1⟩1. Upper-bound the oracle by the balanced dual. |
| SRC-002 | [main.tex 433-447](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L433-L447) | ⟨1⟩2. Lower-bound charged reward plus potential drift by $B$ per slot after clearing. |
| SRC-003 | [main.tex 433-438](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L433-L438) | ⟨2⟩1. Account for each edge. |
| SRC-004 | [main.tex 438-448](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L438-L448) | ⟨2⟩2. Use maximality to cover the ready edges. |
| SRC-005 | [main.tex 448](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L448), [main.tex 352-356](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L352-L356) | ⟨1⟩3. Pass from the slot bound to both average-reward guarantees. |
| SRC-006 | [main.tex 448](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L448) | ⟨2⟩3. Allow a price residual. |
| SRC-007 | [main.tex 450-453](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L450-L453) | ⟨1⟩4. Recover exact prices with polynomial bit cost. |
| SRC-008 | [main.tex 450](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L450), [additional.tex 27-49](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L27-L49) | ⟨2⟩4. Bound the denominators. |
| SRC-009 | [main.tex 450-453](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L450-L453), [additional.tex 50-58](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L50-L58) | ⟨2⟩5. Compute to sufficient accuracy. |
| SRC-010 | [main.tex 450-453](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L450-L453), [additional.tex 60-61](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L60-L61) | ⟨2⟩6. Extract and run the matching rule. |
| SRC-011 | [main.tex 427-453](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L427-L453) | ⟨1⟩5. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](thm-gmsmatching.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Upper-bound the oracle by the balanced dual. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Lower-bound charged reward plus potential drift by $B$ per slot after clearing. |
| Organization of ⟨1⟩2 | SRC-002 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-003 | NORMALIZED | EXPLICIT | — | Account for each edge. |
| ⟨2⟩2 | SRC-004 | NORMALIZED | EXPLICIT | — | Use maximality to cover the ready edges. |
| ⟨1⟩3 | SRC-005 | NORMALIZED | EXPLICIT | — | Pass from the slot bound to both average-reward guarantees. |
| Organization of ⟨1⟩3 | SRC-005 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩3 | SRC-006 | NORMALIZED | EXPLICIT | — | Allow a price residual. |
| ⟨1⟩4 | SRC-007 | NORMALIZED | EXPLICIT | — | Recover exact prices with polynomial bit cost. |
| Organization of ⟨1⟩4 | SRC-007 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩4 | SRC-008 | NORMALIZED | EXPLICIT | — | Bound the denominators. |
| ⟨2⟩5 | SRC-009 | NORMALIZED | EXPLICIT | — | Compute to sufficient accuracy. |
| External support at ⟨2⟩5 | SRC-009 | OBLIGATION | EXTERNAL UNAVAILABLE | EXT-001 | The runtime claim uses the cited algorithm guarantee. |
| ⟨2⟩6 | SRC-010 | NORMALIZED | EXPLICIT | — | Extract and run the matching rule. |
| ⟨1⟩5 | SRC-011 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| External support at ⟨1⟩5 | SRC-011 | OBLIGATION | EXTERNAL UNAVAILABLE | EXT-001 | The runtime claim uses the cited algorithm guarantee. |
| Organization of ⟨1⟩5 | SRC-011 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

EXT-001 · EXTERNAL UNAVAILABLE. The appendix cites Schrijver for the exact rational LP and continued-fraction recovery complexity bounds. The conversion includes the paper's use of this citation and its own input-size calculation. Checking the external algorithm guarantee requires the cited book passages. This dependency enters the runtime argument and its final conclusion at ⟨2⟩5 (SRC-009), ⟨1⟩5 (SRC-011).

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="lem-certificate"></a>

## Lemma 7 · Transfer of a planning certificate

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 468-473](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L468-L473) and its proof is at [main.tex 476-482](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L476-L482). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 477](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L477) | ⟨1⟩1. Bound the planner's potentials. |
| SRC-002 | [main.tex 479](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L479) | ⟨1⟩2. Compare the planner and true gains. |
| SRC-003 | [main.tex 479](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L479) | ⟨2⟩1. Transfer the true Bellman equality. |
| SRC-004 | [main.tex 479](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L479) | ⟨2⟩2. Check occupation feasibility for this selector. |
| SRC-005 | [main.tex 481](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L481) | ⟨1⟩3. Transfer the slot certificate. |
| SRC-006 | [main.tex 481](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L481) | ⟨1⟩4. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](lem-certificate.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Bound the planner's potentials. |
| ⟨1⟩2 | SRC-002 | NORMALIZED | EXPLICIT | — | Compare the planner and true gains. |
| Organization of ⟨1⟩2 | SRC-002 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-003 | NORMALIZED | EXPLICIT | — | Transfer the true Bellman equality. |
| ⟨2⟩2 | SRC-004 | NORMALIZED | EXPLICIT | — | Check occupation feasibility for this selector. |
| ⟨1⟩3 | SRC-005 | NORMALIZED | EXPLICIT | — | Transfer the slot certificate. |
| ⟨1⟩4 | SRC-006 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩4 | SRC-006 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="prop-character"></a>

## Proposition 1 · Characterization

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 486-488](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L486-L488) and its proof is at [main.tex 489-491](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L489-L491). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 490](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L490) | ⟨1⟩1. Under monotone separability, identify the rows of $P$. |
| SRC-002 | [main.tex 490](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L490) | ⟨2⟩1. Recover the diagonal as well. |
| SRC-003 | [main.tex 490](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L490) | ⟨1⟩2. Show the keep probability is common to every row. |
| SRC-004 | [main.tex 490](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L490) | ⟨1⟩3. Prove the converse. |
| SRC-005 | [main.tex 490](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L490) | ⟨1⟩4. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](prop-character.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Under monotone separability, identify the rows of $P$. |
| Organization of ⟨1⟩1 | SRC-001 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-002 | NORMALIZED | EXPLICIT | — | Recover the diagonal as well. |
| ⟨1⟩2 | SRC-003 | NORMALIZED | EXPLICIT | — | Show the keep probability is common to every row. |
| ⟨1⟩3 | SRC-004 | NORMALIZED | EXPLICIT | — | Prove the converse. |
| ⟨1⟩4 | SRC-005 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩4 | SRC-005 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="thm-redraw"></a>

## Theorem 3 · Efficient learning for persistent redraw

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [main.tex 495-501](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L495-L501) and its proof is at [main.tex 502-518](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L502-L518). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [main.tex 503](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L503) | ⟨1⟩1. Fit a feasible redraw model and cap its planning ages. |
| SRC-002 | [main.tex 503](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L503) | ⟨2⟩1. Control estimation error. |
| SRC-003 | [main.tex 503](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L503) | ⟨2⟩2. Control truncation error. |
| SRC-004 | [main.tex 505](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L505) | ⟨1⟩2. Compute prices and deploy a full assignment. |
| SRC-005 | [main.tex 507-516](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L507-L516) | ⟨1⟩3. Accumulate regret against the finite-horizon full-assignment optimum. |
| SRC-006 | [main.tex 507-516](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L507-L516) | ⟨2⟩3. Sum the block bound. |
| SRC-007 | [main.tex 507](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L507), [main.tex 516](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L516) | ⟨2⟩4. Choose the cover length. |
| SRC-008 | [main.tex 516-518](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L516-L518), [additional.tex 58-71](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L58-L71) | ⟨1⟩4. Count the bit cost for rational inputs. |
| SRC-009 | [main.tex 495-517](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/main.tex#L495-L517) | ⟨1⟩5. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](thm-redraw.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Fit a feasible redraw model and cap its planning ages. |
| Organization of ⟨1⟩1 | SRC-001 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-002 | NORMALIZED | EXPLICIT | — | Control estimation error. |
| ⟨2⟩2 | SRC-003 | NORMALIZED | EXPLICIT | — | Control truncation error. |
| ⟨1⟩2 | SRC-004 | NORMALIZED | EXPLICIT | — | Compute prices and deploy a full assignment. |
| External support at ⟨1⟩2 | SRC-004 | OBLIGATION | EXTERNAL UNAVAILABLE | EXT-001 | The runtime claim uses the cited algorithm guarantee. |
| ⟨1⟩3 | SRC-005 | NORMALIZED | EXPLICIT | — | Accumulate regret against the finite-horizon full-assignment optimum. |
| Organization of ⟨1⟩3 | SRC-005 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩3 | SRC-006 | NORMALIZED | EXPLICIT | — | Sum the block bound. |
| ⟨2⟩4 | SRC-007 | NORMALIZED | EXPLICIT | — | Choose the cover length. |
| ⟨1⟩4 | SRC-008 | NORMALIZED | EXPLICIT | — | Count the bit cost for rational inputs. |
| External support at ⟨1⟩4 | SRC-008 | OBLIGATION | EXTERNAL UNAVAILABLE | EXT-001 | The runtime claim uses the cited algorithm guarantee. |
| ⟨1⟩5 | SRC-009 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| External support at ⟨1⟩5 | SRC-009 | OBLIGATION | EXTERNAL UNAVAILABLE | EXT-001 | The runtime claim uses the cited algorithm guarantee. |
| Organization of ⟨1⟩5 | SRC-009 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

EXT-001 · EXTERNAL UNAVAILABLE. The appendix cites Schrijver for the exact rational LP optimizer and polynomial encoding-length guarantee. The conversion includes the paper's use of this citation and its own input-size calculation. Checking the external algorithm guarantee requires the cited book passages. This dependency enters the runtime argument and its final conclusion at ⟨1⟩2 (SRC-004), ⟨1⟩4 (SRC-008), ⟨1⟩5 (SRC-009).

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.

<a id="prop-planning"></a>

## Proposition 2 · Approximate planning decomposition

**Rendering status** · SOURCE-MAPPED. This status concerns source mapping only; it is not a validity verdict.

**Frozen source contract** · The [bound edition](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/extended.tex) supplies the paper's definitions and assumptions. The exact statement is at [additional.tex 2-8](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L2-L8) and its proof is at [additional.tex 9-11](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L9-L11). The steps use the results invoked there and the additional passages identified below. External algorithm references are identified where used.

**Source inventory**

| Source ID | Passage | Role and placement |
| --- | --- | --- |
| SRC-001 | [additional.tex 10](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L10) | ⟨1⟩1. Transfer the stationary policy's Poisson equation. |
| SRC-002 | [additional.tex 10](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L10) | ⟨2⟩1. Account for the continuation bias. |
| SRC-003 | [additional.tex 10](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L10) | ⟨1⟩2. Compare with the true optimal gain over the block. |
| SRC-004 | [additional.tex 6-10](https://github.com/ANRGUSC/restless-matchings/blob/a786931aa417965a9f027a1067f4d141e7254ec6/wiopt2027/additional.tex#L6-L10) | ⟨1⟩3. Q.E.D. |

**Lamport-style rendering** · [Read the numbered hierarchy](prop-planning.md).

**Source-to-step mapping ledger**

| Item | Source | Mapping kind | Source support | Issue | Content |
| --- | --- | --- | --- | --- | --- |
| Theorem contract | Linked statement | DIRECT | EXPLICIT | — | The linked statement fixes the hypotheses, quantifiers and conclusions. |
| ⟨1⟩1 | SRC-001 | NORMALIZED | EXPLICIT | — | Transfer the stationary policy's Poisson equation. |
| Organization of ⟨1⟩1 | SRC-001 | STRUCTURAL | IMPLICIT | — | Group the following local justification. |
| ⟨2⟩1 | SRC-002 | NORMALIZED | EXPLICIT | — | Account for the continuation bias. |
| ⟨1⟩2 | SRC-003 | NORMALIZED | EXPLICIT | — | Compare with the true optimal gain over the block. |
| ⟨1⟩3 | SRC-004 | NORMALIZED | EXPLICIT | — | Q.E.D. |
| Organization of ⟨1⟩3 | SRC-004 | STRUCTURAL | IMPLICIT | — | Close the stated goal. |

**Gap and ambiguity register**

No separate unresolved support item was identified in this conversion.

**Frozen audit handoff** · The linked statement, proof passages, numbered hierarchy, source ledger and register fix the material for a subsequent audit. The mapping records provenance. Lean evidence is available in the atlas’s Lean view.
