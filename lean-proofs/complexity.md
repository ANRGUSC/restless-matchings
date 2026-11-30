# What is checked about computation

The persistent-redraw theorem states both a regret bound and a polynomial running-time bound for rational inputs. The formalization tracks the obligations for the two conclusions separately.

| Component | Checked statement |
| --- | --- |
| Transition fitting | For an edge with $s$ states, the maximum-row-TV fit is a rational LP with $s^2+s+2$ variables and $3s^2+2s+4$ inequalities. Its coefficient entries belong to $\{-2,-1,0,1,2\}$. [Reduction](Proofs/RedrawLP.lean) |
| Age truncation | The least positive cutoff with $\rho^D\le 1/T$ obeys $D\le 1+\Lambda\log T$. Rational powers through age $D$ have integer numerator and denominator representations with bit length linear in $D$ and the input parameter size. [Cutoff](Proofs/RedrawCutoff.lean) · [Coefficient bound](Proofs/RedrawApprox.lean) |
| Local price evaluation | With $s$ states and $d$ candidate ages, the rational program has $s+1$ variables and $sd+1$ inequalities. Its minimum agrees with the dual using all positive integer ages. [Local LP](Proofs/LocalPriceLP.lean) |
| Price iteration | A rounded projected iteration achieves the requested total absolute residual. The proof bounds its iteration count, constructs the dyadic denominator, and bounds every stored price numerator by the maximum degree times that denominator. [Iteration](Proofs/RoundedPrices.lean) · [Dyadic storage](Proofs/DyadicPrices.lean) |
| Scheduling | Greedy extension gives a maximal matching containing the required good edges. On a complete assignment graph it also constructs a padding matching covering every user. [Greedy algorithm](Proofs/BPMGreedy.lean) |

The remaining running-time obligation is a bit-operation bound for the program that solves the rational LPs, chooses normalized state potentials and thresholds, and executes the projected iterations. It must account for the bit lengths of intermediate LP inputs and outputs as well as the number of calls. An existence proof for an optimizer supplies the mathematical choice used in the regret analysis.

A separate Lean library formalizes a rational LP optimizer on a rational RAM, including operation counts and bounds on stored rational sizes. Its published project pins Lean 4.34.1. The Restless Matchings audits use Lean 4.27.0. Connecting that algorithm and its cost model to the two LP reductions is an open obligation in this atlas. [Optimizer theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Optimization.lean) · [Specification](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LinearProgramming.lean) · [Toolchain](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lean-toolchain)
