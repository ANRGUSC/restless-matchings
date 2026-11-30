# The completion condition in the corrected Theorem 2

The corrected theorem permits partial matchings. A full completion is admissible if, conditional on the designated history and the random choices through the action, the designated observation vector has its partial-play law. This condition applies during clearing as well as after it. Independent autonomous Markov channels satisfy the condition when filler feedback is discarded. The example below explains why the old unrestricted completion rule failed and why the revised hypothesis matters. [Corrected manuscript](https://github.com/ANRGUSC/restless-matchings/blob/1c20cb31b136a1a8e6c9752d7b6fe2ba4487c954/wiopt2027/main.tex#L405-L421)

## A two-edge calculation

Take one user and two channels. One channel pays one in the good state and zero in the bad state. The second pays zero in every state. For the rewarding channel, use these switch probabilities at successive actual plays.

| Previous state | Age one | Age two or greater |
| --- | ---: | ---: |
| Bad to good | 1/16 | 3/4 |
| Good to bad | 3/4 | 3/4 |

The functions are positive at age one, nondecreasing, and constant after age two. They have rational piecewise-linear interpolants and a strongly connected switching graph. The balanced user price is $1/7$ and the two channel prices are $1/7$ and $0$. At these prices the local optimal edge values are $1/7$ and $0$, so BPM discards the zero-reward edge. A normalized potential for the rewarding channel assigns $0$ to bad and $16/21$ to good. The good state is tight at age one, while the bad state first becomes tight at age two. These values and the local dual minima are [checked in Lean](Proofs/PaddingPrices.lean).

Under the previous unrestricted instruction, whenever BPM's retained matching was empty it could choose the rewarding channel as the filler. With this choice the rewarding channel is physically played every slot, regardless of its virtual age.

If the probability of good at the last rewarding-channel play is $x$, its next value under consecutive plays is $(1-x)/16+x/4$. The limiting good fraction is $1/13$. A feasible comparator alternates the two channels. Its rewarding plays are two slots apart, giving update $3(1-x)/4+x/4$ and a good fraction of $1/2$ per rewarding play, or $1/4$ per slot. Since $3/13<1/4$, this permitted padding choice fails the factor-three bound under the actual-play reset interpretation. The checked finite-sum estimates give both limiting rewards for every initial good probability.

## When padding preserves the prediction

For an autonomous Markov channel, averaging over a discarded intermediate observation gives $P^aP^b=P^{a+b}$. The checked identity applies to every initial law, pair of waiting times and subsequent reward test. The two-edge example concerns general age-dependent observation kernels. The unpadded policy and a model that explicitly gives padding no reset have a separate scheduler proof.

The corrected reward theorem compares the lower limiting average of the scheduler with the upper limit of independently optimized finite-horizon oracle values. The oracle can randomize using its observation history. The result includes queue clearing from arbitrary initial labels, on any finite bipartite graph, for partial play and all completions preserving the designated law. It gives factor three for balanced prices and factor $3+\epsilon$ for supplied prices meeting the relative-residual condition. [Corrected statement](Statements/CorrectedBPM.lean) · [Proof](Proofs/CorrectedBPM.lean)

For independent autonomous Markov channels, the filtering proof allows the retained and padded edges to depend on the controller’s information. At every finite horizon after clearing, the actual padded Markov controller earns exactly the expected reward used in the BPM proof. [Filtering proof](Proofs/PhysicalPadding.lean) · [Scheduler reward equality](Proofs/PhysicalSchedule.lean) · [Two-edge calculation](Proofs/Padding.lean)
