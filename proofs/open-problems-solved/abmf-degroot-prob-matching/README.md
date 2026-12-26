# A second naive way of learning that always finds the truth

Is there only one naive way of learning from a crowd that always finds the truth?

*Who asked.* Itai Arieli, Yakov Babichenko and Manuel Mueller-Frank, Sequential Naive Learning. In [arXiv 2101.02897](https://arxiv.org/abs/2101.02897), version 1 of 8 January 2021, page 20:

"Based on the corollary, one may conjecture that observational equivalence with DeGroot prior formation paired with probability matching is a necessary condition for adequate learning within the class of size-invariant prior formation functions."

In the version of 16 February 2024 (SSRN 3753401), page 15:

"We conjecture that observational equivalence with proportional social belief formation paired with probability matching is a necessary condition for universal asymptotic learning within the class of size-invariant social belief formation functions."

A page of one of the authors lists a version of April 2026 under another title and without a file. We have not read it.

*The answer.* The conjecture, as printed in January 2021 and in February 2024, is false. We give another rule that always leads to the truth and behaves differently.

*What it means for prices and markets.* People choose between two products, or two sides of a trade, one after another. Each sees how many chose either, and something of their own. The known rule is this: take the share of those who chose the first as the chance that it is the better one, correct it by what you saw yourself, and choose the first with just that chance. The authors showed that people who all do this come to choose the better one nearly always, whatever kind of thing they get to see. The conjecture was that nothing else does it. The theorem gives people with two faults: they believe the crowd too much, and they act on what they believe too timidly. The two make up for each other as far as the crowd is concerned, and leave only half the weight for what each saw. That is slower, but it is enough.

*An example with invented figures.* Of a hundred people before you, $60$ chose the first product. What you see yourself speaks four to one for it. By the known rule the odds are $60:40$ times $4$, that is $6$ to $1$, and you choose the first with a chance of $86$ percent. By the new rule you square the odds of the crowd, which gives $2.25$, times $4$ makes $9$ to $1$, and you act on the square root, $3$ to $1$, so with $75$ percent. If what you see speaks four to one against the first, the known rule gives $27$ percent and the new one $43$. With only a crowd to go by, both give $60$.

*The exact theorem.* There are two states and two actions. At the start each action has been taken at least once. Each person sees the share $x$ of action $1$ so far and an own signal. They form the prior belief $g(x)$ in state $1$, change it by their signal with the rule of Bayes to $y$, and take action $1$ with probability $\sigma(y)$. The known rule has $g(x)=x$ and $\sigma(y)=y$. Ours is

$$
g(x)=\frac{x^2}{x^2+(1-x)^2},\qquad \sigma(y)=\frac{\sqrt{y}}{\sqrt{y}+\sqrt{1-y}}.
$$

Both functions are continuous and strictly increasing. For every kind of signal that says anything at all about the state, for every start and for every chance of the two states, the probability that a person takes the action that fits the state goes to $1$. And there are a signal and a share for which the known rule takes action $1$ with probability $17/25$ and ours with probability $3/5$, so the two do not behave alike.

*What it does not say.* The theorem of the authors, that among rules with $g(x)=x$ only $\sigma(y)=y$ always works, stands: our $g$ is another one. Which pairs $g,\sigma$ work in general is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `conjecture_fails`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/abmf-degroot-prob-matching/Main.lean`. In Lean a signal is given by the belief that it leads to when both states are equally likely. That every pair of different laws of signals can be written so is a standard step on paper. The figures of the example were computed apart from Lean.

*Known before.* The model, the known rule with its theorem and the conjecture are the work of the authors.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of January 2021 and February 2024, at the pages of the authors, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the version of April 2026, which has no file, and the proceedings of EC 2021. Of a related working paper of 2026 by S. Müller only the abstract was read. OpenAlex and Semantic Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
