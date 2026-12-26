# Crowds turn more often than the known bound says

How long does a crowd keep doing the same before it turns?

*Who asked.* Wanying Huang, Action Volatility in a Changing World, [arXiv 2208.14570](https://arxiv.org/abs/2208.14570), version 3 of 3 November 2026, page 16, Section 7:

"Another open question concerns the tightness of the bound in Proposition 2. In particular, one could ask whether this upper bound $M(\alpha, \varepsilon)$ is tight, and if so, whether for a large finite time $N$, the number of action changes is well approximated by $N / M(\alpha, \varepsilon)$. Our simulation results suggest that this is not the case."

*The answer.* The bound is not tight, for any values of the two parameters. We give a smaller one that holds in every case. The second question is asked only "if so", so it falls away.

By "tight" we mean that $M(\alpha,\varepsilon)$ is the least bound that holds for the average time after every change, whatever people believe at that moment.

*What it means for prices and markets.* People often do what those before them did, and rightly so, since the others knew something too. If the truth changes now and then, this makes them slow: they follow the crowd after the crowd has gone wrong. The author showed that they still change what they do more often than the truth itself changes, and gave a bound for the average time between two changes. The theorem says that the time is shorter still. There are two reasons. Right after a change nobody can be very sure, so the new direction is itself soon upset. And the stretch in which people pay no heed to what they see themselves lasts a whole number of rounds, which cuts it short.

*An example with invented figures.* These are the figures that the author uses in a simulation. In every round the truth changes with a chance of $5$ percent, so once in $20$ rounds on average. A single observation is right in nine cases of ten. By the bound of the author, people go on doing the same for at most $14.1$ rounds on average. Our bound says $9.8$. In the author's simulation there were about $14{,}200$ changes in $100{,}000$ rounds, one in every $7$ rounds.

*The exact theorem.* The state is one of two, and changes with probability $\varepsilon$ in every round. In each round one person sees what all before them did and a signal that is right with probability $\alpha$, does what is more likely to fit the state, and leaves. Let $1/2\lt\alpha\lt 1$ and $0\lt\varepsilon\lt\alpha(1-\alpha)$, as in the paper. Put $\bar{\pi}=1-2\alpha(1-\alpha)$, and let $K$ be the whole part of $\log\bar{\pi}/\log(1-2\varepsilon)$. Then after every change of what people do, whatever they believe just then, the average number of rounds to the next change is at most

$$
M'(\alpha,\varepsilon)=\frac{1+\bar{\pi}K-(K+1)\varepsilon(2\alpha-1)^2}{1-\bar{\pi}}\lt M(\alpha,\varepsilon).
$$

*What it does not say.* $M'$ is not the least bound either, and we do not give the true average. If "tight" were to mean that the bound is right in the limit of very rare changes of the state, the theorem says nothing: there $M'$ and $M$ come together.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `huang_M_not_tight_unconditional`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/huang-action-volatility-bound/Main.lean`. In Lean the people's common belief moves by the rule of the paper's Section 5.1, and the average time is the sum of the chances that a stretch still lasts. That these are the right belief and the right average for the model with its hidden state is on paper. The figures of the example were computed apart from Lean; the number of changes is the author's.

*Known before.* The model, the bound and the simulation are the work of the author. Both reasons named above can be seen in the author's own proof, in which finer quantities are replaced by coarser ones. We keep the finer ones.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions on arXiv, at the page of the author, at Zenodo, and at the web by title, author and topic. We found no earlier solution. Semantic Scholar and OpenAlex gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
