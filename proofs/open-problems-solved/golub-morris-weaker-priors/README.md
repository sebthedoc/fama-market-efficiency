# The least informed trader and the length of the chain

How far can shared expectations stray from the view of the least informed?

*Who asked.* Benjamin Golub and Stephen Morris, Expectations, Networks, and Conventions, [arXiv 2009.13802](https://arxiv.org/abs/2009.13802), version 1 of 29 September 2020, Section 8.3.1, page 37:

"Indeed, we conjecture that the ratio $\varepsilon/\delta$ would be replaced by $C\varepsilon/\delta^\kappa$ for a number $\kappa$ that is increasing in the maximum path length in $\hat{B}$. Moreover, this adjustment would be necessary: In the more general setting we are discussing here, it is not possible to write a bound analogous to (17) that depends on $\varepsilon$ and our generalized $\delta$ only through $\varepsilon/\delta$."

Here $\varepsilon$ says how often the signals of the well-informed are wrong, and $\delta$ is the smallest positive probability of a signal of the least informed. The path length is that of chains of people and signals.

*The answer.* The replacement is not needed. The error is at most a constant times $\varepsilon/\delta$. As in the bound (17) of the paper, the constant depends on the numbers of states and signals and on the smallest positive network weight and prior weight.

*What it means for prices and markets.* In a market where one buys in order to sell on, a price rests on what traders expect other traders to expect, and so on without end. Golub and Morris show that this chain of expectations ends near the first opinion of the trader who knows least, even if all others know the truth almost for certain. Their bound was for markets in which everybody deals with everybody and every signal can occur in every state. The answer says that the same measure of error does for sparse markets too. Long chains between traders can make the constant larger. They do not make the rare signals of the least informed count more than once.

*An example with invented figures.* An asset is worth $0$ or $100$. Three traders stand in a line, and the one in the middle deals with both others. Trader 1, at one end, holds both values to be equally likely at first, so expects $50$. The two others start from a chance of $90$ percent for $100$. If the asset is worth $0$, trader 1 sees a bad signal. If it is worth $100$, trader 1 sees the bad signal with chance $\delta$ and a good one otherwise. The others see signals that are wrong with chance $\varepsilon$. With $\delta=0.1$ and $\varepsilon=0.01$ the chain of expectations ends at $75.03$. With $\varepsilon=0.001$ it ends at $56.01$, near the $50$ of trader 1. If $\delta$ and $\varepsilon$ are both ten times smaller, so that $\varepsilon/\delta$ stays at $0.01$, it ends at $55.74$. The error follows the ratio.

*The exact theorem.* The network $\Gamma$ has rows that sum to one and zeros on the diagonal, and its positive entries are at least $\gamma$. All prior weights are at least $\rho\gt 0$. All positive signal probabilities of agent 1 are at least $\delta$. The other agents are at most $\varepsilon$-noisy, with $0\lt\varepsilon\lt 1/2$. Let the matrix $\hat{B}$ of the paper, in which these others make no errors, be irreducible. Let $n$ be the number of agents, $q$ the number of states and $s$ the number of all signals. Then for every payoff $y$ of size at most $m$ and every stationary distribution of $B$, the consensus expectation differs from agent 1's prior expectation of $y$ by at most

$$
\left(\frac{4nqs^2(s-1)}{\gamma^n\rho^2}+\frac{2qs}{\rho}\right)m\frac{\varepsilon}{\delta}.
$$

The same holds if $\delta$ is the smallest positive signal probability over all agents.

*What it does not say.* The constant is large and not the best one; in the example the true error is far smaller. If network weights go to zero together with $\delta$, the bound gets worse through $\gamma$. Nothing is said when $\hat{B}$ is not irreducible.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `weaker_priors_eps_over_delta` and `weaker_priors_eps_over_delta_all_agents`. That the assumptions can be met, with a signal of probability zero, is `example_satisfies_hypotheses`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/golub-morris-weaker-priors/Main.lean`. Two remarks are on paper only: that each well-informed agent has just one signal for each state, which follows from irreducibility, and that agents may also put weight on themselves.

*Known before.* The model, the bound for complete networks and the conjecture are the work of Golub and Morris. They use a theorem of Cho and Meyer on how the stationary distribution of a Markov chain changes with the chain. Our proof goes another way, by comparing flows in and out of sets of states, and proves all that it needs. Related work that does not answer the question: Atashbar, The Limits of Rational Expectations, December 2026 ([10.5281/zenodo.25614690](https://doi.org/10.5281/zenodo.25614690)), bounds how far equilibria can move when beliefs are a little wrong.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the page of Benjamin Golub, at one paper that cites it (in full text), and at the web by title, authors and topic, also for older theorems on Markov chains. We found no earlier solution. Not opened: the full text of the older works on Markov chains and the lists of citing works in OpenAlex and Semantic Scholar. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
