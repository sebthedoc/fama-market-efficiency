# More neighbours do not raise the expected potential of a coordination game

Do people who coordinate on a network earn more together if each has more neighbours?

*Who asked.* Yifei Zhang and Marcos M. Vasconcelos, Rationality and connectivity in stochastic learning for networked coordination games, arXiv:[2309.16931](https://arxiv.org/abs/2309.16931)v1, 2023. In Remark 2 on page 7 they write:

"For $K\le\lfloor N/(2\theta)\rfloor-1$, numerical results suggest that the monotonicity is reversed. However, we conjecture that LLL would still show increasing behavior with respect to $K$ in the sense of expected total reward, that is, $\mathbb{E}^{\mu_K}[\hat{\Phi}]$ is an increasing function of $K$, as $\hat{\Phi}(a)$ being a random variable defined on $\lbrace0,1\rbrace^N$ with distribution $\mu_K$. We leave this issue to be addressed in future work."

There are $N$ agents on a network in which each has $K$ neighbours. Each decides whether to join a common project. To join costs more when the project is difficult; the difficulty is $\theta$. It pays more when more neighbours have joined. The agents learn by noisy best replies, which is called *log-linear learning* (LLL). From time to time one of them looks at what the neighbours do and chooses again, mostly the better action and sometimes the worse one. The number $\beta$ is their *rationality*: for $\beta=0$ they choose at random, and for large $\beta$ almost always the better action. In the long run each pattern of choices has a certain probability, $\mu_K$. The *potential* is one number for each pattern that moves with the gain of every agent who changes their action. The authors use its expected value as a measure of what the group earns together.

*The answer.* No. In the range that they name, the expected potential does not increase with $K$. Take any network in which everybody has $K$ neighbours and any network with the same agents in which everybody has $K+1$. Then the expected potential is lower in the second one, for all small $\beta$ and for all large $\beta$. This holds for every difficulty $\theta\gt0$ in the range and for every such pair of networks. If the number of agents is odd, the next possible number of neighbours is $K+2$, and the same holds for this step.

*What it means for prices and markets.* A new trading venue or a new standard is worth joining only if others join too, and people look at those they are linked with. One might think that more links always help. In this model they do not raise the expected potential, because of the way the payoffs are set: a neighbour who joins counts for $\frac{1}{K}$, so the total that neighbours can give stays the same, while the cost of joining grows in proportion to $K$. So the result speaks about this way of counting costs and gains and is not a warning against links as such.

*An example with invented figures.* Six traders decide whether to join a new venue, and the difficulty is $\frac{1}{2}$. In the first network they sit in a ring and each has two neighbours. In the second one each has three: there are two groups of three, and each trader is linked with everybody in the other group. The expected potential is, in points:

| Rationality $\beta$ | Two neighbours | Three neighbours |
|---|---|---|
| $0$ | $0.25$ | $0.00$ |
| $1$ | $0.58$ | $0.20$ |
| $2$ | $1.04$ | $0.52$ |
| $4$ | $1.77$ | $1.20$ |
| $8$ | $1.99$ | $1.49$ |

If everybody joins, the potential is $2$ in the first network and $1.5$ in the second, and for large $\beta$ this is what happens almost always. These numbers were computed from the formulas.

*The exact theorem.* A pattern $a$ gives each agent $i$ a number $a_i\in\lbrace0,1\rbrace$, and $a_i=1$ means to join. The potential, without a constant that the authors leave out, and the long-run probabilities are

$$
\hat{\Phi}(a)=-\frac{K\theta}{N}\sum_ia_i+\frac{1}{2K}\sum_i\sum_{j\text{ next to }i}a_ia_j,\qquad\mu_K(a)=\frac{e^{\beta\hat{\Phi}(a)}}{\sum_be^{\beta\hat{\Phi}(b)}}.
$$

Let $\theta\gt0$ and $1\le K\le\frac{N}{2\theta}-1$. Let $G$ be any network in which each of the $N$ agents has $K$ neighbours and $H$ any one in which each has $K+1$. Then

- there is an $\varepsilon\gt0$ such that the expected potential is strictly smaller for $H$ than for $G$ for all $\beta$ with $0\le\beta\lt\varepsilon$;
- it is strictly smaller for $H$ than for $G$ for all $\beta\gt\frac{2^N}{\theta}$.

For large $\beta$ the same is shown for the potential with its constant and for the sum of what all agents earn. For the step from $K$ to $K+2$, the first point is in Lean for all $K$, and the second when $K+2\le\frac{N}{2\theta}$. For $K+2$ just above this bound it is on paper only.

*What it does not say.* We do not say that the expected potential falls for every $\beta$. For very small $\theta$ there are middle values of $\beta$ at which it rises: with six agents, $\theta=0.001$ and $\beta=3$ it is about $0.01$ higher with three neighbours than with two. So neither rise nor fall holds in general, and the conjecture fails for every pair of networks in its range because it names no limits for $\beta$. The other results of the article, on the probability that everybody joins, are not touched.

*Lean.* The theorems to read are `conjecture_fails_everywhere` and `conjecture_false` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/expected-potential-connectivity/Main.lean`. The file starts from the potential and the long-run probabilities. That log-linear learning leads to these probabilities is known and is not in the file.

*Known before.* The master's thesis of Yi Wei (Strategic Stochastic Coordination and Learning In Regular Network Games, Virginia Tech, May 2023) has the same kind of game on regular networks, and it came before the conjecture. It shows that the largest potential falls when the number of neighbours grows (Corollary 3.10), and in a simulation with 12 agents the welfare falls too (Figure 3.10). It has no theorem on the expected potential and does not mention the conjecture. Our result for large $\beta$ rests on this fact together with a second known one: for large $\beta$ the agents are almost always at the largest potential (Blume 1993). The model, the formulas and a bound that we use (Lemma 2) are from Zhang and Vasconcelos. The expected welfare in the long run of such learning was studied for other games by Auletta, Ferraioli, Pasquale and Persiano (arXiv:1002.3474).

*How we searched.* On 26 December 2026 we went through the works that Semantic Scholar and OpenCitations list as citing the article, the later papers of the authors, Zenodo, arXiv and the web. A second search was made by an AI session that had no part in the solution, and it found the thesis. We found no proof or refutation of the conjecture. The version of the American Control Conference (2024) could not be opened, so the quote is from the arXiv version, and we do not know whether the conjecture stands in the other one. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). Two AI sessions that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
