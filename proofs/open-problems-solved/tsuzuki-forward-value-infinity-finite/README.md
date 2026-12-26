# The forward price at infinity can be infinite in a bubble

Under a strict-local-martingale bubble, is the forward price at infinity always finite?

*Who asked.* Yukihiro Tsuzuki, Boundary conditions at infinity for Black–Scholes equations, [arXiv:2401.05549v4](https://arxiv.org/abs/2401.05549) (22 April 2025), Section 1, page 3, says:

"Whether the forward value at infinity is finite is an interesting question, and to the best of our knowledge, whether it is always finite remains an open question. Ekström and Tysk (2009) provide volatility growth conditions for the forward price at infinity to be finite. We weaken this condition and find that the finiteness holds even in cases in which the prices are considered to increase slowly, but not necessarily to be bounded."

The same question appears in Nicolas Champagnat and Denis Villemonais, Uniform convergence of conditional distributions for absorbed one-dimensional diffusions, Advances in Applied Probability 50, 2018, 178 to 203 (read in [arXiv:1506.02385v3](https://arxiv.org/abs/1506.02385), Remark 1, page 8):

"Although we do not know if all strict local martingale diffusions are strict in the strong sense, the last result shows that it is true for most strict local martingale diffusions."

A discounted asset price $Y$ solving $dY_t = s(Y_t)\,dB_t$ on $(0, \infty)$, absorbed at $0$, is a *strict local martingale* when it models a bubble ($E_y[Y_T] \lt y$). By Corollary 3.4 of Champagnat and Villemonais, the forward price $E_y[Y_T]$ being uniformly bounded over all starting prices $y$ ("strict in the strong sense") is equivalent to their Condition (B) for uniform convergence to a quasi-stationary distribution after a change of variable.

*The answer.* No. There exists a positive, locally Lipschitz volatility $s$ on $(0, \infty)$ such that $\int_1^\infty y/s(y)^2\,dy \lt \infty$ (so $Y$ is a strict local martingale), and yet for every maturity $T \gt 0$ and every bound $C$, there is a starting price $y$ with $E_y[Y_T] \ge C$. Since $y \mapsto E_y[Y_T]$ is nondecreasing, the forward price at infinity is infinite at every $T \gt 0$.

*What it means for prices and markets.* In a bubble model, the forward price usually levels off as the spot price grows very large, because a steep volatility pulls the price back down quickly. The counterexample places rare, narrow bands of slower volatility at rapidly growing price levels $N_k = 2^{4^k}$. These bands carry so little total weight that the price still behaves as a strict local martingale overall; yet if the price starts inside the $k$-th band, the probability of staying near $N_k$ until time $T$ decays only like $\exp(-38 \cdot 2^k T)$, which is far larger than $1/N_k = 2^{-4^k}$. As a result, the expected future price has no finite upper limit. This is a statement about a mathematical model and has not been tested on a market.

*An example of the numbers.* On the bands $k = 1, 2, 3, 4$, the lower bound $\log(N_k \exp(-38 \cdot 2^k T))$ at $T = 1$ grows rapidly once $k$ reaches $4$, as $4^k \log 2$ overtakes $38 \cdot 2^k$. Even at small $T$, for every $T \gt 0$ the exponent $4^k \log 2 - 38 \cdot 2^k T$ tends to $+\infty$ as $k \to \infty$.

*The exact theorem.* Define $N_k = 2^{4^k}$ for $k \ge 0$, let $t_k(y) = \max(0, \min(1, 2 - 2|y/N_k - 3/2|))$, and set
$$w(y) = \frac{1}{y^2} + \sum_{k=0}^\infty \frac{2^{-k} t_k(y)}{N_k}, \qquad s(y)^2 = \frac{y}{w(y)}.$$
Then:
1. $s \gt 0$ on $(0, \infty)$ and $s$ is Lipschitz on every compact interval $[a, b]$ with $a \gt 0$ (stronger than the local Hölder-$1/2$ condition in Tsuzuki's Section 2.1).
2. $\int_1^\infty y/s(y)^2\,dy = \int_1^\infty w(y)\,dy \le 1 + \sum_{k=0}^\infty 3 \cdot 2^{-k} = 7 \lt \infty$.
3. On each band $[N_k, 2N_k]$, $s(y)^2 \le 2 \cdot 2^k N_k^2$. Using the $C^2$ bump $p(y) = ((y - N_k)(2N_k - y))^3$ supported on $[N_k, 2N_k]$, we have $s(y)^2 p''(y)/2 \ge -38 \cdot 2^k p(y)$, which yields
$$E_{3N_k/2}[Y_T] \ge N_k \exp(-38 \cdot 2^k T) = \exp(4^k \log 2 - 38 \cdot 2^k T)$$
for every $T \gt 0$ and every process satisfying the expectation identity `Solves` (which every solution in law stopped at $0$ satisfies by Itô's formula).

*What it does not say.* Lean proves the volatility properties, the finite integral, and the lower bound on $E_y[Y_T]$ for every process satisfying `Solves`. Three standard facts from stochastic analysis are taken from the literature on paper and not proved in Lean: (1) that a solution in law exists for locally Lipschitz $s$ (ensuring the class `Solves` is nonempty); (2) that $\int_1^\infty y/s(y)^2\,dy \lt \infty$ characterizes strict local martingales (Carr, Cherny and Urusov; Champagnat and Villemonais (3.1)); and (3) that $y \mapsto E_y[Y_T]$ is nondecreasing, so unboundedness implies the limit is infinite.

*Relation to another preprint.* G. He and H. Zhang, [arXiv:2208.08911v4](https://arxiv.org/abs/2208.08911) (12 August 2026), Theorem 1.1, states that for a killed one-dimensional diffusion $dX = dB - q(X)\,dt$ on $(0, \infty)$ with $q \in C^1$, if $0$ is a regular or exit boundary and $\infty$ is an entrance boundary (condition (i)), then convergence to the quasi-stationary distribution is exponentially uniform over all initial distributions (condition (iii)). Our example shows that Theorem 1.1, (i) implies (iii), does not hold as stated when $0$ is an exit boundary. A direct construction in He and Zhang's own coordinates (smooth drift $q$ via the Lamperti transform $X = F(U)$) is written out on paper in `HE_ZHANG_CHECK.md` and checked by a second reader in `STATEMENT_CHECK.md`: the step (3.8) (and (3.9) with it) applies the $L^1(\beta)$ bound (3.1) to the function $g/\eta_1$, which is unbounded near an exit boundary $0$, as though it held uniformly over all starting laws. We make no claim about the case of a regular boundary at $0$ (other than noting that step (3.8) does not follow as written) and do not touch the equivalence of (i) and (ii).

*Lean.* The theorem to read is `ForwardValue.forward_value_infinite` in [Main.lean](Main.lean) (commit `8edbe7945`, SHA-256 `5a31ecf7e1a609f6111998bca795a1d3605c156928c0eeaa881d65ed63cc6f99`). Lean 4.36.0 with Mathlib accepts the file (26 December 2026) with no `sorry` and no custom axioms: `#print axioms` names only `propext`, `Classical.choice`, and `Quot.sound`. The smooth Lamperti-transformed example against He and Zhang is on paper (`HE_ZHANG_CHECK.md`), not in Lean.

*Known before.* Sufficient volatility growth conditions for finiteness were proved by Ekström and Tysk (2009), Champagnat and Villemonais (2018, Theorem 3.1), and Tsuzuki (2025, Proposition 3). Champagnat and Villemonais (Remark 1) also noted that uniform finiteness could fail only when the speed measure exhibits strong oscillations near $\infty$. The strict-local-martingale integral criterion is from Carr, Cherny and Urusov and earlier work cited there.

*How we searched.* On 26 December 2026 we checked the newest version (`arXiv:2401.05549v4`), read citing-work title lists at Semantic Scholar (about 80 for `0908.4468`, 34 for `1506.02385`, 1 for `2401.05549`, 0 for `2208.08911`), opened and keyword-searched 16 related papers, ran seven web searches, and searched Zenodo (0 relevant hits). No valid earlier answer was found; He and Zhang (`arXiv:2208.08911v4`) is discussed above. Gaps: journal prints and standard diffusion textbooks (Itô and McKean, Borodin and Salminen) were not opened, and most citing works were read by title only.

*The proof.* Written out in `PROOF.md`, with the direct He and Zhang check in `HE_ZHANG_CHECK.md`, numerical finite-difference checks in `check.py` and `check_hz.py`, independent statement check in `STATEMENT_CHECK.md`, and second search in `SECOND_SEARCH.md`. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
