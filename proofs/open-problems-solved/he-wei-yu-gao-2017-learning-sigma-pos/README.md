# A long contract with learning: the information rent rises with good performance

Does good performance always raise the information rent in the best long contract?

*Who asked.* Zhiguo He, Bin Wei, Jianfeng Yu and Feng Gao, Optimal Long-Term Contracting with Learning, Review of Financial Studies 30(6), 2017, 2006 to 2065 ([10.1093/rfs/hhx007](https://doi.org/10.1093/rfs/hhx007)). The appendix says on page 2055:

"What is more, although we cannot prove it rigorously, the optimal contract exhibits the “option-like” feature so that $\sigma_t^p\gt0$ which holds in all of our numerical examples."

An investor hires a manager for a long time. Nobody knows how good the project is, and both learn about it from its results. The investor cannot see how much the manager works. A manager who works less than agreed makes the result worse, and the investor then takes the project for a worse one than it is. Later results look good against this low expectation, and the manager is paid for that. What such a small deviation is worth to the manager is called the *information rent*, written $p$. The larger it is, the less the manager works at given pay for performance. In the best contract the rent moves with the results. Its *volatility* $\sigma^p$ says how much and in which direction: if it is positive, a result better than expected raises the rent.

*The answer.* Yes, at every level of the rent strictly between zero and its upper limit $\bar{p}$, under the condition (42) of the paper. At the two ends the volatility is zero, as the authors say in their Remark 2. The best contract starts at the upper end, so at the very start the volatility is zero too.

The answer rests on Proposition 2 of the paper, which gives the existence of the best contract and its main properties under condition (42). The sign follows from that proposition together with the formulas (38) of the paper.

*What it means for prices and markets.* Contracts of fund managers often pay for good results and do not punish bad ones as much. The paper explains such contracts by learning, and the sign of the volatility is part of this explanation. Until now the sign rested on numerical examples. Now it holds for all values that meet the condition of the paper. It does not yet prove that pay for performance itself rises after good results. For that one must also know that this pay rises with the rent, and we have not proved it.

*An example with invented figures.* Take the interest rate $r=0.5$, risk aversion $a=1$, volatility of the results $\sigma=8$ and speed of learning $\phi=0.5$. These are values that the paper uses too. The upper limit of the rent is about $0.01027$. A quarter of the way up the volatility of the rent is about $0.00024$, half of the way up $0.00031$ and three quarters of the way up again about $0.00024$. It falls to zero at both ends. These figures are computed, not proved.

*The exact theorem.* Let $r,a,\sigma,\phi\gt0$. The paper writes $V(p)$ for the value of the contract to the investor at the rent $p$, and $V_p$ and $V_{pp}$ for its first and second derivative. Its equation (37) says that $rV(p)$ is the largest value, over all $\beta$ and $s$, of

$$
(\beta-p)-\frac{(\beta-p)^2}{2}-\frac{ar\sigma^2}{2}\beta^2+V_p\left((\phi+r)p+\beta(ar\sigma s-\phi)\right)+\frac{1}{2}V_{pp}s^2.
$$

Here $\beta$ is the pay for performance and $s$ the volatility of the rent. Suppose that this holds for $0\lt p\lt\bar{p}$, that $V_p$ is differentiable from $0$ to $\bar{p}$ with $V_p(0)=\frac{1}{\phi}$, and that $V_p$ is not zero before $\bar{p}$. Then for every $p$ with $0\lt p\lt\bar{p}$ there is exactly one best pair, namely

$$
\beta^\ast=\frac{1+p-\phi V_p}{1+ar\sigma^2+a^2r^2\sigma^2\frac{V_p^2}{V_{pp}}},\qquad\sigma^{p\ast}=-ar\sigma\beta^\ast\frac{V_p}{V_{pp}},
$$

and $V_{pp}\lt0$, the denominator is positive, $\beta^\ast\gt0$ and $\sigma^{p\ast}\gt0$.

*What it does not say.* That there is such a function $V$ is Proposition 2 of the paper, proved there under condition (42). We did not prove it again. Outside this condition our theorem holds for every $V$ with the properties above, but we do not say that there is one. That the equation describes the best contract is also the work of the authors. The theorem is about levels of the rent and not about the path in time: at the start, when the rent is at its upper limit, the volatility is zero.

*Lean.* The theorem to read is `sigma_pos` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/he-wei-yu-gao-2017-learning-sigma-pos/Main.lean`. The file does not assume that $V$ is concave, that the denominator is positive or that condition (42) holds. The first two are derived. The theorem `sigma_ends` gives the value zero at the two ends.

*Known before.* The model, the equation, the formulas for $\beta^\ast$ and $\sigma^{p\ast}$ and Proposition 2 are from the paper. The proposition says that $V$ is concave, that the denominator is positive, that $V_p(0)=\frac{1}{\phi}$ and that $\bar{p}$ is the only zero of $V_p$. The sign follows from this and the formulas (38), as our proof shows. What we add is this conclusion, and that the concavity and the sign of the denominator already follow from the equation having a finite largest value.

*How we searched.* On 26 December 2026 we went through the titles of the $62$ works that OpenCitations lists as citing the article, looked for a correction or a later note by the authors and searched the web. The working paper of the Federal Reserve Bank of Atlanta (2016-10) has the same sentence. A second search was made by an AI session that had no part in the solution. We found no earlier published proof. Some gaps remain: the Internet Appendix of the article could not be opened, the citing works were seen only by title, and OpenAlex and Google Scholar were not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
