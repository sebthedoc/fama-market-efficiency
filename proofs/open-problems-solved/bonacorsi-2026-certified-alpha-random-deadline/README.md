# One constant threshold is best when a signal dies at an exponential time

What is the best test of a trading signal that may die at a random time?

*Who asked.* Nicolò Bonacorsi, Certified Alpha Capacity: Statistical Arbitrage When Learning Takes Time, [arXiv:2610.01115v2](https://arxiv.org/abs/2610.01115), 2026. Appendix D on page 30 ends with the sentence:

"This constant-threshold rule gives a constructive benchmark; the optimal random-deadline frontier remains open."

Somebody has found a trading signal and does not know whether it is worth anything. Evidence comes in over time. If the signal is good, the evidence drifts up, and if it is worthless, the evidence drifts down, with random moves in both cases. The signal can die before the evidence is clear, and then it is too late to use it. This random time is the *deadline*. A test says when to stop looking and whether to use the signal. Its *size* is the chance of using a worthless signal, and its *power* is the chance of using a good one in time. The *frontier* is the greatest power for each size. The paper computes size and power for one rule: use the signal as soon as the evidence reaches a constant threshold, if it is still alive.

*The answer.* In part. We treat the *exponential* deadline, the law for which the paper computes its benchmark: at each moment the signal dies with the same chance per unit of time, whatever its age. Then the rule with the constant threshold is the best of all rules, also of those that use the whole history of the evidence or a random choice. So the benchmark of the paper is the frontier for this law.

*What it means for prices and markets.* Prices are corrected by people who find a pattern, make sure that it is real and trade on it. If the pattern can vanish while they are still making sure, some real patterns are never used. The theorem gives the exact limit for this when the pattern has no age: no better statistics can raise the chance of using a good signal at the same risk of a false one. It also says that the demand for evidence should not be lowered as time goes by.

*An example with invented figures.* A signal has a yearly Sharpe ratio of $2$ if it is good and of $0$ if it is worthless. It dies after $1.6$ years on average. The trader accepts a chance of $\frac{1}{32}$ (about $3$ percent) to use a worthless signal. The best rule waits until the data are $16$ times as likely under a good signal as under a worthless one. A good signal is then used in time with the chance $\frac{1}{2}$, and no other rule does better. For a size of $5$ percent and a power of $90$ percent, such a signal would have to live for $13.2$ years on average. If the deadline were known and fixed, $2.1$ years would be enough.

*The exact theorem.* Let $Z$ be the logarithm of the likelihood ratio. It starts at $0$ and is a Brownian motion with variance $1$ per unit of time and the drift $\frac{1}{2}$ if the signal is good (law $P_1$) and $-\frac{1}{2}$ if it is worthless (law $P_0$). The deadline $H$ is exponential with the rate $\rho\gt0$, independent of $Z$, with the same law in both cases, and it is not known before it comes. A rule stops at a time $S$ and then uses the signal with a probability $\delta$ that may depend on all that was seen, but only if $S\lt H$. Let

$$
a_0=\sqrt{\frac{1}{4}+2\rho}+\frac{1}{2},\qquad a_1=a_0-1 .
$$

For $0\lt\alpha\lt1$ every rule of size at most $\alpha$ has a power of at most

$$
\alpha^{a_1/a_0},
$$

and the rule that uses the signal when $Z$ reaches $h=-\frac{\log\alpha}{a_0}$ before $H$ has exactly the size $\alpha$ and this power. A size of at most $\alpha$ and a power of at least $1-\beta\gt\alpha$ with $\beta\gt0$ can therefore be reached exactly when

$$
\rho\le\frac{r}{2(1-r)^2},\qquad r=\frac{\log(1-\beta)}{\log\alpha} .
$$

*What it does not say.* The sentence of the paper speaks of a random deadline, and Appendix D begins with a general one. For any law other than the exponential one nothing is shown here, and the best threshold may then move with time. The case in which the trader knows the deadline beforehand is another problem. The evidence is a Brownian motion, as in the paper.

*Lean.* The theorem to read is `exponential_deadline_frontier` in [Main.lean](Main.lean), and `critical_hazard_iff` is the limit for $\rho$. What Lean takes as given is the model: a continuous $Z$ that starts at $0$, one formula for the averages of its increments, the law $P_1$ by its density at fixed times, the exponential and independent $H$, and the time at which $Z$ reaches $h$. That Brownian motion has these properties is a known fact and is not proved there. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/bonacorsi-2026-certified-alpha-random-deadline/Main.lean`.

*Known before.* The model, the rule, its size and power and the formula for $\rho$ are from the paper. Once the size is given a price and the deadline is turned into a discount, the problem is that of the best time to use a perpetual American call option. McDonald and Siegel (The Value of Waiting to Invest, Quarterly Journal of Economics 101, 1986) solved it, and the book Optimal Stopping and Free-Boundary Problems by Peskir and Shiryaev (2006) has a full proof. So the best rule follows from known theory together with this reduction. Our proof is direct and does not use that solution. Tests with a random deadline have been studied before with other aims, for example by Frazier and Yu (2008), Dayanik and Yu (2013) and Novikov and Palacios-Soto (2020).

*How we searched.* On 26 December 2026 version 2 was the newest on arXiv, and OpenCitations listed no work that cites the paper. A second search was made by an AI session that had no part in the solution. It found no text that states this frontier. Semantic Scholar, OpenAlex and Zenodo gave no answer, and an article of 2026 by Campbell, Gaitsgori, Groenewald and Karatzas on a related problem could not be opened.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
