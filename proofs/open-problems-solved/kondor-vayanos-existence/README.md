# Arbitrageurs who get richer do not always become less careful

Do richer arbitrageurs always become less careful if those who hedge with them live long?

*Who asked.* Péter Kondor and Dimitri Vayanos, Liquidity Risk and the Dynamics of Arbitrage Capital, [Journal of Finance 74 (2019)](https://doi.org/10.1111/jofi.12757), 1139 to 1173. In the authors' version of 27 February 2019 the sentence stands on page 16:

"In the long-lived case, we have not been able to show existence and monotonicity properties, but we do show that the limits at zero and infinity are the same as in the short-lived case."

Some investors, the hedgers, want to get rid of a risk. Others, the arbitrageurs, take it over for a reward. How much they take over depends on their wealth $w$, and their wealth goes up and down with the risks they took. The paper asks how this moves prices. Two functions describe the equilibrium. From one of them, $q$, one gets the marginal value of the arbitrageurs' wealth. From it follows also $A(w)$, their dynamic risk aversion: how careful they are at the wealth $w$, with all their future chances taken into account. If the hedgers live only for a moment, the paper proves that the equations have a solution, and how $q$ and $A$ move with wealth. If they live long, it assumes the solution.

*The answer.* It has three parts.

- A solution exists for all parameters, with every limit that the paper lists.
- $q$ moves with wealth as in the short-lived case, and $A(w)$ lies between $\frac{1}{w}$ and $\frac{\gamma}{w}$, for all parameters. Here $\gamma$ is the risk aversion of the arbitrageurs.
- $A(w)$ falls with wealth for every hedging demand if and only if $\gamma\le\frac{\rho}{r}$, where $\rho$ is the discount rate of the arbitrageurs and $r$ the interest rate. If $\gamma$ is larger, $A$ rises over a range of wealth once the hedging demand is large enough.

The paper does not ask for the line $\gamma=\frac{\rho}{r}$. It is our addition. It belongs to long-lived hedgers only: with short-lived hedgers $A$ falls for every $\gamma$, as the paper proves.

*What it means for prices and markets.* The usual story of arbitrage capital is that losses make arbitrageurs more careful, just when others need them most, and that gains make them bolder. With long-lived hedgers this story is right in the model, whatever the demand for hedging, as long as the arbitrageurs' risk aversion is at most $\frac{\rho}{r}$. The paper assumes $\rho\gt r$, so this covers all arbitrageurs who are no more risk averse than logarithmic utility ($\gamma=1$), and some who are more. For the others a large enough demand for hedging creates a range in which they become more careful as they get richer. The more impatient the arbitrageurs are compared with the interest rate, the more risk aversion the usual story allows. The paper reports from numerical solutions that $A$ falls. That is right for the solutions it shows. It is not a rule for all parameters.

*An example with invented figures.* Take $\gamma=1$ first. Then $A(w)=\frac{1}{w}$ exactly. Arbitrageurs with $50$ million euros are twice as careful as with $100$ million. Now take $\gamma=3$, an interest rate of $5$ percent, arbitrageurs who discount the future with $6$ percent, hedgers with a risk aversion of $1$ per million euros, and a very large demand for hedging ($z=1000$). Here $\frac{\rho}{r}=1.2$, so $\gamma=3$ lies above the line. By our computation $A$ falls at first as they get richer, down to $0.0091$ per million at a wealth of $178$ million. Then it rises to $0.0101$ at about $257$ million, and after that it falls again. So over this range they become about a tenth more careful while their wealth grows by almost half. These figures come from a computation and not from a proof. With $\gamma=1.2$ or less and the same rates $A$ would fall at every wealth, for this demand and for any other. That is proved.

*The exact theorem.* Let $r\gt0$, $\rho\gt r$, $\alpha\gt0$, $\gamma\gt0$ and $S\gt0$, and let $m$ and $\bar{\rho}$ be any real numbers. Here $S$ and $m$ are the variance and the mean of the hedgers' endowment per unit of time. Let $z=\frac{\alpha^2S}{2(\rho-r)}$ and $A(w)=\frac{\gamma}{w}-\frac{q'(w)}{q(w)}$. The equations (26) and (27) of the paper are

$$
1=\frac{q^{-1/\gamma}-r}{\rho-r}Aw-\frac{z(A'+A^2)}{(\alpha+A-F')^2},
$$

$$
1=\frac{rF-r\log r-\alpha m+\rho-\bar{\rho}}{\rho-r}+\frac{q^{-1/\gamma}-r}{\rho-r}F'w-\frac{z(F''-A(2\alpha+A-2F'))}{(\alpha+A-F')^2}.
$$

A solution is a pair of functions $q\gt0$ and $F$ on $w\gt0$, both twice continuously differentiable, such that $A(w)w$ has a positive limit at zero, $q$ has a positive limit at infinity and $F$ has finite limits at both ends.

- For all these parameters there is a solution. It has all the limits of Theorem 1 of the paper, and $F'(w)w$ and $F''(w)w^2$ go to zero at both ends.
- In it, if $\gamma\lt1$, then $\frac{\gamma}{w}\lt A(w)\lt\frac{1}{w}$ and $q$ is strictly decreasing. If $\gamma\gt1$, then $\frac{1}{w}\lt A(w)\lt\frac{\gamma}{w}$ and $q$ is strictly increasing. If $\gamma=1$, then $q=\frac{1}{\rho}$ and $A(w)=\frac{1}{w}$.
- In it, $F'\gt0$. The authors know this from numerical solutions.
- Fix all parameters but $S$. $A$ is strictly decreasing in every solution for every $S\gt0$ if and only if $\gamma\le\frac{\rho}{r}$.
- If $\gamma\gt\frac{\rho}{r}$, there is an $S_0$, which may depend on the other parameters, such that for every $S\ge S_0$ and in every solution $A$ rises somewhere.
- One case with numbers: at $r=1$, $\rho=2$, $\alpha=1$, $\gamma=100$ and $S=200000$ there is a solution with all these limits, and in every solution $A$ rises somewhere.

The solution is the only one, which is problem 128 on this page. So what is said here of this solution holds for every solution.

*What it does not say.* The line $\gamma=\frac{\rho}{r}$ is about all hedging demands together. For $\gamma$ above it and one given demand we do not say whether $A$ falls. We do not say how large the demand must be before $A$ rises somewhere, nor that there is one critical demand. The result is about the equations of the paper, as its Theorem 1 is. We do not treat how the solution changes with the parameters, nor that the value functions built from $q$ and $F$ are optimal.

*Lean.* The theorems to read are `KV.fullStatement` and `KV.exists_and_not_monotone` in [KV/Main.lean](KV/Main.lean). The equations and the properties are defined in [KV/Statement.lean](KV/Statement.lean), and that $F'\gt0$ is `KV.exists_with_F'_pos` in [KV/FPrime.lean](KV/FPrime.lean). The line $\frac{\rho}{r}$ is `KV.thresholdStatement`, and the part on large demand is `KV.largeSStatement`, both in [KV/ThresholdLarge.lean](KV/ThresholdLarge.lean), with their words in [KV/StatementT.lean](KV/StatementT.lean). That every solution has all the properties is `KV.exactlyOneStatement` in [KV/Unique3.lean](KV/Unique3.lean). The folder has 40 files, some of them for problem 128. Lean 4.36.0 with Mathlib accepts them all, built from an empty folder (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run them, in the folder `proofs/lean`: `lake exe cache get`, then `bash ../open-problems-solved/kondor-vayanos-existence/build.sh .`, which checks the files in the right order.

*Known before.* The model, the equations, the limits and the whole short-lived case are the work of Kondor and Vayanos. They show that a solution with long-lived hedgers must have these limits if it exists. Existence theorems for related markets are due to Karatzas and Žitković (2003) and to Kardaras, Xing and Žitković (2017). They have other assumptions and do not give this one. Neave (Journal of Economic Theory, 1971) studies when decreasing risk aversion carries over from a person's utility to the value of wealth. We could not open this article and know it from a later paper. That it can also fail to carry over is known in general. What is added here is the exact line for this model. He, Kondor and Li (2026) work with short-lived hedgers.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper from 2014 to 2019 and its internet appendix, at later works of the authors, at the titles of the 57 works that OpenCitations lists as citing it, at Zenodo and at the web. We found no earlier proof, and no report that $A$ can rise with wealth. A further search on the same day looked for the line $\gamma=\frac{\rho}{r}$ in the paper, in later papers of the authors and in older work on saving and portfolio choice. We found no earlier statement of this line. Seven older papers on related markets could not be opened, so we do not know what they hold: Dumas (1989), Wang (1996), Basak and Cuoco (1998), Cvitanić, Schachermayer and Wang (2001), Chan and Kogan (2002), Bhamra and Uppal (2009) and Gârleanu and Panageas (2015). Semantic Scholar did not have the paper. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
