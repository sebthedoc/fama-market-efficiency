# With few informed investors the same market can have three price rules

Is the linear equilibrium unique when investors trade at two dates and some of them are informed?

*Who asked.* Snehal Banerjee, Bradyn Breon-Drish, Ron Kaniel and Ilan Kremer, On the voluntary disclosure of redundant information, Journal of Economic Theory 214 (2023), 105743 ([10.1016/j.jet.2023.105743](https://doi.org/10.1016/j.jet.2023.105743)), page 23, in the proof of Lemma 1:

"While we have been unable to prove analytically that there is a unique solution of $H(B_2)=0$, we have verified numerically over an extensive range of parameter values that there is only one solution for each given set of parameters."

The article calls this neither an open question nor a conjecture. It says what the authors could not prove, and what their computations found.

A share is traded at two dates. At each date some of the investors know a part $\theta$ of its value, and the others try to read it from the prices. How much is on offer is random, so a price tells about $\theta$ but not exactly. In a linear equilibrium each price is a sum of the news with fixed weights. The article shows that all weights follow from one number, $B_2$: how strongly the price at the second date moves with the news that it carries about $\theta$. This number solves the equation $H(B_2)=0$. The question is whether it has one solution only.

*The answer.* It can have more. Let $\lambda_2$ be the share of the investors at the second date who are informed. If $\lambda_2\ge\frac{1}{9}$, there is exactly one solution, and so exactly one linear equilibrium, whatever the other parameters are. For every $\lambda_2$ below $\frac{1}{9}$ there are markets with at least three. Each of them is an equilibrium with its own prices.

*What it means for prices and markets.* If two or more equilibria exist, the same facts can go with different price rules, and the first price can tell much or little about the value without any change in the market itself. The way there is a loop between the dates. Suppose the second price is expected to react little to the news. Then informed investors who buy at the first date run little risk from the second price. They trade more on what they know, and the first price tells more. So there is less left for the second price to tell, and it does react little. If it is expected to react strongly, the same loop runs the other way. The theorem says that this cannot give several equilibria if at least one ninth of the investors at the second date are informed. In this case the finding of the authors from their computations was right, and it is now proved.

*An example with invented figures.* Without any price the standard deviation of $\theta$ is $5$ euros. At the first date $35$ percent of the investors are informed and at the second date $9$ percent. The other parameters are chosen for the example. There are three linear equilibria. If the news about $\theta$ that comes with the second price is one euro better, this price is higher by $17$ cents in the first equilibrium, by $32$ cents in the second and by $51$ cents in the third. An investor who sees only the first price is left with a standard deviation of $\theta$ of $0.15$ euros in the first equilibrium, $0.29$ euros in the second and $0.47$ euros in the third. The market is the same each time.

*The exact theorem.* A market is given by the risk aversion $\gamma\gt0$, the precisions $\tau_\theta,\tau_u,\tau_z,\tau_\eta\gt0$ (one over the variance), the means, the shares $\lambda_1$ and $\lambda_2$ of informed investors at the two dates, both in $(0,1]$, and $x$, which is $1$ if the firm has a short-term project and $0$ if not. The share pays $V=\bar{V}+x\eta+\theta+u$. The supply at date $t$ is $\bar{Z}+z_t$. All random terms are normal and independent. Investors have constant absolute risk aversion, and $x\eta$ is known to all at the second date. A linear equilibrium has the prices

$$
P_1=A_1+B_1s_1,\qquad P_2=A_2+B_2s_2+C_2s_1+x\eta,\qquad s_t=\theta+b_tz_t,
$$

such that both groups of investors choose best at both dates and the supply is taken up. Two equilibria are different if one of the weights differs.

- Every market has at least one linear equilibrium, and the linear equilibria are exactly the solutions $B_2\gt0$ of the equation.
- Let $\lambda_2\in(0,1]$ and $x$ be given. Every market with these has exactly one linear equilibrium if and only if $\lambda_2\ge\frac{1}{9}$.
- If $\lambda_2\lt\frac{1}{9}$, there is a market with these and at least three linear equilibria, both for $x=0$ and for $x=1$.

*What it does not say.* Lemma 1 of the article says that an equilibrium exists, and that stands. The shares $\lambda_1$ and $\lambda_2$ are given here, as in this lemma. In the next step of the article investors choose whether to become informed. We say nothing about how many equilibria there are after that step, nor about the results of the article on disclosure. Below one ninth some markets have several equilibria and not all. In random trials most still had one. The exact number of equilibria is not shown, nor which one would come about. Prices that are not linear are not treated.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `unique_iff`; `Market.equilibrium_iff`, `Market.existsUnique_equilibrium` and `three_equilibria` are its parts. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/banerjee-et-al-2023-redundant-information-uniqueness/Main.lean`. The best demands, the clearing of both markets and the step to one equation are proved in the file. Two things are written into the definition as in the article: the updating of beliefs for normal variables, and that investors can read $s_1$ and $s_2$ from the prices. That our equation is the long formula (36) of the article was checked on paper and with exact numbers.

*Known before.* The model, the equation and the existence of a solution are the work of the four authors. With one trading date Breon-Drish (Review of Economic Studies, 2015) proves uniqueness for a wide class of such markets. Several linear equilibria are known from other markets with private information: Ganguli and Yang (2009), Barlevy and Veronesi (2008) and Manzano and Vives (2011). What is added here are the markets with three equilibria in this model and the exact line at one ninth.

*How we searched.* The search was made on 26 December 2026. It looked at the printed article, at the works that Crossref, OpenCitations and Semantic Scholar list as citing it (three in all, seen by title only), at later papers of the authors and at older theorems on uniqueness. There is no correction at Crossref. We found no earlier solution. Some gaps remain: the list of citing works at OpenAlex was not read, and the full texts of the three citing works were not opened. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
