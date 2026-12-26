# The price moves less than the traders' average estimate

Does the price always move less than the average estimate?

*Who asked.* Albert S. Kyle, Anna A. Obizhaeva and Yajun Wang, Smooth Trading with Overconfidence and Market Power, *Review of Economic Studies* 85(1), 2018, pages 611 to 662, Section 4.3:

"A comparison of equations (35) and (49) reveals that the price equals the average estimate of fundamental value $\frac{1}{N} \sum_n F_n(t)$ if and only if $C_G = 1$ in equation (35). Since we always find $C_G \lt 1$ in numerical calculations, we conjecture that $0 \lt C_G \lt 1$ in any equilibrium with trade."

*The answer.* The conjecture is right for the equilibria that the authors describe, in which what a trader expects to gain is a quadratic function of holdings and signals. It is right as well for every equilibrium in which that function is twice continuously differentiable and solves the Bellman equation (A38) of the paper.

*What it means for prices and markets.* One might expect a market price to be the average of what the traders think an asset is worth. In this market it is not, even though everybody can read the average off the price. Each trader believes that their own information is better than the others think it is. So each expects the others to change their minds in time, and trades on where the price will go next, not only on what the asset is worth. When the traders on average expect more growth, the price rises, but by less than their own estimates do. The theorem says that this holds for every number of traders from three on and for every strength of their disagreement, as long as there is trade.

*An example with invented figures.* Ten traders watch the growth of a dividend. Each gives their own signal sixteen times the precision that they give to the signal of another. The rate of interest is $5$ percent a year. In the equilibrium with trade $C_G$ is about $0.773$. Suppose now that the dividend stands still and that all ten come to expect more growth, so that on average they hold the asset to be worth $10$ more than before. The price then rises by $7.73$. (In the letters of the paper: $N=10$, $\tau_H=0.16$, $\tau_L=0.01$, $\tau_0=0.04$, $r=0.05$, $\alpha_G=0.1$. The other numbers do not matter for $C_G$.)

*The exact theorem.* There are $N\ge 3$ traders. The interest rate $r$, the risk aversion $A$, the rates $\alpha_D$ and $\alpha_G$ at which dividend and growth return to their means, their volatilities $\sigma_D$ and $\sigma_G$, and the precision $\tau_H$ that a trader gives to their own signal are positive. The precision $\tau_L$ that a trader gives to the signal of another is zero or more. The rest is defined as in (24) and (25) of the paper. Suppose that $\gamma_P,\psi_{SS},\psi_{Sn},\psi_{nn},\psi_{nx},\psi_{xx}$ solve the six equations (A57) to (A62), that $\gamma_P\gt 0$ and $\gamma_S\gt 0$, and that

$$
\psi_{nn}x^2+2\psi_{nx}xz+\psi_{xx}z^2\le 0\quad\text{for all real }x,z.
$$

Then $0\lt C_G\lt 1$, where $C_G$ is defined by (A49). Such solutions exist exactly when the condition for trade (38) of the paper holds.

*From the market to the equations.* This part is on paper. By Theorem 3 of the authors, an equilibrium with trade solves the six equations with $\gamma_P$ and $\gamma_S$ above zero. The displayed condition holds because a trader without holdings may stop trading for ever, and what that is worth does not depend on the signals. It cannot be left out: Lean also has a solution of the six equations with $C_G=1$ in which a trader would do better never to trade.

*What it does not say.* Nothing is said about equilibria outside the two kinds named above, or about how far below one $C_G$ lies.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `KOW.Market.price_dampening`. The others are `KOW.Market.trade_and_dampening` and `KOW.Market.no_dampening_from_signs_alone`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kow-price-dampening/Main.lean`. Lean does not cover the step from the market to the equations. The figures of the example were computed apart from Lean, by two routes.

*Known before.* The model, the equations and the question are the work of the authors, who also show two limits: $C_G$ goes to one as trade dries up, and stays below one with very many traders who give the signals of others no weight. In a later paper (*Journal of Finance*, 2023) they prove that the price moves less than the average estimate where traders take the price as given: with two periods, and in the limit of many short periods. There no trader reckons with an effect on the price, as here.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the published paper and looked at later papers of the authors, at 73 works that cite the paper, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The full text of the authors' *Trading in Crowded Markets* was not opened; from what we could read about it, it treats the question by computed examples. OpenAlex and Google Scholar did not give their lists.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
