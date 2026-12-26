# The equations of arbitrage capital have only one solution

Can the equations of a well-known model of arbitrage capital have a second solution?

*Who asked.* Péter Kondor and Dimitri Vayanos, Liquidity Risk and the Dynamics of Arbitrage Capital, [Journal of Finance 74 (2019)](https://doi.org/10.1111/jofi.12757), 1139 to 1173. In the authors' version of 27 February 2019 the sentence stands on page 18, after Theorem 1, and is about short-lived hedgers:

"Our construction yields a unique solution over $(0,\infty)$, although it does not rule out the possibility that other solutions (constructed differently) may exist."

The authors say this as a limit of their construction. They call it neither an open question nor a conjecture.

Some investors, the hedgers, want to get rid of a risk. Others, the arbitrageurs, take it over for a reward. How much they take over depends on their wealth $w$, and their wealth goes up and down with the risks they took. The equilibrium is described by a function $q(w)$, from which one gets the marginal value of the arbitrageurs' wealth. It has to solve a differential equation for all $w\gt0$. The equation comes without starting values: at zero wealth and at very large wealth the paper only asks that certain limits exist. So it is not plain from the start that only one function fits.

*The answer.* No other solution exists, for all parameters. Nothing is added to the conditions of the paper. In particular we do not assume that the arbitrageurs' dynamic risk aversion is positive or that it falls with wealth. That it is positive is proved. With the existence theorem of Kondor and Vayanos there is exactly one solution of the equation.

The same holds when the hedgers live long. Then there are two equations, for $q$ and for a second function $F$, and again exactly one solution. That a solution exists in that case is problem 121 on this page.

*What it means for prices and markets.* The paper proves many things about prices for the solution that it constructs: how risk premiums, volatility and the arbitrageurs' positions move when the arbitrageurs gain or lose wealth, and what happens when a parameter changes. If there were a second solution, the same market could follow other rules, and these results would hold for one of them only. Now they hold for the only solution there is. The equations do not leave room for a second pattern of prices that rests on the same facts.

*An example with invented figures.* Take arbitrageurs with $\gamma=1$, who discount the future with $4$ percent a year. The authors note that in this case the constant $q=\frac{1}{0.04}=25$ is a solution. In it the arbitrageurs consume $4$ percent of their wealth in a year. With $50$ million euros this is $2$ million. Their dynamic risk aversion is $\frac{1}{50}=0.02$ per million, and with $100$ million it is $0.01$. Until now one could ask whether some other function, not a constant, solves the same equation and gives other figures. The theorem says that none does.

*The exact theorem.* Let $r\gt0$, $\rho\gt r$, $\alpha\gt0$, $\gamma\gt0$ and $S\gt0$. Here $r$ is the interest rate, $\rho$ the arbitrageurs' discount rate, $\gamma$ their risk aversion, $\alpha$ the hedgers' risk aversion and $S$ the variance of the hedgers' endowment per unit of time. Let $z=\frac{\alpha^2S}{2(\rho-r)}$ and $A(w)=\frac{\gamma}{w}-\frac{q'(w)}{q(w)}$. With short-lived hedgers the equation (26) of the paper is

$$
1=\frac{q^{-1/\gamma}-r}{\rho-r}Aw-\frac{z(A'+A^2)}{(\alpha+A)^2}.
$$

A solution is a function $q\gt0$ on $w\gt0$, twice continuously differentiable, such that $\alpha+A$ is never zero, the equation holds for all $w\gt0$, $A(w)w$ has a positive limit at zero and $q$ has a positive finite limit at infinity. Then any two solutions are equal for all $w\gt0$.

With long-lived hedgers the equations are (26) and (27) for the pair $q$ and $F$, with $F'$ in the denominators, as they are written under problem 121. A solution must then also have finite limits of $F$ at zero and at infinity. For all parameters there is exactly one.

*What it does not say.* The theorem is about the equations. It says that there is exactly one solution of the equations, and not that the market has exactly one equilibrium: the form of the value functions is assumed, as in the paper. Solutions on a part of $w\gt0$ only, or with another behaviour at the ends, are not covered. For short-lived hedgers the existence of a solution is the theorem of Kondor and Vayanos and is not in our Lean files, apart from one example.

*Lean.* The theorem to read is `KV.shortUniqueStatement` in [KV/Short2.lean](../kondor-vayanos-existence/KV/Short2.lean). For long-lived hedgers it is `KV.exactlyOneStatement` in [KV/Unique3.lean](../kondor-vayanos-existence/KV/Unique3.lean), which contains existence. What a solution is stands in [KV/StatementU.lean](../kondor-vayanos-existence/KV/StatementU.lean) and [KV/Statement.lean](../kondor-vayanos-existence/KV/Statement.lean). That the definition for short-lived hedgers is not empty is shown by `KV.shortEx_solution` in [KV/Short3.lean](../kondor-vayanos-existence/KV/Short3.lean), with $\gamma=1$ and $q=25$. The files stand in the folder of problem 121, since the two problems share most of them. There are 40 in all. Lean 4.36.0 with Mathlib accepts them (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run them, in the folder `proofs/lean`: `lake exe cache get`, then `bash ../open-problems-solved/kondor-vayanos-existence/build.sh .`, which checks the files in the right order.

*Known before.* The model, the equations and the existence of a solution with short-lived hedgers are the work of Kondor and Vayanos. They also show that the limits at zero and at infinity are uniquely determined (page 17). What is added here is that the whole function is. The nearest published result of this kind that we found is by Guasoni, Larsen and Leoni (Journal of Differential Equations 448, 2025, article 113694), who prove existence and uniqueness for the equation of another market. The last step of our proof, a comparison of two solutions at the point where they differ most, is standard. For long-lived hedgers the main equation is the derivative of an equation for the choices of one single person, and for such equations there is a known way to uniqueness that we did not use.

*How we searched.* The search was made on 26 December 2026. It looked at the paper and its internet appendix, at later papers of the authors, at the titles of the $57$ works that OpenCitations lists as citing it and at general theorems on such equations. We found no earlier proof. In a paper of July 2026 He, Kondor and Li still write, about another expression, that they "have not ruled out the existence of a solution where this expression is always negative". Some works could not be opened, so we do not know what they hold: Zentefis (2022), Fardeau (2024), Moradi (2025), Kondor's survey (2025), He and Krishnamurthy (2012 and 2013), Basak and Cuoco (1998) and the section on comparison in the textbook of Gilbarg and Trudinger. Semantic Scholar refused. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
