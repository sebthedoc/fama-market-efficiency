# With a reserve requirement in gold the interest rate can swing for ever

When people must hold a share of their savings in gold, does the interest rate always settle down?

*Who asked.* Jean Tirole, Asset Bubbles and Overlapping Generations, Econometrica 53(6), 1985, 1499 to 1528 ([10.2307/1913232](https://doi.org/10.2307/1913232)). On page 1511, about the assumption that the utility function is Cobb-Douglas, the article says:

"This assumption implies that savings depend only on the current wage, which simplifies the derivations considerably. I conjecture that the properties derived below hold for more general utility functions."

People live for two periods. The young work and save, and the old live on their savings. Savings go into capital, which firms use, or into things without a use of their own, such as gold, whose price is then a bubble. A law says that at least the share $\xi$ of all savings must be held in gold. Proposition 4 of the article describes the long run for Cobb-Douglas utility. Part (b) treats large requirements: the interest rate settles down at one value above the growth rate, and gold loses against capital in every period. The article calls such a loss a crash.

*The answer.* No, not for all more general utilities. We give an economy that meets the assumptions of the article, and the requirement $\xi=\frac{4}{5}$. It has an equilibrium in which the interest rate changes between $27$ and $12$ for ever. So part (b) of Proposition 4 fails there. Two limits belong to this answer. In the example people save less when the return on savings rises. The article allows this, but if savings never fall with the return, we do not refute the conjecture. And the requirement is large.

*What it means for prices and markets.* A rule that makes people hold a fixed share of their savings in one asset ties the price of that asset to how much capital there will be. If much capital is built the day after tomorrow, gold will be dear then, so gold bought tomorrow pays well. Savers who mainly want a certain income in old age then need to save less, and less capital is built tomorrow. Little capital is followed by much and much by little. The swing never dies out, although nothing outside changes and everybody foresees it. So such a rule need not calm a market. With Cobb-Douglas utility savings do not react to the return, and this loop is cut.

*An example with invented figures.* The numbers are those of the theorem, in thousands of euros for each worker. A generation with the wage $81$ saves $10$, of which $8$ in gold. Its savings grow to the $11$-fold, so it has $110$ in old age. The next generation has the wage $54$. It expects its savings to grow only to about the $3.07$-fold, and it saves $33.75$, of which $27$ in gold. Then the first situation comes back. The interest rates are $1200$ and $2700$ percent for a whole generation. If a generation lasts $30$ years, this is about $8.9$ and $11.7$ percent a year.

*The exact theorem.* The number of workers doubles each period, $n=1$. Capital $k$ for each worker produces $f(k)=81k^{1/3}$. The wage is then $54k^{1/3}$ and the interest rate $r=f'(k)=27k^{-2/3}$. Let $x$ be consumption when young and $c$ when old. The utility has two parts, which meet on the curve $c=q(x)$, where

$$
q(x)=\min\left(\frac{55x}{3},\max\left(\frac{11869}{115}+\frac{11x}{115},\frac{110x}{71}\right)\right).
$$

For $c\le q(x)$ it is $115\log x+V(c)$, and $V$ has the continuous slope

$$
V'(c)=\frac{575}{3c}\text{ for }c\le\frac{415}{4},\qquad V'(c)=\frac{1}{c-11869/115}\text{ for }\frac{415}{4}\le c\le110,\qquad V'(c)=\frac{1150}{71c}\text{ for }c\ge110.
$$

For $c\ge q(x)$ it is an increasing function of $\log c+\int_1^x\frac{11}{q(t)}dt$, chosen so that the two parts have the same values and slopes on the curve. The whole utility is strictly concave. In the equilibrium only the first part matters. The second makes sure that condition (7) of the article holds at every wage: the interest rate that clears the market falls with the wage.

Let $\xi=\frac{4}{5}$. Then the economy without gold has one steady state, with the interest rate $8.1\gt n$, so part (b) applies. There is one steady state in which the requirement binds, and its interest rate is above $n$ as well. And there is an equilibrium in the sense of Definition 4 of the article in which

$$
k_t=\frac{27}{8},1,\frac{27}{8},1,\ldots,\qquad r_t=12,27,12,27,\ldots,\qquad g_t=8,27,8,27,\ldots,
$$

where $g_t$ is the gold that each young person holds. Neither the interest rate nor the gold converges, and gold loses against capital in every period.

*What it does not say.* Part (a) of Proposition 4, on small requirements, and Propositions 5 and 6 are not touched. Whether the conjecture holds when savings never fall with the return is not claimed here either way. The article also assumes that the curvature of the utility is bounded above and away from zero. For the whole utility this is shown on paper and not in Lean. The second derivatives of the utility jump at some places. The jumps can be smoothed, which is also on paper only.

*Lean.* The theorem to read is `Tirole.AllWages.conjecture_fails` in [AllWages.lean](AllWages.lean). The assumptions of the article are collected in `Section2` and the equilibrium in `IsEquilibrium`. That savings are the one best choice at every wage and return is proved and not assumed. A second file, [Main.lean](Main.lean), has the same swing with the simpler utility $115\log x+V(c)$ for all $x$ and $c$. With that utility condition (7) is shown for wages from $54$ on only, and the wages in the equilibrium are $54$ and $81$. Further theorems there show that the requirement binds, that firms earn no more with any other amount of capital, that no other mix of gold and capital does better for a saver, that the goods market clears, and that the curvature of $V$ is bounded. Lean 4.36.0 with Mathlib accepts both files (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run the first, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/tirole-1985-reserve-requirement-general-utility/AllWages.lean`.

*Known before.* The model and Proposition 4 are from the article. That economies with generations can swing for ever when savings fall with the interest rate is known since Grandmont (1985), and with capital and money from Farmer (1986), Benhabib and Laroque (1988) and Jullien (1988). We know these from citations and have not read them. The nearest work that we read is Michel and Wigniolle, Cash-in-Advance Constraints, Bubbles, and Monetary Policy, Macroeconomic Dynamics 9, 2005, 28 to 56. It finds swings under another constraint, in which money is held in proportion to consumption in old age. It does not treat the conjecture.

*How we searched.* On 26 December 2026 we read the titles of all $638$ citing works that OpenCitations lists. A second search was made by an AI session that had no part in the solution, and it also covered Zenodo, DataCite, arXiv and theses. We found no earlier proof or refutation. Three texts could not be read: the longer version of the article (IMSSS Discussion Paper 440, 1983), where the general case would most likely stand, Jullien (1988), and the one-page erratum to the article in the same volume. OpenAlex was not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
