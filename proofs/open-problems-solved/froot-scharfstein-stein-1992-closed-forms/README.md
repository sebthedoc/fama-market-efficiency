# Formulas for a model of herding by short-term speculators

Is there a formula for how short-term speculators trade and for when noise is worth studying?

*Who asked.* Kenneth A. Froot, David S. Scharfstein and Jeremy C. Stein, Herd on the Street: Informational Inefficiencies in a Market with Short-Term Speculation, Journal of Finance 47(4), 1992, 1461 to 1484 ([10.1111/j.1540-6261.1992.tb04665.x](https://doi.org/10.1111/j.1540-6261.1992.tb04665.x)). They name two things that they could not do. On page 1471:

"We have not been able to derive closed form expressions for the endogenous variables $\lambda_1$, $\lambda_2$, $\delta_a$, and $\delta_b$."

After one more sentence they go on with "Provided the four equations, (10)-(13), have a solution". And in footnote 13 on page 1476:

"Numerical examples were required because we have not been able to derive explicitly the roots of the polynomial expression given by $EU_c=EU_v$."

The value of an asset is the sum of two parts, $a$ and $b$. Some speculators have learned $a$ and others $b$. Half of the orders are filled early and half late, and all speculators soon sell again. With the chance $\alpha$ the value becomes public before they sell. A small $\alpha$ thus means a short horizon. Then a speculator gains mainly if others trade on the same news a little later. Dealers set prices so that they expect no gain. The numbers $\delta_a$ and $\delta_b$ say how strongly the two groups trade on what they know, and $\lambda_1$ and $\lambda_2$ how strongly the early and the late price react to orders. In a second version some speculators, called chartists, study something that has nothing to do with the value. $EU_c$ and $EU_v$ are the expected gains of a chartist and of a speculator who knows the value.

*The answer.* Both can be written down. For the first, the four equations have exactly one solution in which all four quantities are positive, for every $\alpha$ above $0$ and up to $1$. It follows from the ratio of $\lambda_2$ to $\lambda_1$, and this ratio is a root of a cubic equation with a known formula. If the two groups have the same size, the formula is short and $\alpha$ drops out of it. For the second, $EU_c=EU_v$ is a cubic equation in the number of chartists. The three variances drop out. It has at most two roots in the range that matters, and we give a formula for them.

The word "positive" is needed. When $\alpha$ is small there can be more solutions, in which one group trades against its own news.

*What it means for prices and markets.* The article is a standard reference for the idea that short-term traders crowd on the same news, or even on news without content, because it pays to know what others will soon act on. The formulas show where this happens without trying out numbers. Two things can be read off. If the groups have equal size, the strength of trading and the reaction of prices do not depend on how short the horizon is. And whether noise is as good to study as the asset depends only on the number of speculators, the number of chartists and the horizon. How noisy the market is, and how much there is to know about the asset, does not matter for it.

*An example with invented figures.* Twenty speculators watch a share. Each of the two parts of its value has a standard deviation of $1$ euro, and other traders bring random orders with a standard deviation of $1000$ shares at each of two dates. If ten speculators know each part, each of them trades $316$ shares for every euro of news. An order of $1000$ shares then moves the early price by $53$ cents and the late price by $58$ cents, whatever the horizon is. If $16$ know one part and $4$ the other and $\alpha=\frac{1}{4}$, those in the large group trade $213$ shares for every euro and those in the small group $565$.

In the version with chartists let $\alpha=\frac{1}{1000}$, again with twenty speculators. The gains of the two kinds are equal at about $10.3$ and $19.1$ chartists, and in between a chartist gains more. With $\alpha=\frac{1}{250}$ they are equal at about $11.4$ and $16.5$. For $\alpha$ above about $0.0059$ there is no such number, and noise is never the better thing to study.

*The exact theorem.* Let $n_a,n_b\ge0$ be real numbers that are not both $0$, let $0\lt\alpha\le1$, and let the variances $\sigma_a^2$, $\sigma_b^2$ and $\sigma_\varepsilon^2$ be positive. Then equations (10) to (13) of the article have exactly one solution with $\delta_a,\delta_b,\lambda_1,\lambda_2\gt0$. It has $1\lt\frac{\lambda_2}{\lambda_1}\lt2$. For $n_a=n_b=n$ it is

$$
\delta_a=\delta_b=\delta=\sqrt{\frac{2\sigma_\varepsilon^2}{n(\sigma_a^2+\sigma_b^2)}},\qquad\lambda_1=\frac{2}{(n+2)\delta},\qquad\lambda_2=\frac{2}{(n+1)\delta}.
$$

For groups of different size put $D_i(t)=(n_i+2)-t(n_i+1)(1-2\alpha)$. The ratio $t=\frac{\lambda_2}{\lambda_1}$ is the smallest real root of

$$
n_a\sigma_a^2\left(n_a+2-(n_a+1)t\right)D_b(t)^2+n_b\sigma_b^2\left(n_b+2-(n_b+1)t\right)D_a(t)^2=0.
$$

This is a cubic equation, or a linear one if $\alpha=\frac{1}{2}$, and its root is given by the known formulas. The four quantities then follow from $t$, as [PROOF.md](PROOF.md) shows.

For the second question let $n$ be the number of speculators and $x$ that of the chartists, with $\frac{n}{2}\lt x\lt n$ and $0\lt\alpha\lt\frac{1}{2}$. In every equilibrium of equations (15) and (17) to (19) in which both kinds trade, $EU_v-EU_c$ has the same sign as

$$
4\alpha x^3+(2-4\alpha(n-1))x^2+(2\alpha n^2-3n)x+2\alpha n(n+2)+n^2.
$$

This has at most two positive roots. If it is negative somewhere between $\frac{n}{2}$ and $n$, it has exactly two roots there.

*What it does not say.* The case $\alpha=0$ is not covered. For some small $\alpha$ there are further solutions in which one group trades against its own news. PROOF.md has an example that was found by computation. At a number of chartists where both kinds gain the same, it need not be true that nobody wants to change sides, also not at the larger root. For twenty speculators and $\alpha=\frac{1}{250}$, a chartist at the larger root would gain by changing. So we do not say which roots are equilibria of the choice of what to study. The propositions and figures of the article are not put in question.

*Lean.* There are four files. The theorem on the one positive solution is `existsUnique_positive_solution` in [Main.lean](Main.lean), and the short formulas are `sym_closed_form` and `single_group_closed_form`. The formula for the ratio is `exactT_eq_of_root` in [Main_closed_form.lean](Main_closed_form.lean). It takes from `Main.lean` that there is exactly one root, and the two files are not joined in Lean. The cubic for the chartists is `cubic_reduction` in [Crossing.lean](Crossing.lean), with the count of roots in `exact_two_roots_of_neg`. The formula for its roots is `vietaRoot_is_root` in [Crossing_radicals.lean](Crossing_radicals.lean). Two short steps are on paper only: which of the formulas belong to the two roots between $\frac{n}{2}$ and $n$, and that an equilibrium with chartists exists at each of these roots. Lean 4.36.0 with Mathlib accepts the files (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run them, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/froot-scharfstein-stein-1992-closed-forms/Main.lean`, and the same with the other three.

*Known before.* The model, its equations and the propositions on herding are from the article. The formulas for the roots of a cubic are those of Cardano and Viète.

*How we searched.* On 26 December 2026 we looked for theses, notes and corrections on these equations, at the pages of the authors, and in Zenodo and Crossref. A second search was made by an AI session that had no part in the solution. We found no earlier answer. The article has more than $1200$ citing works, and we did not go through them as a whole. OpenAlex was not read for this, and DataCite did not reply.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statements against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
