# A risk-averse market maker and a value without an upper limit

Does a model of informed trading still work when the value has a lognormal law that is not cut off?

*Who asked.* Kerry Back, Francois Cocquemas, Ibrahim Ekren and Abraham Lioui, Optimal Transport and Risk Aversion in Kyle's Model of Informed Trading, [arXiv 2006.09518](https://arxiv.org/abs/2006.09518), version 3 of 12 August 2021. Page 39, at the end of part A.3 of the online appendix, says:

"We can follow the same procedure to solve a lognormal model without truncation, though we have been unable to verify that the non-truncated model satisfies the assumptions of Theorem 4.1."

The authors report here what they could not show. They do not call it an open problem or a conjecture.

One trader knows what an asset is worth. Others trade for reasons of their own, which is called *noise*. The market makers see only the sum of all orders and set the price from it. In the well-known model of Kyle (1985) they do not mind risk. Here they do. Theorem 4.1 of the paper gives an equilibrium for this case under some assumptions. One of them says that the square of a certain quantity $\chi$ has a finite mean. This quantity says how much the risk aversion of the market makers changes the chance of each path of the orders. The authors solve an example in which the value of the asset is *lognormal*, so that its logarithm has a normal law, but is cut off at a highest value. The question is what happens without the cut.

*The answer.* The assumptions do not hold, for any values of the parameters with a risk-averse market maker. Already the mean of $\chi$ is infinite, and so is the mean of its square. The construction of the theorem divides $\chi$ by its mean to get the true chances of the paths. This cannot be done when the mean is infinite.

*What it means for prices and markets.* The noise can carry the price very high and bring it back again before the end. With a lognormal value the price grows exponentially with the orders. So the money at stake on such a path is enormous, and risk aversion counts it once more in an exponential. The chance of such a path is small, but it does not fall fast enough to make up for this. So the cut in the example of the paper is not only a convenience: this way of finding an equilibrium needs it. For a user of such models the lesson is that a lognormal value together with constant risk aversion calls for a check that the means are finite.

*An example with invented figures.* Let the risk aversion, the length of trading, the size of the noise and the spread of the logarithm of the value all be $1$. Take a path on which the noise rises to a height $H$ in the first third of the time, stays there and falls back to zero in the last third. The normal law gives such a path the weight $e^{-3H^2}$. At $H=5$ the price has gone up $148$ times, $\chi$ is about $e^{88}$ and the weight is $e^{-75}$. At $H=8$ the price has gone up $2981$ times, $\chi$ is about $e^{1597}$ and the weight is only $e^{-192}$. So the higher the path, the more it adds to the mean, without end.

*The exact theorem.* Let $B$ be a Brownian motion with continuous paths that starts at $0$, let $T,\sigma_z,\sigma_v,\alpha\gt0$, let $m$ and $\beta$ be any real numbers and put $Z_t=\sigma_zB_t$ and $\lambda=\frac{\sigma_v}{\sigma_z\sqrt{T}}$. Here $\alpha$ is the risk aversion and $\beta$ belongs to what the market makers hold at the start. The paper gives for the lognormal value without the cut

$$
\Gamma(t,y)=\frac{1}{\lambda}e^{m+\lambda y+\frac{(T-t)\sigma_v^2}{2T}}-\frac{1}{\lambda}e^{m+\frac{\sigma_v^2}{2}}
$$

and, in its formula (4.4) for one asset,

$$
\chi=\exp\left(-\alpha(Z_T-\beta)\Gamma_y(T,Z_T)+\alpha\Gamma(T,Z_T)+\alpha\sigma_z^2\int_0^T\Gamma_{yy}(t,Z_t)dt\right),
$$

where $\Gamma_y$ and $\Gamma_{yy}$ are the first and the second derivative in $y$. Then the mean of $\chi$ is infinite. So $\chi^2$ has no finite mean, and Assumption 4.1 of the paper, which Theorem 4.1 asks for, does not hold.

*What it does not say.* The assumptions of Theorem 4.1 are sufficient. When they fail, this way to an equilibrium is closed, but we do not say that there is no equilibrium of another form. Nothing here is against Theorem 4.1 or against the example with the cut, and both stay as they are. The result needs $\alpha\gt0$, so it does not concern market makers who do not mind risk. The lognormal law is the one under the risk-neutral chances, as in the procedure of the paper.

*Lean.* The theorems to read are `chi_mean_top` and `assumption41_fails` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/back-cocquemas-ekren-lioui-lognormal/Main.lean`. The file states the first two conditions of Assumption 4.1, the finite means of $\chi^2$ and of $\chi^{-1}$. The third condition is left out, and it is not needed, because the first one fails. The theorem `value_lognormal` in the file shows that the value is lognormal.

*Known before.* The reason behind the proof is classical. For interest rates with a lognormal law, Sandmann and Sondermann, Mathematical Finance 7, 1997, 119 to 125 ([10.1111/1467-9965.00027](https://doi.org/10.1111/1467-9965.00027)), state that expected returns from rolling over are infinite, even over a very short time. We read the abstract of that article. It goes back to a working paper by Hogan and Weintraub (1993), which we did not open. Bose and Ekren (arXiv 2008.06377, Remark 3.1) say that the lognormal law does not satisfy an assumption of their own, in another model, in which the informed trader is the one who is averse to risk. What we add is the answer for the model here, where the value at the end depends on the same path and the other terms of the formula count too.

*How we searched.* On 26 December 2026 we read the titles of the $19$ works that Semantic Scholar lists as citing the paper, searched the texts of those on arXiv for the question, and looked at the later papers of the authors. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Some gaps remain: the record of the paper at SSRN (number 3628726, 2020, under a slightly different title) could not be opened, some citing works were seen only by title, and OpenAlex was not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
