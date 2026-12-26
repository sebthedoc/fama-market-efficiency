# A seller of information does best with a separate noise for each buyer

Can a seller of information earn more than by giving each buyer a signal with their own noise?

*Who asked.* Anat R. Admati and Paul Pfleiderer, A Monopolistic Market for Information, [Journal of Economic Theory 39 (1986)](https://doi.org/10.1016/0022-0531(86)90052-9), 400 to 438, page 430, the first of two conjectures there:

"Can the monopolist do better (with or without discrimination) than in the personalized allocation? We conjecture that the answer is negative. We do not have an argument that applies to all feasible allocations."

Somebody knows more than others about what an asset will pay, and sells this knowledge to traders. The traders then trade with each other, and the price gives part of the knowledge away. The more the price tells, the less a signal is worth. So the seller may add noise to what is sold. The noise can be the same for all buyers, as in a printed newsletter, or a separate one for each, or anything in between. In the personalized allocation everybody gets a signal, and each signal has its own independent noise, always of the same variance.

*The answer.* The conjecture is true. No feasible way of selling the information earns more than the best personalized allocation. This holds whatever the variances and covariances of the noises are, whoever gets a signal and whoever does not, and also if the seller may charge each buyer another price.

*What it means for prices and markets.* A seller of research has a reason to make it less exact and to give each client a slightly different version. The errors of the clients then cancel out in the price. The price shows what they all have in common, and each client still knows something that it does not show. If all got the same noisy report, the noise itself would move the price, and each buyer could learn a part of the others' knowledge from it. The seller is not better off with a mixture either, such as a few groups with one report each. This is a statement about one seller and price-taking traders in a model with normal variables.

*An example with invented figures.* What a share will pay has a standard deviation of $10$ euros. The seller knows the amount exactly. There are many traders with a risk tolerance of $2000$ euros each, and the random supply has a standard deviation of $200$ shares per head. If the seller gives everybody the exact amount, the price shows it, and the information is worth nothing. The best the seller can do is to add to each trader's signal a separate error with a standard deviation of $10$ euros. The price alone then takes away half of the variance, and price and signal together two thirds. Each pays $405.47$ euros. If all get a signal with the same error, the best size of the error is $10$ euros too, but each trader pays only $287.68$ euros.

*The exact theorem.* The payoff $F$ has the variance $1$. The seller knows $F+\theta$, where $\theta$ has the variance $s\ge0$. There is a continuum of traders with exponential utility and the same risk tolerance $\rho\gt0$. A feasible allocation gives trader $v$ the signal $Y_v=F+\theta+\varepsilon_v$ or nothing. The noises $\varepsilon_v$ are normal, with any variances and covariances. The supply $Z$ has the variance $\sigma\gt0$. In equilibrium each trader forecasts $F$ from the own signal and the price $P$, demands $\rho$ times the forecast less the price, divided by the remaining variance, and the market clears. The seller earns

$$
\frac{\rho}{2}\int\log\frac{\text{Var}(F\mid P)}{\text{Var}(F\mid Y_v,P)}dv.
$$

For all $s\ge0$, $\sigma\gt0$ and $\rho\gt0$ there is a personalized allocation with an equilibrium such that no equilibrium of any feasible allocation earns more. Everybody is informed in it, all noises have one variance, and the noises of any two traders are independent. With $k=\sigma/\rho^2$ and $A=\min(\sqrt{k/(1+s)},1/s)$ the largest profit is

$$
\frac{\rho}{2}\log\left(1+\frac{kA}{A^2(1+s)+k}\right).
$$

*Conventions.* The noises are independent of $F$, as in the paper, and of the seller's own error $\theta$. The second is not an extra assumption, since the seller knows only the sum $F+\theta$. Independent noises average out over the traders, as in footnote 17 of the paper. The integral over traders is defined so that this holds. The formula for what a trader pays, (3.1) in the paper, is taken from there.

*What it does not say.* This is the first of two conjectures on that page. The second says that among the best allocations only the personalized one is viable for all parameters. We do not claim it. Several sellers, traders who move the price themselves and variables that are not normal are not treated.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `personalized_is_optimal`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/admati-pfleiderer-personalized-allocation/Main.lean`. The equilibrium is defined in the file by the forecasts, the demands and market clearing, and the form of the price is not assumed. That the price paid for a signal follows from the utility of the traders is not derived in Lean.

*Known before.* The model, the personalized allocation and the conjecture are the work of Admati and Pfleiderer. They proved it against signals with one common noise, against sales to equal groups and against mixtures with a common noise. Their article of 1990, Direct and Indirect Sale of Information, still claims only that personalized noise is best "within a broad set of selling strategies". Two later results come near. García and Sangiorgi (2011, Proposition 5) treat finitely many traders who move the price, with one precision and one correlation for all, and find the lowest correlation best. Bimpikis, Crapis and Tahbaz-Salehi (2019) treat firms that compete in quantities, with one precision and one correlation for all, and find no correlation best. A test for when several signals can be sold side by side, which bears on the second conjecture, is due to Admati and Pfleiderer (1987, Lemma 5.1, as reported by Tsubonuma, 1991).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the later articles of the authors, at Admati's list of publications, at works that cite the paper (343 in Semantic Scholar, read by title and, where there was one, by abstract), at works that cite the article of 1987, at Zenodo, at GitHub and at the web by topic. We found no earlier proof. We could not open the authors' article of 1987, Viable Allocations of Information in Financial Markets, itself. Its abstract does not mention the conjecture, and the article of 1990 speaks against an answer there. OpenAlex was not read, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
