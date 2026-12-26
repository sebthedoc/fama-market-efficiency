# A forecast scored on two independent observations need not extend to dependent ones

Does a forecast that is scored on two independent observations always extend to dependent ones?

*Who asked.* Sebastian Casalaina-Martin, Rafael Frongillo, Tom Morgan and Bo Waggoner, Multi-Observation Elicitation, COLT 2017, PMLR 65, pages 449 to 464 ([arXiv 1706.01394](https://arxiv.org/abs/1706.01394), version 1 of 5 June 2017), Section 3, page 5 in both:

"More fundamentally, it is not clear whether such extensions should generally exist. (Proving or constructing a counterexample is an interesting open problem.)"

A forecaster reports a number about an unknown distribution $p$ and is charged a loss after the outcome is seen. The report with the least expected loss is then the property of $p$ that the loss brings out. The variance cannot be brought out with one report and one observation, but it can with one report and two independent observations. Two independent draws from $p$ are one draw from the joint distribution $p^2$. So one can ask for a property of all joint distributions of two observations, also dependent ones, that needs only one draw from the joint distribution and agrees with the old property on the $p^2$. For the variance there is one. The authors ask whether there always is.

*The answer.* No. We give a property of distributions on three outcomes that is brought out with one report and two observations. No property on all joint distributions that is elicitable with one report agrees with it on the pairs of independent draws. Elicitable is meant in the sense of the paper's Definition 5, which includes identifiability and allows a link. With two reports an extension does exist for this property.

*What it means for prices and markets.* A market maker or a bank that scores forecasts on several observations likes to treat them as independent. If the property extends, the score still says something definite when they are not, as with two loans hit by the same shock. The result says that this cannot be taken for granted. The paper is about scoring forecasts in general, and the theorem says nothing about how often the problem arises in practice.

*An example with invented figures.* A loan is paid late, paid on time or not paid at all, with the chances $25$, $25$ and $50$ percent. Two loans are drawn independently. Ask: if both end in the same way, how likely is it that both are not paid? The chance that both are not paid is $25$ percent, and that both end in the same one of the other two ways $12.5$ percent. So the answer is $2/3$. A forecaster can be brought to report it with one number $r$: the charge is $(1-r)^2$ if both loans are not paid, $r^2$ if both are late or both on time, and nothing if they differ. The expected charge is $1/12$ at $r=2/3$ and $3/32$, which is more, at $r=1/2$.

Now let the two loans depend on each other, so that always one is late and the other on time. They never end in the same way, and the charge is zero whatever is reported. This score picks out no number there. One could hope for another score that does. The theorem says that none with one report can work for all joint distributions and still give the right answer for all independent pairs.

*The exact theorem.* The outcomes are $0,1,2$. For a distribution $p$ let

$$
\Gamma(p)=\frac{p_0^2}{p_0^2+p_1^2+p_2^2}.
$$

It is the only minimizer of an expected loss with one report and two independent observations. It is also identified by two observations: there is a function $V_\Gamma(r,a,b)$ whose mean under $p^2$ is zero exactly for $r=\Gamma(p)$. But one cannot find a real-valued property $\hat{\Gamma}$ of the joint distributions on the nine pairs, a function $V(r,a,b)$ and a link $\psi$ such that

- for every joint distribution $q$ and every number $r$ the mean of $V(r,a,b)$ under $q$ is zero exactly if $r=\hat{\Gamma}(q)$, and
- $\psi(\hat{\Gamma}(p^2))=\Gamma(p)$ for all $p$ with three positive chances.

Nothing is assumed about $\hat{\Gamma}$, $V$ and $\psi$, not even that they are continuous.

*What it does not say.* An extension need not exist; for some properties, such as the variance, it does. The number of reports is the same on both sides, one. With two reports there is an extension here: report $q(0,0)$ and $q(1,1)+q(2,2)$, two plain expectations, and divide the first by the sum. Properties that a loss brings out without any function $V$ are not covered; the paper's Definition 5 asks for one. By an earlier result of Frongillo and Kash an extension to the mixtures of independent pairs does exist. The pair of loans that always differ is not such a mixture.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `no_indirect_identifiable_extension`; `gamma_directly_elicitable_2` and `gamma_identifiable_2` say that two observations bring the property out. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/casalaina-martin-frongillo-morgan-waggoner-2017-multi-obs-extension/Main.lean`. The loss is left out in the theorem, which makes it stronger: already the first two parts of the definition cannot be met. That two reports are enough is on paper and not in Lean.

*Known before.* The question, the definitions and the variance as an example are the work of the authors. That a loss on a set of distributions also brings out some extension on the mixtures of that set is due to Frongillo and Kash (2014). New is a property for which the extension to all joint distributions fails.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the arXiv paper, which has only one version, at the printed COLT paper, at twelve works that Semantic Scholar lists as citing it, at the home pages of two of the authors, at Crossref and at Zenodo. We found no earlier solution. OpenAlex was not asked, some pages of the authors could not be opened, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
