# The charges for a long and a short position bound the charge for a large move either way

Do the capital charges for a long and a short position bound the charge for a bet on any large move?

*Who asked.* Muqiao Huang and Ruodu Wang, Coherent Risk Measures and Uniform Integrability, Finance and Stochastics 30(2), 2026, 527 to 552 ([10.1007/s00780-026-00587-7](https://doi.org/10.1007/s00780-026-00587-7)). We quote the version [arXiv:2404.03783v3](https://arxiv.org/abs/2404.03783). Remark A.6 on page 28 says:

"It remains an open question whether property (A.1) holds for the class of law-invariant coherent risk measures. For this class, we did not find any example of $\rho\ne\mathbb{E}$ satisfying $s_\rho=\infty$, although we could not prove $s_\rho\lt\infty$ for all $\rho\ne\mathbb{E}$."

A *risk measure* $\rho$ turns a random loss into the capital that a bank must hold against it. Let $X$ be the loss of somebody who owns an asset. Then $\rho(X)$ is the charge for this long position and $\rho(-X)$ the charge for the opposite, short position. The *folding score* $s_\rho$ is the largest possible value of $\rho(|X|)$ divided by the larger of $|\rho(X)|$ and $|\rho(-X)|$. Property (A.1) says that it is finite unless $\rho$ is the mean $\mathbb{E}$. *Coherent* means that $\rho$ is monotone, adds sure amounts one for one, grows in proportion to the size of the position, and never charges more for two positions together than for each alone. *Law-invariant* means that only the law of the loss counts. The article proves (A.1) when $\rho$ is given by one distortion function, and shows that it fails for some other kinds of risk measures.

*The answer.* Yes. For every law-invariant coherent risk measure on bounded losses other than the mean the folding score is finite, and we give a bound. By a theorem of Kusuoka, which the article cites in the same remark, such a measure is the largest value over a set of risk measures that are given by one distortion function each. The article says that the question is not clear when this set is infinite. We prove the bound for every such set. That every law-invariant coherent risk measure has this form is taken from the literature.

*What it means for prices and markets.* The seller of a straddle (a call and a put option at today's price) loses when the price moves far in either direction, and the loss before the premium is $|X|$. A trading desk that sells such options needs capital for this loss, and the capital limits how many it can sell. The theorem says that this charge cannot run away from the charges for simply owning the asset or being short in it: it is at most a fixed multiple of the larger one, for every asset. If the charge were the mean loss alone, there would be no such limit.

*An example with invented figures.* A share rises by $1$ euro with the chance $90$ percent and falls by $9$ euros with the chance $10$ percent. For a million shares the owner's loss is $9$ million euros or $-1$ million. Let the charge be the average of the worst half of the cases (expected shortfall at the level $\frac{1}{2}$). The owner's charge is $1$ million, and the charge for the short position is $1$ million as well. For the seller of a million straddles it is $2.6$ million. Our bound allows $5$ million. With the mean alone the two simple positions have the charge $0$, and the straddles have $1.8$ million, so no multiple is enough.

*The exact theorem.* A distortion function is a nondecreasing concave function $h$ on $[0,1]$ with $h(0)=0$ and $h(1)=1$. It may jump at $0$. For a bounded $X$ put

$$
\rho_h(X)=\int_0^\infty h(P(X\gt x))dx-\int_{-\infty}^0(1-h(P(X\gt x)))dx.
$$

Let $H$ be any set of distortion functions, finite or infinite, that contains some $h_0$ other than $h(t)=t$. Let $\rho(X)$ be the supremum of $\rho_h(X)$ over $h$ in $H$. Then for every bounded $X$ on every probability space

$$
\rho(|X|)\le\left(2+\frac{h_0(\frac{1}{2})+\frac{1}{2}}{h_0(\frac{1}{2})-\frac{1}{2}}\right)\max(\rho(X),\rho(-X)).
$$

Here $h_0(\frac{1}{2})\gt\frac{1}{2}$, so the factor is finite. If the only element of $H$ is $h(t)=t$, then $\rho$ is the mean.

*What it does not say.* The bound is not claimed to be the smallest one. We treat bounded losses only, where the article states the question. That every law-invariant coherent risk measure on bounded losses is a supremum of this kind is cited. Kusuoka (2001) proved it for measures with a continuity property, and Jouini, Schachermayer and Touzi (2006) showed that law invariance gives this property on standard probability spaces without atoms. For other spaces without atoms our result is for the measures that have the representation.

*Lean.* The theorem to read is `huang_wang_remark_A6_yes` in [Main.lean](Main.lean). A distortion function is `ConcaveDistort`, $\rho_h$ is `rho_h`, and the supremum over a set is `rho_Kusuoka`. The representation of Kusuoka is not in Lean: the theorem begins with the set of distortion functions. The theorem `nonvacuity_infinite_family` applies it to an infinite set. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/huang-wang-2026-folding-score-law-invariant/Main.lean`.

*Known before.* The folding score is from the article, and so is the bound for one distortion function (Theorem 3.1), which our proof uses for $h_0$ and which Lean proves again. The representation is from Kusuoka, On Law Invariant Coherent Risk Measures, Advances in Mathematical Economics 3, 2001, 83 to 95. The step to all law-invariant measures is from Jouini, Schachermayer and Touzi, Law Invariant Risk Measures Have the Fatou Property, Advances in Mathematical Economics 9, 2006, 49 to 71. We know these two from citations. Bellini, Koch-Medina, Munari and Svindland, Law-Invariant Functionals That Collapse to the Mean ([arXiv:2009.04144](https://arxiv.org/abs/2009.04144), Proposition 5.9), show under a continuity condition that such a measure other than the mean gives a positive charge to at least one of the two directions, unless the loss is $0$. That is about each loss alone and gives no common bound.

*How we searched.* On 26 December 2026 we opened the two citing works that Semantic Scholar lists. OpenCitations and Crossref list none. We searched DataCite, Zenodo, arXiv and the web, also under other names for the question. A second search was made by an AI session that had no part in the solution. We found no earlier proof. The authors' own version of 17 April 2025 has the remark in the same words. The printed text in the journal was not opened.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
