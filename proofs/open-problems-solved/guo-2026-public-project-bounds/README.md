# Two error bounds for paying for a public project: one is tight, one is not

Are the two error bounds behind a nearly waste-free way to pay for a public project tight?

*Who asked.* Mingyu Guo, Asymptotically Optimal Public Project Redistribution without Bounded Precision: A Complex-Analytic Proof, [arXiv 2610.10995](https://arxiv.org/abs/2610.10995), version 1 of 7 October 2026, Section 6, Remark 6.2, page 14, on the bounds of Lemma 4.2 and Lemma 4.6:

"We do not know whether either bound is tight for this construction."

A group of $n$ people decides whether to build something that all can use, such as a bridge. Each reports what it is worth to them, and it is built if the sum covers the cost. Payments can be set so that nobody gains by a false report, but then money is left over, and it is lost to the group. The aim is to hand back as much as possible. What a person gets back may not depend on their own report. So the rule must estimate how far the sum of all reports falls short of the cost, for each person from the reports of the others. Guo does this in $m$ rounds: an estimate, then an estimate of its error, and so on. Two errors remain. One is left after $m$ rounds (Lemma 4.2). The other comes from leaving out the own report (Lemma 4.6).

*The answer.* The first bound is tight up to a constant factor: for every number of rounds there are reports for which the error is at least a fixed share of it. The second bound is not tight. The factor $4m2^m$ in it can be replaced by $2m^2$.

*What it means for prices and markets.* The money that such a rule cannot hand back is the price of honest reports. Guo's bounds show that the lost share goes to zero as the group grows, but very slowly, like $1/\log\log n$. With the smaller second bound it goes to zero like $1/\log n$. The remark in the paper says that this would follow. The answer on the first bound says that in the worst case more rounds of the same kind do not bring the remaining error down faster than logarithmically.

*An example with invented figures.* One million people decide on a project. By Theorem 5.2 of the paper the group keeps at least the share $1-2b$ of the best possible total, where $b$ is the sum of the two bounds after the total worth per person is divided out. With the printed bounds the best number of rounds is $9$, and the share is $25.6$ percent. With the smaller second bound the best number is $97$, and the share is $57.5$ percent.

For the first bound take four people and a project that costs $1000$ euros. It is worth $0$, $250$, $250$ and $500$ euros to them. The sum is just the cost, so nothing is missing. After four rounds the estimate still says that $35.06$ euros are missing. The printed bound allows an error of $120$ euros.

*The exact theorem.* The cost is $1$. Let $n\ge3$ and let the reports $\theta_1,\dots,\theta_n$ lie in $[0,1]$ with the sum $s$. Let $\varepsilon_m$ be the error after $m$ rounds when all reports are used, $g_m$ the estimate itself, and $\Phi$ the mean of the $n$ estimates in which each person's own report is left out. Let $H_m=1+\frac{1}{2}+\dots+\frac{1}{m}$. The paper proves $|\varepsilon_m|\le\frac{s}{nH_m}$ and $|\Phi-g_m|\le\frac{4m2^ms}{n^2}$. We show two things.

- For all $m\ge1$ and all reports

$$
|\Phi-g_m|\le\frac{2m^2s}{n^2}.
$$

- For every $m\ge2$ and every $n\ge3$ that $2^k$ divides, where $k$ is $\log_2m$ rounded up, there are reports with $s=1$ and

$$
|\varepsilon_m|\ge\frac{1}{3\pi^2}\cdot\frac{s}{nH_m}.
$$

*What it does not say.* The best constant in Lemma 4.2 stays open. The examples for it are for the $n$ named above. We do not say that $m^2$ is the right order in the second bound. That the lost share then falls like $1/\log n$ is on paper and uses Theorem 5.2 of the paper. The two results are about this construction and not about all ways to hand money back.

*Lean.* The file is [Whole.lean](Whole.lean), and the theorems to read are `lemma46_polynomial_bound` for the second bound and `lemma42_tight_harmonic` for the first. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/guo-2026-public-project-bounds/Whole.lean`. The definitions of the estimates are those of the paper. Theorem 5.2 of the paper is not in Lean.

*Known before.* The mechanism, both bounds and the remark on what a smaller second bound would give are the work of Guo. That the lost share can go to zero was conjectured by Naroditskiy and others (2012). The formula with a cosine integral, on which both of our proofs rest, is the one Guo uses for Lemma 4.2.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at its 21 references, at the author's list on arXiv, at OpenCitations and Semantic Scholar, which list no work that cites it, and at Zenodo. We found no earlier solution. A general web search was refused, OpenAlex was not asked, and two older works that the paper cites could not be opened. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
