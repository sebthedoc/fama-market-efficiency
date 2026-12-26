# Fixed prices for reports always earn more than one third of the value of information

Can fixed prices for reports always earn more than one third of what the information is worth?

*Who asked.* Shuo Zhang, Boyu Liu and Zihe Wang, Pricing Information in Search with Nonobligatory Inspection, [arXiv 2610.34369](https://arxiv.org/abs/2610.34369), version 1 of 25 October 2026. In Section 6, page 14, they write:

"For binary priors, it remains open whether static prices can always capture more than one third of the surplus."

The question also stands at the end of Section 4.3, page 12.

A buyer wants to choose one of several alternatives, such as suppliers. The value of each is uncertain, and the values are independent. A platform sells a report on each alternative that shows its value. The buyer can buy reports one after another, stop at any time, and also choose an alternative without its report. Prices are static if the platform fixes one price for each report before the search and never changes it. The priors are binary if each alternative has two possible values. The surplus is what full information is worth: the mean of the best value less the value of the best choice without any report. No seller can earn more than that.

*The answer.* Yes. For binary priors there are always static prices that earn at least $\frac{1003}{3000}$ of the surplus, for every number of alternatives. That is a little more than one third.

*What it means for prices and markets.* A platform that sells information would like to charge what a report is worth to the buyer at that moment, but this changes with what the buyer has already seen. Fixed prices are simpler, and a buyer can rely on them. The result says that this simplicity never costs the seller two thirds of the possible revenue or more, in this setting. The proof also shows a way to earn more: give away the report on the alternative that looks best, and sell the one on the second best. If the free report brings bad news, the buyer has a reason to pay for the other.

*An example with invented figures.* Supplier A saves the buyer $30$ or $100$ euros with equal chances, $65$ in the mean. Supplier B saves $80$ euros with a chance of $30$ percent and otherwise $10$, which is $31$ in the mean. Without reports the buyer takes A. With both reports the mean of the better one is $72.50$ euros, so the surplus is $7.50$ euros. Make the report on A free and ask $14$ euros for the one on B. If A turns out to save $100$ euros, the buyer stops. If it is $30$ euros, the buyer can take B unseen for $31$ euros in the mean, or pay $14$ and get $45$ in the mean, which is also $31$ after the payment. At $14$ euros the buyer is indifferent and buys, as the paper assumes; at a cent less the buyer gains by it. The platform earns $7$ euros in the mean. The three price lists of the paper earn $4.50$, $0.50$ and $3$ euros here.

*The exact theorem.* There are $n\ge2$ independent alternatives. Alternative $i$ has the value $h_i$ with the chance $\theta_i$ and otherwise $l_i$, where $0\le l_i\le h_i$. Let $\mu_i$ be its mean. The surplus is

$$
\Delta=E\left[\max_iX_i\right]-\max_i\mu_i.
$$

For prices $p=(p_1,\dots,p_n)$ let $R(p)$ be the mean revenue when the buyer follows a best plan and, among several best plans, the one that is best for the seller. Then there are prices $p_i\ge0$ with

$$
R(p)\ge\frac{1003}{3000}\Delta.
$$

If $\Delta\gt0$, this is more than $\frac{\Delta}{3}$.

*What it does not say.* We do not say that $\frac{1003}{3000}$ is the best constant. The theorem is about alternatives with two possible values, as in the question. For more values nothing is said. The paper also asks how close to the best static prices one can come with a fast computation; that stays open.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `static_pricing_gt_one_third` and `static_pricing_strictly_gt_one_third`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/zhang-liu-wang-static-pricing-one-third/Main.lean`. The whole argument is in Lean, from the buyer's choice at each step to the last inequality. No theorem of the paper is assumed.

*Known before.* The model, the question, the bound of one third (Theorem 4.2) and several of the price lists used in the proof are the work of Zhang, Liu and Wang. New are the lists that give away the report on the best alternative and sell the one on the second best, and the count that joins them with the others. Chawla, Christou, Dang and Huang, Pricing Pandora's Boxes, [arXiv 2607.23359](https://arxiv.org/abs/2607.23359), version 2, Theorem 12, show that one half can be earned for two-point priors if prices may depend on the values that have been revealed. Such prices are not static, so that theorem does not answer the question.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at later papers on arXiv on the same kind of search, among them a newer one by the same authors, at Crossref, at OpenCitations, which lists no work that cites it, at Zenodo and at public code on GitHub. We found no earlier solution. Semantic Scholar did not answer, and OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
