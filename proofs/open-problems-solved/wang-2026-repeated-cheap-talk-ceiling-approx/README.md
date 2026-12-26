# Advice with a limit the adviser sets alone

Can an adviser who limits how often to say yes come as close as one likes to the best possible result?

*Who asked.* Haohui Wang, Observable Self-Restraint in Repeated Cheap Talk, [arXiv 2610.33390](https://arxiv.org/abs/2610.33390), version 4 of 6 December 2026, Section 4.3, page 29:

"Which restriction is optimal, and whether deterministic finite-memory restrictions, under the passive response, can approximate the ceiling arbitrarily closely at each fixed β > β∗, remain open."

And in Section 6, page 34: "whether some restriction attains or approaches it at every discount factor above β∗ is open."

In every round an adviser sees whether a project is good or bad and says yes or no to a new client. The client never learns whether the advice was right. The adviser gains from every yes, also for a bad project, but less. The adviser publishes a rule that says after which records of past advice a yes is allowed. If the rule is broken, nobody listens any more: this is the passive response. The ceiling is the highest value the adviser can reach in this way.

*The answer.* No. We give an example in which every such rule, however long the record it looks at, stays below the ceiling by at least a fixed amount, although the discount factor $\beta$ lies above the threshold $\beta^\ast$. The other question in the same sentence, which rule is best, stays open.

*What it means for prices and markets.* Analysts, rating firms and brokers gain when they say buy, and clients often cannot check the advice. A published limit, such as at most one buy in two weeks, makes a buy worth something, because a buy today uses up the room for tomorrow. The theorem shows a cost of this that a finer rule cannot remove. To keep the adviser honest, a yes must cost enough later. If the adviser cares only so much about the future, the only way to make it cost enough is to forbid a yes in the round after it. Then some good projects are lost, and no longer record and no cleverer count brings them back.

*An example with invented figures.* A project is good with chance $1/2$. A yes brings the adviser $90$ euros if it is good and $10$ if it is bad. One euro in the next round counts as $0.40$ euros now. All values are means per round, with later rounds counting less. The ceiling is $40$ euros. With the rule of at most one yes in two rounds the adviser says yes to good projects only, since a yes costs $15$ euros later, more than the $10$ that a bad project brings. This gives $37.50$ euros. By the theorem no rule of any memory gives more than $37.75$. We went through all rules that look back up to four rounds, and none gives more than $37.50$.

*The exact theorem.* The state is $H$ with chance $p$ and $L$ otherwise, independent in each round. Advice 1 that is followed brings the adviser $1$ in $H$ and $\ell$ in $L$, with $0\lt\ell\lt 1$, and advice 0 brings nothing. The discount factor is $\beta$. The ceiling is $p(1-\ell)$ and the threshold is $\beta^\ast=\ell/(\ell+p(1-\ell))$. Suppose that

$$
\beta\gt\frac{\ell}{p(1-\ell)},\qquad p(1-\ell)-\frac{1-\beta}{\beta}\ell\lt(1-\beta)p
$$

Then $\beta\gt\beta^\ast$, and for every deterministic restriction with finite memory that the adviser follows and the client believes, the value at the start is at most

$$
\frac{(1-\beta)p+\beta^2p^2(1-\ell)}{1-\beta(1-p)}\lt p(1-\ell)
$$

For $p=1/2$ and $\ell=1/9$ the threshold is $1/5$ and the ceiling $4/9$. At $\beta=2/5$ the bound is $151/360=4/9-1/40$. For the same $p$ and $\ell$ there is a gap at each $\beta$ above $1/4$ and up to $2/5$.

*What it does not say.* The gap is shown for a range of discount factors, not for all above the threshold. At $\beta=1/2$ the paper gives a rule that reaches the ceiling in the same example. The conditions can be met only if $\ell$ is small enough compared with $p$. Nothing is said about which rule is best, about rules that use chance, or about clients who draw conclusions from a broken rule.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `ceiling_gap_general`, `ceiling_gap_example` and `ceiling_gap_interval`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/wang-2026-repeated-cheap-talk-ceiling-approx/Main.lean`. The rule in the example, one yes in two rounds, is in the file too and meets all conditions. That each restriction of the paper has the form used in the file is shown on paper, with the help of Proposition 1 of Wang.

*Known before.* The model, the ceiling for such rules, the threshold and the question are Wang's. The ceiling itself goes back to Kuvalekar, Lipnowski and Ramos (2022), who show that it is reached by a patient adviser when chance may be used in public. Wang shows that rolling limits come near to it when the adviser becomes patient.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at all its references, at older work on reputation and on games with bounded memory, at Zenodo, and at the web by title, author and topic. We found no earlier solution. OpenAlex, Semantic Scholar and Google Scholar were not used in the second search. The paper is three weeks old in this version.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
