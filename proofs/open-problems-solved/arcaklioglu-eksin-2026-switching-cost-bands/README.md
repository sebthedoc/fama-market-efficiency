# When changing costs much, the cycle of trust stops

Does a seller go through cycles of honesty and deception when each change costs something?

*Who asked.* Ahmet E. Arcaklioglu and Ceyhun Eksin, Dynamic Persuasion: Managing Reputation under Censored Feedback, [arXiv 2610.40881](https://arxiv.org/abs/2610.40881), version 1 of 29 October 2026, Section 3.4, page 24:

"Since a degenerate band switches modes in a positive fraction of periods while a wide band switches only twice per cycle, we expect nondegenerate bands to become strictly optimal once η is large enough; we do not prove this, and state it as a conjecture supported by the switching-cost experiment in Section 4."

A seller offers one item after another, some good and some bad, and buyers see only a public score of trust. Admitting that an item is bad raises the score. Calling a bad item good may sell it, but lowers the score if it is found out. Under a band policy the seller is honest until the score reaches an upper level $S$, then deceives until it falls below a lower level $s$, and begins again. A band is degenerate if $s=S$. Each change of mode costs $\eta$. The paper computes the payoff of one cycle by an approximation in which the score moves at its mean speed.

*The answer.* Solved in part, for the paper's approximate cycle payoff. There the conjecture does not hold as it is worded: for large $\eta$ no nondegenerate band is optimal. We compare the bands with the two constant policies, always honest and always deceptive, which the paper includes as the endpoints of its class. They never change and so never pay. For small $\eta\gt0$ some band beats both constant policies, when the sales at some level of trust between are higher than at both ends. The actual trust process is not covered. The authors gave their reason for cutoffs at which the seller keeps switching, and our answer comes from the policies that never switch.

*What it means for prices and markets.* One could think that a cost of changing the way one speaks, such as a new campaign, leads to long waves: a firm builds up trust for years and then uses it up. In this formula that is so only while the cost is not too high. Above some level the firm stays with one way of speaking for good. A buyer who wants to know whether a good name will be used up one day should ask what a change costs the firm, and the answer goes in both directions.

*An example with invented figures.* Take the main case of the paper: $30$ percent of the items are good, a deception is found out with a chance of $30$ percent, a bad purchase costs a buyer as much as a good one gives, and the score moves by $5$ percent of the distance each time. Each sale earns the seller $50$ euros. A seller who is always honest sells to $30$ of $100$ buyers, and one who always deceives also to $30$. If a change of mode costs $50$ euros, the best band goes from $0.52$ to $0.91$, and after the costs it earns as much as $39.1$ sales. At $250$ euros the best band earns as much as $34.0$ sales. At $650$ euros every band earns less than $30$. The border lies at about $12.04$ sales, which is $602$ euros. All these figures are from the approximate formula, by computer.

*The exact theorem.* The share of good items is $p_h$, the chance of being found out is $\gamma$, the tolerance of the buyers is $M$, and $\rho$ is the speed of the score, with $0\lt p_h\lt1$, $0\lt\gamma\le1$, $M\gt0$ and $\rho\gt0$. At the level of trust $r$ let

$$
q(r)=\frac{p_hM}{p_hM+(1-p_h)(1-r)},\qquad W(r)=\frac{1}{1-r}+\frac{1}{\gamma r},\qquad G(r)=q(r)\frac{1-r+p_h\gamma r}{1-r+\gamma r}.
$$

The approximate payoff of a band $0\lt s\lt S\lt1$ is

$$
J_\eta(s,S)=\frac{\int_s^SW(r)G(r) dr-2\rho(1-p_h)\eta}{\int_s^SW(r) dr}.
$$

Always deceiving earns $G(0)$, and always being honest earns $G(1)=p_h$.

- If $\eta\gt\frac{1}{2\rho\gamma}\left(1+\frac{1}{p_hM}\right)$, every band earns less than the larger of $G(0)$ and $G(1)$.
- If $G(r)$ is larger than both for some $r$ between $0$ and $1$, there is a band that beats both constant policies for all small enough $\eta\gt0$.

*What it does not say.* The actual trust process, in which the score jumps and does not move at its mean speed, is not covered. The bound for $\eta$ is enough and not sharp. We do not say which band is best when $\eta$ is small. In the formula the cost of a very narrow band grows without limit, while a real seller changes at most once in a period, so nothing follows about narrow bands in the actual process. Sellers who deceive at random are not treated; the paper notes that they avoid the cost.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `no_band_beats_corners_of_large_eta` and `band_beats_corners_of_small_eta`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/arcaklioglu-eksin-2026-switching-cost-bands/Main.lean`. A third theorem, `degenerate_limit_neg_inf`, is the remark on narrow bands. The figures of the example are not in Lean.

*Known before.* The model, the approximate payoff, the result that without a cost of changing no band beats the best single cutoff, and the conjecture are the work of Arcaklioglu and Eksin. That a high fixed cost can make it best never to switch is familiar from the theory of optimal switching. New is the proof for this payoff, with a bound that holds for all bands at once.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at its references, at both authors' lists on arXiv, at Crossref, at OpenCitations and Semantic Scholar, which list no work that cites it, and at Zenodo. We found no earlier solution. A general web search on the same day showed only the paper itself and neighboring work, and no earlier answer. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
