# A leak within a group can cost the sender less than a leak to one person

Is it always worse for a sender when a group shares its private messages than when one person overhears a few?

*Who asked.* Nika Haghtalab, Mingda Qiao and Kunhe Yang, Leakage-Robust Bayesian Persuasion, EC 2025 ([10.1145/3736252.3742660](https://doi.org/10.1145/3736252.3742660)). We quote the version [arXiv:2411.16624v2](https://arxiv.org/abs/2411.16624). Section 5, on open problems, says on page 20:

"Does some form of monotonicity hold for the natural and structured classes that we consider? Does leakage-robust persuasion always become harder (i.e., $\mathrm{OPT}_{\mathrm{expected}}(G)$ decreases) as the parameter $k$ grows? Is $k$-broadcast always harder than $k$-clique, and is $k$-clique always harder than $k$-star?"

A sender knows whether something is good or bad and sends each receiver a private message. The rules for the messages are fixed beforehand and known to all. Each receiver acts if the message makes the good state likely enough. The sender gains when the right people act. But messages leak. In a *$k$-clique* a random group of $k$ receivers see each other's messages. In a *$k$-star* one random receiver sees the messages of $k$ random others. The sender knows how leaks come about, but not who will see what. $\mathrm{OPT}_{\mathrm{expected}}$ is the most that the sender can gain on average, and "harder" means that it is smaller.

*The answer.* This entry answers the last part of the question, and the answer is no: $k$-clique is not always harder than $k$-star. We give two examples. With three receivers and $k=2$ in both, the sender gains $\frac{25}{24}$ under the clique and at most $1$ under the star. This is the question as printed. One can object that a $2$-star shows one receiver two messages of others, and a $2$-clique only one. So the second example has four receivers and compares a $3$-clique with a $2$-star. In both of these a receiver sees at most two messages of others, and the clique has more leaks in all, six against two. Still the sender gains $\frac{41}{40}$ under the clique and at most $1$ under the star. The other parts of the question stay open.

*What it means for prices and markets.* Think of an adviser who tells clients in private what to think of a new share and who earns most if all of them buy. Private messages can be built so that one alone says little and several together say a lot. When a whole group compares its messages, all its members learn the truth together. If the news is good, they all act, and that is what the sender wants. When one person overhears the others, only that person learns more and acts alone. So it matters who shares with whom, and not only how much leaks. A leak that informs people together can be better for the sender than a smaller one that informs a single person.

*An example with invented figures.* An adviser has four clients. A new share is good or bad with equal chance. Client 1 buys if good is at least as likely as bad. Clients 2, 3 and 4 buy only if the share is good with a chance of at least $\frac{20}{21}$. The adviser earns $1000$ euros when client 1 buys, and $200$ euros more when all four do. Clients 2, 3 and 4 each get a plus or a minus at random, with an even number of minuses if the share is good and an odd number if it is bad. One or two of these signs say nothing. All three say everything. If three random clients share their messages, the three are clients 2, 3 and 4 with the chance $\frac{1}{4}$. Then they learn the truth, and the adviser earns $1100$ euros on average. In the other cases only client 1 buys, for $1000$ euros. The average is $1025$ euros. If instead one random client sees the messages of two others, no way of writing the messages brings more than $1000$ euros.

*The exact theorem.* The state is $0$ or $1$ with equal chance. A scheme is a pair of laws $\mu_0,\mu_1$ on a finite set $S_1\times\cdots\times S_n$. Receiver $i$ acts when the probability under $\mu_0$ of what is seen is at most $\theta_i$ times its probability under $\mu_1$. Let $\theta_1=1$ and $\theta_i=\frac{1}{20}$ for the others. The sender gains $1$ if receiver 1 acts and $c$ more if all act. With $U$ for the average gain, where the group or the star is drawn at random and independently of the messages:

$$
\max U_{2\text{-clique}}\ge\frac{25}{24}\gt1\ge U_{2\text{-star}}\qquad\text{for }n=3\text{ and }c=\frac{1}{4},
$$

$$
\max U_{3\text{-clique}}\ge\frac{41}{40}\gt1\ge U_{2\text{-star}}\qquad\text{for }n=4\text{ and }c=\frac{1}{5}.
$$

The bound $1$ for the star holds for every scheme.

*What it does not say.* Four parts of the open problems of the article are not answered: whether $k$-broadcast is always harder than $k$-clique, whether each kind of leak becomes harder as $k$ grows, and two questions on how many different messages a good scheme needs. The examples are exact comparisons for small numbers of receivers. They do not contradict the article's results on how fast the loss grows with $k$, where the clique comes out worse than the star. The sender's gain in our examples is monotone, and acting together brings more (it is supermodular). Nothing is said for other kinds of gain. Message sets are finite.

*Lean.* The theorems to read are `clique_not_harder_than_star_n3` and `clique_not_harder_than_star_n4` in [Main.lean](Main.lean). The averages over groups and stars are written out for three and four receivers, for example in `util3Clique4` and `util2Star4`. General families of leaks and the word $\mathrm{OPT}$ do not occur there. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/haghtalab-qiao-yang-2025-leakage-robust-signal-size/Main.lean`.

*Known before.* The model is from the article, and the messages with matching signs are adapted from its Appendix E.1. Babichenko, Talgam-Cohen, Xu and Zabarnyi, Multi-Channel Bayesian Persuasion ([arXiv:2111.09789](https://arxiv.org/abs/2111.09789), Theorem 7), compare fixed patterns of who sees what that the sender knows. By their result our effect cannot arise if the sender knows the pattern, for a star and a clique on the same receivers. It comes from not knowing it. Kerman, Tenev and Zabarnyi ([arXiv:2509.09099](https://arxiv.org/abs/2509.09099)) show in fixed networks that more links can help the sender.

*How we searched.* On 26 December 2026 we looked at all six citing works that OpenAlex lists, four of them in full text by keyword and two by their abstracts (SSRN 7341638 and 7023420). A second search was made by an AI session that had no part in the solution, and it also covered Zenodo and OpenCitations. We found no earlier answer. Semantic Scholar refused our request. A related paper by Kerman and Tenev (SSRN 4641522) and the printed conference version were not opened.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
