# A trader can fade away although risk is shared ever better

Can a trader fade away although both know the odds and share risk almost perfectly?

*Who asked.* Pablo F. Beker and Subir Chattopadhyay, Consumption dynamics in general equilibrium: A characterisation when markets are incomplete, *Journal of Economic Theory* 145 (2010), pages 2133 to 2185, on page 2149, footnote 14:

"Although we do not have an example, we believe that on $V_0$ an agent might have consumption that is arbitrarily close to zero infinitely often or even zero eventually as in Theorem 1(ii)."

$V_0$ is the set of courses of events on which what markets fail to insure dies out in the limit, so that both traders come to value one more unit of money in the same proportion. The footnote is about traders who both know the true odds.

*The answer.* Yes, and in the stronger of the two senses: the consumption of one trader goes to zero with probability one.

*What it means for prices and markets.* A common argument says that traders who judge badly lose their money to those who judge well, so that only good judgment is left in the market. Does it follow that whoever judges well stays? With complete markets and equal beliefs it does: both keep a fixed place. Here both are equally patient and both know the odds. They can only lend to each other, so a part of each risk cannot be shared, and this part gets smaller from date to date. One would expect that small and shrinking gaps do no lasting harm. The theorem shows that they can add up. So the disappearance of a trader is no proof of bad judgment.

*An example with invented figures.* A fair coin is tossed at each date, and both discount the next date by one half. At first each consumes $1/2$. At date $1$ the second trader again consumes $1/2$, and the first $4/9$ after heads or $4/7$ after tails. At date $t$ the ratio of the second one's consumption to the first one's goes up or down by a share of $1/(8\sqrt{t})$, with equal chance. On average the ratio does not change, but it goes to zero with probability one. It does so very slowly: by our simulation the middle value of the second trader's share after a million dates is still about $47$ percent. The theorem is about the very long run.

*The exact theorem.* For every discount factor $\beta$ between $0$ and $1$ there is an economy with two traders, one good and one riskless bond that pays $1$. Both have logarithmic utility, the discount factor $\beta$ and the true beliefs about independent tosses of a fair coin. Total endowment always lies between $4/5$ and $4/3$, and that of each trader is at least $(1-\beta)/20$. The economy has an equilibrium in which:

- at every date the ratio of marginal utilities of the two still varies, so markets are incomplete, but its variance goes to zero in every course of events, so $V_0$ is everything;
- the consumption of the second trader goes to zero with probability one.

*What it does not say.* The endowments depend on the whole past. For endowments that follow a Markov chain with finitely many states, Theorem 2 of the authors excludes such an end in most cases, and this stands. The footnote does not ask for such endowments.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `BC.footnote14`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/beker-chattopadhyay-v0/Main.lean`. Lean compares the equilibrium with plans that always consume something. That a plan with no consumption in some event cannot be better, since its utility is minus infinity, is a step on paper. The figures of the example were computed apart from Lean.

*Known before.* The model and the theorems on what happens on $V_0$ and outside it are the work of the authors. They use a construction of a similar kind for their Theorem 4, in which the gaps do not die out.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the working paper of 2006, at a draft of 2009, at the authors' proof of the article, at 40 works that cite it, at later papers of the authors, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The words above were read in the authors' proof, not in the final print. Some classical papers on who survives in markets were seen in summary only. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
