# When option quotes fail only the last condition

How bad is it when option quotes fail only the last condition?

*Who asked.* Stefan Gerhold and I. Cetin Gülüm, Consistency of option prices under bid-ask spreads, *Mathematical Finance* 30(2), 2020, pages 377 to 402. The words are those of [arXiv 1608.05585](https://arxiv.org/abs/1608.05585), version 2, page 19, the second sentence of Conjecture 5.4:

"There is weak arbitrage whenever (5.4), (5.5), and (5.6) hold but (5.7) fails."

Minhyeok Lee ([arXiv 2607.27649](https://arxiv.org/abs/2607.27649), version 1 of 30 July 2026, page 18) showed that another part of the conjecture fails and wrote that "the distinct weak-arbitrage clause of Conjecture 5.4 remains open."

*Answered earlier.* Zhiyuan Liu, Finite-Horizon Consistency of Option Prices under Bounded Bid-Ask Spreads, version 2 of 21 December 2026 ([10.5281/zenodo.25472645](https://doi.org/10.5281/zenodo.25472645)), answers the question in Section 10, pages 26 to 28. Theorem 10.1 (b) shows that such prices can allow one portfolio that makes money in every model. Example 10.3 treats the sign as printed (see the remark on a sign below). Our answer came later, on 26 December 2026, and our search had missed this paper. We have read that section but have not checked the proof. What this page adds is another example and a proof checked by Lean.

*The answer.* The clause is false. Such prices can allow an arbitrage that works in every model at once. That is more than weak arbitrage, which by the definition of the paper (2.10) means that every model has an arbitrage but no portfolio works in all of them.

*What it means for prices and markets.* Quoted option prices can be checked against each other. The authors sort them into three cases. Some model without arbitrage explains the quotes. Or each model allows an arbitrage, but the portfolio depends on the model one believes in. Or a single portfolio makes money whatever happens. The four conditions compare options of one date with the stock and with options of later dates, when the stock has a bid-ask spread. The conjecture says that quotes which fail only the last condition belong to the middle case. The example shows that they can belong to the third. So a desk that finds only the last condition broken cannot conclude that the gain hangs on a model.

*An example with invented figures.* This is the example of the proof, with a spread of at most $1$ euro and no interest. The stock costs $6$. Calls for the first date with strikes $3$ and $15$ cost $5$ and $2$, and a call for the second date with strike $5$ costs $2$. The first three conditions hold and the last fails, because of the call with strike $15$. Now buy two thirds of a share, sell the early call with strike $3$, and buy a third of the late call. This costs $4-5+\frac{2}{3}=-\frac{1}{3}$, so one third of a euro comes in at once. If the stock is below $3$ at the first date, the early call is worth nothing, and one sells the two thirds of a share. Otherwise one sells a whole share, pays the holder of the early call, and is short a third of a share, which the late call covers. At the end nothing is ever owed, whatever the path of the price.

*The exact theorem.* Prices are given for calls at several dates, with a stock bid and ask and a bank account. Models are all processes with a reference price, a bid and an ask that are at most $\varepsilon$ apart, and trading is self-financing. For every $\varepsilon\gt 0$ there are prices with all strikes above $\varepsilon$ that satisfy (5.4), (5.5) and (5.6), fail (5.7), and allow an arbitrage in all models at once. So they do not allow weak arbitrage.

*What it does not say.* If one also asks that no arbitrage works in all models at once, weak arbitrage does follow. This is on paper, from the authors' own proof of Theorem 5.3 (iv), and not in Lean. For models with finitely many states it follows already from Theorem 7.5 in the first version of the paper by Liu, of 11 December 2026 ([10.5281/zenodo.25034769](https://doi.org/10.5281/zenodo.25034769)). That version does not treat the conjecture itself. The case $\varepsilon=0$ and a full set of conditions for several dates are not treated.

*A remark on a sign.* Formula (5.2) of the paper prints $+2\varepsilon$ where the contract (5.1) gives $-2\varepsilon$; Lee found this. Our answer uses the contract. With the sign as printed the clause fails too, by a second example in the Lean file, whose prices are explained by a constant stock price.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `weak_clause_false`, with the prices in `panelA` and, for the sign as printed, `panelB`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/gerhold-guluem-weak-arbitrage/Main.lean`.

*Known before.* The answer itself is in the paper by Liu named above. It also gives a condition under which quotes of this kind do allow only weak arbitrage (Theorem 10.1 (a)), and an example with three calls of which none can be left out. The definitions, the conditions and the conjecture are the work of Gerhold and Gülüm. Lee showed that the four conditions do not suffice for a model without arbitrage. The trading strategy of our example is his; we add a second early call, so that the last condition fails while the others hold.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv, at the thesis of Gülüm (2016), at fourteen works that cite the article (by title, five opened), at Zenodo, and at the web by title, authors and topic. They missed the paper by Liu. A search in the records of DataCite later on the same day found it, and we read its Section 10. Not opened: the print in the journal and the thesis of Bauer (Vienna, 2024). OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
