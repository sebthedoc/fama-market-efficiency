# A market maker whose rule has no concave formula

Can the formula of every automatic market maker be made concave?

*Who asked.* Rafael Frongillo, Maneesha Papireddygari and Bo Waggoner, An Axiomatic Characterization of CFMMs and Equivalence to Prediction Markets, ITCS 2024, LIPIcs 287, article 51. We read [arXiv 2302.00196](https://arxiv.org/abs/2302.00196), version 2 of 6 April 2023, page 7:

"As the potential functions in Proposition 1 are concave rather than continuous and quasiconcave, a weaker condition, one might ask whether this weaker condition is necessary in Theorem 1. We conjecture that the answer is yes, in the sense that there are CFMMs with continuous, quasiconcave potential functions which cannot be “concavified” by any monotone transformation; see e.g. Connell and Rasmusen $[2017]$, Fenchel $[1953]$."

*The answer.* Yes: there is such a market maker for every number of assets from two on.

*What it means for prices and markets.* On many exchanges a program sets the prices. It holds a stock of several assets and accepts every trade that leaves one number unchanged. This number is computed from the stock by a formula, the potential. The paper shows which rules can come from such a formula, and links these market makers to prediction markets, where prices are read as chances. For one given starting stock the formula can be chosen concave. (Concave means here that a mix of two stocks is never worth less than the mix of their values.) The question was whether one can always have one concave formula for all stocks at once. One cannot. So a tool that needs a concave formula covers one starting stock at a time, and does not cover every sensible market maker as a whole. The theorem says nothing against the market makers in use today: the example is made for the purpose.

*An example.* Take two assets with stocks $x$ and $y$, which may be negative (the program then owes the asset), and the potential $\min(2x+y,(x+y)^3)$. At the stock $(10,-9)$ the potential is $1$. The program accepts to give $11$ of the first asset for $12$ of the second, since the potential at $(-1,3)$ is $1$ again. Along the stocks $(10,t-10)$ the potential near $t=0$ is $t^3$, and along $(u-2,4-u)$ it is $u$. A concave formula for the same rule would have to rise at a finite rate along the one line and without limit along the other, at the same level.

*The exact theorem.* Let there be $n\ge 2$ assets, and let the stock be $q=(q_1,\ldots,q_n)$, any numbers. A market maker with potential $\varphi$ accepts the trade $r$ at the stock $q$ if $\varphi(q+r)=\varphi(q)$. There is a potential $\varphi$ that is increasing (more of one asset and less of none gives a higher value), continuous and quasiconcave (the stocks with value at least $c$ form a convex set, for every $c$), such that

- $g(\varphi(q))$ is not concave in $q$ for any strictly increasing function $g$;
- no increasing potential that accepts the same trades as $\varphi$ at every stock is concave.

One such potential is

$$
\varphi(q)=\min(q_1+Q,\thinspace Q^3),\qquad Q=q_1+\cdots+q_n
$$

*One reading.* We read "monotone transformation" as strictly increasing. A transformation that is flat in places can make this $\varphi$ concave, for instance $\min(\varphi,0)$, but it is no longer a potential of the same market maker.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `CFMM.exists_not_concavifiable`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/market-maker/Main.lean`. Lean checks the whole theorem above. It does not cover the four rules of behaviour by which the paper describes these market makers. That a market maker with such a potential obeys them is Theorem 1 of the paper.

*Known before.* That a quasiconcave function need not become concave by a change of scale is old. Fenchel (1953) gave an example, $y+\sqrt{x+y^2}$, which we know from Connell and Rasmusen, Concavifying the Quasiconcave (*Journal of Convex Analysis* 24(4), 2017). It is defined on a part of the plane only, while a market maker of the paper needs a potential that is increasing on the whole space. Arrow and Enthoven (1961) and Kannai (1977) also treat the question for preferences. The authors of the conjecture point to Fenchel and to Connell and Rasmusen themselves.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They checked that the published version keeps the conjecture, looked through 32 works that cite the paper (Semantic Scholar) by title and searched twelve papers in full text by words, and searched Zenodo and the web by title, authors and topic. We found no earlier solution for market makers. Whether an older text on preferences already has an increasing example on the whole space we cannot exclude: Fenchel (1953), Arrow and Enthoven (1961) and Kannai (1977) were not open to us. OpenAlex gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
