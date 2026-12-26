# Under a ban on short sales a claim can cost more than any fair price

Can a ban on short sales make a claim worth more than any fair price?

*Who asked.* Sergio Pulido, The fundamental theorem of asset pricing, the hedging problem and maximal claims in financial markets with short sales prohibitions, *Annals of Applied Probability* 24(1), 2014, pages 54 to 75. We read [arXiv 1012.3102](https://arxiv.org/abs/1012.3102), version 6, which has the layout of the journal. Section 5, Open questions, page 21, asks it in two forms. The second is:

"Equivalently, it is unclear whether for a claim $f$ that is bounded from below, the conditions $M_{\mathrm{loc}}(S)\ne\emptyset$ and $\sup_{Q\in M_{\mathrm{sup}}(S)}E^Q[f]=E^{R_{\ast}}[f]$ for some $R_{\ast}\in M_{\mathrm{sup}}(S)$, imply that there exists $P_{\ast}\in M_{\mathrm{loc}}(S)$ such that $E^{P_{\ast}}[f]=E^{R_{\ast}}[f]$."

(The stars stand above in the print. $M_{\mathrm{loc}}(S)$ and $M_{\mathrm{sup}}(S)$ are explained below.) The print of the journal was not open to us.

*The answer.* No. There is a market with one asset in which the highest value is reached, but every fair measure gives less, by at least one third of the unit of money.

*What it means for prices and markets.* A claim is a payment that depends on what a price does. One way to value it is to ask what it is worth on average if the price is a fair game, neither rising nor falling on average. Another is to ask how much money a trader needs to produce the payment by trading. In the market of the example the two agree if there is no ban. Under a ban on short sales a trader can use only strategies that never hold less than nothing, and production can cost more. Pulido asked whether the higher cost is still the fair value under some view of the chances. The theorem says that it need not be. So under a ban a price can lie above every fair value, and no trader who keeps to the ban can bring it down by producing the claim more cheaply. The market in the proof is made for this purpose, and the theorem does not say how large such gaps are in real markets.

*An example with invented figures.* A price moves in steps that come faster and faster before the end of trading. In each step it either moves on or stops for good. It starts at $1$. In step 1 it goes to $1.50$, or it falls to $0.50$ and stops there. In step 2 it goes from $1.50$ to $2$, or it falls to $0.50$ and stops. In step 3 it goes from $2$ to $2.25$, or it falls to $1.75$ and stops. In step 4 it goes from $2.25$ to $2.50$, or it falls to $1.25$ and stops, and so on towards $3$. The claim pays $2$ if the price stops in step 2, $4$ if it stops in step 4, then $8$, and so on, and nothing if it stops in an odd step. A trader who keeps to the ban can produce it with $1$: hold $2$ shares in step 1, none in step 2, $8$ shares in step 3, none in step 4, and so on. Each odd step doubles the money or takes all of it. With less than $1$ no strategy without short sales does it. With short sales about $0.58$ is enough, and this is also what the claim is worth if the price is a fair game. For that, the price must go on with probability $1/2$ in step 1, $2/3$ in step 2, $1/2$ in step 3 and $4/5$ in step 4.

*The exact theorem.* Trading goes on over a finite span of time, and what is known grows with time in the usual way. The price $S$ of the asset is known at each time, and its paths are continuous from the right with limits from the left. Take all probability measures that have the same events of probability zero as the given one. $M_{\mathrm{loc}}(S)$ is the set of those under which $S$ is a local martingale (a fair game, up to stopping). $M_{\mathrm{sup}}(S)$ is the set of those under which $S$ is a supermartingale (it does not rise on average), which are the ones that matter when the asset cannot be sold short. There is a market of this kind with $0\le S\le 3$, and a claim $f\ge -1$, such that $M_{\mathrm{loc}}(S)$ is not empty and

$$
E^Q[f]\le 0\text{ for all }Q\in M_{\mathrm{sup}}(S),\qquad E^R[f]=0\text{ for some }R\in M_{\mathrm{sup}}(S),\qquad E^P[f]\le-\frac{1}{3}\text{ for all }P\in M_{\mathrm{loc}}(S)
$$

In the example $f$ is the payment less $1$.

*On paper only.* The same market also answers the other form of the question, and Pulido's last one. The claim $f$ is maximal among those that can be produced from nothing without short sales: no other such claim pays at least as much always and more sometimes. It is not maximal once short sales are allowed. The proof is in the text for people, and Lean has not checked it. Pulido also asks for a description of all claims that are maximal under the ban. That stays open.

*What it does not say.* For claims that are bounded above as well, the answer is yes, by Pulido's own Theorem 4.8. Our claim has no upper bound.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `pulido_question`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/short-sale-ban/Main.lean`. Lean checks the second form of the question, as it stands in the theorem above. Its definition of a local martingale is a little wider than the printed one: the stopping times need only come arbitrarily near to the end of trading, not reach it. That lets in more measures, so what is said of all of them holds for the printed definition too, and the fair measure that is shown to exist makes the price a true martingale. The prices, holdings and chances of the example were computed apart from Lean. That less than $1$ is not enough under the ban, and that $0.58$ is enough without it, follow from the proof on paper.

*Known before.* The question, the theorem on maximal claims under a ban, and the positive answer for bounded claims are the work of Pulido. The older theory of maximal claims, without a ban, is that of Delbaen and Schachermayer. From them it is also known that the outcome of a strategy can be a fair game under one measure and lose on average under another, which is what happens here. Doubling after each success is an old device.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They went through the $27$ works that Semantic Scholar lists as citing the paper, most of them searched in full text and the others by title or abstract, the author's thesis and later work, and the web by topic. We found no earlier solution. Five citing works and the print of the journal could not be opened, OpenAlex gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words, and checked the part that is on paper only. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
