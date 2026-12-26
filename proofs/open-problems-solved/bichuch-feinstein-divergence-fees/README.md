# Lenders to an automatic exchange can lose, and gain again further out

Once the price has moved far enough, do lenders to an automatic exchange always lose?

*Who asked.* Maxim Bichuch and Zachary Feinstein, Axioms for Automated Market Makers: A Mathematical Framework in FinTech and Decentralized Finance, [arXiv 2210.01227](https://arxiv.org/abs/2210.01227), version 4 of 1 February 2025, page 30, Remark 20:

"Though only provided as a sufficient condition for divergence gain, we hypothesize that Lemma 5.4(2) can be strengthened insofar as we conjecture that $\Delta(p) \gt 0$ for $p \notin [p_\ast, p^\ast]$ under (SI) with fees $\gamma \in (0, 1)$."

Here $\Delta(p)$ is the divergence loss: what a lender has lost at the price $p$ compared with keeping the two goods. Between $p_\ast$ and $p^\ast$, around the price at the start, it is negative, that is, a gain. The article has since appeared in *Operations Research* 74(3), 2026. We could not read that text, so the words are those of the arXiv version.

*The answer.* The conjecture is false. There is an exchange that meets all the conditions of the authors, with a fee of one half, at which the lender loses at one price below the start and gains at a still lower one.

*What it means for prices and markets.* Whoever lends two goods to an automatic exchange earns fees, but ends up with more of the good that has lost value. The usual picture is that the fees win while the price stays near the start, and the loss wins once it has gone far enough. The theorem says that this picture is not a law. It depends on how the exchange sets its prices. If it lets the price move quickly at first and then very slowly, a great deal must be traded in the slow part. The fees on that can make up for the loss once more.

*An example with invented figures.* A lender puts half a unit of each of two goods into an exchange that already holds as much. The first good costs $10.10$ units of the second. Its price then falls to $0.139$. Had the lender kept the goods, they would now be worth $0.570$ units of the second good. In the exchange the lender has $0.084$ less. The price falls on to $0.099$. The goods kept would be worth $0.550$, and in the exchange the lender now has $0.207$ more. The exchange is made for this purpose, and its fee is far larger than those in use.

*The exact theorem.* The exchange follows the function $u(x,y)=\log x+\int_1^{y/x}\frac{ds}{s+g(s)}$ of its two holdings, with $g(r)=\frac{1000r}{10000r+1}+10r^8$. When $x$ and $y$ are its holdings, its price is $g(y/x)$. This $u$ meets all the conditions of the authors' Assumption 5.1 (UfB, QC, SI, I+ and SC). The fee is $\gamma=1/2$, the exchange holds $1/2$ of each good, and the lender adds $1/2$ of each. Then:

- $\Delta\gt 0$ at the price $g(1/2)$ and $\Delta\lt 0$ at the lower price $g(1/100)$, and trading reaches both;
- so there is no $p_\ast$ below the price at the start with $\Delta\lt 0$ from there up to the start and $\Delta\gt 0$ at every positive price below it.

*What it does not say.* It does not say that this happens at an exchange in use, or for every fee. For the most common rule, the constant product, the authors show that their conjecture holds (Example 5.5). Which further condition would make it true is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `BF.remark20_false`; the two prices are in `BF.divergence_loss_changes_sign_twice`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/bichuch-feinstein-divergence-fees/Main.lean`. A further condition of the paper, (UfA), is not part of the conjecture and fails for this $u$. On paper, $g$ can be changed beyond $r=2$ so that it holds too, and the two prices stay as they are. The figures of the example were computed apart from Lean.

*Known before.* The conditions, the notion of loss with fees, and the gain near the start (Lemma 5.4) are the work of the authors.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions on arXiv, at later work of the authors, at 18 of the 24 works found to cite the paper, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the text in *Operations Research*, six citing works that are not on arXiv, and some texts on SSRN.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
