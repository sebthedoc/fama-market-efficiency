# A search never calls for paying more than the find is worth

Must a contract for a search ever pay more than the find is worth?

*Who asked.* Martin Hoefer, Conrad Schecker and Kevin Schewior, Designing Exploration Contracts, [arXiv 2403.02317](https://arxiv.org/abs/2403.02317), version 3 of 23 January 2025, page 5, footnote 1 (also STACS 2025). P is the one who pays:

"We make the natural assumption that $t_{ij} \le b_{ij}$, i.e., every transfer in the contract is bounded by the prize value of P. For all scenarios we study here (linear contracts, no agent value, binary boxes, i.i.d. with single positive prize for P) it is straightforward to see that this assumption is w.l.o.g. - there is an optimal contract that satisfies $t_{ij} \le b_{ij}$ for all $(i, j) \in [n] \times [m]$. It is a very interesting open problem to prove that this holds beyond the cases we study here."

*The answer.* It holds for every instance of their model: there is always a best contract in which no payment is larger than what the find is worth to the one who pays.

*What it means for prices and markets.* A fund pays an analyst for finding an investment, a buyer pays a broker, a firm pays a recruiter. They see what is brought to them, but not how the search went. So they can pay only for the find. One might think that it can help to overpay for a poor find now and then: the promise makes the searcher look in places that are costly to look into, and a good find may turn up there. The theorem says that this is never needed. The same search can be had, or one that is better for the payer, by paying more for the good finds of that place and no more than its worth for a poor one.

*An example with invented figures.* A broker can look into one house at a cost of $1$. The house suits the buyer or not, with equal chances. If it suits, it is worth $8$ to the buyer, otherwise $0$. The broker cares only for the fee. A buyer who promises $8$ for a house that does not suit and $4$ for one that does gets the broker to look. The buyer then loses $8$ or gains $4$, which is a loss of $2$ on average. Paying nothing for a house that does not suit and $6$ for one that does also gets the broker to look, and the buyer gains $1$ on average. The best is to pay $2$ for a house that suits: half of $2$ just covers the cost of looking, and the buyer gains $3$ on average. In neither of the last two contracts is a payment above the worth of the find.

With several houses it is less plain, because a promise for one house changes whether and when the broker looks into the others. The theorem covers this.

*The exact theorem.* There are $n$ boxes. Opening box $i$ costs $c_i\ge 0$ and shows prize $j$ with probability $p_{ij}$, independently of the other boxes. Prize $j$ of box $i$ is worth $a_{ij}\ge 0$ to the agent, who searches, and $b_{ij}\ge 0$ to the principal, who pays. A contract names payments $t_{ij}\ge 0$. The agent opens boxes one after another, may let every step depend on what was found, and in the end takes one prize from an opened box or none. If it is prize $j$ of box $i$, the agent gets $a_{ij}+t_{ij}$ less the costs of all opened boxes, and the principal gets $b_{ij}-t_{ij}$. The agent searches in a best way for themselves, and among equally good ways in the one that is best for the principal.

There are a contract with $0\le t_{ij}\le b_{ij}$ for all $i$ and $j$ and a best search of the agent under it, such that no contract with payments $t_{ij}\ge 0$ and no best search under that contract gives the principal more. In particular a best contract exists.

*What it does not say.* It does not say how to find a best contract, or that every best contract has small payments.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `Exploration.bounded_transfers_optimal`. The step for a single box is `Exploration.box_lemma`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/exploration-contract-overpay/Main.lean`. In Lean the agent may use every search that depends on what was found, and not only searches in a fixed order. Searches that use chance are not in the paper and not in Lean. The figures of the example were computed apart from Lean.

*Known before.* The rule for the best search is that of Weitzman (*Econometrica*, 1979). The model and the special cases are the work of the authors.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read arXiv version 3 and the published paper, opened seven of the nine works that Semantic Scholar lists as citing it, and looked at later papers of the three authors, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the other two citing works, which are not on arXiv, and the slides of the talk at STACS. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
