# Handing over debt claims need not lead to a stable outcome

Is there always a stable outcome when banks may hand over debt claims?

*Who asked.* Panagiotis Kanellopoulos, Maria Kyropoulou and Hao Zhou, Debt Transfers in Financial Networks: Complexity and Equilibria, AAMAS 2023, pages 260 to 268 ([copy at the University of Essex](https://repository.essex.ac.uk/34566/1/p260.pdf)), page 267:

"Our work leaves some interesting open questions for further study. Regarding Nash equilibria, do they always exist in debt transfer games where banks wish to maximize their total assets and $\alpha\in\lbrace0,1\rbrace$? Similarly, when banks wish to maximize their equity, do equilibria always exist when $\alpha\in[0,1)$?"

The doctoral thesis of Hao Zhou (University of Essex, 2023, pages 132 and 133) calls both cases open as well.

Banks owe each other money. A bank that cannot pay all its debts is in default. It pays only the share $\alpha$ of its assets, and its creditors divide this in proportion to their claims. So $\alpha=1$ means no default costs, and $\alpha=0$ that everything is lost. Suppose bank J owes bank A as much as A owes bank X. Then A may hand its claim over to X: both debts go, and J owes X instead. Each bank decides which of its claims to hand over. The question is whether there is always a choice of all banks from which no bank gains by departing alone.

*The answer.* No, in both cases. When banks maximize total assets, there is a network of five banks without a stable choice for $\alpha=1$ and one of eight banks for $\alpha=0$. When they maximize equity, there is a network of seven banks for every $\alpha$ in $[0,1)$. With the authors' own results every case is now settled: a stable choice is guaranteed only when banks maximize equity and there are no default costs.

*What it means for prices and markets.* A claim on a bank is worth what the bank will pay, and this depends on what other banks do with their claims. In our networks one bank does best by doing the opposite of a second bank, and the second by doing the same as the first. So they never settle, and there is no one outcome from which to read the value of the claims. The networks are built for the purpose. They say nothing about how often this happens among real banks.

*An example with invented figures.* A bank in default loses half of its assets, and the banks want their equity to be large. Bank J has nothing and owes $2$ million euros each to A and B. A has $2$ million euros and owes $2$ to X. B has $2$ and owes $2$ to Y. Bank P owes $5$ to A and bank Q owes $6$ to B, and each has $4$ of its own. X and Y pass on to P and Q, half and half, whatever they get. J pays nothing, so a bank that hands over its claim on J saves $2$ million, and P and Q get less.

If both keep their claims, the equity is $5$ for A and $6$ for B. Then A hands its claim over and has $7$, and B is left with $2.5$. Now B hands over too and has $4$, and so has A. Then A does better to keep its claim, with $5$, and B has $4.5$. Then B does better to keep its claim as well, with $6$, and the circle starts again.

*The exact theorem.* A network has debts and assets that are not negative, and payments are the largest that fit the rule above. An equilibrium is a choice of claims for each bank such that no bank gets strictly more by another choice of its own claims.

- For total assets and $\alpha=1$, and for total assets and $\alpha=0$, there is a network without an equilibrium.
- For equity and every $\alpha$ with $0\le\alpha\lt1$ there is a network without an equilibrium.

In all of them no two claims are in each other's way, and no new claim that can be handed over arises. So the order in which claims are handed over plays no part.

*What it does not say.* Only choices without chance (pure equilibria) are meant, as in the paper. If banks may draw lots, these games have an equilibrium, as all finite games do. For equity the network depends on $\alpha$. We do not know the smallest networks.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `answers`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kanellopoulos-debt-transfer-equilibria/Main.lean`. The payments, their existence after every choice, the claims that can be handed over and the equilibrium are defined or proved in the file.

*Known before.* The game and the two other cases are the work of the authors. For total assets with $\alpha$ between $0$ and $1$ there need not be an equilibrium (Theorem 4.1, proved for every such $\alpha$ as Theorem 4.6 of the thesis). For equity with $\alpha=1$ there always is one (Theorem 4.5). The plan of our proof is theirs too: two banks with one claim each, and none of the four cases stable. New are the three networks.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, the thesis, later works of the authors, later papers on claims trading, debt swaps and bailouts, Crossref, OpenCitations and Zenodo, and at the web by subject. We found no earlier solution and no journal version. The list of works that cite the paper may be incomplete: Crossref counts three without naming them, Semantic Scholar did not answer, and OpenAlex was not read. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
