# When the way of pricing changes how much is sold in a fire sale

When does it matter for a fire sale whether sellers share one average price?

*Who asked.* Maxim Bichuch and Zachary Feinstein, A Repo Model of Fire Sales with VWAP and LOB Pricing Mechanisms, [arXiv 2005.05364](https://arxiv.org/abs/2005.05364), version 3, page 16, Section 4.1.3 (published in *European Journal of Operational Research* 296, 2022):

"We conjecture that the distinction between the two setting occurs only if some bank is both liquidating and borrowing."

In both settings banks need cash and can sell an asset or borrow against it at the repo rate $r$. Under VWAP all sellers get the same average price. Under LOB all sell into the order book at the same time, so whoever sells less gets a better average. "Distinction" means that the total amount sold differs.

*The answer.* Let $r\gt 0$.

- If every bank could cover its need by selling all it has, even when all others do so too, the conjecture is right.
- If banks may fail, it is right if what a failing bank leaves unpaid counts as borrowed, as in the paper's own formula in Section 4.1.
- It is false if only loans to banks that do not fail count as borrowed.

*What it means for prices and markets.* Models of fire sales have to say at which price each seller gets rid of the asset. The simple choice is one average price for all. The other is closer to a real order book. Does the choice matter for how much is sold and how far the price falls? The theorem says that among sound banks it does not matter, unless some bank does both, selling a part and borrowing on the rest. If banks can fail, there is a further case: under a common average price a large failing bank can pull down a small one that would have got out in time in a real order book.

*An example with invented figures.* A small bank holds $1$ unit of the asset and needs $0.89676$ in cash. A large bank holds $100$ units and needs $101$, more than it can ever raise, so it sells everything. The book pays $1-x/250$ for unit $x$, and loans cost $1$ percent. With one average price both banks sell all, $101$ units at $0.798$, and the small bank fails too. In the order book the small bank sells $0.9$ units, gets exactly $0.89676$ for them and is done, and the total is $100.9$. Nobody has taken a loan.

*The exact theorem.* Bank $i$ holds $a_i\gt 0$ units and needs $h_i\gt 0$ in cash. The book pays $f(x)$ for unit $x$, with $f(0)=1$ and $f$ positive, continuous and strictly decreasing, and the repo price depends only on the total sold. Banks act as in the paper's problem (2.2), and a bank that cannot cover its need sells all. Take any solution of the VWAP setting and any of the LOB setting, with $r\gt 0$. If in neither of them a bank both sells and leaves a part of its need open, the two totals are equal. If every bank could cover its need even when all sell all, a bank that leaves a part open has taken a loan, and this is the conjecture. The example above satisfies the assumptions of the paper and shows that the conjecture fails when only loans to banks that do not fail count.

*What it does not say.* The paper also allows $r=0$. On paper the conjecture holds there for sound banks if each setting has only one solution, and can fail if there are several.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `conjecture_solvent`, `conjecture` and `default_example`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/bichuch-feinstein-repo-distinction/Main.lean`. The case $r=0$ is not in Lean.

*Known before.* The model and both ways of pricing are the work of the authors, who also note that the totals are always equal if nobody may borrow.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at all versions on arXiv, at extracts of the published article, at works that cite it (by title, seven opened), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The full text of the journal, a paper of Feinstein and Hałaj (2023) and some other works that cite the article were not opened.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
