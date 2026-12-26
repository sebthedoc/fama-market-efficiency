# Paying early to save a debtor need not lead to a stable choice

If firms may pay debts early and a firm in default pays nothing, is there always a stable choice?

*Who asked.* Hao Zhou, Yongzhao Wang, Konstantinos Varsos, Nicholas Bishop, Rahul Savani, Anisoara Calinescu and Michael Wooldridge, Selfishly Prepaying in Financial Credit Networks, Journal of Artificial Intelligence Research 81, 2024, 877 to 906 ([10.1613/jair.1.16527](https://doi.org/10.1613/jair.1.16527)), page 903:

"Building upon the existing model, our analysis leaves a number of compelling questions unresolved. For instance, there remains a need for a conclusive answer regarding the existence of PSNE when firms seek to maximize their total assets under the condition $\alpha=0$."

PSNE stands for a Nash equilibrium in pure strategies: a choice for each firm that no firm wants to change alone. Firms owe one another money, and each has some cash. Before the day on which all debts are settled a firm may pay some of its debts early, each in full, out of its own cash. On the day itself a firm that has enough pays all it owes. A firm that has not enough is in default, and only the share $\alpha$ of its assets reaches its creditors. With $\alpha=0$ a default destroys everything. Why would a firm pay early? The money may save a debtor from default, and then more comes back.

*The answer.* No. At $\alpha=0$ there is a network of seven firms with no pure equilibrium. The authors show that there is always one at $\alpha=1$ (Theorem 3) and that there may be none for $0\lt\alpha\lt1$ (Theorem 4). So existence is now settled for every $\alpha$: only at $\alpha=1$ is it sure.

*What it means for prices and markets.* When defaults are costly, a rescue by one creditor can help another. In the example each of two firms can send money that flows on through the network and comes back to the other or to itself. One of them wants to do it only if the other does not, and the other only if the first does. So whatever is chosen, somebody regrets it. In such a network one cannot say what the firms will do by looking for a stable set of early payments, even if everybody knows all debts and all cash. The network was built for this purpose. The theorem does not say how often real networks are like this.

*An example with invented figures.* This is the network of the theorem, with amounts in million euros. Firms $A$ and $B$ have $2$ in cash each. $A$ owes $2$ to $X$, $B$ owes $2$ to $Y$, and both owe $4$ to an outside lender. $X$ and $Y$ have no cash, and each owes $1$ to $P$ and $1$ to $Q$. $P$ has $2$ in cash and owes $3$ to $B$. $Q$ has $1$ in cash and owes $3$ to $A$. So $P$ can pay $B$ as soon as one of $X$ and $Y$ pays, and $Q$ can pay $A$ only if both do. $A$ and $B$ default in any case, and only their early payments reach $X$ and $Y$. The table shows what $A$ and $B$ have in the end.

| | $B$ waits | $B$ pays $Y$ early |
|---|---|---|
| $A$ waits | $A$ has $2$, $B$ has $2$ | $A$ has $2$, $B$ has $3$ |
| $A$ pays $X$ early | $A$ has $0$, $B$ has $5$ | $A$ has $3$, $B$ has $3$ |

If both wait, $B$ gains by paying. If only $B$ pays, $A$ gains by paying too. If both pay, $B$ gains by waiting, since $A$'s payment is enough for $P$. If only $A$ pays, $A$ has lost its money and gains by waiting. That is the start again.

*The exact theorem.* There is a network of seven firms, with debts and cash that are nonnegative and with no debt of a firm to itself, for which the following holds at $\alpha=0$. After every feasible set of early payments there are maximal clearing payments. No feasible set of early payments is a pure Nash equilibrium when each firm wants the largest total assets. Feasible means: only debts are paid, each in full, and the early payments of a firm are at most its own cash at the start. *Clearing payments* are payments in which every firm that has enough pays all its debts and every other firm pays nothing. They are *maximal* if no other clearing payments are larger anywhere. Total assets are the cash after the early payments and what the debtors pay on the day.

*What it does not say.* It is about pure choices. A Nash equilibrium in which firms choose at random always exists in a game with finitely many choices. It is about total assets. For equity, which is what is left after all debts, the authors show that every choice is an equilibrium (Theorem 7). Debts are paid early in full or not at all, as in the paper. It is one network, built for the purpose. We do not say how much work it takes to decide whether a given network has an equilibrium at $\alpha=0$. The paper has a result on that for $0\lt\alpha\lt1$ (Theorem 6).

*Lean.* The theorem to read is `no_equilibrium` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/zhou-etal-prepayment-alpha-zero/Main.lean`. The two theorems of the authors for $\alpha\gt0$ are not in the file.

*Known before.* The model, the question and the answers for $\alpha\gt0$ are from Zhou and others. Their network for $0\lt\alpha\lt1$ also has two firms that can pay early, and a table with two rows and two columns. Payments that clear a network of debts are from Eisenberg and Noe (2001), and with default costs from Rogers and Veraart (2013).

*How we searched.* On 26 December 2026 we looked at the works that Crossref, OpenCitations and Semantic Scholar list as citing the paper. There were two, and neither treats early payments at $\alpha=0$. We also searched the web by topic and for later work of several of the authors. We found no earlier answer. OpenAlex was not read and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
