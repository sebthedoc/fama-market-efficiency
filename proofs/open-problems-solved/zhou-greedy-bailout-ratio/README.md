# Saving the most dangerous bank first is worth at least 63 percent of the best rescue

How good is it to save the bank with the highest threat index first?

*Who asked.* Hao Zhou, A study on the impact of strategic behaviour in financial networks, PhD thesis, University of Essex, 24 November 2023, page 132, under the words "there remain a number of open questions that require further investigation":

"with respect to the greedy algorithm, we have proved that its approximation ratio is at least 3/4 under the limited budget $M\le t_1\mu_v/(\mu_v-1)$ (presented in Theorem 3.2), An interesting question is to generalize this ratio to any amount of budget that is less than the minimal amount of cash injections sufficient to guarantee systemic solvency."

Banks owe one another. If a bank cannot pay in full, its creditors get less and may fail too. A regulator has the amount $M$ to give to banks and wants the total of all payments to rise as much as possible. The rule in question, called greedy, uses the *threat index* of each bank: how much all payments rise if this bank gets one more euro. It gives money to the failing bank with the highest index until some failing bank becomes solvent. Then it computes the indices again and goes on until the money is spent. The *ratio* is the rise under greedy divided by the greatest rise that the same money can bring.

*The answer.* The guarantee of $\frac{3}{4}$ does not hold for every budget that is too small to make all banks solvent. The greatest guarantee that does is

$$
1-\frac{1}{e}\approx0.632.
$$

Greedy reaches at least this share in every network without default costs and with every budget. And no greater share can be promised: for every $k\ge2$ there is a network of $2k+2$ banks, with a budget below half of what makes all banks solvent, where greedy reaches at most the share $1-(1-\frac{1}{k})^k$. For $k=2$ this is $\frac{3}{4}$, for $k=3$ it is $\frac{19}{27}$, about $0.704$, and it falls towards $1-\frac{1}{e}$ as $k$ grows.

*What it means for prices and markets.* A rule that looks only at the next euro can be short-sighted. In our networks one bank owes money to many others. A euro given to it helps them all a little and makes none of them solvent at once. Greedy sees banks that look just as urgent, saves these one after another, and has spent the budget before it comes to the bank on which all depend. The theorem says how much this can cost: never more than about $37$ percent of the best result, if failing banks cause no extra losses. The networks were built to show the limit. Nothing is said about how greedy does in usual ones.

*An example with invented figures.* Six banks, and nobody has money of its own. The bank $w$ owes $42$ million euros to each of two banks, $v_1$ and $v_2$. Each of these has a partner. $v_1$ and its partner owe $36$ million to one another and $12$ million each to a sixth bank. $v_2$ and its partner owe $14$ million to one another and $14$ million each to the sixth bank. The regulator has $42$ million. The banks $v_1$, its partner and $w$ have the same threat index, $4$, and $v_1$ has the smallest number. So greedy begins with $v_1$ and gives it $21$ million. Now $v_1$ can pay its $48$ million and its partner pays $36$, so payments rise by $84$ million. Then greedy gives $21$ million to $v_2$, and payments rise by $28+14=42$ million. Together this is $126$ million. If instead all $42$ million go to $w$, it pays $21$ million to $v_1$ and $21$ million to $v_2$. The same $126$ million follow from this, and the $42$ million paid by $w$ come on top: $168$ million. Greedy has reached three quarters. To make $w$ solvent takes $84$ million, so the budget is far too small to save everybody. With three such pairs in place of two, and debts chosen in the same way, greedy reaches $70.4$ percent, and with $50$ pairs $63.6$ percent.

*The exact theorem.* A network has finitely many banks with debts $\ell_{ij}\ge0$ of bank $i$ to bank $j$ and external assets $e_i\ge0$. There are no default costs: every bank pays the smaller of its total debt and its assets, in proportion to its debts, and among all such payments the greatest are taken. $F(e)$ is their sum. The threat index of a failing bank $i$ is $\mu_i=1+\sum_j\pi_{ij}\mu_j$, where $\pi_{ij}$ is the share of its debt that it owes to $j$, and the index of a solvent bank is $0$. In each round greedy gives $\min(M,t)$ to the failing bank with the highest index, where $M$ is what is left and $t$ is the least amount to this bank that makes some failing bank solvent. Among equal indices the bank with the smallest number is taken.

Let $e'$ be the assets at the end of greedy with the budget $M\gt0$. A number $c$ is a guarantee if

$$
F(e')-F(e)\ge c\left(F(e+x)-F(e)\right)
$$

for all networks, all numberings of the banks, all $e\ge0$, all $x\ge0$ with $\sum_ix_i\le M$ and all $M$ smaller than every total amount that makes all banks solvent. The greatest guarantee is $1-\frac{1}{e}$, where $e=2.718\ldots$ is the number and not the vector of assets. The inequality with $c=1-\frac{1}{e}$ holds also without the upper limit on $M$.

*What it does not say.* The authors' own bound is not touched: $\frac{3}{4}$ holds for budgets up to $t_1\mu_v/(\mu_v-1)$, and the budgets in our networks are larger. The best guarantee as a function of the budget is not treated. The value $1-\frac{1}{e}$ is approached, and we do not show that a network reaches it. In our networks several banks have equal indices and the numbering decides. By computation for $k=2$ to $5$, and not by proof, a small change of one debt removes the tie with $w$ and leaves the shares almost the same. With default costs there is no positive guarantee at all, as the authors show. That case is not treated here.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `best_guarantee`. `three_quarters_fails` says that $\frac{3}{4}$ is no guarantee, `greedy_ge` is the lower bound for every budget and `family_ratio` contains the networks. That the definitions mean what they should is shown by `clear_isGreatest`, `threat_existsUnique`, `greedy_exists` and `greedy_unique`: greatest payments and threat indices exist, and greedy has exactly one course. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/zhou-greedy-bailout-ratio/Main.lean`.

*Known before.* The rule, the ratio, the bound $\frac{3}{4}$ and the question are from Panagiotis Kanellopoulos, Maria Kyropoulou and Hao Zhou, Optimal Bailouts and Strategic Debt Forgiveness in Financial Networks ([arXiv 2202.10986](https://arxiv.org/abs/2202.10986)), and from Zhou's thesis. They also show that the ratio can be as low as $\frac{3}{4}$. The threat index is due to Gabrielle Demange (Management Science, 2018). That greedy choices reach the share $1-\frac{1}{e}$ in many problems goes back to Nemhauser, Wolsey and Fisher (1978), and our lower bound follows their pattern. Near work with other models: Papachristou and Kleinberg ([arXiv 2106.07560](https://arxiv.org/abs/2106.07560)) study greedy for payments of a fixed size, with a guarantee that depends on the network, and Klages-Mundt and Minca ([arXiv 2102.01800](https://arxiv.org/abs/2102.01800)) study it when the points of default are random.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the thesis, at the versions of the paper by the three authors, at the works that OpenCitations and Crossref list as citing it, at Zenodo and at the web. We found no earlier answer. Six of the citing works were seen by title and abstract only. Going by these, none is about this question. The article of Demange (2018) could not be opened. We read its abstract, which names no ratio, and do not know what the rest holds. OpenAlex and Semantic Scholar did not answer.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
