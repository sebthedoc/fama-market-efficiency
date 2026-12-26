# Claims in a reinsurance network are uniquely determined

When insurers insure one another, is there just one consistent set of claims?

*Who asked.* Ariah Klages-Mundt and Andreea Minca, Cascading Losses in Reinsurance Networks, Management Science 66(9), 2020, 4246 to 4268 ([10.1287/mnsc.2019.3389](https://doi.org/10.1287/mnsc.2019.3389)), page 4251:

"Conditioning on $\rho(\Psi\gamma BX\Psi^T)\lt1$ for all $(B,C)$ pairs that partition the domain into nonempty $(B,C)$-constant sets (and recalling that $C$ defines $\Psi$), $\Phi$ is everywhere a local contraction (i.e., $\Phi$ is a contraction restricted to each $(B,C)$-constant set by some metric). We can further show that $\Phi$ is globally nonexpansive. We conjecture that, under these conditions, $\Phi$ has a unique fixed point. However, this problem is more challenging because we need to establish a metric over which the function is globally contractive in order to use the existing machinery. We leave this as further work."

Insurers insure one another. A contract pays a share of the losses of the insured firm above a deductible, and often only up to a cap. What the insurer pays is a loss for the insurer, who may be insured too. So what each contract owes depends on what the others owe. The function $\Phi$ takes a list of liabilities, one for each contract, and gives the list that follows from it. A fixed point is a list that agrees with itself. A *regime* says which contracts have passed their deductible ($B$) and which have reached their cap ($C$). Within one regime $\Phi$ is linear up to a constant, and the condition with $\rho$ says that a loss sent round the network in that regime dies out.

*The answer.* Yes, the conjecture is true, for any number of firms and contracts, with or without caps. More holds. There is a single metric in which the whole system contracts, which is what the authors say is missing. It is a weighted sum of absolute differences. So the liabilities can be computed by iteration at a geometric rate. The assumption that a firm reinsures at most 100 percent of a layer is not needed.

*What it means for prices and markets.* After a large loss every insurer must know what it owes and what it will get. If two different lists of liabilities were both consistent, the contracts and the losses would not settle who is solvent. The theorem says that this cannot happen when losses die out in every regime that can occur. It is enough to look at the regimes one at a time, although the calculation may move through many of them. It also says that a plain method works. Start from any guess, let every contract compute what it owes, and repeat. The distance to the right answer shrinks in every round by at least a fixed share.

*An example with invented figures.* Two insurers, North and South, insure each other. North has a loss of its own of $5$ million euros and South one of $1$ million. South covers 90 percent of North's loss in two contracts, one for the part up to $10$ million and one for everything above. North covers 90 percent of South's loss. The claims that agree with one another are $9$, $18.95$ and $26.05$ million, together $54$ million, on losses from outside of only $6$ million. After all payments North bears $3.11$ and South $2.89$ million, which makes $6$. The two regimes are that North's loss is below $10$ million or above it. In each of them a loss that goes to the other firm and back has shrunk to 81 percent. Here all weights can be equal, and each round takes away at least a tenth of the distance. Start with all claims at zero, and the three claims together are $54$ million away from the answer. After $50$ rounds it is $0.28$ million. Start with $100$ million for each claim, and the distance falls from $246$ to $1.27$ million in $50$ rounds.

Theorem 1 of the paper does not cover this example. It asks for a radius below $1$ for one matrix that takes the largest entries from all regimes together, and here that radius is about $1.27$.

*The exact theorem.* A network has finitely many contracts. Contract $i$ has an insurer, an insured firm, a rate $\gamma_i\ge0$, a shock $s_i$, a deductible $d_i$ and a cap $c_i\ge0$, which may be infinite. Shocks and deductibles may be any real numbers. For a list $l$ of liabilities let

$$
\Phi_i(l)=\min\left(\max\left(\gamma_i\left(\sum_jl_j+s_i-d_i\right),0\right),c_i\right),
$$

where the sum is over the contracts $j$ whose insurer is the firm insured by $i$. Suppose that at every $l\ge0$ the matrix $\Psi\gamma BX\Psi^T$ of its regime has spectral radius below $1$. Then:

- There are weights $w_i\ge1$ and a number $r\lt1$ with

$$
\sum_iw_i\left|\Phi_i(q)-\Phi_i(l)\right|\le r\sum_iw_i\left|q_i-l_i\right|\qquad\text{for all }l,q\ge0.
$$

- There is exactly one $l$ with $\Phi(l)=l$. From every start $x\ge0$ the list after $k$ rounds is within $r^k$ times the starting distance of it, measured by such a weighted sum.

*What it does not say.* The condition is asked in every regime that occurs for some $l\ge0$, as in the paper. Nothing is said about networks that do not meet it. The weights and the rate $r$ depend on the whole network, the shocks included, and the theorem gives no value for them. Our theorem also contains Theorem 1 of the paper, because the matrix of each regime is at most the matrix of largest entries, entry by entry. That is an argument on paper and is not in Lean.

*Lean.* There are two files. [Strong.lean](Strong.lean) has the theorems to read, `global_contraction` and `unique_fixed_point_strong`. [Main.lean](Main.lean) has the conjecture in its printed form, `unique_fixed_point`, with the paper's assumptions on layers. Lean 4.36.0 with Mathlib accepts both (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run them, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/klages-mundt-minca-unique-fixed-point/Strong.lean`, and the same with `Main.lean`.

*Known before.* The model, the condition and the conjecture are from Klages-Mundt and Minca, and so is uniqueness under the stronger condition of their Theorem 1. That nonnegative matrices whose rows or columns can be chosen independently have common weights is known: Nesterov and Protasov (2013), Theorem 4, after Blondel and Nesterov (2009). The same idea is known for Markov decision problems from Bertsekas and Tsitsiklis (1991). What belongs to this problem is the step before. Each contract has one insurer, so the regimes of different firms occur in every combination, and the paper's condition becomes a condition of that known kind. Near general theory is in Akian, Gaubert and Nussbaum (arXiv 1201.1536), on when a map that does not expand distances has only one fixed point.

*How we searched.* On 26 December 2026 we looked through the works that OpenCitations lists as citing the paper, by title, and at later work of the authors. We searched arXiv, Zenodo and the web, also for the theory of common weights. We found no earlier answer. Some gaps remain. We could not open the Cornell thesis of Klages-Mundt, and Tang, Tong and Xun (European Journal of Operational Research, 2022). Blondel and Nesterov (2009) and Bertsekas and Tsitsiklis (1991) are known to us from descriptions in other works. OpenAlex was not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in finding or proving either form held the stronger form against the printed words, and another that had no part in the first proof did so for the printed form. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
