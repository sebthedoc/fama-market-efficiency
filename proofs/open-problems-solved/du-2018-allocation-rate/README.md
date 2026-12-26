# No rule for sharing out the good beats the logarithm

Can an auction with N bidders respond to their demands faster than log N?

*Who asked.* Songzi Du, Robust Mechanisms Under Common Valuation, Econometrica 86(5), 2018, 1569 to 1588 ([10.3982/ECTA14993](https://doi.org/10.3982/ECTA14993)), page 1582, in Section 6:

"It is an interesting open question if one could construct an allocation rule such that $1/A_N$ grows faster than $\log N$ and $\max_{i,m_{-i}}\frac{\partial q_i^N}{\partial m_i}(1,m_{-i})=C$, which would give a faster convergence rate than $O(1/\log N)$ for the revenue guarantees."

A seller has one good that is worth the same to all $N$ bidders, but nobody knows how much, and the seller does not know what the bidders know. Du constructs an auction whose expected revenue comes close to the whole value as $N$ grows, whatever the bidders know and in every equilibrium. Each bidder $i$ names a demand $m_i$ between $0$ and $1$ and gets the share $q_i(m)$ of the good. One number of this *allocation rule* drives the guarantee. Add up how much each bidder's share rises when this bidder asks for a little more, and take the smallest value of the sum over all demands. This is $1/A_N$. In Du's own rule it is $1+\frac{1}{2}+\ldots+\frac{1}{N}$, which is about $\log N$. If it could grow faster, his sufficient condition would give a better guarantee.

*The answer.* No. For every differentiable allocation rule

$$
\frac{1}{A_N}\le2e(\log N+1).
$$

The condition on the slopes at the demand $1$, with the constant $C$, is not needed for this. Du's rule has $1/A_N\ge\log N$, so no such rule beats it by more than a constant factor when $N$ is large.

*What it means for prices and markets.* The seller earns because a bidder who asks for more gets more, and pays for it. The theorem says that there is a limit to this for all bidders together. There is only one good. If one bidder's share reacts strongly, less is left for the others to react with, and a thousand bidders together cannot react at every demand more than about $43$ times as much as one bidder in Du's auction. So the way to a better guarantee in Du's framework does not lead through a cleverer rule for sharing out the good that would leave the logarithm behind. This is a statement about one sufficient condition in the paper. Other auctions can do better: Brooks and Du (2021) reach a gap to the full value of the order $\frac{1}{\sqrt{N}}$ with auctions of another kind.

*An example with invented figures.* Three bidders demand $60$, $40$ and $10$ percent of a good. In Du's rule the lowest gets a third of their own demand, $3.3$ percent. The next one gets this and half of the difference of $30$, together $18.3$ percent. The highest gets this and the whole difference of $20$, together $38.3$ percent. This makes $60$ percent, the highest demand. If the highest bidder alone asks for one point more, this bidder gets one point more. If the second alone does so, this bidder gets half a point more, and the lowest a third of a point. The sum of the three is $1+\frac{1}{2}+\frac{1}{3}\approx1.83$. With a thousand bidders the sum is about $7.5$ and with a million about $14.4$. Our bound for all rules is about $43$ for a thousand and about $81$ for a million. So a thousand times as many bidders add only about $38$ to the bound.

*The exact theorem.* Let $N\ge1$. An allocation rule is a function $q$ from the closed cube $[0,1]^N$ to $\mathbb{R}^N$ with $q_i\ge0$, $\sum_iq_i\le1$ and $q_i(m)=0$ whenever $m_i=0$. Let $\frac{1}{A_N}$ be the infimum of $\sum_i\frac{\partial q_i}{\partial m_i}(m)$ over $m\in[0,1)^N$.

- If $q$ is differentiable at every point of the closed cube, as a function of all demands together, then $\frac{1}{A_N}\le2e(\log N+1)$. The slopes need not be continuous or bounded.
- The same bound holds if the derivatives are only right derivatives, as footnote 9 of the paper allows, $q$ is measurable and there is a number $K$ such that $q_i(m)+Km_i$ is nondecreasing in $m_i$ for every bidder $i$. This means that the slopes are bounded below. $K$ may depend on the rule and on $N$. Du's rule is of this kind, with $K=0$.

*What it does not say.* One kind of rule is covered by neither part: rules with kinks, that is with right derivatives only, whose slopes are also not bounded below. We do not say that the convergence rate of the revenue guarantee cannot improve. The bound leaves room for a constant factor in $1/A_N$, and in the paper's condition such a factor would already change the rate. The bound is about this condition, Proposition 2 of the paper. It is no limit on what other auctions can guarantee.

*Lean.* There are two files. [Differentiable.lean](Differentiable.lean) has the theorem to read, `du_differentiable`. [Main.lean](Main.lean) has the one for rules with kinks, `du_open_question`. Lean 4.36.0 with Mathlib accepts both (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run them, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/du-2018-allocation-rate/Differentiable.lean`, and the same with `Main.lean`. That $1/A_N$ is $1+\frac{1}{2}+\ldots+\frac{1}{N}$ for Du's rule is from the paper and is not in these files.

*Known before.* The auction, the number $1/A_N$, its value for Du's rule and the condition for the guarantee are Du's. The first step of our proof, an integration by parts that turns slopes into shares, is the standard tool of auction theory since Myerson (1981). For rules whose slopes are not continuous we use a form of the divergence theorem that asks only for derivatives at every point, and it is in Lean's library. We found no earlier statement of an upper bound on $1/A_N$.

*How we searched.* Two searches were made on 26 December 2026. They looked at the printed article and the versions on arXiv, at the later papers on the author's page, which were searched by words in full text, at the titles of the $62$ records that OpenCitations lists as citing the paper, at arXiv, Zenodo and the web. Two of the citing or related papers were opened as close to the question. We found no earlier answer. Some gaps remain. Most citing works were seen by title only, and two that are close by title were not opened: Bergemann, Brooks and Morris, Countering the winner's curse (2020), and Xi and Xie, Strength in numbers. OpenAlex was not read, Semantic Scholar did not have the paper and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
