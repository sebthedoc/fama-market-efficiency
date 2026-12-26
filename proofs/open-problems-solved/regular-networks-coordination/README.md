# Coordination on a network: equal numbers of links are not always best

If the number of links is fixed, do people coordinate best when everybody has equally many links?

*Who asked.* Zhewei Wang, Emrah Akyol and Marcos M. Vasconcelos, Learning to Coordinate over Networks with Bounded Rationality, [arXiv:2604.07751](https://arxiv.org/abs/2604.07751), version 1 of 9 April 2026. Remark 5 on page 11 says:

"Theorem 7 shows that using K-regular graph maximizes a lower bound on $\mu_{A^\ast}(a^\ast|\beta)$ that depends on the graph only through $\lambda_1(A)$. Whether exact optimality holds for all $\beta$ remains an open question."

Agents sit in a network. Each chooses again and again whether to join a common task or to stay out. Joining pays more, the more neighbours join, and it costs something that depends on the difficulty $\theta$ of the task. If $\theta$ is below one half, the best outcome is that all join. The agents mostly choose what is better for them now, but they make mistakes. The number $\beta$ measures how rational they are: at $\beta=0$ they choose by chance, and the larger it is, the fewer mistakes they make. In the long run each pattern of choices has a certain chance. A network is *regular* if all agents have equally many links. The authors prove that regular networks are best for small $\beta$, and that they are best for a lower bound on the chance that all join, for every $\beta$. The question is whether they are best for this chance itself.

*The answer.* No. With $9$ agents and $18$ links, so $4$ links per agent on average, there is a connected network that is not regular and gives a greater chance that all join than every regular network. This is proved for one difficulty just below one half and one small $\beta$.

*What it means for prices and markets.* Many acts in markets pay only if others join: to use a new trading place, to accept a new means of payment or to stay in a fund when others may leave. For such acts it matters who is linked with whom, and not only how many links each one has. When three agents are all linked with each other, a small group that stays out can support itself. In the example every regular network has such triangles, and the better network has none. When the task is about as attractive as staying out, this counts more than equal numbers of links. This is a statement about a model, and we have not tested it on a market.

*An example with invented figures.* Divide nine agents into a group of four and a group of five. Link every agent of one group with every agent of the other, which gives $20$ links. Then take away two links that have no agent in common. Now $18$ links are left, two agents have three links, five have four and two have five. No three agents are all linked with each other. For the difficulty $\theta=0.48$ and $\beta=0.5$ the chance that all join is $1.9041$ percent. The best regular network with nine agents and $18$ links gives $1.9023$ percent. The difference is small, but it goes the other way. At $\theta=0.4$ with the same $\beta$, and at $\theta=0.48$ with $\beta=2$, the best regular network is better than this one. These figures are computed with $50$ digits over all regular networks of this size. They are not part of the Lean proof, which uses the values given below.

*The exact theorem.* Let $A$ be the matrix of a network with $N$ agents, with $A_{ij}=1$ if $i$ and $j$ are linked and $A_{ij}=0$ if not. For a pattern $a$ of zeros and ones let

$$
\Phi_A(a)=\frac{1}{2}\sum_{i,j}A_{ij}a_ia_j-\theta\sum_{i,j}A_{ij}a_j+\frac{\theta}{2}\sum_{i,j}A_{ij},\qquad
\mu_A(a|\beta)=\frac{e^{\beta\Phi_A(a)}}{\sum_be^{\beta\Phi_A(b)}},
$$

where $b$ runs over all $2^N$ patterns. In the paper $\mu_A(a|\beta)$ is the chance of the pattern $a$ in the long run. For a connected network and $\theta\lt\frac{1}{2}$ the best pattern $a^\ast$ is the one in which all join. Let $N=9$, $\theta=\frac{1}{2}-10^{-15}$ and $\beta=10^{-5}$, and let $H$ be the network of the example. Then

$$
\mu_H(a^\ast|\beta)\gt\mu_R(a^\ast|\beta)
$$

for every network $R$ with nine agents in which each has exactly four links.

*What it does not say.* We do not say which networks are best, or for which pairs of $\theta$ and $\beta$ the regular ones are. We do not claim that regular networks lose when the difficulty is far from one half. For a fixed $\theta$ other than one half, the theorem of the paper for small $\beta$ (Theorem 6) is not contradicted: there $\theta$ comes first and $\beta$ is then taken small enough, while here $\theta$ is close to one half for the given $\beta$. We say nothing about large networks.

*Lean.* The theorems to read are `RegularNetworksCoordination.irregular_beats_all_4regular` and `RegularNetworksCoordination.not_regular_always_optimal` in [Main.lean](Main.lean) (commit `9cd35d904`, SHA-256 `433676a73b4f5b2948119f8bd249a2e95dc3c771b2f8e8cd191697ced7828a9c`). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: `#print axioms` names only `propext`, `Classical.choice`, and `Quot.sound`. The file also proves that the pattern in which all join is the only best one (`allOnes_unique_max`). That the formula for $\mu_A$ gives the chances in the long run is taken from the paper.

*Known before.* An earlier preprint by Zhang and Vasconcelos ([arXiv:2403.15683](https://arxiv.org/abs/2403.15683), version 1, 2024, Theorem 3) states that regular networks are better for every $\beta$. Our example shows that Theorem 3 does not hold as stated there. The step from equation (65) to (66) in its proof is not valid in general: a smaller spread around the same mean does not always give a smaller sum of exponentials. We did not open the version in the proceedings of the IEEE Conference on Decision and Control 2024. The paper of 2026 calls the results of 2024 preliminary and leaves the question open. At $\theta=\frac{1}{2}$ the question belongs to an older theory of networks with a given number of links. Kahl and Luttrell ([arXiv:2410.01120](https://arxiv.org/abs/2410.01120)) find the best networks there when there are at most two links more than agents. As far as we can see, our case does not follow from their results.

*How we searched.* On 26 December 2026 we searched arXiv, Zenodo and the web by subject, authors and title, and read the later papers of the group that we found. OpenAlex was read on 26 December 2026: one work cites the 2026 paper and does not treat the question; only the same group cites the 2024 paper with Theorem 3. A second search was made by an AI session that had no part in the solution. We found no earlier answer to Remark 5, only the theorem of 2024 with the opposite statement. Some gaps remain: the list of works that cite the paper of 2026 could not be read at Semantic Scholar, Google Scholar was not read, the IEEE version of the 2024 paper was not opened, and a paper of 2026 by Wang and Vasconcelos with a similar title (L4DC 2026) was not found.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words (`STATEMENT_CHECK.md`). No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
