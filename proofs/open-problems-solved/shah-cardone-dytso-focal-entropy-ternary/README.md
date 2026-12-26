# Forecasts trained with the focal loss, and the rarest of three outcomes

Can a popular way of training forecasts push the rarest of three outcomes even lower?

*Who asked.* Jaimin Shah, Martina Cardone and Alex Dytso, Functional Properties of the Focal-Entropy, [arXiv 2603.02533](https://arxiv.org/abs/2603.02533), version 1 of 3 March 2026, Section 4.3, page 8, Conjecture 1 (also at the conference AISTATS 2026):

"Let $|S|=3$. Then, for all $\gamma\gt 0$, it holds that $p_{\min}\gt p_{\gamma,a}$, i.e., $d_3\lt 0$ (i.e., the over-suppression regime is absent for $|S|=3$)."

A forecaster gives chances $q$ to several outcomes and is penalised by a loss. The focal loss is $-(1-q)^\gamma\ln q$ for the chance $q$ that was given to what then happened. It is used in machine learning when some outcomes are rare. For $\gamma=0$ it is the logarithmic loss, and the best forecast is the truth $p$. For $\gamma\gt 0$ the best forecast differs from the truth. Here $d_3$ is the smallest true chance minus the one that the best forecast gives to the same outcome. The authors show that with four outcomes a very small chance can be pushed even lower.

*The answer.* The conjecture is true. With three outcomes the best forecast under the focal loss gives the rarest outcome more than its true chance, for every $\gamma\gt 0$ and every distribution that is not uniform. For the uniform distribution nothing changes, and $d_3=0$.

*What it means for prices and markets.* Lenders and insurers use models that give chances to a few outcomes, say paid, late and default, where the last is rare. If such a model is trained with the focal loss, its figures are not chances that one can price with. The theorem gives the direction of the error for the rarest of three outcomes: its chance is always overstated. A loan priced on the raw figure for default would be too dear, never too cheap for that reason. With four outcomes the error can go the other way. So the number of outcomes matters before one trusts even the sign of the correction.

*An example with invented figures.* A loan is paid on time with chance $0.90$, late with chance $0.08$ and not at all with chance $0.02$. With $\gamma=2$ the best forecast under the focal loss is about $0.683$, $0.248$ and $0.069$. So default looks more than three times as likely as it is. Now take four outcomes, three with chance $0.333$ each and one with $0.001$. With $\gamma=1$ the best forecast gives the last one only about $0.00097$.

*The exact theorem.* For $0\lt q\lt 1$ let $\phi_\gamma(q)=(1-q)^{\gamma-1}(1-q-\gamma q\ln q)$. Let $\gamma\gt 0$, let $q_1\ge q_2\ge q_3\gt 0$ add up to $1$, and let $q_3\lt 1/3$. Put

$$
p_i=\beta\frac{q_i}{\phi_\gamma(q_i)},\qquad \frac{1}{\beta}=\sum_{j=1}^{3}\frac{q_j}{\phi_\gamma(q_j)}.
$$

Then $p_3\lt q_3$. By Theorem 1 and Remark 2 of the paper, $q$ is the best forecast exactly when the truth is this $p$, and every truth with three positive chances arises in this way.

With Proposition 16 and Corollary 3 of the paper it follows that, for three outcomes, the best forecast is never more certain than the truth: its entropy is at least as high. In the paper this needed a further condition. This step is on paper.

*What it does not say.* It says nothing new about four or more outcomes. It is about the best forecast under the loss, not about what a model reaches in training.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `conjecture1_ternary` and `conjecture1_d3_neg`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/shah-cardone-dytso-focal-entropy-ternary/Main.lean`. That the formula for $p$ describes the best forecast is a theorem of the authors and is not in Lean.

*Known before.* The question, the formula and the example with four outcomes are the work of the authors. They proved the case of two outcomes and, for three, the case in which the middle probability is not raised. The focal loss is by Lin and others (2017). Charoenphakdee and others (2021) showed that its best forecast is not the truth and how to correct for it.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at its references, at the theory of majorization, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
