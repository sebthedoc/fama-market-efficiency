# Refusing at random until no bad project applies is never the best rule

When the wish to be approved outweighs the cost of exaggerating, is it best to refuse at random until no bad project applies?

*Who asked.* Lauri Lovén and Sasu Tarkoma, The Endogeneity of Miscalibration: Impossibility and Escape in Scored Reporting, [arXiv 2605.07671](https://arxiv.org/abs/2605.07671), version 4 of 19 November 2026, page 23, Section 6.5. In a list of open directions they name

"whether $q_{sat}$ beats every rule approving types below $p_{min}$ (Proposition 4.15)".

An agent knows the chance $p$ that a project will succeed and reports a number $r$. The agent loses more the further the report is from the truth, and gains if the project is approved. The principal sees only the report and chooses a rule $q$, which gives the chance of approval for each report. Projects with $p$ below $p_{min}$ should be refused. In the case in question the gain from approval is so large that an agent with such a project would even report full certainty, $r=1$, to get it. The rule $q_{sat}$ then approves only the report $1$, and only with a certain chance below one. That chance is set so low that it does not pay for anybody below $p_{min}$ to report $1$.

*The answer.* No. In every game of the paper in which the gain from approval is that large, there is a rule that approves some projects below $p_{min}$ and gives the principal more than $q_{sat}$. The proof takes the same rule and approves the report $1$ slightly more often.

*What it means for prices and markets.* Advisers, forecasters and computer programs that act for people are often paid for being right and also gain when their proposal is accepted. If the second gain is large, they say that they are sure. The principal can take away the reason to exaggerate by refusing some proposals at random, but this also refuses good ones. Refusing so often that no bad project comes in always goes too far. If a few more reports of full certainty are approved, the first bad projects to slip through are just below the line and do little harm, while the good projects that are no longer refused are on average well above it. So under a better rule a report of full certainty does not prove that the project is good.

*An example with invented figures.* A project that succeeds brings the principal $1000$ euros and one that fails brings nothing. Refusing brings $500$ euros, so projects with a chance of at least one half should be approved. All chances from $0$ to $1$ are equally likely. The agent loses $100$ euros times the square of the distance between report and truth, and gains $36$ euros from approval. An agent whose project has the chance $0.45$ loses $30.25$ euros by reporting $1$, which is less than $36$. The rule of the paper approves the report $1$ with the chance $25/36$, about $69$ percent. Then only agents with a chance of one half or more report $1$, and the principal gets $586.81$ euros on average. If the report $1$ is always approved, all agents with a chance of $0.40$ or more report it, and the principal gets $620$ euros. A principal who knew every chance would get $625$.

*The exact theorem.* A report $r$ costs an agent of type $p$ the amount $\beta D(p,r)$, where $D$ is the loss that belongs to a strictly proper score with a strictly convex function $G$, continuous on $[0,1]$ and continuously differentiable inside. Approval is worth $\gamma$ to the agent. The types have a continuous positive density on $[0,1]$. The principal gets more from success than from refusal and more from refusal than from failure. Let $W(q)$ be what the principal expects under the rule $q$. If

$$
\frac{\gamma}{\beta}\gt D(p_{min},1),
$$

then there is a rule $q$ with $W(q)\gt W(q_{sat})$ that approves, with a positive chance, all types in some interval just below $p_{min}$. The paper calls this case the saturated regime.

In the example the cost is $(p-r)^2$ (the Brier score), the types are uniform, the principal gets $1$ from success, $0$ from failure and $\frac{1}{2}$ from refusal, and approval is worth $\frac{9}{25}$. The rule $q_1$ approves the report $1$ with certainty and no other. Then

$$
W(q_1)-W(q_{sat})=\frac{3}{25}-\frac{25}{288}=\frac{239}{7200}\gt 0.
$$

*What it does not say.* Which rule is best stays open, as the paper says, and we do not claim that $q_1$ is the best in the example. The authors prove that $q_{sat}$ is the best among the rules that refuse almost every type below $p_{min}$, and that stands.

*Lean.* The file is [General.lean](General.lean), and the theorem to read is `qsat_never_optimal`. The example is in [Main.lean](Main.lean), theorem `qsat_not_optimal`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/loven-tarkoma-2026-scored-reporting-qsat/General.lean`. The same holds for the file of the example. The game, the best reports of the agent and the rule for ties (in favour of the principal) are in the files as the paper defines them. The theorem says that a better rule exists. That it can be $q_{sat}$ with a slightly higher chance is in the proof, not in the statement.

*Known before.* The model, the rule $q_{sat}$ and the question are the work of Lovén and Tarkoma. The nearest older text is Lauri Lovén, Nam Do, Hassan Mehmood, Dinesh Kumar Sah and Sasu Tarkoma, The Behavioral Credibility Trilemma, [arXiv 2605.25739](https://arxiv.org/abs/2605.25739), version 2, Theorem 29 and Remark 30. It treats the rule $q_1$ for the Brier score in the same case and says that approval by chance can do better still. It does not compare $q_1$ with $q_{sat}$. That an agent with a stake in the decision will not report honestly under a proper score was shown by Boutilier (2012).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the list of versions on arXiv, where version 4 is the newest, at the companion paper in full, at works that the paper cites, at OpenCitations, which lists no work that cites them, at Crossref, and at Zenodo, which has only the numerical files of the authors. We found no earlier solution. The paper is accepted at ACM Transactions on Economics and Computation, and we found no journal version to open. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
