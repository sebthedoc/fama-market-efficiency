# Two stories that fit equally well

Does slower learning let the simpler story win?

*Who asked.* David J. Jin, Singular Equilibrium and Selection of Narratives, [arXiv 2610.11615](https://arxiv.org/abs/2610.11615), version 1 of 8 October 2026, Supplemental Appendix S.7, page S13:

"We conjecture that the learning coefficient can select between classes if the agent updates her beliefs using fractional posteriors, but we do not pursue this here."

A class is a set of parameters that all give the same prediction, and the classes in question fit the truth equally well. The learning coefficient is smaller for a class that needs fewer coincidences. In a fractional posterior the likelihood is raised to a power below one, so that data count for less. The paper does not say whether the power is fixed.

*The answer.* It depends on the power. If it is fixed, which is the usual meaning, the conjecture is false: almost surely no class ever takes over, whatever the coefficients. If it falls with time at a suitable rate, selection is possible: we give an example in which the belief settles on the class with the smaller coefficient.

*What it means for prices and markets.* Investors may hold two stories about a market that explain the past equally well, though neither is quite right. Whichever story has had the better luck lately looks true. As more data come in, luck piles up faster than the reward for being the simpler story, so belief swings between the two for ever. Counting each piece of news for half, or for a tenth, does not stop the swings. It stops only if later learning is damped more and more, so that luck cannot pile up while the reward for simplicity still grows.

*An example with invented figures.* This is the example of the proof. Three outcomes are equally likely. One story gives them the chances $1/2$, $1/4$, $1/4$, the other $1/4$, $1/2$, $1/4$. The first has the smaller coefficient. After a million draws the numbers of the first and second outcome differ typically by about $816$. If each piece of news counts for half, belief in the first story is then almost $1$ if the luck was on its side and almost $0$ if not. If the power is $t^{-3/4}$, belief in the first story is $0.856$ in the lucky case and $0.852$ in the unlucky one. After $10^{12}$ draws, again with typical luck, it is $0.951$ in both.

*The exact theorems.* First, let the power be any fixed $\alpha\gt 0$. There are finitely many outcomes, all with positive probability. The parameters form a compact convex set with interior points, the predictions are positive and Lipschitz, and the prior density lies between two positive constants. Two classes have different predictions that fit the truth equally well, and the condition S.1(iv) of the paper holds on a neighbourhood $U$ of one of them. Then almost surely, for every $\varepsilon\gt 0$, the weight of $U$ is below $\varepsilon$ infinitely often. Second, let the power be $t^{-\gamma}$ with $1/2\lt\gamma\lt 1$. In the example the weight of the half of the parameters around the first story goes to $1$ almost surely.

*What it does not say.* This is for a fixed action of the agent. With three or more classes the first theorem says that none takes over. It does not say that each of them returns again and again. That the example meets all assumptions of the paper, and has the coefficients $1/2$ and $1$, is on paper. So are a general theorem for falling powers and the case of the power $1/\ln t$, which does not select.

*Lean.* The files are [General.lean](General.lean), with the theorem `fixed_power_no_selection_ae`, and [Main.lean](Main.lean), with the theorems `fracPost_selects_class1_ae` and `fracPost_no_selection_fixed_alpha_ae` for the example. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/jin-singular-equilibrium-fractional-posterior/General.lean`. The same command with the other name runs the second file.

*Known before.* The model, the result that ordinary learning does not select between classes, and the conjecture are the work of Jin. The learning coefficient and its part in the weight of evidence come from Watanabe's theory of singular models, which also treats powers of the likelihood. We know his works from summaries only.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at Zenodo, and at the web by title, author and topic, also for work on fractional posteriors and on Watanabe's theory. We found no earlier solution. Not opened: the full text of the older works on these two subjects. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
