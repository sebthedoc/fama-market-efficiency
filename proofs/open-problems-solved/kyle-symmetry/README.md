# Large traders who are alike trade alike

Can large traders who are alike end up trading differently?

*Who asked.* Albert S. Kyle, Informed Speculation with Imperfect Competition, *Review of Economic Studies* 56(3), 1989. We read the published version. On page 329, after Theorem 5.1, it says:

"In the uniqueness part of the theorem, symmetry is also a constraint. We conjecture that the theorem could be generalized to remove this constraint by constructing a proof which allows traders to conjecture linear strategy functions which differ from trader to trader, then prove that they are all the same in equilibrium, but this is not attempted here."

*The answer.* Yes. Even if every trader may have a rule of its own, in equilibrium all informed traders use the same rule, and all uninformed traders use the same rule.

*What it means for prices and markets.* In this market a few large traders know that their own orders move the price. Some have private news about the value, and some only read the price. Each one hands in a rule that says how much to buy or sell at each price. One could imagine that habits alone make them differ: one trader is bold because the others are careful, the others are careful because that one is bold, and all are right about each other. Then the price would depend on who happens to play which part, and nobody could tell from what the traders know how much news the price contains. The theorem rules this out for straight-line rules. If two such traders do trade differently in a linear equilibrium, then something else must differ between them, such as what they know or how much they fear risk. The model has one round of trading and normal chance. It says nothing about rules that are not straight lines.

*An example with invented figures.* Three traders have news, nobody else reads the price, and no trader minds risk. The value and the error of each trader's news have variance $1$, and the orders that come for other reasons have variance $6$. All amounts are measured from what everybody expected. Then the following is an equilibrium: each trader buys its own news minus $5/3$ times the price. Suppose that the news of the three is $1$, $2$ and $3$, and that others buy $4$. The price is $2$. The three sell $7/3$, $4/3$ and $1/3$, together $4$, which is what the others buy. Given its own news and the orders it faces, no trader would gain in expectation by another amount. The three trade different amounts because their news differs, but their rule is the same. By the theorem no linear equilibrium of this market gives them different rules.

*The exact theorem.* The value $v$, the errors $e_1,\dots,e_N$ and the orders $z$ of noise traders are normal and independent with mean zero. The variances of $v$ and of each $e_n$ are $1/\tau_v$ and $1/\tau_e$, and that of $z$ is $\sigma_z$, with $\tau_v$, $\tau_e$ and $\sigma_z$ all positive. There are $N$ informed traders, who see $i_n=v+e_n$, and $M$ uninformed ones. $N$ and $M$ may be any numbers. Traders have constant absolute risk aversion, $\rho_I\ge 0$ for each informed and $\rho_U\ge 0$ for each uninformed trader, where $0$ means that risk does not matter. At the price $p$ they buy

$$
X_n=\mu_n+\beta_n i_n-\gamma_n p,\qquad Y_m=\nu_m-\delta_m p
$$

where the numbers $\mu_n$, $\beta_n$, $\gamma_n$, $\nu_m$ and $\delta_m$ may differ from trader to trader. The price makes all orders, those of the noise traders included, add up to zero. Let $\Gamma$ be the sum of all $\gamma_n$ and $\delta_m$. It must not be zero, and it must not be zero when any one trader is left out. Kyle calls this a necessary condition for equilibrium, since the price would otherwise be infinite. The rules are an equilibrium if each trader, for every news of its own and every curve of supply that the others leave to it, trades an amount that no other amount beats, with the right beliefs about $v$ given these two things and with its own effect on the price taken into account.

In every such equilibrium

$$
\mu_n=\nu_m=0,\qquad \beta_1=\dots=\beta_N\gt 0,\qquad \gamma_1=\dots=\gamma_N,\qquad \delta_1=\dots=\delta_M,\qquad \Gamma\gt 0
$$

So where there is exactly one linear equilibrium in which like traders act alike, it is the only linear equilibrium.

*What it does not say.* It does not say when an equilibrium exists. It says nothing about rules that are not linear, nor about traders of one group who differ in what they know or in how they bear risk. Kyle's other conjecture on the same page, on noise traders who react to the price, is a different question: see Problem 10.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `Kyle.kyle_conjecture`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kyle-symmetry/Main.lean`. Lean checks the theorem from the conditions of equilibrium as they stand above. One step is outside Lean. Kyle defines equilibrium by expected utility over all possible rules, before the news is known, and shows in Lemma 5.1 that this comes down to the best amount in each case. Kyle's own reduction (Lemma 5.1) is taken from the paper, trader by trader. The beliefs enter as formulas, and `Kyle.projection` checks that they are the right ones for normal chance. `Kyle.example_informed` checks that the rule in the example is an equilibrium. The amounts and the price in the example were computed apart from Lean, in exact fractions.

*Known before.* The model, the theorem on equilibria in which like traders act alike, and the conjecture are the work of Kyle. Later texts that we read keep the restriction: the chapter on this model in a draft of 2009 of Vives, Information and Learning in Markets, states the theorem for symmetric linear equilibria, and Manzano and Vives (*Theoretical Economics* 16, 2021) define equilibrium with the same demand function for all traders of a group.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked for proofs and counterexamples by title, authors and topic on the web and in Zenodo, and at the later work on trading with demand schedules that the searches brought up, much of it only by title or summary. We found no earlier solution. Not opened in full: Brunnermeier, Asset Pricing under Asymmetric Information (2001), the printed book of Vives, and the survey by Rostek and Yoon. OpenAlex, Semantic Scholar and Google Scholar were not used, so the works that cite Kyle's paper have not been gone through one by one.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
