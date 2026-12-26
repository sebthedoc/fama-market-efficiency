# The smallest number of errors in a crowd that follows itself

How many people must be wrong when everybody follows the others?

*Who asked.* Yuval Peres, Miklós Z. Rácz, Allan Sly and Izabella Stuhl, How fragile are information cascades?, *Annals of Applied Probability* 30(6), 2020, pages 2796 to 2814, Section 3, page 2811. The same words stand in [arXiv 1711.04024](https://arxiv.org/abs/1711.04024), version 2, page 16:

"Theorem 1.1 implies that $NE_t\le(1+o(1))\kappa_{\ast}\log t$. We conjecture that $NE_t=(1+o(1))c\log t$ for some constant $c$ such that $0\lt c\lt\kappa_{\ast}$."

($NE_t$ is the least expected number of errors among the first $t$ people. The star stands above in the print.)

*The answer.* Yes, and $c$ is the chance that one signal is wrong, divided by a number that says how fast signals add up to certainty. The formula is below.

*What it means for prices and markets.* People who decide one after another, and see what the others did, soon stop using what they know themselves. If the start was unlucky, everybody after it can be wrong for good. A crowd of buyers can go on like this although nearly each of them has seen something that speaks against it. The cure is known: some must act on their own knowledge even when the crowd says otherwise. This costs errors too, because one person alone is often wrong. The theorem says how low the total can be brought: it grows with the logarithm of the number of people, at a rate that is now known. The better the single signals, the lower the rate. The model has no price in it. In a market the price moves with the orders, and that changes what a crowd tells.

*An example with invented figures.* Each person has a signal that is right three times in four. A thousand people choose one after another. If each acts on the own signal only, $250$ are wrong on average. If all are left to follow the crowd as reason tells them, about $100$ are wrong on average: one time in ten the crowd settles on the wrong side and stays there. If the first $27$ must act on their own signal and the others are free, about $8.1$ are wrong on average, and no other number of people at the start does better. With ten thousand people the best number is $41$, and about $11.8$ are wrong. So nine thousand more people cost fewer than four more errors. Here $c=1.738$, and in the long run ten times as many people cost $c\log 10$, about $4.0$ more errors.

*The exact theorem.* One of two states is true, each with chance one half. Person $t$ sees a signal that is right with probability $a/(a+b)$, where $a\gt b\gt 0$, independently of the others given the state. With probability $p_t$ the person is a revealer and chooses what the signal says. Otherwise the person chooses the state that is more likely given all earlier choices and the own signal, and follows the signal if both are equally likely. Everybody knows the numbers $p_t$, but not who was a revealer. Let $NE_t$ be the infimum, over all $p_1,\dots,p_t$ from $0$ to $1$, of the expected number of wrong choices among the first $t$ people. Then

$$
\lim_{t\to\infty}\frac{NE_t}{\log t}=c,\qquad c=\frac{b/(a+b)}{\log\frac{a+b}{2\sqrt{ab}}},\qquad 0\lt c\lt\kappa_{\ast}
$$

The number $\kappa_{\ast}$ is the one of the paper, formula (1.1): with $y=(a/b-1)/\log(a/b)$ it is $1/(1+y\log y-y)$. Logarithms are natural. The limit $c$ is reached by the plan in which the first $k$ people are revealers and nobody after them, where $k$ is the least whole number not below $\log t$ divided by $\log\frac{a+b}{2\sqrt{ab}}$.

*What it does not say.* The authors also ask what the best revealing probabilities are. The plan above is best up to terms that are small beside $\log t$. The exact best plan for each $t$ is not found: in the example the formula gives $49$ people instead of $27$, and $12.3$ errors instead of $8.1$. The plan needs to know $t$. Whether one plan does as well for all $t$ at once is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `CascadeErrors.expected_errors`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cascade-errors/Main.lean`. Lean checks the limit, both bounds on $c$, and that the plan reaches the limit, from the definitions above. The figures of the example are not in Lean: they were computed in exact fractions, and the best number of people at the start was found by trying.

*Known before.* The model, the best possible rate of error for one person far down the line, and the bound $NE_t\le(1+o(1))\kappa_{\ast}\log t$ are the work of the authors. Sgroi (2002) studied a group at the start that must act on its own signals. Huleihel and Shayevitz (2020, [arXiv 2006.04117](https://arxiv.org/abs/2006.04117)) treat the same model with wrong beliefs about $p_t$, and Brandl, Huang and Jain (2026, [arXiv 2602.08812](https://arxiv.org/abs/2602.08812)) the expected number of mistakes with a planner and signals of unbounded strength. The upper bound in our proof rests on an old measure of how well two chances can be told apart (Chernoff, 1952; Bhattacharyya).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They went through the works that cite the paper, as far as Semantic Scholar, OpenCitations and Crossref list them ($18$), later work of the authors, Zenodo, and the web by title, authors and topic. We found no earlier solution. Google Scholar counts $34$ citing works. The others could not be listed, because Google Scholar was not used for the list and OpenAlex gave none on that day. Four of the $18$ were seen by abstract or title only.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
