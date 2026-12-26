# Two degrees of openness can keep opinions moving for ever

Are two degrees of open-mindedness enough to keep opinions moving for ever?

*Who asked.* Anton V. Proskurnikov and Iryna Zabarianska, Cycles of Arbitrary Period in Multidimensional Heterogeneous Hegselmann-Krause Dynamics, [arXiv 2611.21656](https://arxiv.org/abs/2611.21656), version 1 of 30 October 2026, page 12, Section 6.3, item 4:

"How many distinct confidence radii are necessary for nonconstant periodic trajectories in the scalar heterogeneous HK model?"

And two sentences later: "It remains open whether two distinct positive confidence radii suffice for periodic behavior in the scalar model, regardless of the number of agents."

In this model everybody has an opinion, a number on a line. In each round all move at the same time to the average of the opinions that are no further from their own than their confidence radius.

*The answer.* Yes. We give $14$ people with the radii $1/8$ and $9/17$ whose opinions return to where they were after $51$ rounds, and not before. With one common radius opinions always settle, as the paper says. So the least number of different radii is two.

*What it means for prices and markets.* Forecasts of traders or analysts often move toward those of others, but only of others who are not too far off. If all are equally open, such a crowd always comes to rest. The theorem shows that two kinds of people are enough to change this: some who listen only to near views and some who listen widely. Then opinions can go round for ever, although nobody learns anything new, nobody errs at random and all follow the same simple rule. Movement in views, or in prices that follow them, need not mean news.

*An example with invented figures.* This is the example of the theorem. Three people stay at $0$ and one stays at $1$, all four with radius $1/8$. Seven more people with this radius start at about $0.589$. Three people have the radius $9/17$, about $0.529$: one starts at about $0.442$ and two at about $0.613$. The wide listeners hear one or both of the ends and pull the seven to and fro. After $51$ rounds everybody is back at the start. The exact starting points are fractions with a denominator of $143$ digits; they are in the Lean file.

*The exact theorem.* For person $i$ with opinion $x_i(t)$ and radius $\rho_i$ let $N_i(t)$ be the set of all $j$, $i$ among them, with $|x_j(t)-x_i(t)|\le\rho_i$, and let $x_i(t+1)$ be the average of $x_j(t)$ over $N_i(t)$. There are $14$ starting points and radii, each of them $1/8$ or $9/17$ and both in use, such that $x_i(t+51)=x_i(t)$ for all $i$ and $t$, and the $51$ states in between are all different. No distance is ever equal to a radius, so it makes no difference whether the model is written with $\le$ or $\lt$.

*What it does not say.* We do not claim that $14$ is the least number of people.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `HKTwoRadii.two_radii_periodic_orbit`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/hk-two-radii/Main.lean`. The file counts in whole numbers over one common denominator. That opinions settle with one common radius is known and is not in the file.

*Known before.* The first example on a line that never settles is due to Etesami and Touri ([arXiv 2610.20783](https://arxiv.org/abs/2610.20783), October 2026): six people, three radii, ten rounds. That two radii are enough if opinions have several dimensions is the work of Proskurnikov and Zabarianska.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both papers of 2026 on arXiv, at later papers of the authors, at works of 2025 and 2026 on the model, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. OpenAlex and Semantic Scholar gave no answers on that day.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
