# Leaving to chance what a buyer reveals can lower the price

Can it pay a buyer to leave to chance what they reveal?

*Who asked.* Daniel Halpern, Gregory Kehne and Jamie Tucker-Foltz, Can Buyers Reveal for a Better Deal?, [arXiv 2106.13882](https://arxiv.org/abs/2106.13882), version 2 of 3 May 2022, Section 6, page 16 (also IJCAI 2022):

"A tantalizing open question, left unaddressed by this as well as prior work, is whether there exist mixed-strategy equilibria in which the buyer(s) obtain strictly higher ex ante utility than in any pure-strategy equilibrium".

They name the case of one buyer and one good in particular.

*The answer.* There are such equilibria, already with one buyer and one good. In our example the buyer gains $1/2$ on average with chance and at most $1/6$ without it.

*What it means for prices and markets.* A buyer may show a seller something true about what they can pay: a budget, a rival offer, a bracket. The seller then names a price. Those who would pay much want to be taken for those who would not. If there are too many of them, this fails: whatever they all show, the seller sees that most who show it can pay, and asks the high price. When each of them lets chance decide between two things to show, they are spread over two groups. In each group they are then few enough that the lower price is as good for the seller. So a price can depend on whether people act alike, and not only on what they know.

*An example with invented figures.* A buyer would pay $1$, $2$ or $3$, with chances $1/3$, $1/6$ and $1/2$. The buyer may say any true thing about this. A buyer of $1$ says "1 or 3". A buyer of $2$ says "2 or 3". A buyer of $3$ says "2 or 3" two times in three and "1 or 3" one time in three. After "2 or 3" the prices $2$ and $3$ earn the seller the same, and the seller asks $2$. After "1 or 3" the prices $1$ and $3$ earn the same, and the seller asks each half of the time. A buyer of $3$ then gains $1$ on average whichever of the two they say, and $0$ with any other true thing. The others gain $0$. Since half of all buyers would pay $3$, a buyer gains $1/2$ on average before knowing their own case.

Without chance, all buyers of $3$ say the same thing. They are half of all buyers, and whoever joins them, the seller earns most by asking $3$. So they gain $0$. Only a buyer of $2$ can gain anything, at most $1$, and that makes $1/6$ on average.

*The exact theorem.* The buyer's value $v$ is $1$, $2$ or $3$ with probabilities $1/3$, $1/6$ and $1/2$. The buyer shows a set of numbers that contains $v$. The seller then names a price that is best given the set, among all prices, and the buyer buys if the price is at most $v$. Beliefs follow the rule of Bayes. After a set that nobody shows, they rest on values in that set. Then:

- there is an equilibrium with chance in which the buyer gains $1/2$ on average;
- in every equilibrium in which the buyer uses no chance the average gain is at most $1/6$, even if the seller does use it;
- there is an equilibrium without any chance in which it is $1/6$.

*What it does not say.* It is one example with three values. It does not say that chance always helps. For values spread evenly from $0$ to $1$, or in any other smooth way, it cannot help by a definite amount, as follows from the work of Ali, Kleiner and Zhang named below.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `BuyerDisclosure.mixed_beats_every_pure`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/buyer-disclosure-mixed/Main.lean`. The rule that a buyer buys at a price equal to their value is part of the model in Lean. The bound $1/6$ does not rest on it; that is shown on paper.

*Known before.* The question and the model with several goods and buyers are the work of the authors. One buyer and one good were studied by Ali, Lewis and Vasserman (*Review of Economic Studies*, 2023), and what a seller's knowledge of the buyers can do to prices by Bergemann, Brooks and Morris (*American Economic Review*, 2015). Ali, Kleiner and Zhang ([arXiv 2411.03608](https://arxiv.org/abs/2411.03608), version 3) show that with smoothly spread values, or with many values of small chance each, equilibria come as near as one likes to every division of the gains that is possible at all. Our example has one value with a large chance, which their theorems leave out.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the arXiv and the IJCAI texts, the four works that Google Scholar lists as citing the paper, and later work on what buyers reveal, and searched the web by title, authors and topic. We found no earlier solution. Not opened: the theses of Halpern and of Tucker-Foltz (both 2025). OpenAlex gave no answers on that day.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
