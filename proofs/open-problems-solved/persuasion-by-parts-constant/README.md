# Advisers who cannot work together lose more than a square

How much is lost when several advisers cannot work together?

*Who asked.* Shuyuan Jia, Kangning Wang and Renzhe Xu, Persuasion by Parts, [arXiv 2611.02845](https://arxiv.org/abs/2611.02845), version 1 of 2 November 2026, page 21, Section 5. There $\rho(q)$ is the least that separate advisers can reach when a joint one reaches $q$, and it lies between $q^2/36$ and $q^2$:

"A natural open problem is to close this constant-factor gap: in particular, is $\rho(q) = (1 - o(1)) q^2$ as $q \to 0$, and what is $\lim_{q \uparrow 1} \rho(q)$?"

*The answer.* We answer one of the questions they leave open, the one about small $q$: no. For every $q$ up to $8/9$, $\rho(q)$ is at most $0.99q^2$. How large it is between $q^2/36$ and $0.99q^2$, and its limit for $q$ near $1$, stay open.

*What it means for prices and markets.* A buyer takes over a firm if they expect it to be worth enough. What it is worth is the sum of several parts, and for each part there is one adviser who knows it and wants the deal to go through. Each may choose what to reveal, but they cannot agree on it. An adviser who knew all the parts could mix good and bad cases more cleverly. The authors showed that with two advisers the loss is at most a square: where the joint adviser succeeds with probability $q$, the two succeed with at least $q^2$. The theorem says that three advisers can fall below the square, however small $q$ is. The loss that we show beyond the square is only one percent.

*An example with invented figures.* A firm has three parts. Each of the first two is worth a hair less than one half; in one case of three the shortfall is four and a half times as large as in the other two. The third part is almost always worth nothing and, very rarely, a great deal. The buyer wants an expected worth of at least $1$. One adviser who knows all three parts can bring about the deal with probability $0.889$. Three separate advisers cannot do so with more than $0.782$, whatever each of them reveals, while the square of $0.889$ is $0.790$. The joint adviser lets the deal fail only when both of the first two parts have the larger shortfall and the third is worth nothing, just under one case in nine. The first two advisers do not know of each other when that is so.

*The exact theorem.* Three independent quantities $X_1,X_2,X_3$ take finitely many values each. The receiver acts if the expected value of their sum, given what they are told, is at least $1$. Separate advisers use one rule each, with any signals and with chance of their own. For every $q$ with $0\lt q\le 8/9$ there are such quantities with:

- a joint rule under which the receiver acts with probability at least $q$;
- under any three separate rules the receiver acts with probability at most $0.99q^2$.

*What it does not say.* With two advisers the square stands. The number $0.99$ is not the best one.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `Parts.rho_le`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/persuasion-by-parts-constant/Main.lean`. That the expected sum under separate rules is the sum of the three separate expectations is taken from the paper.

*Known before.* The model, the bounds $q^2/36$ and $q^2$ and the result for two advisers are the work of the authors.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Semantic Scholar and OpenAlex gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
