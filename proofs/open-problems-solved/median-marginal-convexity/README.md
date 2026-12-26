# Following the majority of the neighbours

When people follow the majority around them, does each further point of early support bring more than the last?

*Who asked.* Gideon Amir, Rangel Baldasso and Nissan Beilin, Majority dynamics and the median process: connections, convergence and some new conjectures, [arXiv 1911.08613](https://arxiv.org/abs/1911.08613), version 2 of 2 January 2023, page 13, Conjecture 3.8 (*Stochastic Processes and their Applications*, 2023):

"The function $p\mapsto P[\xi_t^p(x)=1]$ is a convex function when $p$ is restricted to the interval $[0,1/2]$."

People sit in a network and each holds one of two opinions, $0$ or $1$. At the start each holds $1$ with chance $p$, independently. Then each of them now and then looks at the neighbours and takes over the opinion of the majority. On a tie they keep their own. The conjecture is about the chance that a given person $x$ holds opinion $1$ at time $t$. Convex means that each further point of early support adds at least as much to this chance as the point before.

*The answer.* The conjecture is false. In one network of $488$ people the chance is not convex on $[0,1/2]$ at any late enough time.

*What it means for prices and markets.* Views about a share spread in part because people follow those around them. One would expect a minority view to gain speed as it nears one half: little happens at first, and then each new believer counts for more. The theorem says that this is not a law of following the majority. It depends on who is connected with whom. Where large closed groups hang on one well-connected person, the gain from more early support can slow down before one half is reached. So from the share of early believers alone one cannot tell how fast a view will win ground, even when everybody follows the same plain rule.

*An example with invented figures.* This is the network of the proof. Four people all know each other. One of them, $x$, also knows one member in each of four closed groups of $121$ people, and inside a group everybody knows everybody. Let time run on for long. If $47$ percent hold the view at the start, $x$ ends up with it with chance about $0.2970$. With $48.5$ percent it is about $0.3996$, and with $50$ percent it is $0.5$. So the first step of $1.5$ points adds about $0.1026$ and the second only about $0.1004$. A convex function would have to add at least as much in the second step.

*The exact theorem.* It is not true that for every finite network, every vertex $x$ and every time $t\ge 0$ the function $p\mapsto P[\xi_t^p(x)=1]$ is convex on $[0,1/2]$. Each vertex has a clock that rings at random at rate one, independently of the others, and when it rings the vertex takes over the majority opinion of its neighbours, keeping its own on a tie.

The proof shows more. In the network above, with $F_t(p)$ for the chance, $F_t(0.485)$ is larger than the mean of $F_t(0.47)$ and $F_t(0.5)$ for all large $t$. No particular time is named.

*What it does not say.* It is one network. Networks in which all vertices look alike, and the rule that a tie is settled by a coin, are not treated. Conjecture 3.7 of the paper, about the density of the median opinion, fails as well: on a finite network this density is the derivative of $F_t$, and $F_t$ is a polynomial. That step is on paper and not in Lean. Conjectures 3.1 and 3.2 are not touched.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `not_conjecture38`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/median-marginal-convexity/Main.lean`. The run takes some minutes, since Lean goes through tables of whole numbers for the $1008$ states of the process. The figures of the example were computed apart from Lean, by two separate programs.

*Known before.* The process, its link to the median and the conjectures are the work of the authors. Their paper has an example by Florian Lehner which shows that a more general statement, for all monotone voting rules, is false. Alper Ferudun gave counterexamples to Conjecture 3.1, on change over time, in a manuscript of October 2026; we know it by its summary.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the works that OpenCitations lists as citing it, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The printed article in the journal was not opened. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
