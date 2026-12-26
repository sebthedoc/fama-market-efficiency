# A shortcut for the best use of attention is not always exact

Does the shortcut for the best use of limited attention always give the true answer?

*Who asked.* Takashi Tanaka, Vrushabh Zinage, Valery Ugrinovskii and Mikael Skoglund, Continuous-Time Channel Gain Control for Minimum-Information Kalman-Bucy Filtering, *IEEE Transactions on Automatic Control* 69(10), 2024, pages 7255 to 7262. We read [arXiv 2202.02880](https://arxiv.org/abs/2202.02880), version 1, the only one there. In the list of future work on page 11 it says:

"It remains to find a formal proof of, or a counterexample to disprove, the exactness of the SDP relaxation presented in Theorem 5."

And on page 9: "Currently, it is not known to us whether the convex relaxation is always exact." The journal print was not open to us, and we do not know whether it keeps these words.

*The answer.* The relaxation is not always exact: there is a counterexample with two moving values.

*What it means for prices and markets.* Somebody follows several values that move by chance, for instance the worth of two firms. They choose how closely to watch each value and each mix of them, up to a limit. Watching more closely makes the errors smaller but takes more information, and information has a cost. What is the best way to spread the attention? The exact problem has a condition that makes it slow to solve. The usual shortcut leaves this condition out, and the rest can be solved quickly by standard programs. In all the experiments of the authors the shortcut gave the true answer. We show a case in which it does not: the cost that it names is lower than what any fixed way of watching reaches. So a cost computed in this way is safe as a lower limit, but it need not be reached. In our case the difference is small, about $0.03$ percent. The model has no traders and no prices in it.

*The exact theorem.* The values move by $dx=Ax\thinspace dt+B\thinspace dW$, where $A$ is an $n$ by $n$ matrix that draws them back to zero (Hurwitz: all its eigenvalues have a real part below zero), $B$ is an $n$ by $n$ matrix that can be inverted, and $W$ is steady normal chance. The number $\alpha\gt 0$ is the weight of information and $\gamma\gt 0$ the limit on how closely one can watch. The shortcut of Theorem 5 of the paper is to choose symmetric matrices $X\ge 0$ and $Y\ge 0$ so that

$$
\mathrm{tr}\thinspace X+\alpha\thinspace\mathrm{tr}\thinspace(B^{\mathrm{T}}YB)+2\alpha\thinspace\mathrm{tr}\thinspace A
$$

is least, where $\mathrm{tr}$ is the sum of the numbers on the diagonal, $\mathrm{T}$ turns rows into columns, and three conditions hold:

- $AX+XA^{\mathrm{T}}+BB^{\mathrm{T}}\ge 0$;
- the matrix with the blocks $YA+A^{\mathrm{T}}Y-\gamma I$ and $YB$ in the upper row and $B^{\mathrm{T}}Y$ and $-I$ in the lower row is $\le 0$;
- the matrix with the blocks $X$ and $I$ in the upper row and $I$ and $Y$ in the lower row is $\ge 0$.

The true problem asks besides that this last matrix has rank $n$, which says that $Y$ is the inverse of $X$. The shortcut is exact if one of its best solutions has this rank. It is not always so. Take $n=2$, $\alpha=450/4129$, $\gamma=2$, the matrix $A$ with the rows $(-45,\thinspace 60)$ and $(800/3,\thinspace -450)$, and the matrix $B$ with the rows $(30,\thinspace 0)$ and $(-2455/9,\thinspace 5\sqrt{263}/9)$. Then the least value of the shortcut is

$$
\frac{338520}{4129}=81.98595\ldots
$$

and every pair $X,Y$ that meets the three conditions and the rank condition has a value higher by at least $1/100000$.

*What we computed.* The best value with the rank condition is about $82.0115$, so the true difference is about $0.026$. This was found by a program and is not proved. In a random search of about $7{,}600$ cases with two values, about $22$ showed a difference. For which $A$, $B$, $\alpha$ and $\gamma$ the shortcut is exact is another question, and we do not answer it.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `SdpExactness.counterexample`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/relaxation/Main.lean`. A second theorem in the file, `SdpExactness.relaxation_not_always_exact`, says in one line that the shortcut is not exact for all data. Lean checks the whole statement about the matrices. It does not cover the step from watching to matrices, which is Theorem 5 of the paper: by it, the value with the rank condition is the least cost of any fixed way of watching.

*Known before.* The problem, the shortcut and Theorem 5 are the work of the authors. They show that the shortcut is exact for one value. In their experiments with fifteen values they saw no difference. The proof rests on duality for such programs, which is standard.

*How we searched.* Two searches were made on 26 December 2026. They looked for later versions of the paper and later work of its authors, went through seven works that cite the paper (Semantic Scholar), searched five papers in full text by words, and searched Zenodo, a public list of open problems and the web by title, authors and topic. We found no earlier solution. Not everything was open to us: the journal print, which may say more, the thesis of V. Zinage, of which we saw only the summary, and up to three further citing works, which OpenAlex counts but did not show on that day.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. It also followed the last part of the proof on paper, which gives the size of the difference. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
