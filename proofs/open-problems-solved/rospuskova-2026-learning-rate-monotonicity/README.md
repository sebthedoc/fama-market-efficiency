# Three people who watch each other learn at least as fast as two

Do larger groups learn faster from each other's choices?

*Who asked.* Olga Rospuskova, Learning Faster by Watching Others, arXiv:[2612.04712](https://arxiv.org/abs/2612.04712)v1, 2026. In Section 5 on page 19 the article says:

"Whether the actual learning rates are monotone remains open. Our simulations suggest that larger groups learn faster, although we do not establish this formally."

There are two states of the world, equally likely at the start. In every period each person in a group gets a new private signal about the state, chooses one of two actions, and wants the action to match the state. Everybody sees all earlier choices of the others, but not their signals. In time everybody finds out the true state. The *learning rate* says how fast: it is the rate at which the chance of still believing in the wrong state shrinks from period to period. A new person brings new signals. But the choices of all others change too, since they now watch one person more, and choices that follow other choices say less. So it is not clear that a larger group learns faster.

*The answer.* A part. We take groups in which everybody sees everybody, signals that are symmetric (evidence for one state is as likely and as strong as evidence for the other) and take finitely many values, and two actions.

- Three people learn at least as fast as two.
- For every $n$, a group of $2n-1$ people learns at least as fast as a group of $n$. So five learn at least as fast as three, and seven at least as fast as four.

Whether each single added person helps, for example the fourth one, stays open.

*What it means for prices and markets.* Traders who watch each other's orders are in the same position: they see what the others do, not what they know. It is well known that such groups waste much of what their members know, because after a while the choices repeat each other. One could fear that this gets worse with size, so that a small circle finds the truth sooner than a large one. For the groups named above the theorem limits this fear: whatever a group loses by imitation, a group of about twice the size is never slower. The model has no prices, and we do not say how large the gain is.

*An example with invented figures.* In every period each person gets one of three signals. If the state is good, the signal is favourable with a chance of $50$ percent, neutral with $30$ and unfavourable with $20$. If the state is bad, it is the other way round. One person alone needs about $33$ periods to make the chance of a wrong belief ten times smaller. For two people it takes, in the long run, between $24$ and $33$ periods, and for three between $20$ and $24$. The bounds come from the theorem below, and they show why three are not slower than two: what two can reach at most is what three reach at least.

*The exact theorem.* Let $f(s)$ be the chance of signal $s$ in the good state and $g(s)$ in the bad state, all positive. The two are not the same, and the signals are symmetric: the logarithm of $\frac{f}{g}$ has in the good state the same distribution as the logarithm of $\frac{g}{f}$ in the bad state. For $0\le\lambda\le1$ let

$$
K(\lambda)=-\log\sum_sf(s)^{1-\lambda}g(s)^{\lambda},\qquad u_n=\max_{0\le\lambda\le1}\frac{nK(\lambda)}{1+(n-1)\lambda}.
$$

Let $e_n(t)$ be the chance, in the good state, that a given person in a group of $n$ holds the bad state for more likely in period $t$, and let $r_n$ be the lower limit of $-\frac{1}{t}\log e_n(t)$. Then for every $n\ge1$

$$
u_{\lceil n/2\rceil}\le r_n\le u_n\lt u_{n+1}.
$$

Hence $r_{2n-1}\ge u_n\ge r_n$, and with $n=2$, $r_3\ge r_2$. If somebody finds both states equally likely, one fixed rule decides, the same for all.

On paper the same holds for symmetric signals with infinitely many values, such as signals with a normal error. Also on paper: $r_4\ge\min(u_3,2r_1)$. So four people learn at least as fast as three whenever $u_3\le2r_1$, and this is the case for normal errors.

*What it does not say.* The question is settled only in part. We do not show that $n+1$ people always learn at least as fast as $n$. The article also asks about networks in which people see only some of the others, and its model allows more than two actions and signals that are not symmetric. These are not covered. The learning rate describes the long run and says nothing about the first periods. As in the article, people think only of the present period when they choose.

*Lean.* The theorems to read are `r_double_minus_one_ge` and `r3_ge_r2` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/rospuskova-2026-learning-rate-monotonicity/Main.lean`, which takes a few minutes. The file defines the signals, the histories, the beliefs and the learning rate. It also has an example with three signal values. Signals with infinitely many values and the bound for four people are on paper only.

*Known before.* The upper bound $r_n\le u_n$ is from Harel, Mossel, Strack and Tamuz (2021), who study how much a group loses because its members see only choices. Liu (2026, arXiv:2612.00118) has the formula for $u_n$ and shows that $r_n=u_n$ when a signal has only two values and is symmetric. So in that case each added person helps. Rospuskova shows that every group learns faster than one person alone. What we add is the lower bound $u_{\lceil n/2\rceil}\le r_n$ for symmetric signals with more values, and what follows from it.

*How we searched.* The question was printed on 2 December 2026. On 26 December 2026 we read the three works named above and two others on the speed of learning in groups, and searched OpenCitations, Zenodo and the web. A second search was made by an AI session that had no part in the solution. We found no earlier answer beyond the results named above. OpenAlex could not be reached, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution followed the proof, held the formal statement against the printed words, and played small groups through from the start to compare them with the definitions in the file. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
