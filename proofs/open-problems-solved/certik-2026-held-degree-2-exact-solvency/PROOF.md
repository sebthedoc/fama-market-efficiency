# Two default swaps per bank and the error 1/9

The question is in Section 13, item 5, of Michal Čertík, arXiv:2611.00855v1, pages 47 and 48: "held degree 2 is open for $1/9\le E\lt1/5$". This text settles $E=\frac{1}{9}$ and nothing else in this range. The Lean file is [Main.lean](Main.lean).

## What is checked, what is cited, what is on paper

- In Lean: every solution of the network below gives a solution of the circuit it was built from.
- Cited: Pure-Circuit with the gates NAND and PURIFY is PPAD-hard (Deligkas, Fearnley, Hollender and Melissourgos, arXiv:2209.15149; Theorem 2.4 in the article).
- Cited: the clearing task lies in PPAD (proof of Theorem 8.2 in the article).
- On paper, at the end of this text: the banks that write the swaps, the creditor, and the running time.

Together they say that the clearing task with two swaps for each bank and the error $\frac{1}{9}$ is PPAD-complete.

## The task

A bank $b$ has a list $N_b$ of at most two reference banks. Let $S_b$ be the sum of their losses. A solution gives each bank a loss $x_b$ between $0$ and $1$ with $|x_b-\max(0,1-S_b)|\le E$, and with $x_b=0$ if $S_b\ge1+E$. We write $b=[u,v]$ for a bank with the references $u$ and $v$.

Let $E=\frac{1}{9}$. We use three consequences:

- (i) if $S_b\le s$, then $x_b\ge\frac{8}{9}-s$,
- (ii) if $S_b\ge s$, then $x_b\le\max\left(\frac{1}{9},\frac{10}{9}-s\right)$,
- (iii) if $S_b\ge\frac{10}{9}$, then $x_b=0$.

A loss of $0$ stands for the value $1$, a loss of at least $\frac{8}{9}$ for the value $0$, and all others for *undecided*.

## NAND

The output must be $1$ if one input is $0$, and $0$ if both inputs are $1$. For the inputs $u,v$ and the output $w$ take

$$
g=[u,v],\quad p=[g,g],\quad q=[g],\quad r=[p,q],\quad s=[r,r],\quad w=[s,s].
$$

*One input is $0$.* Then $S_g\ge\frac{8}{9}$, so $x_g\le\frac{2}{9}$ by (ii). By (i) $x_p\ge\frac{4}{9}$ and $x_q\ge\frac{6}{9}$. So $S_r\ge\frac{10}{9}$ and $x_r=0$. Then $x_s\ge\frac{8}{9}$, $S_w\ge\frac{16}{9}$ and $x_w=0$: the output is $1$.

*Both inputs are $1$.* Then $S_g=0$ and $x_g\ge\frac{8}{9}$. So $x_p=0$ and $x_q\le\frac{2}{9}$. Then $x_r\ge\frac{6}{9}$, $S_s\ge\frac{12}{9}$ and $x_s=0$. So $x_w\ge\frac{8}{9}$: the output is $0$.

## PURIFY

The input $u$ is copied to two outputs $v$ and $w$. If $u$ is decided, both must have its value. If $u$ is undecided, at least one output must be decided. We split at $x_u=\frac{7}{18}$.

*The first output.* Take

$$
a=[u,u],\ b=[a],\ c=[b,b],\ d=[u,b],\ e=[c,d],\ f=[e,e],\ v=[f,f].
$$

- If $x_u=0$: $x_a\ge\frac{8}{9}$, $x_b\le\frac{2}{9}$, $x_c\ge\frac{4}{9}$, $x_d\ge\frac{6}{9}$. So $S_e\ge\frac{10}{9}$, $x_e=0$, $x_f\ge\frac{8}{9}$ and $x_v=0$. The output is $1$.
- If $x_u\ge\frac{7}{18}$: $x_a\le\frac{1}{3}$, $x_b\ge\frac{5}{9}$, so $x_c=0$. Further $S_d\ge\frac{17}{18}$ gives $x_d\le\frac{1}{6}$, so $x_e\ge\frac{13}{18}$, $x_f=0$ and $x_v\ge\frac{8}{9}$. The output is $0$.

*The second output.* Take

$$
a=[u],\ b=[a,a],\ c=[b,b],\ d=[c,c],\ e=[u,b],\ f=[c,e],\ g=[d,f],\ w=[g,g].
$$

- If $x_u\ge\frac{8}{9}$: $x_a\le\frac{2}{9}$, $x_b\ge\frac{4}{9}$, $x_c\le\frac{2}{9}$, $x_d\ge\frac{4}{9}$. Since $S_e\ge\frac{12}{9}$, $x_e=0$, so $x_f\ge\frac{6}{9}$. Then $S_g\ge\frac{10}{9}$, $x_g=0$ and $x_w\ge\frac{8}{9}$. The output is $0$.
- If $x_u\le\frac{7}{18}$: $x_a\ge\frac{1}{2}$, and $S_b\ge1$ gives $x_b\le\frac{1}{9}$. So $x_c\ge\frac{2}{3}$, $x_d=0$ and $x_e\ge\frac{7}{18}$. Then $S_f\ge\frac{19}{18}$ gives $x_f\le\frac{1}{9}$, so $x_g\ge\frac{7}{9}$ and $x_w=0$. The output is $1$.

If $x_u=0$, both outputs are $1$. If $x_u\ge\frac{8}{9}$, both are $0$. For every other $x_u$ the first output is $0$ or the second is $1$, so at least one is decided.

## The whole network

Take one bank for each node of the circuit and $13$ further banks for each gate. PURIFY needs $6+7=13$ of them. NAND needs $5$ and leaves the others without references. Each node is the output of at most one gate, so its bank gets one list of references. No bank holds more than two swaps, and none refers to itself. By the two sections above, every solution of the network with $E=\frac{1}{9}$ gives values that satisfy every gate of the circuit. $\blacksquare$

## On paper only

*Writers and creditor.* Each swap is written by a bank of its own that has the assets $3$ and owes at most $1$. So it always pays in full, also with the error allowed, since $3\gt\frac{10}{9}$. All debts of $1$ are owed to one creditor with the assets $1$. Then the conditions of the article on the full network are the two conditions above.

*Running time.* The network has at most $13$ further banks for each gate and at most two swaps for each bank, and it is written down gate by gate. The values are read off with one comparison for each node.

*Two other versions of the task.* The article also has the versions (D◦) and (S). The same reading of losses applies to them at $E=\frac{1}{9}$, by its Lemmas 2.2(a) and 2.6(c).

*Why not above $\frac{1}{9}$.* Some sums in the gates are exactly $\frac{10}{9}=1+E$, among them $S_g$ for the second output of PURIFY. With a larger error the second output is no longer guaranteed for inputs near the value $0$. This does not show that no other network would do.
