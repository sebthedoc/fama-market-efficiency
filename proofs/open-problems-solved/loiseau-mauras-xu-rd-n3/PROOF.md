# Three agents are enough for NP-hardness

Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv 2603.18668, version 1, Section 5.2.

## 0. Model and theorem

Agents 0, 1, 2; signals $s\in[k]^3$; whole positive values $v_i(s)$. Write $u\to u'$ on axis $i$ if $u$ and $u'$ differ at most in coordinate $i$ and $v_i(u)<v_i(u')$. A rule $w:[k]^3\to\{0,1,2\}$ is truthful if $u\to u'$ on axis $i$ and $w(u)=i$ imply $w(u')=i$. Its ratio is $\max_s\max_j v_j(s)/v_{w(s)}(s)$, and $R^*_D$ is the least ratio of a truthful rule. Values need not rise with the signals.

**Theorem.** Let $c\ge 4$ be a whole number. Every formula with $n$ variables and $m$ clauses of three literals each (repeats allowed) is mapped to a table of values with $k=n+4m+1$, such that $R^*_D=1$ if the formula can be satisfied and $R^*_D=c$ if not.

For $c>\beta$ this shows that telling $R^*_D=1$ from $R^*_D>\beta$ is NP-hard.

## 1. The table

Axes are counted modulo 3. Each clause $C$ has literals $l_0,l_1,l_2$, each $+p$ or $-p$ for a variable $p$.

**Patterns.** For $a\in\{0,1,2\}$ and $f\in\{0,1\}$ let $r=f-a$ modulo 3, and let $e=(e_1,\ldots,e_5)$ be

- $(a,a+1,a+2,a+1,a)$ if $r=0$,
- $(a,a+1,a+2,a,a+1)$ if $r=1$,
- $(a,a+1,a+2,a,a+2)$ if $r=2$.

So $e_1=a$, $e_5=f$, neighbours differ, and every axis occurs among $e_1,\ldots,e_4$.

**Marked cells.** Each has a set $A$ of allowed agents.

- For each variable $p$ a cell $V_p$ with $A=\{0,1\}$. Agent 0 stands for "true" and agent 1 for "false".
- For each clause $C$ a cell $T_C$ with $A=\{0,1,2\}$. The agent chosen there names a true literal.
- For each clause $C$ and each $a$, with $f=0$ if $l_a=+p$ and $f=1$ if $l_a=-p$, a wire $P_0=T_C,P_1,\ldots,P_4,P_5=V_p$ with $A(P_j)=\{e_j,e_{j+1}\}$ for $1\le j\le 4$.

**Places.** Let $I_g=\{j:e_j=g\}$. The coordinate of $P_j$ on axis $g$ is that of $T_C$ if no element of $I_g$ is at most $j$, that of $V_p$ if all are, and otherwise a coordinate that only this wire uses. Different names get different numbers on each axis; $k=n+4m+1$ numbers are enough. All cells that are not marked have $A=\{0\}$.

**Edges.** On the wire: $P_0\to P_1$ on $e_1$, $P_2\to P_1$ on $e_2$, $P_2\to P_3$ on $e_3$, $P_4\to P_3$ on $e_4$, $P_4\to P_5$ on $e_5$. So each $T_C$, $P_2$ and $P_4$ is a source, and each $V_p$, $P_1$ and $P_3$ is a sink. There are $N=n+13m$ marked cells, numbered $u=0,\ldots,N-1$.

**Values.** Let $D=N+2$, so that $k<D$. Put $M=D+u$ for a source, $M=2D+u$ for a sink, and $M=3D+1+s_0$ for a cell that is not marked. Let $v_i(s)=c\,M(s)$ if $i\in A(s)$, and $v_i(s)=M(s)$ if not. All values are at most $c(3D+k)$.

So a rule has ratio 1 if it always picks an allowed agent, and ratio $c$ if it does not. On a line of axis $i$ the cells where $i$ is not allowed come first in the order of $v_i$, since $3D+k<4D\le cD$. Then come the marked cells where $i$ is allowed, sources before sinks, and last the other cells where $i$ is allowed (only for $i=0$).

## 2. Cells on a common line

**Lemma L.** Let two different marked cells agree on two axes, so that they lie on a line of the third axis $i$. Then either they are neighbours $P_{j-1},P_j$ on one wire with $i=e_j$, or they are the cells $P_4$ of two wires that enter the same $V_p$ with the same $f$, and $i=f$. No two marked cells have the same place.

*Proof.* Within one wire, $P_j$ and $P_l$ with $j<l$ agree on axis $g$ exactly if no $e_q=g$ with $j<q\le l$. If they agree on two axes, all $e_q$ between them are the third axis; since neighbours in $e$ differ, there is only one. This also covers $T_C$ and $V_p$ with any wire that they belong to. Now let the cells share no wire. A coordinate that only one wire uses is not shared, so both cells need two coordinates that come from a $T$ or a $V$. Only $T$, $V$, $P_1$, $P_4$ and, for $r=2$, $P_2$ have two such coordinates. For $r=2$, $P_2$ has one from $T_C$ and one from $V_p$ on fixed axes, and only cells of its own wire share both. Two cells $P_1$ of the same clause belong to different $a$, and each has the coordinates of $T_C$ on the two axes other than its $a$; so they share only one. Two cells $P_4$ that enter the same $V_p$ have its coordinates on the two axes other than $f$. If their $f$ differ they share one; if not, this is the second case of the lemma. $\square$

## 3. A rule with ratio below $c$ gives a solution

Such a rule picks an allowed agent everywhere. Call $p$ true if $w(V_p)=0$. Take a clause $C$, let $a=w(T_C)$, and follow the wire of $(C,a)$.

- $P_0\to P_1$ on $e_1=a$, so $w(P_1)=e_1$, and hence not $e_2$.
- $P_2\to P_1$ on $e_2$, so $w(P_2)\ne e_2$, and hence $w(P_2)=e_3$.
- $P_2\to P_3$ on $e_3$, so $w(P_3)=e_3$, and hence not $e_4$.
- $P_4\to P_3$ on $e_4$, so $w(P_4)\ne e_4$, and hence $w(P_4)=e_5=f$.
- $P_4\to V_p$ on $f$, so $w(V_p)=f$.

If $l_a=+p$ then $f=0$ and $p$ is true. If $l_a=-p$ then $f=1$ and $p$ is false. In both cases $l_a$ is true.

## 4. A solution gives a rule with ratio 1

Take a solution, and for each clause an $a(C)$ whose literal is true. Put $w(V_p)=0$ if $p$ is true and $1$ if not, $w(T_C)=a(C)$, and $w=0$ on all cells that are not marked. On the wire of $(C,a)$ let $L$ mean that $l_a$ is true, and put

| | $L$ | not $L$ |
|---|---|---|
| $P_1$ | $e_1$ | $e_2$ |
| $P_2$ | $e_3$ | $e_2$ |
| $P_3$ | $e_3$ | $e_4$ |
| $P_4$ | $e_5$ | $e_4$ |

All these agents are allowed, so the ratio is 1. For truthfulness look at a line of axis $i$. Where $i$ is not allowed it is not chosen, and these cells come first. The cells that are not marked and allow $i=0$ come last, and there 0 is chosen. By Lemma L the marked cells between them are one cell, two neighbours on a wire, or cells $P_4$ with their common $V_p$.

- $P_0\to P_1$ on $e_1$: if $a(C)=a$ then $L$ holds and $w(P_1)=e_1$.
- $P_2\to P_1$ on $e_2$ and $P_4\to P_3$ on $e_4$: the agent is chosen in both cells exactly if $L$ fails.
- $P_2\to P_3$ on $e_3$: the agent is chosen in both cells exactly if $L$ holds.
- $P_4\to V_p$ on $f$: $L$ holds exactly if $w(V_p)=f$, so $f$ is chosen in both cells or in none. All $P_4$ on this line have the same $L$.

So the rule is truthful. $\square$

## 5. The end

If the formula has no solution, then by part 3 every truthful rule has ratio at least $c$, and the rule that always picks agent 0 is truthful and has ratio $c$.

*Polynomial time.* The table has $3k^3$ entries of $O(\log(c(n+m)))$ digits. Each entry is found by going through the $n+13m$ marked cells and comparing places given by formulas. This part is on paper; the rest is in Lean (`main_gap_theorem`, with `soundness` for part 3, `completeness` for part 4, `lemmaL_src_snk`, `lemmaL_src_src`, `lemmaL_snk_snk` and `cellPos_inj` for Lemma L, and `mkInstance_le` for the size of the entries).
