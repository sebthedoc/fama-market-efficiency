# Three debt transfer games without a pure equilibrium

Questions of Kanellopoulos, Kyropoulou and Zhou, Debt Transfers in Financial Networks: Complexity and Equilibria, AAMAS 2023, page 267. The file `Main.lean` proves every statement here.

## Setting
Bank $i$ has the external assets $e_i\ge0$ and owes $l_{ij}\ge0$ to bank $j$; $L_i=\sum_jl_{ij}$. Its total assets are $a_i=e_i$ plus the payments it receives. If $a_i\ge L_i$, it pays all its debts. Otherwise it is in default and pays $\alpha a_i$, divided in proportion to its debts. Among all payments that fit this, the largest are meant. The equity is $\max(0,a_i-L_i)$.

If $l_{ji}=l_{ik}\gt0$ for three different banks, bank $i$ may hand its claim on $j$ over to $k$: both debts go, and $j$ owes $k$ that much more.

*The plan* is that of the authors for $0\lt\alpha\lt1$. In each network below only two claims can be handed over, and they belong to two different banks. So there are four cases. It is enough to show that in each case one of the two banks gains strictly by changing its mind.

*No conflicts.* In each network the two claims use four different debts, and handing one over neither blocks the other nor creates a new claim that can be handed over. This is checked by comparing the amounts of the debts. So the order plays no part.

## 1. Equity, any $\alpha$ with $0\le\alpha\lt1$: seven banks
Take $K=\frac{2}{1-\alpha}$, so $K(1-\alpha)\gt1$ and $K\ge2$.

*External assets.* J, X and Y have $0$, A and B have $2$, P and Q have $K$.

*Debts.* J owes $2$ to A and $2$ to B. A owes $2$ to X, and B owes $2$ to Y. X owes $1$ to P and $1$ to Q, and so does Y. P owes $K+1$ to A, and Q owes $K+2$ to B.

A can hand its claim on J over to X, and B its claim on J over to Y.

*Payments.* J has nothing and pays nothing. A bank A or B that keeps its claim has $2$ of its own and pays its debt of $2$ in full. If it hands the claim over, it owes nothing, and X or Y gets nothing. X pays $1$ to P and $1$ to Q if A keeps its claim, and nothing otherwise; Y in the same way for B. So if $r$ of the two banks keep their claims, P and Q have the assets $K+r$ each.

- P owes $K+1$. It pays in full if $r\ge1$, and $\alpha K$ if $r=0$.
- Q owes $K+2$. It pays in full if $r=2$, $\alpha(K+1)$ if $r=1$ and $\alpha K$ if $r=0$.

All payments follow one after the other, so there is only one solution.

| A | B | equity of A | equity of B |
|---|---|---|---|
| keeps | keeps | $K+1$ | $K+2$ |
| hands over | keeps | $K+3$ | $\alpha(K+1)$ |
| hands over | hands over | $2+\alpha K$ | $2+\alpha K$ |
| keeps | hands over | $K+1$ | $2+\alpha(K+1)$ |

- Both keep: A gains by handing over, since $K+3\gt K+1$.
- A has handed over and B keeps: B gains by handing over, since $2+\alpha K\gt\alpha K+\alpha$.
- Both have handed over: A gains by keeping, since $K+1-2-\alpha K=K(1-\alpha)-1\gt0$.
- A keeps and B has handed over: B gains by keeping, since $K+2-2-\alpha(K+1)=K(1-\alpha)-\alpha\gt0$.

So no case is stable.

## 2. Total assets, $\alpha=0$: eight banks
*External assets.* J has $4$, P and Q have $2$, all others $0$.

*Debts.* J owes $2$ to A and $2$ to B. A owes $2$ to X and $10$ to a sink S. B owes $2$ to Y and $10$ to S. X owes $1$ to P and $1$ to Q, and so does Y. P owes $3$ to A, and Q owes $4$ to B. S owes nothing.

A can hand its claim on J over to X, and B its claim on J over to Y.

*Payments.* J always pays in full. A gets at most $2+3$ and B at most $2+4$, and each owes at least $10$. So both are always in default and pay nothing. X gets $2$ from J if A has handed over its claim, and nothing otherwise; Y in the same way for B. If $r$ of the two have handed over, P and Q have $2+r$. So P pays its $3$ if $r\ge1$, and Q pays its $4$ if $r=2$. Otherwise they are in default and pay nothing.

| A | B | assets of A | assets of B |
|---|---|---|---|
| keeps | keeps | $2$ | $2$ |
| hands over | keeps | $3$ | $2$ |
| hands over | hands over | $3$ | $4$ |
| keeps | hands over | $5$ | $0$ |

From the first case A hands over ($3\gt2$). From the second B hands over ($4\gt2$). From the third A keeps ($5\gt3$). From the fourth B keeps ($2\gt0$). No case is stable.

## 3. Total assets, $\alpha=1$: five banks
The banks are $0$ to $4$. Bank $0$ has the external assets $3$ and the others $0$.

*Debts.* Bank $0$ owes $2$ to bank $1$ and $4$ to bank $2$. Bank $1$ owes $5$ to bank $0$ and $1$ to bank $4$. Bank $3$ owes $5$ to bank $1$. Bank $4$ owes $4$ to bank $0$ and $2$ to bank $1$.

Bank $0$ can hand its claim on bank $4$ over to bank $2$: bank $4$ owes $4$ to it, and it owes $4$ to bank $2$. Bank $1$ can hand its claim on bank $3$ over to bank $0$: bank $3$ owes $5$ to it, and it owes $5$ to bank $0$. Bank $3$ has nothing and pays nothing.

*Payments.* Let $a_0,a_1,a_4$ be the assets. Banks that are in default pay all they have, in proportion to their debts.

*Both keep.* Bank $0$ owes $6$, bank $1$ owes $6$ and bank $4$ owes $6$. The equations are $a_0=3+\frac{5}{6}a_1+\frac{4}{6}a_4$, $a_1=\frac{2}{6}a_0+\frac{2}{6}a_4$ and $a_4=\frac{1}{6}a_1$. The solution is $a_0=\frac{9}{2}$, $a_1=\frac{27}{17}$, $a_4=\frac{9}{34}$, all below $6$.

*Bank $0$ hands over.* Bank $0$ owes $2$ to bank $1$ only, and bank $4$ owes $2$ to bank $1$ and $4$ to bank $2$. Bank $0$ has at least $3$ and pays $2$. So $a_1=2+\frac{2}{6}a_4$, $a_4=\frac{1}{6}a_1$ and $a_0=3+\frac{5}{6}a_1$. The solution is $a_1=\frac{36}{17}$, $a_4=\frac{6}{17}$, $a_0=\frac{81}{17}$.

*Both hand over.* Bank $1$ owes $1$ to bank $4$ only. Bank $0$ gets nothing, so $a_0=3$, and it pays $2$. So $a_1\ge2$, bank $1$ pays $1$, $a_4=1$ and $a_1=2+\frac{2}{6}=\frac{7}{3}$.

*Only bank $1$ hands over.* Bank $0$ owes $6$, and bank $4$ owes $4$ to bank $0$ and $2$ to bank $1$. Bank $0$ has at least $3$, so bank $1$ gets at least $1$ and pays its $1$. So $a_4=1$, $a_0=3+\frac{4}{6}=\frac{11}{3}$ and $a_1=\frac{2}{6}\cdot\frac{11}{3}+\frac{2}{6}=\frac{14}{9}$.

| bank $0$ | bank $1$ | assets of bank $0$ | assets of bank $1$ |
|---|---|---|---|
| keeps | keeps | $\frac{9}{2}$ | $\frac{27}{17}$ |
| hands over | keeps | $\frac{81}{17}$ | $\frac{36}{17}$ |
| hands over | hands over | $3$ | $\frac{7}{3}$ |
| keeps | hands over | $\frac{11}{3}$ | $\frac{14}{9}$ |

From the first case bank $0$ hands over ($\frac{81}{17}\gt\frac{9}{2}$, as $162\gt153$). From the second bank $1$ hands over ($\frac{7}{3}\gt\frac{36}{17}$, as $119\gt108$). From the third bank $0$ keeps ($\frac{11}{3}\gt3$). From the fourth bank $1$ keeps ($\frac{27}{17}\gt\frac{14}{9}$, as $243\gt238$). No case is stable. $\blacksquare$

## Example
In the first network let $\alpha=\frac{1}{2}$, so $K=4$. The equities of A and B are $5$ and $6$ if both keep, $7$ and $2.5$ if A hands over, $4$ and $4$ if both do, and $5$ and $4.5$ if only B does.
