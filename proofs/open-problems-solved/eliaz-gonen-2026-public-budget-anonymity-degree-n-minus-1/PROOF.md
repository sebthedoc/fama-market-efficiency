# An auction for two bidders with public budgets and degree one

Open problem (3) in Section 9 of Eliaz and Gonen, One Agent Short of Truthful: Near-Optimal Multi-Minded Combinatorial Auctions Beyond VCG, arXiv 2612.35962, version 1. This is a part of an answer, for two bidders. The auction is not a menu mechanism, and Pareto optimality is meant against outcomes in which no bidder is paid. The file `Main.lean` proves the theorem.

## Setting
There are two bidders with public budgets $B_1,B_2\gt0$ and a set $M$ of $m\ge1$ goods. A report $v_i$ gives a value $v_i(S)$ to each bundle $S$, with $v_i(\emptyset)=0$, and it does not fall when goods are added. An auction gives the bundle $x_i$ and the price $p_i\ge0$ to bidder $i$. The utility is $v_i(x_i)-p_i$. We write $j$ for the other bidder.

*Cut values.* $c_i(S)=\min(v_i(S),B_i)$.

*The code.* There are as many reports as real numbers. So for each $i$ one can give every report $v$ with $\min(v(M),B_i)\gt0$ a number $t_i(v)$ of its own, with

$$0\lt t_i(v)\lt\frac{1}{2}\min(v(M),B_1,B_2).$$

Write $e_t$ for the report that wants only all of $M$, at the value $t$: it is $t$ for $M$ and $0$ for every other bundle.

## The auction
1. Among all splits of $M$ into $x_1$ and $x_2$ take those with the largest $c_1(x_1)+c_2(x_2)$, and among these one with the largest $v_1(x_1)+v_2(x_2)$.
2. The price is $p_i=c_j(M)-c_j(x_j)$.
3. *Exception.* If $c_i(M)\gt0$ and the other bidder reports exactly $e_t$ with $t=t_i(v_i)$, then $p_i=c_i(x_i)$.

## Theorem
The auction is individually rational and Pareto optimal (against outcomes with prices between $0$ and the budgets). If a bidder wins all of $M$, then $c_i(M)\ge c_j(M)$. Its degree is exactly $1$.

## Step 1: prices and anonymity
The split in which $j$ gets everything shows $c_i(x_i)+c_j(x_j)\ge c_j(M)$. So in both cases $0\le p_i\le c_i(x_i)$, which is at most the budget and at most the value. If $x_i=M$, the same inequality reads $c_i(M)\ge c_j(M)$.

## Step 2: Pareto optimality
Let the bundles $a_1,a_2$ be disjoint and the prices $q_1,q_2\ge0$, such that both utilities and the revenue are at least as high as in the auction. The sum of the three is $v_1(a_1)+v_2(a_2)$, and in the auction $v_1(x_1)+v_2(x_2)$. If the first is not larger than the second, all three are equal, and nobody is better off. Suppose it is larger.

By rule 1, $c_1(a_1)+c_2(a_2)\lt c_1(x_1)+c_2(x_2)$. (Goods that are not given out can be added to $a_1$; this lowers no sum.) So one bidder $j$ has $c_j(a_j)\lt c_j(x_j)$, and hence $D=v_j(x_j)-v_j(a_j)\gt0$. Cutting makes differences smaller, so

$$c_i(a_i)-c_i(x_i)\lt c_j(x_j)-c_j(a_j)\le D\lt v_i(a_i)-v_i(x_i)$$

for the other bidder $i$. So the cut value of $i$ gains less than the value, which means that $v_i(a_i)\gt B_i$ and $c_i(a_i)=B_i$. Therefore $B_i-c_i(x_i)\lt D$.

The utility of $j$ does not fall, so $q_j\le p_j-D$, and as $q_j\ge0$, $p_j\ge D$. If $p_j$ is the price of rule 2, then

$$p_j=c_i(M)-c_i(x_i)\le B_i-c_i(x_i)\lt D,$$

a contradiction. If $p_j$ is the price of the exception, $i$ has reported $e_t$ with $t\lt\frac{B_i}{2}$, and no bundle has a value above $B_i$ for $i$. This contradicts $v_i(a_i)\gt B_i$. $\blacksquare$

## Step 3: against a bidder who wants everything or nothing
Let $j$ report $e_t$ with $0\lt t\lt\frac{1}{2}\min(B_1,B_2)$, and let $i$ report $w$. If $\min(w(M),B_i)\gt t$, rule 1 gives $i$ a bundle with $w(x_i)=w(M)$, and rule 2 gives the price $t$.

*Proof.* Every split gives $j$ either all of $M$, with the sum $t$, or nothing of value, with the sum $c_i(x_i)$. The largest sum is $c_i(M)\gt t$. Among the splits that reach it, those with the largest value give $w(x_i)=w(M)$. The cut value of $e_t$ is $t$ for $M$ and $0$ for the bundle $j$ gets. $\blacksquare$

## Step 4: no lie is safe
Let $v$ be the true value of $i$ and $w\ne v$ another report. We name a report of $j$ for which $w$ is strictly worse than $v$.

*Let $\min(w(M),B_i)\gt0$.* Take $e_t$ with $t=t_i(w)$. Then $C=\min(w(M),B_i)\gt2t$. By step 3 the lie wins a bundle with the cut reported value $C$, and by the exception it pays $C$. So the lie gives at most $v(M)-C\lt v(M)-2t$. For the truth the exception does not hold, since $t_i(v)\ne t$ or $v(M)=0$. If $\min(v(M),B_i)\gt t$, the truth gives $v(M)-t$ by step 3, which is more. Otherwise $v(M)\le t$, since $t\lt B_i$. Then the lie gives less than $-t$, and the truth at least $0$ by step 1.

*Let $\min(w(M),B_i)=0$.* Then $w$ is zero on every bundle, and $v(M)\gt0$. Take $e_t$ with $t$ positive, smaller than $\frac{1}{2}\min(v(M),B_1,B_2)$ and different from $t_i(v)$. After the lie, $j$ wins all of $M$ and $i$ has the utility $0$. The truth gives $v(M)-t\gt0$.

So without knowledge of the other report no lie is safe, and the degree is at least $1$.

## Step 5: some lie helps
Let $v$ have $0\lt v(M)\le B_i$, and let $j$ report $e_t$ with $t=t_i(v)$. The truth pays $c_i(x_i)=v(M)$ by step 3 and the exception, so its utility is $0$. Let $w$ be twice $v$. It has another number, so there is no exception, and $w(x_i)=w(M)$ means $v(x_i)=v(M)$. By step 3 the lie gives $v(M)-t\gt0$. So the auction is not truthful. For two bidders this says that the degree is below $2$, and with step 4 it is exactly $1$. $\blacksquare$

## Why the limits belong to the claim
*Menu mechanisms.* In a menu mechanism the price of a bundle does not depend on the own report. Rule 3 breaks this.

*Payments to bidders.* Take $B_1=8$, $B_2=9$, and for the two single goods and both together the values $3,5,8$ for bidder $1$ and $10,3,22$ for bidder $2$. The auction gives the second good to bidder $1$ for $0$ and the first to bidder $2$ for $3$. The utilities are $5$ and $7$, and the revenue is $3$. If bidder $2$ got both goods for $9$ and bidder $1$ were paid $5$, the utilities would be $5$ and $13$ and the revenue $4$. So with payments to bidders the outcome would not be Pareto optimal.
