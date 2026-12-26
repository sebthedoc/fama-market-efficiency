# How many prices can be best for a seller of data

Question of Ray Chaudhury, Garg, Sharma and Song, Equilibrium Pricing in Oligopolistic Data Markets, arXiv 2608.14018, version 1, Section 5.1, page 13. The file `EveryEquilibrium.lean` proves the three theorems.

## Setting
There are $n$ buyers and several sellers. Buyer $i$ has the budget $b_i$ and values the whole data set of seller $j$ at $\tau_{i,j}$. Seller $j$ has a list of prices $p_{j,1}\lt p_{j,2}\lt\dots$ and offers the share $\ell_{j,k}\ge0$ of the data set at the price $p_{j,k}$. The shares of a seller sum to $1$. A buyer takes the pieces in the order of value per euro, $\tau_{i,j}/p_{j,k}$, until the money is gone.

Let $\gamma_{i,j,k}$ be the money buyer $i$ has left when they come to price $k$ of seller $j$: the budget less the cost of all pieces of other sellers with more value per euro, or zero if this is negative. If seller $j$ offers everything at price $k$, the revenue is

$$r_j(k)=\sum_i\min(p_{j,k},\gamma_{i,j,k}).$$

$B_j$ is the set of all $k$ where $r_j(k)$ is largest. An equilibrium of Lemma 2 is a choice of shares with $\sum_k\ell_{j,k}r_j(k)=\max_kr_j(k)$ for every seller $j$. Since a mean equals the maximum only if no weight lies elsewhere, every price in use belongs to $B_j$.

## Theorem 1. A bound under a condition
*Let seller $j$ be such that $p_{j,k}\le\gamma_{i,j,k}$ for all $i$ and $k$ with $\gamma_{i,j,k}\gt0$, and let $r_j(k)\gt0$ for some $k$. Then $|B_j|\le n$.*

Let $N(k)$ be the number of buyers with $\gamma_{i,j,k}\gt0$. Each of them pays the full price and the others pay nothing, so $r_j(k)=N(k)p_{j,k}$. On $B_j$ this is the same positive number, so $N(k)$ is one of $1,\dots,n$. If $N(k)=N(k')$ for two elements of $B_j$, then $p_{j,k}=p_{j,k'}$ and $k=k'$. So there are at most $n$ of them. $\blacksquare$

The second assumption is needed: if nobody has money left at any price, all prices earn zero and $B_j$ is the whole list.

## Theorem 2. The bound is reached
*For every $n\ge1$ there are a market with $n$ buyers and two sellers and an equilibrium of Lemma 2 in which the condition of Theorem 1 holds for seller 1 and $|B_1|=n$, and seller 1 uses all $n$ prices.*

Number buyers and prices of seller 1 from $0$ to $n-1$. Every budget is $2$. Seller 2 has the single price $2$, and $\tau_{i,2}=2$. Seller 1 has the prices $p_k=\frac{1}{n-k}$, and $\tau_{i,1}=\frac{1}{n-i-1/2}$. The value per euro is $1$ at seller 2 and $\frac{n-k}{n-i-1/2}$ at seller 1. The latter is more than $1$ exactly if $k\lt i+\frac{1}{2}$, that is $k\le i$, and never equal to $1$.

So buyer $i$ comes to seller 1 with all their money if $k\le i$, and otherwise spends it all at seller 2 first. For each $k$ there are $n-k$ buyers with the money $2$, which is more than $p_k\le1$, and the others have nothing. The condition holds, and $r_1(k)=(n-k)\cdot\frac{1}{n-k}=1$ for every $k$. So $B_1$ is the whole list. Let seller 1 give each price the share $\frac{1}{n}$. Seller 2 has only one price. This is an equilibrium of Lemma 2. $\blacksquare$

## Theorem 3. Markets where every equilibrium of Lemma 2 uses every price
*For every $K\ge2$ there is a market with two buyers, two sellers and $K$ prices on each list that has an equilibrium of Lemma 2, and in every one of them both sellers use all $K$ prices. So $|B_1|=|B_2|=K$.*

*The market.* The budgets are $5$ and $\frac{3}{2}$. Both sellers have the prices

$$p_k=1+\frac{k}{2K},\qquad k=0,\dots,K-1,$$

all in $[1,\frac{3}{2})$ and so below both budgets. Both buyers have the values $\tau_{i,1}=1+\frac{1}{4K}$ and $\tau_{i,2}=1$.

*The order.* Compare price $k$ of seller 1 with price $q$ of seller 2. If $q\ge k$, seller 1 has more value per euro, since the price is not higher and the value is. If $q\lt k$, then

$$\frac{p_k}{p_q}=1+\frac{k-q}{2Kp_q}\gt1+\frac{1}{3K}\gt1+\frac{1}{4K},$$

so seller 2 has more. There are no ties. The lower price comes first, and at equal prices seller 1.

*The revenues.* Let $x_k$ and $y_k$ be the shares of sellers 1 and 2. What a buyer spends at the other seller before price $k$ is

$$A_k=\sum_{q\lt k}p_qy_q\quad\text{for seller 1},\qquad D_k=\sum_{q\le k}p_qx_q\quad\text{for seller 2}.$$

Both are less than $\frac{3}{2}$, so the first buyer has more than $\frac{7}{2}$ left and pays the full price. The second has $\frac{3}{2}-A_k$ or $\frac{3}{2}-D_k$ left. So

$$r_1(k)=p_k+\min\left(p_k,\frac{3}{2}-A_k\right),\qquad r_2(k)=p_k+\min\left(p_k,\frac{3}{2}-D_k\right).\qquad(1)$$

*Every equilibrium uses every price.* Take any equilibrium of Lemma 2.

1. *If $x_{k+1}=0$, then $y_k=0$.* Here $D_{k+1}=D_k$, so by (1) $r_2(k+1)\gt r_2(k)$. Price $k$ is not best for seller 2 and is not used.
2. *If $y_k=0$ and $k\lt K-1$, then $x_k=0$.* Here $A_{k+1}=A_k$, so $r_1(k+1)\gt r_1(k)$, and price $k$ is not used by seller 1.
3. *If $x_{k+1}=0$, then $x_k=0$.* This is 1 and 2 together. So if $x_{K-1}$ were zero, all $x_k$ would be zero, but they sum to $1$. Hence $x_{K-1}\gt0$.
4. *$y_{K-1}\gt0$.* Otherwise $A_{K-1}=\sum_qp_qy_q\ge1$, and $r_1(K-1)\le p_{K-1}+\frac{1}{2}\lt2$. But $r_1(0)=1+1=2$, since $A_0=0$. So price $K-1$ would not be best for seller 1, against 3.
5. *$x_0\gt0$.* Otherwise $D_0=0$ and $r_2(0)=2$, while $D_{K-1}=\sum_qp_qx_q\ge1$ gives $r_2(K-1)\le p_{K-1}+\frac{1}{2}\lt2$. So price $K-1$ would not be best for seller 2, against 4.
6. By 5 and 3, all $x_k$ are positive. By 2, $y_k\gt0$ for all $k\lt K-1$, and by 4 also for $k=K-1$.

Every price in use is best, so $B_1$ and $B_2$ are the whole lists. The first buyer's payment $p_k$ rises with $k$ while $r_j(k)$ is constant, so the second buyer's payment falls strictly.

*There is an equilibrium.* Let

$$x_k=\frac{1}{2K+k}\ (1\le k\le K-1),\qquad y_0=\frac{1}{2}+\frac{1}{2K},\qquad y_k=\frac{1}{2K+k}\ (1\le k\le K-2),$$

and let $x_0$ and $y_{K-1}$ be what is left to $1$. Since $p_k=\frac{2K+k}{2K}$, each share $\frac{1}{2K+k}$ costs $\frac{1}{2K}$. We have $x_0\ge1-\frac{K-1}{2K+1}\gt\frac{1}{2}$ and $y_{K-1}\ge\frac{1}{2}-\frac{1}{2K}-\frac{K-2}{2K+1}\ge\frac{1}{2K}\gt0$. So all shares are positive.

For seller 1, $A_0=0$ and $r_1(0)=2$. For $k\ge1$, $A_k=y_0+\frac{k-1}{2K}=\frac{1}{2}+\frac{k}{2K}$, so the second buyer has $1-\frac{k}{2K}$ left. This is less than $p_k$, and $r_1(k)=1+\frac{k}{2K}+1-\frac{k}{2K}=2$.

For seller 2, $D_k=x_0+\frac{k}{2K}$, so the second buyer has $\frac{3}{2}-x_0-\frac{k}{2K}$ left. This is positive, and it is less than $1\le p_k$ because $x_0\gt\frac{1}{2}$. So $r_2(k)=\frac{5}{2}-x_0$ for every $k$.

Both revenues are the same at every price, so the equation of Lemma 2 holds. $\blacksquare$

## Remarks
*The condition of Theorem 1 fails here for $K\gt2$*, as it must. The second buyer comes to most prices with some money, but with less than the price.

*Few prices can be good enough.* In the market of Theorem 3 let both sellers put everything on the lowest price $1$. Then seller 1 earns $2$. At a higher price $k$ seller 1 would earn $p_k+\frac{1}{2}\lt2$. Seller 2 earns $1+\frac{1}{2}=\frac{3}{2}$, and at price $k$ would earn $p_k+\frac{1}{2}\lt2$, which is less than $\frac{4}{3}$ times as much. This remark is on paper and not in Lean.

## Example
Let $K=2$. The prices are $1$ and $\frac{5}{4}$. The equilibrium above is $x=(\frac{4}{5},\frac{1}{5})$ and $y=(\frac{3}{4},\frac{1}{4})$. Seller 1 earns $1+1$ at the lower price and $\frac{5}{4}+\frac{3}{4}$ at the higher one. Seller 2 earns $1+\frac{7}{10}$ and $\frac{5}{4}+\frac{9}{20}$, both $\frac{17}{10}$.
