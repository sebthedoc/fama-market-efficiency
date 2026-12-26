# After a market order the price need not overshoot

The question comes from Ioanid Roşu, A Dynamic Model of the Limit Order Book, Review of Financial Studies 22(11), 2009, footnote 34 on page 4621. The file `Main.lean` proves all parts below.

## Setting

We use the version of the model with sellers on one side of the book and orders for up to $k\ge2$ units. Orders for $i$ units arrive at the rate $\mu_i\gt0$, sellers at the rate $\mu\gt\sum_{i=1}^ki\mu_i$. Waiting costs a seller $r\gt0$ per unit of time. No price is above $A$, and a seller can always leave for $B\lt A$. The book has at most $M$ sellers. When it is full, sellers leave at the rate $\nu\ge0$. Let $f_m$ be what a seller can expect when there are $m$ sellers, and put $f_m=A$ for all $m\le0$. With $S=\mu_1+\cdots+\mu_k$ the system (14) of the article is

$$f_m=\frac{\mu f_{m+1}+\sum_{i=1}^k\mu_if_{m-i}-r}{\mu+S}\qquad(1\le m\le M-1),$$

$$f_M=\frac{(\mu_1+\nu)f_{M-1}+\sum_{i=2}^k\mu_if_{M-i}-r}{S+\nu},\qquad f_M=B.$$

By (16) of the article the $i$-th lowest offer with $m$ sellers is

$$a^i(m)=\frac{\sum_{j=i}^k\mu_jf_{m-j}}{T_i},\qquad T_i=\mu_i+\cdots+\mu_k.\tag{1}$$

The article defines the temporary impact $I_m(i)=a^{i+1}(m)-a^1(m)$ and the permanent impact $J_m(i)=a^1(m-i)-a^1(m)$. The price overshoots if $I_m(i)\gt J_m(i)$, that is, if $a^{i+1}(m)\gt a^1(m-i)$.

*The idea.* The offer $a^{i+1}(m)$ is taken only by orders for more than $i$ units. It is an average of what the sellers can expect after such an order. The offer $a^1(m-i)$ is the same kind of average after a fresh order that meets $m-i$ sellers. So everything depends on how large the rest of a large order is compared with a fresh order. If large orders are common, the rest is not larger than a fresh order, and there is no overshooting.

## Part 1. The example

Let $k=2$, $M=3$, $\mu=4$, $\mu_1=\mu_2=1$, $r=1$, $\nu=4$, $A=2$ and $B=\frac{5}{8}$. Then $\mu=4\gt1+2$. The numbers

$$f_{-1}=f_0=2,\qquad f_1=1,\qquad f_2=\frac{3}{4},\qquad f_3=\frac{5}{8}$$

solve the system:

$$\frac{4f_2+f_0+f_{-1}-1}{6}=\frac{3+2+2-1}{6}=1=f_1,$$

$$\frac{4f_3+f_1+f_0-1}{6}=\frac{\frac{5}{2}+1+2-1}{6}=\frac{3}{4}=f_2,$$

$$\frac{(1+4)f_2+f_1-1}{6}=\frac{\frac{15}{4}+1-1}{6}=\frac{5}{8}=f_3=B.$$

By (1) the offers are

$$a^1(3)=\frac{f_2+f_1}{2}=\frac{7}{8},\qquad a^2(3)=f_1=1,\qquad a^1(2)=\frac{f_1+f_0}{2}=\frac{3}{2}.$$

So after an order for one unit that meets three sellers

$$I_3(1)=1-\frac{7}{8}=\frac{1}{8},\qquad J_3(1)=\frac{3}{2}-\frac{7}{8}=\frac{5}{8}.$$

The permanent impact is the larger one. So overshooting does not hold for all arrival rates. $\blacksquare$

## Part 2. A rule for many order sizes

*Theorem.* Let $f_m$ not increase with $m$, and let $p_i=\frac{\mu_i}{T_i}$ satisfy $p_1\le p_2\le\cdots\le p_k$. Then $I_m(i)\le J_m(i)$ for all $m\le M$ and all $i$ with $1\le i\le k-1$.

The article uses that $f$ is decreasing. If all $\mu_i$ are equal, $p_i=\frac{1}{k-i+1}$, which increases with $i$. So the theorem covers equal rates.

*Proof.* We show for $1\le i\le k-1$ and all $m\le M$

$$a^{i+1}(m)\le a^i(m-1).\tag{2}$$

This is enough: $a^{i+1}(m)\le a^i(m-1)\le a^{i-1}(m-2)\le\cdots\le a^1(m-i)$, and to subtract $a^1(m)$ gives the claim.

By (1), for $i\lt k$ every offer is a mixture:

$$a^i(m)=p_if_{m-i}+(1-p_i)a^{i+1}(m).\tag{3}$$

We go from $i=k-1$ down to $i=1$.

*Let $i=k-1$.* Then $a^k(m)=f_{m-k}$. By (3), $a^{k-1}(m-1)$ is a mixture of $f_{m-k}$ and $f_{m-1-k}$. Neither is below $f_{m-k}$, since $f$ does not increase. This gives (2).

*Let $i\lt k-1$, and let (2) hold for $i+1$.* Put $F=f_{m-i-1}$ and $Y=a^{i+1}(m-1)$. The offer $Y$ is an average of $f_{m-1-j}$ for $j\ge i+1$. None of these is below $F$, so $F\le Y$. By (3) and by (2) for $i+1$, that is, $a^{i+2}(m)\le a^{i+1}(m-1)=Y$,

$$a^{i+1}(m)=p_{i+1}F+(1-p_{i+1})a^{i+2}(m)\le p_{i+1}F+(1-p_{i+1})Y.$$

As $p_{i+1}\ge p_i$ and $F\le Y$, the right side is at most $p_iF+(1-p_i)Y$. By (3) this is $a^i(m-1)$. $\blacksquare$

## Part 3. The largest size but one

*Theorem.* Let $M\ge k+1$. For all arrival rates $I_{k+1}(k-1)\lt J_{k+1}(k-1)$.

*Proof.* First, $f_m\lt A$ for $1\le m\le M$. Let $F$ be the largest of the numbers $f_1,\ldots,f_M$, reached at $m$, and suppose $F\ge A$. Then no $f_j$ with $1-k\le j\le M$ is above $F$. By (14), $f_m$ is an average of such numbers less a positive number, so $f_m\lt F$. This is a contradiction.

Only orders for $k$ units reach the $k$-th offer, so $a^k(k+1)=f_1$ by (1). The offer $a^1(2)$ is an average of $f_1,f_0,\ldots,f_{2-k}$ with positive weights. All these numbers but the first are $A$, and there is at least one of them, since $k\ge2$. So $a^1(2)\gt f_1=a^k(k+1)$, and to subtract $a^1(k+1)$ gives the claim. $\blacksquare$

For $k=2$ this is an order for one unit that meets three sellers, as in Part 1.
