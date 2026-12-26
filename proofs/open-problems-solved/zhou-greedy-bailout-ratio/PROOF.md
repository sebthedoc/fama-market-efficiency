# The best guarantee for the greedy bailout is $1-\frac{1}{e}$

The question comes from Hao Zhou's thesis (University of Essex, 2023), page 132. The rule and the ratio are from Kanellopoulos, Kyropoulou and Zhou, the threat index is from Demange (2018). The file `Main.lean` proves the theorem.

## The model

Bank $i$ owes $\ell_{ij}\ge0$ to bank $j$. Its total debt is $L_i=\sum_j\ell_{ij}$, and $\pi_{ij}=\ell_{ij}/L_i$ is the share owed to $j$ ($0$ if $L_i=0$). With external assets $e\ge0$ the payments $p$ satisfy

$$p_i=\min\left(L_i,\ e_i+\sum_kp_k\pi_{ki}\right).$$

There is a greatest such vector $p(e)$, and it is also at least as large as every $q$ with $0\le q_i\le L_i$ and $q_i\le e_i+\sum_kq_k\pi_{ki}$. Let $F(e)=\sum_ip_i(e)$. A bank is in default if $e_i+\sum_kp_k\pi_{ki}\lt L_i$. Let $D$ be the set of banks in default. The threat index is

$$\mu_i=1+\sum_j\pi_{ij}\mu_j\quad\text{for }i\in D,\qquad\mu_i=0\quad\text{for }i\notin D.$$

It exists, is unique and is at least $1$ on $D$ (Demange).

*Greedy.* While money is left and some bank is in default, take the bank $i$ in default with the highest index (the smallest number among equals). Let $t$ be the least amount to bank $i$ that makes some bank in default solvent. Give it $\min(M,t)$, where $M$ is the money left.

*Theorem.* (a) Let greedy lead from $e$ to $e'$ with the budget $M\gt0$. For every $x\ge0$ with $\sum_ix_i\le M$,

$$F(e')-F(e)\ge\left(1-\frac{1}{e}\right)\left(F(e+x)-F(e)\right).$$

(In the factor, $\mathrm{e}=2.718\ldots$; elsewhere $e$ is the vector of assets.)

(b) For every $k\ge2$ there are a network and a budget smaller than every amount that makes all banks solvent, such that greedy reaches only the share $1-(1-\frac{1}{k})^k$ of the greatest rise.

As $k\to\infty$ the shares in (b) tend to the factor in (a). So this factor is the greatest number that is guaranteed for all budgets too small to make all banks solvent. As it is smaller than $\frac{3}{4}$, the number $\frac{3}{4}$ is not guaranteed.

## Step 1. What money can do at most

*Lemma 1.* Let $x\ge0$, and let $q$ satisfy $0\le q_i\le L_i$ and $q_i\le e_i+x_i+\sum_kq_k\pi_{ki}$. Then $\sum_iq_i-F(e)\le\sum_i\mu_ix_i$, with $D$ and $\mu$ taken at $e$.

*Proof.* Let $p=p(e)$ and $\delta=q-p$. For $i\in D$, $p_i=e_i+\sum_kp_k\pi_{ki}$, so

$$\delta_i\le x_i+\sum_k\delta_k\pi_{ki}.$$

Multiply by $\mu_i$ and add over $i\in D$:

$$\sum_{i\in D}\mu_i\delta_i\le\sum_i\mu_ix_i+\sum_k\delta_k\sum_i\pi_{ki}\mu_i.$$

For $k\in D$ the inner sum is $\mu_k-1$. For $k\notin D$ we have $p_k=L_k$, so $\delta_k\le0$, and the inner sum is not negative. Hence $\sum_{k\in D}\delta_k\le\sum_i\mu_ix_i$. Adding the $\delta_k\le0$ for $k\notin D$ keeps the inequality. $\square$

## Step 2. What one round of greedy does

*Lemma 2.* If bank $i\in D$ gets an amount $s\le t$, then $F$ rises by exactly $\mu_is$.

*Proof.* Let $y$ be the solution of $y_j=1_{j=i}+\sum_{k\in D}y_k\pi_{kj}$ for $j\in D$, and $y_j=0$ outside $D$. It exists for the same reason as the threat index (it belongs to the transposed system) and is not negative. Multiply by $\mu_j$ and add over $j\in D$: $\sum_jy_j\mu_j=\mu_i+\sum_ky_k(\mu_k-1)$, so $\sum_ky_k=\mu_i$.

Consider $p(e)+sy$. As long as no component exceeds its $L_j$, it is a payment vector for the new assets. The first amount at which a component reaches its $L_j$ makes bank $j$ solvent, so it is at least $t$. Hence for $s\le t$ the vector $p(e)+sy$ is a payment vector for the new assets, and $F$ rises by at least $\sum_jsy_j=\mu_is$. By Lemma 1, with $q$ the greatest payments for the new assets, it does not rise by more. $\square$

A solvent bank stays solvent when money is added, and each round but the last makes one more bank solvent. So greedy ends after finitely many rounds.

## Step 3. The lower bound

Fix $x\ge0$ with $\sum_ix_i\le M$ and let $q=p(e+x)$. Greedy only adds money. So at every state $\hat{e}\ge e$ that greedy meets, $q_i\le\hat{e}_i+x_i+\sum_kq_k\pi_{ki}$, and Lemma 1 can be used at $\hat{e}$ with the same $q$ and $x$. Let $R=\sum_iq_i-F(\hat{e})$ be what is still missing, and let $\mu_{\max}$ be the highest index at $\hat{e}$. Then

$$R\le\mu_{\max}M,$$

where $M$ is the whole budget. If greedy gives the amount $s$ in this round, $F$ rises by $\mu_{\max}s\ge\frac{s}{M}R$ if $R\ge0$. So the missing part becomes at most

$$R\left(1-\frac{s}{M}\right)\le R\exp\left(-\frac{s}{M}\right).$$

If the missing part is negative once, it stays so. When the whole budget is spent, the amounts $s$ add up to $M$, and at most the share $\exp(-1)$ of the first missing part is left. If greedy stops before, all banks are solvent and pay in full, and nothing is missing. This is (a).

## Step 4. The networks

Let $k\ge2$, $a=1-\frac{1}{k}$ and, for $j=0,\ldots,k-1$,

$$r_j=a^{k-j},\qquad T_j=\frac{1}{1-(1-r_j)^2}.$$

There are $2k+2$ banks: $v_j$ and $u_j$ for each $j$, and $w$ and $z$. No bank has external assets.

- $v_j$ and $u_j$ owe $T_j$ each: the share $1-r_j$ to one another and the share $r_j$ to $z$.
- $w$ owes $2$ to every $v_j$.
- $z$ owes nothing.

The numbers of the banks begin with $v_0,v_1,\ldots,v_{k-1}$, and the budget is $k$. At the start nobody pays anything, and all banks but $z$ are in default.

*The indices.* As long as $v_j$ is in default, $u_j$ is too, and their indices are equal and solve $\mu=1+(1-r_j)\mu$. So $\mu=\frac{1}{r_j}$. If $v_0,\ldots,v_{m-1}$ are solvent and the others are not, then $u_j$ with $j\lt m$ has the index $1$, and the index of $w$ is

$$1+\frac{1}{k}\sum_{j=m}^{k-1}\frac{1}{r_j}=1+\frac{1}{k}\sum_{i=1}^{k-m}a^{-i}=1+\frac{1}{k}\cdot k\left(a^{-(k-m)}-1\right)=\frac{1}{r_m}.$$

Here the geometric sum was used, with $1-a=\frac{1}{k}$. Since $\frac{1}{r_j}$ falls in $j$, the highest index is $\frac{1}{r_m}$. The banks $v_m$, $u_m$ and $w$ have it, and $v_m$ has the smallest number. So greedy chooses $v_m$.

*The amount.* If $v_m$ gets $s$, the payments $\delta_v$ of $v_m$ and $\delta_u$ of $u_m$ satisfy $\delta_v=s+(1-r_m)\delta_u$ and $\delta_u=(1-r_m)\delta_v$. So $\delta_v=sT_m$. With $s=1$ the bank $v_m$ pays its whole debt $T_m$ and is solvent. Its partner pays $(1-r_m)T_m\lt T_m$ and is not, and nobody else gains but $z$. So the amount is exactly $1$, and payments rise by

$$T_m+(1-r_m)T_m=\frac{2-r_m}{r_m(2-r_m)}=\frac{1}{r_m}.$$

*Greedy.* So greedy gives one unit to each of $v_0,\ldots,v_{k-1}$, which uses the budget $k$, and payments rise by

$$\sum_{j=0}^{k-1}\frac{1}{r_j}=k\left(a^{-k}-1\right).$$

*The better way.* Give all $k$ units to $w$. It pays $1$ to every $v_j$. The banks $v_j$ and $u_j$ then pay as before, and $w$ pays $k$ in addition. Payments rise by $k(a^{-k}-1)+k=ka^{-k}$. By Lemma 1 nothing better is possible, since the highest index at the start is $\frac{1}{r_0}=a^{-k}$ and the budget is $k$. So greedy reaches exactly the share

$$\frac{a^{-k}-1}{a^{-k}}=1-\left(1-\frac{1}{k}\right)^k.$$

*The budget is too small for all.* No bank owes anything to $w$. So $w$ is solvent only if it gets its whole debt $2k$, and the budget $k$ is half of that. This is (b).

## Step 5. The limit

Since $(1-\frac{1}{k})^k\to\exp(-1)$, no number above $1-\exp(-1)$ is a guarantee for all budgets that are too small to make all banks solvent. By (a) this number itself is one. As $\exp(1)\lt4$, it is smaller than $\frac{3}{4}$. $\blacksquare$

*Example.* For $k=2$, $r_0=\frac{1}{4}$, $r_1=\frac{1}{2}$, $T_0=\frac{16}{7}$ and $T_1=\frac{4}{3}$. If one unit is $21$ million euros, $v_0$ and $u_0$ owe $48$ million each, $v_1$ and $u_1$ owe $28$ million each and $w$ owes $42$ million to $v_0$ and to $v_1$. Greedy with $42$ million raises payments by $84+42=126$ million, and $42$ million to $w$ raise them by $168$ million. The share is $\frac{3}{4}$. For $k=3$ it is $\frac{19}{27}$.
