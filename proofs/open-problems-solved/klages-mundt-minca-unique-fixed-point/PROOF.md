# One metric for a whole reinsurance network

The question comes from Ariah Klages-Mundt and Andreea Minca, Cascading Losses in Reinsurance Networks, Management Science 66(9), 2020, page 4251. The file `Strong.lean` proves the theorem below. The file `Main.lean` proves the conjecture in its printed form by another way.

## The statement

There are finitely many firms and contracts. Contract $i$ has an insurer $a(i)$, an insured firm $b(i)$, a rate $\gamma_i\ge0$, real numbers $s_i$ (shock) and $d_i$ (deductible), and a cap $c_i\ge0$, which may be infinite. For a list $l$ of liabilities let

$$S_u(l)=\sum_{j:a(j)=u}l_j$$

be what firm $u$ owes on the contracts it has sold, and let

$$\Phi_i(l)=f_i\left(S_{b(i)}(l)\right),\qquad f_i(S)=\min\left(\max\left(\gamma_i(S+s_i-d_i),0\right),c_i\right).$$

Contract $i$ is *active* at $l$ if $S_{b(i)}(l)+s_i-d_i\ge0$ and $\gamma_i(S_{b(i)}(l)+s_i-d_i)\lt c_i$. In the paper's words, $B_{ii}=1$ and $C_{ii}=0$. The matrix $\Psi\gamma BX\Psi^T$ at $l$ has one row and one column for each contract with $C_{ii}=0$. Its entry $(i,j)$ is $\gamma_i$ if $i$ is active and $a(j)=b(i)$, and $0$ otherwise.

*Theorem.* Suppose that at every $l\ge0$ this matrix has spectral radius below $1$. Then there are weights $w_i\ge1$ and a number $r\lt1$ with

$$\sum_iw_i\left|\Phi_i(q)-\Phi_i(l)\right|\le r\sum_iw_i\left|q_i-l_i\right|\qquad\text{for all }l,q\ge0.\tag{1}$$

So $\Phi$ has exactly one fixed point, and the iteration reaches it at a geometric rate from every start $x\ge0$.

*The idea.* Look at firms and not at contracts. Which contracts on firm $u$ are active depends on the single number $S_u$. These numbers can be chosen freely, one for each firm. So the condition holds for every combination of regimes of the firms. This is enough to find one set of weights that serves all of them.

## Step 1. The regimes of the firms are free

For $S\ge0$ let $R_u(S)$ be the set of the contracts that insure $u$ and are active when $S_u=S$. A firm that has sold no contract always has $S_u=0$, so for such a firm only $S=0$ counts. For each $u$ only finitely many sets $R_u(S)$ occur. Call them the regimes of $u$.

Let $\sigma$ choose one regime $R_u$ for each firm. Each belongs to some number $S_u\ge0$, with $S_u=0$ if $u$ has sold nothing. For each other firm take one contract that it has sold, give it the liability $S_u$, and give its other contracts $0$. Each contract has one insurer, so these choices do not disturb one another. The result is a list $l\ge0$ at which every firm $u$ has exactly the regime $R_u$.

## Step 2. The condition, firm by firm

For a choice $\sigma$ let $P_\sigma$ be the matrix with one row and one column for each firm and

$$P_\sigma(v,u)=\sum_{i\in R_u, a(i)=v}\gamma_i.$$

Its spectral radius is below $1$. To see this, take the list $l$ of Step 1 and let $M$ be the matrix over all contracts with $M_{ij}=\gamma_i$ if $i$ is active at $l$ and $a(j)=b(i)$, and $0$ otherwise. The rows of the contracts that have reached their cap are zero. So leaving out these rows and the same columns does not change the eigenvalues other than $0$, and $M$ has the spectral radius of $\Psi\gamma BX\Psi^T$, which is below $1$. Now $M=GE$, where

$$G_{iu}=\gamma_i\text{ if }i\text{ is active and }b(i)=u,\qquad E_{uj}=1\text{ if }a(j)=u,$$

and all other entries are $0$. The products $GE$ and $EG$ have the same eigenvalues other than $0$, and $EG=P_\sigma$.

All entries of $P_\sigma$ are nonnegative. So $(1-P_\sigma^T)^{-1}$ exists and is the sum of the powers of $P_\sigma^T$. Its entries are nonnegative.

## Step 3. Weights that serve every regime

For a choice $\sigma$ let $h_\sigma=(1-P_\sigma^T)^{-1}\mathbf{1}$, where $\mathbf{1}$ is the vector of ones. Then $h_\sigma=\mathbf{1}+P_\sigma^Th_\sigma\ge\mathbf{1}$. There are finitely many choices. Take one for which the sum of the entries of $h_\sigma$ is greatest, and write $h$ for its vector. We show that for every firm $u$ and every regime $R$ of $u$

$$\sum_{i\in R}\gamma_ih_{a(i)}\le h_u-1.\tag{2}$$

Suppose that (2) fails for some $u$ and $R$. Let $\sigma'$ be the choice $\sigma$ with the regime of $u$ changed to $R$, and let

$$g=\mathbf{1}+P_{\sigma'}^Th-h.$$

At all firms other than $u$ the entry of $g$ is $0$, because there $\sigma'$ agrees with $\sigma$ and $h=\mathbf{1}+P_\sigma^Th$. At $u$ it is positive, because (2) fails. By the definition of $h_{\sigma'}$ we have $(1-P_{\sigma'}^T)(h_{\sigma'}-h)=\mathbf{1}-h+P_{\sigma'}^Th=g$. Therefore

$$h_{\sigma'}-h=(1-P_{\sigma'}^T)^{-1}g\ge g,$$

since the inverse is the sum of the powers and the first of them is the identity. So the entries of $h_{\sigma'}$ have a greater sum than those of $h$. This contradicts the choice of $\sigma$.

## Step 4. The contraction

Let $w_i=h_{a(i)}\ge1$. Take $l,q\ge0$ and let $D_u=S_u(q)-S_u(l)$.

Fix a firm $u$. Each $f_i$ is continuous, nondecreasing and made of finitely many straight pieces. Apart from finitely many points its slope at $S$ is $\gamma_i$ if $i\in R_u(S)$ and $0$ otherwise. So with (2), integrating between $S_u(l)$ and $S_u(q)$, which are both at least $0$,

$$\sum_{i:b(i)=u}w_i\left|\Phi_i(q)-\Phi_i(l)\right|=\left|\int_{S_u(l)}^{S_u(q)}\sum_{i\in R_u(S)}\gamma_ih_{a(i)} dS\right|\le(h_u-1)|D_u|.$$

If $u$ has sold nothing, both sides are $0$. Add over all firms, and use $|D_u|\le\sum_{j:a(j)=u}|q_j-l_j|$:

$$\sum_iw_i\left|\Phi_i(q)-\Phi_i(l)\right|\le\sum_u(h_u-1)|D_u|\le\sum_j(w_j-1)|q_j-l_j|.$$

Let $H$ be the greatest entry of $h$. Then $w_j-1\le\left(1-\frac{1}{H}\right)w_j$, and (1) holds with $r=1-\frac{1}{H}\lt1$.

## Step 5. The fixed point

The function $\Phi$ maps the closed set of all $l\ge0$ into itself, and by (1) it is a contraction there. By Banach's theorem it has exactly one fixed point $l^\ast$ in this set. All values of $\Phi$ are at least $0$, so there is no fixed point outside the set. For $x\ge0$, using (1) $k$ times,

$$\sum_iw_i\left|\Phi_i^k(x)-l^\ast_i\right|\le r^k\sum_iw_i\left|x_i-l^\ast_i\right|.$$

This is the geometric rate. $\blacksquare$

Nothing in the proof limits the sum of the rates on one firm, and nothing is said about layers.

## Two examples

*Rates of 90 percent.* Firm $V$ insures 90 percent of the loss of $U$ in two contracts, one up to $10$ and one above, and $U$ insures 90 percent of the loss of $V$. Each firm has a regime with rates that add up to $\frac{9}{10}$ and none with more. So (2) asks $h_U=1+\frac{9}{10}h_V$ and $h_V=1+\frac{9}{10}h_U$, which gives $h_U=h_V=10$ and $r=\frac{9}{10}$.

*A firm insured above 100 percent.* Now $V$ pays $\frac{6}{5}$ of the loss of $U$, and $U$ pays $\frac{1}{2}$ of the loss of $V$, with no deductible and no cap. In the plain sum of absolute differences the system does not contract: one euro more owed by $U$ makes $V$ owe $1.20$ euros more. But a loss that goes round once shrinks to $\frac{6}{5}\cdot\frac{1}{2}=\frac{3}{5}$. The weights are $h_U=\frac{11}{2}$ and $h_V=\frac{15}{4}$, and $r=1-\frac{2}{11}=\frac{9}{11}$. With losses from outside of $3$ for $U$ and $2$ for $V$, the only fixed point is that $V$ owes $12$ and $U$ owes $7$. Indeed $\frac{6}{5}(3+7)=12$ and $\frac{1}{2}(2+12)=7$.
