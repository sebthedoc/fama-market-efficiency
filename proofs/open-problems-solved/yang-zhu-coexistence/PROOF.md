# Back-running with one informed investor: exactly one linear equilibrium

Question: Liyan Yang and Haoxiang Zhu, Back-Running: Seeking and Hiding Fundamental Information in Order Flows, Review of Financial Studies 33(4), 2020, pages 1506 and 1507. Equation numbers and letters are those of the paper. The file `Main.lean` proves the theorem from the printed equations (15) to (27).

There are $J\ge1$ back-runners. Put $\theta=\sigma_\varepsilon^2/\sigma_u^2\ge0$ and $\eta=\sigma_U^2/\sigma_u^2\gt0$. Condition (58) is

$$(J-4\theta)\left(\frac{4\theta}{J}+\eta\left(\frac{J+2+4\theta}{J+1}\right)^2\right)\gt2(1+4\theta).$$

## Theorem
Let there be one informed investor.

1. A pure and a mixed linear equilibrium never exist for the same parameters.
2. A mixed one exists exactly when (58) holds (this is Proposition 3 of the paper), a pure one exactly when the opposite strict inequality holds. Each is unique.

## Step 1: one number describes the pure equilibrium
Put

$$k=\frac{\beta_1^2\Sigma_0}{\sigma_u^2},\quad m=2\theta+k+2k\theta,\quad D=2m+Jk,\quad H=m^2+Jk(k+\theta+k\theta).$$

Equation (19) with (21) and (22) gives $\beta_1\lambda_2\delta=k/D$. Let $q=(Jk/D+k)/(1+k)$. The first-order condition (26) becomes

$$2\beta_1\lambda_2(1-k)=q(1-q)(1+k),$$

and the second-order condition (27), multiplied by $\lambda_2$, becomes $q^2(1+k)\lt4\beta_1\lambda_2k$. As $0\lt q\lt1$, the two together give $\beta_1\gt0$, $k\lt1$ and $D\gt J$. So (27) says $J(1-k)\lt2m$, that is,

$$k\gt k_0,\qquad k_0=\frac{J-4\theta}{J+2+4\theta}.$$

Equation (16) then becomes $\eta=R(k)$ with

$$R(k)=\frac{(1-k)^2(1+k)D^2H}{k(J+D)^2m^2}.$$

## Step 2: the mixed equilibrium
Equations (24), (25) and (19) give $(\beta_1^2\Sigma_0+\sigma_z^2)/\sigma_u^2=k_0$, so $k_0\gt0$. Equation (16) gives

$$\eta+\frac{\theta(1+k_0)^2}{J}=\frac{(1+k_0)^2}{4}\left(\frac{\sigma_u^2}{\beta_1^2\Sigma_0}-1\right).$$

At $k_0$ we have $D=J$, and so

$$R(k_0)=\frac{(1+k_0)^2}{4}\left(\frac{1}{k_0}-1\right)-\frac{\theta(1+k_0)^2}{J}.$$

The added noise $\sigma_z^2$ is positive exactly if $\beta_1^2\Sigma_0/\sigma_u^2\lt k_0$, that is, if $\eta\gt R(k_0)$. This is (58).

## Step 3: $R$ falls
Let $0\lt k\lt1$ and $D\ge J$, that is, $J(1-k)\le2m$. With $D'=J+2+4\theta$ the derivative of $\log R$ is

$$-\frac{2}{1-k}+\frac{1}{1+k}-\frac1k+\frac{2JD'}{D(J+D)}+\frac{J\theta(m+2k)}{mH}.$$

For $J(1-k)\le2m$ two bounds hold:

$$\frac{2JD'}{D(J+D)}\le\frac1k-\frac{2\theta(1-k)}{km},\qquad\frac{J\theta(m+2k)}{mH}\le\frac{2\theta(m+2k)}{m(m+k^2)}.$$

So it is enough that

$$\frac{2\theta(m+2k)}{m(m+k^2)}-\frac{2\theta(1-k)}{km}\lt\frac{2}{1-k}-\frac{1}{1+k}.$$

With $2\theta(1+k)=m-k$ this follows from

$$(1+3k)k(m+k^2)-(1-k)(2km+k^2+k^3-m)=(m-k)(5k^2-2k+1)+k(1-3k+6k^2+4k^3)\gt0.$$

Here $m\ge k$, and both polynomials in $k$ are positive for $0\lt k\lt1$. So $R$ is strictly decreasing where a pure equilibrium can be.

## Step 4: never both, and each only once
If both exist, then $k\gt k_0\gt0$ by step 1, and step 3 gives $\eta=R(k)\lt R(k_0)$. But $R(k_0)\lt\eta$ by step 2. This is a contradiction.

Two pure equilibria would have the same value of $R$ and so the same $k$, which fixes all other quantities. For the mixed one, $k_0$ and the equation of step 2 fix them.

## Step 5: when the pure one exists
If there is a pure one, then $k\gt k_0$ and $\eta=R(k)$. If $k_0\gt0$, this gives $\eta\lt R(k_0)$, the opposite of (58). If $k_0\le0$, then $J\le4\theta$, the left side of (58) is at most $0$, and the opposite holds in any case.

Now let the opposite strict inequality hold. If $k_0\gt0$, then $R(k_0)\gt\eta$ and $R(1)=0$, so $R(k)=\eta$ for some $k$ between $k_0$ and $1$. If $k_0\le0$, then $\theta\gt0$, $R(k)$ grows without bound as $k$ falls to $0$, and again $R(k)=\eta$ for some $k$ between $0$ and $1$. In both cases $D\gt J$ there, and the calculations of step 1 can be read backwards. $\blacksquare$

## Where (58) is an equality
The only candidate is $k=k_0$ with $\sigma_z=0$. There (27) holds with equality and not strictly. The two definitions of the paper, $\sigma_z\gt0$ for the mixed and the strict (27) for the pure equilibrium, both leave it out.
