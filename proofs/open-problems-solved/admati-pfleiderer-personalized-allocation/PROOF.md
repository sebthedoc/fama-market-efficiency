# Personalized signals are the best a monopolist can sell

First of the two conjectures of Admati and Pfleiderer, A Monopolistic Market for Information, Journal of Economic Theory 39 (1986), page 430. The file `Main.lean` proves the theorem. The second conjecture of that page is not treated.

## Setting
The payoff $F$ has the variance $1$. The seller knows $F+\theta$, where $\theta$ has the variance $s\ge0$. The traders $v$ form a continuum of total mass $1$. All have exponential utility and the risk tolerance $\rho$. Trader $v$ gets the signal $Y_v=F+\theta+\varepsilon_v$ or no signal. The noises are jointly normal with any covariances. The supply per head $Z$ has the variance $\sigma\gt0$. $F$, $\theta$ and $Z$ are independent of each other and of the noises. All means are zero; they play no part in what follows.

*Averages over traders.* Independent noises are to average out, as in footnote 17 of the paper. So the integral $\int X_vdv$ of random variables is the one for which $\text{Cov}(\int X_vdv,y)=\int\text{Cov}(X_v,y)dv$ for every $y$ of finite variance.

*Equilibrium.* Let $\beta_v$ and $\gamma_v$ be the coefficients of the regression of $F$ on $Y_v$ and the price $P$, and $\tau_v\gt0$ the remaining variance. Trader $v$ demands $\rho(\beta_vY_v+\gamma_vP-P)/\tau_v$, and the demands add up to $Z$. The trader pays for the signal

$$\frac{\rho}{2}\log\frac{\text{Var}(F\mid P)}{\tau_v},$$

which is (3.1) in the paper. A trader without a signal has $\beta_v=0$ and pays nothing.

*Notation.* Put $a_v=\beta_v/\tau_v$ and

$$A=\int a_vdv,\qquad\eta=\int a_v\varepsilon_vdv,\qquad k=\frac{\sigma}{\rho^2},\qquad Q=\text{Var}(\eta),\qquad c_v=\text{Cov}(\varepsilon_v,\eta),\qquad e_v=\text{Var}(\varepsilon_v).$$

Then $\int a_vc_vdv=Q$.

## Theorem
*Let $\varphi(A)=\frac{kA}{A^2(1+s)+k}$, and let $A^{\ast}$ be the smaller of $\sqrt{k/(1+s)}$ and $1/s$ (the first one if $s=0$). No equilibrium of a feasible allocation earns the seller more than $\frac{\rho}{2}\log(1+\varphi(A^{\ast}))$. Independent noises of one common variance, given to all traders, earn exactly this.*

## Step 1: what a signal adds
Market clearing reads

$$\int a_vY_vdv-\frac{Z}{\rho}=P\int\frac{1-\gamma_v}{\tau_v}dv.$$

The left side is not zero, because $Z$ is independent of the signals. So the price tells the same as

$$\Pi=A(F+\theta)+\eta-\frac{Z}{\rho}.$$

As a signal about $F$ it has the noise $A\theta+\eta-Z/\rho$ of variance $B=A^2s+Q+k$. The noise of $Y_v$ has the variance $s+e_v$, and the two noises have the covariance $As+c_v$. Let

$$D_v=(s+e_v)B-(As+c_v)^2.$$

The regression of $F$ on two signals $Y_v$ and $\Pi$ with the loadings $1$ and $A$ gives, if $D_v\gt0$,

$$a_vD_v=B-A(As+c_v)=Q+k-Ac_v,\qquad(1)$$

$$\frac{\text{Var}(F\mid P)}{\tau_v}=1+x_v,\qquad x_v=\frac{(Q+k-Ac_v)a_v}{A^2+B}\ge0.\qquad(2)$$

For (2): the precision given both is the precision given $\Pi$, which is $1+\frac{A^2}{B}$, plus $\frac{(B-A(As+c_v))^2}{BD_v}$. That $D_v\gt0$ holds for informed traders is seen in step 3. For traders without a signal $a_v=x_v=0$.

## Step 2: the mean of the gains is fixed by $A$ and $Q$
Integrate (2). Since $\int a_vc_vdv=Q$,

$$\int x_vdv=\frac{(Q+k)A-AQ}{A^2+B}=\frac{kA}{A^2(1+s)+Q+k}.$$

This is at least zero, so $A\ge0$. The logarithm is concave. So the seller earns

$$\frac{\rho}{2}\int\log(1+x_v)dv\le\frac{\rho}{2}\log\left(1+\frac{kA}{A^2(1+s)+Q+k}\right)\le\frac{\rho}{2}\log(1+\varphi(A)).\qquad(3)$$

So noise that does not average out ($Q\gt0$) and differences between traders can only cost.

## Step 3: how large $A$ can be
We have

$$D_v=k(s+e_v)+\left((s+e_v)(A^2s+Q)-(As+c_v)^2\right)\ge k(s+e_v),\qquad(4)$$

because the bracket is $\text{Var}(X)\text{Var}(X')-\text{Cov}(X,X')^2$ for $X=\theta+\varepsilon_v$ and $X'=A\theta+\eta$. For an informed trader $s+e_v\gt0$, since otherwise the trader would know $F$ and $\tau_v$ would be zero. So $D_v\gt0$.

Multiply (1) by $a_v$ and integrate. The right side is $(Q+k)A-AQ=kA$. With (4)

$$kA=\int a_v^2D_vdv\ge k\left(s\int a_v^2dv+\int a_v^2e_vdv\right).$$

Here $\int a_v^2dv\ge A^2$. Also $2a_vc_v\le a_v^2e_v+Q$, and integrating this gives $2Q\le\int a_v^2e_vdv+Q$, so $\int a_v^2e_vdv\ge Q$. Hence $sA^2+Q\le A$, and in particular

$$sA\le1.\qquad(5)$$

## Step 4: the largest value and how it is reached
$\varphi$ rises for $A\le\sqrt{k/(1+s)}$ and falls after that. So under (5) it is largest at $A^{\ast}$. With (3) this is the bound.

Now give every trader an independent noise of variance

$$e=\frac{k(1/A-s)}{A^2s+k}\quad\text{with}\quad A=A^{\ast}.$$

It is at least zero by (5), and positive if $s=0$. The noises average out, so $Q=0$ and $c_v=0$. Then $D_v=(s+e)(A^2s+k)-A^2s^2=sk+e(A^2s+k)=\frac{k}{A}$, and (1) holds with $a_v=A$ for all $v$. This is an equilibrium: the price is the multiple of $\Pi$ that market clearing asks for. All $x_v$ are the same, namely $\varphi(A)$, so both signs in (3) are equalities, and the seller earns $\frac{\rho}{2}\log(1+\varphi(A^{\ast}))$. $\blacksquare$

*That the price exists.* With $\Pi$ in place of $P$ let $\gamma'$ be its coefficient, so the forecast is $\beta Y_v+\gamma'\Pi$. For $P=\lambda\Pi$ clearing reads $\Pi+\frac{\gamma'}{\tau}\Pi=\frac{\lambda}{\tau}\Pi$. So $\lambda=\tau+\gamma'$. Here $\gamma'D=\tau(A(s+e)-As)=\tau Ae\ge0$, so $\lambda\gt0$.

## Example
Let $s=0$ and $k=1$. Then $A^{\ast}=1$ and $\varphi(A^{\ast})=\frac{1}{2}$, and the best noise has the variance $e=1$, as large as that of $F$. Given the price alone the variance of $F$ is $\frac{1}{2}$, and with the signal $\frac{1}{3}$. A trader pays $\frac{\rho}{2}\log\frac{3}{2}$.

If all traders get the same noise of variance $e$, then $c_v=Ae$, $Q=A^2e$ and $D_v=ek$, so (1) gives $A=\frac{1}{e}$. The gain is $x=\frac{ke}{1+e+ke^2}$, which for $k=1$ is largest at $e=1$, with $x=\frac{1}{3}$. A trader pays $\frac{\rho}{2}\log\frac{4}{3}$.

With the risk tolerance $\rho=2000$ euros these are $405.47$ and $287.68$ euros. In money the condition $k=1$ says that the supply per head, times the standard deviation of the payoff, has the standard deviation $\rho$: $200$ shares times $10$ euros.
