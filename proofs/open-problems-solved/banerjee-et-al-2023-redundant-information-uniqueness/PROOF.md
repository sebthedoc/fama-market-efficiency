# When does the two-date market have only one linear equilibrium?

The question comes from Banerjee, Breon-Drish, Kaniel and Kremer, On the voluntary disclosure of redundant information, Journal of Economic Theory 214 (2023), 105743, page 23. Equation numbers with "article" are theirs. The file `Main.lean` proves the theorem.

## The market

The share pays $V=\bar{V}+x\eta+\theta+u$ with $x\in\lbrace0,1\rbrace$. The supply at date $t=1,2$ is $\bar{Z}+z_t$. The variables $\theta,u,\eta,z_1,z_2$ are normal and independent, with the precisions $\tau_\theta,\tau_u,\tau_\eta,\tau_z,\tau_z$. All have mean $0$ but $\eta$, whose mean is $\bar{\eta}$. All investors have the absolute risk aversion $\gamma$. At date $t$ the share $\lambda_t\in(0,1]$ of them knows $\theta$. At date 1 investors care for $P_2$, at date 2 for $V$, and $x\eta$ is known at date 2. A linear equilibrium has the prices

$$P_1=A_1+B_1s_1,\qquad P_2=A_2+B_2s_2+C_2s_1+x\eta,\qquad s_t=\theta+b_tz_t.$$

*Theorem.* Let $\lambda_2\in(0,1]$ and $x$ be given. The linear equilibrium is unique for all values of the other parameters if and only if $\lambda_2\ge\frac{1}{9}$. If $\lambda_2\lt\frac{1}{9}$, some market has at least three.

Write $l=\lambda_2$, $B=B_2$, and

$$P=\frac{\tau_zl^2\tau_u^2}{\gamma^2},\quad K=l\tau_u+P,\quad v(B)=\frac{B^2}{P}+\frac{x^2}{\tau_\eta},\quad q(B)=\frac{\tau_z\lambda_1^2B^2}{\gamma^2v(B)^2},\quad T(B)=\tau_\theta+q(B).$$

## Step 1. One equation

An investor with constant absolute risk aversion who expects the mean $E$ and the variance $\sigma^2$ of what the share brings buys $\frac{E-\text{price}}{\gamma\sigma^2}$.

*Date 2.* The informed know $\theta$ and buy $\frac{\tau_u}{\gamma}(\bar{V}+x\eta+\theta-P_2)$. The uninformed read $s_1$ and $s_2$ from the prices. Let $\tau_{p1}=\tau_z/b_1^2$ and $\tau_{p2}=\tau_z/b_2^2$ be the precisions of these signals, and let $N=\tau_\theta+\tau_{p1}+\tau_{p2}$. They expect $\theta$ to be $(\tau_{p1}s_1+\tau_{p2}s_2)/N$, with the variance $\frac{1}{N}$. Put $a=l\tau_u$ and $c=(1-l)\frac{\tau_uN}{\tau_u+N}$. The market clears if

$$a(\bar{V}+x\eta+\theta-P_2)+c\left(\bar{V}+x\eta+\frac{\tau_{p1}s_1+\tau_{p2}s_2}{N}-P_2\right)=\gamma(\bar{Z}+z_2).$$

The price depends on $\theta$ and $z_2$ through $s_1$ and $s_2$ only. So $a\theta-\gamma z_2$ must be a multiple of $s_2$, that is $b_2=-\frac{\gamma}{l\tau_u}$ and $\tau_{p2}=P$. Comparing the factors of $s_2$,

$$B=\frac{a+cP/N}{a+c}=\frac{l(\tau_\theta+\tau_{p1})+l\tau_u+P}{\tau_\theta+\tau_{p1}+l\tau_u+P}.\tag{1}$$

The second form follows on multiplying by $\frac{N+\tau_u}{\tau_u}$ and using $N-P=\tau_\theta+\tau_{p1}$. The factor of $s_1$ and the constant give $C_2$ and $A_2$. In particular $B\gt0$.

*Date 1.* What the share brings is $P_2$. For somebody who knows $\theta$ and $s_1$ its variance is $B^2b_2^2/\tau_z+x^2/\tau_\eta=v(B)$. So the informed together buy $\frac{\lambda_1}{\gamma v}$ times a sum that contains $B\theta$, and the uninformed act on $s_1$ and $P_1$ only. In the clearing condition $\frac{\lambda_1B}{\gamma v}\theta-z_1$ must be a multiple of $s_1$. So

$$b_1=-\frac{\gamma v(B)}{\lambda_1B},\qquad\tau_{p1}=\frac{\tau_z}{b_1^2}=q(B),\tag{2}$$

which is equation (34) of the article. The other factors give $B_1$ and $A_1$. Here $B_1\ne0$: it is the sum of $C_2\ge0$ and an average of positive multiples of $B$.

Putting (2) into (1) gives one equation for $B$. After multiplying out it is

$$T(B)(B-l)=K(1-B).\tag{3}$$

Conversely each solution $B\gt0$ of (3) gives all the other weights, and these prices are an equilibrium. So the linear equilibria are exactly the solutions $B\gt0$ of (3), and different solutions have different prices.

*Where the solutions are.* $T$ and $K$ are positive. If $l=1$, (3) reads $(T+K)(B-1)=0$, and $B=1$ is the only solution. If $l\lt1$, every solution has $l\lt B\lt1$. There is at least one, since $K(1-B)-T(B)(B-l)$ is positive at $B=l$ and negative at $B=1$.

## Step 2. At most one solution if $l\ge\frac{1}{9}$

Let $\frac{1}{9}\le l\lt1$ and suppose $B\lt C$ are two solutions. On $(l,1)$ let

$$\psi(B)=\frac{B^2(1-B)}{B-l}.$$

By (3), $B^2T(B)=K\psi(B)$, so at a solution

$$B^2q(B)=K\psi(B)-\tau_\theta B^2.\tag{4}$$

*The left side does not fall.* $B^2q(B)$ is a constant times $\left(\frac{B^2}{v(B)}\right)^2$, and $\frac{B^2}{v(B)}=\left(\frac{1}{P}+\frac{x^2}{\tau_\eta B^2}\right)^{-1}$ does not fall in $B$. So $B^2q(B)\le C^2q(C)$.

*The right side falls.* With $s=B+C$ and $p=BC$ one finds

$$\psi(B)-\psi(C)=\frac{(C-B)\Phi}{(B-l)(C-l)},\qquad\Phi=p(s-1+l)+ls(1-s).$$

We show $\Phi\ge0$.

- If $s\ge1$: $(1-B)(1-C)\gt0$ gives $p\gt s-1$. So $\Phi\ge(s-1)(s-1+l)-ls(s-1)=(s-1)^2(1-l)\ge0$.
- If $1-l\le s\le1$: both terms of $\Phi$ are at least $0$.
- If $s\lt1-l$: the factor $s-1+l$ is negative and $p\le\frac{s^2}{4}$. So

$$\Phi\ge\frac{s^2}{4}(s-1+l)+ls(1-s)=\frac{s}{4}\left(s^2-(1+3l)s+4l\right).$$

The square polynomial has the discriminant $(1+3l)^2-16l=(9l-1)(l-1)$. For $\frac{1}{9}\le l\lt1$ this is at most $0$, so the polynomial is at least $0$. *Here the number one ninth enters.*

So $\psi(B)\ge\psi(C)$, and since $B\lt C$ the right side of (4) is strictly greater at $B$ than at $C$. With the first part this is a contradiction.

## Step 3. Three solutions if $l\lt\frac{1}{9}$

The derivative of $\psi$ has the sign of $-(2B^2-(1+3l)B+2l)$. At

$$B_0=\frac{1+3l}{4}$$

the bracket is $2l-\frac{(1+3l)^2}{8}=-\frac{(9l-1)(l-1)}{8}$, which is negative for $l\lt\frac{1}{9}$. So $\psi$ rises at $B_0$. Also $l\lt B_0\lt1$.

For small $\epsilon\gt0$ take the market

$$\gamma=1,\quad\tau_\theta=\epsilon,\quad\tau_u=\frac{\epsilon}{l},\quad\tau_z=\frac{1}{\epsilon^2},\quad\tau_\eta=\frac{1}{\epsilon},\quad\lambda_1=\epsilon\sqrt{\psi(B_0)}.$$

If $\epsilon$ is small, $\lambda_1\le1$. Here $P=1$, $K=1+\epsilon$, $v(B)=B^2+x^2\epsilon$ and $q(B)=\frac{\psi(B_0)B^2}{(B^2+x^2\epsilon)^2}$. As $\epsilon\to0$,

$$K(1-B)-T(B)(B-l)\ \to\ 1-B-\frac{\psi(B_0)}{B^2}(B-l)=\frac{B-l}{B^2}\left(\psi(B)-\psi(B_0)\right).$$

Since $\psi$ rises at $B_0$, there are $B_-\lt B_0\lt B_+$ in $(l,1)$ where the limit is negative and positive. Fix them, and take $\epsilon$ so small that the left side has the same signs there. For every $\epsilon$ the left side is positive at $B=l$ and negative at $B=1$. So at $l$, $B_-$, $B_+$, $1$ it has the signs $+,-,+,-$, and it has a zero in each of the three gaps. These are three solutions of (3), and by Step 1 three linear equilibria. The construction works for $x=0$ and for $x=1$. $\blacksquare$

## An example

Take $x=0$, $\gamma=1$, $\lambda_1=0.35$, $l=0.09$, $\tau_\theta=0.04$, $\tau_u=14.7$ and $\tau_z=1.46$. The standard deviation of $\theta$ is $\frac{1}{\sqrt{0.04}}=5$. Equation (3) has the solutions $0.1674$, $0.3156$ and $0.5077$, to four decimals. After the first price alone the precision of $\theta$ is $T(B)$, so the standard deviation that is left is $0.15$, $0.29$ and $0.47$.

The shares $\lambda_1$ and $\lambda_2$ are given here, as in Lemma 1 of the article. What happens if investors choose whether to become informed is not treated.
