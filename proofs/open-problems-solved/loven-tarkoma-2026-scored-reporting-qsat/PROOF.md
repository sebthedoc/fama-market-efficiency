# Exact screening by random refusal is never the best rule

Question: Lovén and Tarkoma, The Endogeneity of Miscalibration, arXiv 2605.07671, version 4, page 23, Section 6.5, on Proposition 4.15 (page 19). The file `General.lean` proves the theorem, and `Main.lean` proves the example.

## The game
An agent of type $p$ in $[0,1]$ reports $r$ in $[0,1]$. The rule $q$ gives the chance of approval $q(r)$. The agent gets

$$V(r;p)=-\beta D(p,r)+\gamma q(r),$$

where $D(p,r)=G(p)-G(r)-G'(r)(p-r)$ for a strictly convex $G$, with limits at the end points. The principal gets $u_s$ from success, $u_f$ from failure and $u_d$ from refusal, $u_f\lt u_d\lt u_s$. Put $A=u_s-u_f$ and $p_{min}=(u_d-u_f)/A$. With $\tau(p)$ the chance of approval at the best report of type $p$ (ties in favour of the principal) and $f$ the density of types,

$$W(q)=u_d+\int_0^1\tau(p)A(p-p_{min})f(p)dp.$$

The case in question is $\gamma/\beta\gt D(p_{min},1)$. There $q_{sat}$ approves the report $1$ with the chance $\lambda_{sat}=\beta D(p_{min},1)/\gamma$, which is below one, and no other report.

## The example
Take $G(p)=p^2$, so $D(p,r)=(p-r)^2$, the density $f=1$, $u_f=0$, $u_d=\frac{1}{2}$, $u_s=1$, $\beta=1$ and $\gamma=\frac{9}{25}$. Then $A=1$, $p_{min}=\frac{1}{2}$, $D(p_{min},1)=\frac{1}{4}\lt\frac{9}{25}$ and $\lambda_{sat}=\frac{25}{36}$.

*Step 1: best reports.* Let $q_\lambda$ approve the report $1$ with the chance $\lambda$, $0\lt\lambda\le1$, and no other report. A report below $1$ gives at most $0$, and the truth gives $0$ or more. The report $1$ gives $\frac{9}{25}\lambda-(1-p)^2$. So a best report exists for every type, and

$$\tau_\lambda(p)=\lambda\quad\text{if }(1-p)^2\le\frac{9}{25}\lambda,\qquad\tau_\lambda(p)=0\quad\text{otherwise}.$$

*Step 2: the rule of the paper.* For $\lambda=\frac{25}{36}$ the condition is $1-p\le\frac{1}{2}$. So the types from $\frac{1}{2}$ on are approved with the chance $\frac{25}{36}$, and

$$W(q_{sat})=\frac{1}{2}+\frac{25}{36}\int_{1/2}^1\left(p-\frac{1}{2}\right)dp=\frac{1}{2}+\frac{25}{36}\cdot\frac{1}{8}=\frac{1}{2}+\frac{25}{288}.$$

*Step 3: the plain rule.* For $\lambda=1$ the condition is $1-p\le\frac{3}{5}$. So the types from $\frac{2}{5}$ on are approved with certainty, among them all types from $\frac{2}{5}$ to $\frac{1}{2}$, and

$$W(q_1)=\frac{1}{2}+\int_{2/5}^1\left(p-\frac{1}{2}\right)dp=\frac{1}{2}-\frac{1}{200}+\frac{1}{8}=\frac{1}{2}+\frac{3}{25}.$$

*Step 4.* The difference is $\frac{3}{25}-\frac{25}{288}=\frac{864-625}{7200}=\frac{239}{7200}\gt0$. $\blacksquare$

Ties concern two single types, so the rule for ties does not matter.

## Every game of this kind
*Theorem.* Let $G$ be continuous and strictly convex on $[0,1]$ and continuously differentiable inside, $f$ continuous and positive, and $\gamma/\beta\gt D(p_{min},1)$. Then some rule $q_\lambda$ with $\lambda$ slightly above $\lambda_{sat}$ approves some types below $p_{min}$ and beats $q_{sat}$.

*Proof.* Write $C(p)=D(p,1)$. As $C(p_{min})$ is finite, the slope $G'(1)$ from the left is finite. So $C$ is convex and strictly decreasing, with the slope $-m$ at $p_{min}$, where $m=G'(1)-G'(p_{min})\gt0$. As in step 1, type $p$ is approved with the chance $\lambda$ if $\beta C(p)\le\gamma\lambda$ and not at all otherwise. So all types from $p_{min}$ on are approved.

Put $\delta=\lambda-\lambda_{sat}\gt0$. If a type $p\lt p_{min}$ is approved, then

$$m(p_{min}-p)\le C(p)-C(p_{min})\le\frac{\gamma\delta}{\beta},$$

so $p_{min}-p\le K\delta$ with $K=\frac{\gamma}{\beta m}$. As $C$ is continuous, some types below $p_{min}$ are approved. Let $M$ be the largest value of $f$ and $I=\int_{p_{min}}^1A(p-p_{min})f(p)dp\gt0$. Then

$$W(q_\lambda)-W(q_{sat})\ge\delta I-\frac{1}{2}AMK^2\delta^2,$$

which is positive for every small $\delta$. $\blacksquare$

The gain grows like $\delta$ and the loss like $\delta^2$, because the types just below $p_{min}$ cost the principal very little.

The theorem in Lean says that a rule exists which approves types in an interval below $p_{min}$ and beats $q_{sat}$. That it is $q_\lambda$ is in the proof.
