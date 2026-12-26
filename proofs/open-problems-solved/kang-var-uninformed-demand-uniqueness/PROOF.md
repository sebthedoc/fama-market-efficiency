# When is the demand of the uninformed unique? A criterion, and an economy with three solutions

Question of Kang, Essays in Financial Economics, doctoral thesis, MIT, 2018, Chapter 2 (based on joint work with Tetsuya Kaji), page 74. The file `Main.lean` proves the three statements below.

## Setting
*The asset.* It pays $\tilde{d}$, normal with mean zero and precision $\tau_d$. The signal of the informed has an error of precision $\tau_\varepsilon$. Let $T=\tau_d+\tau_\varepsilon$, and let $y$ be the mean of the payout given the signal. Then $y$ is normal with mean zero and variance $v=\frac{\tau_\varepsilon}{\tau_dT}$, and given the signal the payout has the variance $\frac{1}{T}$.

*The informed.* Without a limit an informed investor demands $kz$, where $z=y-P$ and $k=\rho_IT$. With the limit, the chance of losing more than $\alpha$ is at most $q$. Put $c=-\Phi^{-1}(q)\gt0$. The thesis assumes $\rho_Ic^2\gt4\alpha$. Let $u_l\lt u_h$ be the two roots of $k\,u\left(\frac{c}{\sqrt{T}}-u\right)=\alpha$, and

$$\beta_l=\frac{\alpha}{(c/\sqrt{T}-u_l)^2},\qquad\beta_h=\frac{\alpha}{(c/\sqrt{T}-u_h)^2}.$$

The thesis replaces the limit by its tangents at $u_l$ and $u_h$, which meet at $u_m$. The demand with the limit is then an odd, continuous function of $z$. For $z\ge0$ it is $kz$ up to $u_l$, has the slope $\beta_l$ from $u_l$ to $u_m$ and $\beta_h$ from $u_m$ to $u_h$, and is $kz$ again beyond $u_h$. With the masses $w_F$ of the free and $w_V$ of the limited informed, their total demand $D(z)$ is continuous and piecewise linear, and its slope $S(z)$ is one of $w_Fk+w_V\{k,\beta_l,\beta_h\}$, always positive.

*The uninformed.* They have the mass $w_U$ and the risk tolerance $\rho_U$. The supply is normal with mean $m$ and precision $\tau_m$. If they hold $x$ per head, the informed hold the supply less $w_Ux$. So at the price $P$ the uninformed learn that $D(y-P)$ is a normal number around

$$d=m-w_Ux$$

with precision $\tau_m$. Their weight for $y$ is

$$W_d(y)=\exp\left(-\frac{y^2}{2v}\right)\exp\left(-\frac{\tau_m}{2}(D(y-P)-d)^2\right)S(y-P)^e.\qquad(1)$$

The weights printed in the thesis are the case $e=0$. Bayes' rule for the density of the price adds the slope, which is $e=1$. Everything below holds for both. Let $E(d)$ be the mean of $y$ under the weight $W_d$, and $V(d)$ its variance plus $\frac{1}{T}$. Put

$$h(d)=\frac{E(d)-P}{V(d)},\qquad M(d)=d+w_U\rho_Uh(d).$$

Kang's equation for the demand is $x=\rho_Uh(m-w_Ux)$.

## Statement 1. The criterion
*At the price $P$ the equation has exactly one solution for every $m$ if and only if $M$ is strictly increasing.*

*Solutions are the points where $M=m$.* With $x=\frac{m-d}{w_U}$ the equation says $m-d=w_U\rho_Uh(d)$, that is $M(d)=m$. Different $d$ belong to different $x$.

*$M$ is continuous and runs from minus to plus infinity.* The slope $S$ lies between two positive numbers, and the factor $\exp(-y^2/(2v))$ bounds all integrals, so $E$ and $V$ are continuous. For $d\lt d'$ the ratio $W_{d'}(y)/W_d(y)$ is a constant times $\exp(\tau_m(d'-d)D(y-P))$, which rises with $y$. So $W_{d'}$ puts relatively more weight on high $y$, and $E(d')\ge E(d)$. Also $V(d)\ge\frac{1}{T}$. For $d\ge0$ this gives $h(d)\ge-T|E(0)-P|$, so $M(d)\to\infty$ as $d\to\infty$. For $d\le0$ in the same way $h(d)\le T|E(0)-P|$, so $M(d)\to-\infty$ as $d\to-\infty$.

*The equivalence.* So $M$ takes every value. It takes each value only once exactly if it is one-to-one. A continuous one-to-one function on the line is strictly monotone, and with these limits it is strictly increasing. The converse is clear. $\blacksquare$

*If $M$ falls somewhere, there are three solutions.* Let $d_1\lt d_2$ with $M(d_1)\gt M(d_2)$, and let $m$ lie strictly between the two values. By continuity and the limits, $M=m$ has a solution to the left of $d_1$, one between $d_1$ and $d_2$, and one to the right of $d_2$.

## Statement 2. Smaller risk tolerance keeps uniqueness
*If the equation has exactly one solution for every $m$ at $\rho_U$, then also at every $\rho$ with $0\lt\rho\le\rho_U$.*

Neither $E$ nor $V$ depends on $\rho_U$. Let $d\lt d'$. If $h(d')\ge h(d)$, then $d'+w_U\rho h(d')\gt d+w_U\rho h(d)$. If $h(d')\lt h(d)$, then

$$d'-d-w_U\rho(h(d)-h(d'))\ge d'-d-w_U\rho_U(h(d)-h(d'))\gt0$$

by statement 1. So $M$ is strictly increasing at $\rho$ too. $\blacksquare$

## Statement 3. An economy with three solutions
*There are an economy, a price $P$ and a number $\rho_0$ such that for every $\rho_U\ge\rho_0$ there is an $m$ with three different solutions.*

*The economy.* Let $\rho_I=1$, $\tau_d=\tau_\varepsilon=\frac{1}{2}$, $\tau_m=1$, all three masses $\frac{1}{3}$, and for a number $n$ let

$$L=n^2,\qquad\alpha=2L^2,\qquad c=3L,\qquad P=-2L.$$

Then $T=1$, $k=1$, $v=1$, and $\rho_Ic^2=9L^2\gt8L^2=4\alpha$. The roots of $u(3L-u)=2L^2$ are $u_l=L$ and $u_h=2L$. The slopes are $\beta_l=\frac{2L^2}{4L^2}=\frac{1}{2}$ and $\beta_h=\frac{2L^2}{L^2}=2$. The tangents $L+\frac{1}{2}(u-L)$ and $2L+2(u-2L)$ meet at $u_m=\frac{5L}{3}$.

*The demand near $y=0$.* Here $z=y+2L$, so $y=0$ is the point $u_h$, where the limit stops to bind. We get

$$D=\frac{4L}{3}+y\quad\text{for }-\frac{L}{3}\le y\le0,\qquad D=\frac{4L}{3}+\frac{2y}{3}\quad\text{for }y\ge0.\qquad(2)$$

The slope is $1$ on the left and $\frac{2}{3}$ on the right. Everywhere it lies between $\frac{1}{2}$ and $1$.

*The point $d_1=\frac{4L}{3}-n$.* On $-\frac{L}{3}\le y\le0$ the exponent in (1) is

$$-\frac{y^2}{2}-\frac{(y+n)^2}{2}=-\left(y+\frac{n}{2}\right)^2-\frac{n^2}{4}.$$

This is a normal weight with the centre $-\frac{n}{2}$ and the variance $\frac{1}{2}$. Both ends of the stretch are at a distance from the centre that grows without bound with $n$, since $\frac{L}{3}=\frac{n^2}{3}$. For $y\gt0$ we have $D-d_1\ge n$, so the exponent is at most $-\frac{y^2}{2}-\frac{n^2}{2}$. For $y\lt-\frac{L}{3}$ it is at most $-\frac{y^2}{2}$ with $\frac{y^2}{2}\ge\frac{n^4}{18}$. Both are small against $-\frac{n^2}{4}$, so these parts add to the integrals of $1$, $y$ and $y^2$ only a share that goes to zero as $n$ grows, faster than any power of $n$. The factor $S^e$ is constant on the main stretch and bounded elsewhere. So

$$E(d_1)=-\frac{n}{2}+o(1),\qquad V(d_1)\to\frac{1}{2}+1=\frac{3}{2}.$$

*The point $d_2=\frac{4L}{3}+n$.* For $y\ge0$ the exponent is

$$-\frac{y^2}{2}-\frac{1}{2}\left(\frac{2y}{3}-n\right)^2=-\frac{13}{18}\left(y-\frac{6n}{13}\right)^2-\frac{9n^2}{26}.$$

This is a normal weight with the centre $\frac{6n}{13}$, far from the end $0$, and the variance $\frac{9}{13}$. For $y\lt0$ we have $D\le\frac{4L}{3}$ and so $D-d_2\le-n$, and the exponent is at most $-\frac{y^2}{2}-\frac{n^2}{2}$. This is smaller than $-\frac{9n^2}{26}$ by $\frac{2n^2}{13}$. So

$$E(d_2)=\frac{6n}{13}+o(1),\qquad V(d_2)\to\frac{9}{13}+1=\frac{22}{13}.$$

*$h$ falls.* Since $-P=2L=2n^2$ and the means are only of order $n$,

$$\frac{h(d_1)}{L}\to\frac{2}{3/2}=\frac{4}{3},\qquad\frac{h(d_2)}{L}\to\frac{2}{22/13}=\frac{13}{11}\lt\frac{4}{3}.$$

Fix $n$ so large that $h(d_1)\gt h(d_2)$. Here $d_2-d_1=2n$. So

$$M(d_2)-M(d_1)=2n-\frac{\rho_U}{3}(h(d_1)-h(d_2)),$$

which is negative for every $\rho_U\gt\frac{6n}{h(d_1)-h(d_2)}$. Let $\rho_0$ be any number above this. By the end of statement 1 there is an $m$ with three different solutions for every $\rho_U\ge\rho_0$. $\blacksquare$

*In words.* When the informed hold more, the news is better, but on the right of $y=0$ the limit no longer binds, and the informed react less strongly to news. So their holdings say less about the payout. The variance goes up from $\frac{3}{2}$ to $\frac{22}{13}$, and this outweighs the better mean.

## Example
For $n=10$, computed numerically with $e=0$, $\frac{h(d_1)}{L}=1.3000$ and $\frac{h(d_2)}{L}=1.2091$. The value of $q$ belonging to $c=3L$ is extremely small in this economy, far below anything in use. The proof shows that uniqueness can fail in the model, and not that it fails at usual values of $q$.
