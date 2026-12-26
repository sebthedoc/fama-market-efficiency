# Formulas for the equations of a model of herding

The questions are on page 1471 and in footnote 13 on page 1476 of Kenneth A. Froot, David S. Scharfstein and Jeremy C. Stein, Herd on the Street, Journal of Finance 47(4), 1992. The Lean files are [Main.lean](Main.lean) and [Main_closed_form.lean](Main_closed_form.lean) for the first question, and [Crossing.lean](Crossing.lean) and [Crossing_radicals.lean](Crossing_radicals.lean) for the second. This text gives the same proofs in words.

# First question: the four trading equations

There are $n_a\ge0$ speculators who know $a$ and $n_b\ge0$ who know $b$, not both numbers $0$. The numbers may be any real numbers. Let $0\lt\alpha\le1$ and $\beta=1-2\alpha$, so $-1\le\beta\lt1$. The variances of $a$, $b$ and the random orders are $\sigma_a^2$, $\sigma_b^2$ and $\sigma_\varepsilon^2$, all positive. The equations (10) to (13) of the article are, for $i=a,b$,

$$
\delta_i=\frac{4\alpha}{\lambda_1(n_i+2)-\lambda_2(n_i+1)\beta},\qquad\lambda_1=\frac{2N}{S+4\sigma_\varepsilon^2},\qquad\lambda_2=\frac{2N}{S+2\sigma_\varepsilon^2},
$$

where $N=n_a\delta_a\sigma_a^2+n_b\delta_b\sigma_b^2$ and $S=n_a^2\delta_a^2\sigma_a^2+n_b^2\delta_b^2\sigma_b^2$.

*Theorem 1.* There is exactly one solution with $\delta_a,\delta_b,\lambda_1,\lambda_2\gt0$.

## Step 1: one unknown

Let all four be positive and put $t=\frac{\lambda_2}{\lambda_1}$. Then $t=\frac{S+4\sigma_\varepsilon^2}{S+2\sigma_\varepsilon^2}$, so $1\lt t\lt2$, and

$$
S=\frac{2\sigma_\varepsilon^2(2-t)}{t-1},\qquad S+4\sigma_\varepsilon^2=\frac{2\sigma_\varepsilon^2t}{t-1}.
$$

Let $D_i(t)=(n_i+2)-t(n_i+1)\beta$. The first equation says $\delta_i=\frac{4\alpha}{\lambda_1D_i(t)}$, so $D_i(t)\gt0$. Put

$$
A=\frac{n_a\sigma_a^2}{D_a(t)}+\frac{n_b\sigma_b^2}{D_b(t)},\qquad B=\frac{n_a^2\sigma_a^2}{D_a(t)^2}+\frac{n_b^2\sigma_b^2}{D_b(t)^2}.
$$

Then $N=\frac{4\alpha A}{\lambda_1}$ and $S=\frac{16\alpha^2B}{\lambda_1^2}$. The equation for $\lambda_1$ and the value of $S$ give

$$
\lambda_1^2=\frac{4\alpha(t-1)A}{\sigma_\varepsilon^2t}=\frac{8\alpha^2(t-1)B}{\sigma_\varepsilon^2(2-t)}.\qquad(1)
$$

So $(2-t)A=2\alpha tB$. Let $u_i(t)=(n_i+2)-(n_i+1)t$. Multiplying out shows

$$
(2-t)D_i(t)-2\alpha n_it=u_i(t)(2-\beta t).
$$

For $1\lt t\lt2$ the factor $2-\beta t$ is positive, because $\beta\lt1$. So the condition is

$$
G(t)=\frac{n_a\sigma_a^2u_a(t)}{D_a(t)^2}+\frac{n_b\sigma_b^2u_b(t)}{D_b(t)^2}=0,\qquad1\lt t\lt2,\qquad D_a(t),D_b(t)\gt0.\qquad(2)
$$

Conversely, let $t$ satisfy (2). Then the two values in (1) are equal and positive. With the positive root $\lambda_1$, with $\lambda_2=t\lambda_1$ and $\delta_i=\frac{4\alpha}{\lambda_1D_i(t)}$, all four equations hold. So solutions with four positive numbers and roots of (2) belong to each other one to one.

## Step 2: groups of equal size, or one group

If $n_a=n_b=n$ or if one number is $0$ and the other is $n$, all terms of $G$ that are not $0$ have the factor $u(t)=(n+2)-(n+1)t$. So $t=\frac{n+2}{n+1}$ is the only root. There $D=2\alpha(n+2)$ for this group. If $n_b=0$, then $D_b(t)=2-t\beta\gt0$ too. For equal groups (1) gives

$$
\lambda_1^2=\frac{2n(\sigma_a^2+\sigma_b^2)}{\sigma_\varepsilon^2(n+2)^2},\qquad\delta_a=\delta_b=\frac{2}{(n+2)\lambda_1}=\sqrt{\frac{2\sigma_\varepsilon^2}{n(\sigma_a^2+\sigma_b^2)}}.
$$

Here $\alpha$ has dropped out. For one group put $\sigma_b^2=0$ in the formulas for $\lambda_1$ and $\delta_a$.

## Step 3: groups of different size, a root exists

Let $n_a\gt n_b\gt0$ and $t_i=\frac{n_i+2}{n_i+1}$, so $1\lt t_a\lt t_b\lt2$. We have $u_i\gt0$ below $t_i$ and $u_i\lt0$ above. Hence $G\gt0$ up to $t_a$ and $G\lt0$ from $t_b$ on, wherever $D_a$ and $D_b$ are positive. All roots lie between $t_a$ and $t_b$.

We have $D_i(t_i)=2\alpha(n_i+2)\gt0$. Each $D_i$ is a straight line with $D_i(1)=1+2\alpha(n_i+1)\gt0$. So $D_b\gt0$ on the whole range from $t_a$ to $t_b$, and $D_a(t_a)\gt0$. If $D_a(t_b)\gt0$, then $G$ is continuous on the range and changes its sign. If not, $D_a$ falls to $0$ at some $t_p$ with $t_a\lt t_p\le t_b$. There $u_a\lt0$, so $G$ falls without bound as $t$ rises to $t_p$. In both cases there is a root.

## Step 4: there is only one root

*Let $\alpha\gt\frac{1}{2}$.* Then $\beta\lt0$. The slope of $\frac{u_i}{D_i^2}$ is

$$
-\frac{(n_i+1)(D_i-2\beta u_i)}{D_i^3},\qquad D_i-2\beta u_i=(n_i+2)(1-2\beta)+\beta(n_i+1)t.
$$

For $t\lt2$ the last sum is more than $(n_i+2)-2\beta(n_i+2)+2\beta(n_i+1)=(n_i+2)-2\beta\gt0$. So both terms of $G$ fall strictly, and $G$ has at most one root.

*Let $\alpha\le\frac{1}{2}$.* Then $\beta\ge0$. Between $t_a$ and $t_b$ the equation $G=0$ says

$$
n_a\sigma_a^2(-u_a(t))\left(\frac{D_b(t)}{D_a(t)}\right)^2=n_b\sigma_b^2u_b(t).
$$

The right side is positive and falls strictly. On the left $-u_a$ is positive and rises strictly. The quotient does not fall, since for $t_1\lt t_2$

$$
D_b(t_2)D_a(t_1)-D_b(t_1)D_a(t_2)=(t_2-t_1)\beta(n_a-n_b)\ge0.
$$

So the two sides are equal at most once. This proves Theorem 1. $\blacksquare$

## Step 5: the formula for groups of different size

Multiply $G$ by $D_a^2D_b^2$. This gives

$$
P(t)=n_a\sigma_a^2u_a(t)D_b(t)^2+n_b\sigma_b^2u_b(t)D_a(t)^2=c_3t^3+c_2t^2+c_1t+c_0.
$$

Here $c_3=-\beta^2(n_a+1)(n_b+1)\left(n_a\sigma_a^2(n_b+1)+n_b\sigma_b^2(n_a+1)\right)$.

*If $\alpha=\frac{1}{2}$*, then $\beta=0$, both $D_i$ are constant, and $t=-\frac{c_0}{c_1}$.

*If $\alpha\ne\frac{1}{2}$*, then $c_3\lt0$. The root $t$ of (2) is the smallest real root of $P$. Indeed, for $s\le t_a$ both $u_a(s)$ and $u_b(s)$ are at least $0$ and $u_b(s)\gt0$. So $P(s)\ge0$, and $P(s)=0$ would need $D_a(s)=0$ and also $u_a(s)D_b(s)=0$. That cannot be, because $D_a$ and $D_b$ have no common zero and $D_a(t_a)\gt0$. Between $t_a$ and $t$ both $D_i$ are positive, as they are straight lines and positive at $1$ and at $t$. So a root of $P$ there would be a second root of (2). Put

$$
p=\frac{3c_3c_1-c_2^2}{3c_3^2},\qquad q=\frac{2c_2^3-9c_3c_2c_1+27c_3^2c_0}{27c_3^3},\qquad\Delta=\frac{q^2}{4}+\frac{p^3}{27}.
$$

If $\Delta\gt0$, there is only one real root. With real cube roots, Cardano's formula says

$$
t=-\frac{c_2}{3c_3}+\sqrt[3]{-\frac{q}{2}+\sqrt{\Delta}}+\sqrt[3]{-\frac{q}{2}-\sqrt{\Delta}}.
$$

If $\Delta\le0$ and $p\lt0$, the smallest root is, by Viète's formula,

$$
t=-\frac{c_2}{3c_3}+2\sqrt{-\frac{p}{3}}\cos\left(\frac{1}{3}\arccos\left(\frac{3q}{2p}\sqrt{-\frac{3}{p}}\right)-\frac{4\pi}{3}\right).
$$

If $\Delta\le0$ and $p=0$, then $q=0$ and $t=-\frac{c_2}{3c_3}$. The four quantities are $\lambda_1$ from (1), $\lambda_2=t\lambda_1$ and $\delta_i=\frac{4\alpha}{\lambda_1D_i(t)}$.

*An order is really best.* The gain of a speculator is a quadratic function of the own order. Its second derivative is $-\frac{\lambda_1}{2}(2-\beta t)$, which is negative. This remark is on paper only.

## Solutions that are not all positive (by computation only)

Let $n_a=20$, $n_b=1$, $\alpha=\frac{3}{100}$, $\sigma_a^2=1$, $\sigma_b^2=4$ and $\sigma_\varepsilon^2=1$. The cubic has three roots between $1$ and $2$:

| $\frac{\lambda_2}{\lambda_1}$ | $\delta_a$ | $\delta_b$ | $\lambda_1$ | $\lambda_2$ |
|---|---|---|---|---|
| $1.0579$ | $0.284$ | $0.313$ | $0.379$ | $0.401$ |
| $1.3568$ | $-0.065$ | $0.692$ | $0.386$ | $0.524$ |
| $1.4789$ | $-0.022$ | $0.706$ | $0.774$ | $1.145$ |

In the last two the speculators who know $a$ trade against their news, because each expects the others to do so. All four equations hold. So "positive" cannot be left out of Theorem 1.

# Second question: chartists

Now $x$ speculators are chartists, who know something without any link to the value, and $m=n-x$ know the value. Let $\frac{n}{2}\lt x\lt n$ and $0\lt\alpha\lt\frac{1}{2}$. With fewer chartists none of them trades, by the article. The variances are $\sigma_v^2$, $\sigma_c^2$ and $\sigma_\varepsilon^2$. The equations (15) and (17) to (19) are

$$
\delta_v=\frac{4\alpha}{\lambda_1(m+2)-\lambda_2(m+1)\beta},\qquad x=\frac{2\lambda_1-\lambda_2\beta}{\lambda_2\beta-\lambda_1},
$$

$$
\lambda_1=\frac{2m\delta_v\sigma_v^2}{S+4\sigma_\varepsilon^2},\qquad\lambda_2=\frac{2m\delta_v\sigma_v^2}{S+2\sigma_\varepsilon^2},\qquad S=m^2\delta_v^2\sigma_v^2+x^2\delta_c^2\sigma_c^2.
$$

*Theorem 2.* In every solution with positive $\delta_v,\delta_c,\lambda_1,\lambda_2$ the difference $EU_v-EU_c$ has the same sign as

$$
C(x)=2\alpha(x+1)(2x^2-2nx+n^2+2n)-(n-x)(2x-n).
$$

## Step 6: the gains

The second equation gives $\lambda_2\beta=\lambda_1\frac{x+2}{x+1}$. Put this into the first:

$$
\delta_v\lambda_1=\frac{4\alpha(x+1)}{x-m}.\qquad(3)
$$

By (5) and (16) of the article the expected gains are

$$
EU_v=\delta_v^2\sigma_v^2\left(\frac{\alpha}{\delta_v}+\frac{m(\lambda_2\beta-\lambda_1)}{4}\right),\qquad EU_c=\delta_c^2\sigma_c^2\cdot\frac{x(\lambda_2\beta-\lambda_1)}{4}.
$$

Here $\lambda_2\beta-\lambda_1=\frac{\lambda_1}{x+1}$, and by (3) $\frac{\alpha}{\delta_v}=\frac{\lambda_1(x-m)}{4(x+1)}$. So both brackets are equal:

$$
EU_v=\frac{\lambda_1x}{4(x+1)}\delta_v^2\sigma_v^2,\qquad EU_c=\frac{\lambda_1x}{4(x+1)}\delta_c^2\sigma_c^2.
$$

Hence $EU_v\gt EU_c$ exactly if $S\lt(m^2+x^2)\delta_v^2\sigma_v^2$, and the same with the signs turned.

## Step 7: the cubic

Let $k=1+2\alpha(x+1)$. As in Step 1, with $t=\frac{\lambda_2}{\lambda_1}=\frac{x+2}{(x+1)\beta}$,

$$
S=\frac{2(x-4\alpha(x+1))}{k}\sigma_\varepsilon^2,\qquad S+4\sigma_\varepsilon^2=\frac{2(x+2)}{k}\sigma_\varepsilon^2.
$$

The equation for $\lambda_1$, multiplied by $\delta_v$, gives with (3)

$$
\delta_v^2\sigma_v^2=\frac{\delta_v\lambda_1(S+4\sigma_\varepsilon^2)}{2m}=\frac{4\alpha(x+1)(x+2)}{m(x-m)k}\sigma_\varepsilon^2.
$$

So $EU_v\gt EU_c$ says

$$
m(x-m)(x-4\alpha(x+1))\lt2\alpha(x+1)(x+2)(m^2+x^2).
$$

All variances have dropped out. Put $m=n-x$ and bring everything to one side:

$$
0\lt2\alpha(x+1)\left((x+2)(m^2+x^2)+2m(x-m)\right)-xm(x-m).
$$

The large bracket is $x(2x^2-2nx+n^2+2n)$, and so the right side is $xC(x)$. This proves Theorem 2. Multiplied out, $C$ is

$$
C(x)=4\alpha x^3+(2-4\alpha(n-1))x^2+(2\alpha n^2-3n)x+2\alpha n(n+2)+n^2.
$$

$\blacksquare$

## Step 8: the roots

$C(0)=2\alpha n(n+2)+n^2\gt0$, and $C(x)$ falls without bound as $x$ falls. So $C$ has a negative root and at most two positive ones. At $x=\frac{n}{2}$ and at $x=n$ the second part of $C$ is $0$ and the first is positive. So if $C$ is negative somewhere between them, there are exactly two roots between $\frac{n}{2}$ and $n$.

Solved for $\alpha$, the equation $C(x)=0$ says

$$
\alpha=\frac{(n-x)(2x-n)}{2(x+1)(2x^2-2nx+n^2+2n)}.
$$

For $\frac{n}{2}\lt x\lt n$ this is between $0$ and $\frac{1}{4}$. For $n=20$ its largest value is about $0.00593$, near $x=13.6$. So the gains cross for $\alpha=\frac{1}{1000}$ and not for $\alpha=\frac{1}{100}$, as Figures 4 and 3 of the article show.

*The formula.* Write $C(x)=c_3x^3+c_2x^2+c_1x+c_0$ and form $p$ and $q$ as in Step 5. If $p\lt0$ and $-4p^3-27q^2\ge0$, the roots are

$$
x_j=-\frac{c_2}{3c_3}+2\sqrt{-\frac{p}{3}}\cos\left(\frac{1}{3}\arccos\left(\frac{3q}{2p}\sqrt{-\frac{3}{p}}\right)-\frac{2\pi j}{3}\right),\qquad j=0,1,2,
$$

and $x_2\lt x_1\lt x_0$ if the last inequality is strict.

*On paper only.* If $C$ has two roots between $\frac{n}{2}$ and $n$, it has three different real roots. Then $p\lt0$ and $-4p^3-27q^2\gt0$, the negative root is $x_2$, and the two are $x_1$ and $x_0$. And at each root $x$ in this range there is an equilibrium in which chartists trade: the equation $C(x)=0$ says that $m(x-m)(x-4\alpha(x+1))=2\alpha(x+1)(x+2)(m^2+x^2)\gt0$, so the value of $S$ in Step 7 is positive. The formulas above then give positive $\lambda_1$, $\lambda_2$, $\delta_v$, and $\delta_c$ from $\delta_c^2\sigma_c^2=\delta_v^2\sigma_v^2$.

*Not every root is a resting point (by computation only).* The article asks in addition that nobody gains by changing sides. Let $n=20$ and all variances $1$. At the larger root both kinds gain the same, and we compare with what a chartist gets who changes sides:

| $\alpha$ | larger root | gain of both | gain after the change |
|---|---|---|---|
| $0.001$ | $19.10$ | $0.000332$ | $0.000245$ |
| $0.004$ | $16.51$ | $0.001605$ | $0.001618$ |
| $0.005$ | $15.49$ | $0.002230$ | $0.002412$ |

For $\alpha=0.001$, the case of Figure 4, the change does not pay. In the other two it does.
