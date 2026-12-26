# A reserve requirement under which the interest rate swings for ever

The conjecture is on page 1511 of Jean Tirole, Asset Bubbles and Overlapping Generations, Econometrica 53(6), 1985. It says that Propositions 4 to 6, proved there for Cobb-Douglas utility, hold for more general utilities. The Lean file is [Main.lean](Main.lean). This text gives the same proof in words.

## The economy

Each generation is twice as large as the one before, $n=1$. A young person earns the wage, consumes $x$ and saves the rest. In old age the person consumes $c$, the savings with their return. All amounts are for each worker. With capital $k$ firms produce $f(k)=81k^{1/3}$. So

$$
r=f'(k)=27k^{-2/3},\qquad w=f(k)-kf'(k)=54k^{1/3}.
$$

The utility is $115\log x+V(c)$. The function $V$ is $\frac{575}{3}\log c$ up to $c=\frac{415}{4}$, then $\log\left(c-\frac{11869}{115}\right)$ up to $c=110$, then $\frac{1150}{71}\log c$, with constants added so that $V$ is continuous. Its slope is continuous too: it is $\frac{460}{249}$ at $\frac{415}{4}$ and $\frac{115}{781}$ at $110$ from both sides. The slope falls strictly. So $V$ is strictly concave.

Young people hold capital, gold, and perhaps other assets without a use. At least the share $\xi=\frac{4}{5}$ of the savings must be gold. Let $g_t$ be the gold held by each young person in period $t$. If there is nothing but capital and gold, the equations (23) to (26) of the article say:

- savings are capital for the next period and gold, $s_t=2k_{t+1}+g_t$,
- savings are best for the return $R_t=\frac{1}{5}(1+r_{t+1})+\frac{4}{5}\cdot\frac{2g_{t+1}}{g_t}$,
- gold pays at most what capital pays, $\frac{2g_{t+1}}{g_t}\le1+r_{t+1}$,
- $g_t\ge\frac{4}{5}s_t$, with equality if gold pays less than capital.

*Theorem.* With $k_t=\frac{27}{8},1,\frac{27}{8},1,\ldots$ and $g_t=8,27,8,27,\ldots$ all these conditions hold in every period. The interest rate is $12,27,12,27,\ldots$ and does not converge.

## Step 1: how much people save

For the wage $w$ and the return $R$ on savings, the best savings are

$$
s(w,R)=\min\left\lbrace\frac{5w}{8},\max\left\lbrace\frac{w+11869/R}{116},\frac{10w}{81}\right\rbrace\right\rbrace.
$$

The utility $115\log(w-s)+V(Rs)$ is strictly concave in $s$. So the one best $s$ is where $\frac{115}{w-s}=RV'(Rs)$. On the three pieces of $V$ this gives $s=\frac{5w}{8}$, $s=\frac{w+11869/R}{116}$ and $s=\frac{10w}{81}$. The first holds if $Rw\le166$, the second if $166\le Rw\le891$, and the third if $Rw\ge891$. This is the formula above.

Savings rise with the wage at a rate between $0$ and $1$. So consumption when young and consumption when old both rise with the wage: both goods are normal. Savings never rise with $R$, and on the middle piece they fall.

## Step 2: the swing

*Wage 81.* Here $k_t=\frac{27}{8}$ and the next capital is $1$, so $r_{t+1}=27$. The return is

$$
R=\frac{1}{5}\cdot28+\frac{4}{5}\cdot\frac{2\cdot27}{8}=\frac{28}{5}+\frac{27}{5}=11.
$$

Since $Rw=891$, savings are $\frac{810}{81}=10=2\cdot1+8$. Gold is $\frac{4}{5}$ of this. Gold pays $\frac{54}{8}=6.75$ and capital $28$.

*Wage 54.* Here $k_t=1$ and the next capital is $\frac{27}{8}$, so $r_{t+1}=12$. The return is

$$
R=\frac{1}{5}\cdot13+\frac{4}{5}\cdot\frac{2\cdot8}{27}=\frac{13}{5}+\frac{64}{135}=\frac{83}{27}.
$$

Since $Rw=166$, savings are $\frac{270}{8}=\frac{135}{4}=2\cdot\frac{27}{8}+27$. Gold is $\frac{4}{5}$ of this. Gold pays $\frac{16}{27}$ and capital $13$.

All conditions hold in both kinds of period, and the two alternate for ever. $\blacksquare$

## Step 3: the assumptions of the article

*Production.* $f(0)=0$, $f'(0)=\infty$, and $f'$ is positive, smooth and falling.

*One steady state without gold.* Write $k=z^3$. Then $w=54z$ and $R=1+\frac{27}{z^2}$. The condition is $s(w,R)=2z^3$. Divide by $z^3$. Each of the three expressions in the formula for $s$ becomes strictly falling in $z$, because $\frac{w}{z^3}=\frac{54}{z^2}$ and $\frac{1}{Rz^3}=\frac{1}{z(z^2+27)}$ fall. So the minimum and maximum of them fall too, and there is only one solution. It is $z^2=\frac{10}{3}$: there $Rw\ge891$ and $\frac{10w}{81}=\frac{20z}{3}=2z^3$. The interest rate is $\frac{27}{z^2}=8.1\gt1=n$. The critical requirement of the article is then $0$, and part (b) of Proposition 4 applies to every requirement.

*One steady state in which the requirement binds.* If gold grows as fast as the economy, the return is $R=\frac{1}{5}\left(1+\frac{27}{z^2}\right)+\frac{8}{5}$, and the condition is $\frac{1}{5}s(w,R)=2z^3$. The same argument gives one solution, since $Rz^3$ rises. It lies between $z=1$ and $z=2$, so its interest rate is above $\frac{27}{4}\gt n$. This is the value to which part (b) says that the interest rate converges.

*Condition (7).* It asks that for each wage the equation $s(w,1+f'(k))=2k+a$ has at most one solution $k$, and that the solution moves in the right direction. It is enough that $s(w,1+f'(k))-2k$ falls strictly in $k$. Let $w\ge54$. For $z\le1.3$ we have $Rw\ge891$, so savings do not depend on $k$. For $z\ge1.3$ only the middle piece depends on $k$, and its slope in $z$ is

$$
\frac{11869}{116}\cdot\frac{54z}{(z^2+27)^2}\lt6z^2,
$$

the slope of $2z^3$. At $z=1.3$ the two sides are about $8.7$ and $10.1$, and their ratio falls in $z$. So (7) holds for all wages from $54$ on. For low wages it can fail in this economy.

*Curvature.* $cV'(c)$ never rises and $c^{192}V'(c)$ never falls, so $-\frac{cV''(c)}{V'(c)}$ lies between $1$ and $192$ wherever $V''$ exists.

## Remarks (on paper or by computation only)

$V''$ jumps at $\frac{415}{4}$ and $110$. The swing uses only the values and slopes of $V$ at these two points, so the joins can be smoothed around them.

There are utilities that are not a sum of two parts, have the same swing, and meet condition (7) at every wage. One of them was checked by a program for $320$ wages between $0.001$ and $100000$.

If savings never fall with the return, nothing is refuted here.
