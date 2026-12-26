# A reserve requirement under which the interest rate swings for ever

The conjecture is on page 1511 of Jean Tirole, Asset Bubbles and Overlapping Generations, Econometrica 53(6), 1985. It says that Propositions 4 to 6, proved there for Cobb-Douglas utility, hold for more general utilities. The Lean files are [AllWages.lean](AllWages.lean) and [Main.lean](Main.lean). Steps 1 to 3 treat the simpler utility of Main.lean. It meets every assumption of the article, except that its condition (7) is shown only for wages from $54$ on. Step 4 changes the utility where the equilibrium never goes, so that (7) holds at every wage. That is the economy of AllWages.lean.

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

## Step 4: another utility, with (7) at every wage

*The utility.* Put

$$
q(x)=\min\left(\frac{55x}{3},\max\left(\frac{11869}{115}+\frac{11x}{115},\frac{110x}{71}\right)\right).
$$

This is the consumption when old that goes with $x$ when the return is $11$: on each of the three pieces $\frac{115}{x}=11V'(q(x))$. The function $q$ is continuous, consists of three straight pieces and rises strictly from $0$ to infinity. Let

$$
H(x)=\int_1^x\frac{11}{q(t)}dt,\qquad L(x,c)=H(x)+\log c,\qquad J(x)=L(x,q(x)).
$$

$J$ rises strictly and takes every real value once. Let $F$ be the function with $F(J(x))=115\log x+V(q(x))$. The new utility is

- $115\log x+V(c)$ for $c\le q(x)$,
- $F(L(x,c))$ for $c\ge q(x)$.

*It is strictly concave and rises in both amounts.* Write $T(c)=cV'(c)$, which is positive and never rises. Along the curve the slope of $115\log x+V(q(x))$ in $x$ is

$$
\frac{115}{x}+V'(q)q'=T(q)\left(\frac{11}{q}+\frac{q'}{q}\right)=T(q)J'(x).
$$

So $F'(J(x))=T(q(x))$. It is positive and never rises, so $F$ is increasing and concave. $L$ is strictly concave, because $\frac{11}{q}$ falls. Hence both formulas are strictly concave. On the curve they have the same value and the same slopes, $\frac{115}{x}$ and $V'(q(x))$. Now go along any straight segment. It meets the curve in finitely many points or runs along a piece of it. The slope along the segment is continuous and falls strictly on every part. So the utility is strictly concave on the segment.

*Savings.* The best savings are now $s(w,\min(R,11))$, with the $s$ of Step 1. For $R\le11$ the condition $\frac{115}{x}=RV'(Rs)$ gives $V'(Rs)\ge V'(q(x))$, so $Rs\le q(x)$ and the first formula applies. For $R\gt11$ the savings $s$ are those for the return $11$, so $11s=q(x)$ and $Rs\gt q(x)$. There the second formula gives the ratio of the two slopes $\frac{11c}{q(x)}$, which is $R$ at $c=Rs$. This is the condition for a best choice, and by strict concavity there is no other. Both goods stay normal.

*Condition (7) at every wage.* For $z^2\le2.7$ the return $1+\frac{27}{z^2}$ is at least $11$, so savings do not depend on $k=z^3$. For larger $z$ the estimate of Step 3 holds, since $z\gt1.3$, and it did not use the wage. So $s-2k$ falls strictly in $k$ for every $w\gt0$.

*What stays the same.* The returns in the swing are $11$ and $\frac{83}{27}$, so savings are the same there, and Step 2 holds as it stands. In the steady state without gold the return is $9.1$. The products $z^3\min(R,11)$ rise in $z$ as before, so there is still only one steady state of each kind. The one with a binding requirement still lies between $z=1$ and $z=2$, where $R\le7.2$. $\blacksquare$

*Curvature.* The ratio of the slopes is $\frac{115}{xV'(c)}$ below the curve and $\frac{11c}{q(x)}$ above it. A rise of $x$ by one percent lowers it by one percent below the curve and by between about $\frac{1}{192}$ and one percent above it. A rise of $c$ by one percent raises it by between $1$ and $192$ percent below the curve and by one percent above it. So the curvature is bounded above and away from zero. This is not in Lean for the new utility.

## Remarks (on paper only)

$V''$ jumps at $\frac{415}{4}$ and $110$. The swing uses only the values and slopes of $V$ at these two points, so the joins can be smoothed around them. The second derivatives of the utility of Step 4 also jump on the curve $c=q(x)$.

If savings never fall with the return, nothing is refuted here.
