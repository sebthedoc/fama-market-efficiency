# Payments for stated beliefs: with three states it can matter what the payment sees

The question comes from Marcin Pęski and Colin Stewart, Nondistortionary Belief Elicitation, arXiv:2506.12167v2, footnote 19 on page 31. The file `Main.lean` proves the theorem.

## Setting

There are three states. A belief is $p=(p_1,p_2,p_3)$ with $p_i\ge0$ and sum $1$. There are four actions with these payoffs $u$ in the three states:

$$u(a)=(0,0,0),\quad u(b)=(-24,72,-120),\quad u(c)=(-65,95,-145),\quad u(d)=(-15,65,-175).$$

After $a$ and after $b$ the person is asked for $p_1$, after $c$ for $p_2$, after $d$ for $p_3$. So $X(a)$ and $X(b)$ are $1$ in state $1$ and $0$ otherwise, $X(c)$ is $1$ in state $2$ only and $X(d)$ in state $3$ only. We write $q_x$ for the expected value of $X(x)$ under $p$, and $u(x)\cdot p$ for the expected payoff of $x$. Let $A(p)$ be the set of best actions at $p$ for $u$.

A payment $V(r,x,\theta)$ *works* if for every $p$ the pairs $(r,x)$ with the greatest expected payment are exactly the pairs $(q_x,x)$ with $x\in A(p)$.

*Theorem.*

1. Some payment with values in $[0,1]$ works.
2. No payment of the form $\alpha u(x;\theta)+(1-\alpha)V_0(r,x,X(x;\theta))$ with $0\lt\alpha\lt1$ works.

*The assumptions of the model hold.* The four payoff vectors are different, and each action is the only best one somewhere: $a$ at $(1,0,0)$, $b$ at $\left(\frac{2}{5},\frac{1}{2},\frac{1}{10}\right)$, $c$ at $(0,1,0)$ and $d$ at $\left(\frac{7}{10},\frac{3}{10},0\right)$. The payoffs of $a,b,c,d$ are there: $0,-24,-65,-15$; then $0,14.4,7,9$; then $0,72,95,65$; and $0,4.8,-17,9$.

*A fact used below.* The actions $c$ and $d$ are never both at least as good as $b$. For $c$ this means $23p_2\ge41p_1+25p_3$, and for $d$ it means $9p_1\ge7p_2+55p_3$. Together $23p_2\ge\frac{41}{9}(7p_2+55p_3)+25p_3$. As $\frac{41\cdot7}{9}\gt31$, this gives $p_2=p_3=0$, and then the first inequality gives $p_1=0$. But the sum is $1$.

## Part 1. A payment that sees the state

*The idea.* A quadratic reward makes the honest answer the best one. But its value is higher for some beliefs than for others, and this could change the choice of the action. A further payment that depends on the action and the state corrects this. It has to be found so that the difference in value between any two actions has the same sign as the difference in payoff.

For $0\le r\le1$ let the payment in points be

$$k_x\left(2rX(x;\theta)-r^2\right)+\ell_x(\theta)+40u(x;\theta),$$

with $k_a=k_b=256$, $k_c=k_d=2304$, $\ell_a=\ell_b=0$, $\ell_c=(789,-1867,725)$ and $\ell_d=(229,-91,-379)$. For other $r$ let it be $\ell_x(\theta)+40u(x;\theta)-1$. All these numbers lie between $-10000$ and $10000$. So we add $10000$ and divide by $20000$, which changes nothing in what is best, and the payment lies in $[0,1]$.

*The answer.* The expected value of $2rX-r^2$ is $2rq_x-r^2=q_x^2-(r-q_x)^2$. So after action $x$ the honest answer is the only best one among $0\le r\le1$, and it is worth

$$W_x=k_xq_x^2+\ell_x\cdot p+40u(x)\cdot p.$$

An answer outside $[0,1]$ is worth $\ell_x\cdot p+40u(x)\cdot p-1$, which is less.

*The action.* It remains to show that $W_x$ is greatest exactly for $x\in A(p)$. Since $p_1+p_2+p_3=1$, for every pair of actions except $c$ and $d$

$$W_x-W_y=\left(u(x)\cdot p-u(y)\cdot p\right)\left(40+m_{xy}\cdot p\right),\tag{1}$$

with

$$m_{ba}=(0,0,0),\qquad m_{ca}=\left(-\frac{41}{5},\frac{23}{5},-5\right),\qquad m_{cb}=(-13,19,-29),$$

$$m_{da}=\left(\frac{9}{5},-\frac{7}{5},-11\right),\qquad m_{db}=(-3,13,-35).$$

For example, for $c$ and $a$ this is the identity

$$2304p_2^2-256p_1^2+(789p_1-1867p_2+725p_3)(p_1+p_2+p_3)=(-65p_1+95p_2-145p_3)\left(-\frac{41}{5}p_1+\frac{23}{5}p_2-5p_3\right),$$

and the others are checked in the same way by comparing the six coefficients. All entries of the $m_{xy}$ are above $-40$, so the second factor in (1) is positive. So $W$ puts these pairs in the same order as $u$ does, with ties at the same places.

For $c$ and $d$ we go over $b$.

- Let $c$ be a best action. By the fact above, $d$ is then worse than $b$. So $W_d\lt W_b\le W_c$. Together with (1) for $a$ and $b$, $W_c$ is a greatest value.
- Let $c$ not be a best action. If $a$ or $b$ is better than $c$, then $W_c$ is smaller than $W_a$ or $W_b$ by (1). If only $d$ is better, then $c$ is worse than $b$ by the fact above, against the assumption. So $W_c$ is not the greatest value.

The same holds with $c$ and $d$ exchanged. For $a$ and $b$ the claim is (1) alone, since (1) covers all pairs with $a$ or $b$. This proves part 1.

## Part 2. No payment that sees only the value

Suppose such a payment works. Since $X$ takes only the values $0$ and $1$, the expected value of $V_0$ after action $x$ and answer $r$ is

$$h_x(r,q)=qV_0(r,x,1)+(1-q)V_0(r,x,0)\quad\text{with }q=q_x.$$

It depends only on $r$ and $q$, and for fixed $r$ its graph over $q$ is a straight line. Let $g_x(q)=h_x(q,q)$ be the value of the honest answer. Two things follow.

- *Equal values.* If $x$ and $y$ are both best at $p$, then $g_x(q_x)=g_y(q_y)$. For both honest pairs have the greatest expected payment, and the parts $\alpha u$ are equal.
- *Honesty.* If $x$ is best at some $p$ with $q_x=q$, then $h_x(r,q)\lt g_x(q)$ for all $r\neq q$.

At each of the following beliefs exactly the two named actions are best. One checks this with the payoffs.

| Belief | Best | Gives |
|---|---|---|
| $\left(\frac{1}{16},\frac{7}{12},\frac{17}{48}\right)$ | $a,c$ | $g_a\left(\frac{1}{16}\right)=g_c\left(\frac{7}{12}\right)$ |
| $\left(\frac{3}{16},\frac{7}{12},\frac{11}{48}\right)$ | $b,c$ | $g_c\left(\frac{7}{12}\right)=g_b\left(\frac{3}{16}\right)$ |
| $\left(\frac{3}{16},\frac{17}{32},\frac{9}{32}\right)$ | $a,b$ | $g_b\left(\frac{3}{16}\right)=g_a\left(\frac{3}{16}\right)$ |
| $\left(\frac{9}{16},\frac{11}{32},\frac{3}{32}\right)$ | $a,b$ | $g_a\left(\frac{9}{16}\right)=g_b\left(\frac{9}{16}\right)$ |
| $\left(\frac{9}{16},\frac{19}{48},\frac{1}{24}\right)$ | $b,d$ | $g_b\left(\frac{9}{16}\right)=g_d\left(\frac{1}{24}\right)$ |
| $\left(\frac{11}{16},\frac{13}{48},\frac{1}{24}\right)$ | $a,d$ | $g_d\left(\frac{1}{24}\right)=g_a\left(\frac{11}{16}\right)$ |

So

$$g_a\left(\frac{1}{16}\right)=g_a\left(\frac{3}{16}\right)\qquad\text{and}\qquad g_a\left(\frac{9}{16}\right)=g_a\left(\frac{11}{16}\right),$$

and $a$ is best at beliefs with each of these four values of $q$.

*The answer $\frac{3}{16}$.* At $q=\frac{1}{16}$ it is not honest, so $h_a\left(\frac{3}{16},\frac{1}{16}\right)\lt g_a\left(\frac{1}{16}\right)=g_a\left(\frac{3}{16}\right)=h_a\left(\frac{3}{16},\frac{3}{16}\right)$. So the line $h_a\left(\frac{3}{16},\cdot\right)$ rises. By honesty at $q=\frac{9}{16}$,

$$g_a\left(\frac{9}{16}\right)\gt h_a\left(\frac{3}{16},\frac{9}{16}\right)\gt h_a\left(\frac{3}{16},\frac{3}{16}\right)=g_a\left(\frac{3}{16}\right).$$

*The answer $\frac{9}{16}$.* At $q=\frac{11}{16}$ it is not honest, so $h_a\left(\frac{9}{16},\frac{11}{16}\right)\lt g_a\left(\frac{11}{16}\right)=h_a\left(\frac{9}{16},\frac{9}{16}\right)$. So the line $h_a\left(\frac{9}{16},\cdot\right)$ falls. By honesty at $q=\frac{3}{16}$,

$$g_a\left(\frac{3}{16}\right)\gt h_a\left(\frac{9}{16},\frac{3}{16}\right)\gt h_a\left(\frac{9}{16},\frac{9}{16}\right)=g_a\left(\frac{9}{16}\right).$$

The two results contradict each other. $\blacksquare$

## Remarks

*What was not used.* Part 2 does not use the value of $\alpha$, nor that $V_0$ is bounded, nor that $V_0$ is the same rule after different actions. So neither the scale of the payoffs nor the size of the reward plays a role.

*If a whole belief is reported.* This is on paper only and is another model. Let the report be a belief, and let the reports with the right expected value of $X(x)$ be the best ones after a best action $x$. In part 1 use the payment above at the expected value of $X(x)$ under the report. In part 2 the expected reward still depends only on the report and on $q$ and is a straight line in $q$. The equal values hold as before, and the argument goes through with one report whose value is $\frac{3}{16}$ and one whose value is $\frac{9}{16}$.
