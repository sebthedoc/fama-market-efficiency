# A common shock that makes three messages better than pass or fail

The question comes from Nicolas Inostroza and Alessandro Pavan, Adversarial Coordination and Public Information Design, Theoretical Economics 20, 2025, page 788, footnote 29. They conjecture that Theorems 2\* and 3\* extend to signals that are not independent given $\theta$. This text gives an example in which both fail. The file `Main.lean` proves it, except for the three conditions named at the end.

## Setting

The state $\theta$ is uniform on $[-1,2]$, and $y$ is $0$ or $1$ with the chance $\frac{1}{2}$ each, independent of $\theta$. The policymaker sees $(\theta,y)$. Investors see neither. Given $(\theta,y)$ their signals are independent with the density

$$
p(x|\theta,y)=q\varphi(x-10)+(1-q)\varphi(x+10),\qquad q=q(\theta,y)=\frac{1}{3}+\frac{y}{3}+e\theta,
$$

where $\varphi$ is the standard normal density and $0\le e\le\frac{1}{100}$. The mass of investors in a set $I$ of signals is $A=\int_Ip(x|\theta,y)dx$. The bank survives if $A\gt1-\theta$. Investing pays $\frac{49}{100}$ if it survives and $-\frac{51}{100}$ if not.

A test sends message $s$ with a probability $w_s(\theta,y)$, and these add up to $1$. After a message the investors are found in rounds. In round 0 nobody invests. In the next round those invest who gain strictly even if only the investors of the round before invest. The union of the rounds is the lowest investment that the message can lead to. The test has *perfect coordination* if after each message this is everybody or nobody. If a message is sent with the weight $w$ and the set $I$ invests, an investor with the signal $x$ gains, up to a positive factor,

$$
\varphi(x-10)J_+(w,I)+\varphi(x+10)J_-(w,I),
$$

$$
J_{\pm}(w,I)=\sum_y\int_{-1}^2u(\theta,y)k_{\pm}(\theta,y)w(\theta,y)d\theta,\qquad k_+=q,\quad k_-=1-q,
$$

where $u$ is the payoff $\frac{49}{100}$ or $-\frac{51}{100}$ when $I$ invests. For $I$ empty the bank survives exactly when $\theta\gt1$. We write $J_\pm(w)$ for this case.

## Step 1. Three messages save every bank that can be saved

If $\theta\le0$ the bank fails even if all invest, since $A\le1\le1-\theta$. The test sends "fail" there. For $\theta\gt0$ it sends "first pass" if $\theta\gt1$ and $y=1$, or if $\theta\le1$ and $y=0$, and "second pass" in the other cases.

*Fail.* The bank never survives, so nobody invests.

*First pass, first round.* We have

$$
J_+=-\frac{51}{100}\left(\frac{1}{3}+\frac{e}{2}\right)+\frac{49}{100}\left(\frac{2}{3}+\frac{3e}{2}\right)=\frac{47}{300}+\frac{48e}{100},
$$

$$
J_-=-\frac{51}{100}\left(\frac{2}{3}-\frac{e}{2}\right)+\frac{49}{100}\left(\frac{1}{3}-\frac{3e}{2}\right)=-\frac{53}{300}-\frac{48e}{100}.
$$

So $J_+\gt0$ and $2J_++J_-\gt0$. For $x\ge1$ the ratio of $\varphi(x-10)$ to $\varphi(x+10)$ is $e^{20x}$ (here $e$ is the base of the natural logarithm), which is more than $2$. All investors with $x\ge1$ therefore gain in the first round.

*First pass, second round.* By the inequality of Chebyshev a normal variable with mean $10$ and variance $1$ is at least $1$ with a probability of at least $\frac{80}{81}$. For $\theta$ in $(0,1]$ the message means $y=0$, and then $q\ge\frac{1}{3}$. So the mass of investors is at least $\frac{80}{243}\gt\frac{3}{10}$, and the bank survives for $\theta\gt\frac{7}{10}$. With these investors in, the payoffs satisfy

$$
J_-\ge-\frac{51}{100}\int_0^{7/10}\left(\frac{2}{3}-e\theta\right)d\theta+\frac{49}{100}\int_{7/10}^1\left(\frac{2}{3}-e\theta\right)d\theta+\frac{49}{100}\int_1^2\left(\frac{1}{3}-e\theta\right)d\theta=\frac{7}{300}-\frac{147e}{200}\gt0 ,
$$

and $J_+$ is at least its value in the first round, which is positive. So everybody gains, and all invest. Then $A=1\gt1-\theta$ for $\theta\gt0$, and the bank survives.

*Second pass.* The roles are swapped. In the first round $J_-=\frac{47}{300}-\frac{48e}{100}\gt0$ and $J_+=-\frac{53}{300}+\frac{48e}{100}$, so $2J_-+J_+\gt0$, and all investors with $x\le-1$ gain. For $\theta$ in $(0,1]$ the message means $y=1$, where $1-q\ge\frac{1}{3}-e\ge\frac{32}{100}$. Their mass is at least $\frac{80}{81}\cdot\frac{32}{100}\gt\frac{3}{10}$, and the bank survives for $\theta\gt\frac{7}{10}$. In the second round $J_+\ge\frac{7}{300}+\frac{147e}{200}\gt0$ and $J_-$ is still positive. So all invest.

The test has perfect coordination, and the bank fails exactly when $\theta\le0$.

## Step 2. One pass message convinces nobody

Suppose a message is sent for almost all $\theta$ in $(0,1)$ and both $y$. We have $k_+(\theta,0)+k_+(\theta,1)=1+2e\theta$ and $k_-(\theta,0)+k_-(\theta,1)=1-2e\theta$. The most hopeful case is that the message is also sent for all $\theta\gt1$ and never for $\theta\le0$. So

$$
J_\pm(w)\le-\frac{51}{100}(1\pm e)+\frac{49}{100}(1\pm3e)=-\frac{2}{100}\pm\frac{96e}{100}\lt0,
$$

because $e\le\frac{1}{100}$. Nobody gains in the first round, and so nobody invests in any round.

## Step 3. Two messages cannot both convince somebody

Let a pass or fail test send its two messages with the weights $w$ and $1-w$. We show that for every choice of the two signs

$$
J_{\pm}(w)+J_{\pm}(1-w)\lt0 .
$$

*Equal signs.* The sum does not depend on $w$. It is

$$
-\frac{51}{100}\int_{-1}^1(1\pm2e\theta)d\theta+\frac{49}{100}\int_1^2(1\pm2e\theta)d\theta=-\frac{102}{100}+\frac{49}{100}(1\pm3e)\lt0 .
$$

*Different signs.* For $\theta\gt1$ the two weights together give at most the larger of $k_+$ and $k_-$, and for $\theta\le1$ the loss counts at least the smaller one. For $y=1$ the larger is $\frac{2}{3}+e\theta$ and for $y=0$ it is $\frac{2}{3}-e\theta$. The two add up to $\frac{4}{3}$, and the two smaller ones to $\frac{2}{3}$. So the sum is at most

$$
-\frac{51}{100}\cdot2\cdot\frac{2}{3}+\frac{49}{100}\cdot\frac{4}{3}=-\frac{2}{75}\lt0 .
$$

## Step 4. No pass or fail test does what the three messages do

Take a pass or fail test with perfect coordination and suppose that the bank survives for almost all $\theta$ in $(0,1)$. After a message on which nobody invests, a bank with $\theta\lt1$ fails. So such a message is almost never sent for $\theta$ in $(0,1)$.

- If nobody invests after both messages, this contradicts that one of them is sent.
- If all invest after exactly one message, this message is sent for almost all $\theta$ in $(0,1)$ and both $y$. By Step 2 nobody invests after it, a contradiction.
- If all invest after both, each needs somebody who gains in the first round. So for each message one of $J_+$ and $J_-$ is positive when nobody else invests. By Step 3 the two cannot both be positive, a contradiction.

So every pass or fail test with perfect coordination has a positive chance of default on a set of $\theta$ in $(0,1)$ of positive length. It does not have the same chance of default as the three messages, and Theorem 2\* does not extend.

## Step 5. The best payoff of the policymaker

Let the policymaker gain $e^\theta$ (base of the natural logarithm) if the bank survives and $0$ if it fails. For $\theta\le0$ every bank fails under every test. The three messages have no default for $\theta\gt0$, so no test gives more. By Step 4 every pass or fail test with perfect coordination has default on a set of positive length in $(0,1)$, where the gain is positive. It gives strictly less, whether it is monotone or not. So Theorem 3\* does not extend. $\blacksquare$

## The conditions of the two theorems

- *Density.* It is smooth in $x$ and $\theta$, positive and bounded, and its integral is $1$.
- *Higher signals are better news.* The ratio of $\varphi(x-10)$ to $\varphi(x+10)$ rises with $x$, and $q$ rises with $\theta$ and with $y$. For $q\le q'$ and $x\le x'$ this gives the inequality that makes the density log-supermodular in $x$ and $(\theta,y)$. Given $\theta$ alone, the density has the same form with $\frac{1}{2}+e\theta$ in place of $q$, so it is log-supermodular too. This is the condition printed in Theorem 2\*.
- *One crossing (Condition FB).* If all with a signal above $c$ invest, their mass does not fall when $\theta$ rises. So once $A\gt1-\theta$ holds, it holds for all larger $\theta$, for each $y$.
- *Sufficient statistic.* The pair $(\theta,y)$ fixes the mass of each group of investors, and with it the sign of the payoff. The policymaker sees this pair.
- *Condition M\*, part (ii\*).* For $0\le\theta_0\lt\theta_1\le1$ the ratio of the densities at $\theta_1$ and $\theta_0$ is below $e^{\theta_1-\theta_0}$, because $q$ changes at most by $\frac{1}{100}$ per unit of $\theta$ and is at least $\frac{1}{50}$ away from $0$ and $1$.

These are proved in Lean. Three conditions of Theorem 3\* are checked here on paper only. *Condition PC* holds because the outcome is certain given $(\theta,y)$ and the gain of the policymaker does not depend on the number of investors. *Part (i\*)* holds because every signal is possible at every $\theta$. *Part (iii\*)* holds because the loss of an investor is the constant $\frac{51}{100}$.

## What the example takes from the article

The frame is that of Example 1 of the article (pages 775 to 777): the same law of $\theta$, a cost a little above one half, two kinds of signals and two pass messages after which different investors are the more hopeful. There the signals do not satisfy log-supermodularity. Here they do, and the common shock $y$ does the same work.
