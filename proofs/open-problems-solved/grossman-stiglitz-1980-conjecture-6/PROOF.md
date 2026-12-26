# When a market without noise has an equilibrium

The question is Conjecture 6 of Sanford J. Grossman and Joseph E. Stiglitz, On the Impossibility of Informationally Efficient Markets, American Economic Review 70(3), 1980, page 395. This text treats traders who are alike when they trade, a positive cost and finitely many states. The file `Conjecture6Theorem.lean` proves the steps 1 to 4 and the statements on the two examples, except for the exact limit of the cost in the first one. The argument of Step 1 is that of the authors (pages 401 and 404), here without the assumption that the price shows the information.

## Setting

There are finitely many states with given chances. In each state the risky asset pays $u$, and there is a signal $\theta$. The safe asset returns what was put in. All traders have the same utility $U$, which rises strictly and is continuous. Each owns $m$ of the safe asset and $x$ units of the risky one. The supply of the risky asset is $S$ units per trader and does not move: there is no noise. A trader can see $\theta$ at the cost $c\gt0$.

Let $P(\theta)$ be the price. A trader who has paid holds $d(\theta)$ units and ends with $m+Px-c+d(\theta)(u-P)$. A trader who has not paid can only use the price, holds $g(P)$ units and ends with $m+Px+g(P)(u-P)$. An *equilibrium* with the share $\lambda$ of buyers of the signal has these properties:

- For every signal the market clears: $\lambda d(\theta)+(1-\lambda)g(P(\theta))=S$.
- The plan $g$ is best among all plans that use only the price. If $\lambda\gt0$, the plan $d$ is best among all plans that use the signal.
- If $\lambda\gt0$, buyers are not worse off than the others. If $\lambda\lt1$, no plan of a buyer is better than what the others have.
- If $\lambda=0$, the price does not depend on the signal, since nobody has it. This is formula (10b) in the paper.

## Step 1. With a positive share of buyers it is better not to pay

Let $\lambda\gt0$ and let the market clear for every signal. Then

$$
d(\theta)=\frac{S-(1-\lambda)g(P(\theta))}{\lambda} .
$$

The right side depends on the signal only through the price. So a trader who has not paid can follow the plan $h(p)=\frac{1}{\lambda}\left(S-(1-\lambda)g(p)\right)$ and hold in every state exactly what a buyer holds. This trader ends with $c$ more than a buyer in every state. As $U$ rises strictly, the expected utility is strictly higher. The price need not show the signal for this.

## Step 2. In equilibrium nobody buys the signal

Suppose there is an equilibrium with $\lambda\gt0$. The plan $g$ is at least as good as $h$, and $h$ is strictly better than what buyers have. So buyers are strictly worse off than the others. This contradicts the third property. Hence $\lambda=0$.

## Step 3. A first form of the condition

By Step 2 an equilibrium has $\lambda=0$ and one price $p_0$ for all signals. Its properties are then: $g(p_0)=S$, holding $S$ units is best for a trader who knows nothing at the price $p_0$, and no plan of a buyer at the cost $c$ is better. If such a price exists, it gives an equilibrium with $\lambda=0$, since the other properties are empty. So an equilibrium exists if and only if there is such a price.

## Step 4. The price is known

Now let $U$ be concave with a derivative $U'\gt0$, and let each trader own $x=S$ units, as many as there are per trader. Holding $S$ units at the price $p$ gives the wealth $m+pS+S(u-p)=m+Su=W$, which does not depend on $p$. The expected utility of holding $y$ units is concave in $y$. So $y=S$ is best if and only if the derivative at $S$ is zero:

$$
E\left[U'(W)(u-p)\right]=0,\qquad\text{that is}\qquad p=p^\ast=\frac{E[U'(W)u]}{E[U'(W)]} .
$$

So the price in Step 3 can only be $p^\ast$, and at $p^\ast$ the first two properties hold. An equilibrium therefore exists if and only if at the price $p^\ast$ no plan of a trader who pays $c$ and sees $\theta$ is better than holding $S$ units. $\blacksquare$

*Small costs.* If at the price $p^\ast$ and the cost $0$ some plan that uses the signal is strictly better, it is still better for all small enough $c$, because $U$ is continuous. Then there is no equilibrium at these costs, as the conjecture says.

## The utility in the examples

Let $U(0)=0$, $U'(w)=28-w$ for $w\le\frac{55}{2}$ and $U'(w)=\frac{1}{2(2w-54)}$ for $w\gt\frac{55}{2}$. Both forms give $\frac{1}{2}$ at $\frac{55}{2}$. So $U'$ is continuous, positive and strictly falling, and $U$ rises strictly and is strictly concave. For $0\le w\le\frac{55}{2}$ we have $U(w)=28w-\frac{w^2}{2}$.

## First example: one market, two costs

The asset pays $12$ or $17$ after signal 0 and $14$ or $20$ after signal 1, each with the chance $\frac{1}{4}$. Take $m=0$ and $S=1$. The wealth of a trader with one unit is $u$, and $U'$ is $16,11,14,8$ in the four states. So

$$
p^\ast=\frac{16\cdot12+11\cdot17+14\cdot14+8\cdot20}{16+11+14+8}=\frac{735}{49}=15 .
$$

*Without the signal.* The expected utility is $\frac{1}{4}(264+\frac{663}{2}+294+360)=\frac{2499}{8}$.

*With the signal at the cost $c$.* The trader has $15-c$ and chooses $d$. Put $a=13+c$, which is $U'(15-c)$. The gain per unit is $-3$ or $2$ after signal 0 and $-1$ or $5$ after signal 1. As long as wealth stays below $\frac{55}{2}$, the expected utility after a signal with the gain $z$ is

$$
392-\frac{a^2}{2}+adE[z]-\frac{d^2}{2}E[z^2],
$$

and its maximum is at $d=a\frac{E[z]}{E[z^2]}$, with the value $392-\frac{a^2}{2}+\frac{a^2E[z]^2}{2E[z^2]}$. After signal 0 we have $E[z]=-\frac{1}{2}$ and $E[z^2]=\frac{13}{2}$, so $d=-\frac{a}{13}$. After signal 1 we have $E[z]=2$ and $E[z^2]=13$, so $d=\frac{2a}{13}$. For $c\le1$ all wealths are below $\frac{55}{2}$, and since $U$ is concave the maximum is the global one. The average over the two signals is

$$
392-\frac{a^2}{2}+\frac{1}{2}\left(\frac{a^2}{52}+\frac{2a^2}{13}\right)=392-\frac{43}{104}a^2 .
$$

At $c=0$ this is $\frac{2499}{8}+\frac{39}{4}$, with $d=-1$ and $d=2$: the signal is worth something. So there is no equilibrium at small costs. At $c=1$ we have $a=14$, and the value is $392-\frac{2107}{26}\lt\frac{2499}{8}$. So nobody gains, and there is an equilibrium with nobody informed. The value falls with $c$. The limit is where $\frac{43}{104}(13+c)^2=\frac{637}{8}$, that is

$$
c=\sqrt{\frac{8281}{43}}-13\approx0.877 .
$$

Below it there is no equilibrium. From it on there is one.

Footnote 3 of the paper, on page 395, limits the step "it clearly pays some individual to become informed" to low costs: "Thus for c sufficiently low all uninformed people will desire to be informed." Read with this footnote, the conjecture agrees with this market. The second example goes against it also with the footnote, because there the step fails at every cost.

## Second example: a signal that is worth nothing

The signal is $19$ or $25$, each with the chance $\frac{1}{2}$. The asset pays the signal plus $1$ with the chance $\frac{16}{17}$, or the signal minus $16$ with the chance $\frac{1}{17}$. Take $m=1$ and $S=1$. At the price $17$ a trader with one unit has the following numbers.

| Signal | Wealth | $U'$ | Gain per unit | $E[U'\cdot\text{gain}]$ |
|---|---|---|---|---|
| $19$ | $21$ or $4$ | $7$ or $24$ | $3$ or $-14$ | $\frac{16\cdot21-336}{17}=0$ |
| $25$ | $27$ or $10$ | $1$ or $18$ | $9$ or $-8$ | $\frac{16\cdot9-144}{17}=0$ |

So one unit is best after either signal, and by concavity no other plan is better, even at the cost $0$. A trader who knows nothing also holds one unit, and $p^\ast=17$. Paying for the signal is a pure loss. So for every $c\gt0$ there is an equilibrium with nobody informed, and the step "it clearly pays some individual to become informed" fails.

At the cost $0$ the price $17$ clears the market for every share of informed traders, since all want one unit. So a price without noise need not convey what the informed know.

The reason is that $U$ makes richer traders more careful. After the good signal the asset is better, but a trader with one unit is also richer, and here the two effects cancel exactly.
