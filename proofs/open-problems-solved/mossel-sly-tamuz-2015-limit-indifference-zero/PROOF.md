# Nobody stays undecided for ever if somebody observes everybody

The question is from Elchanan Mossel, Allan Sly and Omer Tamuz, Strategic Learning and the Topology of Social Networks, Econometrica 83, 2015, Section 5. The file `HubTheorem.lean` proves the theorem below. The step to equilibria after it is on paper and uses theorems of the article.

## The model

There are $n$ people. The state $S$ is $0$ or $1$ with probability $\frac{1}{2}$ each. Person $j$ observes the people in a set $N(j)$, which contains $j$. At the start $j$ gets a private signal. We describe it by the logarithm $L_j$ of the odds that it gives for the state $1$. Given $S=0$ the numbers $L_1,\ldots,L_n$ are independent with a law $\nu_0$ without atoms. Given $S=1$ they are independent with the law $\nu_1$ that has the density $e^x$ with respect to $\nu_0$. This is what it means that $L_j$ is the logarithm of the odds.

In each period $t=0,1,2,\ldots$ everybody chooses $0$ or $1$. A pure strategy of $j$ is a rule that gives the choice in each period from $L_j$ and the earlier choices of the people in $N(j)$. Let $H$ be the list of the choices of all people in all periods, and $H_j$ the part of it that $j$ observes, which includes the own choices. What $j$ ever knows is $(L_j,H_j)$.

*Theorem.* Let some person $k$ observe everybody. Let $E$ be an event that is determined by $H$, and suppose that almost surely on $E$

$$\mathrm{P}(S=1|L_j,H_j)=\frac{1}{2}\quad\text{for every }j.$$

Then $\mathrm{P}(E)=0$. The strategies need not be an equilibrium.

*The idea.* A person with belief one half has a private signal that exactly balances what the others' choices say. So whoever sees these choices can read off the signal. This holds for everybody, so the choices reveal all signals. The person who sees all choices then knows all signals and still has the belief one half. So the signals add up to zero, and this has probability zero.

## Step 1. The odds of one person split into two parts

Fix a person $j$ and a period $t$, and let $h$ be a possible list of the choices that $j$ observes before $t$. The event that $h$ occurs is the intersection of two events. The first is that the own choices of $j$ in $h$ are those that the strategy gives for $L_j$ and $h$. It depends on $L_j$ only. The second is that the others choose as in $h$ when $j$ is made to choose as in $h$. It depends on the other signals only. Let $c_s(h)$ be the probability of the second event given $S=s$. Given $S$ the signals are independent. So, by the rule of Bayes, if $h$ has occurred,

$$\ln\frac{\mathrm{P}(S=1|L_j,h)}{\mathrm{P}(S=0|L_j,h)}=L_j+Y_j(t),\qquad Y_j(t)=\ln\frac{c_1(h)}{c_0(h)}.\tag{1}$$

The important point is that $Y_j(t)$ is a function of the observed choices only.

## Step 2. On E the choices reveal every signal

As $t$ grows, the belief of $j$ converges almost surely to the belief given everything that $j$ ever observes (the theorem of Lévy). On $E$ this limit is $\frac{1}{2}$, so the odds in (1) tend to $1$ and $L_j+Y_j(t)\to0$. Put

$$L_j'=-\liminf_{t\to\infty}Y_j(t),$$

and $L_j'=0$ where this is not finite. This is a function of $H$, and $L_j'=L_j$ almost surely on $E$. This holds for every $j$.

## Step 3. The person who sees everybody

Person $k$ observes $H$. So the event $E$ and the numbers $L'=(L_1',\ldots,L_n')$ are known to $k$ in the limit. Let $A$ be a set of possible lists of signals. Then

$$\mathrm{P}(S=1,E,L\in A)=\mathrm{P}(S=1,E,L'\in A)=\frac{1}{2}\mathrm{P}(E,L'\in A)=\frac{1}{2}\mathrm{P}(E,L\in A).$$

The middle step holds because $k$ has the belief $\frac{1}{2}$ on $E$, and because $k$ knows whether $E$ and $L'\in A$ hold. Hence

$$\mathrm{P}(S=1,E,L\in A)=\mathrm{P}(S=0,E,L\in A).\tag{2}$$

## Step 4. The signals add up to zero

The strategies are pure, so all choices are functions of $L$, and so is $E$. By the law of the signals, the measure $\mathrm{P}(S=1,L\in\cdot)$ has the density $e^{L_1+\ldots+L_n}$ with respect to $\mathrm{P}(S=0,L\in\cdot)$. Take for $A$ the set where $L_1+\ldots+L_n\gt0$. Then the density is above $1$ on $A$, and (2) is possible only if $\mathrm{P}(S=0,E,L\in A)=0$. By (2), $\mathrm{P}(E,L\in A)=0$. In the same way $E$ has probability zero together with $L_1+\ldots+L_n\lt0$. So almost surely on $E$

$$L_1+\ldots+L_n=0.$$

Given the state and the numbers $L_2,\ldots,L_n$, this fixes $L_1$ to one value, which has probability zero because the law has no atoms. So $\mathrm{P}(E)=0$. $\blacksquare$

Only step 3 uses that somebody observes everybody. Without such a person, steps 1 and 2 still say that on $E$ the choices reveal every signal. But then nobody needs to know all of them, and nothing says that a person who saw all choices would have the belief one half.

## From the theorem to equilibria

Let the network be finite and strongly connected, let person $k$ observe everybody, and take an equilibrium in pure strategies. Let $C_i$ be the set of choices that $i$ makes infinitely often, and $B_i$ the set of choices that are best for $i$ in the limit. The article shows, almost surely:

- every choice in $C_i$ is in $B_i$ (Theorem 5.2);
- all $C_i$ are the same set $C$ (Theorem 5.1);
- $B_i=C_i$ outside the event $C=\lbrace0,1\rbrace$ (from the proof of Theorem E.3).

Let $E$ be the event that $C=\lbrace0,1\rbrace$, that is, that $k$ makes both choices infinitely often. It is determined by $H$. On $E$ both choices are best for everybody, so everybody has the limit belief $\frac{1}{2}$. By the theorem $\mathrm{P}(E)=0$. Outside $E$ the set $B_i=C_i$ has one element. So $B_i=\lbrace0,1\rbrace$ has probability zero for every $i$. $\blacksquare$

*Mixed strategies.* Let each person also have a private random number that does not depend on the state or on anything else, and let the choices depend on it. In step 1 the first event then depends on $L_j$ and the random number of $j$, and the second on the signals and random numbers of the others. So (1) holds with the same kind of $Y_j(t)$. Steps 2 and 3 do not change. In step 4, $E$ is a function of the signals and the random numbers, and the density is still $e^{L_1+\ldots+L_n}$. So the proof goes through. This remark is not in Lean.
