# Unanimity need not last

The conjecture comes from Gale and Kariv, Bayesian Learning in Social Networks (preprint of 15 March 2003, page 20; published in Games and Economic Behavior 45(2), 2003, 329 to 346): if all agents choose the same action, they will continue to choose that action forever. It is the second of two conjectures in the paper. The example below shows that it does not hold in the general model of Section 2 of the paper. The file `Main.lean` proves it.

## What the general model allows

The paper takes a probability space that is a compact metric space, a finite set of actions, a common bounded payoff $U(a,\omega)$, a private signal for each agent, which is any random variable, and a connected network. At each date an agent knows the own signal and the past actions of the neighbours. In an equilibrium (Definition 1) each action depends only on what the agent knows, and no other rule that uses the same knowledge has a higher expected payoff.

## The example

- *States:* $\theta\in\lbrace0,1,2\rbrace$ with the probabilities $\frac{1}{6},\frac{1}{3},\frac{1}{2}$.
- *Actions:* $a\in\lbrace0,1,2\rbrace$. The payoff is $1$ if $a=\theta$ and $0$ otherwise. So an agent chooses the state that is most probable by what the agent knows.
- *Network:* two agents who see each other.
- *Signals:* each agent gets the signal "bad" or "good". Given $\theta$ the two signals are independent, and "bad" has the probability $\frac{1}{2},\frac{1}{3},\frac{1}{6}$ for $\theta=0,1,2$.

All $12$ combinations of the state and the two signals have a positive probability.

*Claim.* The game has exactly one equilibrium. If both signals are bad, which has the probability $\frac{5}{54}$, both agents choose $1$ at the first date and $0$ at every later date.

## Proof

*First date.* An agent knows only the own signal. The probabilities of $\theta=0,1,2$ together with the signal are

| signal | $\theta=0$ | $\theta=1$ | $\theta=2$ | best action |
|---|---|---|---|---|
| bad | $\frac{3}{36}$ | $\frac{4}{36}$ | $\frac{3}{36}$ | $1$ |
| good | $\frac{3}{36}$ | $\frac{8}{36}$ | $\frac{15}{36}$ | $2$ |

For instance $\frac{1}{3}\cdot\frac{1}{3}=\frac{4}{36}$ in the first row. In each row one entry is strictly greater than the others. So an agent with a bad signal chooses $1$ and an agent with a good signal chooses $2$. The first action reveals the signal.

*Later dates.* From the second date on each agent knows the own signal and, from the other's first action, the other's signal. Nothing more can be learned, since the actions depend on the two signals only. The probabilities of $\theta$ together with the two signals are

| signals | $\theta=0$ | $\theta=1$ | $\theta=2$ | best action |
|---|---|---|---|---|
| both bad | $\frac{9}{216}$ | $\frac{8}{216}$ | $\frac{3}{216}$ | $0$ |
| one bad, one good | $\frac{9}{216}$ | $\frac{16}{216}$ | $\frac{15}{216}$ | $1$ |
| both good | $\frac{9}{216}$ | $\frac{32}{216}$ | $\frac{75}{216}$ | $2$ |

Again one entry in each row is strictly greater than the others. So at every date from the second on each agent chooses the action in the last column.

*These choices are an equilibrium, and the only one.* Each action depends only on what the agent knows. Given this knowledge it is strictly better than any other action, so no other rule that uses the same knowledge has a higher expected payoff. At each date the best action is unique, given the actions before, so by induction over the dates there is no other equilibrium. No rule for ties is needed.

*The event.* Both signals are bad with the probability $\frac{9+8+3}{216}=\frac{20}{216}=\frac{5}{54}$. Then both agents choose $1$ at the first date. All agents have chosen the same action. At the second date and at all later dates both choose $0$. So unanimity was not an absorbing state. $\blacksquare$

## Why it happens

At the start state $1$ is twice as probable as state $0$. A bad signal is $\frac{3}{2}$ times as probable in state $0$ as in state $1$. One bad signal gives the odds $\frac{1}{2}\cdot\frac{3}{2}=\frac{3}{4}$ for state $0$ against state $1$, which is not enough. Two bad signals give $\frac{1}{2}\cdot\frac{3}{2}\cdot\frac{3}{2}=\frac{9}{8}$, which is. Each agent has a hint against the action that both choose. When both choose it, each learns that the other had the same hint.

The special cases for which Gale and Kariv prove the conjecture are not affected. Whether it holds under stronger assumptions than those of the general model is not answered here, and neither is the first conjecture of the paper.
