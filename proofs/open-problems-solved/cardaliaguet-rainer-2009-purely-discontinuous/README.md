# The best way to reveal what you know can be a gradual one

Can the informed player always reveal what they know in sudden steps only?

*Who asked.* Pierre Cardaliaguet and Catherine Rainer, On a Continuous-Time Game with Incomplete Information, Mathematics of Operations Research 34(4), 2009, 769 to 794 ([10.1287/moor.1090.0414](https://doi.org/10.1287/moor.1090.0414)). We quote the version [arXiv:0810.0220v1](https://arxiv.org/abs/0810.0220). Remark 4.3 on page 29 says: "It is not known if there always exists an optimal martingale measure which is purely discontinuous without an additional assumption like (4.49)." The list of questions on page 39 has it again:

"Does there always exist an optimal martingale measure which is purely discontinuous ?"

Problem 158 is about another question from the same list. Two players play against each other over a period of time, and what one pays, the other gets. At the start one of several states is drawn. The *informed player* learns it, and the other player knows only the chances. The informed player wants to pay as little as possible and gives away information by using it. The *belief* is the chance that the other player gives to each state, given what was seen so far. The authors show that the best play can be found by choosing how the belief moves. The belief must be a *martingale*: on average it stays where it is. A law of belief paths with the lowest expected cost is an *optimal martingale measure*. It is *purely discontinuous* if the belief moves only by jumps, so that no part of it wanders without jumps as a Brownian motion does. The authors prove that such a law exists under certain conditions, among them (4.49).

*The answer.* No. We give a game with five states and payoffs that change continuously with time. Under every optimal law the belief moves without any jump until the end, and it is not constant. So no optimal law is purely discontinuous.

*What it means for prices and markets.* A trader who knows more than the others reveals it by trading, and the belief of the others plays the part of the price. The examples in the article suggest a picture in which news comes out in sudden steps with quiet times between them. The theorem shows that this picture does not cover everything. If the gains from hiding change all the time, the best plan can be to let the price drift all the time in small random moves. A price that wanders without visible events can then be the work of somebody who knows more, and not only of small news.

*An example with invented figures.* Take the game of the theorem with one unit of payoff equal to one billion euros. Each of the five states has the chance $20$ percent at the start. If the informed player reveals nothing until the end, the expected cost is about $95600$ euros. Now let the belief move in jumps: at regular times a hidden walk goes up or down by a step or stays, and the belief follows. With $3$ such times the cost is about $19700$ euros, with $12$ it is about $1370$ euros, and with $48$ about $88$ euros. More and smaller jumps bring it as near to zero as one likes, but no plan with jumps alone brings it to zero. The best plan costs nothing. Under it the walk becomes a Brownian motion, and the belief moves without jumps.

*The exact theorem.* Time runs from $0$ to $1$. For real $y,r$ let

$$
g(y,r)=\left(y,y^2-r,y^3-3ry,y^4-6ry^2+3r^2\right).
$$

Let $A$ turn a point $x$ of the space with four coordinates into five chances: the chance of state $i$ is $\frac{1}{5}+\frac{x_i}{100}$ for $i\le4$, and the fifth is what is missing to $1$. Let $F_t$ be the set of the points $g(y,t)$ with $|y|\le1$ together with the points $g(1,r)$ and $g(-1,r)$ with $0\le r\le t$. The informed player chooses at each time a point $f$ of $A(F_t)$, by a control $u$ from a fixed compact set, and the other player chooses a point $v$ of the closed ball of radius $1$ in five dimensions. The payoff in state $i$ is

$$
\ell_i=2v_i-|v|^2-2f_i+|f|^2 .
$$

It is continuous in time and in both controls, and the condition of Isaacs holds. The value at the belief $p$ is the squared distance from $p$ to $A(F_t)$. The belief starts at $\frac{1}{5}$ for each state. Then the lowest expected cost over all martingale laws of the article is $0$, and no law that is optimal is purely discontinuous.

*What it does not say.* The game has five states, and nothing is shown for two, three or four. For two states the article has positive results under its condition (4.49). The payoffs depend on time, and this is needed for our example. For payoffs that do not depend on time the article shows that a law with jumps alone is always optimal (Proposition 4.1). Its introduction allows payoffs with time, while condition (1.5) is printed without it. The belief jumps to the true state at time $1$, as the article requires of every law, so "without jumps" is about the time before.

*Lean.* The theorem to read is `cardaliaguet_rainer_question_a` in [Main.lean](Main.lean). The laws it admits are in the structure `PaperMartingaleLawA`, with any flow of information. `IsPurelyDiscontinuous` says that each chance is orthogonal to every bounded martingale without jumps on the time before $1$. The usual definition asks for more, so Lean refutes the wider property. The formula that turns the game into a choice of belief paths is taken from the article and is not proved in Lean. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cardaliaguet-rainer-2009-purely-discontinuous/Main.lean`.

*Known before.* The model, the formula with martingale laws and the positive cases are from the article, which also has a class of games in which one optimal law has jumps only and another has none (Proposition 4.11). The four coordinates of $g$ are the Hermite polynomials. That they turn a Brownian motion into martingales is classical, and so is the rule that a process whose fourth moments grow like the square of the time has no jumps. Later works by Grün (2011) and by Cardaliaguet, Rainer, Rosenberg and Vieille (2016) assume that the belief has no part that moves without jumps, in order to show that a plan is optimal, and do not treat the question.

*How we searched.* On 26 December 2026 we opened later articles by the same authors and by others on games with one informed player and read the titles of the works that OpenCitations lists as citing the article. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Two texts could not be opened: the version printed in the journal, so we do not know whether the question stands there in the same words, and Gensbittel (2015), Extensions of the Cav(u) Theorem for Repeated Games with Incomplete Information on One Side.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words, and another one checked the proof on paper. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
