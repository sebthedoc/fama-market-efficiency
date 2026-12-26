# With two states there can be more than one best way to reveal what you know

With two states, is there only one best way to reveal what you know?

*Who asked.* Pierre Cardaliaguet and Catherine Rainer, On a Continuous-Time Game with Incomplete Information, Mathematics of Operations Research 34(4), 2009, 769 to 794 ([10.1287/moor.1090.0414](https://doi.org/10.1287/moor.1090.0414)). We quote the version [arXiv:0810.0220v1](https://arxiv.org/abs/0810.0220). A list on pages 38 and 39 begins "Our analysis raises several intriguing questions", and one of the questions is:

"In our 2-dimensional examples, the optimal martingale measure is unique. Is this always the case when I = 2 ?"

Two players play against each other over a period of time. What one pays, the other gets. At the start one of $I$ possible states is drawn. The *informed player* learns the state, and the other player knows only the chances. The informed player wants to pay as little as possible. Each player sees what the other does, so the informed player gives away information by using it. The *belief* is the chance that the other player gives to each state, given what was seen so far. The authors show that the best play of the informed player can be found by choosing how the belief moves. The belief must be a *martingale*: on average it stays where it is. At the end the state is known. A law of such belief paths with the lowest expected cost is an *optimal martingale measure*. The question is whether there is only one when there are two states.

*The answer.* No. We give a game with two states in which two different laws are optimal. In one of them the informed player reveals the state at once in some cases and leaves the other player in even doubt in the others. In the second the state is revealed fully at once. Both cost the same, and nothing costs less. The answer follows from Proposition 4.1 of the authors applied to this game.

*What it means for prices and markets.* The model describes somebody who knows more than the others and has to decide how fast to use it. A trader who knows what an asset is worth is in this position, and the belief then plays the part of the price. The example shows that the best plan need not be a single one, even with only two possible values. The beliefs of the others can then follow quite different paths although the informed player does equally well. So the rule that the informed side plays its best does not always tell how much the others learn, or when.

*An example with invented figures.* Take the game of the theorem below with one unit of payoff equal to $6400$ euros. The chance of state 1 is $\frac{1}{4}$ at the start. If the informed player reveals nothing until the end, the belief stays at $\frac{1}{4}$ and the expected cost is $300$ euros. If the belief jumps at once to $0$ with the chance $\frac{2}{3}$ and to $\frac{3}{4}$ with the chance $\frac{1}{3}$, the expected cost is $100$ euros. If it jumps to $0$ or to $\frac{1}{2}$, with the chance $\frac{1}{2}$ each, the cost is $0$. If it jumps to $0$ with the chance $\frac{3}{4}$ and to $1$ with the chance $\frac{1}{4}$, the cost is $0$ too. No plan costs less than $0$. In the third plan the other player is left in even doubt in half of the cases, and in the fourth never.

*The exact theorem.* The controls $u$ and $v$ are in $[0,1]$, time runs from $0$ to $1$, and the payoffs in the states 0 and 1 are

$$
\ell_0(u,v)=5u^2+12v^4-16v^3,\qquad \ell_1(u,v)=5u^2-10u+12v^4-32v^3+24v^2+1 .
$$

The informed player chooses $u$ and pays. Let $p$ be the chance of state 1. For every $p$ in $[0,1]$ the condition of Isaacs holds (the order of the minimum over $u$ and the maximum over $v$ does not matter), and the common value is

$$
H(p)=p(1-p)(2p-1)^2 .
$$

Let the belief start from $\frac{1}{4}$. The cost of a law of belief paths is the expected value of $\int_0^1H(p(t))dt$. Under law $A$ the belief jumps at time $0$ to $0$ or to $\frac{1}{2}$, with the chance $\frac{1}{2}$ each. Under law $B$ it jumps at time $0$ to $0$ with the chance $\frac{3}{4}$ and to $1$ with the chance $\frac{1}{4}$. Under both it then stays where it is until time $1$, when the state becomes known. Then $A$ and $B$ are both optimal among all martingale laws of the article, and they are different: at time $\frac{1}{2}$ the belief is $\frac{1}{2}$ with the chance $\frac{1}{2}$ under $A$ and with the chance $0$ under $B$.

Even a game with all payoffs zero would answer the sentence as it is printed, since every law is optimal there. We give an example in which $H$ is zero only at $0$, $\frac{1}{2}$ and $1$ and is a straight line on no interval. So the choice between two best plans does not come from a stretch on which beliefs do not matter.

*What it does not say.* It does not say which games with two states have only one optimal law. In the authors' own examples with two states it is unique, and this stays true. The payoffs of our game do not depend on time, while those examples depend on time. The same list also asks whether there is always an optimal law under which the belief moves only by jumps. The article leaves this open. The answer is no, and it is on this page as Problem 174. In our example here both laws move only by jumps.

*Lean.* The theorem to read is `cardaliaguet_rainer_question_b` in [Main.lean](Main.lean). The laws it admits are in the structure `PaperMartingaleLaw`, with any information flow, and `IsOptimal` says that no other such law costs less. The condition of Isaacs is `game_isaacs_equality`, and `pushforward_path_laws_ne` says that the two laws on paths differ. The formula that turns the game into a choice of belief paths is taken from the article and is not proved in Lean. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cardaliaguet-rainer-2009-optimal-martingale/Main.lean`.

*Known before.* The model, the formula with martingale laws and Proposition 4.1 are from the article. The proposition says for payoffs without time that it is optimal to jump at once to points that give the lowest average of $H$, and to stay there. When such points can be chosen in two ways, there are two optimal laws. The article shows that the optimal law is unique in its main example with two states (Proposition 4.7), and it says that there are several in general with three or more states. The idea that the informed side splits the belief goes back to Aumann and Maschler.

*How we searched.* On 26 December 2026 we read the titles of the $34$ works that OpenCitations lists as citing the article and opened later articles by the same authors and by others on games with one informed player. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Two texts could not be opened: the version printed in the journal, so we do not know whether the question stands there in the same words, and Gensbittel (2015), Extensions of the Cav(u) Theorem for Repeated Games with Incomplete Information on One Side.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
