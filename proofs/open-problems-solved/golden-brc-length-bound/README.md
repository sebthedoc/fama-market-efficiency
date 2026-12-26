# Three actions on one side allow circles of any length

Do long rounds of better and better replies need many actions on both sides?

*Who asked.* Dana Golden, Low-Rank Payoffs and Limit Uniqueness in Global Games, [arXiv 2607.23360](https://arxiv.org/abs/2607.23360), version 1 of 25 July 2026, page 22, Remark 4.3:

"This pattern suggests the conjecture that a supermodular BRC in which each player makes $T$ moves requires $\min(N_1 , N_2 ) \ge T$. We leave the conjecture open."

A BRC, a better response cycle, is a round of moves in which the players take turns, each move is a gain for the one who makes it, and the end is where it began. $N_1$ and $N_2$ are the numbers of actions.

*The answer.* The conjecture is false. With three actions for one player and $2r+1$ for the other there are such rounds with $2r+1$ moves on each side, for every $r$.

*What it means for prices and markets.* In a bank run or an attack on a currency, each wants to do more when others do more. One would expect such players to settle: both high or both low. They can still go round in circles if each only looks for something better than now and not for the best. Where this can happen, some methods for telling which outcome a crowd will reach do not apply. Computations for small games suggested that a player with few actions keeps the circles short. The theorem says that this is not so: it is enough that one side can choose finely.

*An example with invented figures.* The first player has three actions and the second five. These are the payoffs of the first, one row for each own action and one column for each action of the second: $(0,0,0,0,0)$, $(-1,1,3,5,7)$, $(-11,-8,-5,-2,8)$. Those of the second, in the same order: $(10,5,15,0,-3)$, $(10,6,17,25,23)$, $(10,7,19,28,27)$. Each gains more from a step up the higher the other stands. Now let them move in turn, starting with the first player:

$$
(1,2)\to(2,2)\to(2,1)\to(1,1)\to(1,3)\to(2,3)\to(2,5)\to(3,5)\to(3,4)\to(1,4)\to(1,2).
$$

Every move is a gain for the one who makes it: $1,4,1,5,3,6,1,1,2,5$. Each has moved five times, although the first has only three actions, and no pair of actions comes twice.

*The exact theorem.* Two players have $N_1$ and $N_2$ actions in a row, at least two each. The game is strictly supermodular if for both players the gain from a step up in the own action rises strictly with every step up of the other. For every whole number $r\ge 1$ there is such a game with $N_1=3$ and $N_2=2r+1$ that has a better response cycle with $2r+1$ moves of each player and no pair of actions twice. For $r\ge 2$ this is against the conjecture.

The definition in the paper allows that a cycle is walked twice, which alone would break the printed sentence. The theorem does not rest on that.

*What it does not say.* The computations that the author reports for games up to $4\times 4$ stand; the size $3\times 5$ is not among them. Whether the larger of the two numbers of actions is a bound for $T$ is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `SupermodularCycle.long_cycles` and `SupermodularCycle.conjecture_false`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/golden-brc-length-bound/Main.lean`. The figures of the example were computed apart from Lean.

*Known before.* The author shows that there is no such round of four moves in all, and gives one with three moves on each side for three actions each. Better response cycles and what they rule out go back to Monderer and Shapley (1996).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at Zenodo, and at the web by title, author and topic. We found no earlier solution. Semantic Scholar gave no answer on that day, and OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
