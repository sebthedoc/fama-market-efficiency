# Handing on one's vote always has a resting point

If everybody may hand their vote to somebody else, is there always a state in which nobody wants to change?

*Who asked.* Daan Bloembergen, Davide Grossi and Martin Lackner, On Rational Delegations in Liquid Democracy, AAAI 2019, pages 1796 to 1803. We quote [arXiv 1802.08020](https://arxiv.org/abs/1802.08020), version 4. Section 3.3, page 8:

"The existence of NE in general delegation games remains an interesting open problem."

Section 5, pages 13 and 14:

"A general NE existence theorem is the main open question."

(NE is a Nash equilibrium: a state in which nobody gains by changing the own choice alone.)

*The answer.* Yes, every delegation game has one, on every network, and without anybody having to choose by lot.

*What it means for prices and markets.* To judge for oneself takes effort. So people let others decide who seem to know more and to want the same: shareholders hand on their votes, and small investors follow somebody they trust. One could fear that this never comes to rest, because each change of one person makes another want to change. The theorem says that a state of rest always exists. In it some judge for themselves and the others follow them, directly or through others. The model is about votes. It has no price in it, and it does not say that people find such a state by changing one after another.

*An example with invented figures.* Ann, Ben, Cleo and Dan each want one of two answers, yes or no, and do not know beforehand which one is better for them. The chance that it is yes is $0.9$ for Ann, $0.8$ for Ben and for Cleo, and $0.1$ for Dan. Whoever judges alone finds the own right answer with a chance of $0.9$, $0.8$, $0.75$ and $0.7$, and the effort costs $0.1$, $0.15$, $0.1$ and $0.1$. Ben may hand on the vote to Ann, Cleo to Ben, Dan to Cleo, and Ann to Dan. There are $16$ ways to choose, and exactly one is at rest: Ann and Dan vote, Ben follows Ann, and Cleo follows Ben and so also Ann. Ben and Cleo each get $0.692$ instead of $0.65$ by judging alone. Ann gets $0.8$ and would get $0.372$ by following Dan. Dan gets $0.6$ and would get $0.244$ by following Cleo, because Dan mostly wants the other answer. If all four handed on their votes, nobody would vote and each would get $0.5$.

*The exact theorem.* There are finitely many agents, and a network that says to whom each may delegate. It can be any directed graph. Agent $i$ is of type $1$ with probability $t_i$ and otherwise of type $0$, independently of the others. The type is the answer that is right for the agent. Agent $i$ votes for the own type with probability $q_i$, at the effort $e_i\ge 0$, where $q_i\le 1$ and $q_i-e_i\ge 1/2$. Each agent either votes or delegates to one neighbour in the network. Following the delegations from $i$ leads either to an agent $g$ who votes, the guru of $i$, or into a circle. Two different agents have the same type with probability $p_{ij}=t_it_j+(1-t_i)(1-t_j)$. The utility of $i$ is

- $q_i-e_i$, if $i$ votes;
- $q_g p_{ig}+(1-q_g)(1-p_{ig})$, if $i$ delegates and has the guru $g$;
- $1/2$, if the delegations run into a circle.

In every such game there is a choice for each agent, to vote or to delegate to a certain neighbour, such that no agent gets more by changing the own choice alone.

*What it does not say.* The types are independent, as in the model of the authors, who name dependent types as a later step. The theorem does not say how fast such a state can be found, nor that people reach it by changing one after another.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `Delegation.exists_pure_nash`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/delegation-games/Main.lean`. Lean checks the whole theorem from the definitions above and assumes nothing else. The figures of the example were computed apart from Lean, in exact fractions, over all $16$ choices.

*Known before.* The model is the work of the authors, and so are two cases of the answer: types without chance, and voting without effort (their Theorems 1 and 2). Our proof uses the idea of the former, to treat the two types apart. For other aims the answer is no: Zhang and Grossi (AAAI 2021, [arXiv 2010.07070](https://arxiv.org/abs/2010.07070)) show it for agents who also want voting power, and Escoffier, Gilbert and Pass-Lanneau ([arXiv 1904.05775](https://arxiv.org/abs/1904.05775)) for any preferences over gurus.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They screened $74$ works that cite the paper and opened eight, looked at later work of the authors, and searched Zenodo and the web by title, authors and topic. We found no earlier solution. Chapters 1 to 6 of the thesis of Y. Zhang (Groningen, 2023) could not be opened. By its summary it treats voting power and the weighing of votes. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
