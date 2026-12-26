# How many messages the best mix of information and pay needs

How many messages does the best mix of information and pay need?

*Who asked.* Matteo Castiglioni and Junjie Chen, Hiring for An Uncertain Task: Joint Design of Information and Contracts, [arXiv 2407.05459](https://arxiv.org/abs/2407.05459), version 1 of 7 July 2024 (also SODA 2025), page 3:

"We leave the following as an interesting open question: How many signals are required by an optimal mechanism with a menu of explicit contracts?"

Page 27 adds: "We suspect that an exponential number of signals is needed for the optimal design."

*The answer.* If there are $d$ states of the world, $d$ messages are always enough. As soon as the agent has two actions to choose from and there are two possible outcomes, there are cases in which no fewer will do. With one action or one outcome, one message is enough. So the number does not grow exponentially.

*What it means for prices and markets.* A firm often knows more about a task than the one it hires, and it decides two things at once: what to tell, and what to pay for which result. A client and a broker, or a fund and an outside manager, stand like this to each other. The two decisions work together. If the agent learns that the task is promising, a small bonus is enough, and if not, it takes a larger one. The theorem says that the best design is never a long list of finely graded hints, each with its own pay. It needs at most one message for every state of the world.

*An example with invented figures.* A task is worth $2880$ to a firm if it succeeds. It is in one of three states, equally likely. If the agent works, it succeeds with chance $1/4$, $5/12$ or $7/12$. If not, with chance $0$, $1/12$ or $1/6$. Work costs the agent $180$. The firm sees the state and pays only for success.

- *Three messages.* The firm tells the state. It must then promise $720$, $540$ or $432$ to make the agent work, and earns $540$, $975$ or $1428$. That is $981$ on average.
- *Two messages.* The best is to say whether the state is the worst one. In the other two the firm promises $480$ and earns $1200$ on average. In all that makes $980$.
- *One message.* The firm says nothing, promises $540$ and earns $975$.

The authors ask how many messages the best design needs. Here it needs three, as many as there are states, and the theorem says that no design with more earns more than $981$.

*The exact theorem.* There are $d$ states with known probabilities, $n$ actions with costs from $0$ to $1$, one of them free, and $m$ outcomes with rewards from $0$ to $1$. State and action fix the probabilities of the outcomes. The principal chooses finitely many signals, the probability of each signal in each state, and for each signal a payment of zero or more for each outcome. After each signal the agent takes an action that is best for them, and among equally good ones the one that is best for the principal. The principal earns the reward less the payment. Then:

- for every such design there is one with at most $d$ signals that earns the principal at least as much, with contracts and actions taken from the first;
- for all $d\ge 1$, $n\ge 2$ and $m\ge 2$ there is a case that has a best design and in which every best design sends at least $d$ signals;
- with $n=1$ or $m=1$, one signal and no payment are best.

*What it does not say.* It does not say how to find the best design, or how long that takes. In the cases of the second part, actions beyond the second are copies of work, and outcomes beyond the second never happen.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `signal_count`. Its parts are `states_suffice`, `needs_all_states` and `one_signal_suffices`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/contract-signal-count/Main.lean`. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* That $d$ signals are enough follows an argument of Kamenica and Gentzkow (*American Economic Review*, 2011, online appendix, Proposition 4) for a sender who only informs and does not pay. We add the contract to it. That $d$ signals can be needed we did not find in print. The authors show, with an example of three states, that as many signals as actions need not be enough.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the arXiv version, opened the works that Semantic Scholar lists as citing it as far as they could be had (at least eleven of thirteen), and looked at later work of the authors, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the SODA 2025 text, which is not free. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
