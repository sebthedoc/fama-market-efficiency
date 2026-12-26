# A payment that sees only what was asked can fail with three states

When you ask people for a belief without disturbing their choice, may the payment look only at what was asked?

*Who asked.* Marcin Pęski and Colin Stewart, Nondistortionary Belief Elicitation, arXiv:[2506.12167](https://arxiv.org/abs/2506.12167)v2, 2 April 2026. In footnote 19 on page 31 they write about a restriction on the payment:

"When there are three states, we do not know whether this restriction has any bite"

Somebody chooses among several actions, and what an action earns depends on an unknown state of the world. After the choice one also wants to know what the person believes. So the person is asked one question, for example how likely state $1$ is, and which question it is may depend on the action chosen. The answer is paid for. The payment has to do two things at once: the honest answer must be the only best one, and the wish to be paid well for the answer must not change the choice of the action. If a payment does both, the question *can be asked with honest incentives*.

The restriction is on what the payment may depend on. The person receives a weighted sum of what the action earns and a reward for the answer. The reward may look at the answer and at the realized value of what was asked, but not at the state itself. If the question was how likely state $1$ is, the reward sees whether state $1$ occurred. If it did not, the reward does not see whether it was state $2$ or $3$.

*The answer.* Yes, the restriction can have bite with three states, for some decision problems and questions. We give one: a problem with three states and four actions. Its questions can be asked with honest incentives if the payment may depend on the state. They cannot be asked under the restriction, not even if there is a different reward rule for each action.

*What it means for prices and markets.* Surveys ask investors and managers how likely they hold a fall in prices or a default, often right after they have made a choice that depends on the same belief. It is natural to pay for such answers by looking only at the event that was asked about. The example shows that this can be too little. Then either the answer or the choice is distorted, whatever the rule. A reward that also looks at what else happened can repair it. We do not say how often this occurs in practice.

*An example with invented figures.* This is the problem of the theorem. A trader chooses one of four positions. The price will fall, stay or rise. The table shows what each position earns, in euros, and what the trader is asked afterwards.

| Position | Price falls | Price stays | Price rises | Question |
|---|---|---|---|---|
| $a$ | $0$ | $0$ | $0$ | How likely is a fall? |
| $b$ | $-24$ | $72$ | $-120$ | How likely is a fall? |
| $c$ | $-65$ | $95$ | $-145$ | How likely is it that the price stays? |
| $d$ | $-15$ | $65$ | $-175$ | How likely is a rise? |

Consider a trader who holds a fall for likely with $\frac{9}{16}$, no change with $\frac{11}{32}$ and a rise with $\frac{3}{32}$. Then $a$ and $b$ are equally good and better than $c$ and $d$. With the payment of our proof, which sees the state, an honest answer is worth $81$ points after $a$ and also after $b$, and the answer $\frac{1}{2}$ is worth one point less. So the trader has no reason to prefer $a$ or $b$ and a reason to be honest.

Why does no reward work that sees only whether what was asked occurred? At a belief where two positions are equally good, the honest answers after both must be worth the same. Follow such beliefs around: from $a$ over $c$ to $b$ and back to $a$. This forces the honest answers $\frac{1}{16}$ and $\frac{3}{16}$ after $a$ to be worth the same. Another round, over $b$ and $d$, forces the same for $\frac{9}{16}$ and $\frac{11}{16}$. But a rule under which only honest answers are best gives the honest answer a value that is strictly convex in the probability. Such a function cannot have two equal values on the left and two equal values on the right.

*The exact theorem.* There are finitely many states $\theta$ and actions $a$ with payoffs $u(a;\theta)$. No two actions have the same payoffs, and each action is the only best one for some belief. A *question* is a function $X(a;\theta)$: after action $a$ the person is asked for its expected value. A payment is a bounded function $V(r,a,\theta)$ of the answer $r$, the action and the state. It works if for every belief $p$ the pairs $(r,a)$ with the greatest expected payment are exactly those in which $a$ is a best action for $u$ and $r$ is the expected value of $X(a;\cdot)$ under $p$. The theorem says that there are $u$ and $X$ with three states and four actions for which

- some payment works, but
- no payment of the following form works, for any $\alpha$ with $0\lt\alpha\lt1$ and any function $V_0$, bounded or not:

$$
V(r,a,\theta)=\alpha u(a;\theta)+(1-\alpha)V_0(r,a,X(a;\theta)).
$$

*What it does not say.* This is one problem with three states and four actions and not a rule for all. We do not say for which problems the restriction matters, nor anything about problems with three actions. We read the reported belief as in the model of the article, where the answer is one number. If the person reports a probability for each state instead, the same argument works on paper, and this is not in Lean.

*Lean.* The theorem to read is `restriction_has_bite` in [Main.lean](Main.lean); `restriction_has_bite_common` says the same for one reward rule for all actions. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/peski-stewart-value-only-payment/Main.lean`. The file defines the decision problem, the questions and both kinds of payment.

*Known before.* The model is by Pęski and Stewart, and so is the idea of following equal values along the borders between actions. Their Figure 3 shows a problem with three states whose questions cannot be asked under the restriction. The article does not say whether they can be asked without it. That a rule which rewards only the honest answer has a strictly convex value goes back to Savage (1971).

*How we searched.* On 26 December 2026 we read the footnote in four versions of the article, looked into later work and slides of the authors, a paper that cites the article (arXiv:2602.10474), and the older literature on payments for stated beliefs by Lambert and by Frongillo and Kash. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Not read: OpenAlex, the journal version of Morris and Ui (2004), which the article cites, and Savage (1971). Google Scholar's list of citing works could not be opened.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). Two AI sessions that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
