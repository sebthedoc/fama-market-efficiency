# What it costs a seller that nobody can hold them to the rules

Does it cost a seller something if nobody can hold them to their own rules?

*Who asked.* Jamie Tucker-Foltz and Richard Zeckhauser, Cheap Talk in Bilateral Trade, [arXiv 2606.01250](https://arxiv.org/abs/2606.01250), version 1 of 31 May 2026, page 10, footnote 3:

"If we drop the requirement that seller's allocation satisfies ex post IR, then this transformation shows that any commitment mechanism can be made credible. However, we do not know if the combination of credibility and ex post IR constraints can reduce the seller's optimal utility relative to their commitment profit. Computational experiments failed to find any such examples."

Rules are credible if the seller never gains by breaking them in a way that the buyer cannot notice. The second condition, ex post IR, says that somebody never ends with a loss. The footnote does not say plainly who. The words "seller's allocation" point to the seller, or to both sides. Our theorem is about the reading in which the buyer is protected: the buyer may walk away with no goods and no payment.

*The answer.* If the buyer is protected, the two together can lower the profit. In an example with two goods, a seller who is bound to the rules earns $2$ on average, and one who is not earns at most $11/6$, whatever rules they announce.

*What it means for prices and markets.* A seller often knows something about their own costs that the buyer does not. If the rules of the sale bind the seller, they can contain a deal that is bad for the seller too, because it keeps buyers from claiming what is not so. A seller who is not bound will avoid that deal: they act as if their costs were others and hand over the good that is cheaper for them. The buyer sees nothing wrong. A higher price in just that case would repair it, but then the buyer would end with a loss and walk away. So the seller cannot earn the full amount. This is one reason why a seller may gain from an auction house or a platform that holds them to their own rules.

*An example with invented figures.* A seller offers two goods, and the buyer needs at most one. Half of all buyers hold the first good to be worth $6$ and the second $2$. The other half hold each to be worth $4$. Half of all sellers have costs of $2$ for the first good and $7$ for the second, the other half $3$ and $5$. Nobody sees the kind of the other.

A seller who is bound announces this. Who names the first kind of buyer gets the first good for $6$. Who names the second kind gets a good for $4$: the first good if the seller's costs are $2$ and $7$, the second if they are $3$ and $5$. An honest buyer ends with exactly $0$. A buyer of the first kind who names the second gains $2$ or loses $2$ with equal chances, so there is nothing in it. The seller earns $4$, $3$, $2$ and $-1$ in the four cases, $2$ on average.

A seller with costs $3$ and $5$ who is not bound would rather hand over the first good for $4$. That earns $1$ in place of a loss of $1$, and the buyer cannot tell. But then every buyer would name the second kind. The theorem says that no other rules make this good: with rules that the seller has no reason to break and a buyer who never ends with a loss, the seller earns at most $11/6$, about $8$ percent less.

*The exact theorem.* The goods, buyers and sellers are those of the example, and all four pairs are equally likely. A buyer of type $i$ has values $v_i$ and a seller of type $k$ costs $c_k$. A protocol gives each side finitely many plans, and to each pair of plans a chance draw, with finitely many outcomes, of shares $x\in[0,1]^2$ of the two goods and a payment $p$. Each type has a plan that is meant for it. Suppose that

- no type of buyer gains on average by another plan;
- $v_i\cdot x-p\ge 0$ in every outcome that can happen when both sides keep to their plans;
- no type of seller gains on average by the whole plan of the other type.

Then the seller earns at most $11/6$ on average. A protocol with the first two properties earns $2$.

The third property is the least that credible rules must have, since a buyer who does not see the costs can never notice such a change of plan. Every fuller meaning asks for more, so the bound holds for it as well.

*The other readings.* If both sides are protected, the example above shows no difference: the best profit is $7/4$ with and without credible rules. Another example does. Let the two kinds of buyer have the values $(3,7)$ and $(7,4)$ and the two kinds of seller the costs $(2,5)$ and $(1,6)$. With both sides protected, a seller who is bound earns $33/8$ on average, and one who is not at most $65/16$. These figures come from linear programs that were computed twice, by two separate programs. They are not in Lean. If only the seller is protected, neither example shows a difference under the least meaning of credible, and under fuller ones the question is open.

*A correction.* In version 53.18 this entry called the question answered as a whole. That was too much, and it now stands among the parts. The theorem and the Lean file are the same.

*What it does not say.* Under the least meaning just named, $11/6$ is reached. Under a fuller one the best may be lower, and we have not found it. How large the loss can be in other markets is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `CredibleIR.credibility_costs`. The parts are `CredibleIR.credible_le` (at most $11/6$), `CredibleIR.commitment_two` (the protocol that earns $2$) and `CredibleIR.bound_reached`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/credible-expost-ir-gap/Main.lean`. Lean has protocols with finitely many outcomes. The bound uses averages only, so it holds beyond them; that is on paper.

*Known before.* The question and the model are the work of the authors. The notion of credible rules is that of Akbarpour and Li (*Econometrica*, 2020). Banchio, Skrzypacz and Yang ([arXiv 2509.21439](https://arxiv.org/abs/2509.21439)) treat a seller with a private cost and several buyers of one good; we know this work by its summary. The older theory of a seller who knows more than the buyer (Maskin and Tirole, 1990; Mylovanov and Tröger, 2012 and 2014) asks that the buyer expects no loss, not that there is none in the end. We know it by summaries too.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the later papers of both authors on arXiv, at Zenodo, and at arXiv and the web by title, authors and topic. Semantic Scholar listed no work that cites the paper. We found no earlier solution. OpenAlex gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
