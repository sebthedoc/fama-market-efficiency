# Two people cannot go on halving their beliefs together

Which series of announced beliefs can come from two people who start from the same belief?

*Who asked.* Alfredo Di Tillio, Ehud Lehrer and Dov Samet, Monologues, dialogues, and common priors, *Theoretical Economics* 17 (2022), pages 587 to 615, on page 596:

"Unlike part (i), part (ii) of Theorem 2 assumes strictly internal sequences. We conjecture that part (ii) holds also for just internal sequences, but our construction of the learning process required the assumption of strictness."

Part (ii) says: "If every selection from a pair of strictly internal sequences is a positive monologue, then the pair of sequences is a positive dialogue with a common prior." Internal means that every belief lies strictly between $0$ and $1$; strictly internal, that they also stay away from $0$ and $1$.

*The answer.* The conjecture is false. If both people announce $1/2,1/4,1/8,\dots$, the condition is met, and the two series are not a positive dialogue with a common prior.

*What it means for prices and markets.* Two analysts tell each other again and again how likely they think it is that a firm will fail. Each hears the other, learns something new in between, and announces again. Can an outsider tell from the announcements alone whether the two started from the same view and reason rightly? The authors gave a test that looks at one series at a time. The theorem shows that the test is not enough when beliefs come close to certainty. One analyst alone can halve the chance of failure for ever. Two who hear each other and began alike cannot: at each step, whoever of them leaves the common path takes with them only little of the chance of failure, and the rest does not add up.

*An example with invented figures.* One person alone: the chance that all goes on as described is $1/2$. What the person knows at the four first steps had a chance of $1$, $2/3$, $4/7$ and $8/15$ beforehand, and the chance of failure given that knowledge is $1/2$, $1/4$, $1/8$ and $1/16$. Now two people. Suppose that the whole exchange had a chance of at least $1$ in $100$ beforehand. The proof shows that this chance times the number of steps is at most $6$. So they can both halve their estimates for about $600$ steps at most, and not for ever.

*The exact theorem.* There is a finite or countable set of states with probabilities, the same for both people, and an event. At every stage each announces the probability of the event given what they know; then both learn the two announcements. A series of beliefs is a positive monologue if one person can announce it, step by step with ever finer knowledge, in a state where all they ever learn has positive probability. A pair of series is a positive dialogue if this holds for both in the exchange just described. A selection takes at each stage the belief of one of the two. For the pair with $p_k=2^{-k}$ on both sides:

- every belief lies strictly between $0$ and $1$;
- the only selection is the series itself, and it is a positive monologue;
- the pair is not a positive dialogue with a common prior.

*What it does not say.* Theorem 2 of the authors stands as printed. Which pairs of series that come close to $0$ or $1$ are positive dialogues stays open. Nothing is said about people who start from different beliefs.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `DLS.conjecture_false`; its two halves are `positiveMonologue_a` and `not_dialogue`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/dialogue-consistency-conjecture/Main.lean`. Lean counts the stages from $0$.

*Known before.* The model and the theorems for monologues and dialogues are the work of the authors. Our pair is their Example 5, two equal series, without the condition that beliefs stay away from $0$ and $1$.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the published text, and looked at later work of the authors, at works that cite the article, at arXiv, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Three works that cite the article were seen in summary only. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
