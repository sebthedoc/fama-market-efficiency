# Committing to a curve and randomizing, for every Sender

An answer to a question that Emir Kamenica and Xiao Lin called open. The proof in words is in [the PDF](kamenica-lin.pdf) (source: [`main.tex`](main.tex)), and in short in [`PROOF.md`](PROOF.md); [`Main.lean`](Main.lean) checks the whole statement.

## The words of the authors

*Commitment and Randomization in Communication*, arXiv 2410.17503v3 (13 November 2025), last paragraph of Section 5. The same words are in version 2.

> "In Online Appendix B.3, we analyze whether partial commitment being valuable (i.e., mandating a curve yields a strictly higher payoff than discretionary grades) implies that randomization under partial commitment is valuable (i.e., among the schemes that yield the mandated curve, every scheme that is optimal is unfair). Under the assumption that the school's preferences are supermodular, we establish that this is indeed the case (Theorem 6). Whether the conclusion of this result holds when preferences are not supermodular remains an open question."

Theorem 6 there: "Fix any strictly supermodular u_S. For a generic set of Receiver's preferences, if Sender values committing to a curve, then a curve-committed Sender values randomization."

The authors' version of October 2026 no longer has the question or Theorem 6, and gives no answer.

## Our statement

For finite non-empty sets of states, actions and messages and a prior that gives every state positive probability: for almost every Receiver in the cube of payoffs between 0 and 1, and for every Sender, if the curve payoff is above the cheap-talk payoff, then the curve payoff is above the best payoff of a curve equilibrium without mixing.

| | Kamenica and Lin, Theorem 6 | here |
|---|---|---|
| Sender | one fixed strictly supermodular payoff | every payoff |
| Receiver | a generic set, which may depend on Sender | almost every Receiver, one set for all Senders; it depends on the prior |
| messages | more than there are states and than there are actions | any non-empty finite set |
| prior | every state possible | every state possible |

## The print and the Lean file

| In print | In `Main.lean` |
|---|---|
| strategies of Sender and Receiver | `IsStrategy` |
| expected payoff | `EU` |
| the same distribution of messages | `SameCurve` |
| Receiver best responds | `ReceiverBR` |
| cheap-talk equilibrium, curve equilibrium | `CheapTalkEq`, `CurveEq` |
| every state sends one message for sure | `Partitional` |
| the three payoffs, each a maximum | `cheapTalkPayoff`, `curvePayoff`, `curvePartitionalPayoff`, each a least upper bound |
| partitional-unique-response | `PUR`; that almost every Receiver has it is proved (`ae_PUR`) |
| the answer | `PartialCommitment.commitment_to_curve_values_randomization` |

The least upper bounds are the maxima of the print, since the equilibria form compact sets. This is shown on paper only, and the theorem does not need it.

## Is it still open?

No earlier proof or disproof was found. Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution.

- The newest version of the paper (October 2026) on the pages of both authors, the lists of their later papers, and Xiao Lin's other papers offered there.
- The 12 works that cite the paper in Semantic Scholar: five of them searched by words in full text, the others by title and abstract. The 38 works that cite *Credible Persuasion* of Lin and Liu, by title.
- Zenodo and the web, by title, authors and topic.

Not opened: the text of Kreutzkamp and Lou (*Journal of Economic Theory*, 2025). OpenAlex and the search page of arXiv gave nothing on that day, and Google Scholar was not used. If you know an earlier answer, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).

## How to run the Lean file

In `proofs/lean/`, with [elan](https://github.com/leanprover/elan) installed:

    lake exe cache get
    lake env lean ../open-problems-solved/kamenica-lin/Main.lean

It prints the axioms behind the theorem: `propext`, `Classical.choice` and `Quot.sound`. In the main folder, `make verify-open-problems` does the same for every problem here and stops if a proof is unfinished.

## Credit

The model, the genericity condition and the theorem for supermodular Senders are Kamenica and Lin's. That no strategy with the same message distribution gains, and the test by cycles, is from Lin and Liu (*Credible Persuasion*, 2024). Prices from the absence of gaining cycles go back to Rochet (1987) and to the theory of optimal transport.

## Who checked it

The proof was found, written, put into Lean and read by AI systems. Another session than the one that wrote it compared the formal statement with the printed words. No human referee has seen it.
