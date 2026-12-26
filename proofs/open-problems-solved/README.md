# Open problems of others, solved

Each folder holds one question that its authors, or later ones, have called open in print, and our answer to it. An answer stands here only if it settles the question as it was asked, if a search found no earlier solution, and if Lean has checked the whole statement.

| The question | Said to be open | The answer | Proof | Lean | Since |
|---|---|---|---|---|---|
| [If somebody who informs others gains by binding themselves to how often each message is sent, must they then also gain by mixing messages, whatever their preferences are?](kamenica-lin/) | E. Kamenica and X. Lin, Commitment and Randomization in Communication, arXiv 2410.17503v3 (2025), end of Section 5 | Yes, for every Sender and almost every Receiver | [3 pages](kamenica-lin/kamenica-lin.pdf) | [`Main.lean`](kamenica-lin/Main.lean) | v53.14 |
| [When an adviser's interest is known to all, can every pair of payoffs that they and the listener can have be had with plain recommendations of one action each?](lipnowski-ravid/) | E. Lipnowski and D. Ravid, Cheap Talk With Transparent Motives, Econometrica 88(4) (2020), Online Supplement, C.2.3, p. 6 | No, by an example with six states and five actions | [3 pages](lipnowski-ravid/lipnowski-ravid.pdf) | [`Main.lean`](lipnowski-ravid/Main.lean) | v53.14 |

In each folder:

- `README.md`: the words of the authors beside our statement, what was searched and what could not be opened, and the works that the proof leans on.
- the proof in words, as PDF and as LaTeX source (`main.tex`). To build it: `make text T=proofs/open-problems-solved/NAME/main.tex`.
- `Main.lean`: definitions, statement and proof in one file, with plain words beside each definition.

## How to run the Lean files

You need [elan](https://github.com/leanprover/elan). The version of Lean and of its library Mathlib is that of [`proofs/lean/`](../lean/). In the main folder of the repository:

    make verify-open-problems

This fetches the compiled library first (several gigabytes), runs each file and prints the axioms behind the theorems named in `problems.json`. It fails if a proof is unfinished or if a theorem rests on anything but `propext`, `Classical.choice` and `Quot.sound`. For one file, in `proofs/lean/`: `lake env lean ../open-problems-solved/NAME/Main.lean`.

## What the check does not cover

Lean checks that the formal statement follows. Whether that statement says what the authors asked has to be read by a person or another reader: the page of each problem sets the two side by side. A search can miss a solution. If you know an earlier one, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues). The proofs were written and read by AI systems, and no human referee has seen them.
