# Open problems of others, solved

Each folder holds one question that its authors, or later ones, have called open in print, and our answer to it. An answer stands here only if it settles the question as it was asked (where it settles a part, the table says so), if a search found no earlier solution, and if Lean has checked the statement; the page of each problem says what Lean covers.

| The question | Said to be open | The answer | Proof | Lean | Since |
|---|---|---|---|---|---|
| [If somebody who informs others gains by binding themselves to how often each message is sent, must they then also gain by mixing messages, whatever their preferences are?](kamenica-lin/) | E. Kamenica and X. Lin, Commitment and Randomization in Communication, arXiv 2410.17503v3 (2025), end of Section 5 | Yes, for every Sender and almost every Receiver | [3 pages](kamenica-lin/kamenica-lin.pdf) | [`Main.lean`](kamenica-lin/Main.lean) | v53.14 |
| [When an adviser's interest is known to all, can every pair of payoffs that they and the listener can have be had with plain recommendations of one action each?](lipnowski-ravid/) | E. Lipnowski and D. Ravid, Cheap Talk With Transparent Motives, Econometrica 88(4) (2020), Online Supplement, C.2.3, p. 6 | No, by an example with six states and five actions | [3 pages](lipnowski-ravid/lipnowski-ravid.pdf) | [`Main.lean`](lipnowski-ravid/Main.lean) | v53.14 |
| [Can a market climb back from a fire sale and still stop too low?](fire-sale/) | Bertschinger, Hoefer, Krogmann, Lenzner, Schuldenzucker and Wilhelmi, arXiv 2206.14429, version 3, 2023, page 9; AAMAS 2023 | The conjecture is right: after a fire sale, buying back step by step can stop at a price where nobody wants to stop. | [in words](fire-sale/PROOF.md) | [`Main.lean`](fire-sale/Main.lean) | v53.15 |
| [Does a bettor ever gain by adjusting the stake less often?](betting-frequency/) | Hsieh, Barmish and Gubner, American Control Conference, 2018, Conjecture 1 | The conjecture is right: the longer a bettor must wait before adjusting the stake, the slower the best possible growth, or at most as fast. | [in words](betting-frequency/PROOF.md) | [`Main.lean`](betting-frequency/Main.lean) | v53.15 |
| [Can the formula of every automatic market maker be made concave?](market-maker/) | Frongillo, Papireddygari and Waggoner, ITCS 2024; arXiv 2302.00196, version 2, page 7 | The conjecture is right: some automatic market makers have no concave formula that fits all their reserves. | [in words](market-maker/PROOF.md) | [`Main.lean`](market-maker/Main.lean) | v53.15 |
| [Does a high enough cost of trading stop sellers from buying back?](flat-impact/) | Deep and Rachev, arXiv 2612.01403, 2026, Question 4.3 | Yes: if the effect of a trade on the price fades slowly at first, no cost of trading rules out that sellers buy back. | [in words](flat-impact/PROOF.md) | [`Main.lean`](flat-impact/Main.lean) | v53.15 |
| [Does the shortcut for the best use of limited attention always give the true answer?](relaxation/) | Tanaka, Zinage, Ugrinovskii and Skoglund, arXiv 2202.02880, 2022, page 11; *IEEE Transactions on Automatic Control*, 2024 | No: the shortcut for finding the best way to watch moving values can promise a lower cost than any fixed way of watching reaches. | [in words](relaxation/PROOF.md) | [`Main.lean`](relaxation/Main.lean) | v53.15 |
| [Can a cleverer way of watching a moving value do with less information?](tanaka-conjecture/) | Tanaka, Skoglund and Ugrinovskii, arXiv 1709.03026, version 1, 2017, page 5, Conjecture 1 | The conjecture is right: in the long run no way of watching a moving value needs less information than the best linear one. | [in words](tanaka-conjecture/PROOF.md) | [`TSU/Main.lean`](tanaka-conjecture/TSU/Main.lean) | v53.16 |

In each folder:

- `README.md`: the words of the authors beside our statement, what was searched and what could not be opened, and the works that the proof leans on.
- the proof in words: in `PROOF.md`, on the page of the problem, or as a PDF with its LaTeX source (`main.tex`).
- `Main.lean`: definitions, statement and proof in one file, with plain words beside each definition. A longer proof is a project of several files; the table then names the last one, and `make verify-open-problems` compiles the others first.

## How to run the Lean files

You need [elan](https://github.com/leanprover/elan). The version of Lean and of its library Mathlib is that of [`proofs/lean/`](../lean/). In the main folder of the repository:

    make verify-open-problems

This fetches the compiled library first (several gigabytes), runs each file and prints the axioms behind the theorems named in `problems.json`. It fails if a proof is unfinished or if a theorem rests on anything but `propext`, `Classical.choice` and `Quot.sound`. For one file, in `proofs/lean/`: `lake env lean ../open-problems-solved/NAME/Main.lean`.

## What the check does not cover

Lean checks that the formal statement follows. Whether that statement says what the authors asked has to be read by a person or another reader: the page of each problem sets the two side by side. A search can miss a solution. If you know an earlier one, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues). The proofs were written and read by AI systems, and no human referee has seen them.
