# Programs for *Can more correction keep a price wrong?*

They need Python 3; `theorems` and `theorems-again` also need NumPy. All inputs are invented. They try the theorems on made-up markets and prove nothing.

| Program | What it tries |
|---|---|
| `theorems` (argument 1 to 4), `theorems-again` | Theorems of Sections 4 and 6: does an error last where the text says so, and only there; rest or swing. The second was written by the reader of the proofs |
| `condition` (outputs `-save`, `-money`, `-rand`) | Section 5: the example with and without correctors, the amount of money; random cases of the condition |
| `least-size` | the example with talk only; the least size of an error when units come anyway |
| `areas` | Section 1: size and length of the boom, and when a small held error has added up to as much |
| `boom-ends`, `boom-ends-again` | Theorem 5.2: the identity behind the proof; runs without correctors. The second was written by the reader of the proof |
| `drain` | how long a held error stands when the correctors' money drains away |
| `keep` | Section 5 once more, written by a second reader |

The programs use letters of their own: `k` is the bill `h` in `theorems` and the answer of units in `condition`, `w` or `mu` the rate at which units go, `om` the drain.
