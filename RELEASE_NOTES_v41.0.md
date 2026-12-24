# The Price of Being Right, v41.0

24 December 2026. The monograph is one complete book (1317 pp.) and nine parts that can each be read alone. No result is removed.

| Part | Title | Pages | PDF |
|---:|---|---:|---|
| 1 | The four laws | 220 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part1.pdf) |
| 2 | Strategic trade | 258 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part2.pdf) |
| 3 | A market that pays all its bills | 125 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part3.pdf) |
| 4 | Contracts for trading capacity | 166 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part4.pdf) |
| 5 | The cost of trading | 259 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part5.pdf) |
| 6 | News that jumps | 77 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part6.pdf) |
| 7 | The watched agent | 31 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part7.pdf) |
| 8 | Audits and penalties | 125 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part8.pdf) |
| 9 | Measurement | 56 | [PDF](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/monograph/parts/the-price-of-being-right-v41.0-part9.pdf) |

## New since v40.1

- The monograph is now one complete book and nine parts, with results numbered by part. No result is removed.
- There are no profitable round trips on any transition solution with one insider either (with two or more this was shown in `v40.0`).
- The transition solution and the symmetric linear Markov equilibrium are unique in stated cases, computer-assisted for two and three insiders at a given cost parameter and for two or more insiders at a given rent.
- Capacity game: with a ceiling on the order rate, equilibria exist when the market maker prices on a coarse record of the order flow and approximate ones when the record is complete. When the fundamental is Gaussian and mean reverting and capacity is rented on demand, every equilibrium keeps a long-run price error of order `k^(1/3)` (computer-assisted) at a marginal capacity cost `k <= V_0/15`; no exact equilibrium of that game is known, and only an approximate one is proved, for small rent.
- With a proportional charge, a Brownian fundamental, a random announcement date or discounting, and a uniform initial error of the one half-width that belongs to the charge, an exact equilibrium is given in closed form, with orders that are singular in time. No uniqueness is claimed. Neither the proportional charge nor the band without trade is new.
- Lean 4: about 76,000 lines (75,918 with comments and blank lines, 4,132 `theorem` and `lemma` declarations), with no `sorry`, `admit`, `native_decide` or declared axiom. Lean certifies algebraic and finite-state cores, not the continuous-time theorems.

## Corrections to v40.1

Corrections to the public edition `v40.1`: no main theorem was false, one certificate is withdrawn. Several other sentences were wrong or incomplete; they are listed in [CHANGELOG.md](CHANGELOG.md). Numbers are those of v41.0; Certificates 8.23 to 8.25 were 5.23 to 5.25 in v40.1.

- Withdrawn: the certificate that one nonlinear deviation of finite amplitude requires a sanction above the one calibrated on linear deviations (Certificate 8.101 in drafts of this edition). Its program combined the payoff of one deviation with the law of the audit record of another. Whether such a deviation exists is open.
- Certificates 8.23 to 8.25 were stated in `v40.1` without written reductions. The reductions are now proved in an appendix of Part 8, and new programs carry the first two.
- Certificate 8.23 shows that one nonlinear perturbation improves on one linear deviation with rounded parameters, not that linear deviations are never optimal.
- Certificate 8.24 is a different, stronger statement. At v = 0.20, for every horizon of at least 100 and the sanction calibrated for that horizon on the order flow near the audit date, every stationary causal linear deviation that leaves the law of the order flow unchanged, other than the recommended strategy, has a negative net gain per unit of time. The ends of the horizon are not covered. The recalibration equations of the earlier programs were wrong and are replaced.
- Certificate 8.25 holds for stationary linear deviations that leave the law of the order flow unchanged, not for all causal linear deviations.
- A computer-assisted proof of the continuum theorem of Law IV had dropped a factor in two bounds; the corrected program passes and the theorem is unchanged.

The full list is in [`CHANGELOG.md`](https://github.com/sebthedoc/the-price-of-being-right/blob/v41.0/CHANGELOG.md).

## Evidence and status

- The register has 112 headline, 1123 statement and 33 open-problem records.
- 63 statements are computer-assisted, in whole or in one item: a computation is part of the proof, and they are labelled so.
- No external human referee has examined any statement. There is no human peer review of this edition.
- No evaluation of `v41.0` is claimed. The AI evaluations in `reviews/` and on the Reviews page of the companion site are of editions `v40.0` and `v40.1`.
- Zenodo archives this release after its publication and then assigns its version DOI; the concept DOI `10.5281/zenodo.25565264` resolves to the latest archived edition. arXiv still shows an earlier version.
- The book writes the gain of an order x at price p as x(mu - p) and does not say which asset this is. If the value mu reverts to its mean, the formula holds when each order is settled at the value of its date, or when the asset pays its holder for the reversion. A remark with the proof is planned for the next version.
- <!--M5-->Long runs of the compiled programs in `verification/generators/v400_fc_bifurcation/`, repeated on a second machine (macOS): `bracket.py`, `bracket2.py` and `confirm.py` ran to the end and reproduce the saved output, `bracket2.py` up to the order of the lines. The repeat of `optimise.py` and of the programs after it was still running at the time of release.<!--/M5-->

## Files

| File | Bytes | SHA-256 |
|---|---:|---|
| `the-price-of-being-right-v41.0.pdf` | 7,886,146 | `1f100e092f20477cc857a7aec626721575f889b5743ba27432ed6d242acf513c` |
| `the-price-of-being-right-v41.0-part1.pdf` | 1,753,816 | `9be8532fdfb9d4f1799a53d77541eeed0d7ac51f1f8a60f53014f3897e1fbaca` |
| `the-price-of-being-right-v41.0-part2.pdf` | 2,038,170 | `a73c9b24c0719b9a0fb339f74bba40425a22de729047da3aa7f02ee7bb681ff7` |
| `the-price-of-being-right-v41.0-part3.pdf` | 1,235,119 | `b206587a96ecba91ee46ce2854a1194e950f6a98f3a3bd274cbd9d0a45e28b8f` |
| `the-price-of-being-right-v41.0-part4.pdf` | 1,468,849 | `d0c2b63f20d3b6ffef357c17c61014e15c000661d718bc40fb1146283aea4c32` |
| `the-price-of-being-right-v41.0-part5.pdf` | 1,959,245 | `75372c5fc3c6d643acd241a6d773efd13833f97e96668757445fa9ed59cc6219` |
| `the-price-of-being-right-v41.0-part6.pdf` | 856,493 | `223b0c7ffbdc904ed31bcd2a0358ec6855712b40fad72f4e8b13baf78a4d51b9` |
| `the-price-of-being-right-v41.0-part7.pdf` | 552,069 | `2adebe148a0c451a1002b51c2215eed86fdd139c36b2a46d4164061348ed016b` |
| `the-price-of-being-right-v41.0-part8.pdf` | 1,239,072 | `b802b24684d1abe109e4a59377ae0afffe12fd6234d61e2d2fb31e153b75c1cc` |
| `the-price-of-being-right-v41.0-part9.pdf` | 732,982 | `98592128b62142c46ff4d3278c9b5e7d736caca185a25d301aaf2d0d671a31b6` |
