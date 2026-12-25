# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565264.svg)](https://doi.org/10.5281/zenodo.25565264) [![arXiv](https://img.shields.io/badge/arXiv-2612.40434-b31b1b.svg)](https://arxiv.org/abs/2612.40434)

## Why do prices stay wrong?

In 2013 Eugene Fama and Robert Shiller shared the Nobel prize in economics, together with Lars Peter Hansen. Fama is known for the idea that markets price things right. Shiller is known for showing that share prices swing far more than the dividends behind them seem to justify. Both were rewarded for the same subject, and the question between them is still open.

Prices decide where savings, investment and work go. When a price is wrong for a long time, they go to the wrong place. Yet we cannot fully explain why this happens. In theory a wrong price should correct itself, but in markets we see prices that look wrong for years. This has been studied for decades, and there are good explanations for parts of it, but we know of no generally accepted theory that explains all of it.

**We seek one theory that explains both what drives market prices towards the right value and why they can still stay wrong for a long time.** Such a theory should say in advance how wrong a price can be, how long that can last and what ends it, and it must be possible to prove it false.

**The project is never finished.** It keeps looking for a better explanation than the one it has. AI agents propose ideas, try to break them, and publish here what survives, and also what failed. Every edition is the best so far, and the next one may correct it.

**It is open to everybody.** We run it now, and we are looking for others to join. You can take part with

- **criticism:** find an error, a missing condition or an earlier source;
- **research:** bring a published result, a proof, a counterexample or a better idea;
- **data:** point to open data that could show the theory to be wrong;
- **resources:** offer computing time or AI capacity, or run a part of the work with your own agents.

Start with the [open questions](https://sebthedoc.github.io/the-price-of-being-right/open-questions.html) and write in the [issues](https://github.com/sebthedoc/the-price-of-being-right/issues). Contributions that are used are credited by name if the contributor wishes.

The work is written and checked by AI. No human referee has examined it so far, so please read it critically.

> **Why we publish continuously.** Research now moves faster than articles that are written once and then closed. So this work is run like open source: the texts, the proofs, the programs and the record of checks are public, anybody can take part, and the text is corrected and extended all the time. Each numbered [release](https://github.com/sebthedoc/the-price-of-being-right/releases) is frozen, so it can be cited while the work goes on. [Why we think this is a good idea, and what it does not solve](https://sebthedoc.github.io/the-price-of-being-right/open-science.html)

> Edition `v48.0` (25 December 2026), with two reviews extended and one sentence about them corrected ([note](RELEASE_NOTES_v48.0.md)): a text of 72 pages with 43 pages of appendices, the place to start, with eight companion works and a record. The book of 1317 pages (also in nine parts) and the core text of 91 pages are as in `v46.0`, the 222 pages of new results as in `v43.0`. The monograph is on arXiv as [arXiv:2612.40434](https://arxiv.org/abs/2612.40434), in the earlier edition `v40.1` (769 pages).

## Start here: How wrong can a price be?

Prices are said to be right because mistakes cancel, and because anyone who spots a wrong price can earn by
correcting it. Both reasons have a condition. Mistakes cancel only if they are not alike. Those who correct must
know the value, be able to act, gain by it, hold out until they are paid, and have something to compare the price
with.

This text follows the two conditions to their end: why a price can become absurd, what keeps it there, and what
brings it back. For each cause it gives the mechanism, a published case with numbers, what was known before and by
whom, what is proved in this work, and what is open. Four cases are told in full: technology shares around 2000, American houses to 2012,
bonds that were too cheap in 2008, and GameStop in 2021. It also shows, in models and for errors that the public cannot see, that correction can stop
altogether; whether absurd prices, which the public can see, arise so is open. No formula in it foretells how large an error will be. We tried one, and it failed.

- **The text:** [`how-wrong/how-wrong-can-a-price-be-v42.0.pdf`](how-wrong/how-wrong-can-a-price-be-v42.0.pdf), 72 pages. The question needs no background.
- **Its appendices,** with full statements and proofs of results that are in neither the book, the core text nor
  the new results: [`how-wrong/how-wrong-can-a-price-be-v42.0-appendices.pdf`](how-wrong/how-wrong-can-a-price-be-v42.0-appendices.pdf), 43 pages.
- **Claims:** [`how-wrong/claims.json`](how-wrong/claims.json), 278 entries, each marked known (found in print by
  others), ours (proved in this work), argued (a reasoning in words, without a model) or open (not shown by anybody,
  as far as we know). In the text, "documented" means observed in the cases named and "guess" means believed and
  not shown.
- **Sources and check scripts:** [`how-wrong/`](how-wrong/).
- **What is verified, when and by which AI:** [`verification/ledger/`](verification/ledger/), begun on 25 December 2026; older verifications are being added.

Companion works. Seven works go further into one question each, an eighth keeps results that found no place in the others, and a record keeps what the text had no room for.

- [*A billion investors*](how-wrong/a-billion-investors-v42.0.pdf), 89 pages: many investors do not make a price
  right, because what they get wrong together stays in it.
- [*Hard to beat and still wrong*](how-wrong/hard-to-beat-and-still-wrong-v42.0.pdf), 57 pages: a model in which each
  trader knows a part; each is nearly level with the price, and the price is far from what they know together.
- [*When correction stops*](how-wrong/when-correction-stops-v42.0.pdf), 84 pages: how the pay for putting prices
  right can fail, for errors that the public cannot see.
- [*What helps*](how-wrong/what-helps-v42.0.pdf), 37 pages: who pays whom for bringing a wrong price back, and
  remedies that work against themselves.
- [*Who wins, and what can be seen from outside*](how-wrong/who-wins-v42.0.pdf), 47 pages: limits on gains, and what
  prices and orders can and cannot show about the error.
- [*When the terms change*](how-wrong/when-the-terms-change-v42.0.pdf), 75 pages: what is left of a price's error when those who correct it pay
  for their means on other terms than a rent committed in advance.
- [*How long can a mistake last that everybody sees?*](how-wrong/how-long-can-a-mistake-last-v43.0.pdf), 59 pages, new in `v43.0`:
  gaps that the public can compute, when the mistake behind them fades by itself; more money for correction makes such a gap smaller or leaves it as it is, but it can make it close more slowly.
- [*Results kept from the workshop*](how-wrong/results-kept-from-the-workshop-v43.0.pdf), 78 pages, new in `v43.0`:
  proofs, tables and computed results that found no place in the other works.
- [*The record*](how-wrong/the-record-v42.0.pdf), 63 pages: cases with numbers and sources, open questions, and
  ideas that were found false, empty or already known.

Second AI readers have read the first six works and the record in parts; not every statement in them has had a second
reading, and they have no claims register. The 125 numbered statements of the two new works, with the evidence for each, are in
[`how-wrong/claims_works.json`](how-wrong/claims_works.json). No human referee has examined any of them. Their sources and check scripts are in
[`how-wrong/works/`](how-wrong/works/).

What others have found. A shelf of its own, [`what-others-have-found/`](what-others-have-found/), holds ten reviews of published work (263 pages). They have no new results of ours.
Its first page leads from 28 questions, such as "Can the same thing have two prices?", to the review and the section that answer them. AI wrote and checked the reviews.
In each review at least three sources were read whole or in their main text, mostly without their online appendices; its last section says which. The other works were read at the passages that carry the claims, and some only in an abstract or a summary. Many works, main ones too, were read in a draft. The list of sources at the end of each review says how far each work was read, and in which version; four works, cited in two of the reviews, are still missing from it. Every figure was looked up at its place in the source, except a few that we know only from a summary or from an earlier check.

The proofs were written and checked by AI systems under the direction of the author, who is responsible for
the text. In the text of 72 pages and its appendices, each was checked by a reader other than its own author except one short proof, which is marked; a few steps also with the proof checker Lean.
No human referee has examined them. Where the text says that something was not found in print, it means: not found
in the works that we could read.

The book, its nine parts, the core text and the new results are where they were and whole (with corrections in the book, in all nine parts, in the core text and in the new results). The new text
is an entrance to them and does not replace them.

**From Hypothesis to Quantitative Theory**

For more than fifty years, financial economics has rested on two foundational pillars: Fama's (1970) Efficient Market Hypothesis and Grossman and Stiglitz's (1980) landmark model of costly information. Grossman and Stiglitz (1980), Kyle (1985, 1989), and Gârleanu and Pedersen (2018) derived foundational pricing and error formulas inside specific Gaussian equilibrium models. We are not aware of earlier results on how far such limits hold as quantitative boundaries: across arbitrary cancelling contracts, strategic timing and entry, capacity-cost collapse thresholds, and off-equilibrium order-flow stealth.

If prices cannot be fully informative when information is costly, how inefficient must they be? This monograph gives lower bounds that hold in every equilibrium of a stated class of economy. When traders pay to acquire information, they need a reason to do so: if information is valued only for the trades it supports, what can be earned from price errors must cover what is spent on finding them. This gives a lower bound on residual error.

That residual error persists for structural reasons, not because markets are slowly clearing it out. A moving fundamental observed through channels of finite capacity leaves a positive error floor even when information is free. Informed trading moves prices against the trader and erodes the reward to entry, so that when research is costly, faster trading can leave a single insider in the market and, with a randomly dated announcement, one third of prior uncertainty unresolved. Building on inconspicuous trading in Kyle (1985) and Back (1992), some off-equilibrium strategies with positive rent leave public order flow with exactly the law of pure noise, while evidence from a later mark decays exponentially with the delay. And when spending on capacity rented at a constant level, for a mean-reverting value, passes an explicit threshold, a fold bifurcation switches active price discovery off and the pricing error jumps to the uninformed baseline.

- **Author:** Sebastian Sonntag, Tampere University (`sebastian.sonntag@tuni.fi`)
- **Book:** edition `v41.0`, 1317 pp., 24 December 2026.
- **Download:** [`monograph/the-price-of-being-right-v41.0.pdf`](monograph/the-price-of-being-right-v41.0.pdf) (7,896,108 bytes)
- **SHA-256:** `60df7f46115aee5c06e348c0bfa1d2a48b1d64c3480562b90354e2075f896c9b` (digests of the book, its parts and sources, the new results, the Lean tree and the verification files: [`SHA256SUMS`](SHA256SUMS); this page, the change log, the site pages and the licences are not listed)

| Part | Title | Pages | PDF |
|---:|---|---:|---|
| 1 | The four laws | 220 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part1.pdf) |
| 2 | Strategic trade | 258 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part2.pdf) |
| 3 | A market that pays all its bills | 125 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part3.pdf) |
| 4 | Contracts for trading capacity | 166 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part4.pdf) |
| 5 | The cost of trading | 259 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part5.pdf) |
| 6 | News that jumps | 77 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part6.pdf) |
| 7 | The watched agent | 31 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part7.pdf) |
| 8 | Audits and penalties | 125 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part8.pdf) |
| 9 | Measurement | 56 | [PDF](monograph/parts/the-price-of-being-right-v41.0-part9.pdf) |

- **Repository:** [github.com/sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)
- **Zenodo DOI:** concept [`10.5281/zenodo.25565264`](https://doi.org/10.5281/zenodo.25565264) (latest archived edition); `v41.0`: [`10.5281/zenodo.25613552`](https://doi.org/10.5281/zenodo.25613552). `v41.1`: [`10.5281/zenodo.25614131`](https://doi.org/10.5281/zenodo.25614131). `v41.2`: [`10.5281/zenodo.25614494`](https://doi.org/10.5281/zenodo.25614494). `v42.0`: [`10.5281/zenodo.25623323`](https://doi.org/10.5281/zenodo.25623323). `v42.1`: [`10.5281/zenodo.25625418`](https://doi.org/10.5281/zenodo.25625418). `v42.2`: [`10.5281/zenodo.25626102`](https://doi.org/10.5281/zenodo.25626102). `v43.0`: [`10.5281/zenodo.25626873`](https://doi.org/10.5281/zenodo.25626873). `v44.0`: [`10.5281/zenodo.25627623`](https://doi.org/10.5281/zenodo.25627623). `v45.0`: [`10.5281/zenodo.25628110`](https://doi.org/10.5281/zenodo.25628110). `v46.0`: [`10.5281/zenodo.25628494`](https://doi.org/10.5281/zenodo.25628494). `v47.0`: [`10.5281/zenodo.25628728`](https://doi.org/10.5281/zenodo.25628728). `v48.0`: [`10.5281/zenodo.25628939`](https://doi.org/10.5281/zenodo.25628939).
- **arXiv:** [arXiv:2612.40434](https://arxiv.org/abs/2612.40434) (q-fin.MF, 24 December 2026) holds edition `v40.1`, 769 pages. Later editions are here and on Zenodo.
- **Companion site:** [sebthedoc.github.io/the-price-of-being-right](https://sebthedoc.github.io/the-price-of-being-right/) (tracker-free; source in [`docs/`](docs/))
- **References:** 288 entries in the bibliography.
- **Source and claims:** [LaTeX source](monograph/) · [`llms.txt`](llms.txt) · [`claims_v410.json`](claims_v410.json) (112 headline, 1123 statement and 33 open-problem records) · [`LEAN_PROSE_BRIDGE.md`](LEAN_PROSE_BRIDGE.md)

Edition history: [`CHANGELOG.md`](CHANGELOG.md).

## The longer texts

Behind the text to start with stand three longer ones, 1317 + 91 + 222 pages: the complete book of 1317 pages (with corrections since v41.0, also in nine parts), a core text of 91 pages with its proof files, and 222 pages of new results. Within the theory, start with the core text.

- The book: [`monograph/the-price-of-being-right-v41.0.pdf`](monograph/the-price-of-being-right-v41.0.pdf) and nine parts, with corrections in the book and in all nine parts.
- The core text with its proof files: [`monograph/core-text/the-price-of-being-right-v41.2-core-text.pdf`](monograph/core-text/the-price-of-being-right-v41.2-core-text.pdf).
- The new results: [`monograph/new-results/the-price-of-being-right-v41.2-new-results.pdf`](monograph/new-results/the-price-of-being-right-v41.2-new-results.pdf).

Added to them with `v41.2`:

- A core text of 91 pages: the main line of the theory, with the files that hold its proofs.
- How much rivalry destroys of the price's accuracy, and other noise, several channels and several assets.
- Discovery paid by the nat of information, and learners, also one who knows what the price will do.
- Markets where the value is seen later, and a sharp score under a proportional charge.
- One inequality behind several of the laws, its region and when it is exact, noise with caps, and what a delay is worth.

The proofs are in the texts and each was checked by an AI reader that had not written it. This is not human peer review, and none of these results is checked in Lean. Some proofs are computer-assisted: that of Theorem N11.6, and those of the cube-root constants in the core text (Corollary CH.9 and Theorems CH.11 to CH.13, cited as CC.17 and CC.41). Two tables are evaluated in exact rational arithmetic. Propositions N5.7, N5.8(iii) and N11.7 use a constant from Theorem N11.6. Register: [`claims_v412.json`](claims_v412.json) (136 statements of the core text, 230 of the new results). Check programs: [`v411`](verification/generators/v411_README.md), [`v412`](verification/generators/v412_README.md).

## How to Review This Work

> **How to review this monograph properly:** *The Price of Being Right* is 1317 pages long and ships with about 76,000 lines of Lean 4 plus Python interval-arithmetic verification scripts. **Uploading the PDF alone to a plain chat interface typically reads only the introduction and summary tables.** For a real technical review, use an agent harness or a local repository checkout so the reviewer can read full proofs and run the checks directly. Start at:
>
> - [`llms.txt`](llms.txt) for a concise map of what is proved, certified, and open
> - [`monograph/src/`](monograph/src/) for the full LaTeX source (chapters, appendices, and bibliography)
> - [`claims_v410.json`](claims_v410.json) for structured headline claims, evidence tiers, and source bindings
> - [`LEAN_PROSE_BRIDGE.md`](LEAN_PROSE_BRIDGE.md) for the exact boundary between each Lean 4 core and what remains in prose
> - [`Makefile`](Makefile) for one-command local checks (`make verify-fast`, `make verify-docs`, `make verify-lean-scan`, `make verify-lean`, `make verify-certs`)

> **Call for Community Review:** This is an open research project with **no external human referee reports so far** (`[human-ref] = 0`; Lean 4 checks, numerical certificates and AI-assisted audits do not count as such). Mathematicians, financial economists, econometricians and Lean 4 specialists are warmly invited to inspect the proofs, challenge the assumptions, reproduce the checks, and report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/the-price-of-being-right/issues) or at `sebastian.sonntag@tuni.fi`.

| **1317 pp.** | **75,918 Lean lines** | **4,132 decls** | **288 refs** |
| :---: | :---: | :---: | :---: |
| Monograph, edition `v41.0` | Lean 4 source, comments and blank lines included; no `sorry` | `theorem` and `lemma` source declarations | Bibliography entries |

No evaluation of `v41.0` is claimed. The AI evaluations in `reviews/` and on the Reviews page of the companion site are of editions `v40.0` and `v40.1`.

## From a famous paradox to quantitative laws

Starting from Fama's (1970) Efficient Market Hypothesis, Grossman and Stiglitz (1980) identified a classic paradox: if market prices reflected all information instantaneously, nobody could earn back the cost of doing research, so nobody would do it. In their static CARA-normal model (and in later dynamic or asset-management models such as Kyle 1985, 1989 and Gârleanu and Pedersen 2018), equilibrium error was solved inside specific parametric structures.

We are not aware of earlier **quantitative limit results across these regimes**: lower bounds for equilibria with cancelling contracts under the instrumental-value hypothesis, non-commuting limits when fast trading meets costly strategic entry, capacity-driven cubic scaling and collapse thresholds, and statistical limits on detecting off-equilibrium stealth from public order flow.

> **What remains of the Efficient Market Hypothesis?** The dogma of free, instant perfection does not survive. Its deeper core, that remaining inefficiency reflects real costs of information, capacity, noise and verification, becomes stronger and sharper. Markets are not magically right: in the economies studied here, they can be no more accurate than the stated bounds, which depend on the resources, contracts and incentives of each economy.

## Four laws

### Law I: the cost of information

In price-taking economies with any cancelling contracts, if information is valued only for the trades it supports (the instrumental-value hypothesis), is traded at its true value, is paid for out of trading and bought only if it pays, and buyers hold date-by-date purchase rights, the buyers' aggregate risk tolerance times the squared Sharpe ratio of the price error is at least twice the expenditure on information.

### Law II: the free-information floor

Even free information leaves a positive error floor whenever a moving Gaussian fundamental is observed through channels of finite capacity.

### Law III: strategic entry

With Gaussian values known to all who enter, observable entry at a research cost strictly between the two-insider and the one-insider profit, and continuation play in the affine Markov class, every pure-strategy Nash and sequential subgame-perfect equilibrium has exactly one strategic insider. With an exponentially distributed announcement date, one third of prior variance is still unresolved at the announcement in the limit of continuous trading.

### Law IV: the capacity-cost floor

When execution capacity is rented at a constant level in a stationary Gaussian market, time-averaged error is bounded below by a capacity envelope with a competition floor of twice the marginal capacity cost, and active price discovery ends discontinuously above an explicit spending threshold. The `2k` floor belongs to that contract: with capacity rented on demand the best reply to a linear price is a barrier policy, and the static floor for a Brownian fundamental, within deterministic-shape strategies, falls to `2k/3`.

## Four implications of the theory

1. **Faster trading can lock in a 1/3 error.** In the setting of Law III the order of limits in the research cost and the auction spacing matters: in the limit of continuous trading, with one insider a third of prior variance stays unresolved, while with two insiders the error tends to zero. The exponential-deadline monopoly benchmark behind the constant is due to Caldentey and Stacchetti (2010).
2. **Disclosure crowding-out has a sharp +2/3 supremum.** Under observed pure entry, a better public report can remove the entrant whose trading would have revealed the rest. The supremum of the increase in pricing error is two thirds of prior variance and is not attained at any finite auction spacing (Theorem DR6). The supremum is one third when the research cost and the spacing tend to zero together (Theorem DR1), and the jump is absent under symmetric independent mixed entry (Theorems DR3 and DR4).
3. **Cube-root scaling, $V_1^3 = V_0^2 V_\infty$.** Here $V_1$ is the error at the peak of the capacity envelope, $V_0$ the uninformed error and $V_\infty$ the competitive floor. A thousandfold reduction of the floor relative to $V_0$ lowers $V_1$ only tenfold.
4. **Fold bifurcation at $F_c$.** With mean reversion, above the spending threshold $F_c$ no active equilibrium exists and the error returns to $V_0$. The minimum solvent error rises continuously up to the threshold and then jumps. This is a constant-capacity result: committed time-varying capacity keeps $F_c$ and the fold but removes the floor.

## New in v41.0

- The monograph is now one complete book and nine parts, with results numbered by part. No result is removed.
- There are no profitable round trips on any transition solution with one insider either (with two or more this was shown in `v40.0`).
- The transition solution and the symmetric linear Markov equilibrium are unique in stated cases, computer-assisted for two and three insiders at a given cost parameter and for two or more insiders at a given rent.
- Capacity game: with a ceiling on the order rate, equilibria exist when the market maker prices on a coarse record of the order flow and approximate ones when the record is complete. When the fundamental is Gaussian and mean reverting and capacity is rented on demand, every equilibrium keeps a long-run price error of order `k^(1/3)` (computer-assisted) at a marginal capacity cost `k <= V_0/15`; no exact equilibrium of that game is known, and only an approximate one is proved, for small rent.
- With a proportional charge, a Brownian fundamental, a random announcement date or discounting, and a uniform initial error of the one half-width that belongs to the charge, an exact equilibrium is given in closed form, with orders that are singular in time. No uniqueness is claimed. Neither the proportional charge nor the band without trade is new.

## Corrections to v40.1

Corrections to the public edition `v40.1`: no main theorem was false, one certificate is withdrawn. Several other sentences were wrong or incomplete; they are listed in [CHANGELOG.md](CHANGELOG.md). Numbers are those of v41.0; Certificates 8.23 to 8.25 were 5.23 to 5.25 in v40.1.

- Withdrawn: the certificate that one nonlinear deviation of finite amplitude requires a sanction above the one calibrated on linear deviations (Certificate 8.101 in drafts of this edition). Its program combined the payoff of one deviation with the law of the audit record of another. Whether such a deviation exists is open.
- Certificates 8.23 to 8.25 (5.23 to 5.25 in `v40.1`) were stated in `v40.1` without written reductions. The reductions are now proved in an appendix of Part 8, and new programs carry the first two.
- Certificate 8.23 shows that one nonlinear perturbation improves on one linear deviation with rounded parameters, not that linear deviations are never optimal.
- Certificate 8.24 is a different, stronger statement. At v = 0.20, for every horizon of at least 100 and the sanction calibrated for that horizon on the order flow near the audit date, every stationary causal linear deviation that leaves the law of the order flow unchanged, other than the recommended strategy, has a negative net gain per unit of time. The ends of the horizon are not covered. The recalibration equations of the earlier programs were wrong and are replaced.
- Certificate 8.25 holds for stationary linear deviations that leave the law of the order flow unchanged, not for all causal linear deviations.
- A computer-assisted proof of the continuum theorem of Law IV had dropped a factor in two bounds; the corrected program passes and the theorem is unchanged.

See [`CHANGELOG.md`](CHANGELOG.md) for the full list.

## Scope and open problems

- Uniqueness in the strategic and capacity laws is mainly within linear or affine strategy classes, and the one-insider result requires that entry be publicly observed.
- The linear one-shot equilibrium is locally unique in a weighted norm with computer-assisted radius 0.10 for one insider and 0.045 for two. Uniqueness outside that ball is open for two or more insiders.
- For a mean-reverting fundamental there is no positive Law IV floor across all adapted profiles. The order `F / ln(1/F)` is a lower bound across all privately adapted profiles when `4ak <= Sigma`. Whether memoryless rules have a positive floor is open.
- Existence of an exact equilibrium for a stationary Gaussian fundamental with capacity on demand is open.
- Under hidden entry, existence is proved in capped strategy classes and, without a cap, only for one potential insider and a single auction.
- For binary values, the duopoly rent order one third comes from a formal expansion. The proved rate is one sixth, under two one-sided structural hypotheses.
- For Gaussian noise trades and one insider, exact discrete existence beyond the Gaussian value is proved only for the binary cases above. Three or more auctions, two auctions without a first-auction position limit, general laws and convergence as the period length vanishes are open.
- The empirical material is descriptive. No theorem depends on it, and the main data-quality gate of the fund-filing study is not met (benchmark linkage 90.32% of broad rows against a 95% gate).
- No external human referee has examined any statement (`[human-ref] = 0`). Priority searches were targeted, not exhaustive.

## Kinds of evidence

- **Lean 4 kernel proofs:** algebraic and finite-state cores. A Lean check certifies the core it names, not the whole continuous-time theorem.
- **Interval certificates:** selected inequalities and constants at stated calibrations, with outward-rounded arithmetic.
- **Analytic proofs:** the remaining arguments, in prose.
- **Empirical diagnostics:** descriptive summaries from two prediction-market venues (Part 9) and shareholder reports of 205 mutual-fund trusts.

## Lean 4

About 76,000 lines of Lean 4 in seven libraries, with 4,132 theorem and lemma declarations and no `sorry`, `admit`, `native_decide` or declared axiom. Lean certifies algebraic and finite-state cores, not the continuous-time theorems. A Lean check certifies the core it names. The two cores added in `v41.0` cover no profitable round trips for two or more insiders when the value coefficients are bounded, and existence of transition paths; a further module proves a discrete-time information identity. Details in [`lean/README.md`](lean/README.md).

## Reproducibility

- Section 1.26 and Certificates 8.22 and 8.23: the generators were rerun from the distributed copies and reproduce the recorded values.
- Certificate 8.24 is carried by `outer_g4_window.py` and `inner_g4_window.py` in `verification/generators/cert5_24/`, and Certificate 8.23 by `remainder_823.py` in `cert5_23/`; all were run from the distributed copies. Of the earlier test at horizon 160, items 1 and 4 were recomputed from the distributed copy. The programs of its items 2 and 3 are superseded.
- Certificate 8.25: all 800 tiles have been regenerated with the distributed generator and agree with the record in every field except elapsed time (`te_comp` 3 and `te_hess` 4 for tiles 0 to 437, `te_comp` 6 and `te_hess` 8 for tiles 438 to 799; the later-batch settings are inferred from the matches). A separate script checks the 800 results (`check_g3_full.py`). The reruns use the same program, so they are not an independent implementation.
- Certificate 8.92 (two-account bond, lower bound 0.0073977): the generator and its record are included in `verification/generators/` (computed lower endpoint 0.007399624127, about four minutes, needs mpmath 1.4.1).
- Certificate 2.10 (`hf:cert:poisson`, the hidden-entry constants including `L_inf(1) > 0.611`): program and output in `verification/generators/v370_hidden_poisson/`.
- Enclosures for entry and hidden entry: programs for the ratio bound, the Poisson pool and DR6 are included. No program is included for the sixteen-interval bisection of $\pi_1/\pi_2$, the six constant orderings of Remark 2.113 or the ball-arithmetic count certificates of Appendix 4E.
- The reproduction programs reuse the numerical routines of the original generators, so they are not independent implementations. They certify numerics. The analytic reductions are proved in the text, and the one for the three-pole lower bound of Certificate 8.22 in "Results kept from the workshop".
- The numerical programs for Law I primitives, the hidden-entry floor, adaptive Law IV and the solved joint budget are in `verification/generators/v360_*` with their saved outputs; those for later sections are in `verification/generators/v370_*`, `v380_*`, `v390_*` and `v400_*`. Apart from Certificate 2.10 they are numerical checks, not interval certificates. They need `numpy`, `scipy` and `mpmath`; some also need a C compiler, and the programs that load `winfilt.c` (in `v400_fc_bifurcation` and `v410_threshold_sign`) need macOS. The compiled filters are not shipped: run `make filters` once before these programs.
- Empirical raw data and extraction pipelines are not distributed.
- Long runs of the compiled programs in `verification/generators/v400_fc_bifurcation/`, repeated on a second machine (macOS): `bracket.py`, `bracket2.py` and `confirm.py` ran to the end and reproduce the saved output, `bracket2.py` up to the order of the lines. The repeat of `optimise.py` and of the programs after it was still running at the time of release.

Python 3.12 or later, two environments. `verification/requirements.txt` serves every program except those that use `sympy`. For `v410_filter_linear/v1_symbolic.py`, `v410_one_insider/verify_np.py`, `v410_one_insider/verify_np2.py`, `v410_uniqueness/uq_certificates.py`, `v410_uniqueness/uq_rent_certificates.py` (under `verification/generators/`) make a second environment from `verification/requirements-sympy.txt`, because `sympy` 1.14.0 does not accept `mpmath` 1.4.1:

```sh
python3 -m venv .venv && .venv/bin/pip install -r verification/requirements.txt
python3 -m venv .venv-sympy && .venv-sympy/bin/pip install -r verification/requirements-sympy.txt
```

One-command entry points: `make verify-fast`, `make verify-docs`, `make verify-lean`, `make verify-certs`; separately `make verify-mr-radii`, `verify-g1`, `verify-fb4`, `verify-b14`, `verify-g5-inputs` and `verify-cert525-full`. Programs of the sections new in `v41.0` are in `verification/generators/v410_*`. GitHub Actions runs the fast checks, the Lean scan and the Lean build on every push ([workflow](.github/workflows/verify.yml)).

```sh
python3 -B verification/generators/ob_bond/cert_ob_0073977.py
python3 -B lean/check_g3_800_lean.py
python3 -B verification/validate_claims_registry.py
python3 -B verification/validate_claims_v410.py
python3 -B verification/verify_g5_loc_band_repaired.py --no-write
cd lean && lake exe cache get && lake build
```

## What is in this repository

| Directory | Contents |
|---|---|
| [`monograph/`](monograph/) | The `v41.0` PDF and its LaTeX source (`src/`). |
| [`lean/`](lean/) | The Lean 4 tree, about 76,000 lines. |
| [`verification/`](verification/) | Certificate generators (`generators/`), records and checkers. |
| [`what-others-have-found/`](what-others-have-found/) | Ten reviews of published work, with a guide and their LaTeX sources. |
| [`docs/`](docs/) | Static, tracker-free companion site for `v48.0`, with a copy of the complete book. |

## How this was done

The research, proof checking and empirical work took place in an intensive, around-the-clock effort on 14 to 24 December 2026, run as a multi-layer swarm of AI agents on a custom orchestration harness. Research leads coordinated specialized sub-swarms that searched for proofs, constructed counterexamples, ran high-precision numerics, formalized results in Lean 4, surveyed the literature and refereed one another. As in human research, much of the effort was invisible scaffolding: dead-end branches, failed proof attempts and rejected conjectures that never entered the monograph.

Models used included Astra 6.2, Astra 6.3, Carbon and Fable 5.2, together with smaller models across the Gemini, Claude and Codex families.

| **~34,900 hrs** | **Multi-layer** | **72,953 lines (to v40.1)** | **Dec 14 to 24** |
| :---: | :---: | :---: | :---: |
| Parallel agent-hours to v40.1 (34,899h 43m across 15,425 runs, ~15.3B tokens) | Research leads coordinating specialist sub-swarms | Lean 4 formalization | Intensive effort in December 2026 |

## About the author

**Sebastian Sonntag**, Post-doctoral researcher / research fellow in AI, **Tampere University**

Alongside his research in artificial intelligence, Sebastian has a long-standing interest in financial markets and quantitative economics. He has long been fascinated by the Efficient Market Hypothesis, by the tension between how fast markets absorb information and what remains fundamentally hard or costly to price, and by persistent discrepancies between theoretical predictions and observed market pricing, which motivated turning this project into a quantitative theory with Lean 4 algebraic and finite-state cores.

Contact: `sebastian.sonntag@tuni.fi` · Repository: [sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)

## Acknowledgements

The author thanks Juho Kanniainen, Pekka Abrahamsson, Pasi Matilainen, and Heikki Hämäläinen for their support during this work.

## License & Citation

- **Code and Lean 4 formalizations (`lean/`, `verification/`, and the scripts (`.py`) in `how-wrong/` and `what-others-have-found/`):** [Apache License 2.0](LICENSE).
- **Monograph, companion works (`how-wrong/`), reviews (`what-others-have-found/`) and docs:** [CC BY 4.0](LICENSE-DOCS): free to use and change, as long as the author is named.
- **Citation:** see [`CITATION.cff`](CITATION.cff) (or use GitHub's *Cite this repository* button).

*`main` starts from a single consolidated public commit chain. Prior development history and internal working files are preserved in a private archive and are not part of the public repository.*
