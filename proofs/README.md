# The theory

The results with full proofs. The short way through is the [core text](core-text/the-core-text.pdf); the [new results](new-results/the-new-results.pdf) hold what was added since; the nine parts can each be read alone. The whole theory as a single file is [`the-theory-as-one-book.pdf`](the-theory-as-one-book.pdf): the nine parts in order, followed by the record (claims ledger, Lean chapter, satellite results and open problems). Results have the same number in a part and in the book. The book and its parts are edition `v41.0` with the corrections made since then, the last in `v46.0`; their title pages still name `v41.0`.

The first complete version is on arXiv as [arXiv:2612.40434](https://arxiv.org/abs/2612.40434) (q-fin.MF, 24 December 2026): edition `v40.1`, 769 pages, here as [release `v40.1`](https://github.com/sebthedoc/the-price-of-being-right/releases/tag/v40.1). It stays as it was. What was wrong in it is named below and in the [change log](../releases/CHANGELOG.md).

Until edition `v49.1` the Lean files stood in `lean/`. Addresses that begin with `lean/` in the book, in the registers of claims and in the bridge now begin with `proofs/lean/`.

## From hypothesis to quantitative theory

For more than fifty years, financial economics has rested on two foundational pillars: Fama's (1970) Efficient Market Hypothesis and Grossman and Stiglitz's (1980) landmark model of costly information. Grossman and Stiglitz (1980), Kyle (1985, 1989), and Gârleanu and Pedersen (2018) derived foundational pricing and error formulas inside specific Gaussian equilibrium models. We are not aware of earlier results on how far such limits hold as quantitative boundaries: across arbitrary cancelling contracts, strategic timing and entry, capacity-cost collapse thresholds, and off-equilibrium order-flow stealth.

If prices cannot be fully informative when information is costly, how inefficient must they be? This monograph gives lower bounds that hold in every equilibrium of a stated class of economy. When traders pay to acquire information, they need a reason to do so: if information is valued only for the trades it supports, what can be earned from price errors must cover what is spent on finding them. This gives a lower bound on residual error.

That residual error persists for structural reasons, not because markets are slowly clearing it out. A moving fundamental observed through channels of finite capacity leaves a positive error floor even when information is free. Informed trading moves prices against the trader and erodes the reward to entry, so that when research is costly, faster trading can leave a single insider in the market and, with a randomly dated announcement, one third of prior uncertainty unresolved. Building on inconspicuous trading in Kyle (1985) and Back (1992), some off-equilibrium strategies with positive rent leave public order flow with exactly the law of pure noise, while evidence from a later mark decays exponentially with the delay. And when spending on capacity rented at a constant level, for a mean-reverting value, passes an explicit threshold, a fold bifurcation switches active price discovery off and the pricing error jumps to the uninformed baseline.

- **Author:** Sebastian Sonntag, Tampere University (`sebastian.sonntag@tuni.fi`)
- **Book:** edition `v41.0`, 1318 pp., 24 December 2026.
- **Download:** [`proofs/the-theory-as-one-book.pdf`](the-theory-as-one-book.pdf) (7,898,887 bytes)
- **SHA-256:** `0f21c2798a24c93b626445efe0bd34b5c6f30ec231841c2e8e64f434653e71ad` (digests of the book, its parts and sources, the new results, the Lean tree and the verification files: [`SHA256SUMS`](../SHA256SUMS); this page, the change log, the site pages and the licences are not listed)

| Part | Title | Pages | PDF |
|---:|---|---:|---|
| 1 | The four laws | 220 | [PDF](parts/the-theory-part-1-the-four-laws.pdf) |
| 2 | Strategic trade | 258 | [PDF](parts/the-theory-part-2-strategic-trade.pdf) |
| 3 | A market that pays all its bills | 125 | [PDF](parts/the-theory-part-3-a-market-that-pays-all-its-bills.pdf) |
| 4 | Contracts for trading capacity | 167 | [PDF](parts/the-theory-part-4-contracts-for-trading-capacity.pdf) |
| 5 | The cost of trading | 259 | [PDF](parts/the-theory-part-5-the-cost-of-trading.pdf) |
| 6 | News that jumps | 77 | [PDF](parts/the-theory-part-6-news-that-jumps.pdf) |
| 7 | The watched agent | 31 | [PDF](parts/the-theory-part-7-the-watched-agent.pdf) |
| 8 | Audits and penalties | 125 | [PDF](parts/the-theory-part-8-audits-and-penalties.pdf) |
| 9 | Measurement | 56 | [PDF](parts/the-theory-part-9-measurement.pdf) |

- **References:** 288 entries in the bibliography.
- **Source and claims:** [LaTeX source](./) · [`llms.txt`](../llms.txt) · [`claims_v410.json`](../releases/claims/claims_v410.json) (112 headline, 1123 statement and 33 open-problem records) · [`LEAN_PROSE_BRIDGE.md`](LEAN_PROSE_BRIDGE.md)

## Open problems of others

Questions that other authors have called open in print, with our answers, stand in [`open-problems-solved/`](open-problems-solved/). Each has a proof in words and a Lean file that checks the whole statement.

## The longer texts

Behind the text to start with stand three longer ones, 1318 + 91 + 222 pages: the complete book of 1318 pages (with corrections since v41.0, also in nine parts), a core text of 91 pages with its proof files, and 222 pages of new results. Within the theory, start with the core text.

- The book: [`proofs/the-theory-as-one-book.pdf`](the-theory-as-one-book.pdf) and nine parts, with corrections in the book and in all nine parts.
- The core text with its proof files: [`proofs/core-text/the-core-text.pdf`](core-text/the-core-text.pdf).
- The new results: [`proofs/new-results/the-new-results.pdf`](new-results/the-new-results.pdf).

Added to them with `v41.2`:

- A core text of 91 pages: the main line of the theory, with the files that hold its proofs.
- How much rivalry destroys of the price's accuracy, and other noise, several channels and several assets.
- Discovery paid by the nat of information, and learners, also one who knows what the price will do.
- Markets where the value is seen later, and a sharp score under a proportional charge.
- One inequality behind several of the laws, its region and when it is exact, noise with caps, and what a delay is worth.

The proofs are in the texts and each was checked by an AI reader that had not written it. This is not human peer review, and none of these results is checked in Lean. Some proofs are computer-assisted: that of Theorem N11.6, and those of the cube-root constants in the core text (Corollary CH.9 and Theorems CH.11 to CH.13, cited as CC.17 and CC.41). Two tables are evaluated in exact rational arithmetic. Propositions N5.7, N5.8(iii) and N11.7 use a constant from Theorem N11.6. Register: [`claims_v412.json`](../releases/claims/claims_v412.json) (136 statements of the core text, 230 of the new results). Check programs: [`v411`](../verification/generators/v411_README.md), [`v412`](../verification/generators/v412_README.md).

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

Corrections to the public edition `v40.1`: no main theorem was false, one certificate is withdrawn. Several other sentences were wrong or incomplete; they are listed in [CHANGELOG.md](../releases/CHANGELOG.md). Numbers are those of v41.0; Certificates 8.23 to 8.25 were 5.23 to 5.25 in v40.1.

- Withdrawn: the certificate that one nonlinear deviation of finite amplitude requires a sanction above the one calibrated on linear deviations (Certificate 8.101 in drafts of this edition). Its program combined the payoff of one deviation with the law of the audit record of another. Whether such a deviation exists is open.
- Certificates 8.23 to 8.25 (5.23 to 5.25 in `v40.1`) were stated in `v40.1` without written reductions. The reductions are now proved in an appendix of Part 8, and new programs carry the first two.
- Certificate 8.23 shows that one nonlinear perturbation improves on one linear deviation with rounded parameters, not that linear deviations are never optimal.
- Certificate 8.24 is a different, stronger statement. At v = 0.20, for every horizon of at least 100 and the sanction calibrated for that horizon on the order flow near the audit date, every stationary causal linear deviation that leaves the law of the order flow unchanged, other than the recommended strategy, has a negative net gain per unit of time. The ends of the horizon are not covered. The recalibration equations of the earlier programs were wrong and are replaced.
- Certificate 8.25 holds for stationary linear deviations that leave the law of the order flow unchanged, not for all causal linear deviations.
- A computer-assisted proof of the continuum theorem of Law IV had dropped a factor in two bounds; the corrected program passes and the theorem is unchanged.

See [`CHANGELOG.md`](../releases/CHANGELOG.md) for the full list.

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

## How the monograph was made

The research, proof checking and empirical work took place in an intensive, around-the-clock effort on 14 to 24 December 2026, run as a multi-layer swarm of AI agents on a custom orchestration harness. Research leads coordinated specialized sub-swarms that searched for proofs, constructed counterexamples, ran high-precision numerics, formalized results in Lean 4, surveyed the literature and refereed one another. As in human research, much of the effort was invisible scaffolding: dead-end branches, failed proof attempts and rejected conjectures that never entered the monograph.

Models used included Astra 6.2, Astra 6.3, Carbon and Fable 5.2, together with smaller models across the Gemini, Claude and Codex families.

The work up to `v40.1` took about 35,800 hours of agent time and about 15.3 billion tokens, and gave 72,953 lines of Lean 4.
