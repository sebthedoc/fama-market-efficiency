# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565265.svg)](https://doi.org/10.5281/zenodo.25565265)

If prices cannot be fully informative when information is costly, how inefficient must they be? This monograph gives lower bounds that hold in every equilibrium of a stated class of economy. The remaining inefficiency is a budget: price error must stay large enough to pay for the information, the trading capacity and the verification that limit it.

- Author: Sebastian Sonntag, Tampere University (`sebastian.sonntag@tuni.fi`)
- Edition: `v35.2`, 570 pp.
- Download: [`monograph/the-price-of-being-right-v35.2.pdf`](monograph/the-price-of-being-right-v35.2.pdf) (3,781,213 bytes)
- SHA-256: `44623183e033d21156c5a0a6345f6a20541ef3418bbbb0f4e42c633e1646f616`
- Companion site: [https://sebthedoc.github.io/the-price-of-being-right/](https://sebthedoc.github.io/the-price-of-being-right/) (source in [`docs/`](docs/))
- DOI: [`10.5281/zenodo.25565265`](https://doi.org/10.5281/zenodo.25565265)

> Call for community review: there are no external human referee reports so far. Please report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/the-price-of-being-right/issues) or at `sebastian.sonntag@tuni.fi`.

## Four laws

### Law I: the cost of information

In price-taking economies with any cancelling contracts, if information is valued only for the trades it supports (the instrumental-value hypothesis) and buyers hold date-by-date purchase rights, the buyers' aggregate risk tolerance times the squared Sharpe ratio of the price error is at least twice the expenditure on information.

### Law II: the free-information floor

Even free information leaves a positive error floor whenever a moving fundamental is observed through channels of finite capacity.

### Law III: strategic entry

With Gaussian values, observable entry at a research cost strictly between the two-insider and the one-insider profit, and continuation play in the affine Markov class, every pure-strategy Nash and sequential subgame-perfect equilibrium has exactly one strategic insider. With an exponentially distributed announcement date, one third of prior variance is still unresolved at the announcement in the limit of continuous trading.

### Law IV: the capacity-cost floor

When execution capacity is rented at a constant level in a stationary Gaussian market, time-averaged error is bounded below by a capacity envelope with a competition floor of twice the marginal capacity cost, and active price discovery ends discontinuously above an explicit spending threshold.

## Further results

- A better public report can raise terminal pricing error by up to two thirds of prior variance.
- Order flow can be exactly uninformative about off-equilibrium deviations, and delayed verification loses power exponentially in the lag.
- A joint budget theorem places research cost, rented capacity and entry in one economy, where the floor strictly exceeds the sum of the single-cost floors.
- Extensions treat noisy private signals and nonlinear strategies, time-varying capacity, jumps, two delayed marks, and identification from prices and order flow.

## Scope and open problems

- Uniqueness in the strategic and capacity laws is within linear or affine strategy classes, and the one-insider result requires that entry be publicly observed.
- The linear one-shot equilibrium is locally unique in a weighted norm with computer-assisted radius 0.10 for one insider and 0.045 for two. Uniqueness outside that ball is open for two or more insiders.
- Under hidden entry, existence is proved in capped strategy classes and, without a cap, only for one potential insider and a single auction.
- For binary values, the duopoly rent order one third comes from a formal expansion. The proved rate is one sixth, under two one-sided structural hypotheses.
- Existence and convergence of exact discrete equilibria beyond the Gaussian case are open.
- The empirical material is descriptive. No theorem depends on it, and the main data-quality gate of the fund-filing study is not met (benchmark linkage 90.32% of broad rows against a 95% gate).
- No external human referee has examined any statement. Priority searches were targeted, not exhaustive.

## Kinds of evidence

- Lean 4 kernel proofs: Algebraic and finite-state cores. A Lean check certifies the core it names, not the whole continuous-time theorem.
- Interval certificates: Selected inequalities and constants at stated calibrations, with outward-rounded arithmetic.
- Analytic proofs: The remaining arguments, in prose.
- Empirical diagnostics: Descriptive summaries from two prediction-market venues (1,521 Kalshi events, 321 matched Polymarket events) and shareholder reports of 205 mutual-fund trusts.

## Lean 4

125 Lean 4 modules (71 core, 18 cited standalone, 36 multi-file), 68,553 lines and 3,860 theorem and lemma declarations. One lake build of all of them passed (18,502 jobs, Mathlib reused) with no sorry, admit, native_decide or declared axiom. Details in [`lean/README.md`](lean/README.md).

## Reproducibility

- Section 4.4 and Certificates 5.22 and 5.23: the generators were rerun from the distributed copies and reproduce the recorded values.
- Certificate 5.24: items 1 and 4 were recomputed from the distributed copy. Items 2 and 3 rest on recorded runs of the original generator.
- Certificate 5.25: 35 of 800 tiles have been regenerated and agree with the record in every field except elapsed time (te_comp 3 and te_hess 4 for tiles 0 to 437, te_comp 6 and te_hess 8 for tiles 438 to 799; the later-batch settings are inferred from the matches). The other 765 tiles have not been regenerated.
- Chapter 3 enclosures: programs for the ratio bound, the Poisson pool and DR6 are included. No program for the monotonicity of pi_1/pi_2 is included.
- The reproduction programs reuse the numerical routines of the original generators, so they are not independent implementations. They certify numerics, not the analytic reductions.
- Empirical raw data and extraction pipelines are not distributed.

The PDF was compiled before the last repository checks. It reports one joint build of 120 Lean modules with five further files compiled one by one; all 125 now build together. It lists the Chapter 3 enclosure programs as not distributed; the repository now includes three of them.

```sh
python3 -B lean/check_g3_800_lean.py
python3 -B verification/validate_claims_registry.py
python3 -B verification/verify_g5_loc_band_repaired.py --no-write
cd lean && lake exe cache get && lake build
```

## What is in this repository

| Directory | Contents |
|---|---|
| [`monograph/`](monograph/) | The `v35.2` PDF. |
| [`lean/`](lean/) | The 125-module Lean 4 tree. |
| [`verification/`](verification/) | Certificate generators (`generators/`), records and checkers. |
| [`docs/`](docs/) | Static, tracker-free companion site and a copy of the PDF. |
| [`reviews/`](reviews/) | AI referee reports on earlier drafts. None of them reviews `v35.2`. |

## How this was done

The research, proof checking and empirical work took place in an intensive effort on 14 to 23 December 2026, run as a multi-layer swarm of AI agents on a custom orchestration harness (19,049+ parallel agent-hours). Models used included Astra 6.2, Astra 6.3, Carbon and Fable 5.2, together with smaller models across the Gemini, Claude and Codex families.

## Acknowledgements

The author thanks Pasi Matilainen, Juho Kanniainen, Pekka Abrahamsson, and Heikki Hämäläinen for their support during this work.

## License and citation

- Code and Lean 4 formalizations (`lean/`, `verification/`): [Apache License 2.0](LICENSE).
- Monograph, docs and reviews: [CC BY 4.0](LICENSE-DOCS).
- Citation: [`CITATION.cff`](CITATION.cff).
