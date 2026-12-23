# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565265.svg)](https://doi.org/10.5281/zenodo.25565265)

**From Hypothesis to Quantitative Theory**

For more than fifty years, financial economics has rested on two foundational pillars: Fama's (1970) Efficient Market Hypothesis and Grossman and Stiglitz's (1980) landmark model of costly information. Grossman and Stiglitz (1980), Kyle (1985, 1989), and Gârleanu and Pedersen (2018) derived foundational pricing and error formulas inside specific Gaussian equilibrium models. What remained open was how far such limits hold as quantitative boundaries: across arbitrary cancelling contracts, strategic timing and entry, capacity-cost collapse thresholds, and off-equilibrium order-flow stealth.

If prices cannot be fully informative when information is costly, how inefficient must they be? This monograph gives lower bounds that hold in every equilibrium of a stated class of economy. When traders pay to acquire information, they need a reason to do so: if information is valued only for the trades it supports, what can be earned from price errors must cover what is spent on finding them. This gives a lower bound on residual error.

That residual error persists for structural reasons, not because markets are slowly clearing it out. A moving fundamental observed through channels of finite capacity leaves a positive error floor even when information is free. Informed trading moves prices against the trader and erodes the reward to entry, so that when research is costly, faster trading can leave a single insider in the market and, with a randomly dated announcement, one third of prior uncertainty unresolved. Building on inconspicuous trading in Kyle (1985) and Back (1992), some off-equilibrium strategies with positive rent leave public order flow with exactly the law of pure noise, while evidence from a later mark decays exponentially with the delay. And when spending on rented capacity passes an explicit threshold, a fold bifurcation switches active price discovery off and the pricing error jumps to the uninformed baseline.

- **Author:** Sebastian Sonntag, Tampere University (`sebastian.sonntag@tuni.fi`)
- **Edition:** `v37.0`, 670 pp.
- **Download:** [`monograph/the-price-of-being-right-v37.0.pdf`](monograph/the-price-of-being-right-v37.0.pdf) (4,337,797 bytes)
- **SHA-256:** `208ca4c8ba917943b0d99eb71be163956b4438808b74c0c8839c49231fd2fbb7`
- **Repository:** [github.com/sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)
- **Zenodo DOI:** [`10.5281/zenodo.25565265`](https://doi.org/10.5281/zenodo.25565265)
- **Companion site:** [sebthedoc.github.io/the-price-of-being-right](https://sebthedoc.github.io/the-price-of-being-right/) (tracker-free; source in [`docs/`](docs/))
- **References:** 177/177 cited keys verified to match one bibliography entry each.
- **Source and claims:** [LaTeX source](monograph/src/) · [`llms.txt`](llms.txt) · [`claims_v370.json`](claims_v370.json) · [`LEAN_PROSE_BRIDGE.md`](LEAN_PROSE_BRIDGE.md)

> **Zenodo DOI notice:** DOI [`10.5281/zenodo.25565265`](https://doi.org/10.5281/zenodo.25565265) currently resolves to an earlier archived edition, not `v37.0`. Until a new Zenodo version is deposited for `v37.0`, verify the edition and SHA-256 digests directly against the GitHub Release and [`MANIFEST_V370_PUBLIC.json`](MANIFEST_V370_PUBLIC.json).

## How to Review This Work

> **How to review this monograph properly:** *The Price of Being Right* is 670 pages long and ships with 125 Lean 4 modules plus Python interval-arithmetic verification scripts. **Uploading the PDF alone to a plain chat interface typically reads only the introduction and summary tables.** For a real technical review, use an agent harness or a local repository checkout so the reviewer can read full proofs and run the checks directly. Start at:
>
> - [`llms.txt`](llms.txt) for a concise map of what is proved, certified, and open
> - [`monograph/src/`](monograph/src/) for the full LaTeX source (chapters, appendices, and bibliography)
> - [`claims_v370.json`](claims_v370.json) for structured headline claims, evidence tiers, and source bindings
> - [`LEAN_PROSE_BRIDGE.md`](LEAN_PROSE_BRIDGE.md) for the exact boundary between each Lean 4 core and what remains in prose
> - [`Makefile`](Makefile) for one-command local checks (`make verify-fast`, `make verify-docs`, `make verify-lean-scan`, `make verify-lean`, `make verify-certs`)
> - [`reviews/REVIEW_PROMPTS_V370.md`](reviews/REVIEW_PROMPTS_V370.md) for suggested review prompts

> **Call for Community Review:** This is an open research project with **no external human referee reports so far** (`[human-ref] = 0`; Lean 4 checks, numerical certificates and AI-assisted audits do not count as such). Mathematicians, financial economists, econometricians and Lean 4 specialists are warmly invited to inspect the proofs, challenge the assumptions, reproduce the checks, and report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/the-price-of-being-right/issues) or at `sebastian.sonntag@tuni.fi`.

| **670 pp.** | **68,553 Lean lines** | **3,860 decls** | **177/177 refs** |
| :---: | :---: | :---: | :---: |
| Monograph, edition `v37.0` | 125 Lean 4 modules, no `sorry` | `theorem` and `lemma` source declarations | Cited keys matched to bibliography entries |

## From a famous paradox to quantitative laws

Starting from Fama's (1970) Efficient Market Hypothesis, Grossman and Stiglitz (1980) identified a classic paradox: if market prices reflected all information instantaneously, nobody could earn back the cost of doing research, so nobody would do it. In their static CARA-normal model (and in later dynamic or asset-management models such as Kyle 1985, 1989 and Gârleanu and Pedersen 2018), equilibrium error was solved inside specific parametric structures.

What remained open was a **set of quantitative limit laws across regimes**: lower bounds for equilibria with cancelling contracts under the instrumental-value hypothesis, non-commuting limits when fast trading meets costly strategic entry, capacity-driven cubic scaling and collapse thresholds, and statistical limits on detecting off-equilibrium stealth from public order flow.

> **What remains of the Efficient Market Hypothesis?** The dogma of free, instant perfection does not survive. Its deeper core, that remaining inefficiency reflects real costs of information, capacity, noise and verification, becomes stronger and sharper. Markets are not magically right: in the economies studied here, they are *at most* as accurate as the resources and incentives sustaining information production allow.

## Four laws

### Law I: the cost of information

In price-taking economies with any cancelling contracts, if information is valued only for the trades it supports (the instrumental-value hypothesis) and buyers hold date-by-date purchase rights, the buyers' aggregate risk tolerance times the squared Sharpe ratio of the price error is at least twice the expenditure on information.

### Law II: the free-information floor

Even free information leaves a positive error floor whenever a moving fundamental is observed through channels of finite capacity.

### Law III: strategic entry

With Gaussian values, observable entry at a research cost strictly between the two-insider and the one-insider profit, and continuation play in the affine Markov class, every pure-strategy Nash and sequential subgame-perfect equilibrium has exactly one strategic insider. With an exponentially distributed announcement date, one third of prior variance is still unresolved at the announcement in the limit of continuous trading.

### Law IV: the capacity-cost floor

When execution capacity is rented at a constant level in a stationary Gaussian market, time-averaged error is bounded below by a capacity envelope with a competition floor of twice the marginal capacity cost, and active price discovery ends discontinuously above an explicit spending threshold. The `2k` floor belongs to that contract: with capacity rented on demand the best reply to a linear price is a barrier policy, and the static floor for a Brownian fundamental, within deterministic-shape strategies, falls to `2k/3`.

## Four implications of the theory

1. **Faster trading can lock in a 1/3 error.** In the setting of Law III the order of limits in the research cost and the auction spacing matters: in the limit of continuous trading, with one insider a third of prior variance stays unresolved, while with two insiders the error tends to zero. The exponential-deadline monopoly benchmark behind the constant is due to Caldentey and Stacchetti (2010).
2. **Disclosure crowding-out has a sharp +2/3 supremum.** Under observed pure entry, a better public report can remove the entrant whose trading would have revealed the rest. The supremum of the increase in pricing error is two thirds of prior variance and is not attained at any finite auction spacing (Theorem DR6). The supremum is one third when the research cost and the spacing tend to zero together (Theorem DR1), and the jump is absent under symmetric independent mixed entry (Theorems DR3 and DR4).
3. **Cube-root scaling, $V_1^3 = V_0^2 V_\infty$.** Here $V_1$ is the error at the peak of the capacity envelope, $V_0$ the uninformed error and $V_\infty$ the competitive floor. A thousandfold reduction of the floor relative to $V_0$ lowers $V_1$ only tenfold.
4. **Fold bifurcation at $F_c$.** With mean reversion, above the spending threshold $F_c$ no active equilibrium exists and the error returns to $V_0$. The minimum solvent error rises continuously up to the threshold and then jumps. This is a constant-capacity result: committed time-varying capacity keeps $F_c$ and the fold but removes the floor.

## Further results

- New in `v37.0`: in continuous time with power utility and an Ornstein-Uhlenbeck forecast (the Kim-Omberg economy), Law I fails at every horizon when risk aversion exceeds one and the shocks are sufficiently negatively correlated, by up to 2.23 times the quadratic benchmark in the benchmark case.
- New in `v37.0`: with a mean-reverting fundamental (`a > 0`) and capacity on demand, public periodic Gaussian bursts leave no positive error floor across all adapted profiles. Unscheduled single-regime floors and random-shape constants remain open.
- New in `v37.0`: the capacity collapse bound follows from the innovations theorem alone for order rules of linear growth, closed loops exist at every reaction delay `tau > 0`, and Lipschitz rules obey a sharp Fisher bound.
- New in `v37.0`: the trading-stage gap equation of the batch economy has a monotone left side `D_N`, so its equilibrium is unique; with private own desks, research accounts for 26 to 97 per cent of the excess over the floor (numerical, 25 entry points).
- New in `v37.0`: the Poisson-pool price-error floor under hidden entry, `L_inf(1) > 0.611`, is interval-certified (Certificate A.43).
- A joint budget theorem places research cost, rented capacity and entry in one economy, where the floor strictly exceeds the sum of the single-cost floors.
- One batch equilibrium with research, capacity, a deadline and free entry is solved in the symmetric linear class. On a grid of 27 parameter points its error is 1.017 to 2.588 times the joint floor (median 1.477), so the floor is not attained. The grid values are numerical, without an interval certificate.
- The instrumental-value hypothesis of Law I is derived from preferences where it can be, and the cases where it fails are stated (by a factor of 2.20 in a crash-warning example with exponential utility).
- With capacity rented on demand, the capacity fold persists (for deterministic-shape posteriors, with `k` replaced by `2k/π`) while the competition floor changes.
- Under hidden entry every equilibrium has a positive price-error floor (0.272 of prior variance when the entry cost equals the profit ceiling).
- Order flow can be exactly uninformative about off-equilibrium deviations, and delayed verification loses power exponentially in the lag.
- At the benchmark calibration the long-horizon value of a secret audit date with a single bond is certified to lie in [0.0073977, 0.0109828], a bracket ratio of 1.485x (previously 2.27). The lower end is an interval certificate that takes the two-account bond theorem (Theorem F.49) as given.
- Exact discrete equilibrium with one insider and a binary value exists in one auction at any public belief, and in two auctions with a position limit in the first.
- Extensions treat noisy private signals and nonlinear strategies, time-varying capacity, jumps, two delayed marks, and identification from prices and order flow.

## Scope and open problems

- Uniqueness in the strategic and capacity laws is mainly within linear or affine strategy classes (for one insider it extends to certain smooth Markov pricing rules and discrete-time classes), and the one-insider result requires that entry be publicly observed.
- The linear one-shot equilibrium is locally unique in a weighted norm with computer-assisted radius 0.10 for one insider and 0.045 for two. Uniqueness outside that ball is open for two or more insiders.
- For a Brownian fundamental, a positive Law IV floor over all privately adapted strategies is open. For a mean-reverting one there is none once public burst schedules are allowed.
- Under hidden entry, existence is proved in capped strategy classes and, without a cap, only for one potential insider and a single auction.
- For binary values, the duopoly rent order one third comes from a formal expansion. The proved rate is one sixth, under two one-sided structural hypotheses.
- For Gaussian noise trades and one insider, exact discrete existence beyond the Gaussian value is proved only for the binary cases above. Three or more auctions, two auctions without a first-auction position limit, general laws and convergence as the period length vanishes are open.
- The empirical material is descriptive. No theorem depends on it, and the main data-quality gate of the fund-filing study is not met (benchmark linkage 90.32% of broad rows against a 95% gate).
- No external human referee has examined any statement (`[human-ref] = 0`). Priority searches were targeted, not exhaustive.

## Kinds of evidence

- **Lean 4 kernel proofs:** algebraic and finite-state cores. A Lean check certifies the core it names, not the whole continuous-time theorem.
- **Interval certificates:** selected inequalities and constants at stated calibrations, with outward-rounded arithmetic.
- **Analytic proofs:** the remaining arguments, in prose.
- **Empirical diagnostics:** descriptive summaries from two prediction-market venues (1,521 Kalshi events, 321 matched Polymarket events) and shareholder reports of 205 mutual-fund trusts.

## Lean 4

125 Lean 4 modules (71 core, 18 cited standalone, 36 multi-file), 68,553 lines and 3,860 theorem and lemma declarations. One lake build of all of them passed (18,502 jobs, Mathlib reused) with no `sorry`, `admit`, `native_decide` or declared axiom. A transitive audit of all 9,744 compiled constants reaches only `propext`, `Classical.choice` and `Quot.sound`. Details in [`lean/README.md`](lean/README.md).

## Reproducibility

- Section 4.4 and Certificates 5.22 and 5.23: the generators were rerun from the distributed copies and reproduce the recorded values.
- Certificate 5.24: items 1 and 4 were recomputed from the distributed copy. Items 2 and 3 rest on recorded runs of the original generator.
- Certificate 5.25: 35 of 800 tiles have been regenerated and agree with the record in every field except elapsed time (`te_comp` 3 and `te_hess` 4 for tiles 0 to 437, `te_comp` 6 and `te_hess` 8 for tiles 438 to 799; the later-batch settings are inferred from the matches). The other 765 tiles have not been regenerated.
- Certificate F.56 (two-account bond, lower bound 0.0073977): the generator and its record are included in `verification/generators/` (computed lower endpoint 0.007399624127, about four minutes, needs mpmath 1.4.1).
- Certificate A.43 (`hf:cert:poisson`, the hidden-entry constants including `L_inf(1) > 0.611`): program and output in `verification/generators/v370_hidden_poisson/`.
- Chapter 3 enclosures: programs for the ratio bound, the Poisson pool and DR6 are included. No program is included for the sixteen-interval bisection of $\pi_1/\pi_2$, the six constant orderings of Remark B.5 or the ball-arithmetic count certificates of Appendix I.
- The reproduction programs reuse the numerical routines of the original generators, so they are not independent implementations. They certify numerics, not the analytic reductions.
- The numerical programs for Law I primitives, the hidden-entry floor, adaptive Law IV and the solved joint budget are in `verification/generators/v360_*` with their saved outputs; those for the sections added in `v37.0` are in `verification/generators/v370_*`. Apart from Certificate A.43 they are numerical checks, not interval certificates. They need `numpy`, `scipy` and `mpmath`.
- Empirical raw data and extraction pipelines are not distributed.

One-command entry points: `make verify-fast`, `make verify-docs`, `make verify-lean`, `make verify-certs`. GitHub Actions runs the fast checks, the Lean scan and the Lean build on every push ([workflow](.github/workflows/verify.yml)).

```sh
python3 -B verification/generators/ob_bond/cert_ob_0073977.py
python3 -B lean/check_g3_800_lean.py
python3 -B verification/validate_claims_registry.py
python3 -B verification/validate_claims_v370.py
python3 -B verification/verify_g5_loc_band_repaired.py --no-write
cd lean && lake exe cache get && lake build
```

## What is in this repository

| Directory | Contents |
|---|---|
| [`monograph/`](monograph/) | The `v37.0` PDF and its LaTeX source (`src/`). |
| [`lean/`](lean/) | The 125-module Lean 4 tree. |
| [`verification/`](verification/) | Certificate generators (`generators/`), records and checkers. |
| [`docs/`](docs/) | Static, tracker-free companion site and a copy of the PDF. |
| [`reviews/`](reviews/) | Review prompts, and reserved for AI referee statements on the current edition; none yet. |

## How this was done

The research, proof checking and empirical work took place in an intensive, around-the-clock effort on 14 to 23 December 2026, run as a multi-layer swarm of AI agents on a custom orchestration harness. Research leads coordinated specialized sub-swarms that searched for proofs, constructed counterexamples, ran high-precision numerics, formalized results in Lean 4, surveyed the literature and refereed one another. As in human research, much of the effort was invisible scaffolding: dead-end branches, failed proof attempts and rejected conjectures that never entered the monograph.

Models used included Astra 6.2, Astra 6.3, Carbon and Fable 5.2, together with smaller models across the Gemini, Claude and Codex families.

| **19,049+ hrs** | **Multi-layer** | **125 modules** | **Dec 14 to 23** |
| :---: | :---: | :---: | :---: |
| Parallel agent-hours | Research leads coordinating specialist sub-swarms | Lean 4 formalization, 68,553 lines | Intensive effort in December 2026 |

## About the author

**Sebastian Sonntag**, Post-doctoral researcher / research fellow in AI, **Tampere University**

Alongside his research in artificial intelligence, Sebastian has a long-standing interest in financial markets and quantitative economics. He has long been fascinated by the Efficient Market Hypothesis and by the tension between how fast markets absorb information and what remains fundamentally hard or costly to price, which motivated turning this project into a unified theory with Lean 4 algebraic and finite-state cores.

Contact: `sebastian.sonntag@tuni.fi` · Repository: [sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)

## Acknowledgements

The author thanks Pasi Matilainen, Juho Kanniainen, Pekka Abrahamsson, and Heikki Hämäläinen for their support during this work.

## License & Citation

- **Code and Lean 4 formalizations (`lean/`, `verification/`):** [Apache License 2.0](LICENSE).
- **Monograph, docs and reviews:** [CC BY 4.0](LICENSE-DOCS).
- **Citation:** see [`CITATION.cff`](CITATION.cff) (or use GitHub's *Cite this repository* button).

*`main` starts from a single consolidated public commit chain. Prior development history and internal working files are preserved in a private archive and are not part of the public repository.*
