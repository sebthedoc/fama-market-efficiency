# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25565265.svg)](https://doi.org/10.5281/zenodo.25565265)

**From Hypothesis to Quantitative Theory**

For more than fifty years, financial economics has rested on two foundational pillars: Fama's (1970) Efficient Market Hypothesis and Grossman and Stiglitz's (1980) landmark model of costly information. Grossman and Stiglitz (1980), Kyle (1985, 1989), and Garleanu and Pedersen (2018) derived foundational closed-form pricing and error formulas inside specific Gaussian equilibrium models. What remained open was a unified, model-free and dynamic quantitative boundary across arbitrary cancelling contracts, strategic timing and entry limits, capacity-cost collapse cliffs, and off-equilibrium order-flow stealth.

*The Price of Being Right* builds directly on both foundations to develop a **unified, quantitative theory** of the limits of market efficiency, presented as an open **108-page pure-theory monograph** (freshly rewritten as Edition `v33.0`; no development-history patchwork, zero `Wave` logs, zero `UNVERIFIED` tags, all formal conditions folded directly into the theorem statements), supported by **31,893 core lines of Lean 4 code** (46,795 total including cited modules; **1,897 active core theorems**, zero `sorry`) covering algebraic and finite-state cores with continuous-time stochastic premises taken as explicit hypotheses, outward-rounded interval arithmetic, and evidence summaries from three real-world market settings alongside 120 listed studies (110 distinct DOIs, author-coded and unblinded).

This theory shows that while perfectly efficient markets cannot exist in reality, Fama's deeper insight survives in a sharper form: remaining inefficiency is not merely a temporary friction waiting to be traded away, but the measurable price of sustaining information production itself. Because information is costly, capacity is bounded, noise is persistent, and verification takes time, real markets face hard, calculable limits on how informative prices can become, when active pricing collapses abruptly, and how much strategic behavior stays invisible inside public order flow. In short, market efficiency is not a free equilibrium property. It is a priced engineering budget: residual error, collapse cliffs, and undetectable order-flow stealth are set directly by information cost, execution capacity, and independent verification.

That residual error persists for structural reasons, not because markets are slow to notice it. In a continuously moving market with costly research and bounded capacity, fresh uninformed order flow and shifting fundamentals arrive without pause, so noise never clears out. Informed trading pushes prices against the trader and erodes the reward to entry; when entry is costly, faster trading can crowd out strategic competitors rather than driving error to zero, locking in a permanent one-third share of prior uncertainty in the fast-trading limit. Building on inconspicuous trading in Kyle (1985) and Back (1992), even off-equilibrium strategic deviations can leave public order flow alone statistically indistinguishable from pure noise (zero KL divergence and zero total variation), while delayed mark-based verification loses evidentiary power exponentially with lag. And once fixed flow costs cross the exact threshold derived in this theory, active price discovery switches off abruptly, snapping pricing error back up to the full uninformed baseline.

- **Author:** Sebastian Sonntag, Tampere University (`sebastian.sonntag@tuni.fi`)
- **Edition:** `v33.0` (108 pp., pure-theory rewrite, 23 December 2026)
- **Download:** [`monograph/the-price-of-being-right-v33.0.pdf`](monograph/the-price-of-being-right-v33.0.pdf) (also bundled at [`docs/the-price-of-being-right-v33.0.pdf`](docs/the-price-of-being-right-v33.0.pdf); flat LaTeX arXiv source at [`monograph/arxiv-clean-src.tar.gz`](monograph/arxiv-clean-src.tar.gz))
- **Repository:** [github.com/sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)
- **Zenodo DOI:** [`10.5281/zenodo.25565265`](https://doi.org/10.5281/zenodo.25565265)
- **Read more:** [Explore the full site](https://sebthedoc.github.io/the-price-of-being-right/) (main results, empirical evidence, methodology, and reviews, tracker-free; source in [`docs/`](docs/))

> **Call for Community Review:** This is an open research project with **zero external human peer-referee reports so far** (`[human-ref] = 0`: independent external human peer-referee reports, distinct from Lean 4 checks, numerical certificates, and AI-assisted audits). Mathematicians, financial economists, econometricians, and Lean 4 specialists are warmly invited to inspect the proofs, challenge the assumptions, reproduce the checks, and report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/the-price-of-being-right/issues) or at `sebastian.sonntag@tuni.fi`.

| **108 pp.** | **31,893 core lines** | **1,914 core decls** | **3 markets** |
| :---: | :---: | :---: | :---: |
| Single pure-theory monograph PDF (`v33.0`, 108 pp. flat arXiv LaTeX) | Algebraic & finite-state Lean 4 cores (`modules/`, 53 files, 0 `sorry`); +26 cited files (46,795 lines total) | 1,897 active core theorems; zero `sorry` (details below) | Kalshi, Polymarket, and SEC mutual-fund filings (raw pipelines unshipped) |

## From a famous paradox to quantitative laws

Starting from Fama's (1970) Efficient Market Hypothesis, Grossman and Stiglitz (1980) identified a classic paradox: if market prices reflected all information instantaneously, nobody could earn back the cost of doing research, so nobody would do it. In their static CARA-normal model (and in later dynamic or asset-management models such as Kyle 1985, 1989 and Garleanu and Pedersen 2018), equilibrium error was solved inside specific parametric structures.

What remained open was a **unified set of quantitative limit laws across regimes**: model-free lower bounds that hold across every equilibrium with cancelling contracts, exact non-commuting limits when fast trading crowds out strategic entry, capacity-driven cubic scaling and collapse thresholds, and exact statistical limits on detecting off-equilibrium stealth from public order flow.

> **What remains of the Efficient Market Hypothesis?** The dogma of free, instant perfection does not survive. Its deeper core, that remaining inefficiency reflects real costs of information, capacity, noise, and verification, becomes stronger and sharper. Markets are not magically right; they are *at most* as accurate as the resources and incentives sustaining information production allow.

## Seven sharp counterintuitive implications (at a glance)

1. **Faster trading can lock in a 1/3 error:** non-commuting limits leave 1/3 of prior uncertainty (vs. 0 in the opposite outer limit), building on the exponential-deadline monopoly benchmark of Caldentey & Stacchetti (2010).
2. **Disclosure crowding-out has a sharp +2/3 supremum (Theorem DR6, observed pure entry):** building on disclosure-crowding-out theory (Diamond 1985; Amador & Weill 2010; Banerjee, Davis & Gondhi 2018; Goldstein & Yang 2019), the exit of the last informed entrant can raise forecast error by arbitrarily close to +2/3 of prior variance (unattained at finite $\Delta > 0$; limsup 1/3 as $k \to 0$ in Theorem DR1; vanishes under symmetric mixed entry in Theorems DR3-DR4).
3. **Cube-root scaling ($V_1^3 = V_0^2 V_\infty$):** a 1,000x drop in competitive error (to 0.1%) shrinks monopoly error only 10x (to 10%).
4. **Fold bifurcation ($F_c$):** active pricing looks healthy until it collapses abruptly with no smooth warning.
5. **One-trick surveillance is ~20x too loose:** linear-Gaussian baseline moves `0.40 -> 7.64` (with `[8.85, 8.91]` as a restricted chaos calculation, outward-rounded from `[8.859884939418731, 8.901141471325144]`, rather than a general required-deterrence multiplier), and order flow alone can carry literally `KL = TV = 0` (building on inconspicuous trading in Kyle, 1985 and Back, 1992).
6. **Two-sided tail safety reverses in real time:** 87.2% future info at Witness 5 shifts the critical index from `3.0002` to `5.2247` (crossing equity tails $\alpha \approx 3\text{--}4$).
7. **SEC XML achieved deterministic coverage (`90.32%`):** with `0/296` `othInd` hits in the cached `N-PORT-P` sample (37 CIKs) and index-only `N-CEN Item C.3(b)`, achieved deterministic coverage is `90.32%` (`10,557/11,688` Broad rows; `1,131` remain ambiguous).

Read more: [`docs/implications.html`](docs/implications.html).

## Five core findings: what was assumed vs. what is now shown

### 1. More strategic competitors do not drive prices to perfection (building on Holden & Subrahmanyam, 1992; Foster & Viswanathan, 1993)
- **Classical static baseline vs. dynamic microstructure:** In static price-taking benchmarks, lower entry costs steadily draw in informed traders and shrink error, whereas dynamic multi-insider models (Kyle 1989; Holden & Subrahmanyam 1992; Foster & Viswanathan 1993, 1995; Back, Cao & Willard 2000) showed that fixed-pool competition collapses oligopoly rents as batch spacing vanishes.
- **What Law III adds:** Law III proves strict individual profit ($\pi_{n+1} < \pi_n$) and aggregate profit ($\mathrm{Agg}_{n+1} = (n+1)\pi_{n+1} < n\pi_n = \mathrm{Agg}_n$) descent for every $n \ge 1$ and $\Delta > 0$, establishes an exact uniform dimensionless ceiling on normalized aggregate profit ($C_2 = 1.8366090638$) for all $n \ge 2$, classifies all $2^N - 1 - N$ subset-mixing equilibria and the $(\Delta, k)$ non-commuting limit phase diagram (locking pure/sequential fast-trading error at $1/3$), and verifies the algebraic cores in Lean 4.
- **`v32.0` anchor:** Continuum-`b` monotonicity, Krawczyk `Z_max* = 226.1284` (width `7.80e-31`), and `OddMinimaxCeiling.lean` (`#52`). Full-$\mathcal{A}$ finite-$\varepsilon$ domination remains `[OPEN]`. ([Full explanation](docs/finding-1-competition.html))

### 2. Public order flow alone can be mathematically blind (building on Back, 1992)
- **Common intuition (prior result: Back, 1992):** A common intuition holds that enough order-flow data reveals strategic trading. In continuous-time equilibrium, however, Kyle (1985) and Back (1992) already proved that informed equilibrium order flow is a Brownian motion ("inconspicuous trading").
- **What Theorem A adds:** Building directly on Kyle (1985) and Back (1992), Theorem A characterizes the off-equilibrium deviation fiber under fixed capacity with positive rent where public order flow stays *statistically indistinguishable* from background noise (exact zero KL divergence and zero total-variation distance), and proves that delayed mark-based verification decays exponentially with lag.
- **`v32.0` anchor:** `T4P-G3` **`800/800 PASS`** on `[9/50, 11/50]` (`gap = 0/1`, `max D_ub.b = -2.154e-11`, partition contiguity and sign of supplied bounds checked via `RationalPartitionG3.lean` `#53` + Python mirror; upstream `mpmath.iv` tile generator unshipped); `T4P-G4` first certified integer horizon **$H_{0,\mathrm{star}} = 160$** (`L_0* = 80.0`, `H = 159` outer UB `= +1.03010751307057e-9 > 0`, uncertified; `r_loc = 0`, `lam_min >= 100.005487`). ([Full explanation](docs/finding-2-invisibility.html))

### 3. Costly trading capacity obeys an exact cubic scaling law and collapse cliff
- **Prior benchmarks:** Standard single-asset Kyle-Back models without rented capacity adjust smoothly, whereas known discontinuous market crashes relied on portfolio-insurance hedging nonlinearities, runs, or cross-market feedback loops (Gennotte & Leland 1990; Bernardo & Welch 2004; Veldkamp 2006; Cespa & Foucault 2014).
- **What Law IV adds:** Even in a single-asset stationary Ornstein-Uhlenbeck market, adding rented execution capacity ($x^2/(2T) + kT$) and fixed flow cost $F$ enforces the exact cubic tangency law $V_1^3 = V_0^2 V_\infty$ between monopoly error $V_1$, uninformed variance $V_0$, and competitive floor $V_\infty = 2k$, and triggers a fold-bifurcation collapse to $V_0$ above the exact threshold $F_c = \sigma_z\sqrt{\Sigma}(1 - (V_\infty/V_0)^{1/3})^{3/2}$.
- **`v32.0` anchor:** Exact cubic law $V_1^3 = V_0^2 V_\infty$, fold cliff $F_c$, and `T4P-G2(1)` Hotfix 0 (`dps = 65`, localized `[0, 1]` stationary two-sided: `z_fin.a = 7.64367770 > z_B* = 7.64361910`, margin `+5.860e-5`; full-tape cold-start `[OPEN]`). ([Full explanation](docs/finding-3-collapse.html))

### 4. Simple models fail twice: subtle stealth persists, and tail risk depends on what you see
- **Previously assumed:** Testing one simple deviation gives a reliable rule of thumb for robustness, and a single heavy-tail cutoff applies across markets.
- **Now shown:** Richer strategies that blend into normal order flow leave an irreducible higher-order gap even when first-order leaks are cancelled through the 9th mode, and heavy-tail breaking points shift dramatically with the observation channel (from **6.13** in the coarsened 2D model to **3.0002** two-sided / **5.2247** causal in the physical continuous-time model).
- **`v32.0` anchor:** `T4PP-G1` Ledger v3.2 **`93.4827%` definite-sign** (`80.1820%` FEAS + `13.3007%` INFEAS) on `[0, 1] x [2.05, 30.0]` (`99.0739%` non-`OPEN` including `5.5912%` `COLLAR_IFT`; `0.9261%` `OPEN`, `35` disjoint rects, `0` overlaps; upstream generator unshipped); `T4PP-G5` Regime II `[1.5e-13, 2.5e-13]` **`20/20` unconditional `< 0`** (`UB_W5_L4.hi(2e-13) = 0.0109828038513762880167850 < 0.0109828038513763`, Regime I `NOT_CERTIFIED_AS_SHIPPED`, `0/20` boxes `< 0`). ([Full explanation](docs/finding-4-tails-and-stealth.html))

### 5. Large-scale microstructure and auditing theory can be machine-checked and self-correcting
- **Traditional workflow vs. formal frontier:** Multi-hundred-page economic monographs are traditionally checked only by manual reading, though recent Lean 4 libraries have begun formalizing Brownian/Ito finance, asset-pricing theorems, AMMs, and classical welfare/social choice (Degenne et al. 2025; Coelho 2026; Pusceddu & Bartoletti 2024).
- **What this suite adds:** Core discrete-time, algebraic, spectral, rational-interval, and econometric-cancellation arguments across asymmetric-information microstructure and auditing games are kernel-verified in Lean 4 (zero `sorry`, 100% axiom-audited, continuous-time SPDE/Ito/HJB boundaries explicitly marked), paired with a permanent public ledger of retracted intermediate claims.
- **`v32.0` anchor:** **`53` core Lean 4 modules (`31,893` lines, `1,516,054` B, patched `#43-#45`) + `26` cited Lean files (`18` standalone building cleanly via `lake build`, including `FV1993.lean` + `8` non-building multi-file reference snapshots; `46,795` lines total), `1,914` syntactic `theorem`/`lemma` declarations (`1,897` active), `4,570` kernel theorem constants across `71` built targets (zero `sorry`), `196/196` mutations (historical/unshipped suite)**; SEC `N-CSR` Broad **`90.32%`** (`10,557/11,688`; Style `76.66%`, `6,693/8,731`; both linkage gates `< 95%`/`< 90%` fail, `overall_pass: false`); `1/8` Manski `[p5, p95]` strictly `< 0` (`broad_bond_only_10Y: [-1.6311, -0.0595]`); `SERIES-FE` tests within-portfolio fee subtraction; `0/296` `N-PORT-P othInd` in cached sample; `claims_registry_v32.json` (`7` active, `132` bindings, `7` negative controls rejected). ([Full explanation](docs/finding-5-verification.html))

## How the results are verified (in short)

- **Kernel-checked algebraic & finite-state cores:** **53 core Lean 4 modules** (**31,893 lines**, `1,516,054` bytes, patched `#43-#45`) plus **26 cited Lean files** (`18` standalone including `FV1993.lean` + `8` non-building multi-file reference snapshots; **46,795 lines** total), **1,914 syntactic `theorem`/`lemma` declarations** (**1,897 active**; **4,570 kernel theorem constants across 71 built targets**; `lake build` emits `186` Mathlib module-system advisory hints, `consider adding module`), **100% axiom audit** (zero `sorry`), taking continuous-time stochastic premises as explicit hypotheses. The **196/196 mutation suite** is historical and unshipped in the public snapshot. Lean #53 (`RationalPartitionG3`) verifies rational contiguity and sign of supplied bounds (`hencl`) and discharges tile 217 & neighbors; the Python mirror checks 800/800 supplied G3 tiles.
- **Certified numerics:** Key inequalities, constants, and phase-transition brackets checked with **50 to 90 digit outward-rounded interval arithmetic** (`mpmath.iv`). Upstream `mpmath.iv` tile/box generators for G1-G4 are unshipped in the public snapshot.
- **Real-world data summaries:** **3 market settings** (1,521 Kalshi events, 321 matched Polymarket events, and 205 SEC mutual-fund trusts) with confounds reported and corrected openly; raw market data and extraction pipelines are unshipped in the public snapshot, and `SERIES-FE` compares share classes within the same portfolio (within-portfolio fee subtraction).
- **Empirical literature cross-check:** Systematic comparison against **120 listed studies** covering **110 distinct DOIs** (author-coded and unblinded: 58 support, 48 qualify, 14 contradict; [`docs/empirical.html`](docs/empirical.html)).
- **Adversarial self-audit:** Cross-checked across multiple AI model families with an explicit ledger of retracted intermediate claims. *Still missing: independent human peer review (`[human-ref] = 0`).*
- **Scope note:** `verification/verify_g5_loc_band_repaired.py` consumes the pre-certified W122 `s1` interval (`eps ~ 1e-13` band); `G1-G4` `mpmath.iv` generators are unshipped; empirical datasets are descriptive diagnostics and fee accounting (`110` distinct DOIs across `120` rows, unblinded author coding); and Caldentey & Stacchetti (2010) is credited directly for the `1/3` constant (the contribution here is the entry and disclosure analysis).

## Quick verification

```sh
(cd reviews && shasum -a 256 -c REFEREE_PROMPT_V320.sha256)
python3 -B lean/check_g3_800_lean.py
python3 -B verification/validate_claims_registry.py
python3 -B verification/verify_g5_loc_band_repaired.py --no-write
```

## What is in this repository

| Directory | Contents |
|---|---|
| [`monograph/`](monograph/) | The freshly rewritten pure-theory `v33.0` monograph PDF ([`the-price-of-being-right-v33.0.pdf`](monograph/the-price-of-being-right-v33.0.pdf), 108 pp.) and flat arXiv LaTeX source archive (`arxiv-clean-src.tar.gz`, `main.tex` + `main.bbl`). Prior `v32.0` PDF and manifest are retained alongside it. |
| [`lean/`](lean/) | 53 core standalone Lean 4 modules (`#1-#53`) under `lean/modules/` plus 26 cited Lean files under `lean/cited/` (`18` standalone building cleanly via `lake build`, including `FV1993.lean` + `8` non-building multi-file reference snapshots), `lakefile.toml` (`defaultTargets = ["Fama", "FamaCited"]`), `lake-manifest.json`, pinned `lean-toolchain` (`leanprover/lean4:v4.36.0`), exact rational partition checker (`check_g3_800_lean.py`), and module #53 audit ledger (`audit_w130_lean53.json`). No `.lake/` build caches are committed. |
| [`verification/`](verification/) | Shipped JSON/JSONL certificates and checkers (`claims_registry_v32.json`, `validate_claims_registry.py`, `g3_800_canonical_tiles.jsonl`, `w121_g3_800_summary.json`, `g1_ledger_v32.json`, `w120_repro_g2_quadfix.json`, `verify_g5_loc_band_repaired.py`, `w143_g5_loc_band_repaired.json`, `upstream/`, `w133_ncen_probe.json`). Raw market data, empirical pipelines, and upstream `mpmath.iv` tile/box generators for G1-G4 are unshipped in the public snapshot. |
| [`reviews/`](reviews/) | Canonical `v32.0` referee prompt (`REFEREE_PROMPT_V320.md` with `.sha256`), the three blind `v32.0` AI referee reports (`W165_CARBON_V320_FINAL.md`, `W165_FABLE_V320_FINAL.md`, `W165_ASTRA_V320_FINAL.md`), and `reviews/README.md`. |
| [`docs/`](docs/) | Static, tracker-free companion site (`.nojekyll`, CSS, HTML pages, Markdown guides, and bundled `docs/the-price-of-being-right-v32.0.pdf`). |

## How this was done

Following an initial draft in October 2026, the core research, proof checking, and empirical verification took place during an intensive, around-the-clock sprint on **14 to 22 December 2026**. The project ran as a **multi-layer swarm** on a **custom-built orchestration harness**: dozens of concurrent research leads (up to ~300 concurrent agents) coordinated specialized sub-swarms searching for proofs, constructing counterexamples, running high-precision numerics, formalizing results in Lean 4, surveying the empirical and theoretical literature (120 listed studies, 110 distinct DOIs, author-coded and unblinded), and adversarially refereeing one another.

Just like human research, the vast majority of the effort was invisible scaffolding: the swarm explored **many dead-end branches, failed proof attempts, and rejected conjectures** that never entered the final monograph, catching flawed shortcuts, confounds, and brittle assumptions before they could survive into print.

**Models used:** Frontier models, including **Astra 6.2**, **Astra 6.3**, **Carbon**, and **Fable 5.2**, worked alongside smaller specialist models across the **Gemini**, **Claude**, and **Codex** families to cross-check derivations and reduce single-model blind spots.

| **19,049 hrs** | **Multi-layer** | **Lean 4** | **9-day sprint** |
| :---: | :---: | :---: | :---: |
| Exact total: 19,049 h 34 min of parallel agent-hours | Dozens of research leads coordinating specialist sub-swarms (up to ~300 concurrent agents) | 53 core modules (31,893 lines) + 26 cited files (46,795 total), 1,914 core decls (1,897 active), 0 `sorry` | Continuous Dec 14 to 22 push (4,769+ internal sprint commits) |

## About the author

**Sebastian Sonntag**, Post-doctoral researcher / research fellow in AI, **Tampere University**

Alongside his research in artificial intelligence, Sebastian has a long-standing interest in financial markets and quantitative economics. He has long been fascinated by the Efficient Market Hypothesis, the tension between how fast markets absorb information and what remains fundamentally hard or costly to price, which motivated turning this project into a unified theory with Lean 4 algebraic and finite-state cores.

Contact: `sebastian.sonntag@tuni.fi` · Repository: [sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right)

## Acknowledgements

The author thanks Pasi Matilainen, Juho Kanniainen, Pekka Abrahamsson, and Heikki Hämäläinen for their support during this work.

## License & Citation

- **Code & Lean 4 formalizations (`lean/`, `verification/`):** [Apache License 2.0](LICENSE) (Copyright 2026 Sebastian Sonntag; matches Mathlib4).
- **Monograph PDFs, docs, and reviews (`monograph/`, `docs/`, `reviews/`, `README.md`):** [CC BY 4.0](LICENSE-DOCS) (Creative Commons Attribution 4.0 International, matching standard arXiv licensing).
- **Citation:** See [`CITATION.cff`](CITATION.cff) (or use GitHub's *Cite this repository* button).

*`main` starts from a single consolidated public commit chain. Prior development history, internal working files, and earlier draft reports are preserved in a private archive and are not part of the public repository.*
