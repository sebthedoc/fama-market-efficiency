# The Price of Being Right

**From Hypothesis to Quantitative Theory: The Limits of Market Efficiency**

For more than fifty years, financial economics has rested on two foundational pillars: Fama's (1970) Efficient Market Hypothesis and Grossman and Stiglitz's (1980) landmark theorem on the paradox of costly information. Together, they established both *why* markets tend toward efficiency and *why* perfection is fundamentally impossible. Yet neither gave a quantitative theory of where the boundary actually lies.

*The Price of Being Right* builds directly on both foundations to develop a **unified, quantitative theory** of the limits of market efficiency, presented as an open **570-page monograph** (154 unique references), backed by **31,894 historical lines of Lean 4 code** (**53 historical / 52 active modules**, **1,920 machine-checked theorems & lemmas**, declarations audited for axiom dependencies, zero `sorry`), outward-rounded interval arithmetic, and evidence from three real-world market settings alongside 120 verified empirical and foundational studies.

> **Download Monograph PDF (v31.5, 570 pp.):** [`./monograph-v315.pdf`](./monograph-v315.pdf) *(placeholder link for the public companion site; release note: place the compiled v31.5 PDF at `docs/monograph-v315.pdf`, or swap this link for the GitHub Release asset URL when making the repository public).*
>
> **arXiv Preprint:** Forthcoming; the arXiv identifier and link will be added here upon posting.

> **Call for Community Review:** This is an open research project with **zero external human peer-referee reports so far**. Mathematicians, financial economists, econometricians, and Lean 4 specialists are warmly invited to inspect the proofs, challenge the assumptions, reproduce the checks, and report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/fama-market-efficiency/issues) or at `sebastian.sonntag@tuni.fi`.

---

## Site Pages

The public site is organized into five focused pages:

- **[Overview (`index.html`)](./index.html)**: The big question on efficient markets, five core findings in *"previously assumed → now shown"* format, how the work was built, and author information.
- **[Main Scientific Results (`results.html`)](./results.html)**: Comprehensive master page bringing together all theoretical pillars, interval-arithmetic bounds, Lean 4 verification totals, empirical findings, retractions, and open problems, with links to four deep technical subpages:
  - **[Core Theorems & Dichotomy (`results-theorems.html`)](./results-theorems.html)**: Law III, Theorem A, Law IV, universal odd-*ψ* divergence, elliptical & physical-DGP heavy-tail thresholds, bounded-contract impossibility, and the open full-*A* dichotomy.
  - **[H², Chaos & IV Certificates (`results-iv.html`)](./results-iv.html)**: Outward-rounded `mpmath.iv` enclosures, 41/41 Krawczyk grid, Step 3B/3C anchors, `T4P-G4` finite-horizon *H*₀\* = 160 (`L_0* = 80.0`, `r_loc = 0`, `λ_min_iv ≥ 100.0055`, independently reproduced `PASS`), `T4P-G2(1)` Hotfix 0 **PASS** (localized `[0,1]` stationary two-sided impulse; `dps=65`, incl. split-normal patched `fin_amp` `[7.64367770, 7.65495186]`, strict margin `+5.860e-5`, 1,154 leaves, Novikov verified), `T4P-G5` coupled-local TV-IC binding mode (`β* = 1.3739`, `z_req = 0.837892`, `z > 0` binds 20/20), and `T4PP-G5` **`CERTIFIED_PASS`** (`dps=90`): **Regime II `[1.5e-13, 2.5e-13]`** (`L_off=34.0, L_on=44.0, w_bar=7/13, eps*=2e-13`) is **unconditional `CERTIFIED_PASS`** (20/20 contiguous rational boxes strictly `< 0`, worst `dUB/eps.hi <= -3.622e-5` (exact `-3.6224e-5`), live `UB_W5_L4.hi(2e-13)=0.0109828038513762880167849 < 0.0109828038513763`; live zero-surrogate spectral-projector canonical-`Q` `[a, b]` `234.0 s` `drift_disc_ab.hi <= 2.6692e-18`, at-`a` TV `<= 1.4248e-18`, total `<= 4.0940e-18` (`3.93×` below `1.6077e-17`, superseding the earlier `9.7124e-23` estimate; tighter reference cross-check: `2.0339e-18` / `-4.8106e-5`)); **Regime I `[0.8e-11, 1.2e-11]`** (`L_off=26.0, L_on=44.0, w_bar=3/5, eps*=1e-11, UB_W5_L4.hi=0.0109828038513756900903505`) is **0/20 unconditional, `CONDITIONAL_ON_W97_TW35`** (conditional on the `T_w = 3.5 s` closed-loop tail decay weight); `|ds1_phi| <= 3.226e-6`, WA `7.0036x`, Theorem K `23.84%` destructive interference at `7.596e-80`.
  - **[Lean 4 Formal Cores (`results-lean.html`)](./results-lean.html)**: 53 historical / 52 active standalone modules, 31,894 lines, 1,920/1,920 `#print axioms`, 196/196 mutations killed, Lean #53 proves checker soundness &amp; discharges tile 217/neighbors while Python mirror checks 800/800 G3 tiles, modules `#43–#53` (`FullADichotomy`, `FiniteHorizonZeroShift`, `DuncanKailathCausal`, patched `PortableKernelInvariance`, `KalmanGirsanovQuadBridge`, `ZakaiTheoremCBridge`, `PurePDClawback`, `WhittleKailathChernoff`, `SeriesConsistentCancel`, `OddMinimaxCeiling`, `RationalPartitionG3`), and continuous-time boundaries.
  - **[Empirical Diagnostics (`results-empirical.html`)](./results-empirical.html)**: Kalshi, Polymarket tick-size correction, SEC `N-CSR` 205/205 hash-verified linkbases & 139/139 iXBRL DOM audit (Broad 90.32%, 1,141/1,141 aliases mapped; Style 76.66%), retracted bond outperformance, associational within-fund FE slope *β* diagnostics, and exact LP Manski / table-candset bounds (verified Bond 10Y Manski `[P5, P95] = [−1.5427, −0.1835]`, 3/8 < 0; series-consistent common-`b` LP `7/8 < 0` with `[P5, P95]` fallback and `8/8 < 0` on pure candset (0-fallback) / unrestricted same-`endDate` cancellation, independently reproduced `PASS`).
- **[Quantitative Implications (`implications.html`)](./implications.html)**: Black-Scholes-style pricing & threshold equations, comparative statics, finite-horizon opacity elasticities, and formula-anchored takeaways for investors, boards, venues, and regulators.
- **[How to Falsify (`falsification.html`)](./falsification.html)**: Empirical kill criteria, exact counterexample witness inequalities, live Lean 4 and `mpmath.iv` reproduction commands, and five retracted internal claims.
- **[Active Research Goals (`goals.html`)](./goals.html)**: Tier 4 (AI-graded on v27/v28; v31/v31.3 audited `READY_WITH_MINOR_FIXES`; zero human referee) → Tier 4+ (active) → Tier 4++ (north-star) ladder, binary progress scorecard, and live continuum sweep status.
- **[Empirical Evidence (`empirical.html`)](./empirical.html)**: Findings, caveats, and corrected artifacts from Kalshi, Polymarket, and SEC EDGAR mutual-fund filings.
- **[How It Was Built (`method.html`)](./method.html)**: The four-layer verification architecture: analytic proofs, Lean 4 mechanization, interval arithmetic, AI-assisted adversarial checking, and public retractions.
- **[Independent Model Reviews (`reviews.html`)](./reviews.html)**: The standardized canonical `v31.5` referee prompt (`REFEREE_PROMPT_V315.md`, verbatim, block SHA-256 `0be8f107b9a1af06be572d1462fc3b5257df56206b992744d60a118f49eddaef`) for the reproducible `v31.5` round, plus the archived historical `v26–v28` prompt and pre-canonical AI referee audits (Astra `v28`, Carbon `v27`/`v26`/`v31`, Fable 5.2 `v31.3`), including every denial of higher tiers.

---

## Five Core Findings at a Glance

1. **More strategic competitors do not drive prices to perfection (Law III).** In strategic timing games, additional informed entrants strictly reduce individual profits and hit a uniform ceiling on total informativeness, verified in Lean 4. ([Full explanation](./finding-1-competition.html))
2. **Public order flow alone can be mathematically blind (Theorem A).** Dynamic deviations exist whose order flow is statistically indistinguishable from background noise (exact zero divergence and total variation), while delayed fundamental verification decays exponentially with lag. ([Full explanation](./finding-2-invisibility.html))
3. **Information production hits a sharp collapse cliff (Law IV).** Under capacity costs, monopoly error scales as a cubic function of competitive error; beyond a critical cost threshold, informed trading collapses discontinuously rather than fading smoothly. ([Full explanation](./finding-3-collapse.html))
4. **Simple models fail twice: subtle stealth persists, and tail risk depends on what you see.** Richer strategies leave an irreducible higher-order gap even when first-order leaks are cancelled through the 9th odd Hermite mode, and heavy-tail breaking points shift sharply with the observation channel (from `6.13` in the coarsened 2D elliptical model to `3.0002` two-sided / `5.2247` causal in the physical continuous-time model). ([Full explanation](./finding-4-tails-and-stealth.html))
5. **Large-scale economic theory can be machine-checked and self-correcting.** Core algebraic, spectral, eigenvalue, and logical results are formalized in Lean 4 (53 historical / 52 active modules, 31,894 lines, 1,920/1,920 = 100.0% `#print axioms`, zero `sorry`, 196/196 mutations killed, Lean #53 proves checker soundness &amp; discharges tile 217/neighbors while Python mirror checks 800/800 G3 tiles, including patched `#43–#46` and new `#48–#53`). Flawed intermediate claims, including an earlier Polymarket tick-size confound and omitted Wiener-chaos terms, were publicly retracted. ([Full explanation](./finding-5-verification.html))

---

## Empirical Snapshot

- **Kalshi event contracts** (1,521 events, 12,841 contracts): overall Brier score `0.0289`; detectable deviation diagnostic `+0.0089` (clustered SE `0.0016`).
- **Polymarket prediction markets** (321 matched events, 4,374 contracts): Brier score drops **30.6%** from `T−168h` (`0.0508`) to `T−24h` (`0.0353`, *p* = `1.5×10⁻⁶`). An earlier order-book depth slope was retracted after identifying tick-size confounding.
- **SEC EDGAR `N-CSR` mutual-fund filings** (205 trusts, 11,688 broad-matched rows; 8,731 style-matched across 155 trusts): **205/205 hash-verified linkbases** (183 embedded `.xsd`, 22 standalone `pre.xml`/`lab.xml`) and **139/139 iXBRL DOM-parsed trusts**, achieving **90.32% Broad linkage** (10,557/11,688 rows; **1,141/1,141 aliases mapped**, 0 unmapped; 1,131 unlinked) and **76.66% Style linkage** (6,693/8,731 rows; 2,038 unlinked). The earlier bond-only `+1.57%` (10Y) / `+2.50%` (5Y) figure is **retracted** as a benchmark-mismatch artifact (style-matched bond averages reverse to `−1.19%` 1Y, `−0.89%` 5Y, `−0.53%` 10Y); within-fund fixed-effects expense-ratio slopes (associational within-fund FE slope *β*, non-causal, distinct from a causal fee-pass-through estimate) lie near **`−1.00`**, with Broad `bond_only` 10Y verified Manski `[P5, P95] = [−1.5427, −0.1835]` (3/8 verified subgroups strictly below zero; row candset LP 6/8 < 0; series-consistent common-`b` LP **7/8 < 0** with `[P5, P95]` fallback and **8/8 < 0** on pure candset (0-fallback) / unrestricted same-`endDate` cancellation, independently reproduced `PASS`). Equity funds average `−3.42%` net (`−2.50%` gross) over 10 years.

---

## Open Questions

Key unresolved items remain explicitly open:
- **T4P-G3 continuum `H²` sweep:** **COMPLETE (`800/800 PASS`, exact `[9/50, 11/50]`, measure `1/25`, `gap = 0/1`, `OPEN = 0`, `annulus_area = 0`, `max D_ub.b = -2.154e-11`, SHA-256 `b1ef5d23…490ac699`).**
- **Global finite-amplitude closure (`T4P-G1` / `T4P-G5` `z>0` / `T4PP-G1`):** `T4P-G1` exact `L^∞_odd` minimax `Z_max* = 226.1283895349761075…` (`[226.0284, 226.2284]`) and `103/103` Orlicz primal-dual (max gap `4.01e-39`) are verified, while full-`A` finite-`ε` remains `[OPEN]`. `T4P-G2(1)` Hotfix 0 is **PASS** (localized impulse on `[0,1]`, stationary two-sided; split-normal patched `fin_amp` `[7.64367770, 7.65495186] > z_B*`). `T4PP-G1` closes `[0.85, 1.00] × [2.05, ∞)` at `100.00% FEAS` (`OPEN = 0`) and certifies **`99.0739%`** non-`OPEN` on `[0, 1] × [2.05, 30.0]` (`35` disjoint rects, exact `559/20`, `0` overlaps: `93.4827%` definite-sign = `80.1820% FEAS` + `13.3007% INFEAS`, `5.5912% COLLAR_IFT`, `OPEN = 0.9261%` = `0.258847`; Regions A & B `100.00%`, C `99.60%`, D `94.42%`, E `98.96%`, F `98.99%`).
- **`T4PP-G5` OU single-bond minimax (`CERTIFIED_PASS`, `dps=90`):** Strictly beats `0.0109828038513763`: **Regime II `[1.5e-13, 2.5e-13]`** (zero external tail assumption, `L_off=34.0, L_on=44.0, w_bar=7/13, eps*=2e-13`) is **unconditional `CERTIFIED_PASS`** (**20/20 contiguous rational boxes** strictly `< 0`, worst `dUB/eps.hi <= -3.622e-5`, exact `-3.6224e-5`, live `UB_W5_L4.hi(2e-13)=0.0109828038513762880167849 < 0.0109828038513763`), with live zero-surrogate spectral-projector canonical-`Q` `[a, b]` (`234.0 s`) `drift_disc_ab.hi <= 2.6692e-18`, at-`a` TV `<= 1.4248e-18`, total `<= 4.0940e-18` (`3.93×` below `1.6077e-17`, superseding the earlier `9.7124e-23` estimate; tighter reference cross-check: `2.0339e-18` / `-4.8106e-5`). **Regime I `[0.8e-11, 1.2e-11]`** (`L_off=26.0, L_on=44.0, w_bar=3/5, eps*=1e-11, UB_W5_L4.hi=0.01098280385137569009`) is **0/20 unconditional, `CONDITIONAL_ON_W97_TW35`** (conditional on the `T_w = 3.5 s` closed-loop tail decay weight; unproved non-Gaussian Girsanov premise). Retains `|ds1_phi| <= 3.226e-6` and canonical-`Q` WA amplification `7.0036x`.
- **Residual SEC `N-CSR` unlinked rows (`T4PP-G3`):** Broad 90.32% (< 95%; 1,141/1,141 aliases mapped) and Style 76.66% (< 90%). By the published SEC Form N-CEN schema (`Item C.3(b)`; offline probe, no N-CEN filing was fetched), tracking difference is reported for index funds only; cached Form N-PORT-P XMLs contain `0/296` `returnInfo/othInd` tags across 37 CIKs.
- Endogenous dynamic non-Gaussian equilibrium with nonlinear filtering and heavy-tailed state dynamics.
- Full continuous-time Lean 4 formalization of SPDEs, Itô/HJB PDEs, and filtering theorems.
- Independent blind human refereeing of the proofs and empirical analyses.

---

## How This Was Done

- **Multi-layer swarm & custom harness:** After an initial draft in October 2026, the core research and verification sprint ran continuously during **14–22 December 2026** as a **multi-layer swarm** on a **custom-built orchestration harness**: with dozens of concurrent research leads coordinating specialized sub-swarms that searched for proofs, built counterexamples, ran high-precision numerics, formalized results in Lean 4, and adversarially refereed one another (**over 11,400 parallel agent-hours** and 4,700+ git commits, and counting).
- **Models used:** Frontier models, including **Astra 6.2**, **Astra 6.3**, **Carbon**, and **Fable 5.2**: worked alongside smaller specialist models across the **Gemini**, **Claude**, and **Codex** families, cross-checking derivations to reduce single-model blind spots.
- **Formal verification:** **Lean 4 (`v4.36.0`)** checks the algebraic, combinatorial, spectral, eigenvalue, and logical cores across **53 historical standalone modules** (52 active, 31,894 total lines, 1,920 theorems and lemmas, 196/196 mutation tests caught, Lean #53 proves checker soundness &amp; discharges tile 217/neighbors while Python mirror checks 800/800 G3 tiles, declarations audited for axiom dependencies, zero `sorry`, including patched `#43–#46` and `#48–#53`). See [`method.html`](./method.html) for full scope and limitations.

---

## What Is in This Repository

| Component | Contents |
| :--- | :--- |
| **Monograph & write-ups** | The unified 570-page open monograph (154 unique references) covering all five theoretical pillars, scope restrictions, explicit retractions, and open problems. |
| **Lean 4 formalizations** | Standalone machine-checked proof modules verifying algebraic, spectral, eigenvalue, and logical cores with declarations audited for axiom dependencies (historical). |
| **Verification scripts** | Reproducible Python checks using outward-rounded interval arithmetic (`mpmath.iv`), high-precision solvers, and counterexample tests. |
| **Empirical pipelines** | Public-data analyses across Kalshi event contracts, Polymarket matched horizons, and SEC EDGAR `N-CSR` mutual-fund filings. |
| **Public companion site** | This static, tracker-free 5-page summary (`docs/`) for journalists, economists, and researchers from neighboring fields. |

---

## How the Results Are Verified (in Short)

- **Lean 4 (`v4.36.0`):** **53 historical modules** (52 active) · **31,894 lines** · **1,920 theorems & lemmas** · **100% declarations audited for axiom dependencies** (zero `sorry`) · **196/196 mutation tests** caught (incl. patched `#43–#46` and `#48–#53`) · **Lean #53:** checker soundness + tile 217/neighbors; Python mirror checks **800/800 G3 tiles**.
- **Certified numerics:** **50–80 digit** outward-rounded interval arithmetic (`mpmath.iv`) on key constants, inequalities, and phase-transition brackets, incl. **`T4P-G3` 800/800 PASS** (exact `[9/50, 11/50]`, `gap = 0/1`, `OPEN = 0`, `annulus_area = 0`, `max D_ub.b = -2.154e-11`, SHA-256 `b1ef5d23…490ac699`).
- **Empirical data:** **3 real-world markets** (`1,521` Kalshi events · `321` matched Polymarket events · `205` SEC mutual-fund trusts) with confounds reported and corrected openly.
- **Adversarial self-audit:** Cross-checked across multiple model families (**Gemini**, **Claude**, **Codex**) with explicit retractions of flawed intermediate claims. *Still missing: independent human peer review.*

---

## Author

**Sebastian Sonntag**: Post-doctoral researcher / research fellow in AI, **Tampere University** (`sebastian.sonntag@tuni.fi`). Alongside his work in artificial intelligence, he has a long-standing interest in financial markets and quantitative economics, and has been deeply fascinated by the Efficient Market Hypothesis, the question at the heart of this theory.

*Static, tracker-free companion site for GitHub Pages.*
