# Edition v53.43: Ten more open problems solved and one in part, checked by Lean, plus per-problem subpages and the neutral Disagreements page

Published 26 December 2026, 12:39:43 UTC (building on Edition v53.41 and incorporating the verified Edition v53.42 entries 184 to 186).

## New open problems solved in v53.43 (checked by Lean)

- **Problem 187:** *Asymmetric reserve prices in competing auctions* (Virág, Theoretical Economics, 2010, page 253, footnote 11). Refuted: with two sellers, two buyers, zero seller cost, and an explicit continuous strictly positive piecewise-linear density on [0, 1], an asymmetric pure-strategy equilibrium exists (reserves around 0.3433 and 0.4699).
- **Problem 188:** *Stationarity condition for a covariate-modulated Hawkes process* (Sancetta, Econometric Theory, 2018; arXiv:1702.05315v1, Section 5.3.1, page 28, eq. (18)). Confirmed sufficient: $a_0 > \mathbb{E}[\exp(g_0(X(t)))]$ implies stationarity, and in Section 5.3.1 the sharp threshold is governed by $a_0 \mathbb{E}[\exp(-g_0(X_0))] = 1$.
- **Problem 189:** *Imperfect competition and global-game uniqueness* (Challe and Chrétien, European Economic Review, 2018, page 91 of hal-03440891v1). Confirmed for both market orders and demand schedules (Kyle 1989), every $N \ge 2$ strategic traders, and every finite private signal precision.
- **Problem 190:** *Market viability under proportional transaction costs* (Bayraktar and Yu, Mathematical Finance, 2018, Theorem 2.8; erratum arXiv:1312.3917v7, 2025). The implication (1) implies (2) does not hold as stated: a one-stock market with deterministic step price (1, 2, 4) and proportional cost 1/2 satisfies robust NUPBR and NLABP yet admits no CLMS and hence no SCLMS.
- **Problem 191:** *The forward price at infinity in a bubble* (Tsuzuki, 2025, arXiv:2401.05549v4; Champagnat and Villemonais, Advances in Applied Probability, 2018, arXiv:1506.02385v3). Not always finite: an explicit positive, locally Lipschitz volatility yields a strict local martingale for which $E_y[Y_T] \to \infty$ as $y \to \infty$ for every $T > 0$.
- **Problem 192:** *Regular networks and coordination* (Wang, Akyol and Vasconcelos, 2026, arXiv:2604.07751v1, Remark 5). Not always optimal: with 9 agents and 18 links, a triangle-free irregular network beats every 4-regular network when task difficulty is just below 1/2.
- **Problem 193:** *Poisson state-dependent participation in a common-value auction* (Lauermann and Wolinsky, Theoretical Economics, 2022, Section 5.2, page 856). Confirmed in full (Theorem 1 items 1, 2a, and 3, and Corollary 1) with $\mu_h/\mu_\ell$ replacing $n_h/n_\ell$, verified across an 18-module Lean chain with a concrete worked sequence witness.

## Partial answer

- **Problem 194:** *Dark pools with high signal precision* (Ye, 2016, arXiv:1612.08486v1, Remark 1, page 28). In a concrete allowed instance with deterministic liquidity demands ($Z^+ = Z^- = 5$), uniform delay cost $G(d) = d/2$, $\sigma_v = 1$, $\mu = 1$, and $\rho = 10$, equilibrium exists and is unique for all sufficiently small signal noise, and both adverse selection and net informed dark-pool participation strictly increase with precision near the limit.

## Also included from Edition v53.42

- **Problems 184–186:** Elizalde and Escudero (2022), Geanakoplos (2010), and Nakamura (2026), plus the fuller answer to Problem 166 (Tirole 1985) and note updates on Problems 56 and 173. See [RELEASE_NOTES_v53.42.md](RELEASE_NOTES_v53.42.md).

## Editorial & site updates

- Updated `README.md` with the approved concise opening summary (`q-69e0a31a`).
- Simplified `RESULTS.md` and `docs/our-results.html` to start directly with *What we have found about prices* and a concise *Open problems solved* summary (removing the duplicate 170+ problem list).
- Added standalone per-problem static HTML pages under `docs/solved/<slug>.html` with a lightweight, searchable index table at `docs/solved-problems.html` (preserving legacy `#problem-<N>-...` anchors via redirect).
- Added the neutral standalone page [Disagreements with published statements](../DISAGREEMENTS.md) (`docs/disagreements.html`, `q-1f57b212`).

## Counts

- Total open problems published: **183** (143 whole, 38 solved in part, 2 answered earlier by others and not counted).

All proofs were found, written, and read by AI systems; no independent human referee has examined them. Lean has checked the formal theorems listed in `proofs/open-problems-solved/problems.json`.
