# Call for Empirical Tests

This project concentrates on theory and Lean-checked proofs. No core theorem has yet passed a decisive test on market data, and researchers with access to market data are warmly invited to test these predictions and try to refute them.

Several predictions written down in this repository have already failed or could not be distinguished from simpler rules, and those outcomes are recorded openly below. If you have access to data that can test an open prediction, or cleanly refute one that is still undecided, we would like to publish the result either way.

Web version: [https://sebthedoc.github.io/the-price-of-being-right/test-it.html](https://sebthedoc.github.io/the-price-of-being-right/test-it.html)

## Prepared prediction suites

The nine working prediction suites below live unchanged in [`verification/predictions/`](verification/predictions/), together with their SHA-256 fingerprints and prior-exposure notes in [`verification/predictions/README.md`](verification/predictions/README.md). None of them is fully blind, and the table states every failure and limitation plainly.

| Suite | What is predicted | Data needed | What would refute it | Current status |
|---|---|---|---|---|
| [closing-speed](verification/predictions/closing-speed) | How fast a visible gap closes: expected yearly gain at most `h = sqrt(2 * gamma * chi) * sigma` under free entry. | Cross-section of visible mispricings (closed-end funds, twins, dual listings) with hedged gap volatility, capital/effort costs, and net closing speeds. | Larger gaps closing faster than the bound allows (slope >= 1/2 where less than 1/2 was predicted). | **Refuted (1 of 4).** On closed-end funds, a 1% larger gap closed 1.41% faster per year (SE 0.16), pre-cost. One prediction not refuted; two untestable. Ledger `V-00044`: `fail`. |
| [large-moves](verification/predictions/large-moves) | Which sudden price moves revert: excess movement should sit in slow errors, common factors, or hidden errors rather than fast, visible ones. | High-frequency or daily returns around large price moves, with news flags, factor decompositions, and subsequent reversal horizons. | Fast, idiosyncratic, visible moves reverting strongly at rates above the pay bound, or failing to separate from simpler volatility rivals. | **Failed / dropped.** Of five predictions, F4 failed, F3 could not be told from its rival, and F1, F2, F5 were given up as tests. Formulas had errors and the idea was dropped. Ledger `V-00017`: `fail`; `V-00018`: `partial`. |
| [trading-volume](verification/predictions/trading-volume) | Why so much is traded: tolerated yearly loss `L = cV` stays steady as trading cost `c` varies, giving elasticity `e = -1`. | Long-run panel of market turnover and all-in trading costs around transaction-tax changes or exogenous tick/fee shifts. | Turnover elasticity materially different from `-1`, or yearly cost `L` shifting sharply with cost changes. | **Refused / failed.** First file refused by its own rule. Two follow-up ideas in `PREDICTIONS_2.md` also failed. |
| [gap-map](verification/predictions/gap-map) | Whether our division of gaps explains why published models disagree on capital and closing speed (Part 1), plus real-case predictions (Part 2). | Exogenous shifts in arbitrageur capital and measured gap-closing speeds before and after the shift (for Part 2). | Published models falling in the wrong region (Part 1), or real gaps moving in the opposite direction after a capital shock (Part 2). | **Part 1 failed; Part 2 untested.** Region map did not explain model disagreements as expected. Real-case predictions in Part 2 remain untested. Earlier `CASES.md` is void. |
| [learning-machines](verification/predictions/learning-machines) | How wrong prices stay when learning algorithms (Q-learning, bandit, Hedge) do the correcting against informed/uninformed order flow. | Computer experiment only (not market data): controlled runs across number of learners `N`, cost `kappa`, and grid/tuning settings. | Equilibrium error departing from competitive, Nash, or cartel benchmarks outside the frozen verdict rule. | **Dropped.** Computational experiment, not a market test. Dropped by its own rule because what remained was already known. |
| [bubbles](verification/predictions/bubbles) | Whether premiums of one kind (such as treasury-holding or crypto-treasury firms) end at roughly the same time. | Dated start and end series for a clean cohort of comparable premium episodes, using a pre-committed list of firms and end definitions. | End dates widely dispersed across the cohort rather than clustering under the frozen rule. | **Undecided.** Too few dated cases to decide under either firm list. |
| [ten-cases](verification/predictions/ten-cases) | Size of mispricing across published cases predicted by one formula (with `INPUTS.md`, `predict.py`, and `PREDICTIONS.out`). | Out-of-sample mispricing cases with independent inputs for costs, risk, and horizon measured before examining gap sizes. | Predictions failing to beat a simpler rule (or deviating systematically from observed gap sizes). | **Not passed.** Ten of thirteen listed cases could be scored; three could not test the formula and the other seven could not tell it from a plainer rule. |
| [lost-analysts](verification/predictions/lost-analysts) | Which markets stay worse after losing price correctors (small firms left with zero or one analyst versus firms keeping five or more). | Brokerage mergers or analyst-coverage exits, matched with post-exit liquidity, volatility, and mispricing horizons by firm size. | Small, uncovered firms recovering as quickly and completely as heavily covered firms after exogenous analyst loss. | **Undecided.** Outcomes remain open; no decisive multi-year test by size and remaining analyst count. |
| [visible-bills](verification/predictions/visible-bills) | Whether showing traders what trading costs them (mandatory loss warnings, public studies) lowers payments and moves prices closer to value. | Regulatory disclosure events (e.g. EU broker loss warnings, India F&O warnings) separated from simultaneous leverage or tax changes. | Payments falling by less than one quarter of their size, or trading and pricing errors failing to decline. | **Failed by its own rule.** Where measured, payments mostly fell by 5% to 20% or not at all, below the pre-set 25% threshold. |

Three additional sets described in [`verification/predictions/README.md`](verification/predictions/README.md#what-is-not-here) are not stored as subdirectories here: one on error size versus correction cost (counted against us on Lee and Watts, 2018), one on how correctors' money and news change closing speed (untestable: one pair found where five were needed), and a position-limit versus charge rule (untested).

## Frozen pre-search forecasts open to new data

Alongside the nine suites above, [`verification/predictions/frozen/`](verification/predictions/frozen/) holds 41 frozen forecast files (with addenda) whose SHA-256 fingerprints were published with their tests in [`verification/predictions/README.md`](verification/predictions/README.md#what-became-of-them). Of 30 completed literature evaluations, none passed as a whole: four fell cleanly (new units, how often gaps end, early news, and home-loan limits), and most others remain **not tested** for lack of open published data matching the frozen rules.

Researchers with proprietary or granular market data can directly test the open forecasts in [`frozen/`](verification/predictions/frozen/), including:

- `PREDICTION_ALONE.md`: whether a stock-future gap widens in proportion to correctors pushed out by a short-sale ban.
- `PREDICTION_ONE_CHANGE.md`: whether cheaper trading bills fail to close a gap when arbitrageur capital is scarce (the two quiet-time parts already fell; the scarce-capital claim is still untested).
- `PREDICTION_DEAL.md`: whether bans on paying controlling insiders keep dual-class share gaps open.
- `PREDICTION_BEGINNERS.md`: how retail beginner losses respond when counterparties gain better tools.
- `PREDICTION_WHO.md`: whether larger gaps end sooner when outsiders force convergence rather than insiders.
- `PREDICTION_DEBT.md` and `WHICH_DEBT.md`: whether equity markets can remain calm when margin debt exceeds the model's threshold.
- `FORECAST_HALF_YEARLY.md`: price moves at earnings announcements for half-yearly versus quarterly reporters.
- `FORECAST_AFTER.md`: whether a gap shrinks below its prior baseline after a large demand push comes and goes.
- `FORECAST_LOOKING.md`: whether visible gaps shrink when accessing company filings becomes cheaper.
- `FORECAST_HOUSE.md`: whether the manager keeps the assets when a British investment trust merges (2000 to 2014).
- `DRAFT_FORECAST.md` and `PREDICTION_STAYERS_ADDENDUM.md`: whether retail trading falls far less than new-account growth when beginners exit.

## Existing empirical diagnostics

The project also maintains a separate descriptive page, [Empirical Diagnostics](https://sebthedoc.github.io/the-price-of-being-right/empirical.html), summarizing Kalshi event contracts, Polymarket markets, and mutual-fund returns from SEC Form N-CSR filings. Those diagnostics are descriptive only, test no core theorem, and do not satisfy the data-quality gate on benchmark linkage. Causal tests of the theory remain open.

## How to contribute an empirical test

You need no permission to begin. Both confirmations and refutations are published openly, and refutations are especially valuable. Choose whichever channel suits you best (matching [`CONTRIBUTING.md`](CONTRIBUTING.md)):

- **GitHub Discussions:** Share a proposed test design, dataset pointer, or preliminary result in [Ideas](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/ideas), ask clarifying questions in [Q&A](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/q-a), or post anything else in [General](https://github.com/sebthedoc/the-price-of-being-right/discussions/categories/general).
- **GitHub Issue or Pull Request:** Open an [issue](https://github.com/sebthedoc/the-price-of-being-right/issues) naming the prediction file, dataset, sample period, and result (positive, negative, or inconclusive), or send a [pull request](https://github.com/sebthedoc/the-price-of-being-right/pulls) with your analysis script and summary. Do not commit proprietary raw data or PDFs.
- **E-mail:** Write to [sebastian.sonntag@tuni.fi](mailto:sebastian.sonntag@tuni.fi), the address of the author, if you do not want to write in public or have no GitHub account. Say which prediction or chapter you tested, what you found, and whether you may be named.

We publish both confirmations and refutations openly, and enter completed checks into the public ledger at [`verification/ledger/`](verification/ledger/). Contributions that are used are credited by name, if you wish. By contributing you agree that texts are published under CC BY 4.0 and code under Apache 2.0, as the rest of the repository.
