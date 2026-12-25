# Frozen prediction: how fast can a visible gap close?

Frozen 25 December 2026 by the group lead, before anybody in the group collected closing speeds for this test. No later change except by a dated addition at the end.

## The statement
Let g be the gap, σ the yearly risk of a unit position against it (hedged where the market can be hedged, the gap's own swings included), χ a corrector's yearly cost of capital and effort as a share of wealth while the position is held, γ relative risk aversion. With free entry the expected yearly gain on the position, payouts and payments included, is at most

  h = √(2γχ)·σ,

with equality while correctors are present. So a gap of today's size g cannot be expected to close in less than about g/h years. It takes longer if the mistake behind it fades by less than h a year.

Fixed inputs: γ = 3; χ from 1 to 3.4 per cent, the range already used in `f4-visible/PAPER.md`. So h/σ lies between 0.24 and 0.45, middle value 0.35 at 2 per cent. No other value may be chosen later. If one corrector holds J independent gaps under one bill, h/σ is divided by √J; so 0.45 is an upper limit in that case too.

## Where it applies (decided now)
Value visible; entry not barred by law or by lack of shares to borrow; round-trip trading cost below a quarter of the gap; life of a month or more; no holder who can force payment (activists); no time in which correctors are losing their funding. Everything else is reported in a separate table and does not count either way.

## Predictions
P1. *Upper limit.* The mean yearly gain on closing gaps of a kind, after trading costs and market risk, is at most 0.45σ.
P2. *Fixed amount.* Within a kind, among gaps large enough for correctors to be there, the yearly fall does not grow in proportion to size: elasticity of fall to size near 0 for the largest, and below 1/2 overall. Proportional closing says 1.
P3. *Risk.* Across kinds, the yearly fall of large gaps goes with σ, slope 1 in logarithms. Cost times waiting says slope 0.
P4. *Cost.* At a given σ it goes with the root of χ, slope 1/2. Cheaper correctors: slower fall in per cent a year, from a smaller gap.

## What refutes it
- P1: two or more kinds in scope whose mean yearly gain is above 0.45σ by more than two standard errors.
- P2: elasticity above 1/2 by more than two standard errors in the kind with the best data, or in most kinds.
- P3: slope on σ below 1/2 by more than two standard errors, with at least eight kinds.
- P4: a clean case in scope in which correctors' cost fell for outside reasons and the yearly fall of gaps of equal size rose.
If fewer than three kinds give both a yearly fall by size and σ, print cannot decide P1 and P2. If fewer than eight, it cannot decide P3.

## Rivals
Proportional closing (Campbell and Kyle 1993, and any linear model): P2 fails. Kondor (2009): the expected gap closes at a fixed chance a year, so again in proportion. Cost times waiting: P3 fails. Ordinary pay for risk with a constant Sharpe ratio says the same as P1 and P3 without any bill; only the level and P4 separate it from us.

## Already seen, so no evidence
Daniel, Klos and Rottke 2023 (13 per cent in year one, 42 over the next four; past losers 19 in one year, then none). Closed-end funds: half-life 7.7 months, 8.3 to 1.9 per cent on one unification, extreme premia return at −0.108 a month against −0.117 for all funds (this last one leans against P2). Taiwan by regime. Twins about half a year, A and H shares 40 trading days towards a level. Country index moves gone within a year. The means and spreads of inflation-linked and currency gaps in `../../literature/A_GAPS.md`. These may be shown beside the test, marked as seen.
