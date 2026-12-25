# Candidate B1: directions are policed, sizes are not

25 December 2026, by the lead of group B. Algebra by hand; closed forms checked by `calc/check1.py` (simulation) and `calc/check2.py` (exact). Not attacked, not searched in print. Items refer to `../PLAN.md`.

## The idea
A price can move without news in two ways. It can go to a wrong level, or it can only go there more roughly. A wrong level must come back, and whoever sees it is paid for waiting. That pay limits how much of all movement can be error, how fast errors may return, and in how many independent places they may sit. Nobody is paid in the same way for knowing that tomorrow will be rough, so calm and storm are not limited. Hence excess movement should sit where the pay is small: in slow errors, common to many shares, or errors that nobody can see.

## Setting and formulas
Log price p = w + e. Yearly variance of returns is set to 1. The lasting part w has variance share g, so the variance ratio at very long horizons is g. The error e returns at the rate 1/τ. Its pushes have variance share a and correlation r with those of w: g + a + 2r√(ga) = 1. Pay is measured by the yearly squared Sharpe ratio S².

1. Somebody who knows e: S_v² = a/(2τ). With r = 0 this is (1 − g)/(2τ).
2. Somebody who knows only past prices: S_p² = (1 − √g)²/(2τ), whatever r is.
3. With r = 0 the ratio of the two depends on g alone: S_p²/S_v² = (1 − √g)²/(1 − g) = (1 − √g)/(1 + √g).
4. Variance ratio at horizon T: 1 − VR(T) = (1 − g)[1 − (τ/T)(1 − exp(−T/τ))] ≤ (1 − g)T/(2τ).
5. N errors with independent risks, seen with squared correlation c: the squared ratios add up to N·c·a/(2τ). If nobody can earn more than S*, then c·a ≤ 2τS*²/N.
6. With r = 0 and N = 1, 4 and 1 give 1 − VR(T) ≤ T·S_v².
7. A visible error that lives for less than about cost/(S*·σ) is limited by the cost of trading, not by risk.

Example, not evidence: g = 0.5, τ = 4 years, one market. Knowing the value pays S = 0.25; knowing prices only pays S = 0.10, and about 370 years of data are needed for a t-value of 2. The same errors, independent in 1,000 shares and visible, would pay S = 7.9.

## What it says, frozen before any table was opened for this purpose
- F1 (6). One market: g from long variance ratios, τ from the fading of value signals, S_v from value timing and S_p from long reversal must fit 1 to 3. Four measured numbers, two unknowns.
- F2 (6). Between single shares: the reverting share of own, independent movement is of the order 2τS*²/N, far below one per cent if visible. A large reverting share must be common to many shares or absent from every public signal.
- F3 (7). A sudden move and the absence of news are both visible, so c is near 1. The part that comes back must be small, and smaller where such moves are more frequent and more independent. Rival: overreaction gives a constant proportion.
- F4 (6, 10). If movement in trading hours without news is error, reversal over 3 to 5 years follows past *day* returns and not past *night* returns. Rival: the view that night returns carry the mood of small investors says the opposite. I half remember papers that split momentum and reversal by night and day, but not their result.
- F5 (6, 10). If variance vanishes for good when an exchange is closed while news goes on, the vanished share is made of errors, and 1 − g should equal it. If not, trading makes *lasting* movement, and the reading "no news means error" is dead.

Dead if: F4 has the opposite sign in the main published table; or F5 shows lasting variance made by trading; or F1 misses by more than its errors.

## Weak points I see
1. Formulas 1 to 4 are arithmetic of an assumed process. The economics is only the ceiling S*. Ceilings on Sharpe ratios are old (Ross; Hansen and Jagannathan; Cochrane and Saa-Requejo), and the sum over shares is the bound of arbitrage pricing. New at most: the joint use of share, life, number and visibility, and formula 3.
2. The same arithmetic holds if e is changing pay for risk. F1 cannot tell the two apart. F4 and F5 may.
3. It limits excess movement; it does not produce it.
4. One life τ is a simplification. For several independent errors the pays add.
5. It says nothing on the *shape* of tails (8) or the *form* of the memory (9), only why nobody removes them. That "why" is itself loose: options do let people trade on roughness.
6. Dependence between shares decides everything in 5. N must be measured from returns, not chosen.
7. Joint candidate J (`../theory/CANDIDATE_JOINT.md`) also contains a pay per life of an error. The relation between the two is not worked out.

## Addition, 25 December: the ceiling from free entry (theory lead)
Source: last section of `../theory/CANDIDATE_JOINT.md`. I repeated the algebra and a numerical solution; both agree. The frozen predictions above are unchanged.

Where correctors enter freely, with x their risk aversion times yearly bill and r = 0:

  a = 1 − 1/(1 + 2xτ)², so √g = 1/(1 + 2xτ).

For short lives a ≈ 4xτ, which is formula 5 with N = c = 1 and S*² = 2x. For N independent errors under one bill, x becomes x/N. At long lives the linear ceiling of formula 5 is too generous, since a cannot exceed 1. This replaces the open S* by two inputs, but x is not yet measured apart. It inherits the assumptions of J, among them constant absolute risk aversion and endless patience, and has not been attacked. It does not separate error from changing pay for risk; only F4 and F5 could.

## Record on F4, 25 December (after freezing)
F4 above was written before this table was opened; its text has not been changed. Reported by the literature lead (`../literature/TARGETED.md`, section 5), not opened by me: Lou, Polk and Skouras 2019, Table 4, next month's whole return on past returns, standard errors in brackets.

| Past return | Day part | Night part |
|---|---|---|
| Last month | −2.96 (0.69) | −0.16 (0.70) |
| Average with a 60-month half-life | −2.5 (3.6) | −4.9 (4.2) |

At the horizon of F4 this neither supports nor refutes it. Neither figure differs from zero, and the point estimates lean the wrong way. Book-to-market and other traits are held fixed, which may take away part of the long reversal. The one-month result has the sign of F4 but is not counted for it: F4 speaks of 3 to 5 years, and reversal within a month has a printed explanation of its own, pay for supplying liquidity. F4 is untested so far.
