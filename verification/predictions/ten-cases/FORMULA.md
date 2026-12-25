# Gate 0: the formula and its rivals, fixed before the comparison (version 2)

24 December 2026. Version 1 (23:24, hash in `freeze.txt`) had the cost and risk rules below; version 2 adds the error budget (AMBITION.md) and the two naive rules. No comparison was made in between. After `OUTCOMES.md` is opened nothing here or in `INPUTS.md` is changed.

*Not blind.* The author had read `s48-truth-pays/FACTS.md` and had met the average discount of UK funds while looking for their costs. So for the visible cases this is a test of consistency, not a prediction. For the whole market, one large stock and one small stock no outcome had been looked up.

## The value is visible: twins, funds, carve-outs, A and B shares, the same bet on two exchanges
**The error budget gives zero.** Price setters see the value and close the gap. So do price setters who fear risk:

Holders carry the noise stock X, over their wealth. Gap g = l X; noise m per root year, running off at kappa; payment at rate d; unhedgeable volatility s; risk aversion gamma. Judged at market prices,

    l (d + kappa) = gamma (s^2 + l^2 m^2) .

The value of the pair is certain, s = 0, so one root is l = 0. The other, l = (d + kappa)/(gamma m^2), is a gap held open by fear of its own movement. If people judge risk by what they last saw, l moves to gamma (s^2 + l^2 m^2)/(d + kappa). The slope of this map is 0 at the low root and 2 at the high one. So the twins would close. **Fear of risk in the price setters does not repair the model.** (One threshold is back: no root if 2 gamma s m > d + kappa. Known from Spiegel 1998.)

What is left is the cost of holding. Rule C:

    gap = c / (d + kappa), or c T if the date T is known, or no bound if the trade is forbidden.

It is costly arbitrage, known since Pontiff and Shleifer and Vishny. It differs from naive rule 1 only by kappa.

## The value is hidden: whole market, one stock, a bet far from its date
Rule B, the error budget. A person costs the share phi of her wealth a year; vol is the volatility of the portfolio's own news; share is its part of lambda:

    gap = vol sqrt(gamma phi share / 2) / d ;   with a known date T:  gap = vol T sqrt(gamma phi / 3)   (average up to T).

The second line is my derivation from r104, section 4: D = G^2 S^2 sigma^2 T^3/12, and the pay G S sigma^2 T/4 for the group equals its cost. Unread.

## Naive rules
- N1: (yearly cost of holding + fee)/d, or that times T.
- N2: volatility times the square root of the wait.

## Common numbers
gamma = 3. phi = 1.5 per cent (range 1 to 2). kappa = 0.25 a year (0.1 to 1), noise that lasts four years, *not measured*. For stocks and the market d = 0.25 (0.1 to 1), *not measured*. c = b + phi h + e: fee for borrowing b, own wealth tied up per unit h, costs e that the claim pays out.

## Pass
Right order, most sizes within a factor of three, and better than both naive rules on the same cases.
Second question: left alone if gamma f/nu > 0.17.
