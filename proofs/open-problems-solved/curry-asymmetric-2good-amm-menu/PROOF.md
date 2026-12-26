# The conjectured menu can be improved

Setting (Curry, Fan and Parkes, arXiv 2402.09129v1, Sections 2 and 5.3): a trader's values (x, y) for two goods are uniform on the unit square. A market maker who values each good at 1/3 and learns nothing from the trade offers a menu of trades with payments. A trader takes the trade that is best for them. Profit is the payment minus 1/3 for each unit sold (plus 1/3 for each unit bought).

Their menu (Table 3) sells the pair at g = 1.2313, exchanges one good for the other at p = 0.4374, buys either good or both, and never sells one good alone.

**Add one offer: one unit of good 1 alone at the price t.** Write m = (p + g)/2 = 0.8343, d = (g - p)/2, e = 1 - m = 0.1657, and take t = m - h with a small h > 0.

1. *Who takes it.* The trade (1,0) at t is better than nothing if x > t, better than (1,-1) at p if y > t - p = d - h, better than (1,1) at g if y < g - t = d + h. The other offers are worth less there. So the takers fill the rectangle x in (t, 1], y in (d - h, d + h), with the area 2h(e + h).
2. *What they brought before.* Below y = d: p from those with x > y + p, else nothing. Above y = d: g - 2/3 from those with x > g - y, else nothing. Those who did not trade fill a triangle of area h^2; the other two parts have the area h(e + h) - h^2/2 each.
3. *The difference.* New: 2h(e + h)(t - 1/3). Old: (p + g - 2/3)(h(e + h) - h^2/2) = 2(m - 1/3)(h(e + h) - h^2/2). The difference is

       h^2 (2/3 - 3e - 2h).

With e = 0.1657 it is positive for every h below 0.0848. With the price t = 4/5 it is 0.000119, on a profit of 0.30334. All constraints of the paper still hold, since the new mechanism is again a menu that contains 'no trade', and nobody with values (1/3, 1/3) gains.

**Where the argument in the paper stops.** Appendix E fixes the five unknown lengths by asking that positive and negative mass are equal in each region. That is necessary. It is also needed that the mass on the right edge can be spread inwards: near y = d the edge carries 2/3 for each unit of height and the strip of width e can take 3e. So e must be at least 2/9 = 0.222 if one good alone is not sold, and in Table 3 it is 0.1657.

**Computed, not proved.** With both offers (1,0) and (0,1) at 7/9, exchange at 4/9, the pair at 1.2413 and the three offers to buy unchanged, the profit is 0.303780, which is 0.15 per cent above that of Table 3. In a random search over the prices of these nine trades nothing better was found. Whether that menu is optimal is not shown here.

Formal: `Main.lean`, theorem `not_optimal`; `table3_improved` gives the better mechanism, with t = 4/5 and good 1 only; `table3_exists` shows that a mechanism as in Table 3 exists. Ties may be broken in any measurable way.
