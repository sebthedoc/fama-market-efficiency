# Programs for *When does a wrong price last?*

They need Python 3; `market`, `last`, `both`, and `again` also need NumPy. All inputs are invented. They try the theorems on made-up markets and prove nothing.

| Program | What it tries | Output |
|---|---|---|
| `market.py` | Shared model module imported by `last`, `both`, and `again` | (module) |
| `last.py A` / `last.py B` | Theorems 3.2, 4.3, 4.5, and 4.6: does an error last in the gap, and with units that answer | `last.out` |
| `both.py` | Theorem 4.7 and the box of Theorem 3.2: units that answer and money that drains together | `both.out` |
| `expected.py` | Theorem 5.2: largest payout rate `y` with a second foreseen path, and example properties | `expected.out` |
| `again.py` | Strict reader's checks: `e_2 < e_c`, the counterexample in the order of questions, and Theorem 4.4 | `again.out` |
| `keep-or-end.py` | Section 7: foreseen draining paths, joint drop with lasting money, and bill of ending once | `keep-or-end.out` |

The programs use letters of their own: `k` is the unit slope in `keep-or-end` (while `market`, `last`, `both`, `expected`, and `again` take `e0 = h/y` directly); `mu` or `w` is the wear rate `omega`; `om` is the drain `delta`; `gam` is `gamma`; and `h` is the unit price push `V` in `market`, `last`, `both`, and `again`.

## Section 6: `which/`

`true_border.py`, `small_y.py` and `today.py` call `inner`, and `fear.py` calls `sel`: compile them first in the same folder with `cc -O3 -o inner inner.c -lm` and `cc -O3 -o sel sel.c -lm`. `units.py` needs SciPy.

| Program | What it tries | Output |
|---|---|---|
| `rule.py`, `border.py` | The ending path run backwards and the average rule, which is necessary and not sufficient | (modules) |
| `band.py`, `chosen.py` | Up to which y an ending path exists; for which markets the average rule says that the end wins. Where these two say "the rest", the end may still win | `band.out`, `chosen.out` |
| `today.py` | The table: up to which y the end wins, by the front and by the average rule | `today.out` |
| `true_border.py`, `small_y.py` | The figures at which the front stands still, for six markets and for falling y | `true_border.out`, `small_y.out` |
| `fear.py` | Proposition on a rest under fear: the largest chance a rest can carry (its first lines are about the average rule only) | `fear.out` |
| `cap.py` | The least stake for an end | `cap.out` |
| `units.py` | An ending path when units answer | `units.out` |

Letters here: `z` is zeta, `s` and `s1` the steps of chance, `X` or `XC` the most that can be staked, `k/y` is `h/y`, `mu` is omega.
