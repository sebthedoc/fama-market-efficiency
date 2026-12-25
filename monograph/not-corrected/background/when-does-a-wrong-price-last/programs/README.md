# Programs for *When does a wrong price last?*

They need Python 3; `market`, `last`, `both`, and `again` also need NumPy. All inputs are invented. They try the theorems on made-up markets and prove nothing.

| Program | What it tries | Output |
|---|---|---|
| `market.py` | Shared model module imported by `last`, `both`, and `again` | (module) |
| `last.py A` / `last.py B` | Theorems 3.2, 4.3, 4.5, and 4.6: does an error last in the gap, and with units that answer | `last.out` |
| `both.py` | Theorem 4.7 and the box of Theorem 3.2: units that answer and money that drains together | `both.out` |
| `expected.py` | Theorem 5.2: largest payout rate `y` with a second foreseen path, and example properties | `expected.out` |
| `again.py` | Strict reader's checks: `e_2 < e_c`, the counterexample in the order of questions, and Theorem 4.4 | `again.out` |
| `keep-or-end.py` | Section 6: foreseen draining paths, joint drop with lasting money, and bill of ending once | `keep-or-end.out` |

The programs use letters of their own: `k` is the unit slope in `keep-or-end` (while `market`, `last`, `both`, `expected`, and `again` take `e0 = h/y` directly); `mu` or `w` is the wear rate `omega`; `om` is the drain `delta`; `gam` is `gamma`; and `h` is the unit price push `V` in `market`, `last`, `both`, and `again`.
