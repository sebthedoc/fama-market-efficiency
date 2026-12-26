# Programs for *What do loans add to a wrong price?*

They need Python 3; `half_share` and `ideal` also need NumPy. All inputs are invented. They try the statements on made-up markets and prove nothing.

| Program | What it tries | Output |
|---|---|---|
| `debt.py` | Shared module: the model with loans, the rule of Section 3, and accounts of cash, debt and units | (module) |
| `count.py` | Section 2: how often loans keep an error alive or end one | `count.out` |
| `run2.py` | Theorem 4.1: where the price lands (`jump`) and the first rounds (`cyc`) | `jump.out` |
| `cycles.py` | Section 5: rounds in markets drawn at random | `cycles.out` |
| `boom.py half`, `sig`, `d2`, `d4` | Section 5: rounds close to one half; the round without a loss; the example without a + c >= d (Section 2); the example of Section 5 | `boom.out` |
| `balance.py` | Proposition 5.2: the balance of a round | (screen) |
| `boom.py kill`, `memory.py`, `memory2.py` | The table on memory | `boom.out`, `memory.out` |
| `corr.py` | Section 6: correctors in the market of Section 5 | `corr.out` |
| `half_share.py units 1 5000`, `fixed 1 5000` | Section 7: loans of 30 to 50 per cent, new units; the same with fixed units | `units.out` |
| `half_share.py corr 1 4000 draw`, then `ideal.py 150` | Sections 6 and 7: correctors who trade at every moment | `ideal.out` |
| `boom.py new clip`, `boom.py new neg` | Section 7: new units in the market of Section 5 | `boom.out` |

The programs use letters of their own: `l` is the share lent (`q` in the text), `z` is the loan rate above the usual return, so that `g = d + z`, `mu` is `omega`, `kap` is `varkappa`, `om` is the drain `delta`, and `k` is the bill `h`. The second program of Section 5, with its three delays and the draws of 240 markets, was a separate one and is not here.
