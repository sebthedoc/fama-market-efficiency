# Programs for *How high can a wrong price go, and who stops it?*

Python 3 without packages, and a C compiler. All inputs are invented. The programs try the theorems and give the examples; they prove nothing. Each run takes less than two minutes.

| Program | What it gives |
|---|---|
| `height.py` | where a rise ends, with and without loans (Section 2) |
| `slow_rise.py` | the same with money that comes over years, payouts put back (Section 2) |
| `late_units.py` | units that arrive late (Section 2) |
| `lift.py` | the three kinds of believers, and what breaks the lift (Section 3) |
| `squeeze.py` | bettors whose money shrinks as the price rises (Section 3) |
| `stay.c` | how long bettors must stay: `cc -O2 stay.c -lm`, then `./a.out d`, `e`, `f 7 12` and `f 11 40` (Section 4) |
| `quick.c` | how quick they must be, chance and doubt: `cc -O2 quick.c -lm`, then `./a.out d 1`, `d 2`, `n`, `l`, `h`, `y 8 1` to `y 8 6` (Section 4) |

The `.out` files are the outputs of these runs. `quick_d_half.out` is `d 2` with half the time step, and other times to trade.
