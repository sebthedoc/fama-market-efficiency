# Proof

Player 1 has actions 0, 1, 2; player 2 has 0, ..., 2r. N = 2r+1. Name the columns: D_i = i-1 (i = 1..r-1), U_i = r-2+i (i = 1..r), q = 2r-1, p = 2r.

**Cycle.** Player 1 goes 0,1,0,1,...,0,1,2 and back to 0; player 2 goes U_1, D_1, U_2, D_2, ..., U_r, p, q and back to U_1. Player 1 moves 0→1 at U_i, 1→0 at D_i, 1→2 at p, 2→0 at q. Player 2 moves U_i→D_i and U_r→p against 1, D_i→U_{i+1} and q→U_1 against 0, p→q against 2.

**Player 1.** Row 0 is zero. Row 1 is g(c) = 2c - (2r-3): negative at every D, positive at every U. Row 2 minus row 1 is c - 2N for c < p and 1 at p. Both differences rise strictly in c, so the game is strictly supermodular. At q row 2 is N - (N+2) < 0.

**Player 2.** Against 0: N(2i-1) at U_i, 2Ni at D_i, 0 at q, -3 at p. The payoff rises along U_1, D_1, U_2, ..., U_r, and q lies below U_1. Against 1 add c in the columns U and D, N² at q, N²+1 at p: a rising amount. Since |c| < N the order along U_1, D_1, ..., U_r stays, and p = N² - 2 lies above U_r ≤ N(N-2) + N. Against 2 add c once more: q gets N² + 2r - 1, p gets N² + 2r - 2, so q is better.

**Different profiles.** Each column is entered once in a cycle, and in each column the two profiles differ in the action of player 1.

r = 2 gives T = 5 > 3 = min(3, 5).
