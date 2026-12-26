# The semidefinite relaxation of the minimum-information Kalman-Bucy gain problem is not always exact

26 December 2026. Lean: `Main.lean` (theorems `counterexample` and `relaxation_not_always_exact`).

## 1. The programme

A Hurwitz, B nonsingular, alpha, gamma > 0. Minimise

    f(X, Y) = Tr X + alpha Tr(B^T Y B) + 2 alpha Tr A

over X, Y >= 0 (symmetric n x n) subject to

    (a) M1(X) = A X + X A^T + B B^T >= 0,
    (b) [[Y A + A^T Y - gamma I, Y B], [B^T Y, -I]] <= 0,
    (c) W(X, Y) = [[X, I], [I, Y]] >= 0,
    (d) rank W(X, Y) = n, which says Y = X^{-1}.

The relaxation leaves (d) out. It is exact for (A, B, alpha, gamma) if it has an optimal solution that satisfies (d).

## 2. The instance (n = 2)

    A = [[-45, 60], [800/3, -450]],   B = [[30, 0], [-2455/9, 5 sqrt(263)/9]],   alpha = 450/4129,   gamma = 2.

Trace A = -495 and det A = 4250, so A is Hurwitz. det B = 50 sqrt(263)/3, not 0.
G = B B^T = [[900, -24550/3], [-24550/3, 670400/9]].

    X0 = [[2, -6], [-6, 78]],   Y0 = (1/400) [[287, 23], [23, 7]].

**Feasible.** M1(X0) = diag(0, 9800/9). With M2(Y) = Y A + A^T Y + Y G Y - gamma I (the Schur complement of (b)),
M2(Y0) = -(689/450) [[1, -1], [-1, 1]]. And Y0 - X0^{-1} = (27/400) m m^T with m = (1, 1/9), so (c) holds; the rank of W(X0, Y0) is 3.
The value is f(X0, Y0) = 338520/4129 = 81.98595...

## 3. (X0, Y0) is optimal for the relaxation

Let u = (1, 0), v = (1, 1), s = B^T Y0 v = (67/24, sqrt(263)/24), w = (-2, 1), r = X0 w = (-10, 90). For all symmetric X, Y

    f(X, Y) = 338520/4129 + p/30 + (40/4129) q + k,                                   (1)

    p = u^T M1(X) u                                        = 900 - 90 x11 + 120 x12,
    q = minus the form of the matrix in (b) at (v, s)      = 49/4 - (395/2) y11 + 1680 y12 + (3755/2) y22,
    k = the form of W(X, Y) at (w, -r)                     = 4 x11 - 4 x12 + x22 - 220 + 100 y11 - 1800 y12 + 8100 y22.

(1) is an identity between linear functions of the six entries. For a feasible pair p, q, k >= 0. Hence f >= 338520/4129, with equality at (X0, Y0).

## 4. No pair with (d) reaches this value

Let (X, Y) be feasible with Y = X^{-1} and f(X, Y) = 338520/4129. By (1), p = 0 and k = 0. Since W >= 0, k = 0 gives W (w, -r) = 0, so X w = r:
-2 x11 + x12 = -10 and -2 x12 + x22 = 90. With p = 0, 90 x11 - 120 x12 = 900, this has the one solution X = X0. But Y = X0^{-1} violates (b): with
h = X0^{-1} v, v^T M2(X0^{-1}) v = 2 h^T A v + h^T G h - 4 = 108800/(9 * 120^2) = 0.839... > 0. So the relaxation has no optimal solution with (d): it is not exact.

## 5. The two optimal values differ

Quantitative form (this is what Lean checks): every feasible pair with (d) has f(X, Y) >= 338520/4129 + 1/100000.

Suppose f is smaller. Then p < 3/10000 and k < 1/100000. The form of W at (w + t e_i, -r) is k + 2 t (X w - r)_i + t^2 x_ii >= 0; with
t = +-1/450 for i = 1 and t = +-1/2800 for i = 2 this and the bound on p give |x11 - 2| <= 1/200, |-2 x11 + x12 + 10| <= 5/1000,
|-2 x12 + x22 - 90| <= 3/100. Put D = det X and P = (x22 - x12, x11 - x12), so that Y v = P/D. Constraint (b) at (v, B^T Y v), times D^2, says

    D (30 P1 - (1100/3) P2) + (30 P1 - (2455/9) P2)^2 + (6575/81) P2^2 <= 4 D^2.

In the box: 0 < D <= 120.8, the first bracket is >= -423, the second is >= 331, P2 >= 7.98. Then 331^2 + (6575/81) 7.98^2 <= (4 * 120.8 + 423) D, that is
114730 <= 906.2 * 120.8 = 109469, false.

By Theorem 5 (i) of the paper the value of the problem with (d) is the optimal cost over time-invariant gains, so the relaxed value lies strictly below the optimal cost.
Numerically the optimal cost is 82.01151, the relaxed value 81.98595 (`check/verify.out`; the first number is computed by direct minimisation over the gain, not proved).
