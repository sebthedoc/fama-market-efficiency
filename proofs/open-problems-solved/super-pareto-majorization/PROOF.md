# Remark 4 of Chen, Embrechts and Wang: a counterexample with two losses

## Statement refuted
For iid super-Pareto X1, ..., Xn and θ, η in the simplex with θ below η in majorization order,
Σ η_i X_i ≤st Σ θ_i X_i (relation (13)).

## Counterexample
Y1, Y2 iid Pareto(1), P(Y > y) = 1/y for y ≥ 1. f(y) = y + 31 max(y − 5, 0), so f is increasing,
convex, f(0) = 0 and f(1) = 1 > 0: X_i = f(Y_i) is super-Pareto and regular. Take θ = (1/2, 1/2),
η = (1/10, 9/10) and the level 3. Since (1/2, 1/2) is the average of (1/10, 9/10) and (9/10, 1/10),
θ is below η in majorization order. Claim:

P(X1/2 + X2/2 > 3) < P(X1/10 + 9 X2/10 > 3),

so η·X ≤st θ·X is false.

## Proof
Write U_i = 1/Y_i, independent and uniform on (0,1].

*Even portfolio.* X ≥ 1. If Y1, Y2 ≤ 5 then X_i = Y_i. If Y1 > 5 then X1 > 5 and X1 + X2 > 6. So
{X1 + X2 ≤ 6} = {Y1 + Y2 ≤ 6} (the event Y1 + Y2 ≤ 6 forces both Y_i ≤ 5). In terms of U this is
{U2 ≥ U1/(6U1 − 1), U1 ≥ 1/5}. Its probability is
∫_{1/5}^1 (1 − u/(6u − 1)) du = 2/3 − (ln 5)/18 = 0.5772...

*Concentrated portfolio.* X1/10 + 9X2/10 ≤ 3 and X1, X2 ≥ 1 give X1 ≤ 21 and X2 ≤ 29/9. As
f(11/2) = 21 and f(29/9) = 29/9, this means Y1 ≤ 11/2 and Y2 ≤ 29/9. Hence the probability is at most
(1 − 2/11)(1 − 9/29) = (9/11)(20/29) = 180/319 = 0.5642...

*Comparison.* 2/3 − 180/319 = 98/957 > 0.1024, and (ln 5)/18 < 1.61/18 < 0.0895. So the even portfolio
is at most 3 with the larger probability. QED

(The Lean proof does not use the logarithm: it bounds the integral from below by twelve rectangles
with corners at u = 13, 14, 15, 16, 18, 20, 23, 26, 30, 35, 42, 50, 60 sixtieths, whose total area
0.5645... already exceeds 180/319.)

## Why this happens
With a steep second piece, X behaves at moderate levels like a loss with an atom far out. The
concentrated portfolio then needs only that each loss is below its own threshold (X1 ≤ 21,
X2 ≤ 29/9), and the steep piece makes P(X1 ≤ 21) little more than P(X1 ≤ 5).
