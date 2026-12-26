# Stationarity of eq. (18) in Sancetta (2018): proof on paper

Status: written 26 December 2026; independent reading: yes (READING.md, 4fc047f94), its two notes on wording are worked in here. Not in Lean.

Notation: a = a_0 > 0, c = c_0 > 0, b(x) = exp g_0(x) > 0, and
lambda(t) = u(t) b(X(t)), u(t) = c + int_{s<t} e^{-a(t-s)} dN(s).
Between events u' = a(c - u); at an event u goes up by 1. So u >= c always.

The printed sentence does not say how X moves. Theorem 1 treats the process of Section 5.3.1 (X changes only at events).
Theorem 2 treats a covariate driven from outside in calendar time.

## Theorem 1 (X changes only at the events, as in Section 5.3.1)

Let X(t) = X_i for t in (T_i, T_{i+1}], where (X_i), i in Z, is stationary and ergodic and moves by itself: given the past of N,
the i-th waiting time is governed only by lambda, that is, the E_{i+1} below are iid Exp(1) and independent of the whole sequence (X_i).
(The autoregression in the paper is of this kind.) Put b_i = b(X_i) and suppose m := E[1/b_0] < infinity.
Here E is the law of the covariate sequence, that is, the stationary law of the autoregression.

(i) If a m > 1, there is a stationary version of (N, X, u) on the whole line, with finite positive event rate, and it is unique in law.
From every starting value u(0) >= c the chain u_i = u(T_i+) approaches the stationary one: the difference goes to 0 almost surely,
when both are driven by the same (X_i, E_i).
(ii) If a m < 1, then u_i goes to infinity almost surely from every starting value, and no stationary version exists.
(iii) By Jensen m >= 1/E[b_0]. So a > E[b_0] gives a m > 1, and the printed condition is sufficient.
It is not necessary when b_0 is not constant: every a with 1/m < a <= E[b_0] also gives a stationary version.

The case a m = 1 is not treated.

### Proof

Random time change. Let E_{i+1} be the integral of lambda over (T_i, T_{i+1}]. These are iid Exp(1).
Use the integrated intensity H as the clock inside one interval. As dH = u b_i dt,

    du/dH = -(a/b_i)(1 - c/u).                                   (1)

Let phi(u, E, b) be the solution of (1) at H = E from u, plus 1. Then u_{i+1} = phi(u_i, E_{i+1}, b_i), and u_i is a function of
(X_j)_{j<i} and (E_j)_{j<=i}. Three facts follow from (1).

(A) phi is continuous and strictly increasing in u (solutions of a scalar equation do not cross).
(B) If u' > u >= c, then d(u' - u)/dH = (a c/b)(1/u' - 1/u) < 0. So 0 < phi(u') - phi(u) < u' - u for E > 0.
(C) phi(u, E, b) >= u + 1 - aE/b. And for K > c with theta = 1 - c/K: phi(u, E, b) <= max(K + 1, u + 1 - theta a E/b).
For the last one: if the solution is below K at H = E, the first term holds; otherwise it stayed at or above K, as it is nonincreasing,
and fell at a rate of at least theta a/b.

(i) Choose K so large that theta a m > 1. Let xi_i = 1 - theta a E_{i+1}/b_i. This sequence is stationary and ergodic
(an iid sequence joined independently to an ergodic one) with mean 1 - theta a m < 0.
Start at time -n from c and let u_0^{(n)} be the value at index 0. As phi(c, E, b) = 1 + c > c, (A) shows that u_0^{(n)} is nondecreasing in n.
Iterating (C),

    u_0^{(n)} <= K + 1 + sup_{k>=0} (xi_{-k} + ... + xi_{-1}),

with the empty sum 0. By the ergodic theorem the sums go to -infinity, so the supremum is finite almost surely. So the limit
u_0* is finite. Do the same at every index. By continuity u*_{i+1} = phi(u*_i, E_{i+1}, b_i), and (u*_i, X_i, E_i) is stationary and ergodic,
being a shift-covariant function of an ergodic input.

The waiting time tau_{i+1} satisfies c b_i tau_{i+1} <= E_{i+1}, so 0 < E[tau] <= m/c < infinity. The sum of tau over i > 0 and over i < 0 is
infinite, so events do not accumulate. The standard inversion between a stationary sequence of intervals with marks and a stationary marked
point process (Palm inversion; for example Baccelli and Bremaud, Elements of Queueing Theory, ch. 1) gives a stationary version on the line
with event rate 1/E[tau]. Its intensity is u(t) b(X(t)) by construction. It remains to see that u(t) is the sum over the past: for
t > T_{-n}, u(t) - c minus the sum of e^{-a(t-s)} over the events s in (T_{-n}, t) equals e^{-a(t-T_{-n})}(u(T_{-n}+) - c), where the value just after
T_{-n} already contains the jump at T_{-n}. Under the law seen from an event the values u(T_{-n}+) all have the same distribution, hence are tight,
and T_{-n} -> -infinity, so the right side goes to 0 in probability; as the sum is monotone in n, the identity holds almost surely there. Inversion
carries statements that hold almost surely over to the law in time.

Convergence and uniqueness. Let u_i start anywhere and use the same input as u*. By (A) the order is kept and by (B) |u_i - u*_i| is nonincreasing;
let its limit be L. Suppose L > 0 with positive probability. By (1) the fall of the difference in one step is at least
delta(M, L) E'/b_i with E' = min(E_{i+1}, some positive level depending on b_i, L and M) while u*_i <= M: both solutions stay in a bounded set
away from each other by L, and 1/u - 1/u' is bounded below there. By ergodicity u*_i <= M, b_i in a fixed compact set of (0, infinity) and
E_{i+1} >= 1 occur together at a positive share of the indices for M large, so the difference would fall by a fixed amount infinitely often,
which is impossible. So L = 0.
Any other stationary version has a two-sided input with the same law; on its own space its u differs from u* by a stationary sequence that is
nonincreasing in absolute value, hence constant, and by the above equal to 0. So the law is unique.

(ii) By (C), u_n >= u_0 + sum_{i<n} (1 - a E_{i+1}/b_i). The terms are ergodic with mean 1 - a m > 0, so u_n -> infinity.
A stationary version would give a stationary finite sequence u_i, which cannot go to infinity.

(iii) Jensen for the convex function 1/y, strict when b_0 is not constant. QED

## Theorem 2 (X driven from outside in calendar time)

Let (X(t)), t in R, be stationary and ergodic, not influenced by N, B(t) = b(X(t)) measurable with E[B(0)] < infinity.
If a > E[B(0)], then (18) has a stationary version with finite intensity, namely the limit of the processes started empty at -T.

Proof. Given X, start empty at -T. Build all these processes from one Poisson random measure on the plane by thinning; they grow with T,
because the intensity is increasing in the past. Given X, w_T(t) = E[u_T(t) - c | X] solves w' = (B - a) w + c B, w(-T) = 0 (stop at the n-th event: the stopped mean satisfies
the integral inequality w(t) <= int (B w + c B) ds, Gronwall bounds it uniformly in n because B is locally integrable, so there is no explosion, and
monotone convergence gives the equation itself). So

    w_T(0) = c int_{-T}^0 B(s) exp( int_s^0 (B(r) - a) dr ) ds.

By the ergodic theorem the exponent is at most -eps|s| for |s| large, with 0 < eps < a - E[B], and int_{-n-1}^{-n} B(s) ds = o(n).
So the integral over (-infinity, 0) is finite almost surely. The limit process has almost surely finite conditional mean intensity, integrable over bounded intervals given X (w is locally bounded), so it is locally finite,
satisfies (18) by monotone convergence, and is stationary, because the limit is a shift-covariant function of a stationary input. QED

## What is and is not answered

- For the process of Section 5.3.1 the printed condition is sufficient, with E the law of the autoregression, and the exact threshold (apart from
  equality) is a_0 = 1/E[1/b], the harmonic mean.
- E in the sentence is read as the law of the covariate, given beforehand. If E is read as the time average along the stationary process of
  Section 5.3.1, the condition speaks of a law that exists only if the claim holds; that reading is not treated.
- For a covariate driven from outside the condition is sufficient; the converse is not treated.
- A covariate whose moves depend on N in other ways is not covered.

Illustration: simulate.py, b in {1/2, 7/2} with equal probability: arithmetic mean 2, harmonic mean 7/8. In the runs u grows without limit for
a = 0.6 and 0.8 and stays bounded for a = 1, 1.5 and 2.5. Floating point; no part of the proof.
