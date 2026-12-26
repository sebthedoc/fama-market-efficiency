# Çetin and Waelbroeck, condition (7.33) of 2023, (5.31) of the preprint: a counterexample with one insider

Checked in Lean: Main.lean, theorems `single_insider_equilibrium` and `condition_7_33_not_necessary`.

**Claim.** For every c > 1 there is a liquidation value V, symmetric, integrable, unbounded, with lim d/dx E[V | V > x] = c, for which the model with ONE insider (N = 1 < c) has a Glosten equilibrium. So N > Psi_x^+(infinity) is not necessary for existence.

**What happens instead.** With N = 1 the marginal cost of trading F grows like exp(k x), not like a power. The authors derive (7.32) under the assumption that lim F(a x)/F(a) exists as a finite function; for exponential F it does not.

**Construction (sigma = 1).** t = 1 - 1/c, lam^2 = -ln(1-t)/(t(1-t)), k = t lam. X has density (lam/2) exp(-lam|x|), Z standard normal, V = F(X), F odd and increasing with, for x > 0,

  F(x) = E[h(x+Z)], h(y) = E[F(X) | X+Z >= y] for y > 0, h odd. (*)

For given law of X this is linear in F: F = T F with a positive kernel on (0, infinity):
  k1(x,y) = q(x-y) - q(x+y), k2(y,s) = e^{-lam s}(Q(y-s) - Q(y+s)), D(y) = int_0^inf e^{-lam s}(Q(y-s)+Q(y+s)) ds,
  T f(x) = int_0^inf k1(x,y) [int_0^inf k2(y,s) f(s) ds / D(y)] dy.

**Bounds.** With M(th) = lam/(lam-th) exp(th^2 - lam th) and constants C: for 0 <= th < lam and x > 0, T e^{th.}(x) <= M(th) e^{th x} + C; T e^{k.}(x) >= e^{kx} - C; T1(x) <= 1 - Q(x). (Chernoff's bound for Q with r = 2 lam, and D(y) >= e^{-lam y}/(2 lam).) M(k) = 1 by the choice of lam, and rho = M(k/2) < 1.

**Subsolution** l = max(e^{kx} - M e^{kx/2}, 0), M large. **Supersolution** u = e^{kx} + M1 e^{kx/2} + M2, M2 large. l <= u, so T^n l increases to a solution F with l <= F <= u. T keeps "odd and nondecreasing" (Q is log-concave).

**Tail.** F(x) = e^{kx} + O(e^{kx/2}), F'(x) = k e^{kx} + O(e^{kx/2}), P(V > F(x)) = e^{-lam x}/2, so Psi+(F(x)) = lam e^{lam x} int_x^inf F e^{-lam s} ds and its derivative in v = F(x) is lam (Psi+ - F)/F' -> lam/(lam-k) = 1/(1-t) = c. P(V > v) ~ v^{-lam/k}/2, tail index alpha = 1/t = c/(c-1).

**The insider's best order.** h is nondecreasing, so x -> E int_0^x h(Z+u) du is convex with slope E h(Z+x) = F(x); the order with F(x) = v is therefore a maximum of v x - E int_0^x h(Z+u) du over all x.

**Any sigma.** X is multiplied by sigma, h(y) becomes h(y/sigma), the law of V stays.
