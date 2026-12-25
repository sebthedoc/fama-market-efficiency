# What has to be bounded, written from the text

Written before the program, from the book only: Remark `vt:st:17` and Section "Interval certificates at the
benchmark calibration" (constants), Assumption `vt:st:4`, Certificate 8.25 (`vt:st:25`), and
Appendix `rq:ch` (Lemmas `rq:lem:P`, `rq:lem:law`, `rq:lem:prob`, Propositions `rq:prop:G`, `rq:prop:tangent`,
Theorem `rq:thm:criterion`). The numerical routines of the old program were not read.

**Constants.** a = 3/10, Sigma = sigma = 1, k = 1/20, f = 1/5, tau = 1/10, T = 7.50667866457336 (printed decimal;
the program takes the interval of radius 5e-15 around it, so every number that rounds to it is covered).
theta = kT + f.

**For each v in [9/50, 11/50]:** l = sqrt(1-2av), d = 1/v - a, I0 = l/(2d), s2 = tau^2 + v - l^2/(2d),
B = l - l^2/(2Tv) - theta, G_L = 1 - l/(2aTv^2), c+ = 1/G_L, alpha0 = -l/(a G_L), K = d/(2 l^2),
c-(alpha) = -(d/l)(alpha-alpha0), beta^2 = c+^2/(2a) + K(alpha-alpha0)^2, rho = 2 kappa + alpha/s2.

**Coordinates** u = (L - l, I - I0); the recommended strategy is u = 0.
P11 = (1-L^2)/(2a), P12 = (P11-LI)/(a+d), P22 = (2 P12-I^2)/(2d); A = {P positive definite}; g = (L,I).

    Gamma(u) = L - g'P^{-1}g/(2T) - theta          (= G + B, so Gamma(0) = B)
    n = c+ u1/(2a) + c- u2,   y = -(l/a) u1 - 2 l u2      (n = beta C,  y = V - s2)
    p(u) = P( 2 beta x y'/s2 + alpha y'^2/s2^2 > rho ),  (x,y') centred Gaussian, variances 1, s2+y, covariance n/beta
    D(u) = Gamma(u) - z p(u),    z = B/p(0),

with (alpha,kappa) the solution of the saddle system `rq:eq:saddle`.

**Claim.** For every v in [9/50, 11/50]: the saddle system has a solution with rho > 0, and D(u) < 0 for every
u != 0 with (l+u1, I0+u2) in A. (Then Theorem `rq:thm:criterion` gives the certificate: no other member of the
class has a nonnegative net gain.) Also Assumption `vt:st:4`: B > 0, l/v < T, G_L < 0.

# The formulation used here (own derivation)

1. **Two variables, closed derivatives.** (Revised once: the first version of the program used other variables, in
   which the bounds were correct but far too wide.) Put w = beta^2 (s2+y) - n^2, nu = 2n + alpha (s2+y)/s2, and let xi > 0 solve
   w xi^2 + nu xi = 1. With X = rho s2 xi/2 and Y = rho s2/(2 w xi), S = (X+Y)/2 and k_n = e^S K_n(S), p = phi(X,Y) where

       phi          = (e^{-X}/Pi) int_R exp(-X r^2) / ((1+r^2) sqrt(1+(X/Y)(1+r^2))) dr
       phi_X        = - e^{-X} sqrt(Y/X) (k0+k1) / (2 Pi),      phi_Y = e^{-X} sqrt(X/Y) (k1-k0) / (2 Pi),

   and the second derivatives follow from K0' = -K1, K1' = -K0 - K1/S (listed in the program).
   Derivation: in the eigenbasis the event is q1 N1^2 - q2 N2^2 > rho with X = rho/(2 q1), Y = rho/(2 q2). The
   derivative in q1 or q2 is a flux through the hyperbola q1 N1^2 - q2 N2^2 = rho; with x1 = sqrt(rho) cosh s,
   x2 = sqrt(rho) sinh s it is an integral of exp(-S cosh 2s) and cosh(2s) exp(-S cosh 2s), i.e. K0(S), K1(S).
   The integral is needed only for phi at single points; everything else is Bessel functions and algebra.
2. **Calibration = zero gradient.** With u1, u2 as in the proof of `rq:prop:tangent`, the I-component of the
   gradient of z p at u = 0 is -2 l z (beta' u1 + u2), so it vanishes iff the second saddle equation holds; given
   that, the L-component equals G_L iff z(beta u1 + alpha u2) = 1, the first saddle equation (G_L != 0). So
   (alpha,kappa) is found as the zero of the gradient of D at u = 0, by an interval Newton step, for all v of a piece at once.
3. **Concavity instead of cells for the profit.** P is concave in g in the matrix order and g'P^{-1}g is jointly convex and decreasing
   in P, so A is convex and Gamma is concave on it. Hence on A the tangent plane of Gamma at any point of A is an upper bound.
4. **Outer region.** If Gamma < 0 on the part of the boundary of a rectangle W (containing 0) that lies in A, then
   Gamma < 0 on all of A outside W: otherwise concavity on the segment to 0, where Gamma = B > 0, is violated.
   There D = Gamma - z p < 0. This replaces Lemma `rq:lem:range`.
5. **Inside W.** On a square around 0 the Hessian of D is negative definite; value and gradient vanish at 0, so
   D < 0 there except at 0. Every other cell N of W satisfies on N cap A either (i) tangent plane of Gamma < 0, or
   (ii) D(c) + (grad Gamma(c) - z grad p(N)).(u-c) < 0, c the centre of N (the segment from c lies in A by convexity).
6. **Dependence on v.** Cells are fixed in the moving coordinates u, and D(c) is enclosed over a v-piece by the mean
   value theorem in v, with alpha'(v), kappa'(v) from the implicit function theorem.
