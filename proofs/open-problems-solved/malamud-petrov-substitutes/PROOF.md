# Malamud and Petrov: A < 0 always

Source: S. Malamud and E. Petrov, Portfolio Delegation and Market Efficiency, working paper of 5 February 2014. The same result is checked in `Main.lean`.

## Setting (as printed)
Payoff theta_H = th, theta_L = -th. Contract u(R) = b + aR + d(R-c)^+, a, d > 0, c > 1, leverage limit
kappa >= 2(c-1)/(theta_H - theta_L) (Assumption 2.1). Noise uniform on [-kappa, kappa], signals
theta + s with s ~ N(0, sigma_K^2), sigma_U > sigma_I (Assumption 2.3). alpha = 2a/d, beta = (c-1)/kappa,
so 0 < beta <= th. pi*(p) is eq. (48); X_K(p) = sigma_K^2/(4 th) * logit pi*(p) (eq. (13)).
Gain Delta (eq. (19)), and

    A = 1/2 sum_{i=H,L} int Delta(theta_i,p) [eta_I(X_I - theta_i) - k eta_U(k X_I - theta_i)] X_I'(p) dp,
    k = sigma_U^2 / sigma_I^2,   k X_I = X_U.

**Limits.** The print integrates from theta_H to theta_L. That is a typo: with that orientation B, which the
paper states is positive, would be negative, and the price densities would be negative. The integral
runs from theta_L to theta_H.

## Proof
1. pi* is continuous and strictly increasing from 0 to 1 on [-th, th] (each of the three branches of
   (48) is increasing and they match at p = -th+beta and th-beta). So L = logit pi*(p) is an increasing
   change of variable from (-th, th) onto the real line, and L = 4 th X_I/sigma_I^2 = 4 th X_U/sigma_U^2.
2. Put r_K = 2 th / sigma_K. In state H the signal X ~ N(th, sigma_K^2) gives 4 th X/sigma_K^2 ~
   N(r_K^2, 4 r_K^2). Let F_K be its distribution function. Then Phi((X_K(p) - th)/sigma_K) = F_K(L), and
   eta_K(X_K - th) X_K'(p) dp = dF_K(L). r_I > r_U.
3. Eq. (19) can be written Delta(theta, p) = w(theta - p) [Phi((X_U-theta)/sigma_U) - Phi((X_I-theta)/sigma_I)]
   with w(t) = d kappa (alpha t + sign(t)(|t| - beta)^+), an odd and strictly increasing function.
4. State H. With W(L) = w(th - p(L)) and D = F_U - F_I,

       A_H = int W D (dF_I - dF_U) = - int W D D' dL = -1/2 int W d(D^2) = 1/2 int D^2 dW.

   The boundary term vanishes because W is bounded and D -> 0 at both ends. W is continuous and strictly
   **decreasing** (a higher L means a higher price, so a smaller mispricing th - p). D vanishes at one
   point only (L = -r_I r_U). Hence **A_H < 0**.
5. State L. The distribution functions G_K are those of N(-r_K^2, 4 r_K^2), E = G_U - G_I, and
   Delta(-th, p) = -V(L) E(L) with V(L) = w(th + p(L)) increasing. Then
   A_L = int (-V E)(-E') dL = -1/2 int E^2 dV < 0.
6. A = (A_H + A_L)/2 < 0. **QED**

In words: everybody's gain from being informed is (size of the mispricing) times (how much more often an
informed manager is on the right side). Making more traders informed moves prices toward the true value,
and the identity above shows that this always lowers the average gain.

## What follows
The hypothesis "A < 0" of Theorem 2.2 and Propositions 3.1 and 3.2 always holds: with fixed contracts the
equilibrium mass of informed managers is unique. Proposition 3.3 (small sigma_I or theta) is a special case.
Scope: this is the A of eq. (20), one common contract. Later objects in the paper with investor-specific
contracts (the coordinating-investor problem) were not treated.

The argument uses only: uniform noise, Gaussian signals with sigma_U != sigma_I, pi* increasing from 0
to 1, and w nondecreasing. It does not need c > 1 or a > 0 for the weak inequality.
