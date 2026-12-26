# Proof: the forward value at infinity can be infinite

**Setting (Tsuzuki, Section 2).** dY = s(Y) dB on (0, inf), s positive and locally Hölder of order 1/2, absorbed at 0. v(T,y) = E_y[Y_T] is increasing in y (Tsuzuki, after (2.4)). Y is a strict local martingale exactly when the integral of y/s(y)^2 over (1, inf) is finite (Carr, Cherny and Urusov, and others).

**The volatility.** Let N_k = 2^(4^k), k = 0, 1, 2, ... Let t_k be the continuous function that is 1 on [N_k, 2N_k], 0 outside [N_k/2, 5N_k/2] and linear between: t_k(y) = max(0, min(1, 2 - 2|y/N_k - 3/2|)). Put

  w(y) = 1/y^2 + sum over k of 2^(-k) t_k(y)/N_k,  s(y)^2 = y/w(y).

**It is allowed.** The sum has terms at most 2^(-k) and Lipschitz constants at most 2^(1-k), so w is positive and Lipschitz on every [a,b] with a > 0, and so is s. Since y/s^2 = w, its integral over (1, inf) is at most 1 + sum 3 * 2^(-k) = 7. So Y is a strict local martingale.

**Waiting on a band.** Write N = N_k. On [N, 2N] we have w >= 2^(-k)/N, so s^2 <= 2 * 2^k * N^2. Let p(y) = ((y - N)(2N - y))^3 on the band and 0 outside. It is twice continuously differentiable. With u = (y - N)(2N - y) and (3N - 2y)^2 = N^2 - 4u,

  p'' + 38 p/N^2 = u (6N^4 - 30 u N^2 + 38 u^2)/N^2 >= 0,

because the bracket has discriminant 900 - 912 < 0. So s^2 p''/2 >= -c p with c = 19 * 2 * 2^k = 38 * 2^k. By Itô's formula m(t) = E p(Y_t) has m' >= -c m, so m(T) >= exp(-cT) p(3N/2) from the start 3N/2. The largest value of p is p(3N/2), and Y_T >= N where p(Y_T) > 0. Hence

  E[Y_T] >= N_k exp(-38 * 2^k T) = exp(4^k log 2 - 38 * 2^k T), which goes to infinity with k, for every T > 0.

As v(T, .) is increasing, its limit at infinity is infinite at every T > 0. **Answer: no, it is not always finite.**

**In words.** The slow bands are so few in logarithms that the price still comes down from infinity. But a price that starts on the k-th band waits there until T with a chance of about exp(-C 2^k T), and the price there is 2^(4^k). The rare wait outweighs its rarity.

## The same example in the words of Champagnat and Villemonais (on paper only)

1. Remark 1 of their paper of 2018 (are all strict local martingale diffusions strict in the strong sense?): no. The example is not, at any time t.
2. Their open problem on uniform convergence. Change s only on (0, 1/2) so that s(y)^2 = y there up to a continuous join; the estimate above uses s on the bands only and N_k >= 2, so it stands. Now the integral of y/s^2 over (0,1) is finite too. Let X be the diffusion joined to Z = Y by X = 1/Z after change of measure (their Section 3.2). X is on natural scale, reaches 0 in finite time, and comes down from infinity, by their Proposition on the two integrals. Their Corollary 3.4 gives P_x(t < absorption)/x = E_(1/x)[Z_t], which is unbounded as x goes to 0, for every t. So their Condition (B) fails for every t1 and A, and by their Theorem 4.1 the convergence to the quasi-stationary distribution is not uniform over starting laws.
3. This contradicts Theorem 1.1, (i) to (iii), of He and Zhang, arXiv 2208.08911v4, in the case of an exit boundary at 0. The step that does not follow is (3.8): the estimate (3.1) is in the norm of L1(beta) and is used, for the function g/eta_1, which is not bounded near 0, uniformly over all starting laws, also point masses. A direct proof in their own setting, change of variable included, is in `HE_ZHANG_CHECK.md`.
