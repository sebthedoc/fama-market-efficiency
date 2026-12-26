# Rahi and Zigrand (2018): for which parameters does an equilibrium exist?

Notation of the paper, class E: N types, correlation rho in (-1/(N-1), 1), R the correlation matrix, alpha_i in (0,1) from (14), a_i = sqrt(alpha_i), costs ascending so that a_1 >= ... >= a_N. D(l) = l'Rl, b_i(l) = (Rl)_i, V_i = b_i^2/D.

**Theorem 1.** A (stable) equilibrium exists if and only if some mixture l in [0,1]^N, l not 0, has l'Rl <= (sum a_i l_i)^2.

**Theorem 2.** Equivalently: for some n in {1,...,N}, with S_n = a_1 + ... + a_n,
  (i) rho S_n <= a_n (1 + (n-1) rho), and
  (ii) rho S_n^2 <= (1 + (n-1) rho) (alpha_1 + ... + alpha_n - (1 - rho)).
If rho <= 0 then (i) always holds and n = N decides. If rho > 0 the largest n with (i) decides.

**Proof of 1, necessity.** Let l be an equilibrium. l is not 0, since at 0 the price says nothing and A4 makes everyone buy. If l_i > 0 then V_i <= alpha_i, so b_i <= a_i sqrt(D). Multiply by l_i and add: D <= sqrt(D) sum a_i l_i. Stability is not used.

**Sufficiency.** Let g(l) = sum a_i l_i - sqrt(D(l)) on the cube [0,1]^N. Take a maximiser that is not 0: if the maximum is positive any maximiser will do; if it is 0, the mixture of the hypothesis is one. A step t along coordinate i changes D by 2t b_i + t^2. Hence b_i >= a_i sqrt(D) where l_i < 1 and b_i <= a_i sqrt(D) where l_i > 0. Also b_i > 0 for every i: by the first inequality if l_i < 1, and if l_i = 1 because b_i = 1 - rho + rho sum l_j > 0 for rho > -1/(N-1). Squaring gives V_i >= alpha_i where l_i < 1 and V_i <= alpha_i where l_i > 0: the equilibrium conditions of Lemma 6.4. Where V_i = alpha_i, dV_i/dl_i = 2 b_i (D - b_i^2)/D^2 >= 0: stable.

**Proof of 2.** Put C = (1-rho)(1+(n-1)rho) > 0 and mu_i = a_i(1+(n-1)rho) - rho S_n for i <= n, mu_i = 0 for i > n. Then (R mu)_i = C a_i for i <= n and rho(1-rho)S_n for i > n, and T = sum a_i mu_i = (1+(n-1)rho) sum_{i<=n} alpha_i - rho S_n^2, mu'R mu = C T. (ii) says T >= C.
If (i) and (ii) hold, mu >= 0 and C T <= T^2, so mu, scaled into the cube, passes the test.
Conversely let l pass the test and n be the largest index with (i) (n = 1 has it). For i > n, a_i(1+(n-1)rho) <= rho S_n, since (i) fails at n+1 and a descends. So R mu >= C a in every coordinate, and C sum a_i l_i <= l'R mu <= sqrt(D(l) C T). With D(l) <= (sum a_i l_i)^2 this gives C <= T.

**What the maximum means.** Equilibrium with common correlation is the maximum of one concave function over the cube.

**On paper only: other symmetric economies.** Necessity uses nothing about R beyond positive definiteness. Sufficiency uses the common correlation once, to get b_i > 0 at l_i = 1. So Theorem 1 holds for every positive definite correlation matrix in which the negative entries of each row add up to more than -1, in particular for all matrices without negative entries.
