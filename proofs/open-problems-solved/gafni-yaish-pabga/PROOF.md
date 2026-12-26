# Proof

Let F_{N,k}(v) = Σ_{i<k} C(N,i) v^{N−i}(1−v)^i. This is the chance that fewer than k of N independent uniform values are above v.

**1. The polynomials are these chances.** F_{n,k}(v) = v^{n+1−k} P_{n,k}(v) for 1 ≤ k ≤ n. By induction on k: the left side grows by C(n,k) v^{n−k}(1−v)^k. On the right the coefficients of step k+1 and step k combine by Pascal's rule to C(n,i) C(n−i, n−k) = C(n,k) C(k,i), and the binomial theorem gives the same term.
Hence, for 0 < v ≤ 1, s(v) = ((n−k)/n) · F_{n,k}(v)/F_{n−1,k}(v).

**2. The quotient is at least 1.** Look at whether the n-th value is below or above v:
F_{n,k}(v) = v F_{n−1,k}(v) + (1−v) F_{n−1,k−1}(v) ≥ v F_{n−1,k}(v).
Divide by v^{n+1−k}: P_{n,k}(v) ≥ P_{n−1,k}(v), and P_{n−1,k}(v) > 0. So s(v) ≥ ((n−k)/n) v.

**3. Equilibrium.** F'_{N,k}(w) = k C(N,k) w^{N−k}(1−w)^{k−1} (a sum that telescopes). Put G = ((n−k)/n) F_{n,k}, so s·F_{n−1,k} = G. As ((n−k)/n) C(n,k) = C(n−1,k), G'(w) = w F'_{n−1,k}(w). A bidder with value v who bids s(w) earns v F_{n−1,k}(w) − G(w), with derivative (v−w) F'_{n−1,k}(w): best at w = v. From this s is strictly increasing with s(0) = 0 and s(v) < v for v > 0. For any bid b let 1−w be the share of values that bid more than b. All values below w bid at most b, so b F_{n−1,k}(w) ≥ G(w) by continuity, and the bidder earns at most v F_{n−1,k}(w) − G(w), also when every tie is won. In equilibrium ties have chance zero, so the rule for ties does not matter.

**4. The share.** By 2, the sum of the k highest bids is at least (n−k)/n times the sum of the k highest values, for every draw with positive values. Take the expectation of the quotient.

An exact check of 1 and 2 with fractions for n ≤ 25, all k < n and v = 0.1, …, 1 agrees.
