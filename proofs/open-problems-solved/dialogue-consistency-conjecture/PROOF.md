# The conjecture of Di Tillio, Lehrer and Samet is false

## Counterexample
p^1_k = p^2_k = 2^{-k}, k = 1, 2, ...

Every selection is the sequence 2^{-k} itself. It is a positive monologue (their Theorem 1 with
Observation 2(ii), or directly): Omega = {omega, 1, 2, ...}, E = {1, 2, ...}, pi_k(omega) = {omega, k, k+1, ...},
mu(omega) = 1/2, mu(pi_k(omega)) = (1/2)/(1 - 2^{-k}). Then mu(Omega) = 1, mu(E | pi_k(omega)) = 2^{-k}
and the intersection {omega} has probability 1/2.

## The pair is not a positive dialogue with a common prior
Suppose it is one, at a state omega, with prior mu. Let w = mu(intersection of the pi^1_k(omega)) > 0.
Let C_k be the set of states with the same announcements as omega before stage k (C_1 = Omega),
and Q^i_k the set of states of C_k at which agent i announces 2^{-k} at stage k. Then
C_{k+1} = Q^1_k and Q^2_k intersected, Q^i_{k+1} is inside C_{k+1}, and w <= mu(Q^i_k).
Q^i_k is a union of cells of agent i with posterior 2^{-k}, so mu(E and Q^i_k) = 2^{-k} mu(Q^i_k).
Put d^i_k = mu(Q^i_k) - mu(Q^i_{k+1}), so that sum_k d^i_k <= 1.

1. A cell of agent i at stage k that meets C_{k+1} \ Q^i_{k+1} has its whole part in C_{k+1} outside
   Q^i_{k+1}, because that part is one cell of the next stage. So these cells lie in Q^i_k \ Q^i_{k+1}
   and cover C_{k+1} \ Q^i_{k+1}. Hence mu(E and C_{k+1} \ Q^i_{k+1}) <= 2^{-k} d^i_k.
2. Q^2_{k+1} \ C_{k+2} is inside C_{k+1} \ Q^1_{k+1}. The left side gives
   mu(E and Q^2_{k+1}) - mu(E and C_{k+2})
     = 2^{-(k+1)} mu(Q^2_{k+1}) - 2^{-(k+2)} mu(Q^2_{k+2}) - mu(E and C_{k+2} \ Q^2_{k+2})
     >= 2^{-(k+2)} w - mu(E and C_{k+2} \ Q^2_{k+2}).
3. With step 1 for both terms: 2^{-(k+2)} w <= 2^{-k} d^1_k + 2^{-(k+1)} d^2_{k+1},
   that is w <= 4 d^1_k + 2 d^2_{k+1}.
Summing over k = 1, ..., N gives N w <= 6 for every N. So w = 0, a contradiction. QED

## Remarks
The same pair has sum |p^1_k - p^2_k| = 0, so the criterion of their Theorem 3 also fails for internal
sequences that are not strictly internal.
