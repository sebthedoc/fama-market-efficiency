# Conjecture 1 of Christensen and others (2026) is false as printed for N >= 2, C >= N + 2

Status: Lean passes (Main.lean, theorem Uncertainty.conjecture1_false; axioms propext, Classical.choice, Quot.sound).

Statement. Let N >= 2 and C >= N + 2. There is a configuration P that is not in D, has TU(P) < TU^D_max, and
minimizes AU among all configurations with the same TU. So it is not true that only points in D minimize AU.

Proof.
1. For every configuration, TU - AU <= log N. This is the bound of their Theorem 1. (Column by column:
   p_ij <= N q_j, so -log q_j <= log N - log p_ij where p_ij > 0; multiply by p_ij / N and sum.)
2. If no class is used by two rows, then q_j = p_ij / N for the one row i that uses class j, and TU - AU = log N.
   By 1, such a configuration minimizes AU at its own TU.
3. Take P: row 1 = (1/16, 15/16) on classes 1, 2; row 2 = (1/16, 15/16) on classes 3, 4; the other N - 2 rows
   certain, each on a class of its own. This needs N + 2 classes. P has four entries strictly between 0 and 1,
   so P is not in D. By 2 it minimizes AU, and TU(P) = log N + 2 h(1/16) / N, h the binary entropy.
4. Take Q in D: row 1 = (1/2, 1/2) on classes 1, 2; the other rows certain, each on a class of its own.
   TU(Q) = log N + (log 2) / N. Since 2 h(1/16) < log 2 (about 0.468 < 0.693), TU(P) < TU(Q) <= TU^D_max. QED

What this does not settle.
- The value form: that the smallest AU at a given TU < TU^D_max is reached by some point of D, so that the
  boundary is the lower envelope of the image of D. The paper draws this consequence and uses it. For
  C >= N + 1 and log N <= TU <= TU^D_max the value form holds, by 1 and 2 with one mixed row (this remark is on
  paper only). Below log N it stays open here.
- C <= N + 1 with C >= 3: our example does not fit there; the conjecture stays open here. C = 2 is proved in
  the paper.

A numerical search that compares only the smallest AU inside and outside D cannot see this, since the two are equal.
