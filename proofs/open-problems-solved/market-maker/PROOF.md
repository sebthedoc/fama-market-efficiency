# Proof: a market maker whose potential no monotone transformation makes concave

There are n ≥ 2 assets; the reserves are q in R^n. Let B(q) be the sum of the reserves and A(q) = B(q) + q_1. The potential is

φ(q) = min( A(q), B(q)^3 ).

**It is as asked.** A and B rise with every reserve and x³ is increasing, so φ is increasing. It is continuous. The set {φ ≥ c} is the intersection of the half-spaces {A ≥ c} and {B ≥ c^(1/3)}, so φ is quasiconcave.

**No increasing potential ψ with the same trades is concave.** Same trades at all reserves means the same level sets, so ψ depends only on the value of φ. Look at two straight lines, with only assets 1 and 2 in use:
- P(u) = (−2 + u, 4 − u): here A = u and B = 2, so φ = u for u ≤ 8.
- Q(t) = (10, t − 10): here A = 10 + t and B = t, so φ = t³ for |t| ≤ 2.

So ψ(P(t³)) = ψ(Q(t)) for |t| ≤ 1. Suppose ψ is concave, and let m = ψ(Q(1)) − ψ(Q(0)) > 0 and N = ψ(P(0)) − ψ(P(−1)) > 0. For 0 < t ≤ 1:
- concavity along Q gives ψ(Q(0)) − ψ(Q(−t)) ≥ t m;
- concavity along P gives ψ(P(0)) − ψ(P(−t³)) ≤ t³ N.

The left sides are the same number, so m ≤ t² N for every t in (0,1]. As t goes to 0 this contradicts m > 0. ∎

Every strictly increasing transformation g∘φ is such a ψ, so none is concave. With one asset there is no such example: every increasing continuous function of one variable is made linear by its inverse.

**What it says about the market.** Along Q the price-keeping curves of the market crowd together near level 0 relative to P. A concave potential would need a slope that is infinite on one line and finite on the other.
