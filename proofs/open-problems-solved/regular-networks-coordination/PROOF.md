# Exact optimality of regular graphs fails

State: Lean passes, 26 December 2026 (`Main.lean`: `irregular_beats_all_4regular`, `not_regular_always_optimal`, `allOnes_unique_max`). Statement check open.

**Theorem.** Let N = 9 and |E| = 18, so K = 4. There are θ < 1/2 and β > 0 and a connected irregular graph H with 9 vertices and 18 edges such that μ_H(1 | β) > μ_R(1 | β) for every 4-regular graph R on 9 vertices.
H: the complete bipartite graph K_{4,5} with the edges {0,4} and {1,5} removed (sides {0,1,2,3} and {4,...,8}); degrees 4,4,5,5 and 3,3,4,4,4.

## Proof
1. *Reduction.* Let T be the set of agents playing 0. Then Φ(1) − Φ(a) = cut(T)/2 + (1/2 − θ) vol(T), where cut(T) is the number of edges between T and the rest and vol(T) the sum of degrees in T. So
 1/μ_G(1 | β) = Z_G(β, θ) := Σ_T exp(−β [cut_G(T)/2 + (1/2 − θ) vol_G(T)]), T over all 512 subsets.
 The claim is Z_H < Z_R.
2. *Moments of the cut.* Put σ_i = ±1 and X = Σ_{ij∈E} σ_iσ_j, so cut = (|E| − X)/2. Over all σ the mean of X is 0, of X² is |E|, of X³ is 6 t(G), with t(G) the number of triangles (a product of three edges has mean 1 only if they form a triangle). Hence Σ_T cut^m for m = 0, 1, 2 depends only on N and |E|, and Σ_T cut³ = 2^N (|E|³ + 3|E|² − 6 t(G))/8.
3. *At θ = 1/2.* For x ≥ 0, |e^{−x} − (1 − x + x²/2 − x³/6)| ≤ x⁴/24. With x = β cut/2 ≤ 9β,
 Z_R(β, 1/2) − Z_H(β, 1/2) ≥ 8 β³ (t(R) − t(H)) − 2 · 512 · (9β)⁴/24.
4. *Triangles.* t(H) = 0, as H is bipartite. Every 4-regular graph R on 9 vertices has a triangle. Otherwise take an edge uv: N(u) and N(v) are disjoint, independent, of size 4, and one vertex w is left. The 16 edge ends at N(u) go to N(v) or w, the 16 at N(v) go to N(u) or w, so w has equally many neighbours in both, that is 2 and 2. Let a ∈ N(u) be a neighbour of w. Then a has 3 neighbours in N(v), and none of them is a neighbour of w; but only 2 vertices of N(v) are not neighbours of w. Contradiction.
5. *Choice.* β = 10⁻⁵: 8β³ = 8·10⁻¹⁵ and the error is 279936 β⁴ < 2.8·10⁻¹⁵, so Z_R − Z_H > 5·10⁻¹⁵ at θ = 1/2. Let θ = 1/2 − η with η = 10⁻¹⁵. As vol ≤ 36, each of the 512 terms changes by at most 36βη, so each Z by at most 18432 · 10⁻²⁰ < 2·10⁻¹⁶. Hence Z_H < Z_R. ∎

Connectedness of R is not used. By exchanging the two actions the same holds for θ slightly above 1/2 and a⋆ = 0.

## Exact computation (not needed for the proof)
`exact_check.py`: all 16 connected 4-regular graphs on 9 vertices (triangles from 2 to 10). With exact fractions H-type graphs win at moderate values too: θ = 12/25, β ≈ 0.5: 0.01904263 against at most 0.01902478; θ = 9/20, β ≈ 0.5: 0.02451720 against 0.02450994. For large β, and for θ = 2/5 at all tested β, regular graphs win.

## Reading
For θ near 1/2 degrees hardly matter and short cycles do: each triangle helps a mixed pattern to survive. When every regular graph must contain triangles and an irregular one need not, regularity loses at moderate or small β.

## An earlier printed theorem says the opposite
Zhang and Vasconcelos, On the role of network structure in learning to coordinate with bounded rationality, IEEE CDC 2024, arXiv 2403.15683v1, Theorem 3 (PDF p. 6): for a regular graph G_R and an irregular graph G_I "with the same number of vertices and edges" and the same β, "μ_R(a⋆ | β) > μ_I(a⋆ | β)". Read in the PDF, 26 December 2026.

*Same model.* Its potential (7) is ½ aᵀAa − (θ/N) aᵀA1, so its θ is N times the θ used here; the constant term does not change μ. Its condition for a⋆ = 1 (Theorem 1) is θ < N/2. Our values θ = 12/25 or 1/2 − 10⁻¹⁵ are 108/25 or 9/2 − 9·10⁻¹⁵ there, both below 9/2. H is connected and 2|E|/N = 4 ≥ 2, as its Lemma 3 asks. So the example contradicts Theorem 3 as printed.

*Where the proof stops.* Lemmas 2 and 3 (equal sum of the potential, smaller sum of squares on the regular graph) are not touched by the example. The step from (65) to (66) says: if two vectors have the same sum and x has the smaller sum of squared deviations, then Σ e^{βx_i} ≤ Σ e^{βy_i}. This is not so. Take x = (2, −1, −1), y = (1.8, 0, −1.8), β = 1: both sum to 0, the sums of squares are 6 and 6.48, and the sums of exponentials are 8.125 and 7.215. Majorization needs all partial sums of the ordered values, not only the variance. In our example the third moment decides, and it counts triangles.

*What the 2026 paper says.* It calls the 2024 results preliminary versions, proves optimality for small β (Theorem 6), and leaves all β open (Remark 5). It does not say that Theorem 3 of 2024 is withdrawn. Theorem 6 is not contradicted: there β is small for a given θ, and here θ is chosen near 1/2 for a given β.

## Older theory at θ = 1/2
Kahl and Luttrell (arXiv 2410.01120v2), Definition 1.2: H is Tutte-maximum in its class if T(H) − T(G) = (x + y − xy)P(x, y) with P having no negative coefficient, for every G with as many vertices and edges. The zero-field model lies on (x − 1)(y − 1) = 2, where x + y − xy = −1. So a Tutte-maximum graph has the least Z at θ = 1/2, for every β. They find such graphs for |E| = N, N + 1, N + 2 only, and conjecture regular complete multipartite graphs in some other classes. The class with 9 vertices and 18 edges is in neither list, so the comparison above does not follow from their results. The link should be credited.
