# Matching orders in the binary query model: a lower bound of order n log n

We close the gap between $\Omega(n \sqrt{\log n})$ and $O(n \log n)$ for **Problem 1** (*Dynamic-Price Matching*: find a fair matching over $(B, A)$ of maximum volume) in the **binary query model** of Garg & Sarswat (*AFT 2025*, LIPIcs 354:25), proving a matching **$\Omega(n \log n)$** lower bound.

## Why the prior bound had $\sqrt{\log n}$

Garg & Sarswat (Theorem 6, p. 25:8) reduced from *Element Distinctness* on $[n]$, which is a YES/NO decision problem with only 2 possible outputs. However, Problem 1 outputs a **matching** $M$, which can take $m!$ distinct values on $n = 2m$ unit-quantity orders.

## Proof (four steps, all in `Main.lean`)

1. **Adversarial family with unique max-volume matching (`unique_max_matching`).**
   Fix $m \ge 1$ and set $n = 2m$ unit-quantity orders:
   - Bids $b_i$ ($i \in \mathrm{Fin}\,m$) with fixed prices $\mathrm{price}(b_i) = i$.
   - Asks $a_j$ ($j \in \mathrm{Fin}\,m$) with prices $\mathrm{price}(a_j) = \pi(j)$, for an unknown permutation $\pi \in S_m$.
   (All order ids, timestamps, and unit quantities are identical across all $\pi \in S_m$; for odd $n = 2m + 1$, add one unmatchable ask of price $m + 1$.)

   Clearly matching ask $j$ to bid $\pi(j)$ is valid ($\pi(j) \le \pi(j)$) and has maximum possible volume $m$. Conversely, any valid volume-$m$ matching defines a permutation $\sigma \in S_m$ satisfying $\pi(j) \le \sigma(j)$ for all $j \in \mathrm{Fin}\,m$. Because both $\sigma$ and $\pi$ are bijections on $\mathrm{Fin}\,m$,
   $$\sum_{j \in \mathrm{Fin}\,m} \sigma(j) = \sum_{j \in \mathrm{Fin}\,m} j = \sum_{j \in \mathrm{Fin}\,m} \pi(j).$$
   Since every term satisfies $\sigma(j) - \pi(j) \ge 0$, we must have $\sigma(j) = \pi(j)$ for all $j$. Hence $M_\pi$ is the **unique** valid maximum-volume matching (and is automatically fair, as every match satisfies $\mathrm{price}(b_{\pi(j)}) = \mathrm{price}(a_j) = \pi(j)$).

2. **Decision-tree counting (`exchange_binary_query_ge_factorial`).**
   Every deterministic algorithm making at most $d$ binary queries (even arbitrary adaptive Boolean functions $q : (\mathrm{Fin}\,m \to \mathbb{N}) \to \{0, 1\}$, strictly generalizing pairwise queries $f : \mathbb{N} \times \mathbb{N} \to \{0, 1\}$) corresponds to a binary tree `T` of depth $d$.
   - By induction on `T`, the set of all possible leaf outputs satisfies `|outputs T| ≤ 2 ^ depth T`.
   - Since `T` must output the unique matching $M_\pi$ on each $\pi \in S_m$, and $\pi \mapsto M_\pi$ is injective, every $\pi \in S_m$ lies in `outputs T`.
   - Hence $m! = |S_m| \le |\mathrm{outputs}\,T| \le 2^{\mathrm{depth}(T)}$.

3. **A lower bound for the factorial (`half_pow_half_le_factorial`).**
   For all $m \in \mathbb{N}$, writing $h = \lfloor m / 2 \rfloor$, the product of the top $h$ factors satisfies
   $$h^h = \prod_{k=0}^{h-1} h \le \prod_{k=0}^{h-1} (m - k) \le m!.$$

4. **Explicit $\Omega(n \log n)$ inequality (`exchange_binary_query_omega_n_log_n`).**
   Combining Steps 2 and 3 gives $h^h \le 2^{\mathrm{depth}(T)}$. Taking `Real.log` on both sides (for $m \ge 2$, so $h \ge 1$) yields:
   $$h \cdot \log h \le \mathrm{depth}(T) \cdot \log 2,$$
   i.e. $\mathrm{depth}(T) \ge \frac{h}{\log 2} \log h = \Omega(n \log n)$.
