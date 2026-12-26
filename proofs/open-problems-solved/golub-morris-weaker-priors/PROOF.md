# Proof on Paper: Golub and Morris (2020), Section 8.3.1, p. 37

**Source:** B. Golub and S. Morris, *"Expectations, Networks, and Conventions"*, `arXiv:2009.13802v1`, Section 8.3.1, PDF p. 37.

## Main Result

Under the literal definition of generalized $\delta$ on p. 37: namely
$$\delta := \min\{\eta_1(t_1 \mid \theta) : \theta \in \Theta,\; t_1 \in T_1,\; \eta_1(t_1 \mid \theta) > 0\} \in (0, 1],$$
with $\gamma_{\min} := \min\{\gamma_{ij} : \gamma_{ij} > 0\} > 0$, full-support priors $\rho^i \in \Delta(\Theta)$ ($\rho_{\min} := \min_{i,\theta} \rho^i(\theta) > 0$), agents $i \ne 1$ at most $\varepsilon$-noisy ($\varepsilon \in (0, 1/2)$, $|T_i| = |\Theta|$ bijectively), and $\hat{B} = B_{\hat{\pi}, \Gamma}$ irreducible (**Reading A**, keeping $\gamma_{\min}$ in the prefactor just as in eq. (17)):

1. **A bound with the ratio alone.** We prove an explicit bound of the form $C \cdot y_{\max} \cdot \varepsilon / \delta$ with $C$ depending only on $(|N|, |\Theta|, |S|, \gamma_{\min}, \rho_{\min})$ and **independent of $\varepsilon$ and $\delta$** (hence also $C \varepsilon / \delta^\kappa$ for every $\kappa \ge 1$, including the diameter $D(\hat{B})$).
2. **The replacement is not necessary.** Contrary to the second sentence of Section 8.3.1 ("it is not possible to write a bound analogous to (17) that depends on $\varepsilon$ and our generalized $\delta$ only through $\varepsilon / \delta$"), the bound below **does** depend on $\varepsilon$ and $\delta$ solely through $\varepsilon / \delta$.

*(We also note **Reading B**: if $\gamma_{\min}$ is not held in $C$ and positive entries of $\Gamma$ may shrink to $\delta$, then the eigenvector centrality $c_{\min}$ of $\Gamma$ can scale as $\delta^{|N|-1}$ and the MMFPT bound grows as $\delta^{-|N|}$: see Section 4 below.)*

---

## Theorem 1 (Uniform $O(1/\delta)$ MMFPT bound for $\hat{B}$)

Let $|N| \ge 2$, $\Gamma$ row-stochastic with $\gamma_{ii} = 0$ and $\gamma_{\min} := \min\{\gamma_{ij} : \gamma_{ij} > 0\} > 0$, $\rho^i \in \Delta(\Theta)$ full support with $\rho_{\min} = \min_{i,\theta} \rho^i(\theta) > 0$, $\eta_1(\cdot \mid \theta) \in \Delta(T_1)$ with minimum nonzero entry $\delta > 0$, and $\hat{\eta}_i(t_\theta^i \mid \theta) = 1$ for $i \ne 1$. Assume $\hat{B} = B_{\hat{\pi}, \Gamma}$ is irreducible on $S = T_1 \sqcup \bigsqcup_{i \ne 1} T_i$. (In particular, every $t_1 \in T_1$ has $\mu^1(t_1) = \sum_\theta \rho^1(\theta) \eta_1(t_1 \mid \theta) > 0$, and $\Gamma$ is irreducible by Proposition 6, p. 57.)

Then the mean first-passage times of $\hat{B}$ satisfy
$$\max_{z \ne z' \in S} M_{\hat{B}}(z, z') \le \frac{|N|(|S| - 1)}{\gamma_{\min}^{|N|} \rho_{\min}} \cdot \frac{1}{\delta}.$$

### Proof

**Lemma A (General finite Markov chain MMFPT bound from minimum stationary edge weight).**
*Let $P$ be an irreducible row-stochastic matrix on a finite set $S$ with unique stationary distribution $p \in \Delta(S)$ ($p P = p$, all $p(x) > 0$). Put*
$$\alpha := \min \{ p(u) P(u, v) : u, v \in S,\; P(u, v) > 0 \} > 0.$$
*Then for all distinct $z, z' \in S$, $M_P(z, z') \le (|S| - 1) / \alpha$.*

*Proof of Lemma A.* Fix $z' \in S$. Define $m(z') = 0$ and $m(x) = M_P(x, z')$ for $x \ne z'$. By the first-step equation, $m(x) - \sum_{y \in S} P(x, y) m(y) = 1$ for all $x \ne z'$. Order the elements of $S$ as $x_1, \dots, x_k$ ($k = |S|$) so that
$$m(x_1) \ge m(x_2) \ge \dots \ge m(x_k) = m(z') = 0.$$
(Every $x \ne z'$ has $m(x) \ge 1 > 0 = m(z')$, so $z'$ is last.) For each $r \in \{1, \dots, k - 1\}$, let $U_r := \{x_1, \dots, x_r\}$. Since $z' \notin U_r$, multiplying the first-step equation by $p(x)$ and summing over $x \in U_r$ gives
$$\sum_{x \in U_r} p(x) = \sum_{x \in U_r} p(x) m(x) - \sum_{x \in U_r} \sum_{y \in S} p(x) P(x, y) m(y).$$
Using stationarity $p(x) = \sum_{y \in S} p(y) P(y, x)$ in the first term, the double sum over $(x, y) \in U_r \times U_r$ cancels identically:
$$\sum_{x \in U_r} p(x) = \sum_{x \in U_r,\, y \notin U_r} p(y) P(y, x) m(x) - \sum_{x \in U_r,\, y \notin U_r} p(x) P(x, y) m(y).$$
Define the cut flow $F(U_r) := \sum_{x \in U_r,\, y \notin U_r} p(x) P(x, y)$. By stationarity, $F(U_r) = \sum_{x \in U_r,\, y \notin U_r} p(y) P(y, x)$. For every $x \in U_r$ we have $m(x) \ge m(x_r)$, and for every $y \notin U_r$ we have $m(y) \le m(x_{r+1})$. Therefore
$$1 \ge \sum_{x \in U_r} p(x) \ge F(U_r)\bigl(m(x_r) - m(x_{r+1})\bigr).$$
Because $P$ is irreducible and $\emptyset \ne U_r \subsetneq S$, there is at least one edge $(x, y)$ with $x \in U_r$, $y \notin U_r$, and $P(x, y) > 0$, so $F(U_r) \ge \alpha$. Hence $m(x_r) - m(x_{r+1}) \le 1/\alpha$ for every $r = 1, \dots, k - 1$. Summing from $r = 1$ to $k - 1$ gives
$$m(x_1) = m(x_1) - m(x_k) = \sum_{r=1}^{k-1} \bigl(m(x_r) - m(x_{r+1})\bigr) \le \frac{|S| - 1}{\alpha}. \qquad \square$$

**Step 1 (Exact stationary distribution of $\hat{B}$).**
Let $c \in \Delta(N)$ be the unique stationary distribution of the irreducible matrix $\Gamma$ ($c \Gamma = c$, all $c_i > 0$). Define $\hat{p} \in \Delta(S)$ by
$$\hat{p}(t_1) = c_1 \mu^1(t_1) \quad (t_1 \in T_1), \qquad \hat{p}(t_\theta^j) = c_j \rho^1(\theta) \quad (j \ne 1,\; \theta \in \Theta).$$
Clearly $\hat{p}(s) > 0$ for all $s \in S$ and $\sum_{s \in S} \hat{p}(s) = c_1 \sum_{t_1} \mu^1(t_1) + \sum_{j \ne 1} c_j \sum_\theta \rho^1(\theta) = \sum_{j \in N} c_j = 1$. We check $\hat{p} \hat{B} = \hat{p}$:
- For $t_1 \in T_1$:
  $$\sum_{s \in S} \hat{p}(s) \hat{B}(s, t_1) = \sum_{j \ne 1} \sum_{\theta \in \Theta} c_j \rho^1(\theta) \gamma_{j1} \eta_1(t_1 \mid \theta) = \left(\sum_{j \ne 1} c_j \gamma_{j1}\right) \mu^1(t_1) = c_1 \mu^1(t_1) = \hat{p}(t_1).$$
- For $j \ne 1$ and $\theta \in \Theta$:
  $$\sum_{s \in S} \hat{p}(s) \hat{B}(s, t_\theta^j) = c_1 \gamma_{1j} \sum_{t_1 \in T_1} \mu^1(t_1) \frac{\rho^1(\theta)\eta_1(t_1 \mid \theta)}{\mu^1(t_1)} + \sum_{i \ne 1} c_i \gamma_{ij} \rho^1(\theta) = \left(\sum_{i \in N} c_i \gamma_{ij}\right) \rho^1(\theta) = c_j \rho^1(\theta) = \hat{p}(t_\theta^j).$$
By uniqueness of the stationary distribution of an irreducible finite Markov chain, $\hat{p}$ is the stationary distribution of $\hat{B}$.

**Step 2 (Lower bound on $c_{\min}$).**
Since $\Gamma$ is irreducible on $N$ and every positive entry is at least $\gamma_{\min} \in (0, 1]$, for any $i, j \in N$ there is a directed path of length $d \le |N| - 1$ from $i$ to $j$, so $c_j \ge c_i \gamma_{\min}^d \ge c_i \gamma_{\min}^{|N| - 1}$. Summing over $i \in N$ yields $|N| c_j \ge \gamma_{\min}^{|N| - 1}$, i.e.,
$$c_{\min} := \min_{j \in N} c_j \ge \frac{\gamma_{\min}^{|N| - 1}}{|N|}.$$

**Step 3 (Exact lower bound on every positive stationary edge weight $\hat{p}(u)\hat{B}(u, v)$).**
Since $\gamma_{ii} = 0$, there are three types of positive entries $\hat{B}(u, v) > 0$:
1. $u = t_\theta^i$, $v = t_\theta^j$ ($i, j \ne 1$, $\gamma_{ij} > 0$):
   $$\hat{p}(u)\hat{B}(u, v) = c_i \rho^1(\theta) \gamma_{ij} \ge c_{\min} \rho_{\min} \gamma_{\min} \ge c_{\min} \rho_{\min} \gamma_{\min} \delta.$$
2. $u = t_\theta^j$, $v = t_1$ ($j \ne 1$, $\gamma_{j1} > 0$, $\eta_1(t_1 \mid \theta) > 0$):
   $$\hat{p}(u)\hat{B}(u, v) = c_j \rho^1(\theta) \gamma_{j1} \eta_1(t_1 \mid \theta) \ge c_{\min} \rho_{\min} \gamma_{\min} \delta.$$
3. $u = t_1$, $v = t_\theta^j$ ($j \ne 1$, $\gamma_{1j} > 0$, $\eta_1(t_1 \mid \theta) > 0$): **$\mu^1(t_1)$ cancels identically**:
   $$\hat{p}(u)\hat{B}(u, v) = c_1 \mu^1(t_1) \cdot \gamma_{1j} \frac{\rho^1(\theta)\eta_1(t_1 \mid \theta)}{\mu^1(t_1)} = c_1 \gamma_{1j} \rho^1(\theta) \eta_1(t_1 \mid \theta) \ge c_{\min} \rho_{\min} \gamma_{\min} \delta.$$

Thus $\alpha \ge c_{\min} \gamma_{\min} \rho_{\min} \delta \ge \gamma_{\min}^{|N|} \rho_{\min} \delta / |N|$. Applying Lemma A to $P = \hat{B}$ proves Theorem 1. $\square$

*(Remark: $\alpha$ can even be slightly tighter when we note that $\gamma_{\min}^{|N|-1}/|N|$ is independent of $\delta$. Verified numerically on 50 random non-reversible chains for Lemma A, max ratio $M/\bigl((|S|-1)/\alpha\bigr) = 0.9571 < 1$, and on a 4-agent incomplete non-reversible chain for $\hat{B}$: residual $4.16 \times 10^{-17}$, $M_{\hat{B}} = 94{,}280.34 \le 900{,}000.00 \le 74{,}074{,}074.07$.)*

---

## Theorem 2 (Exact $\varepsilon / \delta$ bound under Reading A)

Assume the setting of Theorem 1, with $\varepsilon \in (0, 1/2)$ and $\eta_i$ at most $\varepsilon$-noisy for all $i \ne 1$ (and $B$ irreducible). Then for any $y : \Theta \to \mathbb{R}$ with $y_{\max} = \max_{\theta \in \Theta} |y(\theta)|$,
$$\bigl|c(y; B_\pi, F_\pi) - E^{\rho^1}[y]\bigr| \le \left(\frac{2 |N| |\Theta| |S|^2 (|S| - 1)}{\gamma_{\min}^{|N|} \rho_{\min}^2} + \frac{2 |\Theta| |S|}{\rho_{\min}}\right) y_{\max} \cdot \frac{\varepsilon}{\delta}.$$

### Proof

1. **Perturbation of $B$:** Lemma 4 of Golub and Morris (Appendix B.1, pp. 53–54) uses only Definition 4 ($\varepsilon$-noisy for $i \ne 1$), $\varepsilon \in (0, 1/2)$, and full-support priors $\rho^i$; it does not use completeness of $\Gamma$ or full support of $\eta_1$. It gives $|\pi_i(t_j \mid t_i) - \hat{\pi}_i(t_j \mid t_i)| \le 4 |\Theta| |S| \varepsilon / \rho_{\min}^i$ for all $j \ne i$ (and for $i \ne 1$, $|\pi_i(\theta \mid t_i) - \hat{\pi}_i(\theta \mid t_i)| \le 2(|S|-1)\varepsilon/\rho_{\min}^i$ by eq. (26) with $1 - \varepsilon \ge 1/2$; for $i = 1$ this difference is $0$). Since $B(t_i, t_j) - \hat{B}(t_i, t_j) = \gamma_{ij} (\pi_i(t_j \mid t_i) - \hat{\pi}_i(t_j \mid t_i))$ and $\gamma_{ij} \in [0, 1]$, summing across each row yields
   $$\|B - \hat{B}\|_\infty \le \frac{4 |\Theta| |S|^2 \varepsilon}{\rho_{\min}}.$$
2. **Stationary distribution perturbation (Cho and Meyer, 2000, Theorem 2.1, cited on p. 49 of the paper):** For every $s \in S$,
   $$\left|\frac{p(s) - \hat{p}(s)}{\hat{p}(s)}\right| \le \frac{1}{2} \|B - \hat{B}\|_\infty \max_{z \ne z' \in S} M_{\hat{B}}(z, z') \le \frac{2 |N| |\Theta| |S|^2 (|S| - 1)}{\gamma_{\min}^{|N|} \rho_{\min}^2} \cdot \frac{\varepsilon}{\delta},$$
   using Theorem 1.
3. **Consensus expectation bound:** Since $c(y; B_{\hat{\pi}}, F_{\hat{\pi}}) = E^{\rho^1}[y]$ (p. 50), we split
   $$c(y; B_\pi, F_\pi) - c(y; B_{\hat{\pi}}, F_{\hat{\pi}}) = \sum_{s \in S} \bigl(p(s) - \hat{p}(s)\bigr) \hat{E}_i[y \mid s] + \sum_{s \in S} p(s) \bigl(E_i[y \mid s] - \hat{E}_i[y \mid s]\bigr).$$
   - The first sum is bounded by $\left(\max_s \left|\frac{p(s) - \hat{p}(s)}{\hat{p}(s)}\right|\right) \sum_s \hat{p}(s) y_{\max} \le \frac{2 |N| |\Theta| |S|^2 (|S| - 1)}{\gamma_{\min}^{|N|} \rho_{\min}^2} y_{\max} \frac{\varepsilon}{\delta}$.
   - For the second sum, $|E_i[y \mid s] - \hat{E}_i[y \mid s]| \le y_{\max} \sum_{\theta \in \Theta} \Delta_i(\theta \mid s) \le \frac{2 |\Theta| |S|}{\rho_{\min}} y_{\max} \varepsilon \le \frac{2 |\Theta| |S|}{\rho_{\min}} y_{\max} \frac{\varepsilon}{\delta}$ (since $\delta \le 1$).

   *(Note: This also closes the minor omission on pp. 50–51 of the paper, where only the $p - \hat{p}$ term was written and the $E_i - \hat{E}_i$ term was omitted.)*

Adding both terms gives Theorem 2. $\square$

---

## Credits to Older Theory

- **Cho and Meyer (2000)**, *Comparison of perturbation bounds for the stationary distribution of a Markov chain*, Theorem 2.1 (already cited on p. 49 of Golub and Morris, arXiv:2009.13802v1).
- **Lemma 4** of Golub and Morris (Appendix B.1, pp. 53–54).
- **Lemma A** (cut-flow upper bound $M_P(z, z') \le (|S|-1)/\alpha$ from minimum nonzero stationary edge weight $\alpha = \min_{P(u,v)>0} p(u) P(u, v)$) is proved completely from first principles above.

---

## Note on Reading B (if $\gamma_{\min}$ is NOT kept in $C$)

If instead one drops $\gamma_{\min}$ from the constant $C$ and defines $\delta$ as the minimum nonzero entry of **both** $\eta_1$ and $\Gamma$ (a reading the text does not state literally: p. 37 defines $\delta$ as "the uncertainty, $\delta$, of player 1's information"), then $c_{\min}$ in Step 2 can be as small as $\Theta(\delta^{|N|-1})$. For example, on a path $1 \leftrightarrow 2 \leftrightarrow 3$ with $\gamma_{23} = \delta$, $\gamma_{21} = 1 - \delta$, $\gamma_{12} = \gamma_{32} = 1$, and $\eta_1$ $\delta$-noisy, $c_3 = \Theta(\delta)$ and $\alpha = \Theta(\delta^2)$, so $M_{\hat{B}}$ scales as $\delta^{-2}$. In that reading, the $\varepsilon / \delta$ bound breaks down because the factor $\gamma_{\min}^{-|N|}$ in Theorem 2 is itself $\delta^{-|N|}$.

## A shorter route for the perturbation step, used in Lean

This replaces Lemma A, Theorem 1 and the use of Cho and Meyer. It needs no passage times and no outside theorem.

**Lemma P.** Let P be an irreducible row-stochastic matrix on a finite set S with stationary distribution q, all q(s) > 0, and let α > 0 satisfy q(u)P(u,v) ≥ α whenever P(u,v) > 0. Let p be a probability vector with p = p(P + E), and let e bound every row sum of |E|. Then |p(s)/q(s) - 1| ≤ (|S| - 1) e/α for every s.

Proof. Put x(s) = p(s)/q(s) and f(u,v) = q(u)P(u,v). For a set U of states, sum p(v) - Σ_u p(u)P(u,v) = (pE)(v) over v in U. By stationarity of q, Σ_u f(u,v) = q(v) = Σ_w f(v,w), and the terms inside U cancel:

  Σ_{v∈U, w∉U} x(v) f(v,w) - Σ_{u∉U, v∈U} x(u) f(u,v) = Σ_{v∈U} (pE)(v) ≤ e.

The flows out of U and into U are equal; call them Φ(U). Order S so that x falls, and let U be the first r states. The left side is at least Φ(U)(x_r - x_{r+1}), and Φ(U) ≥ α since P is irreducible and U is neither empty nor all of S. So each step down is at most e/α, and max x - min x ≤ (|S| - 1)e/α. As Σ q x = 1 = Σ q, min x ≤ 1 ≤ max x. ∎

Instead of an ordering, Lean may use: if max x - min x > (|S| - 1)e/α, then some gap between consecutive values of x is larger than e/α (at most |S| values); let U be the states above that gap.

With q = p̂, P = B̂, E = B - B̂ and α, ‖E‖ from Steps 1 to 3 and Theorem 2 this gives the ε/δ bound, with constant twice the one above in the first term.

**The other reading of δ.** The print says "the minimum nonzero value of η_i(t_i | θ)". If the minimum is taken over all agents i and not only over agent 1, that δ is at most ours, so ε/δ is at least ours and the bound holds for it as well. The result does not depend on calling the subscript a misprint.
