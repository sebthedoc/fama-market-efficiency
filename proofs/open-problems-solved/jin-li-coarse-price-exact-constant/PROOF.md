# Exact worst-case revenue ratio $C_L^\star$ for coarse price discrimination for every $L \ge 2$

**Problem.** Yaonan Jin and Yingkai Li, *"Coarse Price Discrimination"*, `arXiv:2611.29933v1 [econ.TH]` (23 Nov 2026), Section 7 (p. 23) and Appendix A.2, Proposition A.1 (pp. 25–26):
> "The exact constant $C_L^\star$ remains unknown for $L \ge 3$; the current bounds differ by $1/[(2L-2)(2L-1)]$."

For every integer $j \ge 1$ ($L = j + 1 \ge 2$), let $\mathcal{P}$ be the class of nonincreasing, left-continuous functions $\theta : (0, 1] \to [0, 1]$ (extended to $0$ by their right limit). Define
$$A(\theta) := \int_0^1 \theta(y)\,dy, \qquad S_j(\theta) := \sup_{0 = y_0 \le y_1 \le \dots \le y_j \le 1} \sum_{\ell=1}^j \theta(y_\ell)(y_\ell - y_{\ell-1}),$$
$$E_j := \sup_{\theta \in \mathcal{P}} \bigl(A(\theta) - S_j(\theta)\bigr), \qquad C_L^\star = 1 + E_{L-1}.$$

---

## Main Theorem (all $L = j + 1 \ge 2$)

Define the linear operator $\mathcal{L} : C([0,1]) \to C([0,1])$ by
$$(\mathcal{L} f)(u) := e\,f(1) - \int_0^u f(t)\,dt,$$
and the sequence of polynomials $p_0, p_1, p_2, \dots$ on $[0, 1]$ by
$$p_0(u) := 1, \qquad p_k := \mathcal{L} p_{k-1} \quad (k \ge 1).$$
For every integer $j \ge 1$, set
$$a_j := \frac{1}{e\,p_{j-1}(1)}.$$
Then
$$E_j = a_j = \frac{1}{e\,p_{j-1}(1)}, \qquad C_{j+1}^\star = 1 + \frac{1}{e\,p_{j-1}(1)}.$$

Special cases:
- $j = 1$ ($L = 2$): $p_0(1) = 1$, $E_1 = \dfrac{1}{e}$, $C_2^\star = 1 + \dfrac{1}{e}$ (Jin & Li, Proposition A.1).
- $j = 2$ ($L = 3$): $p_1(u) = e - u$, $p_1(1) = e - 1$, $E_2 = \dfrac{1}{e(e-1)} \approx 0.2140972657$, $C_3^\star = 1 + \dfrac{1}{e(e-1)}$.
- $j = 3$ ($L = 4$): $p_2(1) = e^2 - 2e + \frac{1}{2}$, $E_3 = \dfrac{1}{e(e^2 - 2e + 1/2)} \approx 0.1500022731$, $C_4^\star \approx 1.1500022731$.
- $j = 4$ ($L = 5$): $p_3(1) = e^3 - 3e^2 + 2e - \frac{1}{6}$, $E_4 \approx 0.1153854432$.
- $j = 5$ ($L = 6$): $E_5 \approx 0.0937500404$.

*(The identity $C_L^\star = 1 + E_{L-1}$ is Proposition A.1 of Jin & Li; the proof below establishes $E_j = a_j$ for every $j \ge 1$.)*

---

## Lemma 1 (Conserved functional and strict positivity)

Define $\Lambda : C([0,1]) \to \mathbb{R}$ by
$$\Lambda(f) := e\,f(1) - \int_0^1 e^t f(t)\,dt.$$

1. **Invariance:** For every $f \in C([0,1])$, integrating $\bigl(e^u (\mathcal{L} f)(u)\bigr)' = e^u (\mathcal{L} f)(u) - e^u f(u)$ over $[0,1]$ and using $(\mathcal{L} f)(0) = e\,f(1)$ gives
   $$e\,(\mathcal{L} f)(1) - e\,f(1) = \int_0^1 e^u (\mathcal{L} f)(u)\,du - \int_0^1 e^u f(u)\,du,$$
   hence $\Lambda(\mathcal{L} f) = \Lambda(f)$.

2. **Values on $p_k$ and $d_k$:** Set $d_0 := 1$ and $d_k := p_k - p_{k-1}$ for $k \ge 1$. Since $\Lambda(p_0) = e - \int_0^1 e^t\,dt = e - (e - 1) = 1$, induction gives $\Lambda(p_k) = 1$ for all $k \ge 0$. Hence for every $k \ge 1$, $\Lambda(d_k) = \Lambda(p_k) - \Lambda(p_{k-1}) = 0$, i.e.,
   $$e\,d_k(1) = \int_0^1 e^t d_k(t)\,dt.$$

3. **Strict positivity:** For every $k \ge 0$ and every $u \in [0, 1]$, $d_k(u) > 0$ and $p_k(u) > 0$.
   *Proof.* We prove $d_k(u) > 0$ by induction on $k$. For $k = 0$, $d_0(u) = 1 > 0$. For $k = 1$, $d_1(u) = p_1(u) - p_0(u) = e - 1 - u \ge e - 2 > 0$. For $k \ge 2$, assume $d_{k-1} > 0$ on $[0, 1]$. By linearity, $d_k = \mathcal{L} d_{k-1}$; substituting $e\,d_{k-1}(1) = \int_0^1 e^t d_{k-1}(t)\,dt$ gives
   $$d_k(u) = \int_0^1 e^t d_{k-1}(t)\,dt - \int_0^u d_{k-1}(t)\,dt = \int_0^u (e^t - 1)\,d_{k-1}(t)\,dt + \int_u^1 e^t\,d_{k-1}(t)\,dt.$$
   Both integrands are nonnegative, $e^t - 1 > 0$ on $(0, u]$, $e^t > 0$ on $[u, 1]$, and at least one of $[0, u]$ and $[u, 1]$ has positive length; hence $d_k(u) > 0$. Finally, $p_0 = 1 > 0$ and $p_k = p_{k-1} + d_k$ yield $p_k(u) > 0$ by induction. $\square$

---

## Lemma 2 (The curves $y_k$, the dual curves $\theta_k$, and the profile $\theta^\star$)

Fix $j \ge 1$ and set $a := a_j = \frac{1}{e\,p_{j-1}(1)} > 0$. Define $y_0 \equiv 0$, $\theta_{j+1} \equiv 0$, and for $k = 1, \dots, j$ and $u \in [0, 1]$:
$$y_k(u) := a\,e^u\,p_{k-1}(u), \qquad \theta_k(u) := y_{j+1-k}(1 - u) = \frac{e^{-u}\,p_{j-k}(1 - u)}{p_{j-1}(1)}.$$

1. **Differential equations:** For $k = 1, \dots, j$, since $p_{k-1}' = -p_{k-2}$ (with $p_{-1} \equiv 0$),
   $$y_k'(u) = y_k(u) - y_{k-1}(u), \qquad \theta_k'(u) = -y_{j+1-k}'(1 - u) = \theta_{k+1}(u) - \theta_k(u).$$

2. **Strict monotonicity:** By Lemma 1, $y_k'(u) = a\,e^u\,d_{k-1}(u) > 0$ on $[0, 1]$. Thus each $y_k$ is strictly increasing and each $\theta_k$ is strictly decreasing on $[0, 1]$.

3. **Gluing and boundary values:**
   - $y_1(0) = a$, $y_j(1) = a\,e\,p_{j-1}(1) = 1$, and $y_{k+1}(0) = a\,e\,p_{k-1}(1) = y_k(1)$ for $1 \le k < j$.
   - $\theta_1(0) = y_j(1) = 1$, $\theta_j(1) = y_1(0) = a > 0$, and $\theta_k(1) = y_{j+1-k}(0) = y_{j-k}(1) = \theta_{k+1}(0)$ for $1 \le k < j$.

In particular, $a \le y_1(0) < y_1(1) = y_2(0) < \dots < y_j(1) = 1$, and we define $\theta^\star : [0, 1] \to [a, 1]$ by
$$\theta^\star(y) := \begin{cases} 1, & 0 \le y \le a, \\ \theta_k(u), & y = y_k(u) \in [y_k(0), y_k(1)], \; 1 \le k \le j. \end{cases}$$
Then $\theta^\star$ is continuous on $[0, 1]$, nonincreasing on $[0, 1]$, strictly decreasing on $[a, 1]$, and takes values in $[a, 1] \subseteq [0, 1]$; in particular $\theta^\star \in \mathcal{P}$.

---

## Part 1: Upper bound ($E_j \le a_j$)

Let $\theta \in \mathcal{P}$ and let $c \in \mathbb{R}$ satisfy $\sum_{k=1}^j \theta(z_k)(z_k - z_{k-1}) \le c$ for all $0 = z_0 \le z_1 \le \dots \le z_j \le 1$. For every $u \in [0, 1]$, applying this bound to $(y_1(u), \dots, y_j(u))$ and using $y_k(u) - y_{k-1}(u) = y_k'(u) > 0$ gives
$$\sum_{k=1}^j \theta(y_k(u))\,y_k'(u) \le c.$$
Integrating over $u \in [0, 1]$ and substituting $y = y_k(u)$ on each block yields
$$\int_a^1 \theta(y)\,dy = \sum_{k=1}^j \int_{y_k(0)}^{y_k(1)} \theta(y)\,dy = \sum_{k=1}^j \int_0^1 \theta(y_k(u))\,y_k'(u)\,du \le c.$$
Since $\theta \le 1$ on $(0, a]$,
$$A(\theta) - c = \int_0^a \theta(y)\,dy + \int_a^1 \theta(y)\,dy - c \le a = \frac{1}{e\,p_{j-1}(1)}.$$
Taking the supremum over $\theta \in \mathcal{P}$ and $c \ge S_j(\theta)$ yields $E_j \le a_j$. $\square$

---

## Part 2: Attainment ($A(\theta^\star) - S_j(\theta^\star) = a_j$)

### Step 1: Constant sum along the curves and exact area

Define $F(u) := \sum_{k=1}^j \theta_k(u)\bigl(y_k(u) - y_{k-1}(u)\bigr)$. Writing $y_k'(u) = y_k(u) - y_{k-1}(u)$ and using $\theta_k' = \theta_{k+1} - \theta_k$, $y_0' = 0$, and $\theta_{j+1} = 0$,
$$F'(u) = \sum_{k=1}^j \Bigl[(\theta_{k+1}(u) - \theta_k(u))\,y_k'(u) + \theta_k(u)(y_k'(u) - y_{k-1}'(u))\Bigr] = \sum_{k=1}^j \Bigl[\theta_{k+1}(u)\,y_k'(u) - \theta_k(u)\,y_{k-1}'(u)\Bigr] = \theta_{j+1}(u)\,y_j'(u) - \theta_1(u)\,y_0'(u) = 0.$$
Thus $F(u) = F(0)$ for all $u \in [0, 1]$. Integrating over $[0, 1]$ and changing variables $y = y_k(u)$ gives
$$A(\theta^\star) = \int_0^a 1\,dy + \sum_{k=1}^j \int_{y_k(0)}^{y_k(1)} \theta^\star(y)\,dy = a + \int_0^1 F(u)\,du = a + F(0).$$
Since $(y_1(0), \dots, y_j(0))$ achieves $F(0)$, it remains only to prove that $S_j(\theta^\star) \le F(0)$.

### Step 2: Global optimality of the curve points ($S_j(\theta^\star) \le F(0)$)

Let $f(z_1, \dots, z_j) := \sum_{\ell=1}^j \theta^\star(z_\ell)(z_\ell - z_{\ell-1})$ on the compact simplex
$$\Delta_j := \{(z_1, \dots, z_j) \in \mathbb{R}^j : 0 = z_0 \le z_1 \le \dots \le z_j \le 1\}.$$
Because $\theta^\star$ is continuous on $[0, 1]$, $f$ attains its global maximum on $\Delta_j$.

**Claim 2.1 (Strict separation and $z_1 \ge a$).** Every maximizer $z \in \Delta_j$ can be replaced by a maximizer with $a \le z_1 < z_2 < \dots < z_j \le 1$ (and for $j \ge 2$, any global maximizer has strictly increasing coordinates once duplicates are removed).
*Proof.* Let $0 = w_0 < w_1 < \dots < w_d \le 1$ be the distinct positive coordinates of a maximizer, with $d \le j$; removing zero and duplicate entries preserves $f$.
- If $d = 0$, the value is $0$, whereas $(a, \dots, a)$ gives $a > 0$, impossible.
- If $w_1 < a$: when $d = 1$, replacing $w_1$ by $a$ strictly increases the value from $w_1$ to $a$; when $d \ge 2$, replacing $w_1$ by $\min(a, w_2)$ changes the value by $(\min(a, w_2) - w_1)(1 - \theta^\star(w_2)) \ge 0$ (and removes $w_1$ if $w_2 \le a$). Thus we may take $w_1 \ge a$.
- If $d < j$ and $w_d < 1$, appending $w_{d+1} = 1$ strictly increases the value by $\theta^\star(1)(1 - w_d) = a(1 - w_d) > 0$, impossible.
- If $d < j$ and $w_d = 1$, then $w_d > a$ (since $j \ge 2$ implies $a = y_1(0) < y_j(1) = 1$). Choosing $w' \in (\max(a, w_{d-1}), 1)$ and inserting it between $w_{d-1}$ and $w_d$ strictly increases the value by $(\theta^\star(w') - \theta^\star(1))(w' - w_{d-1}) > 0$, because $\theta^\star$ is strictly decreasing on $[a, 1]$. This is impossible.

Hence $d = j$ and $a \le z_1 < z_2 < \dots < z_j \le 1$. (For $j = 1$, this directly gives $z_1 \in [a, 1]$, i.e., $z_1 = y_1(u)$ for some $u \in [0, 1]$, with value $F(u) = F(0)$.) Assume now $j \ge 2$. $\square$

**Claim 2.2 ($\Psi$-coordinates and one-sided optimality conditions).** Define the strictly increasing homeomorphism $\Psi : [a, 1] \to [0, j]$ by $\Psi(y_k(u)) := (k - 1) + u$ for $1 \le k \le j$ and $u \in [0, 1]$, and extend $\Psi^{-1}$ to $(-\infty, 0]$ by $\Psi^{-1}(s) := 0$. Put $s_\ell := \Psi(z_\ell)$ for $\ell = 1, \dots, j$, so $0 \le s_1 < s_2 < \dots < s_j \le j$, and define the gaps $\delta_\ell := s_\ell - s_{\ell-1} > 0$ for $\ell = 2, \dots, j$.

For each $\ell \in \{1, \dots, j\}$, $z_\ell$ maximizes $x \mapsto \theta^\star(x)(x - z_{\ell-1}) - \theta^\star(z_{\ell+1})x$ on $[z_{\ell-1}, z_{\ell+1}]$ (with convention $z_{j+1} := 1$ and $\theta^\star(z_{j+1}) := 0$). On each segment $x = y_k(u)$ ($1 \le k \le j$, $u \in [0, 1]$), the derivative with respect to $u$ is
$$\bigl(\theta_k(u) - \theta^\star(z_{\ell+1})\bigr)\,y_k'(u) + \theta_k'(u)\,(y_k(u) - z_{\ell-1}) = \bigl(\theta_{k+1}(u) - \theta^\star(z_{\ell+1})\bigr)\,y_k'(u) + \bigl(y_{k-1}(u) - z_{\ell-1}\bigr)\,\bigl(\theta_{k+1}(u) - \theta_k(u)\bigr).$$
Here $y_k'(u) > 0$ and $\theta_{k+1}(u) - \theta_k(u) < 0$. Consequently, the one-sided optimality conditions read:
- **Right condition (when $s_\ell < j$):** writing $s_\ell = k - 1 + u$ with $1 \le k \le j$ and $u \in [0, 1)$,
  $$\bigl(\theta_{k+1}(u) - \theta^\star(z_{\ell+1})\bigr)\,y_k'(u) + \bigl(y_{k-1}(u) - z_{\ell-1}\bigr)\,\bigl(\theta_{k+1}(u) - \theta_k(u)\bigr) \le 0. \tag{$+$}$$
- **Left condition (when $s_\ell > 0$):** writing $s_\ell = k - 1 + u$ with $1 \le k \le j$ and $u \in (0, 1]$,
  $$\bigl(\theta_{k+1}(u) - \theta^\star(z_{\ell+1})\bigr)\,y_k'(u) + \bigl(y_{k-1}(u) - z_{\ell-1}\bigr)\,\bigl(\theta_{k+1}(u) - \theta_k(u)\bigr) \ge 0. \tag{$-$}$$

Notice that at the interior joints $s_\ell = k \in \{1, \dots, j - 1\}$, the right condition ($+$) uses segment $k + 1$ at $u = 0$ (where $y_k(0) = \Psi^{-1}(s_\ell - 1)$ and $\theta_{k+2}(0) = \theta^\star(\Psi^{-1}(s_\ell + 1))$), while the left condition ($-$) uses segment $k$ at $u = 1$:
- For $k \in \{1, \dots, j - 2\}$, $\theta_{k+1}(1) = \theta_{k+2}(0) = \theta^\star(\Psi^{-1}(s_\ell + 1))$.
- For $k = j - 1$, segment $j - 1$ at $u = 1$ has $\theta_j(1) = a = \theta^\star(1)$, whereas segment $j$ at $u = 0$ has $\theta_{j+1}(0) = 0$.

**Claim 2.3 (Forward propagation of gaps).** For every $\ell \in \{2, \dots, j - 1\}$:
1. If $\delta_\ell < 1$, then $\delta_{\ell+1} < 1$.
2. If $\delta_\ell > 1$, then $\delta_{\ell+1} > 1$.

*Proof of (1).* Suppose $\delta_\ell < 1$, so $s_{\ell-1} > s_\ell - 1$ and hence $z_{\ell-1} > \Psi^{-1}(s_\ell - 1)$.
- If $s_\ell > j - 1$: since $s_{\ell+1} \le j < s_\ell + 1$, immediately $\delta_{\ell+1} < 1$.
- If $s_\ell \le j - 1$: write $s_\ell = k - 1 + u$ with $1 \le k \le j - 1$ and $u \in [0, 1)$, so $y_{k-1}(u) = \Psi^{-1}(s_\ell - 1) < z_{\ell-1}$. In ($+$), the second term is strictly positive, so $\theta_{k+1}(u) - \theta^\star(z_{\ell+1}) < 0$, i.e., $\theta^\star(z_{\ell+1}) > \theta^\star(y_{k+1}(u))$. Since $\theta^\star$ is strictly decreasing on $[a, 1]$, $z_{\ell+1} < y_{k+1}(u)$, so $s_{\ell+1} < s_\ell + 1$, i.e., $\delta_{\ell+1} < 1$.

*Proof of (2).* Suppose $\delta_\ell > 1$, so $s_{\ell-1} < s_\ell - 1$ (in particular $s_\ell > 1$, since $s_{\ell-1} \ge 0$) and $z_{\ell-1} < \Psi^{-1}(s_\ell - 1)$. Write $s_\ell = k - 1 + u$ with $2 \le k \le j$ and $u \in (0, 1]$. Since $y_{k-1}(u) = \Psi^{-1}(s_\ell - 1) > z_{\ell-1}$, the second term in ($-$) is strictly negative, so $\theta_{k+1}(u) - \theta^\star(z_{\ell+1}) > 0$, i.e., $\theta^\star(z_{\ell+1}) < \theta_{k+1}(u)$.
- If $k = j$: $\theta_{j+1}(u) = 0$, contradicting $\theta^\star \ge a > 0$.
- If $k = j - 1$ and $u = 1$: $\theta_j(1) = a$, contradicting $\theta^\star \ge a$.
- Otherwise ($k \le j - 2$, or $k = j - 1$ and $u < 1$): $\theta_{k+1}(u) = \theta^\star(y_{k+1}(u))$, so strict monotonicity of $\theta^\star$ gives $z_{\ell+1} > y_{k+1}(u)$, i.e., $s_{\ell+1} > s_\ell + 1$, hence $\delta_{\ell+1} > 1$. $\square$

**Claim 2.4 (All gaps equal $1$).** We have $s_1 \le 1$ and $\delta_2 = \dots = \delta_j = 1$.
*Proof.*
1. **$s_1 \le 1$:** If $s_1 > 1$, then $z_0 = 0 < \Psi^{-1}(s_1 - 1)$, so the exact same left-condition argument as in Claim 2.3(2) applied at $\ell = 1$ yields $\delta_2 > 1$. By Claim 2.3(2), gaps above $1$ spread forward, so $\delta_3 > 1, \dots, \delta_j > 1$. Hence $s_j = s_1 + \sum_{\ell=2}^j \delta_\ell > 1 + (j - 1) = j$, contradicting $s_j \le j$.
2. **No gap exceeds $1$:** Suppose for contradiction that $\delta_\ell > 1$ for some $\ell \in \{2, \dots, j\}$. Since gaps above $1$ spread forward (Claim 2.3(2)), the last gap satisfies $\delta_j > 1$. Moreover, since gaps below $1$ also spread forward (Claim 2.3(1)), no earlier gap can be below $1$: every $\delta_r$ ($2 \le r \le j$) satisfies $\delta_r \ge 1$. Therefore $s_j = s_1 + \sum_{r=2}^j \delta_r > 0 + (j - 1) = j - 1$, so $s_j = j - 1 + u$ with $u \in (0, 1]$ (segment $k = j$). Since $\delta_j > 1$, we have $z_{j-1} < y_{j-1}(u)$. The left condition ($-$) at $\ell = j$ (with $\theta^\star(z_{j+1}) = 0$ and $\theta_{j+1}(u) = 0$) reads $(y_{j-1}(u) - z_{j-1})(\theta_{j+1}(u) - \theta_j(u)) \ge 0$, contradicting $y_{j-1}(u) - z_{j-1} > 0$ and $\theta_{j+1}(u) - \theta_j(u) < 0$.
3. **No gap is below $1$:** Suppose for contradiction that $\delta_\ell < 1$ for some $\ell \in \{2, \dots, j\}$. Since gaps below $1$ spread forward (Claim 2.3(1)), the last gap satisfies $\delta_j < 1$. By step (2), every $\delta_r \le 1$, and by step (1), $s_1 \le 1$. Therefore $s_j = s_1 + \sum_{r=2}^j \delta_r < 1 + (j - 1) = j$, so $z_j < 1$. Writing $s_j = k - 1 + u$ with $1 \le k \le j$ and $u \in [0, 1)$, $\delta_j < 1$ implies $z_{j-1} > y_{k-1}(u)$. The right condition ($+$) at $\ell = j$ (with $\theta^\star(z_{j+1}) = 0$) reads $\theta_{k+1}(u)\,y_k'(u) + (y_{k-1}(u) - z_{j-1})(\theta_{k+1}(u) - \theta_k(u)) \le 0$. This is a contradiction because $\theta_{k+1}(u) \ge 0$, $y_k'(u) > 0$, $y_{k-1}(u) - z_{j-1} < 0$, and $\theta_{k+1}(u) - \theta_k(u) < 0$.

Therefore $\delta_2 = \dots = \delta_j = 1$. $\square$

### Conclusion

Putting $u := s_1 \in [0, 1]$, Claim 2.4 gives $s_\ell = (\ell - 1) + u$, hence $z_\ell = y_\ell(u)$, for every $\ell = 1, \dots, j$. By Step 1,
$$f(z_1, \dots, z_j) = F(u) = F(0).$$
Thus $S_j(\theta^\star) = F(0)$ and $A(\theta^\star) - S_j(\theta^\star) = (a + F(0)) - F(0) = a = \frac{1}{e\,p_{j-1}(1)}$. Combined with Part 1, this proves $E_j = \frac{1}{e\,p_{j-1}(1)}$ for every $j \ge 1$. $\blacksquare$
