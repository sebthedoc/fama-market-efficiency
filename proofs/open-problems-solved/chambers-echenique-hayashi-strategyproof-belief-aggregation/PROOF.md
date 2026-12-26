# A strategy-proof rule for merging beliefs under logarithmic utility

## Theorem

Let $n \ge 2$ be any number of agents ($I = \{1, \dots, n\}$), let $|S| = m + 1 \ge 2$ be any number of states, let $\pi \in \mathbb{R}_{++}^S$ be any Arrow-security price vector, and let $w > 0$ be any social wealth. Under logarithmic utility $u(z) = \ln z$, the unique socially optimal portfolio for aggregate belief $q \in \Delta(S)$ is $x_s(q) = \frac{w}{\pi_s} q_s$, so agent $i$ with belief $p_i \in \Delta(S)$ ranks aggregate beliefs by
$$U_{p_i}(q) = \sum_{s \in S} p_{i,s} \ln\!\left(\frac{w}{\pi_s} q_s\right) = \sum_{s \in S} p_{i,s} \ln q_s + \sum_{s \in S} p_{i,s} \ln\!\left(\frac{w}{\pi_s}\right),$$
or equivalently (without $-\infty$ on the boundary) by the likelihood
$$L_{p_i}(q) = \prod_{s \in S} q_s^{p_{i,s}} \in [0, 1] \qquad (0^0 := 1).$$

Define the stick-breaking minimum rule $f : \Delta(S)^n \to \Delta(S)$ by
$$f(p_1, \dots, p_n) := \Phi\bigl(\min_{j} \Psi_0(p_j), \dots, \min_{j} \Psi_{m-1}(p_j)\bigr),$$
where $\Phi : [0, 1]^m \to \Delta(m+1)$ and $\Psi : \Delta(m+1) \to [0, 1]^m$ are defined recursively by:
- $\Phi_0() := (1)$, $\Phi_{m+1}(r_0, r') := \bigl(r_0,\; (1 - r_0)\,\Phi_m(r')\bigr)$,
- $\Psi_0() := ()$, $\Psi_{m+1}(p) := \bigl(p_0,\; \mathbf{1}_{1 - p_0 > 0}\,\Psi_m(p_{\mathrm{tail}} / (1 - p_0))\bigr)$.

Then $f$ satisfies all of the following simultaneously:
1. Valid range: $f(\Delta(S)^n) \subseteq \Delta(S)$ and $f(\Delta^\circ(S)^n) \subseteq \Delta^\circ(S)$.
2. Strategy-proofness (exact log-utility form on $\Delta^\circ(S)^n$): for all $p \in \Delta^\circ(S)^n$, $i \in I$, $q \in \Delta^\circ(S)$,
   $$\sum_{s \in S} p_{i,s} \ln\!\left(\frac{w}{\pi_s} f(p)_s\right) \ge \sum_{s \in S} p_{i,s} \ln\!\left(\frac{w}{\pi_s} f(q, p_{-i})_s\right).$$
3. Strategy-proofness (exact likelihood form on all of $\Delta(S)^n$): for all $p \in \Delta(S)^n$, $i \in I$, $q \in \Delta(S)$,
   $$L_{p_i}(f(p)) \ge L_{p_i}(f(q, p_{-i})).$$
4. Unanimity: $f(p, \dots, p) = p$ for all $p \in \Delta(S)$.
5. Anonymity: $f(p \circ \sigma) = f(p)$ for every permutation $\sigma$ of $I$.
6. Surjectivity (full $m$-dimensional range): $f(\Delta(S)^n) = \Delta(S)$ and $f(\Delta^\circ(S)^n) = \Delta^\circ(S)$.
7. Non-dictatorial: there is no $i \in I$ with $f(p) = p_i$ for all $p \in \Delta^\circ(S)^n$.
8. Non-constant: there is no $q \in \Delta(S)$ with $f(p) = q$ for all $p \in \Delta^\circ(S)^n$.

## Proof

### Step 1: Exact stick-breaking factorization
For any $p \in \Delta(m + 2)$ and $r = (r_0, r') \in [0, 1]^{m+1}$:
$$L_p\bigl(\Phi(r_0, r')\bigr) = r_0^{p_0} \prod_{s=1}^{m+1} \bigl((1 - r_0)\,\Phi(r')_{s-1}\bigr)^{p_s} = r_0^{p_0}(1 - r_0)^{1 - p_0} \cdot \begin{cases} L_{p'}(\Phi(r'))^{1 - p_0} & \text{if } 1 - p_0 > 0, \\ 1 & \text{if } 1 - p_0 = 0, \end{cases}$$
where $p'_s = p_{s+1}/(1 - p_0) \in \Delta(m+1)$. Because $t \mapsto t^{1 - p_0}$ is weakly increasing on $[0, \infty)$, every stick-breaking coordinate separates multiplicatively (and additively in log space).

### Step 2: Single-peakedness of Bernoulli likelihood
For $a, b \ge 0$ with $a + b > 0$, define $g_{a,b}(t) := t^a(1 - t)^b$ on $[0, 1]$. On $(0, 1)$,
$$\frac{d}{dt}\bigl[a \ln t + b \ln(1 - t)\bigr] = \frac{a - (a + b)t}{t(1 - t)},$$
which is $\ge 0$ for $t \le \frac{a}{a + b}$ and $\le 0$ for $t \ge \frac{a}{a + b}$. By monotonicity of $\exp$ (and checking endpoints $t = 0, 1$), $g_{a,b}$ is weakly increasing on $[0, \frac{a}{a+b}]$ and weakly decreasing on $[\frac{a}{a+b}, 1]$.

### Step 3: Strategy-proofness of coordinate-wise `min`
For any vector $x \in [0, 1]^n$, agent $i$, and deviation $y \in [0, 1]$, let $x' = (y, x_{-i})$. Either:
- $\min x' \le \min x \le x_i$, or
- $\min x = x_i \le \min x'$.

In both cases, $\min x$ lies between $x_i$ and $\min x'$. Hence for $g_{a,b}$ peaked at $x_i = a/(a+b)$, $g_{a,b}(\min x') \le g_{a,b}(\min x)$. (If $a = b = 0$, $g_{0,0} \equiv 1$.)

By induction on $m$ using Step 1, $L_{p_i}(f(q, p_{-i})) \le L_{p_i}(f(p))$ for all $p, q \in \Delta(S)$. On $\Delta^\circ(S)^n$, $L_p(r) = \exp(\sum_s p_s \ln r_s)$, so taking $\ln$ and adding the $r$-independent term $\sum_s p_{i,s} \ln(w/\pi_s)$ yields exact log-utility strategy-proofness for arbitrary $\pi > 0$ and $w > 0$.

### Step 4: Unanimity, anonymity, surjectivity, non-dictatorship, non-constancy
- Unanimity: $\min_j \Psi_k(p) = \Psi_k(p)$, and $\Phi(\Psi(p)) = p$ for all $p \in \Delta(S)$.
- Anonymity: $\min$ is invariant under permutations of agents.
- Surjectivity: immediate from unanimity.
- Non-dictatorial: for any $i$, let $p_i = \Phi(1/2, 1/2, \dots, 1/2)$ and $p_j = \Phi(1/4, 1/2, \dots, 1/2)$ for $j \neq i$. Then $f(p)_0 \le 1/4 < 1/2 = p_{i,0}$.
- Non-constant: unanimity gives $f(\text{const } \Phi(1/2, \dots))_0 = 1/2 \neq 1/4 = f(\text{const } \Phi(1/4, \dots))_0$.

### Concrete example ($n = 2, |S| = 3$)
For $p_1 = (1/2, 1/4, 1/4)$ and $p_2 = (1/4, 1/2, 1/4)$:
- $\Psi(p_1) = (1/2, 1/2)$, $\Psi(p_2) = (1/4, 2/3)$.
- Coordinate-wise min: $(1/4, 1/2)$.
- $f(p_1, p_2) = \Phi(1/4, 1/2) = (1/4, 3/8, 3/8)$, distinct from $p_1$, $p_2$, and their average $(3/8, 3/8, 1/4)$.

## Relation to the literature
Chambers, Echenique, and Hayashi (2024, Sec. 5) note that Zhou's (1991) impossibility theorem cannot be bypassed via Border–Jordan (1983) because preferences are not separable over the simplex $\Delta(S)$, which is not a product set. For logarithmic utility $u(z) = \ln z$, the stick-breaking map $\Phi : [0, 1]^{|S|-1} \to \Delta(S)$ transforms the simplex into a product cube on which every agent's KL-divergence preference is additively separable and single-peaked in every coordinate.

Note. `stickMinRule` is continuous on $\Delta^\circ(S)^n$ and everywhere where $p_{j,0} < 1$ for all $j$, but discontinuous at boundary profiles where some agent puts probability $1$ on state $0$ while others do not. Also, the result is specific to $u(z) = \ln z$; whether a comparable non-dictatorial, unanimous strategy-proof rule exists for general strictly concave $u$ such as CRRA with $\gamma \neq 1$ remains open. The rule is not Pareto-efficient: in the example both people prefer $(3/10, 9/20, 1/4)$ to the outcome.
