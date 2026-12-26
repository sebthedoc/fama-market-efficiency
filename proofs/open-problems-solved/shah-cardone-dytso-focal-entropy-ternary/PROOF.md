# Conjecture 1 of Shah, Cardone and Dytso is true

## Statement
Let $\gamma > 0$ and let $q_1 \ge q_2 \ge q_3 > 0$ be any non-uniform ternary probability distribution ($q_1 + q_2 + q_3 = 1$, so $q_3 < 1/3$). Define
$$\phi_\gamma(q) = -q L'_\gamma(q) = (1 - q)^{\gamma - 1} D_\gamma(q), \qquad D_\gamma(q) = 1 - q - \gamma q \log q.$$
Then
$$\phi_\gamma(q_3) \sum_{i=1}^3 \frac{q_i}{\phi_\gamma(q_i)} > 1,$$
or equivalently, in Remark 2's inverse parameterization $p_i = \beta q_i / \phi_\gamma(q_i)$ with $\beta = \bigl(\sum_{v=1}^3 q_v / \phi_\gamma(q_v)\bigr)^{-1}$, we have $d_3 = p_3 - q_3 < 0$.

By Corollary 1(2) of the paper, $P_\gamma^\star$ preserves the ordering of $P_X$, and Remark 2 gives a bijection between non-uniform $P_X$ and non-uniform $q = P_\gamma^\star$ with $q_1 \ge q_2 \ge q_3 > 0$. Thus this proves Conjecture 1 for every distribution that is not uniform.

## Proof

Let $g_\gamma(q) = q / \phi_\gamma(q) = q(1-q)^{1-\gamma} / D_\gamma(q)$ for $q \in (0, 1)$, and write $\ell = -\log q > 0$. The elementary bound $\log(1/q) \le 1/q - 1$ gives $q\ell \le 1 - q$, which we use throughout.

### 1. First and second derivatives of $g_\gamma$
Direct differentiation gives
$$g'_\gamma(q) = (1 - q)^{-\gamma} \frac{N_\gamma(q)}{D_\gamma(q)^2}, \qquad N_\gamma(q) = (1 - q)^2 + 2\gamma q(1 - q) + \gamma(\gamma - 1) q^2 \ell.$$
- Positivity of $N_\gamma$: For $\gamma \ge 1$, all three terms are nonnegative and $(1-q)^2 > 0$. For $0 < \gamma < 1$, using $q\ell \le 1 - q$,
  $$N_\gamma(q) \ge (1 - q)^2 + \gamma(1 + \gamma) q(1 - q) > 0.$$
  Thus $g'_\gamma(q) > 0$ on $(0, 1)$, and since $q\ell \to 0$ as $q \to 0^+$, $\lim_{q \to 0^+} g'_\gamma(q) = 1$.

Differentiating $g'_\gamma$ gives
$$g''_\gamma(q) = \frac{g'_\gamma(q)}{(1 - q) D_\gamma(q) N_\gamma(q)} P_\gamma(q), \qquad P_\gamma(q) = \gamma\bigl(c_0(q) + c_1(q)\gamma + c_2(q)\gamma^2 + c_3(q)\gamma^3\bigr),$$
where:
- $c_0(q) = (1 - q) f_0(q)$ with $f_0(q) = (1 - q)(5 - 2q) + 2\log q$,
- $c_1(q) = q(1 - q)\bigl(5(1 - q) + (1 - 3q)\ell\bigr)$,
- $c_2(q) = q^2 \ell\bigl(4(1 - q) - q\ell\bigr)$,
- $c_3(q) = q^3 \ell^2$.

### 2. Sign structure of $P_\gamma$
1. Positivity on $[1/7, 1)$:
   - $c_1(q) > 0$: clear for $q \le 1/3$; for $q > 1/3$, $(3q-1)q\ell \le (3q-1)(1-q) < 5q(1-q)$.
   - $c_2(q) > 0$: $4(1-q) - q\ell \ge 3(1-q) > 0$.
   - $c_3(q) > 0$: immediate.
   - $f_0(q) > 0$ on $[1/7, 1)$: $f_0'(q) = (4q^2 - 7q + 2)/q$ changes sign once from $+$ to $-$ at $q_m = (7 - \sqrt{17})/8 \in (1/7, 1)$. Since $f_0(1/7) > 0$ (using $\log 7 < 1.95$) and $f_0(1) = 0$, $f_0 > 0$ on $[1/7, 1)$.
   Hence $P_\gamma(q) > 0$ on $[1/7, 1)$ for all $\gamma > 0$.

2. Monotonicity of $P_\gamma(q) / (\gamma(1-q))$ on $(0, 1/7]$:
   Every term in $f_0(q) + \gamma c_1(q)/(1-q) + \gamma^2 c_2(q)/(1-q) + \gamma^3 c_3(q)/(1-q)$ is strictly increasing on $(0, 1/7]$:
   - $f_0'(q) = (4q^2 - 7q + 2)/q > 0$,
   - $(c_1/(1-q))' = 4 - 7q + (1 - 6q)\ell > 0$,
   - $(c_2/(1-q))' = q\bigl(4(2\ell - 1) - \frac{q\ell((3-2q)\ell - 2(1-q))}{(1-q)^2}\bigr) \ge q(4.5\ell - 4) > 0$ (using $q\ell \le 1-q$, $1-q \ge 6/7$, $\ell > \log 7 > 1.94$),
   - $c_3(q)/(1-q) = q(q\ell)^2/(1-q)$ is a quotient of a strictly increasing positive numerator (since $(q\ell)' = \ell - 1 > 0$) by a strictly decreasing positive denominator.

### 3. Step 1: Symmetrized Jensen inequality for $g_\gamma$
At $q = 1/3$, $g'_\gamma(1/3) > 1$ reduces to $(3/2)^\gamma (4 + 4\gamma + \gamma(\gamma-1)\log 3) > (2 + \gamma\log 3)^2$. Using $(3/2)^\gamma \ge 1 + \gamma\log(3/2)$, the difference is bounded below by
$$\gamma(4 - \log 48) + \gamma^2\bigl(\log 3 + \log(3/2)(4 - \log 3) - (\log 3)^2\bigr) + \gamma^3 \log(3/2)\log 3 > 0.$$
Combining $g'_\gamma(1/3) > 1 = g'_\gamma(0^+)$ with Step 2 yields $g'_\gamma(q_2) < g'_\gamma(q_1)$ for all $0 < q_2 < q_1 < 1$ with $q_1 \ge 1/3$:
- On $[1/3, 1)$, $P_\gamma > 0$, so $g'_\gamma$ is strictly increasing.
- For $q \in (0, 1/3)$: if $P_\gamma(q) < 0$, then $P_\gamma < 0$ on $(0, q]$, so $g'_\gamma(q) < \lim_{x \to 0^+} g'_\gamma(x) = 1 < g'_\gamma(1/3)$; if $P_\gamma(q) \ge 0$, then $P_\gamma > 0$ on $(q, 1/3]$, so $g'_\gamma(q) < g'_\gamma(1/3)$.

Let $m = (q_1 + q_2)/2 = (1 - q_3)/2 \in (1/3, 1/2)$ and $t = (q_1 - q_2)/2 \ge 0$. Then $F(s) = g_\gamma(m+s) + g_\gamma(m-s)$ satisfies $F'(s) = g'_\gamma(m+s) - g'_\gamma(m-s) > 0$ for all $s \in (0, t)$, so
$$g_\gamma(q_1) + g_\gamma(q_2) = F(t) \ge F(0) = 2 g_\gamma(m).$$

### 4. Step 2: Strict midpoint inequality
Following Appendix A.3 (eqs. 78–94) of `arXiv:2603.02533v1`, for $u \in (0, 1/3)$ and $m = (1-u)/2$, set $s_u = (1+u)/(1-u) < 2$, $t_u = (1-u)/u > 2$, $S_u = \log(1+s_u)/s_u$, $T_u = \log(1+t_u)/t_u$. Then
$$\phi_\gamma(u) = (1-u)^\gamma(1 + \gamma T_u), \qquad \phi_\gamma(m) = \left(\frac{1+u}{2}\right)^\gamma(1 + \gamma S_u),$$
and $\log(2/s_u) + T_u - S_u = g_u(0)/(1 - u^2)$ where
$$g_u(0) = 2u(1-u)\log 2 - (1-u^2)\log(1+u) + 2(1-u)\log(1-u) - u(1+u)\log u.$$
Since $g_u''(0) = \frac{1 - 5u^2 - 2u(1-u^2)\log((1+u)/(4u))}{u(u^2-1)} < 0$ on $(0, 1/3)$ (using $\log x \le x - 1$), $g_u(0)$ is strictly concave with $g_u(0) \to 0$ as $u \to 0^+$ and $g_{1/3}(0) = 0$, hence $g_u(0) \ge 0$. Applying $(2/s_u)^\gamma > 1 + \gamma\log(2/s_u)$ gives
$$(2/s_u)^\gamma(1 + \gamma T_u) > (1 + \gamma\log(2/s_u))(1 + \gamma T_u) \ge 1 + \gamma S_u,$$
so $\phi_\gamma(m) < \phi_\gamma(u)$ for all $u \in (0, 1/3)$ and $\gamma > 0$.

### 5. Conclusion
Combining Steps 3 and 4 with $u = q_3 \in (0, 1/3)$:
$$g_\gamma(q_1) + g_\gamma(q_2) + g_\gamma(q_3) \ge 2 g_\gamma(m) + \frac{q_3}{\phi_\gamma(q_3)} = \frac{1 - q_3}{\phi_\gamma(m)} + \frac{q_3}{\phi_\gamma(q_3)} > \frac{1 - q_3}{\phi_\gamma(q_3)} + \frac{q_3}{\phi_\gamma(q_3)} = \frac{1}{\phi_\gamma(q_3)}.$$
Multiplying by $\phi_\gamma(q_3) > 0$ completes the proof. $\blacksquare$
