# Proof: Learning Coefficient Selection Across Narrative Classes Under Fractional Posteriors

**Problem source:** David J. Jin, *"Singular Equilibrium and Selection of Narratives"*, `arXiv:2610.11615v1 [econ.TH]` (8 Oct 2026), Supplemental Appendix S.7 ("Multiple KL-Minimizing Distributions"), p. S13 (PDF p. 57).

**Conjecture:**
> "We conjecture that the learning coefficient can select between classes if the agent updates her beliefs using fractional posteriors, but we do not pursue this here."

---

## 1. Exact Model and Two Readings

In Jin's exogenous learning setting with multiple KL-minimizing distributions (Assumptions 1 and S.1, pp. 6–7, S12), the agent observes i.i.d. draws $y_1, y_2, \dots \sim P^*$ on a finite outcome space $Y$, has parameter space $\Theta \subset \mathbb{R}^d$, smooth positive prior $\mu_0$, and subjective distributions $Q_\theta \in \Delta(Y)$ sharing the support $Y^* := \{y : P^*(y) > 0\}$. The KL-minimizing set $\Theta^*$ splits into finitely many disjoint compact classes $\Theta_i^* = \{\theta \in \Theta^* : Q_\theta = Q_i\}$ ($i = 1, \dots, n$) with class learning coefficients $\lambda_i = \min_{\theta \in \Theta_i^*} \lambda(\theta)$.

Jin does not define "fractional posterior" in the paper. For an inverse temperature / fractional power sequence $\alpha_t \in (0, 1]$, the fractional posterior is:
$$\mu_t^{\alpha_t}(S) := \frac{Z_t^{\alpha_t}(S)}{Z_t^{\alpha_t}(\Theta)}, \qquad Z_t^{\alpha_t}(S) := \int_S \exp\!\left(\alpha_t \sum_{s=1}^t \log Q_\theta(y_s)\right) \mu_0(\theta)\,d\theta.$$

Factoring out the class distribution $Q_i$ on $\Theta_i$ (the fractional analogue of Jin's eq. (S3)):
$$Z_t^{\alpha_t}(\Theta_i) = \exp\!\left(\alpha_t L_t^{(i)}\right) Z_t^{(i), \alpha_t}(\Theta_i),$$
where $L_t^{(i)} := \sum_{s=1}^t \log \frac{Q_i(y_s)}{Q_1(y_s)}$ is a mean-zero i.i.d. random walk and
$$Z_t^{(i), \alpha_t}(\Theta_i) := \int_{\Theta_i} \exp\!\left(-\alpha_t t K_t^{(i)}(\theta)\right) \mu_0(\theta)\,d\theta$$
is the within-class marginal likelihood at effective sample size $s_t := \alpha_t t$.

Thus the posterior odds ratio between classes $j$ and $i$ is:
$$\log \frac{\mu_t^{\alpha_t}(\Theta_j)}{\mu_t^{\alpha_t}(\Theta_i)} = \alpha_t \bigl(L_t^{(j)} - L_t^{(i)}\bigr) + \log \frac{Z_t^{(j), \alpha_t}(\Theta_j)}{Z_t^{(i), \alpha_t}(\Theta_i)}.$$

### General theorem under Assumptions 1 and S.1

Let $\Theta_1, \dots, \Theta_n$ and $\epsilon_0 > 0$ be as in Jin's Lemma S.6 (p. S13–S14), and suppose $\alpha_t \in (0, 1]$ is a deterministic sequence with $s_t := \alpha_t t \to \infty$. Define the within-class fractional integral
$$Z_t^{(i), \alpha_t}(S) := \int_S \exp\!\left(-\alpha_t \sum_{s=1}^t f_i(y_s, \theta)\right) \mu_0(\theta)\,d\theta.$$
Notice that the empirical process $\xi_t^\gamma(u) = t^{-1/2}\sum_{s=1}^t (u^{\lfloor k_\gamma \rfloor} - a_\gamma(y_s, u))$ and the normalized deviation $\psi_t(\theta) = \sqrt{t}(K(\theta) - K_t(\theta))/\sqrt{K(\theta)}$ of Jin's Lemma S.5 (p. S7) do **not** depend on $\alpha_t$. In the chart $\gamma \in \Gamma^* \cap \Gamma^+$ for $E_i$, multiplying Jin's Theorem S.3 (p. S7) by $s_t = \alpha_t t$ gives:
$$s_t K_t^{(i)}(g(u)) = s_t u^{2k_\gamma} - \sqrt{\alpha_t}\sqrt{s_t}\, u^{\lceil k_\gamma \rceil} \xi_t^\gamma(u).$$
By AM–GM and $u^{\lceil k_\gamma \rceil} \le u^{k_\gamma}$ on $M_\gamma$:
$$s_t K_t^{(i)}(g(u)) \ge \frac{1}{2}\!\left(s_t u^{2k_\gamma} - \alpha_t \xi_t^\gamma(u)^2\right).$$
Since $\alpha_t \le 1$, Lemma S.5 gives $\alpha_t \|\xi_t^\gamma\|_\infty^2 \le 2 \Lambda^2 \log\log t$ eventually a.s. (and similarly for $\psi_t$). Applying Jin's Lemma S.4(a),(b) with $s_t$ in place of $t$ yields an a.s. finite random variable $\bar{C}$ such that, almost surely for all large $t$ and every $i \in \{1, \dots, n\}$:
$$(\log t)^{-\bar{C}} s_t^{-\lambda_i} \le Z_t^{(i), \alpha_t}(\Theta_i) \le (\log t)^{\bar{C}} s_t^{-\lambda_i}, \qquad Z_t^{\alpha_t}(\{K > \epsilon_0\}) \le e^{-s_t \epsilon_0 / 2} (\log t)^{\Lambda^2}.$$
Hence, using the exact factorization $Z_t^{\alpha_t}(\Theta_j) = e^{\alpha_t L_t^{(j)}} Z_t^{(j), \alpha_t}(\Theta_j)$:
$$\frac{Z_t^{\alpha_t}(\Theta_j)}{Z_t^{\alpha_t}(\Theta_i)} = \exp\!\left(\alpha_t(L_t^{(j)} - L_t^{(i)})\right) \frac{Z_t^{(j), \alpha_t}(\Theta_j)}{Z_t^{(i), \alpha_t}(\Theta_i)}.$$
This yields the complete dichotomy for Jin's general setting (Assumptions 1 and S.1):

1. **Reading 1 (fixed fractional power $\alpha_t \equiv \alpha \in (0, 1)$, or WBIC $\alpha_t = 1/\log t$):**
   For any $\alpha_t \in (0, 1]$ with $s_t = \alpha_t t \to \infty$ and $\lim_{t\to\infty} \frac{\log t}{\alpha_t \sqrt{t}} = 0$, Jin's proof of Corollary S.1(a) (p. S15–S16) goes through verbatim with $\kappa_t := (\max_j |\lambda_i - \lambda_j| + 2) \log t / \alpha_t$, since $\kappa_t / \sqrt{t} = O(\log t / (\alpha_t \sqrt{t})) \to 0$. Thus, if there are $n \ge 2$ classes, then for every class $i$ (regardless of $\lambda_i$), almost surely $\limsup_{t\to\infty} \mu_t^{\alpha_t}(N_\delta(\Theta_i^{**})) = 1$ and $\liminf_{t\to\infty} \mu_t^{\alpha_t}(N_\delta(\Theta_i^{**})) = 0$ for all small $\delta > 0$, and $\mu_t^{\alpha_t}$ does not converge weakly.
2. **Reading 2 (sufficiently decaying fractional power $\alpha_t \to 0$ with $s_t = \alpha_t t \to \infty$):**
   Suppose $\lim_{t\to\infty} \frac{\log\log t}{\log s_t} = 0$ and $\lim_{t\to\infty} \frac{\alpha_t \sqrt{t \log\log t}}{\log s_t} = 0$ (for example, $\alpha_t = t^{-\gamma}$ with $\gamma \in [1/2, 1)$). Let $\lambda_{\min} := \min_{1 \le i \le n} \lambda_i$ and $I_{\min} := \{i : \lambda_i = \lambda_{\min}\}$. For every $i \in I_{\min}$ and every $j \notin I_{\min}$, let $\Delta_j := \lambda_j - \lambda_{\min} > 0$. By the CLT/LIL on the bounded i.i.d. mean-zero walk $L_t^{(j)} - L_t^{(i)}$, almost surely for all large $t$:
   $$\frac{Z_t^{\alpha_t}(\Theta_j)}{Z_t^{\alpha_t}(\Theta_i)} \le (\log t)^{2\bar{C}} \exp\!\left(O(\alpha_t \sqrt{t \log\log t}) - \Delta_j \log s_t\right) \to 0,$$
   and $Z_t^{\alpha_t}(\{K > \epsilon_0\}) / Z_t^{\alpha_t}(\Theta_i) \le e^{-s_t \epsilon_0/2} (\log t)^{\Lambda^2 + \bar{C}} s_t^{\lambda_{\min}} \to 0$. Combined with Theorem 1(i) applied in each $E_i$ at effective sample size $s_t$, $\mu_t^{\alpha_t}(\bigcup_{i \in I_{\min}} \Theta_i^{**})$ concentrates almost surely on the classes with the smallest learning coefficient $\lambda_{\min}$ (and when $|I_{\min}| = 1$, $\mu_t^{\alpha_t}(N_\delta(\Theta_{i^*}^{**})) \to 1$ a.s.).

*(Note on formalization: our Lean 4 file `Main.lean` formalizes the explicit two-class environment in Sections 2–3 end-to-end, and `General.lean` formalizes the general fixed-power non-selection theorem below, without any path hypotheses or external lemmas of the paper.)*

### General fixed-power non-selection theorem (formalized in `General.lean`)

Let $Y$ be finite, $P^* \in \Delta(Y)$ with full support ($P^*(y) > 0$ for all $y$), $\Theta \subseteq \mathbb{R}^d$ (with sup norm $\|\cdot\|$) compact, convex, and with nonempty interior ($B_\infty(\theta_{\mathrm{int}}, r_{\mathrm{int}}) \subseteq \Theta$, $r_{\mathrm{int}} > 0$). Let $Q_\theta \in \Delta(Y)$ satisfy $Q_\theta(y) > 0$ on $\Theta$ and be $L$-Lipschitz in $\theta$ on $\Theta$ (hence bounded below by $q_{\min} > 0$). Let the prior density $\mu_0$ be measurable with $0 < c_\mu \le \mu_0(\theta) \le C_\mu$ on $\Theta$. Let $i, j$ be two KL-minimizing classes with representatives $\theta_i, \theta_j \in \Theta$, $Q_i := Q_{\theta_i} \ne Q_j := Q_{\theta_j}$, both minimizing $D_{\mathrm{KL}}(P^* \| Q_\theta)$ over $\Theta$, and assume Jin's renormalizability condition (Assumption S.1(iv)) on a measurable neighborhood $U_i \subseteq \Theta$ of class $i$:
$$\forall \theta \in U_i, \qquad \mathbb{E}_{P^*}[f_i(y, \theta)] \ge C_i \,\mathbb{E}_{P^*}[f_i(y, \theta)^2], \qquad f_i(y, \theta) := \log \frac{Q_i(y)}{Q_\theta(y)}.$$
Then for i.i.d. draws $Y_s \sim P^*$ and every fixed fractional power $\alpha > 0$, almost surely for every $\varepsilon > 0$ there exist infinitely many $t$ with $\mu_t^\alpha(U_i) < \varepsilon$ (in particular, $\mu_t^\alpha(U_i) \not\to 1$ a.s.).

**Proof:**
- **(a) Upper bound on $U_i$:** Let $N_y(t) := |\{s < t : Y_s = y\}|$ and $p_{\min} := \min_{y \in Y} P^*(y) > 0$. By Chernoff's bound with $u_t = 4\sqrt{t \log t}$ and Borel–Cantelli, almost surely for all large $t$ and all $y \in Y$, $|N_y(t) - t P^*(y)| \le 4\sqrt{t\log t}$. For any $\theta \in U_i$, write $m := \mathbb{E}_{P^*}[f_i(y, \theta)^2]$. Since $p_{\min} f_i(y, \theta)^2 \le P^*(y) f_i(y, \theta)^2 \le m$, we have $|f_i(y, \theta)| \le \sqrt{m / p_{\min}}$. By S.1(iv) and completing the square ($A x^2 - B x \ge -B^2/(4A)$):
  $$\sum_{s=0}^{t-1} f_i(Y_s, \theta) \ge t C_i m - 4 |Y| \sqrt{t\log t}\,\sqrt{m / p_{\min}} \ge -\frac{4 |Y|^2}{C_i p_{\min}} \log t =: -c_1 \log t$$
  uniformly in $\theta \in U_i$. Hence $Z_t^{(i),\alpha}(U_i) \le C_{\mathrm{up}} t^{\alpha c_1}$, where $C_{\mathrm{up}} := C_\mu\,\mathrm{Leb}(\Theta)$.
- **(b) Lower bound for class $j$:** Let $D := \sup_{\theta \in \Theta}\|\theta - \theta_j\| + 1$ and $s_t := \min(1, 1/(D t)) \in (0, 1]$. By convexity of $\Theta$, the cube $K_t := B_\infty((1 - s_t)\theta_j + s_t \theta_{\mathrm{int}}, s_t r_{\mathrm{int}})$ lies in $\Theta$ and has volume $(2 s_t r_{\mathrm{int}})^d \ge c_2 t^{-d}$. On $K_t$, $\|\theta - \theta_j\| \le (1 + r_{\mathrm{int}}/D)/t$, so $|f_j(y, \theta)| \le L(1 + r_{\mathrm{int}}/D)/(q_{\min} t) =: c_3/t$. Thus $\sum_{s < t} f_j(Y_s, \theta) \le c_3$ on $K_t$, giving $Z_t^{(j),\alpha}(\Theta) \ge e^{-\alpha c_3} c_\mu c_2 t^{-d} =: c_4 t^{-d}$.
- **(c) Odds bound:** Factoring out $Q_i$ on $U_i$ and $Q_j$ on $\Theta$ gives
  $$\mu_t^\alpha(U_i) = \frac{Z_t^\alpha(U_i)}{Z_t^\alpha(\Theta)} \le \frac{C_{\mathrm{up}}}{c_4} \exp\!\left(-\alpha W_t + (d + \alpha c_1)\log t\right),$$
  where $W_t := \sum_{s=0}^{t-1} X_s$ with $X_s := \log(Q_j(Y_s)/Q_i(Y_s))$. Because both $Q_i, Q_j$ minimize KL divergence to $P^*$, $\mathbb{E}[X_s] = 0$; because $Q_i \ne Q_j$ and $P^*$ has full support, $\sigma^2 := \mathbb{E}[X_s^2] > 0$; and $|X_s| \le B := \max_y |\log(Q_j(y)/Q_i(y))|$.
- **(d) One-sided block oscillation (no symmetry needed):** For any block $I$ of size $n \ge 1$ with sum $S_I = \sum_{s \in I} X_s$: $\mathbb{E}[S_I] = 0$, $\mathbb{E}[S_I^2] = n\sigma^2$, and by induction $\mathbb{E}[S_I^4] \le \kappa n^2$ where $\kappa := 3\sigma^4 + B^4$. Using $a^2 \le u a + u^{-2} a^4$ for all $a \ge 0, u > 0$ with $u = \sqrt{2\kappa/\sigma^2}\sqrt{n}$ gives $\mathbb{E}[|S_I|] \ge c_1'\sqrt{n}$, hence $\mathbb{E}[(S_I)_+] = \frac{1}{2}\mathbb{E}[|S_I|] \ge c_2'\sqrt{n}$ (since $\mathbb{E}[S_I] = 0$). Using $(S_I)_+ \le \frac{c_2'}{2}\sqrt{n}$ off $E = \{S_I \ge \frac{c_2'}{2}\sqrt{n}\}$ and $(S_I)_+ \le t S_I^2 + \frac{1}{4t}$ on $E$ with $t = c_2'/(4\sigma^2\sqrt{n})$ yields $P(S_I \ge \frac{c_2'}{2}\sqrt{n}) \ge (c_2')^2/(4\sigma^2) = \sigma^4/(128\kappa) > 0$. Applying the second Borel–Cantelli lemma on the disjoint blocks $I_k = [t_k, t_{k+1})$ with $t_k = 2^{4^k}$ and Chernoff's bound $|W_{t_k}| \le B t_k^{3/4} = o(\sqrt{t_{k+1}})$ gives $W_{t_{k+1}} \ge \frac{c_2'}{4}\sqrt{t_{k+1}}$ infinitely often a.s. Substituting into (c) yields $\mu_t^\alpha(U_i) < \varepsilon$ infinitely often a.s. for every $\varepsilon > 0$. $\square$

---

## 2. Explicit Two-Class Environment Satisfying Assumptions 1 and S.1

Define:
- $Y = \{0, 1, 2\}$, $P^* = \left(\tfrac{1}{3}, \tfrac{1}{3}, \tfrac{1}{3}\right)$.
- $\Theta = [-1, 1] \subset \mathbb{R}$ ($d = 1$), defined by $q_1(\theta) = 1 - \theta \ge 0$, $q_2(\theta) = 1 + \theta \ge 0$ on $\Theta^{(R)} = (-1 - \delta, 1 + \delta)$ for sufficiently small $\delta > 0$ (e.g., $\delta = 1/16$, on which $q_0, q_1, q_2$ remain strictly positive by continuity since $q_0, q_1 \ge 1/4$ and $q_2 \ge 1/16$ on $[-1, 1]$).
- $\mu_0 = \mathrm{Unif}([-1, 1])$ (constant strictly positive $C^\infty$ density $1/2$).
- Polynomial map $t(\theta) := 1 - \frac{1}{2}(1 - \theta)^2$ and $w(\theta) := 1 - t(\theta)^2$.
- Subjective distributions:
  $$q_0(\theta) = \tfrac{3}{8} + \tfrac{t(\theta)}{8} + \tfrac{3}{32} w(\theta), \qquad q_1(\theta) = \tfrac{3}{8} - \tfrac{t(\theta)}{8} + \tfrac{3}{32} w(\theta), \qquad q_2(\theta) = \tfrac{1}{4} - \tfrac{3}{16} w(\theta).$$

### Verification of Assumptions 1 and S.1

1. **Valid distributions and common support (Assumption 1(i)):**
   Clearly $q_0(\theta) + q_1(\theta) + q_2(\theta) = 1$ identically. For $\theta \in [-1, 1]$, we have $0 \le 1 - \theta \le 2$, hence $t(\theta) \in [-1, 1]$ and $w(\theta) \in [0, 1]$. Thus:
   $$q_0(\theta) \ge \tfrac{1}{4}, \qquad q_1(\theta) \ge \tfrac{1}{4}, \qquad q_2(\theta) \ge \tfrac{1}{16}.$$
   All three coordinates are strictly positive on $[-1, 1]$, matching the support of $P^*$.

2. **Exact product identity and KL-minimizing classes (Assumption S.1(i), (ii)):**
   Direct polynomial expansion gives:
   $$q_0(\theta) q_1(\theta) q_2(\theta) = \frac{1}{32} - \frac{1}{256}\left(\frac{1}{2} w + \frac{57}{16} w^2 + \frac{27}{64} w^3\right).$$
   Since $D_{\mathrm{KL}}(P^* \| Q_\theta) = -\log 3 - \frac{1}{3}\log(q_0 q_1 q_2)$, the minimum KL divergence is attained if and only if $w(\theta) = 0$, i.e., $t(\theta) \in \{-1, 1\}$, i.e., $\theta \in \{-1, 1\}$:
   - **Class 1:** $\Theta_1^* = \{1\}$, $Q_1 = \left(\tfrac{1}{2}, \tfrac{1}{4}, \tfrac{1}{4}\right)$.
   - **Class 2:** $\Theta_2^* = \{-1\}$, $Q_2 = \left(\tfrac{1}{4}, \tfrac{1}{2}, \tfrac{1}{4}\right)$.
   Both attain $D_{\mathrm{KL}}(P^* \| Q_i) = \frac{1}{3}\log(32/27) > 0$, so the model is misspecified with two distinct classes, and $K(\theta) = -\frac{1}{3}\log(32 q_0 q_1 q_2) \not\equiv 0$.

3. **Exact global bounds on $K(\theta)$ and local learning coefficients:**
   Set $u(w) := 1 - 32 q_0 q_1 q_2 = \frac{1}{8}(\frac{1}{2} w + \frac{57}{16} w^2 + \frac{27}{64} w^3)$. For $w \in [0, 1]$:
   $$\frac{1}{16} w \le u(w) \le \frac{287}{512} w \le \frac{3}{4} w.$$
   Using $u \le -\log(1 - u) \le \frac{u}{1 - u} \le 4u$ for $u \in [0, 3/4]$:
   $$\frac{1}{48} w(\theta) \le K(\theta) \le w(\theta) \qquad \forall \theta \in [-1, 1].$$
   - On $\Theta_1 := [0, 1]$: $t(\theta) \in [1/2, 1]$, so $w(\theta) = \frac{1}{2}(1-\theta)^2(1+t(\theta)) \in [\frac{3}{4}(1-\theta)^2, (1-\theta)^2]$, giving
     $$\frac{1}{64}(1 - \theta)^2 \le K(\theta) \le (1 - \theta)^2, \qquad \text{hence } \lambda_1 = \frac{1}{2}.$$
   - On $\Theta_2 := [-1, 0]$: $1 - t(\theta) \in [1/2, 2]$ and $1 + t(\theta) = \frac{1}{2}(1+\theta)(3-\theta) \in [\frac{3}{2}(1+\theta), 2(1+\theta)]$, so $w(\theta) \in [\frac{3}{4}(1+\theta), 4(1+\theta)]$, giving
     $$\frac{1}{64}(1 + \theta) \le K(\theta) \le 4(1 + \theta), \qquad \text{hence } \lambda_2 = 1.$$

4. **Analyticity and renormalizability (Assumption S.1(iii), (iv)):**
   Since $q_y(\theta)$ are polynomials with $q_y(\theta) \ge 1/16 > 0$ on $[-1, 1]$, they remain strictly positive on $\Theta^{(R)} = (-1 - \delta, 1 + \delta)$ for small $\delta > 0$ and have strictly positive real parts on a bounded open neighborhood $\Theta^{(C)} \subset \mathbb{C}$ of $\Theta^{(R)}$, so $f_1(y, \theta) = \log(Q_1(y)/q_y(\theta))$ extends holomorphically and is uniformly bounded on $\Theta^{(C)}$.
   Since $|\log(a/b)| \le |a - b| / \min(a, b)$ and $q_y(\theta), Q_i(y) \ge 1/16$:
   - On $\Theta_1 = [0, 1]$: $1 - t \le \frac{2}{3} w$, so $|q_y(\theta) - Q_1(y)| \le \frac{3}{16} w(\theta)$, hence $|f_1(y, \theta)| \le 3 w(\theta) \le 144 K(\theta)$.
   - On $\Theta_2 = [-1, 0]$: $1 + t \le 2 w$, so $|q_y(\theta) - Q_2(y)| \le \frac{11}{32} w(\theta)$, hence $|f_2(y, \theta)| \le \frac{11}{2} w(\theta) \le 264 K(\theta)$.
   In particular, $\mathbb{E}_{P^*}[f_i(y, \theta)^2] \le 264^2 K(\theta)^2 \le K(\theta)$ whenever $K(\theta) \le 264^{-2}$, verifying renormalizability (Assumption S.1(iv)).

---

## 3. Exact Posterior Bounds and Conclusions

For any data sequence $y_1, \dots, y_t \in \{0, 1, 2\}$, let $N_y(t) := |\{s \le t : y_s = y\}|$ be the empirical counts and $S_t := N_0(t) - N_1(t)$. Note that:
$$\log \frac{Q_1(y_s)}{Q_2(y_s)} = \begin{cases} +\log 2 & y_s = 0, \\ -\log 2 & y_s = 1, \\ 0 & y_s = 2, \end{cases}$$
so $L_t := \sum_{s=1}^t \log \frac{Q_1(y_s)}{Q_2(y_s)} = (\log 2) S_t$, where $S_t$ is a simple symmetric lazy random walk with i.i.d. uniform steps in $\{-1, 0, 1\}$.

### Lemma (Uniform within-class bounds)
Suppose $t \ge 1$, $\alpha > 0$ with $s := \alpha t \ge 1$, and $\left|\frac{N_y(t)}{t} - \frac{1}{3}\right| \le \frac{1}{1584}$ for all $y \in \{0, 1, 2\}$. Then for $i \in \{1, 2\}$ and all $\theta \in \Theta_i$:
$$\frac{1}{2} K(\theta) \le K_t^{(i)}(\theta) \le \frac{3}{2} K(\theta),$$
and consequently:
$$e^{-3/2} (\alpha t)^{-1/2} \le Z_t^{(1), \alpha}([0, 1]) \le 129 (\alpha t)^{-1/2},$$
$$e^{-6} (\alpha t)^{-1} \le Z_t^{(2), \alpha}([-1, 0]) \le 128 (\alpha t)^{-1}.$$

*Proof.* Since $|f_i(y, \theta)| \le 264 K(\theta)$ on $\Theta_i$,
$$\left|K_t^{(i)}(\theta) - K(\theta)\right| = \left|\sum_{y=0}^2 \left(\frac{N_y(t)}{t} - \frac{1}{3}\right) f_i(y, \theta)\right| \le 3 \cdot \frac{1}{1584} \cdot 264 K(\theta) = \frac{1}{2} K(\theta).$$
For $Z_t^{(1), \alpha}([0, 1])$, substitute $x = 1 - \theta \in [0, 1]$ and use $\frac{1}{128} x^2 \le K_t^{(1)}(1-x) \le \frac{3}{2} x^2$:
- Lower bound: restrict to $[0, s^{-1/2}] \subseteq [0, 1]$, where $e^{-\frac{3}{2} s x^2} \ge e^{-3/2}$, giving $\ge e^{-3/2} s^{-1/2}$.
- Upper bound: bound by $1$ on $[0, s^{-1/2}]$ and by $\frac{128}{s x^2}$ (via $e^{-u} \le u^{-1}$) on $[s^{-1/2}, 1]$, giving $\le s^{-1/2} + \frac{128}{s}(s^{1/2} - 1) \le 129 s^{-1/2}$.

For $Z_t^{(2), \alpha}([-1, 0])$, substitute $x = 1 + \theta \in [0, 1]$ and use $\frac{1}{128} x \le K_t^{(2)}(x-1) \le 6 x$:
- Lower bound: restrict to $[0, s^{-1}] \subseteq [0, 1]$, where $e^{-6 s x} \ge e^{-6}$, giving $\ge e^{-6} s^{-1}$.
- Upper bound: $\int_0^1 e^{-sx/128}\,dx = \frac{128(1 - e^{-s/128})}{s} \le 128 s^{-1}$. $\square$

### Corollary (Exact posterior odds bounds)
Under the hypotheses of the Lemma, writing $R_t := \mu_t^\alpha([-1, 0]) / \mu_t^\alpha([0, 1]) = Z_t^\alpha([-1, 0]) / Z_t^\alpha([0, 1])$:
$$\frac{e^{-6}}{129} \exp\!\left(-\alpha (\log 2) S_t\right) (\alpha t)^{-1/2} \le R_t \le 128 e^{3/2} \exp\!\left(-\alpha (\log 2) S_t\right) (\alpha t)^{-1/2}.$$

### Theorem (Both readings resolved)
Since $S_t$ is a symmetric lazy random walk with variance $2/3$ per step, by the Strong Law of Large Numbers $N_y(t)/t \to 1/3$ a.s. (so the Lemma holds eventually a.s. for any $\alpha_t$ with $\alpha_t t \to \infty$), and by the Law of the Iterated Logarithm:
$$\limsup_{t \to \infty} \frac{S_t}{\sqrt{\frac{4}{3} t \log\log t}} = +1, \qquad \liminf_{t \to \infty} \frac{S_t}{\sqrt{\frac{4}{3} t \log\log t}} = -1 \qquad \text{a.s.}$$

1. **Non-selection under fixed $\alpha \in (0, 1)$ (and WBIC $\alpha_t = 1/\log t$):**
   For any $\alpha_t > 0$ with $\alpha_t t \to \infty$ and $\lim_{t\to\infty} \frac{\log(\alpha_t t)}{\alpha_t \sqrt{t \log\log t}} = 0$ (which includes every fixed $\alpha \in (0, 1)$ and the WBIC schedule $\alpha_t = 1/\log t$), the random walk term dominates $\frac{1}{2}\log(\alpha_t t)$ in both directions infinitely often almost surely. Hence:
   $$\limsup_{t \to \infty} \mu_t^{\alpha_t}([0, 1]) = 1, \qquad \limsup_{t \to \infty} \mu_t^{\alpha_t}([-1, 0]) = 1,$$
   and $\liminf_{t \to \infty} \mu_t^{\alpha_t}(\Theta_i) = 0$ for both $i \in \{1, 2\}$ almost surely. The fractional posterior does not select between classes.

2. **Selection under sufficiently decaying $\alpha_t$:**
   For any $\alpha_t > 0$ with $\alpha_t t \to \infty$ and $\lim_{t\to\infty} \frac{\alpha_t \sqrt{t \log\log t}}{\log(\alpha_t t)} = 0$ (e.g., $\alpha_t = t^{-\gamma}$ with $\gamma \in [1/2, 1)$), the complexity term $\frac{1}{2}\log(\alpha_t t)$ strictly dominates $\alpha_t (\log 2)|S_t|$ eventually almost surely. Hence:
   $$\mu_t^{\alpha_t}([-1, 0]) \le R_t \to 0, \qquad \mu_t^{\alpha_t}([0, 1]) = \frac{1}{1 + R_t} \to 1 \qquad \text{a.s.}$$
   The fractional posterior selects the class $\Theta_1^* = \{1\}$ with the smaller learning coefficient $\lambda_1 = 1/2 < 1 = \lambda_2$.
