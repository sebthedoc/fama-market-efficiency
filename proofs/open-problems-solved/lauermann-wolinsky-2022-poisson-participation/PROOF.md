# Proof of the Lauermann and Wolinsky (2022) Poisson Conjecture (Section 5.2, p. 856)

## Statement and scope

We prove the Poisson state-dependent participation extension of **Theorem 1**, **Proposition 2**, and **Corollary 1** of Stephan Lauermann and Asher Wolinsky, *"A common-value auction with state-dependent participation"*, *Theoretical Economics* 17(2) (May 2022), 841-881 (DOI `10.3982/TE3733`), Section 5.2, printed p. 856.

**Assumptions** (identical to LW 2022, Section 2, pp. 844-846):
- Common value $v_\omega \in \{v_\ell, v_h\}$ with $0 \le v_\ell < v_h$; prior $\rho_\ell, \rho_h > 0$, $\rho_\ell + \rho_h = 1$; abbreviate $\rho := \rho_h/\rho_\ell$.
- Signals i.i.d. on $[\underline x, \bar x]$ given $\omega$, with atomless c.d.f. $G_\omega$ and strictly positive density $g_\omega$. Weak MLRP: $L(x) := g_h(x)/g_\ell(x)$ is nondecreasing and right-continuous, with $\bar g := L(\bar x) = \lim_{x \to \bar x} L(x)$ and $m := L(\underline x)$, satisfying
  $$0 < m < 1 < \bar g < \infty.$$
- Bid space $P_\Delta := [0, v_\ell] \cup \{v_\ell + \Delta, v_\ell + 2\Delta, \dots, v_h\}$ for $\Delta > 0$, and $P_0 := [0, v_h]$.
- First-price sealed-bid auction, uniform random tie-breaking, winner pays own bid $p$ and receives $v_\omega - p$, losers receive $0$.
- Strategies are symmetric and pure: $\beta : [\underline x, \bar x] \to P_\Delta$.

**Poisson participation model** (size-biased solicitation belief, standard for Poisson games and as in Lauermann and Speit 2019, 2023):
- In state $\omega \in \{\ell, h\}$, the number of bidders is $\mathrm{Poisson}(\mu_\omega)$ with $\mu_\omega > 0$.
- Conditional on being solicited (`sol`) and observing signal $x$, a bidder's posterior is
  $$\Pr[\omega \mid x, \text{sol}; \mu] = \frac{\rho_\omega g_\omega(x)\mu_\omega}{\rho_\ell g_\ell(x)\mu_\ell + \rho_h g_h(x)\mu_h},$$
  and the number of other bidders she faces is $\mathrm{Poisson}(\mu_\omega)$.
- For a symmetric pure strategy $\beta : [\underline x, \bar x] \to P_\Delta$, define
  $$G_\omega^-(b) := G_\omega(\{x : \beta(x) < b\}), \qquad G_\omega^+(b) := G_\omega(\{x : \beta(x) \le b\}),$$
  $$Q_\omega^\pm(b) := \mu_\omega(1 - G_\omega^\pm(b)), \qquad q_\omega^\pm(b) := e^{-Q_\omega^\pm(b)}.$$
  Then $0 \le Q_\omega^+(b) \le Q_\omega^-(b) \le \mu_\omega$ and $0 < q_\omega^-(b) \le q_\omega^+(b) \le 1$. Because the numbers of rivals bidding $> b$ and $= b$ are independent Poisson variables with means $Q_\omega^+(b)$ and $x_\omega := Q_\omega^-(b) - Q_\omega^+(b)$, the exact probability of winning with bid $b$ in state $\omega$ is
  $$\pi_\omega(b; \beta, \mu_\omega) = \begin{cases} q_\omega^+(b) & \text{if } G_\omega^+(b) = G_\omega^-(b), \\[4pt] \dfrac{q_\omega^+(b) - q_\omega^-(b)}{Q_\omega^-(b) - Q_\omega^+(b)} & \text{if } G_\omega^+(b) > G_\omega^-(b). \end{cases} \tag{P1}$$
  (This is the exact Poisson counterpart of LW 2022 eq. (27).)
- Expected payoff:
  $$U(b \mid x, \text{sol}; \beta, \mu) = \frac{\rho_\ell g_\ell(x)\mu_\ell \pi_\ell(b)(v_\ell - b) + \rho_h g_h(x)\mu_h \pi_h(b)(v_h - b)}{\rho_\ell g_\ell(x)\mu_\ell + \rho_h g_h(x)\mu_h}. \tag{P2}$$
- Winning-bid c.d.f. (probability all bids are $\le p$; differs from conditioning on at least one arrival by $e^{-\mu_\omega^k} \to 0$):
  $$F_\omega^k(p) := \exp\!\big(-\mu_\omega^k(1 - G_\omega(\{x : \beta^k(x) \le p\}))\big).$$
- Sequences: $\min\{\mu_\ell^k, \mu_h^k\} \to \infty$ and $\lim_{k \to \infty} \mu_h^k/\mu_\ell^k = r \in [0, \infty]$. Set $\lambda := \bar g r \in [0, \infty]$,
  $$E[v] := \rho_\ell v_\ell + \rho_h v_h, \qquad E[v \mid \bar x, \text{sol}] := \frac{v_\ell + \rho \lambda v_h}{1 + \rho \lambda}$$
  (with $E[v \mid \bar x, \text{sol}] = v_\ell$ if $r = 0$, and $v_h$ if $r = \infty$).

**Main Theorem (Poisson Theorem 1, Proposition 2, and Corollary 1).**
1. **Characterization ($\Delta_k \ge 0$, $\Delta_k \to 0$):** For every sequence $(\mu^k, \Delta_k)$ with $\Delta_k \ge 0$, $\Delta_k \to 0$, $\min\{\mu_\ell^k, \mu_h^k\} \to \infty$, and $\mu_h^k/\mu_\ell^k \to r \in [0, \infty]$, and every corresponding sequence of symmetric pure bidding equilibria $\beta^k$ on $P_{\Delta_k}$:
   - **(i) If $\bar g r > 1$:** $\lim F_\omega^k(p) = \Omega_\omega(p \mid r)$ pointwise, where for $r < \infty$,
     $$\Omega_\ell(p \mid r) = \begin{cases} 1 & p \ge E[v \mid \bar x, \text{sol}], \\ \left(\frac{1}{\rho \bar g r}\frac{p - v_\ell}{v_h - p}\right)^{\frac{1}{\bar g r - 1}} & v_\ell < p \le E[v \mid \bar x, \text{sol}], \\ 0 & p \le v_\ell, \end{cases} \qquad \Omega_h(\cdot \mid r) = [\Omega_\ell(\cdot \mid r)]^{\bar g r},$$
     and for $r = \infty$, $F_\ell^k \to \delta_{v_\ell}$ and $F_h^k \to \delta_{v_h}$.
   - **(ii)(a) If $\bar g r < 1$:** There exists a sequence $\hat b^k \in P_{\Delta_k}$ such that
     $$\lim \big[F_\omega^k(\hat b^k + \Delta_k) - F_\omega^k(\hat b^k - \Delta_k)\big] = 1 \quad (\omega \in \{\ell, h\})$$
     (read as $F_\omega^k(\hat b^k) - F_\omega^k(\hat b^k - 0) \to 1$ when $\Delta_k = 0$), with $E[v \mid \bar x, \text{sol}] \le \liminf \hat b^k$ and $\limsup \hat b^k \le E[v]$.
   - **(iii) If $\bar g r = 1$:** $\lim F_\omega^k(p)$ has mass $1$ on $E[v]$ for both $\omega \in \{\ell, h\}$.
   - **Revenue (Corollary P4):** If $\bar g r > 1$, then $E[p \mid \ell] < E[v] < E[p \mid h]$ and $\rho_\ell E[p \mid \ell] + \rho_h E[p \mid h] = E[v]$ (including $r = \infty$, where $E[p \mid \ell] = v_\ell$ and $E[p \mid h] = v_h$). If $\bar g r < 1$, then $\lim (E^k[p \mid h] - E^k[p \mid \ell]) = 0$ and $\limsup E^k[p \mid \omega] \le E[v]$.
2. **Additional results on existence and (ii)(b) ($\Delta_k > 0$, $\Delta_k \to 0$):**
   *(In LW 2022, Proposition 2 states that "the characterization results of Theorem 1" are items (i), (ii)(a), and (iii), and Section 5.2 notes that existence is not guaranteed under full-support uncertainty. Thus items (i), (ii)(a), and (iii) are the whole of the conjecture; the existence and (ii)(b) statements below are additions of ours.)*
   - When $v_\ell = 0$, $P_{\Delta_k}$ is finite and single crossing holds on the entire grid: a symmetric monotone pure equilibrium exists for every $k$ by Athey (2001), and for $\bar g r < 1$ and every $\hat b \in (E[v \mid \bar x, \text{sol}], E[v])$, the $\Sigma_k(\hat b_k, \varepsilon_k)$ Kakutani construction yields a sequence of uncapped equilibria satisfying $\lim [F_\omega^k(\hat b_k) - F_\omega^k(\hat b_k - \Delta_k)] = 1$.
   - When $v_\ell > 0$, the exact same existence and (ii)(b) conclusions hold on the reserve-price grid $P_{\Delta_k}' := \{v_\ell, v_\ell + \Delta_k, \dots, v_h\}$. Both unconditional pure-equilibrium existence on the non-single-crossing continuum $[0, v_\ell)$ for fixed finite $\mu$ and immunity of the (ii)(b) equilibrium to deviations into $[0, v_\ell)$ when $v_\ell > 0$ are outside Athey (2001) and are not claimed here.

*(Attribution to prior work: Lauermann and Speit (2019, CRC TR 224 DP 136, Section 6.1 and Appendix B) study the state-dependent Poisson model with a fixed ratio $l = \eta_h/\eta_\ell$ and a reserve price at $v_\ell$ (dropped only for $l \le 1$ in Lemma 12). They characterize bidding strategies when a neutral signal exists and prove existence of one pooling equilibrium when $\bar g l < 1$, but do not derive $\Omega_\omega(p \mid r)$, do not show that every sequence of equilibria pools when $\bar g r < 1$, and do not treat $\bar g r = 1$, $r = 0$, or $r = \infty$.)*

---

## 1. Partial single crossing and monotonicity above $v_\ell$

**Lemma P1.** Fix $\mu_\ell, \mu_h > 0$, $v_\ell \ge 0$, and any symmetric pure strategy $\beta : [\underline x, \bar x] \to P_\Delta$. Let $b' > b$ with $b' \ge v_\ell$. If $U(b' \mid x, \text{sol}) \ge U(b \mid x, \text{sol})$, then $U(b' \mid x', \text{sol}) \ge U(b \mid x', \text{sol})$ for all $x' > x$, strictly whenever $L(x') > L(x)$.

*Proof.* Clearing the strictly positive denominator $\rho_\ell g_\ell(x)\mu_\ell + \rho_h g_h(x)\mu_h$ in (P2), $U(b' \mid x, \text{sol}) \ge U(b \mid x, \text{sol})$ is equivalent to
$$\rho \frac{\mu_h}{\mu_\ell} L(x)\, D_h \ge D_\ell,$$
where
$$D_h := \pi_h(b')(v_h - b') - \pi_h(b)(v_h - b), \qquad D_\ell := \pi_\ell(b)(v_\ell - b) - \pi_\ell(b')(v_\ell - b').$$
If $b < v_\ell \le b'$, then $\pi_\ell(b) \ge e^{-\mu_\ell} > 0$, $v_\ell - b > 0$, and $-\pi_\ell(b')(v_\ell - b') = \pi_\ell(b')(b' - v_\ell) \ge 0$, so $D_\ell > 0$. If $v_\ell \le b < b'$, then $\pi_\ell(b') \ge \pi_\ell(b) > 0$ and $b' - v_\ell > b - v_\ell \ge 0$, so again $D_\ell = \pi_\ell(b')(b' - v_\ell) - \pi_\ell(b)(b - v_\ell) > 0$. In both cases $D_h > 0$. Since $L$ is nondecreasing, for every $x' > x$,
$$\rho \frac{\mu_h}{\mu_\ell} L(x')\, D_h \ge \rho \frac{\mu_h}{\mu_\ell} L(x)\, D_h \ge D_\ell,$$
with strict inequality whenever $L(x') > L(x)$. $\square$

**Corollary P1.** For any symmetric pure equilibrium $\beta$ of $\Gamma_P(\mu, \Delta)$, there exists an equivalent equilibrium $\tilde\beta$ (same joint distribution of bids and states) and a threshold $x_0 \in [\underline x, \bar x]$ such that $\tilde\beta(x) < v_\ell$ for all $x < x_0$, $\tilde\beta(x) \ge v_\ell$ for all $x > x_0$, and $\tilde\beta$ is weakly increasing on $(x_0, \bar x]$. When $v_\ell = 0$, $\tilde\beta$ is weakly increasing on $[\underline x, \bar x]$.

*Proof.* By Lemma P1, if $\beta(x) \ge v_\ell$ and $x' > x$ with $L(x') > L(x)$, then $\beta(x') \ge \beta(x) \ge v_\ell$. On any interval where $L$ is constant, all signals share the same posterior and best responses, so reordering bids in increasing order preserves equilibrium and the joint distribution of bids and states. $\square$

---

## 2. Exact Poisson tail relation and zero profit

**Lemma P2.** Let $\min\{\mu_\ell^k, \mu_h^k\} \to \infty$, $\mu_h^k/\mu_\ell^k \to r \in [0, \infty]$, and $(x^k)$ be any sequence in $[\underline x, \bar x]$. Set $q_\omega^k := \exp(-\mu_\omega^k(1 - G_\omega(x^k)))$.
1. If $r \in (0, \infty)$ and $\lim q_\ell^k = q \in [0, 1]$, then $\lim q_h^k = q^{\bar g r}$.
2. If $r = 0$ and $\lim q_\ell^k = q \in (0, 1]$, then $\lim q_h^k = 1$.
3. If $r = \infty$ and $\lim q_h^k = q \in (0, 1]$, then $\lim q_\ell^k = 1$.

*Proof.* Set $Q_\omega^k := \mu_\omega^k(1 - G_\omega(x^k)) = -\ln q_\omega^k$.
1. If $q = 0$, then $Q_\ell^k \to \infty$. Since $L \ge m > 0$, $Q_h^k \ge m(\mu_h^k/\mu_\ell^k) Q_\ell^k \to \infty$, so $q_h^k \to 0 = 0^{\bar g r}$. If $q \in (0, 1]$, then $Q_\ell^k \to -\ln q < \infty$, so $1 - G_\ell(x^k) \to 0$ and $x^k \to \bar x$. Since $\lim_{x\to\bar x} L(x) = \bar g$, we have $(1 - G_h(x^k))/(1 - G_\ell(x^k)) \to \bar g$. Hence $Q_h^k = (\mu_h^k/\mu_\ell^k)\frac{1-G_h(x^k)}{1-G_\ell(x^k)} Q_\ell^k \to \bar g r (-\ln q)$, so $q_h^k \to q^{\bar g r}$.
2. If $r = 0$ and $q \in (0, 1]$, then $Q_\ell^k$ is bounded, so $Q_h^k \le \bar g (\mu_h^k/\mu_\ell^k) Q_\ell^k \to 0$ and $q_h^k \to 1$.
3. If $r = \infty$ and $q \in (0, 1]$, then $Q_h^k$ is bounded, so $Q_\ell^k \le m^{-1}(\mu_\ell^k/\mu_h^k) Q_h^k \to 0$ and $q_\ell^k \to 1$. $\square$

**Lemma P3 (Exact Poisson zero profit, with state-normalized forms).** Let $R := \mu_h/\mu_\ell$, and define
$$W_h(b \mid x) := \pi_h(b)(v_h - b) + \frac{\pi_\ell(b)(v_\ell - b)}{\rho L(x) R}, \qquad W_\ell(b \mid x) := \pi_\ell(b)(v_\ell - b) + \rho L(x) R\,\pi_h(b)(v_h - b).$$
1. For every $\varepsilon > 0$, there exists $M(\varepsilon)$ such that whenever $\min\{\mu_\ell, \mu_h\} \ge M(\varepsilon)$, every symmetric pure equilibrium $\beta$ of $\Gamma_P(\mu, \Delta)$ (for any $\Delta \ge 0$, without monotonicity or reserve price) satisfies $U(\beta(x) \mid x, \text{sol}; \beta, \mu) < \varepsilon$ for all $x \in [\underline x, \bar x]$.
2. *(State-$h$ normalization)* For every $\varepsilon > 0$, there exists $M_h(\varepsilon)$ such that whenever $\mu_h \ge M_h(\varepsilon)$, every symmetric pure equilibrium $\beta$ satisfies $W_h(\beta(\bar x) \mid \bar x) < \varepsilon$ (and hence $W_h(b \mid \bar x) < \varepsilon$ for every $b \in P_\Delta$).
3. *(State-$\ell$ normalization)* For every $c > 0$, there exists $M_\ell(c, \alpha)$ such that whenever $\mu_\ell \ge M_\ell(c, \alpha)$, every symmetric pure equilibrium $\beta$ satisfies $F_\ell(v_\ell - c) < \alpha$.

*Proof.* First, for any $\beta$ and $\omega$, the ex-ante win probability of a solicited bidder is
$$\int_{\underline x}^{\bar x} \pi_\omega(\beta(x); \beta, \mu_\omega)\,dG_\omega(x) = E_{K \sim \mathrm{Poisson}(\mu_\omega)}\!\left[\frac{1}{K+1}\right] = \frac{1 - e^{-\mu_\omega}}{\mu_\omega} \le \frac{1}{\mu_\omega}.$$
(1) Writing $p_h(x) := \Pr[h \mid x, \text{sol}; \mu] = \frac{L(x) c}{1 + L(x) c}$ with $c := \rho R \in (0, \infty)$, for any $x, x' \in [\underline x, \bar x]$ we have
$$|p_h(x') - p_h(x)| = \frac{c |L(x') - L(x)|}{(1 + L(x') c)(1 + L(x) c)} \le \frac{|L(x') - L(x)|}{L(x)} \le \frac{|L(x') - L(x)|}{m},$$
uniformly over all $\mu_\ell, \mu_h > 0$. Since $|U(b \mid x', \text{sol}) - U(b \mid x, \text{sol})| \le v_h |p_h(x') - p_h(x)|$ for all $b \in [0, v_h]$, choose $\delta := \frac{\varepsilon m}{2 v_h}$. Because $L$ is nondecreasing and bounded on $[\underline x, \bar x]$, there exists a finite partition $\underline x = t_0 < t_1 < \dots < t_K = \bar x$ such that $L(t_j^-) - L(t_{j-1}) \le \delta$ for every $j = 1, \dots, K$.

Now suppose $U(\beta(x) \mid x, \text{sol}) \ge \varepsilon$ for some $x \in [\underline x, \bar x]$. If $x < \bar x$, pick the unique $j$ with $x \in [t_{j-1}, t_j)$; by monotonicity and right-continuity of $L$, every $x' \in [t_{j-1}, t_j)$ satisfies $|L(x') - L(x)| \le \delta$ and hence $|U(\beta(x) \mid x', \text{sol}) - U(\beta(x) \mid x, \text{sol})| \le \varepsilon/2$. (If $x = \bar x$, use a final interval $(t_{K-1}, \bar x]$ with $L(\bar x) - L(t_{K-1}^+) \le \delta$, since $\lim_{x' \to \bar x} L(x') = L(\bar x)$.) By optimality of $\beta(x')$,
$$U(\beta(x') \mid x', \text{sol}) \ge U(\beta(x) \mid x', \text{sol}) \ge \varepsilon/2 \qquad \forall x' \in I_j := [t_{j-1}, t_j).$$
Multiplying by the positive denominator $\rho_\ell g_\ell(x')\mu_\ell + \rho_h g_h(x')\mu_h$ and integrating over $I_j$ yields
$$\frac{\varepsilon}{2} \sum_\omega \rho_\omega \mu_\omega G_\omega(I_j) \le \sum_\omega \rho_\omega \mu_\omega \int_{I_j} \pi_\omega(\beta(x'))(v_\omega - \beta(x'))\,dG_\omega(x') \le \sum_\omega \rho_\omega \mu_\omega v_\omega \cdot \frac{1}{\mu_\omega} = E[v].$$
Since $\sum_\omega \rho_\omega \mu_\omega G_\omega(I_j) \ge \min_\omega \mu_\omega G_\omega(I_j)$, setting
$$M(\varepsilon) := \frac{2 E[v]}{\varepsilon \min_{1 \le j \le K,\, \omega \in \{\ell, h\}} G_\omega(I_j)} + 1 < \infty$$
gives a contradiction whenever $\min\{\mu_\ell, \mu_h\} \ge M(\varepsilon)$.

(2) Suppose $W_h(\beta(\bar x) \mid \bar x) \ge \varepsilon$. Since $\lim_{x' \to \bar x} L(x') = \bar g$, pick $t \in (\underline x, \bar x)$ so close to $\bar x$ that $\bar g / L(t^+) \le 1 + \frac{\varepsilon}{2 v_h}$. For every $x' \in (t, \bar x]$,
$$W_h(\beta(\bar x) \mid x') = \pi_h(\beta(\bar x))(v_h - \beta(\bar x)) + \frac{\bar g}{L(x')}\frac{\pi_\ell(\beta(\bar x))(v_\ell - \beta(\bar x))}{\rho \bar g R}.$$
If $\beta(\bar x) < v_\ell$, both terms are $\ge 0$ and $\bar g / L(x') \ge 1$, so $W_h(\beta(\bar x) \mid x') \ge W_h(\beta(\bar x) \mid \bar x) \ge \varepsilon$. If $\beta(\bar x) \ge v_\ell$, write $\frac{\bar g}{L(x')} = 1 + \eta(x')$ with $0 \le \eta(x') \le \frac{\varepsilon}{2 v_h}$; since $W_h(\beta(\bar x) \mid \bar x) \ge 0$ implies $\frac{\pi_\ell(\beta(\bar x))(\beta(\bar x) - v_\ell)}{\rho \bar g R} \le \pi_h(\beta(\bar x))(v_h - \beta(\bar x)) \le v_h$, we obtain
$$W_h(\beta(\bar x) \mid x') \ge W_h(\beta(\bar x) \mid \bar x) - \eta(x') v_h \ge \varepsilon - \frac{\varepsilon}{2} = \frac{\varepsilon}{2}.$$
By optimality of $\beta(x')$, $W_h(\beta(x') \mid x') \ge \varepsilon/2$ for all $x' \in (t, \bar x]$. Multiplying by $\rho_h \mu_h g_h(x')$ and integrating over $(t, \bar x]$ gives
$$\frac{\varepsilon}{2}\,\rho_h \mu_h (1 - G_h(t)) \le \sum_\omega \rho_\omega \mu_\omega \int_t^{\bar x} \pi_\omega(\beta(x'))(v_\omega - \beta(x'))\,dG_\omega(x') \le E[v],$$
a contradiction whenever $\mu_h \ge M_h(\varepsilon) := \frac{2 E[v]}{\varepsilon \rho_h (1 - G_h(t))} + 1$.

(3) Suppose $F_\ell(v_\ell - c) \ge \alpha > 0$. Bidding $b_0 := v_\ell - c/2$ strictly beats all bids in $[0, v_\ell - c]$, so $\pi_\ell(b_0) \ge F_\ell(v_\ell - c) \ge \alpha$. Since $v_h - b_0 > 0$ and $v_\ell - b_0 = c/2 > 0$, every signal $x \in [\underline x, \bar x]$ satisfies
$$W_\ell(\beta(x) \mid x) \ge W_\ell(b_0 \mid x) \ge \pi_\ell(b_0)(v_\ell - b_0) \ge \frac{\alpha c}{2}.$$
Multiplying by $\rho_\ell \mu_\ell g_\ell(x)$ and integrating over $[\underline x, \bar x]$ gives $\frac{\alpha c}{2}\rho_\ell \mu_\ell \le E[v]$, a contradiction whenever $\mu_\ell \ge M_\ell(c, \alpha) := \frac{2 E[v]}{\alpha c \rho_\ell} + 1$. $\square$

**Corollary P3.** Let $\min\{\mu_\ell^k, \mu_h^k\} \to \infty$, $\mu_h^k/\mu_\ell^k \to r \in [0, \infty]$, and $(\beta^k)$ be a sequence of symmetric pure equilibria of $\Gamma_P(\mu^k, \Delta_k)$.
1. $\lim \sup_{x \in [\underline x, \bar x]} U^k(\beta^k(x) \mid x, \text{sol}) = 0$.
2. For any sequence $(b^k)$ with $\lim \pi_\omega^k(b^k) > 0$ for some $\omega$ (when $r \in (0, \infty)$), or for $\omega = \ell$ (when $r = 0$), or for $\omega = h$ (when $r = \infty$), and any sequence $(x^k)$:
   $$\lim E^k[v \mid x^k, \text{sol}, \text{win at } b^k] \le \lim b^k$$
   along any convergent subsequence.
3. If in addition $b^k = \beta^k(x^k)$, then $\lim \beta^k(x^k) = \lim E^k[v \mid x^k, \text{sol}, \text{win at } \beta^k(x^k)]$.

*Proof.* When $r \in (0, \infty)$, by (P1) $\lim \pi_\ell^k(b^k) > 0$ implies $\lim q_\ell^{k,+}(b^k) > 0$ and $Q_\ell^{k,-}(b^k) - Q_\ell^{k,+}(b^k) = O(1)$, which by Lemma P2 implies $\lim q_h^{k,+}(b^k) > 0$ and $Q_h^{k,-}(b^k) - Q_h^{k,+}(b^k) = O(1)$, hence $\lim \pi_h^k(b^k) > 0$ (and conversely). Thus $\lim \Pr^k[\text{win at } b^k \mid x^k, \text{sol}] > 0$ in every case listed. Part (2) follows from (1), and part (3) follows from (2) together with individual rationality $\beta^k(x^k) \le E^k[v \mid x^k, \text{sol}, \text{win at } \beta^k(x^k)]$. $\square$

---

## 3. Core Poisson inequalities: Lemmas P4 and P5

By Corollary P1, assume without loss that each $\beta^k$ is nondecreasing on $(x_0^k, \bar x]$ with $\beta^k(x) < v_\ell$ for $x < x_0^k$ and $\beta^k(x) \ge v_\ell$ for $x > x_0^k$.

**Lemma P4 (Low ratio, $\bar g r \in (0, 1)$).** Let $\min\{\mu_\ell^k, \mu_h^k\} \to \infty$, $\mu_h^k/\mu_\ell^k \to r \in (0, \infty)$ with $\lambda := \bar g r \in (0, 1)$, and let $(\beta^k)$ be a sequence of symmetric pure strategies. If $(b^k)$ satisfies $b^k < \beta^k(\bar x)$ for all $k$ and $\lim \pi_\ell^k(b^k) \in (0, 1)$, then (along any convergent subsequence)
$$\lim E^k[v \mid \bar x, \text{sol}, \text{win at } b^k] > \lim E^k[v \mid \bar x, \text{sol}, \text{win at } \beta^k(\bar x)].$$

*Proof.* Set $q_\pm := \lim q_\ell^{k,\pm}(b^k)$ along a subsequence. Since $\lim \pi_\ell^k(b^k) \in (0, 1)$, we have $q_+ \in (0, 1]$, $q_- \in (0, q_+]$, and $q_- < 1$. By Lemma P2, $\lim q_h^{k,\pm}(b^k) = q_\pm^\lambda$, and since $Q_\ell^{k,\pm}(b^k)$ are finite, both atom endpoints converge to $\bar x$, so $(G_h^+ - G_h^-)/(G_\ell^+ - G_\ell^-) \to \bar g$.
- If $q_- = q_+ \in (0, 1)$, then $\lim \pi_h^k(b^k)/\pi_\ell^k(b^k) = q_+^{\lambda - 1}$.
- If $q_- < q_+ \le 1$, then setting $Q := q_-/q_+ \in (0, 1)$,
  $$\lim \frac{\pi_h^k(b^k)}{\pi_\ell^k(b^k)} = \frac{q_+^\lambda - q_-^\lambda}{\lambda(q_+ - q_-)} = q_+^{\lambda - 1} \frac{1 - Q^\lambda}{\lambda(1 - Q)} > q_+^{\lambda - 1},$$
  because for $\lambda \in (0, 1)$, $f(Q) := Q^\lambda - \lambda Q + \lambda$ satisfies $f'(Q) = \lambda(Q^{\lambda - 1} - 1) > 0$ on $(0, 1)$ and $f(1) = 1$, so $1 - Q^\lambda > \lambda(1 - Q)$.

Now consider $\beta^k(\bar x) > b^k$, and set $\bar q_- := \lim q_\ell^{k,-}(\beta^k(\bar x)) \ge q_+$. Note $q_\omega^{k,+}(\beta^k(\bar x)) = 1$ for all $k$.
- If $\bar q_- = 1$, then $\lim \pi_h^k(\beta^k(\bar x))/\pi_\ell^k(\beta^k(\bar x)) = 1 \le q_+^{\lambda - 1}$ (strict if $q_+ < 1$).
- If $\bar q_- \in (0, 1)$, then setting $t := 1/\bar q_- > 1$, the function $f(t) = t^\lambda - \lambda t + \lambda$ satisfies $f'(t) = \lambda(t^{\lambda - 1} - 1) < 0$ on $(1, \infty)$ and $f(1) = 1$, so $t^\lambda - \lambda t + \lambda < 1$, which rearranges to
  $$\lim \frac{\pi_h^k(\beta^k(\bar x))}{\pi_\ell^k(\beta^k(\bar x))} = \frac{1 - \bar q_-^\lambda}{\lambda(1 - \bar q_-)} < \bar q_-^{\lambda - 1} \le q_+^{\lambda - 1}.$$

In every combination of subcases (whether $q_- = q_+$ or $q_- < q_+$, and whether $\bar q_- = 1$ or $\bar q_- < 1$), at least one inequality is strict, yielding $\lim \pi_h^k(b^k)/\pi_\ell^k(b^k) > \lim \pi_h^k(\beta^k(\bar x))/\pi_\ell^k(\beta^k(\bar x))$. Since $E[v \mid \bar x, \text{sol}, \text{win at } b]$ is strictly increasing in $\pi_h(b)/\pi_\ell(b)$, the lemma follows. $\square$

**Lemma P5 (High ratio, $\bar g r \in (1, \infty)$).** Let $\min\{\mu_\ell^k, \mu_h^k\} \to \infty$, $\mu_h^k/\mu_\ell^k \to r \in (0, \infty)$ with $\lambda := \bar g r > 1$, and let $(\beta^k)$ be a sequence of symmetric pure equilibria on $P_{\Delta_k}$ ($\Delta_k \ge 0$). If $(b^k)$ is a sequence of nonvanishing atoms with $q_+ := \lim q_\ell^{k,+}(b^k) > \lim q_\ell^{k,-}(b^k) =: q_-$, and $x_\pm^k$ are the endpoints of the atom at $b^k$, then
$$\lim \frac{g_h(x_-^k)}{g_\ell(x_-^k)}\,\frac{\pi_h^k(b^k)}{\pi_\ell^k(b^k)} < \bar g\, q_+^{\lambda - 1} = \lim \frac{g_h(x_+^k)}{g_\ell(x_+^k)}\,\frac{q_h^{k,+}(b^k)}{q_\ell^{k,+}(b^k)}.$$

*Proof.* Any atom at $b^k < v_\ell$ is impossible (outbidding by a small $\varepsilon > 0$ with $b^k + \varepsilon < v_\ell$ jumps winning probability discretely at vanishing cost, earning strictly positive gain in both states). By Corollary P1, the atom at $b^k \ge v_\ell$ is an interval $[x_-^k, x_+^k]$. Since $q_+ > 0$, we have $x_+^k \to \bar x$ and $L(x_+^k) \to \bar g$. By weak MLRP, $L(x_-^k)\frac{G_\ell(x_+^k) - G_\ell(x_-^k)}{G_h(x_+^k) - G_h(x_-^k)} \le 1$. Together with (P1) and Lemma P2,
$$\lim L(x_-^k)\,\frac{\pi_h^k(b^k)}{\pi_\ell^k(b^k)} \le \bar g \cdot \frac{q_+^\lambda - q_-^\lambda}{\lambda(q_+ - q_-)} = \bar g\, q_+^{\lambda - 1}\,\frac{1 - Q^\lambda}{\lambda(1 - Q)},$$
where $Q := q_-/q_+ \in [0, 1)$. For $\lambda > 1$, $f(Q) := Q^\lambda - \lambda Q + \lambda$ satisfies $f'(Q) = \lambda(Q^{\lambda - 1} - 1) < 0$ on $(0, 1)$ and $f(1) = 1$, so $f(Q) > 1$ on $[0, 1)$, i.e., $\frac{1 - Q^\lambda}{\lambda(1 - Q)} < 1$. The strict inequality follows. $\square$

---

## 4. Proof of the Main Theorem

First observe that by Lemma P3(2), bidding $v_\ell$ at $\bar x$ gives $W_h(\beta^k(\bar x) \mid \bar x) \ge W_h(v_\ell \mid \bar x) \ge F_h^k(v_\ell^-)(v_h - v_\ell)$, so $\lim_{k \to \infty} F_h^k(v_\ell^-) = 0$ for every $r \in [0, \infty]$. For every $r < \infty$, it follows immediately that $\lim_{k \to \infty} F_\ell^k(v_\ell^-) = 0$ as well (by Lemma P2(1) when $r \in (0, \infty)$, and because $Q_\ell^k(v_\ell^-) \ge Q_h^k(v_\ell^-)/(\bar g R_k) \to \infty$ when $r = 0$). (For $r = \infty$, Lemma P3(3) still gives $\lim_{k \to \infty} F_\ell^k(v_\ell - c) = 0$ for every fixed $c > 0$, which is all Case 2 uses.) In particular, whenever $r < \infty$, every sequence of bids with nonvanishing winning probability in either state has $\liminf b^k \ge v_\ell$.

### Case 1: $\bar g r \in (1, \infty)$ (Theorem 1(i) and Proposition 2(i))

- **No nonvanishing atoms:** Suppose $(b^k)$ is a sequence of nonvanishing atoms with $q_+ > q_-$. By individual rationality, $b^k \le E^k[v \mid x_-^k, \text{sol}, \text{win at } b^k] < v_h$.
  - When $\Delta_k = 0$: for $\varepsilon > 0$ small, bidding $b^k + \varepsilon$ gives $\lim_{\varepsilon \to 0^+} \pi_\omega^k(b^k + \varepsilon) = q_\omega^{k,+}(b^k)$. By Lemma P5, $\lim E^k[v \mid x_-^k, \text{sol}, \text{win at } b^k] < \lim_{\varepsilon \to 0^+} \lim_{k \to \infty} E^k[v \mid x_+^k, \text{sol}, \text{win at } b^k + \varepsilon]$, so $x_+^k$ strictly gains from deviating to $b^k + \varepsilon$ for small $\varepsilon$ and large $k$, contradicting equilibrium.
  - When $\Delta_k > 0, \Delta_k \to 0$: deviating to $b^k + \Delta_k$ raises the price by $\Delta_k \to 0$. Set $q_{++} := \lim q_\ell^{k,+}(b^k + \Delta_k) \ge q_+$. If $q_{++} = q_+$, then $\lim \pi_h^k(b^k + \Delta_k)/\pi_\ell^k(b^k + \Delta_k) = q_+^{\lambda - 1}$. If $q_{++} > q_+$, then setting $Q := q_{++}/q_+ > 1$,
    $$\lim \frac{\pi_h^k(b^k + \Delta_k)}{\pi_\ell^k(b^k + \Delta_k)} = \frac{q_{++}^\lambda - q_+^\lambda}{\lambda(q_{++} - q_+)} = q_+^{\lambda - 1}\,\frac{Q^\lambda - 1}{\lambda(Q - 1)} > q_+^{\lambda - 1},$$
    because for $\lambda > 1$, $f(Q) = Q^\lambda - \lambda Q + \lambda$ satisfies $f(1) = 1$ and $f'(Q) = \lambda(Q^{\lambda - 1} - 1) > 0$ on $(1, \infty)$. In both cases Lemma P5 gives a strict profitable deviation for $x_+^k$ to $b^k + \Delta_k$ for large $k$.
- **Unique limit distribution $\Omega_\omega(p \mid r)$:** Pass to any Helly subsequence along which $F_\ell^k \to F_\ell$. For each $q \in (0, 1)$, choose signals $x^k$ with $q_\ell^k(x^k) = q$; then $x^k \to \bar x$, $L(x^k) \to \bar g$, and since there are no nonvanishing atoms, $\pi_\ell^k(\beta^k(x^k)) \to q > 0$ and $\pi_h^k(\beta^k(x^k)) \to q^{\bar g r} > 0$ (by Lemma P2(1)). Along any convergent subsequence of $\beta^k(x^k)$, Corollary P3(3) gives
  $$\lim \beta^k(x^k) = \varphi(q) := \frac{v_\ell + \rho \bar g r\, q^{\bar g r - 1} v_h}{1 + \rho \bar g r\, q^{\bar g r - 1}}.$$
  Because $\bar g r > 1$, the function $\varphi : (0, 1) \to (v_\ell, E[v \mid \bar x, \text{sol}])$ is continuous and strictly increasing (with $\varphi(0^+) = v_\ell$ and $\varphi(1^-) = E[v \mid \bar x, \text{sol}]$). By monotonicity above $v_\ell$, for every $p \in (v_\ell, E[v \mid \bar x, \text{sol}])$ and every $\varepsilon > 0$ with $q \pm \varepsilon \in (0, 1)$ where $\varphi(q) = p$, we have $\beta^k(x^k(q - \varepsilon)) < p < \beta^k(x^k(q + \varepsilon))$ for large $k$, so $q - \varepsilon \le F_\ell^k(p) \le q + \varepsilon$. Letting $\varepsilon \to 0$ gives both continuity of $F_\ell$ and the unique formula $F_\ell(p) = \varphi^{-1}(p) = \Omega_\ell(p \mid r)$ on $(v_\ell, E[v \mid \bar x, \text{sol}])$ (with $F_\ell(p) = 0$ for $p \le v_\ell$ and $1$ for $p \ge E[v \mid \bar x, \text{sol}]$). By Lemma P2(1), $F_h^k(p) \to [\Omega_\ell(p \mid r)]^{\bar g r}$ pointwise. Since every Helly subsequence has the same limit, the full sequence converges pointwise.

### Case 2: $r = \infty$ ($\bar g r = \infty$)

Let $R_k := \mu_h^k/\mu_\ell^k \to \infty$ and fix any $p \in (v_\ell, v_h)$.
- If $F_h^k(p) \to q \in (0, 1]$ along a subsequence, then $Q_h^k(p)$ is bounded, so by Lemma P2(3), $Q_\ell^k(p) \to 0$ and $F_\ell^k(p) \to 1$. Deviating to $p + \Delta_k$ (or $p + \varepsilon$ with $p + \varepsilon < v_h$ when $\Delta_k = 0$) wins with probability $\ge q_h^k(p) \to q$ in state $h$, and $\Pr[\ell \mid \bar x, \text{sol}] = O(1/R_k) \to 0$. Thus $U^k(p + \Delta_k \mid \bar x, \text{sol}) \ge q(v_h - p) - o(1) > 0$, contradicting Lemma P3(1). Hence $F_h^k(p) \to 0$ for all $p < v_h$, so $F_h^k \to \delta_{v_h}$.
- Now suppose $F_\ell^k(p) \to q \in [0, 1)$ along a subsequence, so $Q_\ell^k(p) \to -\ln q \in (0, \infty]$. Fix a constant $c \in (0, \min(1, -\ln q))$, and choose signals $x^k$ with $b^k := \beta^k(x^k) > p$ and $Q_\ell^{k,-}(b^k) \ge c$ (possible since $G_\ell(\{x : \beta^k(x) \le p\})$ leaves tail mass $\mu_\ell^k(1 - G_\ell(\{x : \beta^k(x) \le p\})) = Q_\ell^k(p) > c$ for large $k$; pick $x^k$ just above the cutoff). Note that $\pi_\omega^k(b^k)$ has the exact integral representation $\pi_\omega^k(b^k) = \int_0^1 e^{-Q_\omega^k(u)}\,du$, where $Q_\omega^k(u) := Q_\omega^{k,+}(b^k) + u(Q_\omega^{k,-}(b^k) - Q_\omega^{k,+}(b^k))$ (with the point-mass case $Q_\omega^{k,-} = Q_\omega^{k,+}$ included automatically).
  - **Subcase (i): $Q_\ell^{k,+}(b^k) \ge c/2$.** Then for every $u \in [0, 1]$, $Q_\ell^k(u) \ge c/2$ and (since $L \ge m$) $Q_h^k(u) \ge m R_k Q_\ell^k(u)$, so $Q_h^k(u) - Q_\ell^k(u) \ge (m R_k - 1)c/2$. Therefore
    $$R_k \pi_h^k(b^k) = \int_0^1 R_k e^{-Q_h^k(u)}\,du \le R_k e^{-(m R_k - 1)c/2} \int_0^1 e^{-Q_\ell^k(u)}\,du = R_k e^{-(m R_k - 1)c/2}\,\pi_\ell^k(b^k),$$
    so $R_k \pi_h^k(b^k)/\pi_\ell^k(b^k) \le R_k e^{-(m R_k - 1)c/2} \to 0$ (even if $q_\ell^{k,-}(b^k) \to 0$). Hence $\lim E^k[v \mid x^k, \text{sol}, \text{win at } b^k] = v_\ell < p < b^k$, contradicting individual rationality.
  - **Subcase (ii): $Q_\ell^{k,+}(b^k) < c/2$.** Since $Q_\ell^{k,-}(b^k) \ge c$, we have $q_\ell^{k,+}(b^k) - q_\ell^{k,-}(b^k) > e^{-c/2} - e^{-c} > 0$. By (P1) and $Q_h^{k,-} - Q_h^{k,+} \ge m R_k (Q_\ell^{k,-} - Q_\ell^{k,+})$,
    $$R_k \frac{\pi_h^k(b^k)}{\pi_\ell^k(b^k)} \le \frac{1}{m}\,\frac{q_h^{k,+}(b^k)}{q_\ell^{k,+}(b^k) - q_\ell^{k,-}(b^k)} \le \frac{q_h^{k,+}(b^k)}{m(e^{-c/2} - e^{-c})}.$$
    - If $b^k \le v_h - \varepsilon$ (for some fixed $\varepsilon > 0$ along a subsequence), then by the first part $q_h^{k,+}(b^k) \le F_h^k(v_h - \varepsilon) \to 0$, so $R_k \pi_h^k(b^k)/\pi_\ell^k(b^k) \to 0$, giving $\lim E^k[v \mid x^k, \text{sol}, \text{win at } b^k] = v_\ell < p < b^k$, contradicting individual rationality.
    - If $b^k \to v_h$, then $R_k \pi_h^k(b^k)/\pi_\ell^k(b^k) \le C_0 := \frac{1}{m(e^{-c/2} - e^{-c})} < \infty$, so $\limsup E^k[v \mid x^k, \text{sol}, \text{win at } b^k] \le \frac{v_\ell + \rho \bar g C_0 v_h}{1 + \rho \bar g C_0} < v_h = \lim b^k$, again contradicting individual rationality.

  Hence $F_\ell^k(p) \to 1$ for all $p > v_\ell$, so $F_\ell^k \to \delta_{v_\ell}$.

### Case 3: $\bar g r \in (0, 1)$ (Theorem 1(ii)(a) and Proposition 2(ii)(a))

Fix any $\varepsilon \in (0, 1)$ and let $(x^k)$ satisfy $q_h^k(x^k) = \varepsilon$. By Lemma P2(1), $q_\ell^k(x^k) \to \varepsilon^{1/(\bar g r)} \in (0, 1)$. Set $\hat b^k := \beta^k(x^k)$.
- First prove $\lim F_h^k(\hat b^k + \Delta_k) = 1$ (when $\Delta_k = 0$, prove $\lim F_h^k(\hat b^k + \delta_k) = 1$ for any $\delta_k > 0$ with $\delta_k \to 0$): suppose to the contrary that $\lim F_h^k(b^k) = c < 1$ along a subsequence, where $b^k := \hat b^k + \Delta_k$ (or $b^k := \hat b^k + \delta_k$ when $\Delta_k = 0$). Because $b^k > \hat b^k$, we have $Q_h^{k,-}(b^k) \le Q_h^{k,+}(\hat b^k) \le -\ln \varepsilon < \infty$, so $q_h^{k,-}(b^k) \ge \varepsilon > 0$ and by Lemma P2(1), $q_\ell^{k,-}(b^k) \ge \varepsilon^{1/(\bar g r)} - o(1) > 0$. Meanwhile, $q_h^{k,+}(b^k) = F_h^k(b^k) \to c < 1$, so $b^k < \beta^k(\bar x)$ for large $k$ and $q_\ell^{k,+}(b^k) \to c^{1/(\bar g r)} < 1$. Therefore $\lim \pi_\ell^k(b^k) \in (0, 1)$ (since $\pi_\ell^k(b^k) \in [q_\ell^{k,-}(b^k), q_\ell^{k,+}(b^k)]$). By Corollary P3(2) and P3(3), $\lim E^k[v \mid \bar x, \text{sol}, \text{win at } b^k] \le \lim b^k \le \lim \beta^k(\bar x) = \lim E^k[v \mid \bar x, \text{sol}, \text{win at } \beta^k(\bar x)]$, contradicting Lemma P4. Hence $\lim F_h^k(\hat b^k + \Delta_k) = 1$, and by Lemma P2(1), $\lim F_\ell^k(\hat b^k + \Delta_k) = 1$.
- By monotonicity above $x_0^k$, $F_h^k(\hat b^k - \Delta_k) \le \varepsilon$ (and $F_\ell^k(\hat b^k - \Delta_k) \le \varepsilon^{1/(\bar g r)} + o(1)$). Letting $\varepsilon \to 0$ along a diagonal sequence yields $\hat b^k$ with $\lim [F_\omega^k(\hat b^k + \Delta_k) - F_\omega^k(\hat b^k - \Delta_k)] = 1$. When $\Delta_k = 0$, the same argument shows $\lim [F_\omega^k(\hat b^k + \delta_k) - F_\omega^k(\hat b^k - \delta_k)] = 1$ for any $\delta_k \to 0^+$ slowly enough (concentration of the limit distribution on the single point $\hat b = \lim \hat b^k$). If moreover the equilibrium is taken to have a right-continuous c.d.f. $F_\omega^k$ with no smaller bids shifting into $(\hat b^k, \hat b^k + \delta_k)$, choosing $\delta_k > 0$ small enough for each $k$ that $F_\omega^k(\hat b^k + \delta_k) \le F_\omega^k(\hat b^k) + 1/k$ yields $F_\omega^k(\hat b^k) - F_\omega^k(\hat b^k - 0) \to 1$.
- **Bounds on $\hat b^k$:** Overbidding to $\hat b^k + 2\Delta_k$ (or $\hat b^k + 2\delta_k$ when $\Delta_k = 0$) wins with probability $\to 1$ in both states, yielding limit payoff $E[v \mid \bar x, \text{sol}] - \liminf \hat b^k$; Lemma P3(1) forces $\liminf \hat b^k \ge E[v \mid \bar x, \text{sol}]$. For the upper bound, integrating $U^k(\beta^k(x) \mid x, \text{sol}) \ge 0$ against $\rho_\ell g_\ell(x)\mu_\ell^k + \rho_h g_h(x)\mu_h^k$ gives
  $$\sum_\omega \rho_\omega \mu_\omega^k \int_{\underline x}^{\bar x} \pi_\omega^k(\beta^k(x))(v_\omega - \beta^k(x))\,dG_\omega(x) \ge 0.$$
  Since $\mu_\omega^k \int \pi_\omega^k(\beta^k(x))\,dG_\omega(x) = 1 - e^{-\mu_\omega^k} \to 1$ and the winning bid concentrates on $[\hat b^k - \Delta_k, \hat b^k + \Delta_k]$, passing to the limit yields $\rho_\ell(v_\ell - \limsup \hat b^k) + \rho_h(v_h - \limsup \hat b^k) \ge 0$, i.e., $\limsup \hat b^k \le E[v]$.

### Case 4: $r = 0$ ($\bar g r = 0 < 1$)

Let $R_k := \mu_h^k/\mu_\ell^k \to 0$. Here $E[v \mid \bar x, \text{sol}] = v_\ell < E[v]$. By the opening observation, $F_h^k(v_\ell^-) \to 0$ and $F_\ell^k(v_\ell^-) \to 0$. Fix any $\varepsilon \in (0, \min(1, \frac{\rho_\ell(v_h - v_\ell)}{2\rho_h v_h}))$, choose $x^k$ such that $q_h^k(x^k) = \varepsilon$, and set $\hat b^k := \beta^k(x^k)$. By monotonicity above $v_\ell$, $F_h^k(\hat b^k - \Delta_k) \le \varepsilon$ (and since $Q_\ell^k(x^k) \ge Q_h^k(x^k)/(\bar g R_k) \to \infty$, we have $F_\ell^k(\hat b^k - \Delta_k) \to 0$).

- Set $b^k := \hat b^k + \Delta_k$ (or $b^k := \hat b^k + \delta_k$ with $\delta_k \to 0^+$ when $\Delta_k = 0$). We prove $\lim F_\ell^k(b^k) = 1$, which implies $\lim F_h^k(b^k) = 1$ by Lemma P2(2). Suppose to the contrary that $Q_\ell^{k,+}(b^k) \to a \in (0, \infty]$ along a subsequence. Since $b^k > \hat b^k$, we have $Q_h^{k,-}(b^k) \le Q_h^{k,+}(\hat b^k) \le -\ln \varepsilon < \infty$, so $\pi_h^k(b^k) \ge \varepsilon$. Moreover, $b^k$ is strictly bounded below $v_h$ for large $k$: by ex-ante individual rationality and $F_\omega^k(v_\ell^-) \to 0$,
  $$\rho_\ell\big(1 - F_\ell^k(b^k)\big) b^k + \rho_h\big(1 - F_h^k(\hat b^k - \Delta_k)\big) \hat b^k \le E[v] + o(1),$$
  so if $a = \infty$ (i.e. $F_\ell^k(b^k) \to 0$), then $(1 - \rho_h \varepsilon) b^k \le E[v] + o(1)$, and our choice of $\varepsilon$ gives $b^k \le \frac{E[v] + v_h}{2} < v_h$ for large $k$; while if $a < \infty$, then $\pi_\ell^k(\beta^k(\bar x)) \ge q_\ell^{k,+}(b^k) \to e^{-a} > 0$, so Corollary P3(2) with $\omega = \ell$ gives $\lim \beta^k(\bar x) \le v_\ell$ and hence $\lim b^k = v_\ell < v_h$.
- Write $\eta := \frac{v_h - E[v]}{2} > 0$, so $v_h - b^k \ge \eta$ for all large $k$. By Lemma P3(2) (state-$h$ normalization), $W_h(b^k \mid \bar x) \le W_h(\beta^k(\bar x) \mid \bar x) = o(1)$, which yields
  $$\frac{\pi_\ell^k(b^k)(b^k - v_\ell)}{\rho \bar g R_k} \ge \pi_h^k(b^k)(v_h - b^k) - o(1) \ge \varepsilon \eta - o(1),$$
  and therefore $\pi_\ell^k(b^k)(b^k - v_\ell) \ge c_1 R_k$ with $c_1 := \frac{1}{2}\rho \bar g \varepsilon \eta > 0$ for all large $k$ (so in particular $\pi_\ell^k(b^k) \ge \frac{c_1}{v_h - v_\ell} R_k$). We rule out all three exhaustive subsequential possibilities for $Q_h^{k,\pm}(b^k)$:
  - **(A) $Q_h^{k,+}(b^k) \ge c_0 > 0$:** Then $Q_\ell^{k,+}(b^k) \ge Q_h^{k,+}(b^k)/(\bar g R_k) \ge c_0/(\bar g R_k)$, so $\pi_\ell^k(b^k) \le \exp(-c_0/(\bar g R_k)) = o(R_k)$, contradicting $\pi_\ell^k(b^k) \ge \frac{c_1}{v_h - v_\ell} R_k$.
  - **(B) $Q_h^{k,+}(b^k) \to 0$ and $Q_h^{k,-}(b^k) \ge c_0 > 0$:** Then $Q_\ell^{k,-}(b^k) - Q_\ell^{k,+}(b^k) \ge \frac{c_0}{2\bar g R_k}$ for large $k$, so by (P1),
    $$\pi_\ell^k(b^k) \le \frac{q_\ell^{k,+}(b^k)}{Q_\ell^{k,-}(b^k) - Q_\ell^{k,+}(b^k)} \le \frac{2\bar g R_k}{c_0}\, e^{-Q_\ell^{k,+}(b^k)}.$$
    If $Q_\ell^{k,+}(b^k) \to \infty$, this is $o(R_k)$, contradicting $\pi_\ell^k(b^k) \ge \frac{c_1}{v_h - v_\ell} R_k$. If $Q_\ell^{k,+}(b^k)$ stays bounded (so $a < \infty$), then $\pi_\ell^k(\beta^k(\bar x)) \ge e^{-a} - o(1)$ and $W_h(\beta^k(\bar x) \mid \bar x) \to 0$ imply $\beta^k(\bar x) - v_\ell = O(R_k)$, hence $b^k - v_\ell = O(R_k)$. Together with $\pi_\ell^k(b^k) = O(R_k)$, this gives $\pi_\ell^k(b^k)(b^k - v_\ell) = O(R_k^2) = o(R_k)$, contradicting $\pi_\ell^k(b^k)(b^k - v_\ell) \ge c_1 R_k$.
  - **(C) $Q_h^{k,-}(b^k) \to 0$:** Then $\pi_h^k(b^k) \to 1$ and $\pi_h^k(\beta^k(\bar x)) \to 1$. Write $q_b := \pi_\ell^k(b^k)$, $q_{\text{top}} := \pi_\ell^k(\beta^k(\bar x))$, $\delta_k := \beta^k(\bar x) - v_\ell$, and $\gamma_k := b^k - v_\ell$. Since $Q_\ell^{k,+}(b^k) \to a > 0$, we have $\lim q_b/q_{\text{top}} < 1$: if $a < \infty$ this is because $q_b \le q_\ell^{k,+}(b^k) \le q_{\text{top}}$ with strict inequality since $q_\ell^{k,+}(b^k) = e^{-a} < \frac{1 - e^{-a}}{a} \le q_{\text{top}}$, and if $a = \infty$ it is because $q_b \le e^{-Q_\ell^{k,+}(b^k)}$ while $q_{\text{top}} \ge \frac{1 - e^{-Q_\ell^{k,+}(b^k)}}{Q_\ell^{k,+}(b^k)}$ so $q_b/q_{\text{top}} \le Q_\ell^{k,+}(b^k) e^{-Q_\ell^{k,+}(b^k)} \to 0$. Optimality of $\beta^k(\bar x)$, $W_h(b^k \mid \bar x) \le W_h(\beta^k(\bar x) \mid \bar x)$, reads
    $$\frac{q_b \gamma_k}{\rho \bar g R_k} \ge \frac{q_{\text{top}} \delta_k}{\rho \bar g R_k} + \pi_h^k(b^k)(v_h - b^k) - \pi_h^k(\beta^k(\bar x))(v_h - \beta^k(\bar x)) = \frac{q_{\text{top}} \delta_k}{\rho \bar g R_k} + \beta^k(\bar x) - b^k - o(1),$$
    because both $\pi_h^k$ tend to 1. Pass to a subsequence on which one of two cases holds.
    First case, $v_h - \beta^k(\bar x) \ge \eta/2$: then $W_h(\beta^k(\bar x) \mid \bar x) = o(1)$ gives $\frac{q_{\text{top}} \delta_k}{\rho \bar g R_k} \ge \eta/2 - o(1)$, which takes up the $o(1)$ above, so that $q_b \gamma_k \ge (1 - o(1))\, q_{\text{top}} \delta_k$.
    Second case, $v_h - \beta^k(\bar x) < \eta/2$: then $\beta^k(\bar x) - b^k \ge \eta/2$, since $v_h - b^k \ge \eta$, and $q_b \gamma_k \ge q_{\text{top}} \delta_k$ for large $k$.
    In both cases $\gamma_k \ge (1 - o(1))\frac{q_{\text{top}}}{q_b}\delta_k > \delta_k$ for large $k$, contradicting $b^k < \beta^k(\bar x)$.

- Hence $\lim F_\ell^k(b^k) = 1$ and $\lim F_h^k(b^k) = 1$. Letting $\varepsilon \to 0$ yields $\hat b^k$ with $\lim [F_\omega^k(\hat b^k + \Delta_k) - F_\omega^k(\hat b^k - \Delta_k)] = 1$ for both $\omega \in \{\ell, h\}$ (and concentration on a single point when $\Delta_k = 0$, as in Case 3).
- Finally, $v_\ell = E[v \mid \bar x, \text{sol}] \le \liminf \hat b^k$ follows from $F_\omega^k(v_\ell^-) \to 0$, and $\limsup \hat b^k \le E[v]$ follows from the exact ex-ante individual rationality argument of Case 3.

### Case 5: $\bar g r = 1$ (Theorem 1(iii) and Proposition 2(iii))

Here $r = 1/\bar g \in (0, 1)$, so $E[v \mid \bar x, \text{sol}] = E[v]$.
- For any sequence of bids $(b^k)$ with $\lim \pi_\ell^k(b^k) > 0$, by (P1) and Lemma P2(1) with $\lambda = 1$, we have $\lim q_h^{k,\pm}(b^k) = \lim q_\ell^{k,\pm}(b^k)$, so
  $$\lim \frac{\pi_h^k(b^k)}{\pi_\ell^k(b^k)} = \frac{q_+ - q_-}{q_+ - q_-} = 1$$
  (both when $q_- = q_+$ and when $q_- < q_+$). Hence $\lim E^k[v \mid \bar x, \text{sol}, \text{win at } b^k] = \frac{v_\ell + \rho v_h}{1 + \rho} = E[v]$.
- By Corollary P3(2), $\lim b^k \ge E[v]$ for every sequence with $\lim \pi_\ell^k(b^k) > 0$, which forces $\lim F_\omega^k(p) = 0$ for every $p < E[v]$.
- Integrating $U^k(\beta^k(x) \mid x, \text{sol}) \ge 0$ against $\rho_\ell g_\ell(x)\mu_\ell^k + \rho_h g_h(x)\mu_h^k$ (as in Case 3) yields ex-ante individual rationality: $\sum_\omega \rho_\omega (1 - e^{-\mu_\omega^k}) E^k[p \mid \omega] \le \sum_\omega \rho_\omega (1 - e^{-\mu_\omega^k}) v_\omega$, so $\limsup \sum_\omega \rho_\omega E^k[p \mid \omega] \le E[v]$. Since $\lim F_\omega^k(E[v] - \varepsilon) = 0$ for every $\varepsilon > 0$ and both $\omega$, for any $\delta > 0$ we obtain
  $$E[v] \ge \limsup_{k \to \infty} \sum_\omega \rho_\omega E^k[p \mid \omega] \ge E[v] - \varepsilon + \delta \limsup_{k \to \infty} \sum_\omega \rho_\omega \big(1 - F_\omega^k(E[v] + \delta)\big).$$
  Letting $\varepsilon \to 0^+$ forces $\lim F_\omega^k(E[v] + \delta) = 1$ for both $\omega \in \{\ell, h\}$ (since $\rho_\ell, \rho_h > 0$).
- Therefore $\lim F_\omega^k(p)$ is a unit mass at $E[v]$ for both $\omega \in \{\ell, h\}$.

### Corollary P4 (Revenue)

Follows verbatim from Cases 1 to 4:
- For $\bar g r \in (1, \infty)$, direct integration of $\Omega_\omega(\cdot \mid r)$ gives $\rho_\ell E[p \mid \ell] + \rho_h E[p \mid h] = E[v]$ (as in LW 2022 Corollary 1), and strict first-order stochastic dominance $\Omega_h = \Omega_\ell^{\bar g r} < \Omega_\ell$ on $(v_\ell, E[v \mid \bar x, \text{sol}])$ yields $E[p \mid \ell] < E[v] < E[p \mid h]$.
- For $r = \infty$, $E[p \mid \ell] = v_\ell < E[v] < v_h = E[p \mid h]$ and $\rho_\ell E[p \mid \ell] + \rho_h E[p \mid h] = E[v]$.
- For $\bar g r < 1$, Cases 3 and 4 imply $\lim(E^k[p \mid h] - E^k[p \mid \ell]) = 0$ and $\limsup E^k[p \mid \omega] \le E[v]$.

### Existence and Theorem 1(ii)(b) on the grid ($\Delta_k > 0$)

Let $\Sigma_k$ be the compact convex set of nondecreasing threshold vectors $\sigma = (\sigma_0, \dots, \sigma_m)$ defining monotone pure strategies on the finite grid $\{v_\ell, v_\ell + \Delta_k, \dots, v_h\}$, where $\beta_\sigma(x) = v_\ell + i\Delta_k$ on $[\sigma_i, \sigma_{i+1})$.
- **When $v_\ell = 0$:** $P_{\Delta_k} = \{0, \Delta_k, \dots, v_h\}$ is finite and Lemma P1 gives single crossing everywhere. By Kakutani's fixed-point theorem applied to the best-response correspondence on $\Sigma_k$ (Athey 2001; LW 2022, Appendix A.1.5), a symmetric monotone pure equilibrium $\beta^k$ exists for every $k$.
- **Theorem 1(ii)(b) ($\bar g r < 1$, $v_\ell = 0$):** Fix $\hat b \in (E[v \mid \bar x, \text{sol}], E[v])$ and set $\hat b_k := \max\{b \in P_{\Delta_k} : b \le \hat b\}$. Choose $\varepsilon_k > 0$ with $\varepsilon_k \to 0$ slowly enough that $\mu_\omega^k(1 - G_\omega(\bar x - \varepsilon_k)) \ge 2\ln \mu_\omega^k$ for both $\omega \in \{\ell, h\}$ (possible since $\mu_\omega^k \to \infty$ and $\ln(\mu_\omega^k)/\mu_\omega^k \to 0$). On
  $$\Sigma_k(\hat b_k, \varepsilon_k) := \{\sigma \in \Sigma_k : \beta_\sigma(x) = \hat b_k \text{ for all } x \in [\bar x - \varepsilon_k, \bar x]\},$$
  the best-response correspondence for $x \le \bar x - \varepsilon_k$ restricted to bids $\le \hat b_k$ is nonempty, convex-valued (by Lemma P1), and upper hemicontinuous (by the maximum theorem), so Kakutani's theorem yields a fixed point $\beta^k$.
  - For large $k$, $\hat b_k > E^k[v \mid \bar x, \text{sol}]$, so every $b > \hat b_k$ yields strictly negative expected payoff for all $x \in [\underline x, \bar x]$.
  - Because $\beta^k(x) = \hat b_k$ on $[\bar x - \varepsilon_k, \bar x]$ and $\mu_\omega^k(1 - G_\omega(\bar x - \varepsilon_k)) \to \infty$, we have $q_\omega^{k,-}(\hat b_k) \to 0$. Since $g_h/g_\ell \le \bar g$ everywhere, $(1 - G_h(t))/(1 - G_\ell(t)) \le \bar g$ for all $t$, and hence
    $$\liminf_{k \to \infty} \frac{\pi_h^k(\hat b_k)}{\pi_\ell^k(\hat b_k)} = \liminf_{k \to \infty} \frac{\mu_\ell^k}{\mu_h^k}\,\frac{1 - G_\ell(\sigma_{m(\hat b_k)-1})}{1 - G_h(\sigma_{m(\hat b_k)-1})} \ge \frac{1}{\bar g r}.$$
    Since $\bar x - \varepsilon_k \to \bar x$, it follows that $\liminf_{k \to \infty} E^k[v \mid \bar x - \varepsilon_k, \text{sol}, \text{win at } \hat b_k] \ge E[v] > \hat b$, so $U^k(\hat b_k \mid \bar x - \varepsilon_k, \text{sol}) > 0$ for large $k$ and decays only as $1/(\mu_\omega^k(1 - G_\omega(\bar x - \varepsilon_k)))$, whereas every $b < \hat b_k$ has winning probability at most $\exp(-\mu_\omega^k(1 - G_\omega(\bar x - \varepsilon_k)))$. Hence $\hat b_k$ is strictly optimal for $\bar x - \varepsilon_k$ and, by Lemma P1, for all $x \in [\bar x - \varepsilon_k, \bar x]$.
  - Therefore $\beta^k$ is a symmetric monotone pure equilibrium of the uncapped game on $P_{\Delta_k}$, and $F_\omega^k(\hat b_k) - F_\omega^k(\hat b_k - \Delta_k) \ge 1 - \exp(-\mu_\omega^k(1 - G_\omega(\bar x - \varepsilon_k))) \to 1$.
- **When $v_\ell > 0$:** The same existence and (ii)(b) proofs hold verbatim on the reserve-price grid $P_{\Delta_k}' := \{v_\ell, v_\ell + \Delta_k, \dots, v_h\}$. Unconditional pure-equilibrium existence on the non-single-crossing continuum $[0, v_\ell)$ for fixed finite $\mu$, and immunity of the (ii)(b) equilibrium to deviations into $[0, v_\ell)$ for the lowest signals, are additions beyond the printed conjecture and are not claimed here. $\square$
