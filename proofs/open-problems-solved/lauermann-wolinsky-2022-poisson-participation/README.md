# Poisson state-dependent participation in a common-value auction

Do the common-value auction characterization results extend to Poisson state-dependent participation with mu_h / mu_l replacing n_h / n_l?

*Who asked.* Stephan Lauermann and Asher Wolinsky, A common-value auction with state-dependent participation, Theoretical Economics 17(2), May 2022, pages 841 to 881 ([10.3982/TE3733](https://doi.org/10.3982/TE3733)). From the open published PDF, Section 5.2, printed page 856 (PDF page 16):

"Nevertheless, based on the results in Lauermann and Speit (2020), we conjecture that if the state-dependent participation is Poisson distributed with means given by $\mu_h$ and $\mu_\ell$, then our characterization results would extend with $\mu_h/\mu_\ell$ replacing $n_h/n_\ell$. However, this would require further analysis."

In the model, a single good has common value $v_\omega \in \{v_\ell, v_h\}$ with $0 \le v_\ell \lt v_h$ and prior probabilities $\rho_\ell, \rho_h \gt 0$. Conditional on state $\omega$, a $\mathrm{Poisson}(\mu_\omega^k)$ number of bidders arrive and observe i.i.d. private signals $x \in [\underline x, \bar x]$ with atomless c.d.f. $G_\omega$ and positive density $g_\omega$ satisfying a nondecreasing, right-continuous monotone likelihood ratio with top ratio $\bar g = g_h(\bar x)/g_\ell(\bar x) \in (1, \infty)$. Bidders submit symmetric pure bids in a first-price sealed-bid auction with uniform tie-breaking.

*The answer.* Yes. As $\min\{\mu_\ell^k, \mu_h^k\} \to \infty$ with $\mu_h^k / \mu_\ell^k \to r \in [0, \infty]$ and bid-grid spacing $\Delta_k \ge 0$, $\Delta_k \to 0$, every sequence of symmetric pure bidding equilibria obeys the exact Poisson counterparts of Theorem 1 items (i), (ii)(a), and (iii) (which Proposition 2 on page 850 defines as "the characterization results of Theorem 1") and Corollary 1, with $\mu_h/\mu_\ell$ replacing $n_h/n_\ell$ and $\bar g r$ determining the regime:

- If $\bar g r \gt 1$, the winning-bid distribution $F_\omega^k(p)$ converges to the atomless distribution $\Omega_\omega(p \mid r)$ on $[v_\ell, E[v \mid \bar x, \mathrm{sol}]]$, and $E[p \mid \ell] \lt E[v] \lt E[p \mid h]$ with $\rho_\ell E[p \mid \ell] + \rho_h E[p \mid h] = E[v]$.
- If $\bar g r \lt 1$, winning bids concentrate around a sequence $\hat b^k$ with $E[v \mid \bar x, \mathrm{sol}] \le \liminf \hat b^k \le \limsup \hat b^k \le E[v]$, and $E^k[p \mid h] - E^k[p \mid \ell] \to 0$.
- If $\bar g r = 1$, $F_\omega^k(p)$ places mass $1$ on $E[v]$ in the limit.

*What it means for prices and markets.* In common-value auctions, bidders who are invited to bid learn about the state from the mere fact of being solicited. Under Poisson participation, a bidder faces a random number of rivals, which breaks automatic monotonicity of bidding strategies when $v_\ell \gt 0$. Despite that extra uncertainty, information aggregation in large auctions is governed by the exact same limiting ratio $r = \lim \mu_h/\mu_\ell$ and top likelihood ratio $\bar g$.

*The exact theorem.* Formalized in `LW.conjecture` (combining `LW.item1`, `LW.item2a`, `LW.item3`, and `LW.corollary1`), imported directly from `Statement.lean` (checked byte-for-byte against the printed statement). By size-biasing, a solicited bidder holds posterior proportional to $\rho_\omega g_\omega(x)\mu_\omega^k$ and faces $\mathrm{Poisson}(\mu_\omega^k)$ other bidders in state $\omega$. A concrete worked sequence `LW.exampleSeq` in `Ex.lean` verifies nonvacuousness with $\Delta = 0$, $r = 1/10$, $\mu_\ell(k) = 100 + k$, $\mu_h(k) = (100+k)/10$, constant bid $3/10$, and $\bar g r = 4/30 \lt 1$.

*What it does not say.* As Proposition 2 (p. 850) defines "the characterization results of Theorem 1 (i.e., items 1, 2a, and 3)", equilibrium existence and item 2b are outside `LW.Conjecture`. Existence for $v_\ell = 0$ is proved on paper in `PROOF.md`; existence on the printed bid grid $P_{\Delta_k}$ for $v_\ell \gt 0$ is not claimed.

*Lean.* The 18-module chain ending in [Final.lean](Final.lean) proves `LW.item1`, `LW.item2a`, `LW.item3`, `LW.conjecture`, and `LW.exampleSeq` with exit code 0, zero `sorry`, zero `admit`, zero `native_decide`, and `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.

*Known before.* Lauermann and Speit (2019, CRC TR 224 DP 136) analyzed state-dependent Poisson means when a neutral signal exists, without deriving the limit winning-bid distribution $\Omega_\omega(p \mid r)$, the pooling characterization for every equilibrium sequence when $\bar g r \lt 1$, or the boundary case $\bar g r = 1$.

*How we searched.* On 26 December 2026 we checked arXiv, DataCite (including `client_id:` queries), Zenodo, and an 18-file frequent-depositor scan (2,946 records, zero hits for Lauermann, Wolinsky, or Speit). OpenAlex keyless quota was exhausted (HTTP 429) and one depositor file (`trureturing.json`) was empty.

*The proof.* Written out in [PROOF.md](PROOF.md). Statement check and Lean verification are recorded in `STATEMENT_CHECK.md` and `verification.json`; no human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
