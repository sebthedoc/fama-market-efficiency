import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Challe & Chrétien (2018) with Kyle (1989) Imperfect Competition:
# Pure Market-Order Trading Stage (`ν = 0`, `α_x → ∞` Limit) — **part**

Source: Édouard Challe and Édouard Chrétien,
"Market microstructure, information aggregation and equilibrium uniqueness in a global game",
*European Economic Review*, vol. 102 (2018), pp. 82–99, DOI `10.1016/j.euroecorev.2017.12.004`,
open HAL copy `hal-03440891v1`, Section 5 ("Concluding remarks"), p. 91.

Conjecture (p. 91):
> "We conjecture that the same [widening of the equilibrium uniqueness region in the
> coordination stage] would be true of imperfect competition in asset markets, which is known
> since Kyle (1989) to slow down information revelation by prices – basically because traders
> can keep some of their own information private by reducing the extent of their trades and
> implied price impact."

## Exact model (pure market-order trading stage `ν = 0` of Section 2.2)
- Fundamental `θ ~ N(θ̄, α_θ⁻¹)` with `α_θ > 0`; noise demand `ε ~ N(0, α_ε⁻¹)` with `α_ε > 0`.
- `N ≥ 1` symmetric strategic CARA-normal informed traders, each observing
  `x_i = θ + α_x⁻¹/² ξ_i` and submitting a **market order** `k_i(x_i) = β (x_i - θ̄)`
  (unconditional on `p`, exposing them to price execution risk).
- Aggregate risk tolerance is held fixed at `1/γ` (`γ > 0`), so each trader has risk aversion
  `γ_i = N γ` (as `N → ∞`, this recovers Challe & Chrétien's competitive continuum limit).
- Competitive risk-neutral market makers set `p = E[θ | L] = θ̄ + λ L`, `L = ∑ k_i + ε`.
- Coordination stage uniqueness frontier (Eqs. (3) and (10), pp. 85–86):
  `√(2π α_x) ≥ α_z + α_θ`, equivalently `(α_z + α_θ)² ≤ 2π α_x`.

In the `α_x → ∞` limit, the aggregate trading intensity `B = N β > 0` satisfies the exact
quartic equation:
    P_N(B) ≡ (α_ε / N) * B⁴ + γ * B³ - ((N - 1) / N) * α_θ * B² - α_θ² / α_ε = 0,
which converges as `N → ∞` to Challe & Chrétien's Proposition 1(i) cubic polynomial:
    P_∞(B) ≡ γ * B³ - α_θ * B² - α_θ² / α_ε = 0.

## Theorems proved (**part**: `ν = 0`, `α_x → ∞` limit and risk-neutral limit `γ = 0`)
1. `pN_strict_mono_div_sq`: `B ↦ P_N(B) / B²` is strictly increasing on `(0, ∞)` (hence `P_N`
   has at most one positive root; `pInf_strict_mono_div_sq` does the same for `P_∞`).
2. `kyle_mo_B0_strict_mono`: for any `1 ≤ N₁ < N₂`, positive roots satisfy `B₁ < B₂`.
3. `kyle_mo_B0_lt_competitive`: for any finite `N ≥ 1`, `B_N < B_∞`.
4. `kyle_mo_lowers_price_precision_limit`: price precision `α_z(N) = B_N² α_ε` and the sufficient
   limit bound `(α_z(N) + α_θ)² / K` (with `K = 2π > 0`) are strictly smaller for smaller `N`
   and strictly below the competitive benchmark `N = ∞`.
5. `kyle_mo_risk_neutral_exact`: at `γ = 0`, `B_N² α_ε = N α_θ` is the exact unique positive
   solution of `P_N(B) = 0` (recovering Kyle 1985 / Holden–Subrahmanyam).
6. `kyle_mo_nonvacuous_N2`: concrete non-vacuous instance at `N = 2, γ = 1, α_ε = 1, α_θ = 1`
   with exact root `B₂ = 1`, `α_z(2) = 1`, strictly below the competitive root `B_∞ > 1`.

**Scope note (part):** This proves the pure market-order trading stage (`ν = 0`) in the
`α_x → ∞` limit (and the risk-neutral limit `γ = 0`). Pure/mixed demand schedules
(`ν ∈ (0, 1]`), finite-`α_x` monotonicity, and endogenous order-type sorting (Section 4)
remain open.
-/

section KyleGlobalGame

/-- Asymptotic equilibrium polynomial for `N` strategic Kyle market-order traders
with aggregate risk tolerance `1/γ` (`ν = 0`, `α_x → ∞`). -/
noncomputable def pN (N : ℕ) (γ αε αθ B : ℝ) : ℝ :=
  (αε / (N : ℝ)) * B ^ 4 + γ * B ^ 3 - (((N : ℝ) - 1) / (N : ℝ)) * αθ * B ^ 2 - αθ ^ 2 / αε

/-- Challe & Chrétien's (2018) competitive benchmark polynomial (Proposition 1(i), p. 86,
multiplied by `γ`): `P_∞(B) = γ B³ - α_θ B² - α_θ² / α_ε`. -/
noncomputable def pInf (γ αε αθ B : ℝ) : ℝ :=
  γ * B ^ 3 - αθ * B ^ 2 - αθ ^ 2 / αε

/-- Exact decomposition relating finite-`N` Kyle imperfect competition to the competitive limit:
`P_N(B) = P_∞(B) + (1 / N) * B² * (α_ε B² + α_θ)`. -/
lemma pN_eq_pInf_add {N : ℕ} (hN : 1 ≤ N) (γ αε αθ B : ℝ) :
    pN N γ αε αθ B = pInf γ αε αθ B + (1 / (N : ℝ)) * B ^ 2 * (αε * B ^ 2 + αθ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold pN pInf
  field_simp [hN_ne]
  ring

/-- `B ↦ P_N(B) / B²` is strictly increasing on `(0, ∞)` for every `N ≥ 1`, `γ ≥ 0`,
`α_ε > 0`, `α_θ > 0`. -/
lemma pN_strict_mono_div_sq {N : ℕ} (hN : 1 ≤ N) {γ αε αθ B₁ B₂ : ℝ}
    (hγ : 0 ≤ γ) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hB₁ : 0 < B₁) (hB : B₁ < B₂) :
    pN N γ αε αθ B₁ / B₁ ^ 2 < pN N γ αε αθ B₂ / B₂ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hB₂ : 0 < B₂ := lt_trans hB₁ hB
  have hdiv : ∀ B : ℝ, 0 < B →
      pN N γ αε αθ B / B ^ 2 =
        (αε / (N : ℝ)) * B ^ 2 + γ * B - (((N : ℝ) - 1) / (N : ℝ)) * αθ - αθ ^ 2 / (αε * B ^ 2) := by
    intro B hBpos
    unfold pN
    field_simp [ne_of_gt hBpos, ne_of_gt hαε, ne_of_gt hN_pos]
  rw [hdiv B₁ hB₁, hdiv B₂ hB₂]
  have hsq : B₁ ^ 2 < B₂ ^ 2 := by nlinarith
  have ht1 : (αε / (N : ℝ)) * B₁ ^ 2 < (αε / (N : ℝ)) * B₂ ^ 2 :=
    mul_lt_mul_of_pos_left hsq (div_pos hαε hN_pos)
  have ht2 : γ * B₁ ≤ γ * B₂ := mul_le_mul_of_nonneg_left (le_of_lt hB) hγ
  have ht3 : αθ ^ 2 / (αε * B₂ ^ 2) < αθ ^ 2 / (αε * B₁ ^ 2) := by
    rw [div_lt_div_iff₀ (mul_pos hαε (sq_pos_of_pos hB₂)) (mul_pos hαε (sq_pos_of_pos hB₁))]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq hαε) (sq_pos_of_pos hαθ)
  linarith

/-- `B ↦ P_∞(B) / B²` is strictly increasing on `(0, ∞)` for every `γ ≥ 0`, `α_ε > 0`, `α_θ > 0`. -/
lemma pInf_strict_mono_div_sq {γ αε αθ B₁ B₂ : ℝ}
    (hγ : 0 ≤ γ) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hB₁ : 0 < B₁) (hB : B₁ < B₂) :
    pInf γ αε αθ B₁ / B₁ ^ 2 < pInf γ αε αθ B₂ / B₂ ^ 2 := by
  have hB₂ : 0 < B₂ := lt_trans hB₁ hB
  have hdiv : ∀ B : ℝ, 0 < B →
      pInf γ αε αθ B / B ^ 2 = γ * B - αθ - αθ ^ 2 / (αε * B ^ 2) := by
    intro B hBpos
    unfold pInf
    field_simp [ne_of_gt hBpos, ne_of_gt hαε]
  rw [hdiv B₁ hB₁, hdiv B₂ hB₂]
  have ht2 : γ * B₁ ≤ γ * B₂ := mul_le_mul_of_nonneg_left (le_of_lt hB) hγ
  have hsq : B₁ ^ 2 < B₂ ^ 2 := by nlinarith
  have ht3 : αθ ^ 2 / (αε * B₂ ^ 2) < αθ ^ 2 / (αε * B₁ ^ 2) := by
    rw [div_lt_div_iff₀ (mul_pos hαε (sq_pos_of_pos hB₂)) (mul_pos hαε (sq_pos_of_pos hB₁))]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq hαε) (sq_pos_of_pos hαθ)
  linarith

/-- Uniqueness of the positive root of `P_N`. -/
theorem pN_root_unique {N : ℕ} (hN : 1 ≤ N) {γ αε αθ B₁ B₂ : ℝ}
    (hγ : 0 ≤ γ) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hr₁ : pN N γ αε αθ B₁ = 0) (hr₂ : pN N γ αε αθ B₂ = 0) :
    B₁ = B₂ := by
  rcases lt_trichotomy B₁ B₂ with hlt | heq | hgt
  · have h := pN_strict_mono_div_sq hN hγ hαε hαθ hB₁ hlt
    rw [hr₁, hr₂, zero_div, zero_div] at h
    exact absurd h (lt_irrefl 0)
  · exact heq
  · have h := pN_strict_mono_div_sq hN hγ hαε hαθ hB₂ hgt
    rw [hr₁, hr₂, zero_div, zero_div] at h
    exact absurd h (lt_irrefl 0)

/-- **Strict monotonicity in `N`:** with fewer strategic Kyle market-order traders
(stronger imperfect competition), aggregate trading intensity `B_0(N)` is strictly smaller. -/
theorem kyle_mo_B0_strict_mono {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {γ αε αθ B₁ B₂ : ℝ} (hγ : 0 ≤ γ) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hr₁ : pN N₁ γ αε αθ B₁ = 0) (hr₂ : pN N₂ γ αε αθ B₂ = 0) :
    B₁ < B₂ := by
  have hN₂ : 1 ≤ N₂ := by omega
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (show 0 < N₂ by omega)
  have hN_lt : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN
  have hinv_gt : (1 / (N₂ : ℝ)) < (1 / (N₁ : ℝ)) :=
    one_div_lt_one_div_of_lt hN₁_pos hN_lt
  have hval_pos : 0 < pN N₁ γ αε αθ B₂ := by
    rw [pN_eq_pInf_add hN₁, show pInf γ αε αθ B₂ =
      pN N₂ γ αε αθ B₂ - (1 / (N₂ : ℝ)) * B₂ ^ 2 * (αε * B₂ ^ 2 + αθ) by
        linarith [pN_eq_pInf_add hN₂ γ αε αθ B₂], hr₂]
    have hfac : 0 < B₂ ^ 2 * (αε * B₂ ^ 2 + αθ) :=
      mul_pos (sq_pos_of_pos hB₂) (by nlinarith [sq_pos_of_pos hB₂])
    nlinarith
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · subst heq; linarith
  · have hmono := pN_strict_mono_div_sq hN₁ hγ hαε hαθ hB₂ hgt
    rw [hr₁, zero_div] at hmono
    have hpos_div : 0 < pN N₁ γ αε αθ B₂ / B₂ ^ 2 := div_pos hval_pos (sq_pos_of_pos hB₂)
    linarith

/-- **Strict bound below the competitive limit:** for every finite `N ≥ 1`,
`B_0(N) < B_0(∞)`. -/
theorem kyle_mo_B0_lt_competitive {N : ℕ} (hN : 1 ≤ N)
    {γ αε αθ B_N B_inf : ℝ} (hγ : 0 ≤ γ) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hB_N : 0 < B_N) (hB_inf : 0 < B_inf)
    (hrN : pN N γ αε αθ B_N = 0) (hrInf : pInf γ αε αθ B_inf = 0) :
    B_N < B_inf := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hval_pos : 0 < pN N γ αε αθ B_inf := by
    rw [pN_eq_pInf_add hN, hrInf]
    have hfac : 0 < B_inf ^ 2 * (αε * B_inf ^ 2 + αθ) :=
      mul_pos (sq_pos_of_pos hB_inf) (by nlinarith [sq_pos_of_pos hB_inf])
    have hinv_pos : 0 < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
    nlinarith
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · subst heq; linarith
  · have hmono := pN_strict_mono_div_sq hN hγ hαε hαθ hB_inf hgt
    rw [hrN, zero_div] at hmono
    have hpos_div : 0 < pN N γ αε αθ B_inf / B_inf ^ 2 := div_pos hval_pos (sq_pos_of_pos hB_inf)
    linarith

/-- **Top Theorem (part: pure market-order stage `ν = 0`, `α_x → ∞` limit):**
Imperfect competition strictly reduces asymptotic price informativeness `α_z = B² α_ε`
and strictly lowers the global-game uniqueness threshold `(α_z + α_θ)² / K` (where `K = 2π > 0`),
both as `N` decreases and relative to Challe & Chrétien's competitive benchmark `N = ∞`. -/
theorem kyle_mo_lowers_price_precision_limit {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {γ αε αθ K B₁ B₂ B_inf : ℝ} (hγ : 0 ≤ γ) (hαε : 0 < αε) (hαθ : 0 < αθ) (hK : 0 < K)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB_inf : 0 < B_inf)
    (hr₁ : pN N₁ γ αε αθ B₁ = 0) (hr₂ : pN N₂ γ αε αθ B₂ = 0) (hrInf : pInf γ αε αθ B_inf = 0) :
    B₁ ^ 2 * αε < B₂ ^ 2 * αε ∧
    B₂ ^ 2 * αε < B_inf ^ 2 * αε ∧
    (B₁ ^ 2 * αε + αθ) ^ 2 / K < (B₂ ^ 2 * αε + αθ) ^ 2 / K ∧
    (B₂ ^ 2 * αε + αθ) ^ 2 / K < (B_inf ^ 2 * αε + αθ) ^ 2 / K := by
  have h12 : B₁ < B₂ := kyle_mo_B0_strict_mono hN₁ hN hγ hαε hαθ hB₁ hB₂ hr₁ hr₂
  have h2i : B₂ < B_inf :=
    kyle_mo_B0_lt_competitive (by omega) hγ hαε hαθ hB₂ hB_inf hr₂ hrInf
  have hsq12 : B₁ ^ 2 < B₂ ^ 2 := by nlinarith
  have hsq2i : B₂ ^ 2 < B_inf ^ 2 := by nlinarith
  have hz12 : B₁ ^ 2 * αε < B₂ ^ 2 * αε := mul_lt_mul_of_pos_right hsq12 hαε
  have hz2i : B₂ ^ 2 * αε < B_inf ^ 2 * αε := mul_lt_mul_of_pos_right hsq2i hαε
  have hpos1 : 0 < B₁ ^ 2 * αε + αθ := add_pos (mul_pos (sq_pos_of_pos hB₁) hαε) hαθ
  have hpos2 : 0 < B₂ ^ 2 * αε + αθ := add_pos (mul_pos (sq_pos_of_pos hB₂) hαε) hαθ
  refine ⟨hz12, hz2i, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by nlinarith) hK
  · exact div_lt_div_of_pos_right (by nlinarith) hK

/-- **Exact risk-neutral limit (`γ = 0`, Kyle 1985 / Holden–Subrahmanyam):**
for every `N ≥ 1`, `α_ε > 0`, `α_θ > 0`, any positive `B` with `B² α_ε = N α_θ` is the
exact root of `P_N(B) = 0`, yielding exact uniqueness threshold `((N + 1) α_θ)² / K`. -/
theorem kyle_mo_risk_neutral_exact {N : ℕ} (hN : 1 ≤ N) {αε αθ B : ℝ}
    (hαε : 0 < αε) (_hB : 0 < B) (hsq : B ^ 2 * αε = (N : ℝ) * αθ) :
    pN N 0 αε αθ B = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold pN
  have hB2 : B ^ 2 = (N : ℝ) * αθ / αε := by
    field_simp [ne_of_gt hαε]; linarith
  have hB4 : B ^ 4 = ((N : ℝ) * αθ / αε) ^ 2 := by
    calc B ^ 4 = (B ^ 2) ^ 2 := by ring
      _ = ((N : ℝ) * αθ / αε) ^ 2 := by rw [hB2]
  rw [hB4, hB2]
  field_simp [hN_ne, ne_of_gt hαε]
  ring

/-- Concrete non-vacuous instance (`N = 2, γ = 1, α_ε = 1, α_θ = 1`):
`B₂ = 1` is the exact root of `P_2`, giving `α_z(2) = 1`, strictly below any positive root
`B_∞` of Challe & Chrétien's competitive polynomial `P_∞(B) = B³ - B² - 1`. -/
theorem kyle_mo_nonvacuous_N2 :
    pN 2 1 1 1 1 = 0 ∧
    (1 : ℝ) ^ 2 * 1 = 1 ∧
    ∀ B_inf : ℝ, 0 < B_inf → pInf 1 1 1 B_inf = 0 →
      (1 : ℝ) < B_inf ∧ (1 : ℝ) ^ 2 * 1 < B_inf ^ 2 * 1 := by
  have hr2 : pN 2 1 1 1 1 = 0 := by unfold pN; norm_num
  refine ⟨hr2, by norm_num, fun B_inf hB_inf hrInf => ?_⟩
  have hlt := kyle_mo_B0_lt_competitive (N := 2) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hB_inf hr2 hrInf
  exact ⟨hlt, by nlinarith⟩

#print axioms kyle_mo_B0_strict_mono
#print axioms kyle_mo_B0_lt_competitive
#print axioms kyle_mo_lowers_price_precision_limit
#print axioms kyle_mo_risk_neutral_exact
#print axioms kyle_mo_nonvacuous_N2

end KyleGlobalGame

/-!
# Challe & Chrétien (2018): Finite `α_x`, Pure Market Orders (`ν = 0`)

Formalizes `PROOF.md` Section 2, reviewed YES by Reader of statements 4
(`STATEMENT_CHECK_READER4.md`, 26 December 2026), with both minor fixes incorporated:
1. `∂Q/∂e = (2y + 1 + 2e(1/τ - 1)) / α_x > 0`.
2. Direct proof that same-`N` price takers (`k = 0`) also lie strictly below the continuum.

Modeling choices (stated openly):
- Symmetric linear equilibria.
- Attackers in the coordination stage are a separate continuum with signals of precision `α_x`.
- Each of the `N` traders has CARA risk aversion `N * γ` (aggregate risk tolerance `1/γ`).

Every step is proved with no `sorry`, no new axioms, and no `native_decide`:
- Derivation of the reduced equation `γ B Q(y) = (s + y)(τ y - k e)` from the traders' FOC.
- True price precision `1 / α_z = e / α_x + 1 / (B² α_ε) = e / α_x + y / α_θ`.
- Existence and uniqueness of the positive equilibrium `(B, y)`.
- Strict monotonicity of `B` and `α_z` in `N` (strategic, `k = 1`).
- Market power alone (`k = 1` vs `k = 0` at fixed `N`) strictly lowers `B` and `α_z`.
- Same-`N` price takers (`k = 0`) strictly lie below the continuum (`e = 0`).
- Uniqueness region comparison under condition (3): `α_z ≤ √(2π α_x) - α_θ`.
- Concrete separating instance at `α_x = α_ε = α_θ = 2, γ = 1/2, N = 2`.
-/

section FiniteAlphaXMO

/-- Signal weight `τ = α_x / (α_x + α_θ)`. -/
noncomputable def tauMO (αx αθ : ℝ) : ℝ := αx / (αx + αθ)

/-- `s(e) = 1 + e (1/τ - 1) = 1 + e (α_θ / α_x)`. -/
noncomputable def sMO (e αx αθ : ℝ) : ℝ := 1 + e * (αθ / αx)

/-- Scaled conditional variance factor
`Q(y) = (τ / α_x) (y + e / τ)² + (e - e²) / α_x + y / α_θ`. -/
noncomputable def QMO (e αx αθ y : ℝ) : ℝ :=
  (tauMO αx αθ / αx) * (y + e / tauMO αx αθ) ^ 2 + (e - e ^ 2) / αx + y / αθ

/-- True equilibrium price signal precision `α_z = (e / α_x + y / α_θ)⁻¹`. -/
noncomputable def alphaZMO (e αx αθ y : ℝ) : ℝ := (e / αx + y / αθ)⁻¹

/-- `λ * B = 1 / (s + y)`. -/
noncomputable def lamBMO (e αx αθ y : ℝ) : ℝ := 1 / (sMO e αx αθ + y)

/-- Conditional variance of `θ - p` given `x_i` in the pure market-order game. -/
noncomputable def VMMO (e αx αθ y : ℝ) : ℝ :=
  (1 - (1 - e) * lamBMO e αx αθ y) ^ 2 / (αx + αθ) +
    (lamBMO e αx αθ y) ^ 2 * ((e - e ^ 2) / αx + y / αθ)

/-- Traders' first-order condition for market orders (`k = 1` strategic, `k = 0` price taker). -/
def moFOC (e k γ αx αε αθ B y : ℝ) : Prop :=
  y = αθ / (αε * B ^ 2) ∧
  (1 - (1 - e) * lamBMO e αx αθ y) * tauMO αx αθ =
    (1 + k) * e * lamBMO e αx αθ y + γ * B * VMMO e αx αθ y

/-- Reduced equilibrium equation `γ B Q(y) = (s + y)(τ y - k e)`. -/
def moEq (e k γ αx αε αθ B y : ℝ) : Prop :=
  y = αθ / (αε * B ^ 2) ∧
  γ * B * QMO e αx αθ y = (sMO e αx αθ + y) * (tauMO αx αθ * y - k * e)

lemma tauMO_pos {αx αθ : ℝ} (hαx : 0 < αx) (hαθ : 0 < αθ) : 0 < tauMO αx αθ :=
  div_pos hαx (add_pos hαx hαθ)

lemma tauMO_lt_one {αx αθ : ℝ} (hαx : 0 < αx) (hαθ : 0 < αθ) : tauMO αx αθ < 1 := by
  unfold tauMO
  rw [div_lt_one (add_pos hαx hαθ)]
  linarith

lemma sMO_pos {e αx αθ : ℝ} (he0 : 0 ≤ e) (hαx : 0 < αx) (hαθ : 0 < αθ) :
    0 < sMO e αx αθ := by
  unfold sMO
  have h : 0 ≤ e * (αθ / αx) := mul_nonneg he0 (le_of_lt (div_pos hαθ hαx))
  linarith

lemma QMO_pos {e αx αθ y : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hαx : 0 < αx) (hαθ : 0 < αθ) (hy : 0 < y) :
    0 < QMO e αx αθ y := by
  unfold QMO
  have ht : 0 < tauMO αx αθ := tauMO_pos hαx hαθ
  have h1 : 0 ≤ (tauMO αx αθ / αx) * (y + e / tauMO αx αθ) ^ 2 :=
    mul_nonneg (le_of_lt (div_pos ht hαx)) (sq_nonneg _)
  have h2 : 0 ≤ (e - e ^ 2) / αx := div_nonneg (by nlinarith) (le_of_lt hαx)
  have h3 : 0 < y / αθ := div_pos hy hαθ
  linarith

lemma QMO_nonneg {e αx αθ y : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hαx : 0 < αx) (hαθ : 0 < αθ) (hy : 0 ≤ y) :
    0 ≤ QMO e αx αθ y := by
  unfold QMO
  have ht : 0 < tauMO αx αθ := tauMO_pos hαx hαθ
  have h1 : 0 ≤ (tauMO αx αθ / αx) * (y + e / tauMO αx αθ) ^ 2 :=
    mul_nonneg (le_of_lt (div_pos ht hαx)) (sq_nonneg _)
  have h2 : 0 ≤ (e - e ^ 2) / αx := div_nonneg (by nlinarith) (le_of_lt hαx)
  have h3 : 0 ≤ y / αθ := div_nonneg hy (le_of_lt hαθ)
  linarith

/-- True price precision identity: `1 / α_z = 1 / (N α_x) + 1 / (B² α_ε)` when `e = 1/N`. -/
lemma alphaZMO_inv_eq_true {e αx αε αθ B y : ℝ}
    (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ) (hB : 0 < B)
    (hy : y = αθ / (αε * B ^ 2)) :
    (alphaZMO e αx αθ y)⁻¹ = e / αx + 1 / (B ^ 2 * αε) := by
  unfold alphaZMO
  rw [inv_inv, hy]
  field_simp [ne_of_gt hαx, ne_of_gt hαε, ne_of_gt hαθ, ne_of_gt hB]

lemma VMMO_mul_sq {e αx αθ y : ℝ} (he0 : 0 ≤ e) (hαx : 0 < αx) (hαθ : 0 < αθ) (hy : 0 < y) :
    (sMO e αx αθ + y) ^ 2 * VMMO e αx αθ y = QMO e αx αθ y := by
  have hs : 0 < sMO e αx αθ + y := add_pos (sMO_pos he0 hαx hαθ) hy
  have hs_ne : sMO e αx αθ + y ≠ 0 := ne_of_gt hs
  have hαx_ne : αx ≠ 0 := ne_of_gt hαx
  have hαθ_ne : αθ ≠ 0 := ne_of_gt hαθ
  have hsum_ne : αx + αθ ≠ 0 := ne_of_gt (add_pos hαx hαθ)
  unfold VMMO QMO lamBMO sMO tauMO
  field_simp [hs_ne, hαx_ne, hαθ_ne, hsum_ne]
  ring

/-- Exact equivalence between the traders' first-order condition and the reduced equation. -/
theorem moFOC_iff_moEq {e k γ αx αε αθ B y : ℝ}
    (he0 : 0 ≤ e) (hαx : 0 < αx) (hαθ : 0 < αθ) (hy : 0 < y) :
    moFOC e k γ αx αε αθ B y ↔ moEq e k γ αx αε αθ B y := by
  have hs : 0 < sMO e αx αθ + y := add_pos (sMO_pos he0 hαx hαθ) hy
  have hs_ne : sMO e αx αθ + y ≠ 0 := ne_of_gt hs
  have hsq_ne : (sMO e αx αθ + y) ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
  have hαx_ne : αx ≠ 0 := ne_of_gt hαx
  have hsum_ne : αx + αθ ≠ 0 := ne_of_gt (add_pos hαx hαθ)
  unfold moFOC moEq
  constructor
  · rintro ⟨hyB, hfoc⟩
    refine ⟨hyB, ?_⟩
    have hmul := congrArg (fun t => (sMO e αx αθ + y) ^ 2 * t) hfoc
    have hvm : (sMO e αx αθ + y) ^ 2 * (γ * B * VMMO e αx αθ y) = γ * B * QMO e αx αθ y := by
      rw [← mul_assoc, mul_comm ((sMO e αx αθ + y) ^ 2) (γ * B), mul_assoc,
        VMMO_mul_sq he0 hαx hαθ hy]
    have hlhs : (sMO e αx αθ + y) ^ 2 * ((1 - (1 - e) * lamBMO e αx αθ y) * tauMO αx αθ) -
        (sMO e αx αθ + y) ^ 2 * ((1 + k) * e * lamBMO e αx αθ y) =
        (sMO e αx αθ + y) * (tauMO αx αθ * y - k * e) := by
      unfold lamBMO sMO tauMO
      field_simp [hs_ne, hαx_ne, hsum_ne]
      ring
    linarith [hmul, hvm, hlhs]
  · rintro ⟨hyB, heq⟩
    refine ⟨hyB, ?_⟩
    apply mul_left_cancel₀ hsq_ne
    have hvm : (sMO e αx αθ + y) ^ 2 * (γ * B * VMMO e αx αθ y) = γ * B * QMO e αx αθ y := by
      rw [← mul_assoc, mul_comm ((sMO e αx αθ + y) ^ 2) (γ * B), mul_assoc,
        VMMO_mul_sq he0 hαx hαθ hy]
    have hlhs : (sMO e αx αθ + y) ^ 2 * ((1 - (1 - e) * lamBMO e αx αθ y) * tauMO αx αθ) -
        (sMO e αx αθ + y) ^ 2 * ((1 + k) * e * lamBMO e αx αθ y) =
        (sMO e αx αθ + y) * (tauMO αx αθ * y - k * e) := by
      unfold lamBMO sMO tauMO
      field_simp [hs_ne, hαx_ne, hsum_ne]
      ring
    linarith [heq, hvm, hlhs]

/-- Expanded polynomial form of `Q(y) = a y² + b y + c`. -/
lemma QMO_expand {e αx αθ y : ℝ} (hαx : 0 < αx) (hαθ : 0 < αθ) :
    QMO e αx αθ y =
      (tauMO αx αθ / αx) * y ^ 2 +
      (2 * e / αx + 1 / αθ) * y +
      (e ^ 2 / (tauMO αx αθ * αx) + (e - e ^ 2) / αx) := by
  have ht_ne : tauMO αx αθ ≠ 0 := ne_of_gt (tauMO_pos hαx hαθ)
  have hαx_ne : αx ≠ 0 := ne_of_gt hαx
  have hαθ_ne : αθ ≠ 0 := ne_of_gt hαθ
  unfold QMO
  field_simp [ht_ne, hαx_ne, hαθ_ne]
  ring

/-- Core algebraic monotonicity (no derivatives needed):
`y ↦ (s + y) y / Q(y)` is strictly increasing on `(0, ∞)`. -/
lemma mo_core_strict_mono {e αx αθ y₁ y₂ : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hαx : 0 < αx) (hαθ : 0 < αθ)
    (hy₁ : 0 < y₁) (hy : y₁ < y₂) :
    (sMO e αx αθ + y₁) * y₁ * QMO e αx αθ y₂ <
    (sMO e αx αθ + y₂) * y₂ * QMO e αx αθ y₁ := by
  set a := tauMO αx αθ / αx
  set b := 2 * e / αx + 1 / αθ
  set c := e ^ 2 / (tauMO αx αθ * αx) + (e - e ^ 2) / αx
  set s := sMO e αx αθ
  have hQ₁ : QMO e αx αθ y₁ = a * y₁ ^ 2 + b * y₁ + c := QMO_expand hαx hαθ
  have hQ₂ : QMO e αx αθ y₂ = a * y₂ ^ 2 + b * y₂ + c := QMO_expand hαx hαθ
  rw [hQ₁, hQ₂]
  have hdiff : (s + y₂) * y₂ * (a * y₁ ^ 2 + b * y₁ + c) -
      (s + y₁) * y₁ * (a * y₂ ^ 2 + b * y₂ + c) =
      (y₂ - y₁) * ((b - a * s) * y₁ * y₂ + c * (y₁ + y₂ + s)) := by ring
  have hbas : 0 < b - a * s := by
    have hαx_ne : αx ≠ 0 := ne_of_gt hαx
    have hαθ_ne : αθ ≠ 0 := ne_of_gt hαθ
    have hsum_pos : 0 < αx + αθ := add_pos hαx hαθ
    have hsum_ne : αx + αθ ≠ 0 := ne_of_gt hsum_pos
    have hident : b - a * s = e * (1 + tauMO αx αθ) / αx + αx / (αθ * (αx + αθ)) := by
      dsimp only [a, b, s]
      unfold sMO tauMO
      field_simp [hαx_ne, hαθ_ne, hsum_ne]
      ring
    rw [hident]
    have h1 : 0 ≤ e * (1 + tauMO αx αθ) / αx :=
      div_nonneg (mul_nonneg he0 (by linarith [tauMO_pos hαx hαθ])) (le_of_lt hαx)
    have h2 : 0 < αx / (αθ * (αx + αθ)) := div_pos hαx (mul_pos hαθ hsum_pos)
    linarith
  have hc : 0 ≤ c := by
    dsimp only [c]
    have h1 : 0 ≤ e ^ 2 / (tauMO αx αθ * αx) :=
      div_nonneg (sq_nonneg e) (le_of_lt (mul_pos (tauMO_pos hαx hαθ) hαx))
    have h2 : 0 ≤ (e - e ^ 2) / αx := div_nonneg (by nlinarith) (le_of_lt hαx)
    linarith
  have hs : 0 < s := sMO_pos he0 hαx hαθ
  have hpos_rhs : 0 < (y₂ - y₁) * ((b - a * s) * y₁ * y₂ + c * (y₁ + y₂ + s)) := by
    apply mul_pos (sub_pos.mpr hy)
    have ht1 : 0 < (b - a * s) * y₁ * y₂ := mul_pos (mul_pos hbas hy₁) (lt_trans hy₁ hy)
    have ht2 : 0 ≤ c * (y₁ + y₂ + s) := mul_nonneg hc (by linarith)
    linarith
  linarith

/-- Strict monotonicity of the reduced ratio `y ↦ (s + y)(τ y - k e) / Q(y)` for `k ≥ 0`. -/
lemma mo_ratio_strict_mono {e k αx αθ y₁ y₂ : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hk : 0 ≤ k) (hαx : 0 < αx) (hαθ : 0 < αθ)
    (hy₁ : 0 < y₁) (hy : y₁ < y₂) (hpos : 0 < tauMO αx αθ * y₁ - k * e) :
    (sMO e αx αθ + y₁) * (tauMO αx αθ * y₁ - k * e) * QMO e αx αθ y₂ <
    (sMO e αx αθ + y₂) * (tauMO αx αθ * y₂ - k * e) * QMO e αx αθ y₁ := by
  have hy₂ : 0 < y₂ := lt_trans hy₁ hy
  have hcore := mo_core_strict_mono he0 he1 hαx hαθ hy₁ hy
  have hlin : (tauMO αx αθ * y₁ - k * e) * y₂ ≤ (tauMO αx αθ * y₂ - k * e) * y₁ := by
    have : 0 ≤ k * e * (y₂ - y₁) := mul_nonneg (mul_nonneg hk he0) (le_of_lt (sub_pos.mpr hy))
    nlinarith
  have hQ₁ : 0 < QMO e αx αθ y₁ := QMO_pos he0 he1 hαx hαθ hy₁
  have hQ₂ : 0 < QMO e αx αθ y₂ := QMO_pos he0 he1 hαx hαθ hy₂
  have hstep1 :
      ((sMO e αx αθ + y₁) * y₁ * QMO e αx αθ y₂) * ((tauMO αx αθ * y₁ - k * e) / y₁) <
      ((sMO e αx αθ + y₂) * y₂ * QMO e αx αθ y₁) * ((tauMO αx αθ * y₁ - k * e) / y₁) :=
    mul_lt_mul_of_pos_right hcore (div_pos hpos hy₁)
  have hstep2 :
      (tauMO αx αθ * y₁ - k * e) / y₁ ≤ (tauMO αx αθ * y₂ - k * e) / y₂ := by
    rw [div_le_div_iff₀ hy₁ hy₂]; exact hlin
  have hstep3 :
      ((sMO e αx αθ + y₂) * y₂ * QMO e αx αθ y₁) * ((tauMO αx αθ * y₁ - k * e) / y₁) ≤
      ((sMO e αx αθ + y₂) * y₂ * QMO e αx αθ y₁) * ((tauMO αx αθ * y₂ - k * e) / y₂) :=
    mul_le_mul_of_nonneg_left hstep2 (le_of_lt (mul_pos (mul_pos (add_pos (sMO_pos he0 hαx hαθ) hy₂) hy₂) hQ₁))
  have hlhs : ((sMO e αx αθ + y₁) * y₁ * QMO e αx αθ y₂) * ((tauMO αx αθ * y₁ - k * e) / y₁) =
      (sMO e αx αθ + y₁) * (tauMO αx αθ * y₁ - k * e) * QMO e αx αθ y₂ := by
    field_simp [ne_of_gt hy₁]
  have hrhs : ((sMO e αx αθ + y₂) * y₂ * QMO e αx αθ y₁) * ((tauMO αx αθ * y₂ - k * e) / y₂) =
      (sMO e αx αθ + y₂) * (tauMO αx αθ * y₂ - k * e) * QMO e αx αθ y₁ := by
    field_simp [ne_of_gt hy₂]
  linarith

/-- Helper: `B = √(α_θ / α_ε) / √y` satisfies `y = α_θ / (α_ε * B²)`. -/
lemma B_sq_eq {αθ αε B y : ℝ} (hαθ : 0 < αθ) (hαε : 0 < αε) (hB : 0 < B) (hy : 0 < y)
    (hyB : y = αθ / (αε * B ^ 2)) :
    B * Real.sqrt y = Real.sqrt (αθ / αε) := by
  have h1 : B ^ 2 * y = αθ / αε := by
    rw [hyB]; field_simp [ne_of_gt hαε, ne_of_gt hB]
  have h2 : (B * Real.sqrt y) ^ 2 = αθ / αε := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hy), h1]
  rw [← h2, Real.sqrt_sq (mul_nonneg (le_of_lt hB) (Real.sqrt_nonneg y))]

/-- Uniqueness of the positive equilibrium `(B, y)` in the finite-`α_x` market-order game. -/
theorem mo_root_unique {e k γ αx αε αθ B₁ B₂ y₁ y₂ : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hk : 0 ≤ k)
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : moEq e k γ αx αε αθ B₁ y₁) (h₂ : moEq e k γ αx αε αθ B₂ y₂) :
    y₁ = y₂ ∧ B₁ = B₂ := by
  have hpos_of_eq : ∀ {B y : ℝ}, 0 < B → 0 < y → moEq e k γ αx αε αθ B y →
      0 < tauMO αx αθ * y - k * e := by
    intro B y hB hy heq
    have hQ : 0 < QMO e αx αθ y := QMO_pos he0 he1 hαx hαθ hy
    have hs : 0 < sMO e αx αθ + y := add_pos (sMO_pos he0 hαx hαθ) hy
    have hlhs : 0 < γ * B * QMO e αx αθ y := mul_pos (mul_pos hγ hB) hQ
    rw [heq.2] at hlhs
    exact pos_of_mul_pos_right hlhs (le_of_lt hs)
  have hlt_absurd : ∀ {Ba Bb ya yb : ℝ}, 0 < Ba → 0 < Bb → 0 < ya → 0 < yb →
      moEq e k γ αx αε αθ Ba ya → moEq e k γ αx αε αθ Bb yb → ya < yb → False := by
    intro Ba Bb ya yb hBa hBb hya hyb ha hb hlt
    have hposa := hpos_of_eq hBa hya ha
    have hrat := mo_ratio_strict_mono he0 he1 hk hαx hαθ hya hlt hposa
    have hmul_a : (sMO e αx αθ + ya) * (tauMO αx αθ * ya - k * e) = γ * Ba * QMO e αx αθ ya := ha.2.symm
    have hmul_b : (sMO e αx αθ + yb) * (tauMO αx αθ * yb - k * e) = γ * Bb * QMO e αx αθ yb := hb.2.symm
    rw [hmul_a, hmul_b] at hrat
    have hQpos : 0 < QMO e αx αθ ya * QMO e αx αθ yb :=
      mul_pos (QMO_pos he0 he1 hαx hαθ hya) (QMO_pos he0 he1 hαx hαθ hyb)
    have hB_lt : Ba < Bb := by
      have : γ * Ba * (QMO e αx αθ ya * QMO e αx αθ yb) <
          γ * Bb * (QMO e αx αθ ya * QMO e αx αθ yb) := by linarith
      have : γ * Ba < γ * Bb := lt_of_mul_lt_mul_right this (le_of_lt hQpos)
      exact lt_of_mul_lt_mul_left this (le_of_lt hγ)
    have hsq_lt : Ba ^ 2 < Bb ^ 2 := by nlinarith
    have hyb_lt : yb < ya := by
      rw [ha.1, hb.1]
      exact div_lt_div_of_pos_left hαθ (mul_pos hαε (sq_pos_of_pos hBa))
        (mul_lt_mul_of_pos_left hsq_lt hαε)
    linarith
  have hyeq : y₁ = y₂ := by
    rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
    · exact absurd (hlt_absurd hB₁ hB₂ hy₁ hy₂ h₁ h₂ hlt) id
    · exact heq
    · exact absurd (hlt_absurd hB₂ hB₁ hy₂ hy₁ h₂ h₁ hgt) id
  refine ⟨hyeq, ?_⟩
  have hsq_eq : B₁ ^ 2 = B₂ ^ 2 := by
    have h1 := h₁.1
    have h2 := h₂.1
    rw [hyeq] at h1
    have heq_div : αθ / (αε * B₁ ^ 2) = αθ / (αε * B₂ ^ 2) := by linarith
    have hdenom : B₁ ^ 2 = B₂ ^ 2 := by
      have := congrArg (fun t => t⁻¹) heq_div
      simp only [inv_div] at this
      have := congrArg (fun t => αθ * t) this
      field_simp [ne_of_gt hαθ, ne_of_gt hαε] at this
      exact this
    exact hdenom
  nlinarith

/-- **Existence** of a positive equilibrium `(B, y)` for every `e ∈ [0, 1]`, `k ≥ 0`,
and positive parameters `γ, α_x, α_ε, α_θ > 0` (by intermediate value theorem). -/
theorem mo_root_exists {e k γ αx αε αθ : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hk : 0 ≤ k)
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ) :
    ∃ B y : ℝ, 0 < B ∧ 0 < y ∧ moEq e k γ αx αε αθ B y := by
  set τ := tauMO αx αθ
  set s := sMO e αx αθ
  set C := γ * Real.sqrt (αθ / αε)
  have hτ : 0 < τ := tauMO_pos hαx hαθ
  have hs : 0 < s := sMO_pos he0 hαx hαθ
  have hC : 0 < C := mul_pos hγ (Real.sqrt_pos.mpr (div_pos hαθ hαε))
  set g : ℝ → ℝ := fun y => (s + y) * (τ * y - k * e) * Real.sqrt y - C * QMO e αx αθ y
  have hcont : Continuous g := by
    unfold g QMO
    continuity
  -- Lower point y_lo > 0 with g(y_lo) < 0
  have hlo : ∃ y_lo : ℝ, 0 < y_lo ∧ g y_lo < 0 := by
    by_cases hke : 0 < k * e
    · refine ⟨k * e / τ, div_pos hke hτ, ?_⟩
      dsimp only [g]
      have hzero : τ * (k * e / τ) - k * e = 0 := by field_simp [ne_of_gt hτ]; ring
      rw [hzero, mul_zero, zero_mul, zero_sub]
      exact neg_lt_zero.mpr (mul_pos hC (QMO_pos he0 he1 hαx hαθ (div_pos hke hτ)))
    · have hke0 : k * e = 0 := le_antisymm (not_lt.mp hke) (mul_nonneg hk he0)
      set a := τ / αx
      set b := 2 * e / αx + 1 / αθ
      set c := e ^ 2 / (τ * αx) + (e - e ^ 2) / αx
      have hc : 0 ≤ c := by
        dsimp only [c]
        have h1 : 0 ≤ e ^ 2 / (τ * αx) := div_nonneg (sq_nonneg e) (le_of_lt (mul_pos hτ hαx))
        have h2 : 0 ≤ (e - e ^ 2) / αx := div_nonneg (by nlinarith) (le_of_lt hαx)
        linarith
      have hε : 0 < C / (αθ * (s + 1) * τ) :=
        div_pos hC (mul_pos (mul_pos hαθ (by linarith)) hτ)
      set δ := min 1 ((C / (αθ * (s + 1) * τ) / 2) ^ 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (by linarith))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hsqrt_lt : Real.sqrt δ < C / (αθ * (s + 1) * τ) := by
        have hle : δ ≤ (C / (αθ * (s + 1) * τ) / 2) ^ 2 := min_le_right _ _
        calc Real.sqrt δ ≤ Real.sqrt ((C / (αθ * (s + 1) * τ) / 2) ^ 2) := Real.sqrt_le_sqrt hle
          _ = C / (αθ * (s + 1) * τ) / 2 := Real.sqrt_sq (by linarith)
          _ < C / (αθ * (s + 1) * τ) := by linarith
      refine ⟨δ, hδ_pos, ?_⟩
      dsimp only [g]
      rw [hke0, sub_zero]
      have hQ_ge : δ / αθ ≤ QMO e αx αθ δ := by
        rw [QMO_expand hαx hαθ]
        have h1 : 0 ≤ (tauMO αx αθ / αx) * δ ^ 2 := mul_nonneg (le_of_lt (div_pos hτ hαx)) (sq_nonneg _)
        have h2 : 0 ≤ (2 * e / αx) * δ := mul_nonneg (div_nonneg (by linarith) (le_of_lt hαx)) (le_of_lt hδ_pos)
        have h3 : 0 ≤ c := hc
        dsimp only [c] at h3
        have h4 : (2 * e / αx + 1 / αθ) * δ = (2 * e / αx) * δ + δ / αθ := by ring
        linarith
      have hupper : (s + δ) * (τ * δ) * Real.sqrt δ < C * (δ / αθ) := by
        have hmul1 : (s + δ) * τ * Real.sqrt δ ≤ (s + 1) * τ * Real.sqrt δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hτ))
            (Real.sqrt_nonneg δ)
        have hmul2 : (s + 1) * τ * Real.sqrt δ < C / αθ := by
          have : (s + 1) * τ * (C / (αθ * (s + 1) * τ)) = C / αθ := by
            field_simp [ne_of_gt hαθ, ne_of_gt (show 0 < s + 1 by linarith), ne_of_gt hτ]
          have hst : 0 < (s + 1) * τ := mul_pos (by linarith) hτ
          linarith [mul_lt_mul_of_pos_left hsqrt_lt hst]
        have : (s + δ) * τ * Real.sqrt δ < C / αθ := lt_of_le_of_lt hmul1 hmul2
        have hres := mul_lt_mul_of_pos_right this hδ_pos
        linarith [show C / αθ * δ = C * (δ / αθ) by ring]
      have hCQ : C * (δ / αθ) ≤ C * QMO e αx αθ δ := mul_le_mul_of_nonneg_left hQ_ge (le_of_lt hC)
      linarith
  obtain ⟨y_lo, hy_lo_pos, hg_lo⟩ := hlo
  -- Upper point y_hi > y_lo with g(y_hi) > 0
  set a := τ / αx
  set b := 2 * e / αx + 1 / αθ
  set c := e ^ 2 / (τ * αx) + (e - e ^ 2) / αx
  set M := a + b + c
  have hM_pos : 0 < M := by
    have ha : 0 < a := div_pos hτ hαx
    have hb : 0 < b := add_pos_of_nonneg_of_pos (div_nonneg (by linarith) (le_of_lt hαx)) (div_pos one_pos hαθ)
    have hc : 0 ≤ c := by
      have h1 : 0 ≤ e ^ 2 / (τ * αx) := div_nonneg (sq_nonneg e) (le_of_lt (mul_pos hτ hαx))
      have h2 : 0 ≤ (e - e ^ 2) / αx := div_nonneg (by nlinarith) (le_of_lt hαx)
      linarith
    linarith
  set y_hi := max (max y_lo 1) (max (2 * k * e / τ) ((2 * C * M / τ + 1) ^ 2))
  have hy_lo_le : y_lo ≤ y_hi := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1_le : 1 ≤ y_hi := le_trans (le_max_right _ _) (le_max_left _ _)
  have hke_le : 2 * k * e / τ ≤ y_hi := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsq_le : (2 * C * M / τ + 1) ^ 2 ≤ y_hi := le_trans (le_max_right _ _) (le_max_right _ _)
  have hy_hi_pos : 0 < y_hi := lt_of_lt_of_le one_pos h1_le
  have hg_hi : 0 < g y_hi := by
    dsimp only [g]
    have hsqrt_gt : 2 * C * M / τ < Real.sqrt y_hi := by
      have hnn : 0 ≤ 2 * C * M / τ + 1 := by positivity
      calc 2 * C * M / τ < 2 * C * M / τ + 1 := by linarith
        _ = Real.sqrt ((2 * C * M / τ + 1) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt y_hi := Real.sqrt_le_sqrt hsq_le
    have hQ_le : QMO e αx αθ y_hi ≤ M * y_hi ^ 2 := by
      rw [QMO_expand hαx hαθ]
      have hb_nn : 0 ≤ b := add_nonneg (div_nonneg (by linarith) (le_of_lt hαx)) (le_of_lt (div_pos one_pos hαθ))
      have hc_nn : 0 ≤ c := by
        have h1 : 0 ≤ e ^ 2 / (τ * αx) := div_nonneg (sq_nonneg e) (le_of_lt (mul_pos hτ hαx))
        have h2 : 0 ≤ (e - e ^ 2) / αx := div_nonneg (by nlinarith) (le_of_lt hαx)
        linarith
      change a * y_hi ^ 2 + b * y_hi + c ≤ (a + b + c) * y_hi ^ 2
      have h1 : y_hi ≤ y_hi ^ 2 := by nlinarith
      have h2 : 1 ≤ y_hi ^ 2 := by nlinarith
      nlinarith
    have hlin_ge : τ / 2 * y_hi ≤ τ * y_hi - k * e := by
      have : 2 * k * e ≤ τ * y_hi := by
        have := mul_le_mul_of_nonneg_left hke_le (le_of_lt hτ)
        field_simp [ne_of_gt hτ] at this
        linarith
      linarith
    have hsy_ge : y_hi ≤ s + y_hi := by linarith
    have hprod_ge : (τ / 2) * y_hi ^ 2 * Real.sqrt y_hi ≤ (s + y_hi) * (τ * y_hi - k * e) * Real.sqrt y_hi := by
      have h1 : y_hi * ((τ / 2) * y_hi) ≤ (s + y_hi) * (τ * y_hi - k * e) :=
        mul_le_mul hsy_ge hlin_ge (by positivity) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg y_hi)
      linarith [show y_hi * (τ / 2 * y_hi) = τ / 2 * y_hi ^ 2 by ring]
    have hstrict : C * M * y_hi ^ 2 < (τ / 2) * y_hi ^ 2 * Real.sqrt y_hi := by
      have h1 : C * M < (τ / 2) * Real.sqrt y_hi := by
        have := mul_lt_mul_of_pos_left hsqrt_gt (half_pos hτ)
        field_simp [ne_of_gt hτ] at this
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hy_hi_pos)
      linarith
    have hCQ_le : C * QMO e αx αθ y_hi ≤ C * M * y_hi ^ 2 := by
      have := mul_le_mul_of_nonneg_left hQ_le (le_of_lt hC)
      linarith
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g y_lo) (g y_hi) := ⟨le_of_lt hg_lo, le_of_lt hg_hi⟩
  obtain ⟨y, ⟨hy_lo_y, _⟩, hy_zero⟩ := intermediate_value_Icc hy_lo_le hcont.continuousOn hmem
  have hy_pos : 0 < y := lt_of_lt_of_le hy_lo_pos hy_lo_y
  set B := Real.sqrt (αθ / αε) / Real.sqrt y
  have hB_pos : 0 < B := div_pos (Real.sqrt_pos.mpr (div_pos hαθ hαε)) (Real.sqrt_pos.mpr hy_pos)
  refine ⟨B, y, hB_pos, hy_pos, ?_, ?_⟩
  · dsimp only [B]
    rw [div_pow, Real.sq_sqrt (le_of_lt (div_pos hαθ hαε)), Real.sq_sqrt (le_of_lt hy_pos)]
    field_simp [ne_of_gt hαε, ne_of_gt hαθ, ne_of_gt hy_pos]
  · dsimp only [g] at hy_zero
    have hsy_eq : (s + y) * (τ * y - k * e) * Real.sqrt y = C * QMO e αx αθ y := by linarith
    have hsqrt_ne : Real.sqrt y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy_pos)
    apply mul_right_cancel₀ hsqrt_ne
    have hB_mul : γ * B * QMO e αx αθ y * Real.sqrt y = C * QMO e αx αθ y := by
      dsimp only [B, C]
      field_simp [hsqrt_ne]
    rw [hB_mul, hsy_eq]

/-- `∂Q/∂e` fix (Reader 4 point 1):
`Q(e₂) - Q(e₁) = (e₂ - e₁) * (2y + 1 + (e₁ + e₂)(1/τ - 1)) / α_x > 0`. -/
lemma QMO_strict_mono_e {e₁ e₂ αx αθ y : ℝ}
    (he₁ : 0 ≤ e₁) (he : e₁ < e₂) (hαx : 0 < αx) (hαθ : 0 < αθ) (hy : 0 < y) :
    QMO e₁ αx αθ y < QMO e₂ αx αθ y := by
  have hαx_ne : αx ≠ 0 := ne_of_gt hαx
  have hαθ_ne : αθ ≠ 0 := ne_of_gt hαθ
  have hsum_ne : αx + αθ ≠ 0 := ne_of_gt (add_pos hαx hαθ)
  have hdiff : QMO e₂ αx αθ y - QMO e₁ αx αθ y =
      (e₂ - e₁) * (2 * y + 1 + (e₁ + e₂) * (αθ / αx)) / αx := by
    unfold QMO tauMO
    field_simp [hαx_ne, hαθ_ne, hsum_ne]
    ring
  have hpos : 0 < (e₂ - e₁) * (2 * y + 1 + (e₁ + e₂) * (αθ / αx)) / αx := by
    apply div_pos _ hαx
    apply mul_pos (sub_pos.mpr he)
    have h1 : 0 ≤ (e₁ + e₂) * (αθ / αx) :=
      mul_nonneg (by linarith) (le_of_lt (div_pos hαθ hαx))
    linarith
  linarith

/-- **Strict monotonicity in `N` (strategic, `k = 1`):**
if `0 ≤ e₁ < e₂ ≤ 1`, then `B(e₂) < B(e₁)` and `α_z(e₂) < α_z(e₁)`. -/
theorem mo_strategic_strict_mono_e {e₁ e₂ γ αx αε αθ B₁ B₂ y₁ y₂ : ℝ}
    (he₁0 : 0 ≤ e₁) (he : e₁ < e₂) (he₂1 : e₂ ≤ 1)
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (h₁ : moEq e₁ 1 γ αx αε αθ B₁ y₁) (h₂ : moEq e₂ 1 γ αx αε αθ B₂ y₂) :
    y₁ < y₂ ∧ B₂ < B₁ ∧ alphaZMO e₂ αx αθ y₂ < alphaZMO e₁ αx αθ y₁ := by
  have hQ₂_gt : QMO e₁ αx αθ y₂ < QMO e₂ αx αθ y₂ :=
    QMO_strict_mono_e he₁0 he hαx hαθ hy₂
  have hQ₁_pos : 0 < QMO e₁ αx αθ y₂ := QMO_pos he₁0 (by linarith) hαx hαθ hy₂
  have hpos₂ : 0 < tauMO αx αθ * y₂ - 1 * e₂ := by
    have hlhs : 0 < γ * B₂ * QMO e₂ αx αθ y₂ :=
      mul_pos (mul_pos hγ hB₂) (QMO_pos (by linarith) he₂1 hαx hαθ hy₂)
    rw [h₂.2] at hlhs
    exact pos_of_mul_pos_right hlhs (le_of_lt (add_pos (sMO_pos (by linarith) hαx hαθ) hy₂))
  have hrhs_lt : (sMO e₂ αx αθ + y₂) * (tauMO αx αθ * y₂ - 1 * e₂) <
      (sMO e₁ αx αθ + y₂) * (tauMO αx αθ * y₂ - 1 * e₁) := by
    have hs_lt : sMO e₁ αx αθ < sMO e₂ αx αθ := by
      unfold sMO
      have : 0 < (e₂ - e₁) * (αθ / αx) := mul_pos (sub_pos.mpr he) (div_pos hαθ hαx)
      linarith
    have hdiff : (sMO e₁ αx αθ + y₂) * (tauMO αx αθ * y₂ - 1 * e₁) -
        (sMO e₂ αx αθ + y₂) * (tauMO αx αθ * y₂ - 1 * e₂) =
        (e₂ - e₁) * (sMO e₁ αx αθ + y₂ + (αθ / αx) * (e₂ - tauMO αx αθ * y₂)) := by
      unfold sMO; ring
    have hfac : 0 < sMO e₁ αx αθ + y₂ + (αθ / αx) * (e₂ - tauMO αx αθ * y₂) := by
      have hαx_ne : αx ≠ 0 := ne_of_gt hαx
      have hsum_ne : αx + αθ ≠ 0 := ne_of_gt (add_pos hαx hαθ)
      have hident : sMO e₁ αx αθ + y₂ + (αθ / αx) * (e₂ - tauMO αx αθ * y₂) =
          1 + (e₁ + e₂) * (αθ / αx) + tauMO αx αθ * y₂ := by
        unfold sMO tauMO
        field_simp [hαx_ne, hsum_ne]
        ring
      rw [hident]
      have h1 : 0 ≤ (e₁ + e₂) * (αθ / αx) := mul_nonneg (by linarith) (le_of_lt (div_pos hαθ hαx))
      have h2 : 0 < tauMO αx αθ * y₂ := mul_pos (tauMO_pos hαx hαθ) hy₂
      linarith
    have := mul_pos (sub_pos.mpr he) hfac
    linarith
  have hQ_ineq : γ * B₂ * QMO e₁ αx αθ y₂ < (sMO e₁ αx αθ + y₂) * (tauMO αx αθ * y₂ - 1 * e₁) := by
    have h1 : γ * B₂ * QMO e₁ αx αθ y₂ < γ * B₂ * QMO e₂ αx αθ y₂ :=
      mul_lt_mul_of_pos_left hQ₂_gt (mul_pos hγ hB₂)
    linarith [h₂.2]
  have hy_lt : y₁ < y₂ := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have hB_eq : B₁ = B₂ := by
        have : B₁ ^ 2 = B₂ ^ 2 := by
          have := congrArg (fun t => t⁻¹) (h₁.1.symm.trans h₂.1)
          simp only [inv_div] at this
          have := congrArg (fun t => αθ * t) this
          field_simp [ne_of_gt hαθ, ne_of_gt hαε] at this
          exact this
        nlinarith
      subst hB_eq
      linarith [h₁.2]
    · have hB_lt : B₁ < B₂ := by
        have hsq : B₁ ^ 2 < B₂ ^ 2 := by
          by_contra hle; push Not at hle
          have : y₁ ≤ y₂ := by
            rw [h₁.1, h₂.1]
            exact div_le_div_of_nonneg_left (le_of_lt hαθ) (mul_pos hαε (sq_pos_of_pos hB₂))
              (mul_le_mul_of_nonneg_left hle (le_of_lt hαε))
          linarith
        nlinarith
      have hrat := mo_ratio_strict_mono (k := 1) he₁0 (by linarith) (by norm_num) hαx hαθ hy₂ hgt
        (by linarith [hpos₂, he])
      have hmul_b : (sMO e₁ αx αθ + y₁) * (tauMO αx αθ * y₁ - 1 * e₁) = γ * B₁ * QMO e₁ αx αθ y₁ := h₁.2.symm
      rw [hmul_b] at hrat
      have h1 : γ * B₂ * QMO e₁ αx αθ y₂ * QMO e₁ αx αθ y₁ <
          (sMO e₁ αx αθ + y₂) * (tauMO αx αθ * y₂ - 1 * e₁) * QMO e₁ αx αθ y₁ :=
        mul_lt_mul_of_pos_right hQ_ineq (QMO_pos he₁0 (by linarith) hαx hαθ hy₁)
      have h2 : γ * B₂ < γ * B₁ := by
        have hQprod : 0 < QMO e₁ αx αθ y₂ * QMO e₁ αx αθ y₁ :=
          mul_pos hQ₁_pos (QMO_pos he₁0 (by linarith) hαx hαθ hy₁)
        have : γ * B₂ * (QMO e₁ αx αθ y₂ * QMO e₁ αx αθ y₁) <
            γ * B₁ * (QMO e₁ αx αθ y₂ * QMO e₁ αx αθ y₁) := by linarith
        exact lt_of_mul_lt_mul_right this (le_of_lt hQprod)
      linarith [mul_lt_mul_of_pos_left hB_lt hγ]
  have hB_lt : B₂ < B₁ := by
    have hsq : B₂ ^ 2 < B₁ ^ 2 := by
      by_contra hle; push Not at hle
      have : y₂ ≤ y₁ := by
        rw [h₁.1, h₂.1]
        exact div_le_div_of_nonneg_left (le_of_lt hαθ) (mul_pos hαε (sq_pos_of_pos hB₁))
          (mul_le_mul_of_nonneg_left hle (le_of_lt hαε))
      linarith
    nlinarith
  have hαz_lt : alphaZMO e₂ αx αθ y₂ < alphaZMO e₁ αx αθ y₁ := by
    unfold alphaZMO
    apply inv_strictAnti₀
    · exact add_pos_of_nonneg_of_pos (div_nonneg he₁0 (le_of_lt hαx)) (div_pos hy₁ hαθ)
    · exact add_lt_add (div_lt_div_of_pos_right he hαx) (div_lt_div_of_pos_right hy_lt hαθ)
  exact ⟨hy_lt, hB_lt, hαz_lt⟩

/-- **Market power alone (same `N`, `k = 1` vs `k = 0`):**
strategic behavior strictly lowers `B` and `α_z`. -/
theorem mo_market_power_lowers {e γ αx αε αθ Bs Bp ys yp : ℝ}
    (he0 : 0 < e) (he1 : e ≤ 1)
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hBs : 0 < Bs) (hBp : 0 < Bp) (hys : 0 < ys) (hyp : 0 < yp)
    (hs : moEq e 1 γ αx αε αθ Bs ys) (hp : moEq e 0 γ αx αε αθ Bp yp) :
    yp < ys ∧ Bs < Bp ∧ alphaZMO e αx αθ ys < alphaZMO e αx αθ yp := by
  have hQ_ineq : γ * Bs * QMO e αx αθ ys < (sMO e αx αθ + ys) * (tauMO αx αθ * ys - 0 * e) := by
    rw [hs.2]
    have hs_pos : 0 < sMO e αx αθ + ys := add_pos (sMO_pos (le_of_lt he0) hαx hαθ) hys
    apply mul_lt_mul_of_pos_left _ hs_pos
    linarith
  have hy_lt : yp < ys := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have hB_eq : Bs = Bp := by
        have := congrArg (fun t => t⁻¹) (hs.1.symm.trans hp.1)
        simp only [inv_div] at this
        have := congrArg (fun t => αθ * t) this
        field_simp [ne_of_gt hαθ, ne_of_gt hαε] at this
        nlinarith
      subst hB_eq
      linarith [hp.2]
    · have hB_lt : Bp < Bs := by
        have hsq : Bp ^ 2 < Bs ^ 2 := by
          by_contra hle; push Not at hle
          have : yp ≤ ys := by
            rw [hs.1, hp.1]
            exact div_le_div_of_nonneg_left (le_of_lt hαθ) (mul_pos hαε (sq_pos_of_pos hBs))
              (mul_le_mul_of_nonneg_left hle (le_of_lt hαε))
          linarith
        nlinarith
      have hrat := mo_ratio_strict_mono (le_of_lt he0) he1 (le_refl 0) hαx hαθ hys hgt
        (by linarith [mul_pos (tauMO_pos hαx hαθ) hys])
      rw [hp.2.symm] at hrat
      have h1 : γ * Bs * QMO e αx αθ ys * QMO e αx αθ yp <
          (sMO e αx αθ + ys) * (tauMO αx αθ * ys - 0 * e) * QMO e αx αθ yp :=
        mul_lt_mul_of_pos_right hQ_ineq (QMO_pos (le_of_lt he0) he1 hαx hαθ hyp)
      have hQprod : 0 < QMO e αx αθ ys * QMO e αx αθ yp :=
        mul_pos (QMO_pos (le_of_lt he0) he1 hαx hαθ hys) (QMO_pos (le_of_lt he0) he1 hαx hαθ hyp)
      have : γ * Bs * (QMO e αx αθ ys * QMO e αx αθ yp) <
          γ * Bp * (QMO e αx αθ ys * QMO e αx αθ yp) := by linarith
      have : γ * Bs < γ * Bp := lt_of_mul_lt_mul_right this (le_of_lt hQprod)
      linarith [mul_lt_mul_of_pos_left hB_lt hγ]
  have hB_lt : Bs < Bp := by
    have hsq : Bs ^ 2 < Bp ^ 2 := by
      by_contra hle; push Not at hle
      have : ys ≤ yp := by
        rw [hs.1, hp.1]
        exact div_le_div_of_nonneg_left (le_of_lt hαθ) (mul_pos hαε (sq_pos_of_pos hBp))
          (mul_le_mul_of_nonneg_left hle (le_of_lt hαε))
      linarith
    nlinarith
  have hαz_lt : alphaZMO e αx αθ ys < alphaZMO e αx αθ yp := by
    unfold alphaZMO
    apply inv_strictAnti₀
    · exact add_pos_of_nonneg_of_pos (div_nonneg (le_of_lt he0) (le_of_lt hαx)) (div_pos hyp hαθ)
    · linarith [div_lt_div_of_pos_right hy_lt hαθ]
  exact ⟨hy_lt, hB_lt, hαz_lt⟩

/-- **Same-`N` price takers strictly below the continuum** (Reader 4 point 2):
for every `0 < e ≤ 1`, `B(e, k=0) < B(∞)` and `α_z(e, k=0) < α_z(∞)`. -/
theorem mo_price_taker_lt_continuum {e γ αx αε αθ Bp Bc yp yc : ℝ}
    (he0 : 0 < e) (he1 : e ≤ 1)
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hBp : 0 < Bp) (hBc : 0 < Bc) (hyp : 0 < yp) (hyc : 0 < yc)
    (hp : moEq e 0 γ αx αε αθ Bp yp) (hc : moEq 0 0 γ αx αε αθ Bc yc) :
    yc < yp ∧ Bp < Bc ∧ alphaZMO e αx αθ yp < alphaZMO 0 αx αθ yc := by
  -- Reader 4's exact identity: (1 + y) Q_e - (s + y) Q_0 > 0
  have hkey : (sMO e αx αθ + yp) * QMO 0 αx αθ yp < (1 + yp) * QMO e αx αθ yp := by
    have hαx_ne : αx ≠ 0 := ne_of_gt hαx
    have hαθ_ne : αθ ≠ 0 := ne_of_gt hαθ
    have hsum_ne : αx + αθ ≠ 0 := ne_of_gt (add_pos hαx hαθ)
    have hident : (1 + yp) * QMO e αx αθ yp - (sMO e αx αθ + yp) * QMO 0 αx αθ yp =
        (e / αx) * ((1 + yp) * (2 * yp + 1 + e * (αθ / αx)) - ((1 - tauMO αx αθ) * yp ^ 2 + yp)) := by
      unfold QMO sMO tauMO
      field_simp [hαx_ne, hαθ_ne, hsum_ne]
      ring
    have hpos : 0 < (e / αx) * ((1 + yp) * (2 * yp + 1 + e * (αθ / αx)) - ((1 - tauMO αx αθ) * yp ^ 2 + yp)) := by
      apply mul_pos (div_pos he0 hαx)
      have ht_pos : 0 < tauMO αx αθ := tauMO_pos hαx hαθ
      have hterm : 0 ≤ e * (αθ / αx) := mul_nonneg (le_of_lt he0) (le_of_lt (div_pos hαθ hαx))
      nlinarith
    linarith
  have hQ_ineq : γ * Bp * QMO 0 αx αθ yp < (sMO 0 αx αθ + yp) * (tauMO αx αθ * yp - 0 * 0) := by
    have hQe_pos : 0 < QMO e αx αθ yp := QMO_pos (le_of_lt he0) he1 hαx hαθ hyp
    have hsp_pos : 0 < sMO e αx αθ + yp := add_pos (sMO_pos (le_of_lt he0) hαx hαθ) hyp
    have h1 : γ * Bp * ((sMO e αx αθ + yp) * QMO 0 αx αθ yp) <
        γ * Bp * ((1 + yp) * QMO e αx αθ yp) :=
      mul_lt_mul_of_pos_left hkey (mul_pos hγ hBp)
    have h2 : γ * Bp * QMO e αx αθ yp = (sMO e αx αθ + yp) * (tauMO αx αθ * yp) := by
      linarith [hp.2]
    have h3 : (sMO e αx αθ + yp) * (γ * Bp * QMO 0 αx αθ yp) <
        (sMO e αx αθ + yp) * ((1 + yp) * (tauMO αx αθ * yp)) := by
      calc (sMO e αx αθ + yp) * (γ * Bp * QMO 0 αx αθ yp)
          = γ * Bp * ((sMO e αx αθ + yp) * QMO 0 αx αθ yp) := by ring
        _ < γ * Bp * ((1 + yp) * QMO e αx αθ yp) := h1
        _ = (1 + yp) * (γ * Bp * QMO e αx αθ yp) := by ring
        _ = (1 + yp) * ((sMO e αx αθ + yp) * (tauMO αx αθ * yp)) := by rw [h2]
        _ = (sMO e αx αθ + yp) * ((1 + yp) * (tauMO αx αθ * yp)) := by ring
    have h4 := lt_of_mul_lt_mul_left h3 (le_of_lt hsp_pos)
    unfold sMO
    linarith
  have hy_lt : yc < yp := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · subst heq
      have hB_eq : Bp = Bc := by
        have := congrArg (fun t => t⁻¹) (hp.1.symm.trans hc.1)
        simp only [inv_div] at this
        have := congrArg (fun t => αθ * t) this
        field_simp [ne_of_gt hαθ, ne_of_gt hαε] at this
        nlinarith
      subst hB_eq
      linarith [hc.2]
    · have hB_lt : Bc < Bp := by
        have hsq : Bc ^ 2 < Bp ^ 2 := by
          by_contra hle; push Not at hle
          have : yc ≤ yp := by
            rw [hp.1, hc.1]
            exact div_le_div_of_nonneg_left (le_of_lt hαθ) (mul_pos hαε (sq_pos_of_pos hBp))
              (mul_le_mul_of_nonneg_left hle (le_of_lt hαε))
          linarith
        nlinarith
      have hrat := mo_ratio_strict_mono (le_refl 0) (by norm_num) (le_refl 0) hαx hαθ hyp hgt
        (by linarith [mul_pos (tauMO_pos hαx hαθ) hyp])
      rw [hc.2.symm] at hrat
      have h1 : γ * Bp * QMO 0 αx αθ yp * QMO 0 αx αθ yc <
          (sMO 0 αx αθ + yp) * (tauMO αx αθ * yp - 0 * 0) * QMO 0 αx αθ yc :=
        mul_lt_mul_of_pos_right hQ_ineq (QMO_pos (le_refl 0) (by norm_num) hαx hαθ hyc)
      have hQprod : 0 < QMO 0 αx αθ yp * QMO 0 αx αθ yc :=
        mul_pos (QMO_pos (le_refl 0) (by norm_num) hαx hαθ hyp)
          (QMO_pos (le_refl 0) (by norm_num) hαx hαθ hyc)
      have : γ * Bp * (QMO 0 αx αθ yp * QMO 0 αx αθ yc) <
          γ * Bc * (QMO 0 αx αθ yp * QMO 0 αx αθ yc) := by linarith
      have : γ * Bp < γ * Bc := lt_of_mul_lt_mul_right this (le_of_lt hQprod)
      linarith [mul_lt_mul_of_pos_left hB_lt hγ]
  have hB_lt : Bp < Bc := by
    have hsq : Bp ^ 2 < Bc ^ 2 := by
      by_contra hle; push Not at hle
      have : yp ≤ yc := by
        rw [hp.1, hc.1]
        exact div_le_div_of_nonneg_left (le_of_lt hαθ) (mul_pos hαε (sq_pos_of_pos hBc))
          (mul_le_mul_of_nonneg_left hle (le_of_lt hαε))
      linarith
    nlinarith
  have hαz_lt : alphaZMO e αx αθ yp < alphaZMO 0 αx αθ yc := by
    unfold alphaZMO
    apply inv_strictAnti₀
    · exact add_pos_of_nonneg_of_pos (by simp) (div_pos hyc hαθ)
    · simp only [zero_div, zero_add]
      have : 0 < e / αx := div_pos he0 hαx
      have : yc / αθ < yp / αθ := div_lt_div_of_pos_right hy_lt hαθ
      linarith
  exact ⟨hy_lt, hB_lt, hαz_lt⟩

/-- **Top Theorem (`ν = 0`, every finite `α_x > 0`):**
In the pure market-order trading stage with `N ≥ 1` strategic traders (risk aversion `Nγ`,
separate continuum of attackers with signals of precision `α_x`):
1. `α_z(N, k=1) < α_z(N, k=0) < α_z(∞)` (true price precision strictly ordered).
2. Whenever the competitive continuum satisfies Challe & Chrétien's uniqueness condition (3),
   `α_z(∞) ≤ √(2π α_x) - α_θ`, both `N` strategic traders and `N` price takers strictly satisfy it. -/
theorem mo_widens_uniqueness_region {N : ℕ} (hN : 1 ≤ N)
    {γ αx αε αθ Bs Bp Bc ys yp yc : ℝ}
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (hBs : 0 < Bs) (hBp : 0 < Bp) (hBc : 0 < Bc)
    (hys : 0 < ys) (hyp : 0 < yp) (hyc : 0 < yc)
    (hs : moFOC (1 / (N : ℝ)) 1 γ αx αε αθ Bs ys)
    (hp : moFOC (1 / (N : ℝ)) 0 γ αx αε αθ Bp yp)
    (hc : moFOC 0 0 γ αx αε αθ Bc yc) :
    alphaZMO (1 / (N : ℝ)) αx αθ ys < alphaZMO (1 / (N : ℝ)) αx αθ yp ∧
    alphaZMO (1 / (N : ℝ)) αx αθ yp < alphaZMO 0 αx αθ yc ∧
    (alphaZMO 0 αx αθ yc ≤ Real.sqrt (2 * Real.pi * αx) - αθ →
      alphaZMO (1 / (N : ℝ)) αx αθ ys < Real.sqrt (2 * Real.pi * αx) - αθ ∧
      alphaZMO (1 / (N : ℝ)) αx αθ yp < Real.sqrt (2 * Real.pi * αx) - αθ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he0 : 0 < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  have he1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]; exact_mod_cast hN
  have hs_eq := (moFOC_iff_moEq (le_of_lt he0) hαx hαθ hys).mp hs
  have hp_eq := (moFOC_iff_moEq (le_of_lt he0) hαx hαθ hyp).mp hp
  have hc_eq := (moFOC_iff_moEq (le_refl 0) hαx hαθ hyc).mp hc
  have hsp := (mo_market_power_lowers he0 he1 hγ hαx hαε hαθ hBs hBp hys hyp hs_eq hp_eq).2.2
  have hpc := (mo_price_taker_lt_continuum he0 he1 hγ hαx hαε hαθ hBp hBc hyp hyc hp_eq hc_eq).2.2
  refine ⟨hsp, hpc, fun huniq => ⟨by linarith, by linarith⟩⟩

/-- **Concrete separating instance (`ν = 0`, finite `α_x`):**
At `α_x = 2, α_ε = 2, α_θ = 2, γ = 1/2, N = 2` (cutoff `√(2π · 2) - 2 = 2√π - 2 ≈ 1.5449`):
all three equilibria exist and satisfy
`α_z(2, k=1) < 2√π - 2 < α_z(2, k=0) < α_z(∞)`
(UNIQUE for `N = 2` strategic, MULTIPLE for both `N = 2` price takers and the continuum). -/
theorem mo_separating_example :
    ∃ Bs Bp Bc ys yp yc : ℝ,
      0 < Bs ∧ 0 < Bp ∧ 0 < Bc ∧ 0 < ys ∧ 0 < yp ∧ 0 < yc ∧
      moFOC (1 / 2) 1 (1 / 2) 2 2 2 Bs ys ∧
      moFOC (1 / 2) 0 (1 / 2) 2 2 2 Bp yp ∧
      moFOC 0 0 (1 / 2) 2 2 2 Bc yc ∧
      alphaZMO (1 / 2) 2 2 ys < Real.sqrt (2 * Real.pi * 2) - 2 ∧
      Real.sqrt (2 * Real.pi * 2) - 2 < alphaZMO (1 / 2) 2 2 yp ∧
      alphaZMO (1 / 2) 2 2 yp < alphaZMO 0 2 2 yc := by
  obtain ⟨Bs, ys, hBs, hys, hs_eq⟩ :=
    mo_root_exists (e := 1 / 2) (k := 1) (γ := 1 / 2) (αx := 2) (αε := 2) (αθ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Bp, yp, hBp, hyp, hp_eq⟩ :=
    mo_root_exists (e := 1 / 2) (k := 0) (γ := 1 / 2) (αx := 2) (αε := 2) (αθ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Bc, yc, hBc, hyc, hc_eq⟩ :=
    mo_root_exists (e := 0) (k := 0) (γ := 1 / 2) (αx := 2) (αε := 2) (αθ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs_foc := (moFOC_iff_moEq (by norm_num) (by norm_num) (by norm_num) hys).mpr hs_eq
  have hp_foc := (moFOC_iff_moEq (by norm_num) (by norm_num) (by norm_num) hyp).mpr hp_eq
  have hc_foc := (moFOC_iff_moEq (by norm_num) (by norm_num) (by norm_num) hyc).mpr hc_eq
  -- Bracket ys > 3/2: if ys ≤ 3/2, then by monotonicity at y=3/2 we'd get a contradiction.
  have hys_gt : (3 : ℝ) / 2 < ys := by
    by_contra hle; push Not at hle
    have hpos_s : 0 < tauMO 2 2 * ys - 1 * (1 / 2) := by
      have hlhs : 0 < (1 / 2) * Bs * QMO (1 / 2) 2 2 ys :=
        mul_pos (mul_pos (by norm_num) hBs) (QMO_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hys)
      rw [hs_eq.2] at hlhs
      exact pos_of_mul_pos_right hlhs (le_of_lt (add_pos (sMO_pos (by norm_num) (by norm_num) (by norm_num)) hys))
    have hB_sq : Bs ^ 2 * ys = 1 := by
      have := congrArg (fun t => Bs ^ 2 * t) hs_eq.1
      field_simp [ne_of_gt hBs] at this; linarith
    have hsq_eq : ((sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2))) ^ 2 * ys =
        ((1 / 2) * QMO (1 / 2) 2 2 ys) ^ 2 := by
      have h1 : (sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2)) = (1 / 2) * Bs * QMO (1 / 2) 2 2 ys := hs_eq.2.symm
      rw [h1]
      calc ((1 / 2) * Bs * QMO (1 / 2) 2 2 ys) ^ 2 * ys
          = ((1 / 2) * QMO (1 / 2) 2 2 ys) ^ 2 * (Bs ^ 2 * ys) := by ring
        _ = ((1 / 2) * QMO (1 / 2) 2 2 ys) ^ 2 := by rw [hB_sq, mul_one]
    have hle_ratio : (sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2)) * QMO (1 / 2) 2 2 (3 / 2) ≤
        (sMO (1 / 2) 2 2 + 3 / 2) * (tauMO 2 2 * (3 / 2) - 1 * (1 / 2)) * QMO (1 / 2) 2 2 ys := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact le_of_lt (mo_ratio_strict_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hys hlt hpos_s)
    have hQys_pos : 0 < QMO (1 / 2) 2 2 ys := QMO_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hys
    have hQ15_eq : QMO (1 / 2) 2 2 (3 / 2) = 39 / 16 := by unfold QMO tauMO; norm_num
    have hN15_eq : (sMO (1 / 2) 2 2 + 3 / 2) * (tauMO 2 2 * (3 / 2) - 1 * (1 / 2)) = 3 / 4 := by
      unfold sMO tauMO; norm_num
    rw [hQ15_eq, hN15_eq] at hle_ratio
    have hrat_le : (sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2)) / QMO (1 / 2) 2 2 ys ≤
        (3 / 4) / (39 / 16) := by
      rw [div_le_div_iff₀ hQys_pos (by norm_num)]; linarith
    have hsq_lhs : (((sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2))) / QMO (1 / 2) 2 2 ys) ^ 2 * ys = 1 / 4 := by
      rw [div_pow, div_mul_eq_mul_div, hsq_eq]
      field_simp [ne_of_gt hQys_pos]; ring
    have hsq_bound : (((sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2))) / QMO (1 / 2) 2 2 ys) ^ 2 * ys ≤
        ((3 / 4) / (39 / 16)) ^ 2 * (3 / 2) := by
      have h1 : (((sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2))) / QMO (1 / 2) 2 2 ys) ^ 2 ≤
          ((3 / 4) / (39 / 16)) ^ 2 := by
        have hnn : 0 ≤ ((sMO (1 / 2) 2 2 + ys) * (tauMO 2 2 * ys - 1 * (1 / 2))) / QMO (1 / 2) 2 2 ys :=
          div_nonneg (mul_nonneg (le_of_lt (add_pos (sMO_pos (by norm_num) (by norm_num) (by norm_num)) hys))
            (le_of_lt hpos_s)) (le_of_lt hQys_pos)
        nlinarith
      nlinarith
    rw [hsq_lhs] at hsq_bound
    norm_num at hsq_bound
  -- Bracket yp < 7/10
  have hyp_lt : yp < 7 / 10 := by
    by_contra hge; push Not at hge
    have hpos_7 : 0 < tauMO 2 2 * (7 / 10) - 0 * (1 / 2) := by unfold tauMO; norm_num
    have hB_sq : Bp ^ 2 * yp = 1 := by
      have := congrArg (fun t => Bp ^ 2 * t) hp_eq.1
      field_simp [ne_of_gt hBp] at this; linarith
    have hsq_eq : ((sMO (1 / 2) 2 2 + yp) * (tauMO 2 2 * yp - 0 * (1 / 2))) ^ 2 * yp =
        ((1 / 2) * QMO (1 / 2) 2 2 yp) ^ 2 := by
      have h1 : (sMO (1 / 2) 2 2 + yp) * (tauMO 2 2 * yp - 0 * (1 / 2)) = (1 / 2) * Bp * QMO (1 / 2) 2 2 yp := hp_eq.2.symm
      rw [h1]
      calc ((1 / 2) * Bp * QMO (1 / 2) 2 2 yp) ^ 2 * yp
          = ((1 / 2) * QMO (1 / 2) 2 2 yp) ^ 2 * (Bp ^ 2 * yp) := by ring
        _ = ((1 / 2) * QMO (1 / 2) 2 2 yp) ^ 2 := by rw [hB_sq, mul_one]
    have hge_ratio : (sMO (1 / 2) 2 2 + 7 / 10) * (tauMO 2 2 * (7 / 10) - 0 * (1 / 2)) * QMO (1 / 2) 2 2 yp ≤
        (sMO (1 / 2) 2 2 + yp) * (tauMO 2 2 * yp - 0 * (1 / 2)) * QMO (1 / 2) 2 2 (7 / 10) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact le_of_lt (mo_ratio_strict_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlt hpos_7)
    have hQyp_pos : 0 < QMO (1 / 2) 2 2 yp := QMO_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hyp
    have hQ7_eq : QMO (1 / 2) 2 2 (7 / 10) = 479 / 400 := by unfold QMO tauMO; norm_num
    have hN7_eq : (sMO (1 / 2) 2 2 + 7 / 10) * (tauMO 2 2 * (7 / 10) - 0 * (1 / 2)) = 77 / 100 := by
      unfold sMO tauMO; norm_num
    rw [hQ7_eq, hN7_eq] at hge_ratio
    have hrat_ge : (77 / 100 : ℝ) / (479 / 400) ≤
        (sMO (1 / 2) 2 2 + yp) * (tauMO 2 2 * yp - 0 * (1 / 2)) / QMO (1 / 2) 2 2 yp := by
      rw [div_le_div_iff₀ (by norm_num) hQyp_pos]; linarith
    have hsq_lhs : (((sMO (1 / 2) 2 2 + yp) * (tauMO 2 2 * yp - 0 * (1 / 2))) / QMO (1 / 2) 2 2 yp) ^ 2 * yp = 1 / 4 := by
      rw [div_pow, div_mul_eq_mul_div, hsq_eq]
      field_simp [ne_of_gt hQyp_pos]; ring
    have hsq_bound : ((77 / 100 : ℝ) / (479 / 400)) ^ 2 * (7 / 10) ≤
        (((sMO (1 / 2) 2 2 + yp) * (tauMO 2 2 * yp - 0 * (1 / 2))) / QMO (1 / 2) 2 2 yp) ^ 2 * yp := by
      have h1 : ((77 / 100 : ℝ) / (479 / 400)) ^ 2 ≤
          (((sMO (1 / 2) 2 2 + yp) * (tauMO 2 2 * yp - 0 * (1 / 2))) / QMO (1 / 2) 2 2 yp) ^ 2 := by
        nlinarith
      nlinarith
    rw [hsq_lhs] at hsq_bound
    norm_num at hsq_bound
  -- Compare alphaZ values against the cutoff 2√π - 2
  have hαz_s : alphaZMO (1 / 2) 2 2 ys < 1 := by
    unfold alphaZMO
    rw [inv_lt_one_iff₀]; right; linarith
  have hαz_p : 5 / 3 < alphaZMO (1 / 2) 2 2 yp := by
    unfold alphaZMO
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  have hcut_gt : (1 : ℝ) < Real.sqrt (2 * Real.pi * 2) - 2 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (3 : ℝ) ^ 2 < 2 * Real.pi * 2 := by linarith
    have : (3 : ℝ) < Real.sqrt (2 * Real.pi * 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  have hcut_lt : Real.sqrt (2 * Real.pi * 2) - 2 < 5 / 3 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : 2 * Real.pi * 2 < (11 / 3 : ℝ) ^ 2 := by linarith
    have : Real.sqrt (2 * Real.pi * 2) < 11 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 3)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  have hpc := (mo_price_taker_lt_continuum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hBp hBc hyp hyc hp_eq hc_eq).2.2
  exact ⟨Bs, Bp, Bc, ys, yp, yc, hBs, hBp, hBc, hys, hyp, hyc,
    hs_foc, hp_foc, hc_foc, by linarith, by linarith, hpc⟩

#print axioms moFOC_iff_moEq
#print axioms mo_root_unique
#print axioms mo_root_exists
#print axioms mo_strategic_strict_mono_e
#print axioms mo_market_power_lowers
#print axioms mo_price_taker_lt_continuum
#print axioms mo_widens_uniqueness_region
#print axioms mo_separating_example

end FiniteAlphaXMO

/-!
# Challe & Chrétien (2018): Finite `α_x`, Demand Schedules (`ν = 1`, Kyle 1989)
# and Unified Theorem (Both Orders, Every `N ≥ 2`)

Formalizes `STATEMENT_CHECK_READER4.md` Section 2 (Reader of statements 4),
confirmed by Reader of statements 5 (`STATEMENT_CHECK.md`, commit `a030a6b98`),
including both additions from `295c1c90e`:
1. **Named assumption about beliefs after a slope change:** market makers continue to
   infer `w = Bθ + ∑ (β/√α_x) ξ_j + ε` from the quantity demanded at the equilibrium price `p`
   also after a trader changes the slope of her demand schedule. (A parallel shift looks
   like equilibrium play with another signal; a change of slope does not.)
2. **Excluded degenerate slope:** `1 - μ ζ = 0` is excluded (then finite price requires
   `k_i = -w_i` at every price and the trader's expected gain has no maximum, so `m` is
   well defined in every equilibrium).

Equilibrium (`DSEquilibrium`) is defined directly by:
- market makers' conditional expectation `μ = Cov(θ, w) / Var(w)`,
- `1 - μ ζ ≠ 0`, and
- traders' global optimality (every linear equilibrium quantity maximizes the CARA-normal
  certainty equivalent over **all** `k : ℝ`, with strict second-order condition `2m + NγV > 0`),
**not** by the reduced quadratic `(*)`.

Limits stated openly:
- Symmetric linear equilibria only; no uniqueness claim for the demand-schedule equilibrium
  (observed numerically only, not proved).
- Attackers in the coordination stage are a separate continuum with signals of precision `α_x`.
- Each of the `N` traders has CARA risk aversion `N * γ` (aggregate risk tolerance `1 / γ`).
- Mixed orders (`ν ∈ (0, 1)`), endogenous choice of order type, `N = 1` with schedules, and
  other forms of imperfect competition (e.g. OTC markets) are not covered.
-/

section DemandSchedules

/-- `Cov(θ, w) = B / α_θ` where `w = B θ + ∑ (β / √α_x) ξ_j + ε`. -/
noncomputable def dsCovThetaW (αθ B : ℝ) : ℝ := B / αθ

/-- `Var(w) = B² / α_θ + B² / (N α_x) + 1 / α_ε`. -/
noncomputable def dsVarW (N : ℕ) (αx αε αθ B : ℝ) : ℝ :=
  B ^ 2 / αθ + B ^ 2 / ((N : ℝ) * αx) + 1 / αε

/-- True equilibrium price signal precision `α_z = (1 / (N α_x) + 1 / (B² α_ε))⁻¹`. -/
noncomputable def dsAlphaZ (N : ℕ) (αx αε B : ℝ) : ℝ :=
  (1 / ((N : ℝ) * αx) + 1 / (B ^ 2 * αε))⁻¹

/-- Precision of residual order flow `w_i` seen by trader `i`:
`α_i = (1 / ((N - 1) α_x) + 1 / (B_m² α_ε))⁻¹`, `B_m = (N - 1) β`. -/
noncomputable def dsAlphaI (N : ℕ) (αx αε Bm : ℝ) : ℝ :=
  (1 / (((N : ℝ) - 1) * αx) + 1 / (Bm ^ 2 * αε))⁻¹

/-- Trader `i`'s CARA-normal certainty equivalent given `(x_i, w_i)` when choosing `k : ℝ`
facing residual supply `p = m (k + w_i)`. -/
noncomputable def dsUtility (γ : ℝ) (N : ℕ) (m V E wi k : ℝ) : ℝ :=
  k * (E - m * (k + wi)) - ((N : ℝ) * γ * V / 2) * k ^ 2

/-- Market-maker conditional expectation identity: `Cov(θ, w) / Var(w) = α_z / (B (α_z + α_θ))`. -/
lemma ds_mu_eq {N : ℕ} (hN : 2 ≤ N) {αx αε αθ B : ℝ}
    (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ) (hB : B ≠ 0) :
    dsCovThetaW αθ B / dsVarW N αx αε αθ B =
      dsAlphaZ N αx αε B / (B * (dsAlphaZ N αx αε B + αθ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hαx_ne : αx ≠ 0 := ne_of_gt hαx
  have hαε_ne : αε ≠ 0 := ne_of_gt hαε
  have hαθ_ne : αθ ≠ 0 := ne_of_gt hαθ
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  have hinv_pos : 0 < 1 / ((N : ℝ) * αx) + 1 / (B ^ 2 * αε) :=
    add_pos (one_div_pos.mpr (mul_pos hN_pos hαx)) (one_div_pos.mpr (mul_pos hB2_pos hαε))
  have hαz_pos : 0 < dsAlphaZ N αx αε B := inv_pos.mpr hinv_pos
  have hsum_pos : 0 < dsAlphaZ N αx αε B + αθ := add_pos hαz_pos hαθ
  have hvar_pos : 0 < dsVarW N αx αε αθ B := by
    unfold dsVarW
    exact add_pos (add_pos (div_pos hB2_pos hαθ) (div_pos hB2_pos (mul_pos hN_pos hαx)))
      (one_div_pos.mpr hαε)
  unfold dsCovThetaW dsVarW dsAlphaZ
  field_simp [hN_ne, hαx_ne, hαε_ne, hαθ_ne, hB, ne_of_gt hinv_pos, ne_of_gt hsum_pos, ne_of_gt hvar_pos]
  ring

/-- Global maximization characterization for the trader's quadratic objective (no calculus). -/
lemma quadratic_global_max_iff {m G E wi ks : ℝ} :
    (∀ k : ℝ, k * (E - m * (k + wi)) - (G / 2) * k ^ 2 ≤
              ks * (E - m * (ks + wi)) - (G / 2) * ks ^ 2) ↔
    (0 ≤ 2 * m + G ∧ E - m * wi = (2 * m + G) * ks) := by
  have hdiff : ∀ k : ℝ,
      (ks * (E - m * (ks + wi)) - (G / 2) * ks ^ 2) -
      (k * (E - m * (k + wi)) - (G / 2) * k ^ 2) =
      ((2 * m + G) / 2) * (k - ks) ^ 2 + (k - ks) * ((2 * m + G) * ks - (E - m * wi)) := by
    intro k; ring
  constructor
  · intro h
    have h1 := h (ks + 1)
    have h2 := h (ks - 1)
    have hd1 := hdiff (ks + 1)
    have hd2 := hdiff (ks - 1)
    have hge1 : 0 ≤ (2 * m + G) / 2 + ((2 * m + G) * ks - (E - m * wi)) := by linarith
    have hge2 : 0 ≤ (2 * m + G) / 2 - ((2 * m + G) * ks - (E - m * wi)) := by linarith
    have hconc : 0 ≤ 2 * m + G := by linarith
    refine ⟨hconc, ?_⟩
    by_contra hne
    have hδ_ne : (2 * m + G) * ks - (E - m * wi) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    set δ := (2 * m + G) * ks - (E - m * wi)
    have hsq_pos : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ_ne
    have hpick : ∀ t : ℝ, 0 ≤ ((2 * m + G) / 2) * t ^ 2 + t * δ := by
      intro t
      have ht := h (ks + t)
      have hdt := hdiff (ks + t)
      linarith
    have hbig := hpick (-δ / (2 * m + G + 1))
    have hden_pos : 0 < 2 * m + G + 1 := by linarith
    have hval : ((2 * m + G) / 2) * (-δ / (2 * m + G + 1)) ^ 2 + (-δ / (2 * m + G + 1)) * δ < 0 := by
      have heq : ((2 * m + G) / 2) * (-δ / (2 * m + G + 1)) ^ 2 + (-δ / (2 * m + G + 1)) * δ =
          -(δ ^ 2 * (2 * m + G + 2)) / (2 * (2 * m + G + 1) ^ 2) := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [heq]
      apply div_neg_of_neg_of_pos
      · exact neg_lt_zero.mpr (mul_pos hsq_pos (by linarith))
      · positivity
    linarith
  · rintro ⟨hconc, hfoc⟩ k
    have hd := hdiff k
    have hnn : 0 ≤ ((2 * m + G) / 2) * (k - ks) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hzero : (2 * m + G) * ks - (E - m * wi) = 0 := by linarith
    rw [hzero, mul_zero, add_zero] at hd
    linarith

/-- **Definition of symmetric linear equilibrium in the demand-schedule game (`ν = 1`).**
Defined directly by:
- market makers' conditional expectation `p = E[θ | w] = μ w`,
- exclusion of the degenerate slope `1 - μ ζ = 0` (where finite price requires `k_i = -w_i`
  at every price and the trader's expected gain has no maximum, so `m` is undefined),
- the **named assumption** that market makers continue to infer `w` from the quantity demanded
  at the equilibrium price even after a trader deviates by changing the schedule's slope
  (giving residual price impact `m = μ / (1 - μ ζ)`), and
- traders' **global optimality** over all `k : ℝ` with strict second-order condition
  `2m + N γ V > 0`. -/
structure DSEquilibrium (N : ℕ) (γ αx αε αθ β ζ μ : ℝ) : Prop where
  /-- Market makers set `p = E[θ | w] = μ w`. -/
  mm_cond_exp : μ = dsCovThetaW αθ ((N : ℝ) * β) / dsVarW N αx αε αθ ((N : ℝ) * β)
  /-- Excluded degenerate case: `1 - μ ζ = 0` (no maximum for the trader; `m` undefined). -/
  no_degenerate_slope : 1 - μ * ζ ≠ 0
  /-- Traders' global optimality under the named slope-change belief assumption
  (`m = μ / (1 - μ ζ)`), with strict second-order condition `2m + N γ V > 0`. -/
  trader_optimal :
    let m := μ / (1 - μ * ζ)
    let Bm := ((N : ℝ) - 1) * β
    let αi := if β = 0 then (0 : ℝ) else dsAlphaI N αx αε Bm
    let A := αx + αi + αθ
    let q := if β = 0 then (0 : ℝ) else αi / (A * Bm)
    let V := 1 / A
    let G := (N : ℝ) * γ * V
    0 < 2 * m + G ∧
    ∀ xi wi k : ℝ,
      let E := (αx / A) * xi + q * wi
      let ks := (β * xi - ζ * m * wi) / (1 + ζ * m)
      dsUtility γ N m V E wi k ≤ dsUtility γ N m V E wi ks

/-- Helper: `1 + ζ * (μ / (1 - μ ζ)) = 1 / (1 - μ ζ)`. -/
lemma one_add_zeta_m {μ ζ : ℝ} (h : 1 - μ * ζ ≠ 0) :
    1 + ζ * (μ / (1 - μ * ζ)) = 1 / (1 - μ * ζ) := by
  have h' : 1 - ζ * μ ≠ 0 := by rwa [mul_comm]
  field_simp [h, h']; ring

/-- In every symmetric linear demand-schedule equilibrium, `β ≠ 0`. -/
lemma ds_beta_ne_zero {N : ℕ} (_hN : 2 ≤ N) {γ αx αε αθ β ζ μ : ℝ}
    (_hγ : 0 < γ) (hαx : 0 < αx) (_hαε : 0 < αε) (hαθ : 0 < αθ)
    (heq : DSEquilibrium N γ αx αε αθ β ζ μ) :
    β ≠ 0 := by
  intro hβ
  have hμ0 : μ = 0 := by
    have h := heq.mm_cond_exp
    rw [hβ, mul_zero] at h
    unfold dsCovThetaW at h
    simpa [zero_div] using h
  have hopt := heq.trader_optimal
  dsimp only at hopt
  simp only [hβ, hμ0, ↓reduceIte, zero_div, zero_mul, mul_zero, sub_zero, add_zero] at hopt
  have hfoc := (quadratic_global_max_iff.mp (hopt.2 1 0)).2
  have hA_pos : 0 < αx + 0 + αθ := by linarith
  have : αx / (αx + 0 + αθ) = 0 := by
    simpa using hfoc
  exact absurd this (ne_of_gt (div_pos hαx hA_pos))

/-- Derives the FOC equations and the reduced quadratic `(*)` directly from `DSEquilibrium`. -/
lemma ds_derive_foc {N : ℕ} (hN : 2 ≤ N) {γ αx αε αθ β ζ μ : ℝ}
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (heq : DSEquilibrium N γ αx αε αθ β ζ μ) :
    let B := (N : ℝ) * β
    let Bm := ((N : ℝ) - 1) * β
    let αz := dsAlphaZ N αx αε B
    let αi := dsAlphaI N αx αε Bm
    let A := αx + αi + αθ
    let G := (N : ℝ) * γ / A
    let q := αi / (A * Bm)
    let m := μ / (1 - μ * ζ)
    let D := m + G + q
    β ≠ 0 ∧ μ = αz / (B * (αz + αθ)) ∧ m ≠ 0 ∧ D ≠ 0 ∧
    0 < 2 * m + G ∧
    β = αx / (A * D) ∧
    ζ = (1 - q / m) / D ∧
    m ^ 2 + (G + q - 2 * μ) * m - G * μ = 0 := by
  have hβ_ne : β ≠ 0 := ds_beta_ne_zero hN hγ hαx hαε hαθ heq
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hB_ne : (N : ℝ) * β ≠ 0 := mul_ne_zero (ne_of_gt hN_pos) hβ_ne
  have hBm_ne : ((N : ℝ) - 1) * β ≠ 0 := mul_ne_zero (ne_of_gt hNm1_pos) hβ_ne
  have hμ_eq : μ = dsAlphaZ N αx αε ((N : ℝ) * β) /
      ((N : ℝ) * β * (dsAlphaZ N αx αε ((N : ℝ) * β) + αθ)) := by
    rw [heq.mm_cond_exp]; exact ds_mu_eq hN hαx hαε hαθ hB_ne
  have hαz_pos : 0 < dsAlphaZ N αx αε ((N : ℝ) * β) := by
    unfold dsAlphaZ
    exact inv_pos.mpr (add_pos (one_div_pos.mpr (mul_pos hN_pos hαx))
      (one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hB_ne) hαε)))
  have hαi_pos : 0 < dsAlphaI N αx αε (((N : ℝ) - 1) * β) := by
    unfold dsAlphaI
    exact inv_pos.mpr (add_pos (one_div_pos.mpr (mul_pos hNm1_pos hαx))
      (one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hBm_ne) hαε)))
  have hμ_ne : μ ≠ 0 := by
    rw [hμ_eq]
    exact div_ne_zero (ne_of_gt hαz_pos) (mul_ne_zero hB_ne (ne_of_gt (add_pos hαz_pos hαθ)))
  have hden_ne : 1 - μ * ζ ≠ 0 := heq.no_degenerate_slope
  set m := μ / (1 - μ * ζ)
  set Bm := ((N : ℝ) - 1) * β
  set αi := dsAlphaI N αx αε Bm
  set A := αx + αi + αθ
  set G := (N : ℝ) * γ / A
  set q := αi / (A * Bm)
  set D := m + G + q
  have hA_pos : 0 < A := by linarith
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hm_ne : m ≠ 0 := div_ne_zero hμ_ne hden_ne
  have hopt := heq.trader_optimal
  have hsoc : 0 < 2 * m + G := by
    dsimp only at hopt
    simp only [hβ_ne, ↓reduceIte] at hopt
    have hGV : (N : ℝ) * γ * (1 / A) = G := by dsimp only [G]; ring
    linarith [hopt.1]
  have h1z_eq : 1 + ζ * m = 1 / (1 - μ * ζ) := one_add_zeta_m hden_ne
  have h1z_ne : 1 + ζ * m ≠ 0 := by rw [h1z_eq]; exact one_div_ne_zero hden_ne
  have hfoc_xi : αx / A = (2 * m + G) * (β / (1 + ζ * m)) := by
    dsimp only at hopt
    simp only [hβ_ne, ↓reduceIte] at hopt
    have h := (quadratic_global_max_iff.mp (hopt.2 1 0)).2
    have hGV : (N : ℝ) * γ * (1 / A) = G := by dsimp only [G]; ring
    rw [hGV] at h
    simpa [A, Bm, αi, q, m] using h
  have hfoc_wi : q - m = (2 * m + G) * (-(ζ * m) / (1 + ζ * m)) := by
    dsimp only at hopt
    simp only [hβ_ne, ↓reduceIte] at hopt
    have h := (quadratic_global_max_iff.mp (hopt.2 0 1)).2
    have hGV : (N : ℝ) * γ * (1 / A) = G := by dsimp only [G]; ring
    rw [hGV] at h
    simpa [A, Bm, αi, q, m] using h
  have hzmD : ζ * m * D = m - q := by
    have h := congrArg (fun t => (1 + ζ * m) * t) hfoc_wi
    field_simp [h1z_ne] at h
    dsimp only [D]
    linarith
  have h1zD : (1 + ζ * m) * D = 2 * m + G := by
    dsimp only [D]; linarith
  have hβ_eq_raw : αx / A = D * β := by
    have h := congrArg (fun t => (1 + ζ * m) * t) hfoc_xi
    field_simp [h1z_ne] at h
    have h1 : (1 + ζ * m) * αx = A * ((2 * m + G) * β) := by linarith
    rw [← h1zD] at h1
    have h2 : (1 + ζ * m) * (αx / A) = (1 + ζ * m) * (D * β) := by
      calc (1 + ζ * m) * (αx / A)
          = ((1 + ζ * m) * αx) / A := by ring
        _ = (A * ((1 + ζ * m) * D * β)) / A := by rw [h1]
        _ = (1 + ζ * m) * D * β := by field_simp [hA_ne]
        _ = (1 + ζ * m) * (D * β) := by ring
    exact mul_left_cancel₀ h1z_ne h2
  have hD_ne : D ≠ 0 := by
    intro hD0
    rw [hD0, zero_mul] at hβ_eq_raw
    exact absurd hβ_eq_raw (ne_of_gt (div_pos hαx hA_pos))
  have hβ_eq : β = αx / (A * D) := by
    field_simp [hA_ne, hD_ne] at hβ_eq_raw ⊢
    linarith
  have hζ_eq : ζ = (1 - q / m) / D := by
    field_simp [hm_ne, hD_ne]
    linarith
  have hζ_mu : ζ = 1 / μ - 1 / m := by
    dsimp only [m]
    field_simp [hμ_ne, hden_ne]
    ring
  have hquad : m ^ 2 + (G + q - 2 * μ) * m - G * μ = 0 := by
    have hsub : (1 / μ - 1 / m) * m * D = m - q := by rw [← hζ_mu]; exact hzmD
    field_simp [hμ_ne, hm_ne] at hsub
    dsimp only [D] at hsub
    nlinarith
  exact ⟨hβ_ne, hμ_eq, hm_ne, hD_ne, hsoc, hβ_eq, hζ_eq, hquad⟩

/-- **Main bound for demand schedules (`ν = 1`, every `N ≥ 2`):**
in every symmetric linear equilibrium, `β > 0`, `m > 0`, `B = N β < α_x / γ`, and
`α_z(N) < B² α_ε < (α_x / γ)² α_ε = α_{z,comp}`. -/
theorem ds_precision_lt_competitive {N : ℕ} (hN : 2 ≤ N) {γ αx αε αθ β ζ μ : ℝ}
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ)
    (heq : DSEquilibrium N γ αx αε αθ β ζ μ) :
    0 < β ∧ 0 < μ / (1 - μ * ζ) ∧
    (N : ℝ) * β < αx / γ ∧
    dsAlphaZ N αx αε ((N : ℝ) * β) < ((N : ℝ) * β) ^ 2 * αε ∧
    dsAlphaZ N αx αε ((N : ℝ) * β) < (αx / γ) ^ 2 * αε := by
  obtain ⟨hβ_ne, hμ_eq, hm_ne, hD_ne, hsoc, hβ_eq, _, hquad⟩ :=
    ds_derive_foc hN hγ hαx hαε hαθ heq
  set B := (N : ℝ) * β
  set Bm := ((N : ℝ) - 1) * β
  set αz := dsAlphaZ N αx αε B
  set αi := dsAlphaI N αx αε Bm
  set A := αx + αi + αθ
  set G := (N : ℝ) * γ / A
  set q := αi / (A * Bm)
  set m := μ / (1 - μ * ζ)
  set D := m + G + q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hB_ne : B ≠ 0 := mul_ne_zero (ne_of_gt hN_pos) hβ_ne
  have hBm_ne : Bm ≠ 0 := mul_ne_zero (ne_of_gt hNm1_pos) hβ_ne
  have hαz_pos : 0 < αz := by
    dsimp only [αz]; unfold dsAlphaZ
    exact inv_pos.mpr (add_pos (one_div_pos.mpr (mul_pos hN_pos hαx))
      (one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hB_ne) hαε)))
  have hαi_pos : 0 < αi := by
    dsimp only [αi]; unfold dsAlphaI
    exact inv_pos.mpr (add_pos (one_div_pos.mpr (mul_pos hNm1_pos hαx))
      (one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hBm_ne) hαε)))
  have hA_pos : 0 < A := by linarith
  have hG_pos : 0 < G := div_pos (mul_pos hN_pos hγ) hA_pos
  have hq_ne : q ≠ 0 := div_ne_zero (ne_of_gt hαi_pos) (mul_ne_zero (ne_of_gt hA_pos) hBm_ne)
  -- Rule out β < 0
  have hβ_pos : 0 < β := by
    by_contra hle
    have hβ_neg : β < 0 := lt_of_le_of_ne (not_lt.mp hle) hβ_ne
    have hB_neg : B < 0 := mul_neg_of_pos_of_neg hN_pos hβ_neg
    have hBm_neg : Bm < 0 := mul_neg_of_pos_of_neg hNm1_pos hβ_neg
    have hμ_neg : μ < 0 := by
      rw [hμ_eq]
      exact div_neg_of_pos_of_neg hαz_pos (mul_neg_of_neg_of_pos hB_neg (add_pos hαz_pos hαθ))
    have hq_neg : q < 0 := div_neg_of_pos_of_neg hαi_pos (mul_neg_of_pos_of_neg hA_pos hBm_neg)
    have hD_neg : D < 0 := by
      have : A * D = αx / β := by
        field_simp [ne_of_gt hA_pos, hD_ne, hβ_ne] at hβ_eq ⊢
        linarith
      have hAD_neg : A * D < 0 := by rw [this]; exact div_neg_of_pos_of_neg hαx hβ_neg
      exact neg_of_mul_neg_right hAD_neg (le_of_lt hA_pos)
    have hmD : m * D = μ * (2 * m + G) := by dsimp only [D]; linarith
    have hmD_neg : m * D < 0 := by rw [hmD]; exact mul_neg_of_neg_of_pos hμ_neg hsoc
    have hm_pos : 0 < m := by
      by_contra hm_le
      have : 0 ≤ m * D := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hm_le) (le_of_lt hD_neg)
      linarith
    have h2μ_lt_D : -D > -2 * μ := by
      have h1 : m * (-D) = (-μ) * (2 * m + G) := by linarith
      have h2 : (-μ) * (2 * m) < (-μ) * (2 * m + G) :=
        mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have h3 : m * (2 * (-μ)) < m * (-D) := by linarith
      have := lt_of_mul_lt_mul_left h3 (le_of_lt hm_pos)
      linarith
    have h2μ_lt_q : -q > -2 * μ := by dsimp only [D] at h2μ_lt_D; linarith
    -- Show α_i < α_z
    have hαi_lt_αz : αi < αz := by
      dsimp only [αi, αz]; unfold dsAlphaI dsAlphaZ
      apply inv_strictAnti₀
      · exact add_pos (one_div_pos.mpr (mul_pos hN_pos hαx))
          (one_div_pos.mpr (mul_pos (sq_pos_of_ne_zero hB_ne) hαε))
      · have h1 : 1 / ((N : ℝ) * αx) < 1 / (((N : ℝ) - 1) * αx) :=
          one_div_lt_one_div_of_lt (mul_pos hNm1_pos hαx) (by nlinarith)
        have hBm_sq_lt : Bm ^ 2 < B ^ 2 := by
          dsimp only [Bm, B]
          have : (N : ℝ) - 1 < (N : ℝ) := by linarith
          nlinarith [sq_pos_of_neg hβ_neg]
        have h2 : 1 / (B ^ 2 * αε) < 1 / (Bm ^ 2 * αε) :=
          one_div_lt_one_div_of_lt (mul_pos (sq_pos_of_ne_zero hBm_ne) hαε)
            (mul_lt_mul_of_pos_right hBm_sq_lt hαε)
        linarith
    -- Show (-q) < 2 * (-μ)
    have hq_lt_2μ : -q < 2 * (-μ) := by
      have hratio : (-q) / (-μ) = (αi * (αz + αθ)) / (αz * A) * ((N : ℝ) / ((N : ℝ) - 1)) := by
        dsimp only [q]
        rw [hμ_eq]
        dsimp only [Bm, B]
        field_simp [ne_of_gt hA_pos, hβ_ne, ne_of_gt hαz_pos, ne_of_gt (add_pos hαz_pos hαθ),
          ne_of_gt hNm1_pos, ne_of_gt hN_pos]
      have hfac1 : (αi * (αz + αθ)) / (αz * A) < 1 := by
        rw [div_lt_one (mul_pos hαz_pos hA_pos)]
        dsimp only [A]
        nlinarith
      have hfac2 : (N : ℝ) / ((N : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hNm1_pos]
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hrat_lt : (-q) / (-μ) < 2 := by
        rw [hratio]
        have hnn : 0 < (N : ℝ) / ((N : ℝ) - 1) := div_pos hN_pos hNm1_pos
        calc (αi * (αz + αθ)) / (αz * A) * ((N : ℝ) / ((N : ℝ) - 1))
            < 1 * ((N : ℝ) / ((N : ℝ) - 1)) := mul_lt_mul_of_pos_right hfac1 hnn
          _ = (N : ℝ) / ((N : ℝ) - 1) := one_mul _
          _ ≤ 2 := hfac2
      rw [div_lt_iff₀ (by linarith : 0 < -μ)] at hrat_lt
      linarith
    linarith
  -- Now β > 0, so μ > 0 and q > 0; SOC forces m > 0
  have hB_pos : 0 < B := mul_pos hN_pos hβ_pos
  have hBm_pos : 0 < Bm := mul_pos hNm1_pos hβ_pos
  have hμ_pos : 0 < μ := by
    rw [hμ_eq]
    exact div_pos hαz_pos (mul_pos hB_pos (add_pos hαz_pos hαθ))
  have hq_pos : 0 < q := div_pos hαi_pos (mul_pos hA_pos hBm_pos)
  have hm_pos : 0 < m := by
    by_contra hm_le
    have hm_neg : m < 0 := lt_of_le_of_ne (not_lt.mp hm_le) hm_ne
    have hD_eq : m * D = μ * (2 * m + G) := by dsimp only [D]; linarith
    have hpos_rhs : 0 < μ * (2 * m + G) := mul_pos hμ_pos hsoc
    have hD_neg : D < 0 := by
      by_contra hD_ge; push Not at hD_ge
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt hm_neg) hD_ge]
    have hpos_D : 0 < D := by
      have : A * D = αx / β := by
        field_simp [ne_of_gt hA_pos, hD_ne, ne_of_gt hβ_pos] at hβ_eq ⊢
        linarith
      exact pos_of_mul_pos_right (by rw [this]; exact div_pos hαx hβ_pos) (le_of_lt hA_pos)
    linarith
  -- Price precision bounds
  have hB_lt : B < αx / γ := by
    dsimp only [B]
    rw [hβ_eq]
    have hdenom : (N : ℝ) * γ < A * D := by
      dsimp only [D, G, q]
      have h1 : A * (m + (N : ℝ) * γ / A + αi / (A * Bm)) = m * A + (N : ℝ) * γ + αi / Bm := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hBm_pos]
      rw [h1]
      have h2 : 0 < m * A := mul_pos hm_pos hA_pos
      have h3 : 0 < αi / Bm := div_pos hαi_pos hBm_pos
      linarith
    have heq_B : (N : ℝ) * (αx / (A * D)) = (N : ℝ) * αx / (A * D) := by ring
    rw [heq_B, div_lt_div_iff₀ (mul_pos hA_pos (by dsimp only [D]; linarith)) hγ]
    nlinarith
  have hαz_lt_B2 : αz < B ^ 2 * αε := by
    dsimp only [αz]; unfold dsAlphaZ
    rw [inv_lt_comm₀ (add_pos (one_div_pos.mpr (mul_pos hN_pos hαx))
        (one_div_pos.mpr (mul_pos (sq_pos_of_pos hB_pos) hαε))) (mul_pos (sq_pos_of_pos hB_pos) hαε)]
    rw [← one_div]
    linarith [one_div_pos.mpr (mul_pos hN_pos hαx)]
  have hαz_lt_comp : αz < (αx / γ) ^ 2 * αε := by
    have hsq : B ^ 2 < (αx / γ) ^ 2 := by nlinarith
    linarith [mul_lt_mul_of_pos_right hsq hαε]
  exact ⟨hβ_pos, hm_pos, hB_lt, hαz_lt_B2, hαz_lt_comp⟩

/-- Algebraic helper: the positive quadratic root satisfies `(*)`. -/
lemma ds_quad_root_zero (g c u : ℝ) (hnn : 0 ≤ c ^ 2 + 4 * g * u) :
    ((-c + Real.sqrt (c ^ 2 + 4 * g * u)) / 2) ^ 2 +
    c * ((-c + Real.sqrt (c ^ 2 + 4 * g * u)) / 2) - g * u = 0 := by
  have hsq : Real.sqrt (c ^ 2 + 4 * g * u) ^ 2 = c ^ 2 + 4 * g * u := Real.sq_sqrt hnn
  calc ((-c + Real.sqrt (c ^ 2 + 4 * g * u)) / 2) ^ 2 +
        c * ((-c + Real.sqrt (c ^ 2 + 4 * g * u)) / 2) - g * u
      = (Real.sqrt (c ^ 2 + 4 * g * u) ^ 2 - (c ^ 2 + 4 * g * u)) / 4 := by ring
    _ = 0 := by rw [hsq]; ring

/-- Algebraic helper: `(*)` implies `1/u - 1/mv = (1 - q'/mv) / (mv + g + q')`. -/
lemma ds_zeta_from_quad (g q' u mv : ℝ) (hg : 0 < g) (hq' : 0 < q') (hu : 0 < u) (hmv : 0 < mv)
    (hq0 : mv ^ 2 + (g + q' - 2 * u) * mv - g * u = 0) :
    1 / u - 1 / mv = (1 - q' / mv) / (mv + g + q') := by
  have hD : 0 < mv + g + q' := by linarith
  have hring : (mv - u) * (mv + g + q') = u * (mv - q') := by linarith
  calc 1 / u - 1 / mv
      = (mv - u) / (u * mv) := by field_simp [ne_of_gt hu, ne_of_gt hmv]
    _ = ((mv - u) * (mv + g + q')) / (u * mv * (mv + g + q')) := by
        field_simp [ne_of_gt hu, ne_of_gt hmv, ne_of_gt hD]
    _ = (u * (mv - q')) / (u * mv * (mv + g + q')) := by rw [hring]
    _ = (1 - q' / mv) / (mv + g + q') := by
        field_simp [ne_of_gt hu, ne_of_gt hmv, ne_of_gt hD]

/-- Algebraic helper: FOC + strict concavity implies global optimality for every `(xi, wi)`. -/
lemma ds_global_max_from_foc (γ : ℝ) (N : ℕ) (αx A m G q β ζ : ℝ)
    (hA : 0 < A) (hm : 0 < m) (hD : 0 < m + G + q) (h1z : 0 < 1 + ζ * m)
    (hG : 0 < G) (hGV : (N : ℝ) * γ * (1 / A) = G)
    (hβ : β = αx / (A * (m + G + q)))
    (hζ : ζ = (1 - q / m) / (m + G + q)) :
    0 < 2 * m + (N : ℝ) * γ * (1 / A) ∧
    ∀ xi wi k : ℝ,
      dsUtility γ N m (1 / A) (αx / A * xi + q * wi) wi k ≤
      dsUtility γ N m (1 / A) (αx / A * xi + q * wi) wi ((β * xi - ζ * m * wi) / (1 + ζ * m)) := by
  have hsoc : 0 < 2 * m + G := by linarith
  refine ⟨by rw [hGV]; exact hsoc, fun xi wi => ?_⟩
  have hutil : ∀ k' : ℝ,
      dsUtility γ N m (1 / A) (αx / A * xi + q * wi) wi k' =
      k' * ((αx / A * xi + q * wi) - m * (k' + wi)) - (G / 2) * k' ^ 2 := by
    intro k'; unfold dsUtility; rw [show (N : ℝ) * γ * (1 / A) = G from hGV]
  intro k
  rw [hutil k, hutil]
  have hall : ∀ k' : ℝ,
      k' * (αx / A * xi + q * wi - m * (k' + wi)) - G / 2 * k' ^ 2 ≤
      ((β * xi - ζ * m * wi) / (1 + ζ * m)) *
        (αx / A * xi + q * wi - m * ((β * xi - ζ * m * wi) / (1 + ζ * m) + wi)) -
      G / 2 * ((β * xi - ζ * m * wi) / (1 + ζ * m)) ^ 2 := by
    rw [quadratic_global_max_iff]
    refine ⟨by linarith, ?_⟩
    have hzmD : ζ * m * (m + G + q) = m - q := by
      rw [hζ]; field_simp [ne_of_gt hm, ne_of_gt hD]
    have h1zD : (1 + ζ * m) * (m + G + q) = 2 * m + G := by linarith
    have hxi_eq : αx / A = (2 * m + G) * (β / (1 + ζ * m)) := by
      rw [← h1zD, hβ]; field_simp [ne_of_gt hA, ne_of_gt hD, ne_of_gt h1z]
    have hwi_eq : q - m = (2 * m + G) * (-(ζ * m) / (1 + ζ * m)) := by
      have h1z' : 1 + m * ζ ≠ 0 := by rw [mul_comm]; exact ne_of_gt h1z
      rw [← h1zD]; field_simp [h1z', ne_of_gt h1z]; linarith
    calc αx / A * xi + q * wi - m * wi
        = (αx / A) * xi + (q - m) * wi := by ring
      _ = (2 * m + G) * (β / (1 + ζ * m)) * xi +
          (2 * m + G) * (-(ζ * m) / (1 + ζ * m)) * wi := by rw [hxi_eq, hwi_eq]
      _ = (2 * m + G) * ((β * xi - ζ * m * wi) / (1 + ζ * m)) := by ring
  exact hall k

/-- **Existence of a symmetric linear demand-schedule equilibrium (`ν = 1`) for every `N ≥ 2`**
and every `γ, α_x, α_ε, α_θ > 0` (by intermediate value theorem on `h(B) - B`). -/
theorem ds_equilibrium_exists {N : ℕ} (hN : 2 ≤ N) {γ αx αε αθ : ℝ}
    (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ) :
    ∃ β ζ μ : ℝ, 0 < β ∧ DSEquilibrium N γ αx αε αθ β ζ μ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set BmFun : ℝ → ℝ := fun B => ((N : ℝ) - 1) / (N : ℝ) * B
  set αzFun : ℝ → ℝ := fun B => dsAlphaZ N αx αε B
  set αiFun : ℝ → ℝ := fun B => dsAlphaI N αx αε (BmFun B)
  set AFun : ℝ → ℝ := fun B => αx + αiFun B + αθ
  set μFun : ℝ → ℝ := fun B => αzFun B / (B * (αzFun B + αθ))
  set GFun : ℝ → ℝ := fun B => (N : ℝ) * γ / AFun B
  set qFun : ℝ → ℝ := fun B => αiFun B / (AFun B * BmFun B)
  set cFun : ℝ → ℝ := fun B => GFun B + qFun B - 2 * μFun B
  set mFun : ℝ → ℝ := fun B => (-cFun B + Real.sqrt (cFun B ^ 2 + 4 * GFun B * μFun B)) / 2
  set hFun : ℝ → ℝ := fun B => (N : ℝ) * αx / (mFun B * AFun B + (N : ℝ) * γ + αiFun B / BmFun B)
  have hpos_parts : ∀ B : ℝ, 0 < B →
      0 < BmFun B ∧ 0 < αzFun B ∧ 0 < αiFun B ∧ 0 < AFun B ∧
      0 < μFun B ∧ 0 < GFun B ∧ 0 < qFun B ∧ 0 < mFun B := by
    intro B hB
    have hBm : 0 < BmFun B := mul_pos (div_pos hNm1_pos hN_pos) hB
    have hαz : 0 < αzFun B := inv_pos.mpr (add_pos (one_div_pos.mpr (mul_pos hN_pos hαx))
      (one_div_pos.mpr (mul_pos (sq_pos_of_pos hB) hαε)))
    have hαi : 0 < αiFun B := inv_pos.mpr (add_pos (one_div_pos.mpr (mul_pos hNm1_pos hαx))
      (one_div_pos.mpr (mul_pos (sq_pos_of_pos hBm) hαε)))
    have hA : 0 < AFun B := by dsimp only [AFun]; linarith
    have hμ : 0 < μFun B := div_pos hαz (mul_pos hB (add_pos hαz hαθ))
    have hG : 0 < GFun B := div_pos (mul_pos hN_pos hγ) hA
    have hq : 0 < qFun B := div_pos hαi (mul_pos hA hBm)
    have hdisc : cFun B ^ 2 < cFun B ^ 2 + 4 * GFun B * μFun B := by
      have : 0 < 4 * GFun B * μFun B := mul_pos (mul_pos (by norm_num) hG) hμ
      linarith
    have hsqrt_gt : |cFun B| < Real.sqrt (cFun B ^ 2 + 4 * GFun B * μFun B) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
    have hm : 0 < mFun B := by
      dsimp only [mFun]
      linarith [le_abs_self (cFun B)]
    exact ⟨hBm, hαz, hαi, hA, hμ, hG, hq, hm⟩
  -- Explicit upper bound: m(B) < 2 * μ(B)
  have hm_lt_2μ : ∀ B : ℝ, 0 < B → mFun B < 2 * μFun B := by
    intro B hB
    obtain ⟨_, _, _, _, hμ, hG, hq, _⟩ := hpos_parts B hB
    dsimp only [mFun, cFun]
    have hnn : 0 ≤ GFun B + qFun B + 2 * μFun B := by linarith
    have hsq : (GFun B + qFun B - 2 * μFun B) ^ 2 + 4 * GFun B * μFun B <
        (GFun B + qFun B + 2 * μFun B) ^ 2 := by nlinarith
    have hsqrt : Real.sqrt ((GFun B + qFun B - 2 * μFun B) ^ 2 + 4 * GFun B * μFun B) <
        GFun B + qFun B + 2 * μFun B := by
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  -- Choose explicit δ > 0 with h(δ) > δ
  set K := 2 * (αε / αθ) * (αx + (N : ℝ) * αx + αθ) + αε
  have hK_pos : 0 < K := by positivity
  set δ := min (αx / (4 * γ)) ((N : ℝ) * γ / (2 * K))
  have hδ_pos : 0 < δ := lt_min (div_pos hαx (by positivity)) (div_pos (mul_pos hN_pos hγ) (by positivity))
  have hδ_le_hi : δ ≤ αx / γ := by
    have : δ ≤ αx / (4 * γ) := min_le_left _ _
    have : αx / (4 * γ) < αx / γ := by
      rw [div_lt_div_iff₀ (by positivity) hγ]; nlinarith
    linarith
  have h_at_δ : 0 < hFun δ - δ := by
    obtain ⟨hBm, hαz, hαi, hA, hμ, hG, hq, hm⟩ := hpos_parts δ hδ_pos
    have hαz_le : αzFun δ ≤ δ ^ 2 * αε := by
      dsimp only [αzFun]; unfold dsAlphaZ
      rw [inv_le_comm₀ (add_pos (one_div_pos.mpr (mul_pos hN_pos hαx))
          (one_div_pos.mpr (mul_pos (sq_pos_of_pos hδ_pos) hαε))) (mul_pos (sq_pos_of_pos hδ_pos) hαε)]
      rw [← one_div]
      linarith [one_div_pos.mpr (mul_pos hN_pos hαx)]
    have hαi_le_Bm : αiFun δ ≤ BmFun δ ^ 2 * αε := by
      dsimp only [αiFun]; unfold dsAlphaI
      rw [inv_le_comm₀ (add_pos (one_div_pos.mpr (mul_pos hNm1_pos hαx))
          (one_div_pos.mpr (mul_pos (sq_pos_of_pos hBm) hαε))) (mul_pos (sq_pos_of_pos hBm) hαε)]
      rw [← one_div]
      linarith [one_div_pos.mpr (mul_pos hNm1_pos hαx)]
    have hαi_le_N : αiFun δ ≤ (N : ℝ) * αx := by
      dsimp only [αiFun]; unfold dsAlphaI
      rw [inv_le_comm₀ (add_pos (one_div_pos.mpr (mul_pos hNm1_pos hαx))
          (one_div_pos.mpr (mul_pos (sq_pos_of_pos hBm) hαε))) (mul_pos hN_pos hαx)]
      rw [← one_div]
      have h1 : 1 / ((N : ℝ) * αx) < 1 / (((N : ℝ) - 1) * αx) :=
        one_div_lt_one_div_of_lt (mul_pos hNm1_pos hαx) (by nlinarith)
      linarith [one_div_pos.mpr (mul_pos (sq_pos_of_pos hBm) hαε)]
    have hμ_le : μFun δ ≤ δ * (αε / αθ) := by
      dsimp only [μFun]
      rw [div_le_iff₀ (mul_pos hδ_pos (add_pos hαz hαθ))]
      have hmul : δ * (αε / αθ) * (δ * (αzFun δ + αθ)) = δ ^ 2 * αε * (1 + αzFun δ / αθ) := by
        field_simp [ne_of_gt hαθ]; ring
      rw [hmul]
      have : 1 ≤ 1 + αzFun δ / αθ := by linarith [div_pos hαz hαθ]
      nlinarith [mul_pos (sq_pos_of_pos hδ_pos) hαε]
    have hαi_div_le : αiFun δ / BmFun δ ≤ δ * αε := by
      have h1 : αiFun δ / BmFun δ ≤ BmFun δ * αε := by
        rw [div_le_iff₀ hBm]; linarith
      have h2 : BmFun δ ≤ δ := by
        dsimp only [BmFun]
        have : ((N : ℝ) - 1) / (N : ℝ) < 1 := by rw [div_lt_one hN_pos]; linarith
        nlinarith
      nlinarith
    have hA_le : AFun δ ≤ αx + (N : ℝ) * αx + αθ := by dsimp only [AFun]; linarith
    have hm_le : mFun δ ≤ 2 * (δ * (αε / αθ)) := by linarith [hm_lt_2μ δ hδ_pos]
    have hsum_le : mFun δ * AFun δ + αiFun δ / BmFun δ ≤ δ * K := by
      dsimp only [K]
      have h1 : mFun δ * AFun δ ≤ 2 * (δ * (αε / αθ)) * (αx + (N : ℝ) * αx + αθ) :=
        mul_le_mul hm_le hA_le (le_of_lt hA) (by positivity)
      linarith
    have hδK : δ * K ≤ (N : ℝ) * γ / 2 := by
      have : δ ≤ (N : ℝ) * γ / (2 * K) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have hden_lt : mFun δ * AFun δ + (N : ℝ) * γ + αiFun δ / BmFun δ < 2 * (N : ℝ) * γ := by
      have hNg_pos : 0 < (N : ℝ) * γ := mul_pos hN_pos hγ
      linarith
    have hden_pos : 0 < mFun δ * AFun δ + (N : ℝ) * γ + αiFun δ / BmFun δ := by
      linarith [mul_pos hm hA, div_pos hαi hBm, mul_pos hN_pos hγ]
    have hh_gt : αx / (2 * γ) < hFun δ := by
      dsimp only [hFun]
      rw [div_lt_div_iff₀ (by positivity) hden_pos]
      nlinarith
    have hδ_le_q : δ ≤ αx / (4 * γ) := min_le_left _ _
    have : αx / (4 * γ) < αx / (2 * γ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have h_at_hi : hFun (αx / γ) - αx / γ < 0 := by
    have hhi_pos : 0 < αx / γ := div_pos hαx hγ
    obtain ⟨hBm, _, hαi, hA, _, _, _, hm⟩ := hpos_parts (αx / γ) hhi_pos
    have hden_gt : (N : ℝ) * γ < mFun (αx / γ) * AFun (αx / γ) + (N : ℝ) * γ + αiFun (αx / γ) / BmFun (αx / γ) := by
      linarith [mul_pos hm hA, div_pos hαi hBm]
    have hh_lt : hFun (αx / γ) < αx / γ := by
      dsimp only [hFun]
      rw [div_lt_div_iff₀ (by linarith [mul_pos hN_pos hγ]) hγ]
      nlinarith
    linarith
  -- Continuity of hFun - id on [δ, α_x / γ]
  have hcont : ContinuousOn (fun B => hFun B - B) (Set.Icc δ (αx / γ)) := by
    have hBm_cont : ContinuousOn BmFun (Set.Icc δ (αx / γ)) :=
      continuousOn_const.mul continuous_id.continuousOn
    have hBm_ne : ∀ B ∈ Set.Icc δ (αx / γ), BmFun B ≠ 0 :=
      fun B hB => ne_of_gt (hpos_parts B (lt_of_lt_of_le hδ_pos hB.1)).1
    have hB_ne : ∀ B ∈ Set.Icc δ (αx / γ), B ≠ 0 :=
      fun B hB => ne_of_gt (lt_of_lt_of_le hδ_pos hB.1)
    have hαz_cont : ContinuousOn αzFun (Set.Icc δ (αx / γ)) := by
      apply ContinuousOn.inv₀
      · apply ContinuousOn.add continuousOn_const
        apply ContinuousOn.div continuousOn_const
        · exact (continuous_id.pow 2).continuousOn.mul continuousOn_const
        · intro B hB; exact mul_ne_zero (pow_ne_zero 2 (hB_ne B hB)) (ne_of_gt hαε)
      · intro B hB
        exact ne_of_gt (add_pos (one_div_pos.mpr (mul_pos hN_pos hαx))
          (one_div_pos.mpr (mul_pos (sq_pos_of_pos (lt_of_lt_of_le hδ_pos hB.1)) hαε)))
    have hαi_cont : ContinuousOn αiFun (Set.Icc δ (αx / γ)) := by
      apply ContinuousOn.inv₀
      · apply ContinuousOn.add continuousOn_const
        apply ContinuousOn.div continuousOn_const
        · exact (hBm_cont.pow 2).mul continuousOn_const
        · intro B hB; exact mul_ne_zero (pow_ne_zero 2 (hBm_ne B hB)) (ne_of_gt hαε)
      · intro B hB
        exact ne_of_gt (add_pos (one_div_pos.mpr (mul_pos hNm1_pos hαx))
          (one_div_pos.mpr (mul_pos (sq_pos_of_pos (hpos_parts B (lt_of_lt_of_le hδ_pos hB.1)).1) hαε)))
    have hA_cont : ContinuousOn AFun (Set.Icc δ (αx / γ)) :=
      (continuousOn_const.add hαi_cont).add continuousOn_const
    have hA_ne : ∀ B ∈ Set.Icc δ (αx / γ), AFun B ≠ 0 :=
      fun B hB => ne_of_gt (hpos_parts B (lt_of_lt_of_le hδ_pos hB.1)).2.2.2.1
    have hμ_cont : ContinuousOn μFun (Set.Icc δ (αx / γ)) :=
      hαz_cont.div (continuous_id.continuousOn.mul (hαz_cont.add continuousOn_const))
        (fun B hB => mul_ne_zero (hB_ne B hB)
          (ne_of_gt (add_pos (hpos_parts B (lt_of_lt_of_le hδ_pos hB.1)).2.1 hαθ)))
    have hG_cont : ContinuousOn GFun (Set.Icc δ (αx / γ)) :=
      continuousOn_const.div hA_cont hA_ne
    have hq_cont : ContinuousOn qFun (Set.Icc δ (αx / γ)) :=
      hαi_cont.div (hA_cont.mul hBm_cont) (fun B hB => mul_ne_zero (hA_ne B hB) (hBm_ne B hB))
    have hc_cont : ContinuousOn cFun (Set.Icc δ (αx / γ)) :=
      (hG_cont.add hq_cont).sub (continuousOn_const.mul hμ_cont)
    have hm_cont : ContinuousOn mFun (Set.Icc δ (αx / γ)) :=
      (hc_cont.neg.add (Real.continuous_sqrt.comp_continuousOn
        ((hc_cont.pow 2).add ((continuousOn_const.mul hG_cont).mul hμ_cont)))).div_const 2
    have hden_cont : ContinuousOn (fun B => mFun B * AFun B + (N : ℝ) * γ + αiFun B / BmFun B) (Set.Icc δ (αx / γ)) :=
      ((hm_cont.mul hA_cont).add continuousOn_const).add (hαi_cont.div hBm_cont hBm_ne)
    have hden_ne : ∀ B ∈ Set.Icc δ (αx / γ), mFun B * AFun B + (N : ℝ) * γ + αiFun B / BmFun B ≠ 0 := by
      intro B hB
      obtain ⟨hBm, _, hαi, hA, _, _, _, hm⟩ := hpos_parts B (lt_of_lt_of_le hδ_pos hB.1)
      exact ne_of_gt (by linarith [mul_pos hm hA, div_pos hαi hBm, mul_pos hN_pos hγ])
    exact (continuousOn_const.div hden_cont hden_ne).sub continuous_id.continuousOn
  -- Apply IVT on [δ, α_x / γ]
  have hmem : (0 : ℝ) ∈ Set.Icc (hFun (αx / γ) - αx / γ) (hFun δ - δ) :=
    ⟨le_of_lt h_at_hi, le_of_lt h_at_δ⟩
  obtain ⟨B, ⟨hδ_B, _⟩, hfix⟩ := intermediate_value_Icc' hδ_le_hi hcont hmem
  have hB_pos : 0 < B := lt_of_lt_of_le hδ_pos hδ_B
  have hB_eq_h : hFun B = B := by linarith
  obtain ⟨hBm, hαz, hαi, hA, hμ, hG, hq, hm⟩ := hpos_parts B hB_pos
  set β := B / (N : ℝ)
  set μ := μFun B
  set m := mFun B
  set ζ := 1 / μ - 1 / m
  have hβ_pos : 0 < β := div_pos hB_pos hN_pos
  have hNB : (N : ℝ) * β = B := by dsimp only [β]; field_simp [ne_of_gt hN_pos]
  have hNm1B : ((N : ℝ) - 1) * β = BmFun B := by
    dsimp only [β, BmFun]; field_simp [ne_of_gt hN_pos]
  have hden_eq : 1 - μ * ζ = μ / m := by
    dsimp only [ζ]; field_simp [ne_of_gt hμ, ne_of_gt hm]; ring
  have hden_ne : 1 - μ * ζ ≠ 0 := by rw [hden_eq]; exact ne_of_gt (div_pos hμ hm)
  have hm_eq : μ / (1 - μ * ζ) = m := by
    rw [hden_eq]; field_simp [ne_of_gt hμ, ne_of_gt hm]
  have hquad : m ^ 2 + (GFun B + qFun B - 2 * μ) * m - GFun B * μ = 0 :=
    ds_quad_root_zero (GFun B) (GFun B + qFun B - 2 * μ) μ (by positivity)
  have hD_eq : m + GFun B + qFun B = (m * AFun B + (N : ℝ) * γ + αiFun B / BmFun B) / AFun B := by
    dsimp only [GFun, qFun]
    field_simp [ne_of_gt hA, ne_of_gt hBm]
  have hβ_foc : β = αx / (AFun B * (m + GFun B + qFun B)) := by
    rw [hD_eq]
    have h1 : AFun B * ((m * AFun B + (N : ℝ) * γ + αiFun B / BmFun B) / AFun B) =
        m * AFun B + (N : ℝ) * γ + αiFun B / BmFun B := by field_simp [ne_of_gt hA]
    rw [h1]
    calc β = B / (N : ℝ) := rfl
      _ = hFun B / (N : ℝ) := by rw [hB_eq_h]
      _ = ((N : ℝ) * αx / (m * AFun B + (N : ℝ) * γ + αiFun B / BmFun B)) / (N : ℝ) := rfl
      _ = αx / (m * AFun B + (N : ℝ) * γ + αiFun B / BmFun B) := by
          field_simp [ne_of_gt hN_pos]
  have hζ_foc : ζ = (1 - qFun B / m) / (m + GFun B + qFun B) :=
    ds_zeta_from_quad (GFun B) (qFun B) μ m hG hq hμ hm hquad
  have h1z_eq : 1 + ζ * m = m / μ := by
    rw [← hm_eq, one_add_zeta_m hden_ne, hden_eq]; field_simp [ne_of_gt hμ, ne_of_gt hm]
  have h1z_pos : 0 < 1 + ζ * m := by rw [h1z_eq]; exact div_pos hm hμ
  refine ⟨β, ζ, μ, hβ_pos, ?_, hden_ne, ?_⟩
  · rw [hNB]; exact (ds_mu_eq hN hαx hαε hαθ (ne_of_gt hB_pos)).symm
  · dsimp only
    rw [hm_eq, hNm1B]
    simp only [ne_of_gt hβ_pos, ↓reduceIte]
    exact ds_global_max_from_foc γ N αx (AFun B) m (GFun B) (qFun B) β ζ
      hA hm (by linarith) h1z_pos hG (by dsimp only [GFun]; ring) hβ_foc hζ_foc

#print axioms ds_precision_lt_competitive
#print axioms ds_equilibrium_exists

end DemandSchedules

/-!
# Final Unified Theorem & Exact Separating Example
# (Market Orders `ν = 0` AND Demand Schedules `ν = 1`, Every `N ≥ 2`, Every Finite `α_x > 0`)
-/

section UnifiedTheorem

/-- **Unified Top Theorem (Challe & Chrétien 2018, Kyle 1989 imperfect competition, both orders):**
For every `N ≥ 2` and every finite `α_x, α_ε, α_θ, γ > 0`:
1. **Existence:** a symmetric linear equilibrium exists both for pure market orders (`ν = 0`)
   and for demand schedules (`ν = 1`, Kyle 1989).
2. **Uniqueness region widens (market orders, `ν = 0`):** in every symmetric linear equilibrium,
   true price precision satisfies `α_z(N, k=1) < α_z(N, k=0) < α_z(∞)`, so wherever perfect
   competition gives one equilibrium in the coordination game (`α_z(∞) ≤ √(2π α_x) - α_θ`),
   so does every symmetric linear equilibrium with `N` strategic traders.
3. **Uniqueness region widens (demand schedules, `ν = 1`):** in every symmetric linear
   equilibrium (`DSEquilibrium`, under the named slope-change belief assumption and `1 - μ ζ ≠ 0`),
   true price precision satisfies `α_z(N) < (α_x / γ)² α_ε = α_{z,comp}`, so wherever perfect
   competition gives one equilibrium in the coordination game (`α_{z,comp} ≤ √(2π α_x) - α_θ`),
   so does every symmetric linear equilibrium with `N` strategic traders. -/
theorem challe_chretien_kyle_global_game {N : ℕ} (hN : 2 ≤ N)
    {γ αx αε αθ : ℝ} (hγ : 0 < γ) (hαx : 0 < αx) (hαε : 0 < αε) (hαθ : 0 < αθ) :
    -- (1) Existence for both orders
    (∃ Bs ys : ℝ, 0 < Bs ∧ 0 < ys ∧ moFOC (1 / (N : ℝ)) 1 γ αx αε αθ Bs ys) ∧
    (∃ β ζ μ : ℝ, 0 < β ∧ DSEquilibrium N γ αx αε αθ β ζ μ) ∧
    -- (2) Market orders: every symmetric linear equilibrium preserves uniqueness
    (∀ Bs Bc ys yc : ℝ, 0 < Bs → 0 < Bc → 0 < ys → 0 < yc →
      moFOC (1 / (N : ℝ)) 1 γ αx αε αθ Bs ys →
      moFOC 0 0 γ αx αε αθ Bc yc →
      alphaZMO (1 / (N : ℝ)) αx αθ ys < alphaZMO 0 αx αθ yc ∧
      (alphaZMO 0 αx αθ yc ≤ Real.sqrt (2 * Real.pi * αx) - αθ →
        alphaZMO (1 / (N : ℝ)) αx αθ ys < Real.sqrt (2 * Real.pi * αx) - αθ)) ∧
    -- (3) Demand schedules: every symmetric linear equilibrium preserves uniqueness
    (∀ β ζ μ : ℝ, DSEquilibrium N γ αx αε αθ β ζ μ →
      dsAlphaZ N αx αε ((N : ℝ) * β) < (αx / γ) ^ 2 * αε ∧
      ((αx / γ) ^ 2 * αε ≤ Real.sqrt (2 * Real.pi * αx) - αθ →
        dsAlphaZ N αx αε ((N : ℝ) * β) < Real.sqrt (2 * Real.pi * αx) - αθ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he0 : 0 < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  have he1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨?_, ds_equilibrium_exists hN hγ hαx hαε hαθ, ?_, ?_⟩
  · obtain ⟨Bs, ys, hBs, hys, heq⟩ :=
      mo_root_exists (e := 1 / (N : ℝ)) (k := 1) (le_of_lt he0) he1 (by norm_num) hγ hαx hαε hαθ
    exact ⟨Bs, ys, hBs, hys, (moFOC_iff_moEq (le_of_lt he0) hαx hαθ hys).mpr heq⟩
  · intro Bs Bc ys yc hBs hBc hys hyc hs hc
    obtain ⟨Bp, yp, hBp, hyp, hp_eq⟩ :=
      mo_root_exists (le_of_lt he0) he1 (le_refl 0) hγ hαx hαε hαθ
    have hp_foc := (moFOC_iff_moEq (le_of_lt he0) hαx hαθ hyp).mpr hp_eq
    have hwid := mo_widens_uniqueness_region (show 1 ≤ N by omega) hγ hαx hαε hαθ
      hBs hBp hBc hys hyp hyc hs hp_foc hc
    exact ⟨lt_trans hwid.1 hwid.2.1, fun huniq => (hwid.2.2 huniq).1⟩
  · intro β ζ μ heq
    have hlt := (ds_precision_lt_competitive hN hγ hαx hαε hαθ heq).2.2.2.2
    exact ⟨hlt, fun huniq => lt_of_lt_of_le hlt huniq⟩

/-- **Exact common separating example for BOTH kinds of order (Reader 4):**
`N = 2, α_x = 1/2, α_θ = 1/2, α_ε = 4, γ = 1/4`.
The uniqueness cutoff is `√(2π · 1/2) - 1/2 = √π - 1/2 > 1` (since `π > 3 > 9/4`).
- With `N = 2` strategic traders (either market orders or demand schedules), in **every**
  symmetric linear equilibrium, `1/α_z = 1 + 1/(4 B²) > 1`, so `α_z < 1 < √π - 1/2` (UNIQUE —
  no root needed!).
- Under perfect competition with demand schedules: `B = α_x / γ = 2`, `α_z = 4 · 2² = 16 > √π - 1/2`
  (MULTIPLE).
- Under perfect competition with market orders: `y = 1/(8 B²)`, equation `B(y + 2) = 2(1 + y)`;
  at `B = 1` (`y = 1/8`), `B(y + 2) = 17/8 < 18/8 = 2(1 + y)`, so `B > 1` and
  `α_z = 4 B² > 4 > √π - 1/2` (MULTIPLE). -/
theorem exact_separating_example_both_orders :
    let cut := Real.sqrt (2 * Real.pi * (1 / 2)) - 1 / 2
    -- Cutoff > 1
    1 < cut ∧
    -- Every N=2 strategic market-order equilibrium is unique (α_z < 1 < cut)
    (∀ Bs ys : ℝ, 0 < Bs → 0 < ys → moFOC (1 / 2) 1 (1 / 4) (1 / 2) 4 (1 / 2) Bs ys →
      alphaZMO (1 / 2) (1 / 2) (1 / 2) ys < 1 ∧ alphaZMO (1 / 2) (1 / 2) (1 / 2) ys < cut) ∧
    -- Every N=2 strategic demand-schedule equilibrium is unique (α_z < 1 < cut)
    (∀ β ζ μ : ℝ, DSEquilibrium 2 (1 / 4) (1 / 2) 4 (1 / 2) β ζ μ →
      dsAlphaZ 2 (1 / 2) 4 (2 * β) < 1 ∧ dsAlphaZ 2 (1 / 2) 4 (2 * β) < cut) ∧
    -- Perfect competition, demand schedules: α_z = 16 > cut (multiple)
    ((1 / 2 : ℝ) / (1 / 4)) ^ 2 * 4 = 16 ∧ cut < 16 ∧
    -- Perfect competition, market orders: exists, α_z > 4 > cut (multiple)
    (∃ Bc yc : ℝ, 0 < Bc ∧ 0 < yc ∧ moFOC 0 0 (1 / 4) (1 / 2) 4 (1 / 2) Bc yc ∧
      4 < alphaZMO 0 (1 / 2) (1 / 2) yc ∧ cut < alphaZMO 0 (1 / 2) (1 / 2) yc) := by
  intro cut
  have hcut_gt : 1 < cut := by
    dsimp only [cut]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : ((3 / 2 : ℝ)) ^ 2 < 2 * Real.pi * (1 / 2) := by linarith
    have : (3 / 2 : ℝ) < Real.sqrt (2 * Real.pi * (1 / 2)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  have hcut_lt4 : cut < 4 := by
    dsimp only [cut]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : 2 * Real.pi * (1 / 2) < ((9 / 2 : ℝ)) ^ 2 := by linarith
    have : Real.sqrt (2 * Real.pi * (1 / 2)) < 9 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  refine ⟨hcut_gt, ?_, ?_, by norm_num, by linarith, ?_⟩
  · -- Market orders, N = 2: 1/α_z = 1 + 2*ys > 1
    intro Bs ys _ hys _
    have hlt1 : alphaZMO (1 / 2) (1 / 2) (1 / 2) ys < 1 := by
      unfold alphaZMO
      rw [inv_lt_one_iff₀]; right; linarith
    exact ⟨hlt1, lt_trans hlt1 hcut_gt⟩
  · -- Demand schedules, N = 2: 1/α_z = 1 + 1/(4*(2β)²) > 1
    intro β ζ μ heq
    have hβ_pos := (ds_precision_lt_competitive (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) heq).1
    have hlt1 : dsAlphaZ 2 (1 / 2) 4 (2 * β) < 1 := by
      unfold dsAlphaZ
      rw [inv_lt_one_iff₀]; right
      have hpos : 0 < 1 / ((2 * β) ^ 2 * 4) := one_div_pos.mpr (by positivity)
      norm_num only [Nat.cast_ofNat]
      have h1 : (1 : ℝ) / ((2 : ℝ) * (1 / 2)) = 1 := by norm_num
      linarith
    exact ⟨hlt1, lt_trans hlt1 hcut_gt⟩
  · -- Perfect competition, market orders: B > 1 => α_z = 4 B² > 4 > cut
    obtain ⟨Bc, yc, hBc, hyc, hc_eq⟩ :=
      mo_root_exists (e := 0) (k := 0) (γ := 1 / 4) (αx := 1 / 2) (αε := 4) (αθ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hc_foc := (moFOC_iff_moEq (by norm_num) (by norm_num) (by norm_num) hyc).mpr hc_eq
    have hyc_eq : yc = 1 / (8 * Bc ^ 2) := by
      have h := hc_eq.1; field_simp [ne_of_gt hBc] at h ⊢; linarith
    have hlin : Bc * (yc + 2) = 2 * (1 + yc) := by
      have h := hc_eq.2
      unfold QMO sMO tauMO at h
      field_simp at h
      nlinarith
    have hBc_gt1 : 1 < Bc := by
      by_contra hle; push Not at hle
      have hyc_ge : 1 / 8 ≤ yc := by
        rw [hyc_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have : Bc * (yc + 2) ≤ 1 * (yc + 2) := mul_le_mul_of_nonneg_right hle (by linarith)
      linarith
    have hαz_gt4 : 4 < alphaZMO 0 (1 / 2) (1 / 2) yc := by
      unfold alphaZMO
      rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      rw [hyc_eq]
      have h1 : (1 / (8 * Bc ^ 2)) / (1 / 2) = 1 / (4 * Bc ^ 2) := by field_simp [ne_of_gt hBc]; ring
      simp only [zero_div, zero_add, h1]
      rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact ⟨Bc, yc, hBc, hyc, hc_foc, hαz_gt4, lt_trans hcut_lt4 hαz_gt4⟩

#print axioms challe_chretien_kyle_global_game
#print axioms exact_separating_example_both_orders

end UnifiedTheorem
