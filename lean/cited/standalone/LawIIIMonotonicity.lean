/-
# Law III Strict Monotonicity of Equilibrium Entry Profits (F-03)

Standalone Lean 4 formalization proving the COMPLETE analytic monotonicity
of Law III discrete-auction Kyle-Back equilibrium profits (Theorem B(a)–(d),
strengthened from `n ≥ 2` to ALL integers `n ≥ 1` and ALL `q ∈ (0, 1)`).

## Key Algebraic Discovery
Let `g_n(r) = ((n + 1) * r - 1) / (r * √r * (1 + (n - 1) * r))` and
`Θ(r, q) = q * √(r * (1 - r)) / (1 - q * √r)`.
The logarithmic derivative of `Θ(·, q)` has numerator
  `h(r, q) = 1 - 2 * r + q * r * √r`.
Notice the EXACT identity (no numerical bounds required!):
  `h(r, q) = r * √r * (q - g_1(r))` for all `r > 0`.
Since `g_1(r) = (2 * r - 1) / (r * √r)` is strictly increasing on `(0, 1)` with
`g_1(r*_1(q)) = q`, we have `h(r, q) > 0` for ALL `r ∈ (0, r*_1(q))`!
Hence `Θ(·, q)` is strictly increasing on the ENTIRE interval `(0, r*_1(q)]`
(attaining its unique global maximum on `(0, 1)` at the monopoly root `r*_1(q)`).

Combined with `g_{n+1}(r) - g_n(r) = 2 * r * (1 - r) / (r * √r * (1 + n*r) * (1 + (n-1)*r)) > 0`,
which yields `r*_{n+1}(q) < r*_n(q)` for all `n ≥ 1` and `q ∈ (0, 1)`, we prove:
1. `agg_strict_anti`: `Agg_{n+1}(q) < Agg_n(q)` for ALL `n ≥ 1`, `q ∈ (0, 1)`, `σ, Σ₀, Δ > 0`.
2. `pi_strict_anti`:  `π_{n+1}(q) < π_n(q)` for ALL `n ≥ 1`, `q ∈ (0, 1)`, `σ, Σ₀, Δ > 0`.
3. `oligopoly_ceiling`: for ALL `n ≥ 2` and `q ∈ (0, 1)`,
   `Agg_n(q) ≤ Agg_2(q) < σ * √(Σ₀ * Δ) * Θ(r̄₂, 1)` and
   `π_n(q) ≤ π_2(q) < (σ * √(Σ₀ * Δ) / 2) * Θ(r̄₂, 1)`,
   where `r̄₂ ∈ (1/3, 1)` is the unique root of `g_2(r̄₂) = 1`.
4. `lawIII_strict_monotonicity_headline`: bundles all results.

All proofs use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`.
-/
import Mathlib

namespace LawIIIMonotonicity

open Set

/-! ### 1. Core Definitions -/

/-- Characteristic equation function `g_n(r) = ((n + 1) * r - 1) / (r * √r * (1 + (n - 1) * r))`. -/
noncomputable def g (n : ℕ) (r : ℝ) : ℝ :=
  (((n : ℝ) + 1) * r - 1) / (r * Real.sqrt r * (1 + ((n : ℝ) - 1) * r))

/-- Quadratic numerator of `g_n'(r)`: `Q_n(r) = -3 * (n² - 1) * r² + (4 * n - 6) * r + 3`. -/
def Q (n : ℕ) (r : ℝ) : ℝ :=
  -3 * ((n : ℝ) ^ 2 - 1) * r ^ 2 + (4 * (n : ℝ) - 6) * r + 3

/-- Normalized aggregate profit factor `Θ(r, q) = q * √(r * (1 - r)) / (1 - q * √r)`. -/
noncomputable def Theta (r q : ℝ) : ℝ :=
  q * Real.sqrt (r * (1 - r)) / (1 - q * Real.sqrt r)

/-- Squared factor `Θ(r, q)² = q² * r * (1 - r) / (1 - q * √r)²` (smooth rational in `√r`). -/
noncomputable def ThetaSq (r q : ℝ) : ℝ :=
  q ^ 2 * (r * (1 - r)) / (1 - q * Real.sqrt r) ^ 2

/-- Derivative numerator `h(r, q) = 1 - 2 * r + q * r * √r`. -/
noncomputable def hNum (r q : ℝ) : ℝ :=
  1 - 2 * r + q * r * Real.sqrt r

/-- Aggregate equilibrium profit `Agg_n = σ * √(Σ₀ * Δ) * Θ(r, q)`. -/
noncomputable def AggProfit (σ Sigma0 Δ r q : ℝ) : ℝ :=
  σ * Real.sqrt (Sigma0 * Δ) * Theta r q

/-- Per-entrant equilibrium profit `π_n = Agg_n / n`. -/
noncomputable def PiProfit (σ Sigma0 Δ r q : ℝ) (n : ℕ) : ℝ :=
  AggProfit σ Sigma0 Δ r q / (n : ℝ)

/-! ### 2. Basic Positivity, Identities, and Strict Monotonicity of `g_n` in `n` -/

lemma denom_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < 1 + ((n : ℝ) - 1) * r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

lemma g_one_eq {r : ℝ} : g 1 r = (2 * r - 1) / (r * Real.sqrt r) := by
  unfold g
  push_cast
  ring

lemma hNum_eq_mul_sub_g_one {r q : ℝ} (hr : 0 < r) :
    hNum r q = r * Real.sqrt r * (q - g 1 r) := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hden : r * Real.sqrt r ≠ 0 := by positivity
  rw [hNum, g_one_eq]
  field_simp [hden]
  ring

lemma Theta_pos {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < Theta r q := by
  unfold Theta
  have hsr : Real.sqrt r < 1 := by
    calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hr.1.le hr.2
      _ = 1 := Real.sqrt_one
  have hden : 0 < 1 - q * Real.sqrt r := by nlinarith [hq.1, hq.2, Real.sqrt_nonneg r]
  have hnum : 0 < q * Real.sqrt (r * (1 - r)) :=
    mul_pos hq.1 (Real.sqrt_pos.mpr (mul_pos hr.1 (sub_pos.mpr hr.2)))
  exact div_pos hnum hden

lemma Theta_sq_eq_ThetaSq {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (Theta r q) ^ 2 = ThetaSq r q := by
  unfold Theta ThetaSq
  rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le))]

lemma g_at_left {n : ℕ} (hn : 1 ≤ n) :
    g n (1 / ((n : ℝ) + 1)) = 0 := by
  unfold g
  have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnum : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) - 1 = 0 := by
    field_simp [hnp]; ring
  rw [hnum, zero_div]

lemma g_at_one {n : ℕ} (hn : 1 ≤ n) : g n 1 = 1 := by
  unfold g
  have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mul_one, Real.sqrt_one]
  field_simp [hnp]
  ring

/-- Exact difference identity: `g_{n+1}(r) - g_n(r) = 2 * r * (1 - r) / (r * √r * (1 + n*r) * (1 + (n-1)*r))`. -/
lemma g_step_sub {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    g (n + 1) r - g n r =
      2 * r * (1 - r) /
        (r * Real.sqrt r * (1 + (n : ℝ) * r) * (1 + ((n : ℝ) - 1) * r)) := by
  have hr0 : 0 < r := hr.1
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hd1 : 0 < 1 + (n : ℝ) * r := by positivity
  have hd0 : 0 < 1 + ((n : ℝ) - 1) * r := denom_pos hn hr0
  unfold g
  push_cast
  have hd0' : 0 < 1 + (n : ℝ) * r - r := by linarith
  have h1 : r * Real.sqrt r * (1 + ((n : ℝ) + 1 - 1) * r) =
      r * Real.sqrt r * (1 + (n : ℝ) * r) := by ring
  rw [h1]
  have h2 : 1 + ((n : ℝ) - 1) * r = 1 + (n : ℝ) * r - r := by ring
  rw [h2]
  field_simp [hr0.ne', hsr.ne', hd1.ne', hd0'.ne']
  ring

/-- **Strict monotonicity of `g_n(r)` in `n`** for all `n ≥ 1` and `r ∈ (0, 1)`. -/
theorem g_strictMono_n {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    g n r < g (n + 1) r := by
  have hsub := g_step_sub hn hr
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hd1 : 0 < 1 + (n : ℝ) * r := by positivity
  have hd0 : 0 < 1 + ((n : ℝ) - 1) * r := denom_pos hn hr0
  have hpos : 0 < 2 * r * (1 - r) /
      (r * Real.sqrt r * (1 + (n : ℝ) * r) * (1 + ((n : ℝ) - 1) * r)) := by positivity
  linarith

/-! ### 3. Derivative of `g_n`, Sign Structure, and Root Existence/Uniqueness -/

lemma hasDerivAt_g {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (g n)
      (Q n r / (2 * r ^ 2 * Real.sqrt r * (1 + ((n : ℝ) - 1) * r) ^ 2)) r := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hd : 0 < 1 + ((n : ℝ) - 1) * r := denom_pos hn hr
  have hnum : HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x - 1) ((n : ℝ) + 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((n : ℝ) + 1)).sub_const 1
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r :=
    Real.hasDerivAt_sqrt hr.ne'
  have hmul1 : HasDerivAt (fun x : ℝ => x * Real.sqrt x)
      (1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r))) r :=
    (hasDerivAt_id r).mul hsqrt
  have hlin : HasDerivAt (fun x : ℝ => 1 + ((n : ℝ) - 1) * x) ((n : ℝ) - 1) r := by
    simpa using (((hasDerivAt_id r).const_mul ((n : ℝ) - 1)).const_add 1)
  have hden : HasDerivAt (fun x : ℝ => x * Real.sqrt x * (1 + ((n : ℝ) - 1) * x))
      ((1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r))) * (1 + ((n : ℝ) - 1) * r) +
        r * Real.sqrt r * ((n : ℝ) - 1)) r :=
    hmul1.mul hlin
  have hden_ne : r * Real.sqrt r * (1 + ((n : ℝ) - 1) * r) ≠ 0 := by positivity
  have hq := hnum.div hden hden_ne
  have heq_f : g n = fun x : ℝ => (((n : ℝ) + 1) * x - 1) / (x * Real.sqrt x * (1 + ((n : ℝ) - 1) * x)) := rfl
  have heq_d : Q n r / (2 * r ^ 2 * Real.sqrt r * (1 + ((n : ℝ) - 1) * r) ^ 2) =
      (((n : ℝ) + 1) * (r * Real.sqrt r * (1 + ((n : ℝ) - 1) * r)) -
        (((n : ℝ) + 1) * r - 1) * ((1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r))) * (1 + ((n : ℝ) - 1) * r) +
          r * Real.sqrt r * ((n : ℝ) - 1))) /
      (r * Real.sqrt r * (1 + ((n : ℝ) - 1) * r)) ^ 2 := by
    unfold Q
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp [hr.ne', hsr.ne', hd.ne']
    rw [hsq]
    ring
  rw [heq_f, heq_d]
  exact hq

lemma continuousOn_g {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (g n) (Ioc (0 : ℝ) 1) := by
  intro r hr
  exact (hasDerivAt_g hn hr.1).continuousAt.continuousWithinAt

lemma Q_at_left {n : ℕ} (hn : 1 ≤ n) :
    Q n (1 / ((n : ℝ) + 1)) = 4 * (n : ℝ) / ((n : ℝ) + 1) := by
  unfold Q
  have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hnp]
  ring

lemma Q_at_one {n : ℕ} : Q n 1 = (n : ℝ) * (4 - 3 * (n : ℝ)) := by
  unfold Q
  ring

lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I)
    (hcont : ContinuousOn f I)
    (hderiv : ∀ x ∈ interior I, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ interior I, 0 < f' x) : StrictMonoOn f I := by
  apply strictMonoOn_of_deriv_pos hconv hcont
  intro x hx
  rw [(hderiv x hx).deriv]
  exact hpos x hx

lemma strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I)
    (hcont : ContinuousOn f I)
    (hderiv : ∀ x ∈ interior I, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ interior I, f' x < 0) : StrictAntiOn f I := by
  apply strictAntiOn_of_deriv_neg hconv hcont
  intro x hx
  rw [(hderiv x hx).deriv]
  exact hneg x hx

/-- For `n = 1`, `g_1` is strictly increasing on `(0, 1]`. -/
theorem g_one_strictMonoOn : StrictMonoOn (g 1) (Ioc (0 : ℝ) 1) := by
  apply strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 1) (continuousOn_g le_rfl)
  · intro r hr
    rw [interior_Ioc] at hr
    exact hasDerivAt_g le_rfl hr.1
  · intro r hr
    rw [interior_Ioc] at hr
    have hQ : 0 < Q 1 r := by
      unfold Q; push_cast; linarith [hr.2]
    have hd : 0 < 2 * r ^ 2 * Real.sqrt r * (1 + ((1 : ℝ) - 1) * r) ^ 2 := by
      have hr0 : 0 < r := hr.1
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
      have : 1 + ((1 : ℝ) - 1) * r = 1 := by ring
      rw [this]; positivity
    exact div_pos hQ hd

/-- For `n = 1` and `q ∈ (0, 1)`, there is a unique root `r* ∈ (1/2, 1)` of `g_1(r) = q`,
with `g_1(r) < q` on `(0, r*)` and `g_1(r) > q` on `(r*, 1)`. -/
theorem g_one_sign_structure {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ rstar ∈ Ioo ((1 : ℝ) / 2) 1,
      g 1 rstar = q ∧
      (∀ r ∈ Ioo (0 : ℝ) rstar, g 1 r < q) ∧
      (∀ r ∈ Ioo rstar 1, q < g 1 r) := by
  have hcont : ContinuousOn (g 1) (Icc ((1 : ℝ) / 2) 1) :=
    (continuousOn_g le_rfl).mono (fun r hr => ⟨by linarith [hr.1], hr.2⟩)
  have h0 : g 1 ((1 : ℝ) / 2) = 0 := by
    have := g_at_left (n := 1) le_rfl
    norm_num at this
    exact this
  have h1 : g 1 1 = 1 := g_at_one le_rfl
  have hqmem : q ∈ Icc (g 1 ((1 : ℝ) / 2)) (g 1 1) := by
    rw [h0, h1]; exact ⟨hq.1.le, hq.2.le⟩
  obtain ⟨rstar, hrstar_cc, hrstar_eq⟩ := intermediate_value_Icc (by norm_num) hcont hqmem
  have hrstar_lo : (1 : ℝ) / 2 < rstar := by
    rcases hrstar_cc.1.eq_or_lt with h | h
    · exfalso; rw [← h, h0] at hrstar_eq; linarith [hq.1]
    · exact h
  have hrstar_hi : rstar < 1 := by
    rcases hrstar_cc.2.eq_or_lt with h | h
    · exfalso; rw [h, h1] at hrstar_eq; linarith [hq.2]
    · exact h
  refine ⟨rstar, ⟨hrstar_lo, hrstar_hi⟩, hrstar_eq, ?_, ?_⟩
  · intro r hr
    rw [← hrstar_eq]
    exact g_one_strictMonoOn ⟨hr.1, by linarith [hr.2]⟩ ⟨by linarith, hrstar_hi.le⟩ hr.2
  · intro r hr
    rw [← hrstar_eq]
    exact g_one_strictMonoOn ⟨by linarith, hrstar_hi.le⟩ ⟨by linarith [hr.1], hr.2.le⟩ hr.1

/-- For `n ≥ 2`, `Q_n` has a unique root `r_m ∈ (1/(n+1), 1)`, positive before and negative after. -/
lemma exists_peak_Q {n : ℕ} (hn : 2 ≤ n) :
    ∃ rm ∈ Ioo (1 / ((n : ℝ) + 1)) 1,
      Q n rm = 0 ∧
      (∀ r ∈ Ioo (1 / ((n : ℝ) + 1)) rm, 0 < Q n r) ∧
      (∀ r ∈ Ioo rm 1, Q n r < 0) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := 1 / ((n : ℝ) + 1)
  have ha_lt_1 : a < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hQa : 0 < Q n a := by
    rw [Q_at_left hn1]; positivity
  have hQ1 : Q n 1 < 0 := by
    rw [Q_at_one]; nlinarith
  have hcont : ContinuousOn (Q n) (Icc a 1) := by
    unfold Q; fun_prop
  have h0mem : (0 : ℝ) ∈ Icc (Q n 1) (Q n a) := ⟨hQ1.le, hQa.le⟩
  obtain ⟨rm, hrm_cc, hrm_eq⟩ := intermediate_value_Icc' ha_lt_1.le hcont h0mem
  have hrm_lo : a < rm := by
    rcases hrm_cc.1.eq_or_lt with h | h
    · exfalso; rw [← h] at hrm_eq; linarith
    · exact h
  have hrm_hi : rm < 1 := by
    rcases hrm_cc.2.eq_or_lt with h | h
    · exfalso; rw [h] at hrm_eq; linarith
    · exact h
  -- Factor Q_n(r) - Q_n(rm) = (r - rm) * (-3*(n^2-1)*(r + rm) + (4*n - 6))
  have hlin_neg : ∀ r : ℝ, a ≤ r → -3 * ((n : ℝ) ^ 2 - 1) * (r + rm) + (4 * (n : ℝ) - 6) < 0 := by
    intro r hr
    have hsum : 2 * a < r + rm := by linarith
    have hcoef_pos : 0 < 3 * ((n : ℝ) ^ 2 - 1) := by nlinarith
    have hbound : 3 * ((n : ℝ) ^ 2 - 1) * (2 * a) = 6 * ((n : ℝ) - 1) := by
      change 3 * ((n : ℝ) ^ 2 - 1) * (2 * (1 / ((n : ℝ) + 1))) = 6 * ((n : ℝ) - 1)
      have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hnp]; ring
    nlinarith
  have hfac : ∀ r : ℝ, Q n r = (r - rm) * (-3 * ((n : ℝ) ^ 2 - 1) * (r + rm) + (4 * (n : ℝ) - 6)) := by
    intro r
    have : Q n r - Q n rm = (r - rm) * (-3 * ((n : ℝ) ^ 2 - 1) * (r + rm) + (4 * (n : ℝ) - 6)) := by
      unfold Q; ring
    linarith
  refine ⟨rm, ⟨hrm_lo, hrm_hi⟩, hrm_eq, ?_, ?_⟩
  · intro r hr
    rw [hfac r]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hr.2) (hlin_neg r hr.1.le)
  · intro r hr
    rw [hfac r]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hr.1) (hlin_neg r (by linarith [hr.1]))

/-- **Complete root existence, uniqueness, and sign structure** for ALL `n ≥ 1` and `q ∈ (0, 1)`. -/
theorem g_sign_structure {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ rstar ∈ Ioo (1 / ((n : ℝ) + 1)) 1,
      g n rstar = q ∧
      (∀ r ∈ Ioo (0 : ℝ) rstar, g n r < q) ∧
      (∀ r ∈ Ioo rstar 1, q < g n r) := by
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨rstar, hrs, heq, hlt, hgt⟩ := g_one_sign_structure hq
    refine ⟨rstar, ⟨by norm_num; exact hrs.1, hrs.2⟩, heq, hlt, hgt⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨rm, hrm, _, hQpos, hQneg⟩ := exists_peak_Q hn2
    set a : ℝ := 1 / ((n : ℝ) + 1)
    have ha0 : 0 < a := by positivity
    have hcont_l : ContinuousOn (g n) (Icc a rm) :=
      (continuousOn_g hn).mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, hrm.2]⟩)
    have hcont_r : ContinuousOn (g n) (Icc rm 1) :=
      (continuousOn_g hn).mono (fun r hr => ⟨by linarith [hr.1, hrm.1], hr.2⟩)
    have hmono : StrictMonoOn (g n) (Icc a rm) := by
      apply strictMonoOn_of_hasDerivAt_pos (convex_Icc a rm) hcont_l
      · intro r hr
        rw [interior_Icc] at hr
        exact hasDerivAt_g hn (by linarith [hr.1])
      · intro r hr
        rw [interior_Icc] at hr
        have hd : 0 < 2 * r ^ 2 * Real.sqrt r * (1 + ((n : ℝ) - 1) * r) ^ 2 := by
          have hr0 : 0 < r := by linarith [hr.1]
          have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
          have hlin : 0 < 1 + ((n : ℝ) - 1) * r := denom_pos hn hr0
          positivity
        exact div_pos (hQpos r hr) hd
    have hanti : StrictAntiOn (g n) (Icc rm 1) := by
      apply strictAntiOn_of_hasDerivAt_neg (convex_Icc rm 1) hcont_r
      · intro r hr
        rw [interior_Icc] at hr
        exact hasDerivAt_g hn (by linarith [hr.1, hrm.1])
      · intro r hr
        rw [interior_Icc] at hr
        have hd : 0 < 2 * r ^ 2 * Real.sqrt r * (1 + ((n : ℝ) - 1) * r) ^ 2 := by
          have hr0 : 0 < r := by linarith [hr.1, hrm.1]
          have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
          have hlin : 0 < 1 + ((n : ℝ) - 1) * r := denom_pos hn hr0
          positivity
        exact div_neg_of_neg_of_pos (hQneg r hr) hd
    have hga : g n a = 0 := g_at_left hn
    have hg1 : g n 1 = 1 := g_at_one hn
    have hgrm_gt1 : 1 < g n rm := by
      rw [← hg1]
      exact hanti ⟨le_rfl, hrm.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hrm.2
    have hqmem : q ∈ Icc (g n a) (g n rm) := by
      rw [hga]; exact ⟨hq.1.le, by linarith [hq.2]⟩
    obtain ⟨rstar, hrstar_cc, hrstar_eq⟩ := intermediate_value_Icc hrm.1.le hcont_l hqmem
    have hrstar_lo : a < rstar := by
      rcases hrstar_cc.1.eq_or_lt with h | h
      · exfalso; rw [← h, hga] at hrstar_eq; linarith [hq.1]
      · exact h
    have hrstar_lt_rm : rstar < rm := by
      rcases hrstar_cc.2.eq_or_lt with h | h
      · exfalso; rw [h] at hrstar_eq; linarith [hq.2]
      · exact h
    refine ⟨rstar, ⟨hrstar_lo, by linarith [hrm.2]⟩, hrstar_eq, ?_, ?_⟩
    · intro r hr
      by_cases hle : r ≤ a
      · have hnum : ((n : ℝ) + 1) * r - 1 ≤ 0 := by
          have : ((n : ℝ) + 1) * a = 1 := by
            change ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1
            have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hnp]
          nlinarith
        have hgn_le : g n r ≤ 0 := by
          unfold g
          exact div_nonpos_of_nonpos_of_nonneg hnum
            (by have hr0 : 0 < r := hr.1; have := denom_pos hn hr0; positivity)
        linarith [hq.1]
      · rw [← hrstar_eq]
        exact hmono ⟨by linarith, by linarith [hr.2]⟩ hrstar_cc hr.2
    · intro r hr
      by_cases hle : r ≤ rm
      · rw [← hrstar_eq]
        exact hmono hrstar_cc ⟨by linarith [hr.1], hle⟩ hr.1
      · have h1_lt : 1 < g n r := by
          rw [← hg1]
          exact hanti ⟨by linarith, hr.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hr.2
        linarith [hq.2]

/-- Root uniqueness in `(0, 1)`. -/
theorem g_root_unique {n : ℕ} (hn : 1 ≤ n) {q r1 r2 : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr1 : r1 ∈ Ioo (0 : ℝ) 1) (hr2 : r2 ∈ Ioo (0 : ℝ) 1)
    (h1 : g n r1 = q) (h2 : g n r2 = q) : r1 = r2 := by
  obtain ⟨rstar, _, _, hlt, hgt⟩ := g_sign_structure hn hq
  have eq_star : ∀ r ∈ Ioo (0 : ℝ) 1, g n r = q → r = rstar := by
    intro r hr heq
    rcases lt_trichotomy r rstar with h | h | h
    · exfalso; linarith [hlt r ⟨hr.1, h⟩]
    · exact h
    · exfalso; linarith [hgt r ⟨h, hr.2⟩]
  rw [eq_star r1 hr1 h1, eq_star r2 hr2 h2]

/-! ### 4. Theorem B(a): Strict Root Monotonicity `r*_{n+1}(q) < r*_n(q)` for ALL `n ≥ 1` -/

/-- **Theorem B(a) (extended to all `n ≥ 1`):** `r*_{n+1}(q) < r*_n(q)` for all `n ≥ 1` and `q ∈ (0, 1)`. -/
theorem root_strict_anti {n : ℕ} (hn : 1 ≤ n) {q rn rn1 : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hrn : rn ∈ Ioo (0 : ℝ) 1) (hrn1 : rn1 ∈ Ioo (0 : ℝ) 1)
    (heq_n : g n rn = q) (heq_n1 : g (n + 1) rn1 = q) :
    rn1 < rn := by
  have hgn1_gt : q < g (n + 1) rn := by
    rw [← heq_n]; exact g_strictMono_n hn hrn
  by_contra h
  push Not at h
  rcases h.eq_or_lt with heq | hlt'
  · rw [← heq] at heq_n1; linarith
  · obtain ⟨rs, hrs, hrs_eq, hlt_s, _⟩ := g_sign_structure (n := n + 1) (by omega) hq
    have hrs_pos : 0 < rs := lt_trans (by positivity) hrs.1
    have hrn1_eq : rn1 = rs :=
      g_root_unique (n := n + 1) (by omega) hq hrn1 ⟨hrs_pos, hrs.2⟩ heq_n1 hrs_eq
    rw [hrn1_eq] at hlt'
    linarith [hlt_s rn ⟨hrn.1, hlt'⟩]

/-- Transitive version: for all `1 ≤ m < n`, `r*_n(q) < r*_m(q)`. -/
theorem root_lt_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) {q rm rn : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hrm : rm ∈ Ioo (0 : ℝ) 1) (hrn : rn ∈ Ioo (0 : ℝ) 1)
    (heq_m : g m rm = q) (heq_n : g n rn = q) :
    rn < rm := by
  have hg_lt : ∀ k : ℕ, 1 ≤ k → ∀ r ∈ Ioo (0 : ℝ) 1, g m r < g (m + k) r := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro r hr; exact g_strictMono_n hm hr
    | succ k hk ih =>
      intro r hr
      calc g m r < g (m + k) r := ih r hr
        _ < g (m + k + 1) r := g_strictMono_n (by omega) hr
  have hn_eq : n = m + (n - m) := by omega
  have hgn_gt : q < g n rm := by
    rw [← heq_m, hn_eq]
    exact hg_lt (n - m) (by omega) rm hrm
  by_contra h
  push Not at h
  rcases h.eq_or_lt with heq | hlt'
  · rw [← heq] at heq_n; linarith
  · obtain ⟨rs, hrs, hrs_eq, hlt_s, _⟩ := g_sign_structure (n := n) (by omega) hq
    have hrs_pos : 0 < rs := lt_trans (by positivity) hrs.1
    have hrn_eq : rn = rs :=
      g_root_unique (n := n) (by omega) hq hrn ⟨hrs_pos, hrs.2⟩ heq_n hrs_eq
    rw [hrn_eq] at hlt'
    linarith [hlt_s rm ⟨hrm.1, hlt'⟩]

/-! ### 5. Theorem B(b) Strengthened: `Θ(·, q)` Strictly Increasing on ALL of `(0, r*_1(q)]` -/

lemma hasDerivAt_ThetaSq {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => ThetaSq x q)
      (q ^ 2 * hNum r q / (1 - q * Real.sqrt r) ^ 3) r := by
  have hr0 : 0 < r := hr.1
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsr_lt1 : Real.sqrt r < 1 := by
    calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hr0.le hr.2
      _ = 1 := Real.sqrt_one
  have h1mqs : 0 < 1 - q * Real.sqrt r := by nlinarith [hq.1, hq.2, hsr.le]
  have hnum : HasDerivAt (fun x : ℝ => q ^ 2 * (x * (1 - x)))
      (q ^ 2 * (1 - 2 * r)) r := by
    have h1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 * (1 - r) + r * (-1)) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_id r).const_sub (1 : ℝ))
    convert h1.const_mul (q ^ 2) using 1
    ring
  have hbase : HasDerivAt (fun x : ℝ => 1 - q * Real.sqrt x)
      (-q * (1 / (2 * Real.sqrt r))) r := by
    have h := ((Real.hasDerivAt_sqrt hr0.ne').const_mul q).const_sub 1
    convert h using 1
    ring
  have hden : HasDerivAt (fun x : ℝ => (1 - q * Real.sqrt x) ^ 2)
      (2 * (1 - q * Real.sqrt r) * (-q * (1 / (2 * Real.sqrt r)))) r := by
    have hp := hbase.mul hbase
    have heq_p : (fun x : ℝ => (1 - q * Real.sqrt x) ^ 2) =
        fun x : ℝ => (1 - q * Real.sqrt x) * (1 - q * Real.sqrt x) := by
      ext x; ring
    rw [heq_p]
    convert hp using 1
    ring
  have hden_ne : (1 - q * Real.sqrt r) ^ 2 ≠ 0 := by positivity
  have hqderiv := hnum.div hden hden_ne
  have heq_f : (fun x : ℝ => ThetaSq x q) =
      fun x : ℝ => q ^ 2 * (x * (1 - x)) / (1 - q * Real.sqrt x) ^ 2 := rfl
  have heq_d : q ^ 2 * hNum r q / (1 - q * Real.sqrt r) ^ 3 =
      (q ^ 2 * (1 - 2 * r) * (1 - q * Real.sqrt r) ^ 2 -
        q ^ 2 * (r * (1 - r)) * (2 * (1 - q * Real.sqrt r) * (-q * (1 / (2 * Real.sqrt r))))) /
      ((1 - q * Real.sqrt r) ^ 2) ^ 2 := by
    unfold hNum
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    field_simp [hsr.ne', h1mqs.ne']
    ring_nf
    rw [hsq]
    ring
  rw [heq_f, heq_d]
  exact hqderiv

/-- **Theorem B(b) (strengthened to all of `(0, r*_1(q)]`):**
For any `q ∈ (0, 1)` and monopoly root `r₁ ∈ (1/2, 1)` solving `g_1(r₁) = q`,
`Θ(·, q)` is strictly increasing on `(0, r₁]`. -/
theorem Theta_strictMonoOn_to_r1 {q r1 : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr1 : r1 ∈ Ioo (0 : ℝ) 1) (heq1 : g 1 r1 = q) :
    StrictMonoOn (fun r => Theta r q) (Ioc (0 : ℝ) r1) := by
  have hcont : ContinuousOn (fun r => ThetaSq r q) (Ioc (0 : ℝ) r1) := fun r hr =>
    (hasDerivAt_ThetaSq ⟨hr.1, lt_of_le_of_lt hr.2 hr1.2⟩ hq).continuousAt.continuousWithinAt
  have hsq_mono : StrictMonoOn (fun r => ThetaSq r q) (Ioc (0 : ℝ) r1) := by
    apply strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 r1) hcont
    · intro r hr
      rw [interior_Ioc] at hr
      exact hasDerivAt_ThetaSq ⟨hr.1, lt_trans hr.2 hr1.2⟩ hq
    · intro r hr
      rw [interior_Ioc] at hr
      have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_trans hr.2 hr1.2⟩
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
      have hsr_lt1 : Real.sqrt r < 1 := by
        calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hr.1.le hr_ioo.2
          _ = 1 := Real.sqrt_one
      have h1mqs : 0 < 1 - q * Real.sqrt r := by nlinarith [hq.1, hq.2, hsr.le]
      have hg1_lt : g 1 r < q := by
        rw [← heq1]
        exact g_one_strictMonoOn ⟨hr.1, hr_ioo.2.le⟩ ⟨hr1.1, hr1.2.le⟩ hr.2
      have hh_pos : 0 < hNum r q := by
        rw [hNum_eq_mul_sub_g_one hr.1]
        exact mul_pos (mul_pos hr.1 hsr) (sub_pos.mpr hg1_lt)
      exact div_pos (mul_pos (sq_pos_of_pos hq.1) hh_pos) (pow_pos h1mqs 3)
  intro a ha b hb hab
  have ha_ioo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, lt_of_le_of_lt ha.2 hr1.2⟩
  have hb_ioo : b ∈ Ioo (0 : ℝ) 1 := ⟨hb.1, lt_of_le_of_lt hb.2 hr1.2⟩
  have hsq_lt : (Theta a q) ^ 2 < (Theta b q) ^ 2 := by
    rw [Theta_sq_eq_ThetaSq ha_ioo, Theta_sq_eq_ThetaSq hb_ioo]
    exact hsq_mono ha hb hab
  have ha_pos : 0 < Theta a q := Theta_pos ha_ioo hq
  have hb_pos : 0 < Theta b q := Theta_pos hb_ioo hq
  nlinarith

/-! ### 6. Main Results: Strict Monotonicity of `Agg_n` and `π_n` for ALL `n ≥ 1` and `q ∈ (0, 1)` -/

/-- **Theorem B(c) (strengthened to all `n ≥ 1`):**
Aggregate equilibrium profit strictly decreases in `n` for EVERY `n ≥ 1` and EVERY `q ∈ (0, 1)`. -/
theorem agg_strict_anti {n : ℕ} (hn : 1 ≤ n) {σ Sigma0 Δ q r1 rn rn1 : ℝ}
    (hσ : 0 < σ) (hSigma0 : 0 < Sigma0) (hΔ : 0 < Δ) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr1 : r1 ∈ Ioo (0 : ℝ) 1) (hrn : rn ∈ Ioo (0 : ℝ) 1) (hrn1 : rn1 ∈ Ioo (0 : ℝ) 1)
    (heq1 : g 1 r1 = q) (heqn : g n rn = q) (heqn1 : g (n + 1) rn1 = q) :
    AggProfit σ Sigma0 Δ rn1 q < AggProfit σ Sigma0 Δ rn q := by
  have hlt_r : rn1 < rn := root_strict_anti hn hq hrn hrn1 heqn heqn1
  have hrn_le_r1 : rn ≤ r1 := by
    by_cases h1 : n = 1
    · subst h1
      exact (g_root_unique le_rfl hq hrn hr1 heqn heq1).le
    · exact (root_lt_of_lt le_rfl (by omega) hq hr1 hrn heq1 heqn).le
  have hTheta_lt : Theta rn1 q < Theta rn q :=
    Theta_strictMonoOn_to_r1 hq hr1 heq1
      ⟨hrn1.1, by linarith⟩ ⟨hrn.1, hrn_le_r1⟩ hlt_r
  unfold AggProfit
  exact mul_lt_mul_of_pos_left hTheta_lt (by positivity)

/-- **F-03 MAIN THEOREM (strict monotonicity of Law III entry profit):**
For ALL integers `n ≥ 1`, ALL `q ∈ (0, 1)`, and ALL `σ, Σ₀, Δ > 0`,
`0 < π_{n+1}(Δ) < π_n(Δ)`. -/
theorem pi_strict_anti {n : ℕ} (hn : 1 ≤ n) {σ Sigma0 Δ q r1 rn rn1 : ℝ}
    (hσ : 0 < σ) (hSigma0 : 0 < Sigma0) (hΔ : 0 < Δ) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr1 : r1 ∈ Ioo (0 : ℝ) 1) (hrn : rn ∈ Ioo (0 : ℝ) 1) (hrn1 : rn1 ∈ Ioo (0 : ℝ) 1)
    (heq1 : g 1 r1 = q) (heqn : g n rn = q) (heqn1 : g (n + 1) rn1 = q) :
    0 < PiProfit σ Sigma0 Δ rn1 q (n + 1) ∧
    PiProfit σ Sigma0 Δ rn1 q (n + 1) < PiProfit σ Sigma0 Δ rn q n := by
  have hagg_lt : AggProfit σ Sigma0 Δ rn1 q < AggProfit σ Sigma0 Δ rn q :=
    agg_strict_anti hn hσ hSigma0 hΔ hq hr1 hrn hrn1 heq1 heqn heqn1
  have hagg_n1_pos : 0 < AggProfit σ Sigma0 Δ rn1 q := by
    unfold AggProfit
    exact mul_pos (by positivity) (Theta_pos hrn1 hq)
  have hagg_n_pos : 0 < AggProfit σ Sigma0 Δ rn q := lt_trans hagg_n1_pos hagg_lt
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1p : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_lt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  unfold PiProfit
  refine ⟨div_pos hagg_n1_pos hn1p, ?_⟩
  calc AggProfit σ Sigma0 Δ rn1 q / ((n + 1 : ℕ) : ℝ)
      < AggProfit σ Sigma0 Δ rn q / ((n + 1 : ℕ) : ℝ) := div_lt_div_of_pos_right hagg_lt hn1p
    _ < AggProfit σ Sigma0 Δ rn q / (n : ℝ) := div_lt_div_of_pos_left hagg_n_pos hnp hn_lt

/-! ### 7. Theorem B(d): Uniform Oligopoly Ceiling via `r̄₂` -/

/-- Existence and uniqueness of `r̄₂ ∈ (1/3, 1)` solving `g_2(r̄₂) = 1`. -/
theorem existsUnique_rbar2 :
    ∃! rbar : ℝ, rbar ∈ Ioo ((1 : ℝ) / 3) 1 ∧ g 2 rbar = 1 := by
  obtain ⟨rm, hrm, _, hQpos, hQneg⟩ := exists_peak_Q (n := 2) le_rfl
  have hcont_l : ContinuousOn (g 2) (Icc ((1 : ℝ) / 3) rm) :=
    (continuousOn_g (by omega)).mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, hrm.2]⟩)
  have hcont_r : ContinuousOn (g 2) (Icc rm 1) :=
    (continuousOn_g (by omega)).mono (fun r hr => ⟨by linarith [hr.1, hrm.1], hr.2⟩)
  have hrm_lo : (1 : ℝ) / 3 < rm := by norm_num at hrm; exact hrm.1
  have hmono : StrictMonoOn (g 2) (Icc ((1 : ℝ) / 3) rm) := by
    apply strictMonoOn_of_hasDerivAt_pos (convex_Icc _ _) hcont_l
    · intro r hr; rw [interior_Icc] at hr
      exact hasDerivAt_g (by omega) (by linarith [hr.1])
    · intro r hr; rw [interior_Icc] at hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hd : 0 < 2 * r ^ 2 * Real.sqrt r * (1 + ((2 : ℝ) - 1) * r) ^ 2 := by
        have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
        positivity
      exact div_pos (hQpos r (by norm_num; exact hr)) hd
  have hanti : StrictAntiOn (g 2) (Icc rm 1) := by
    apply strictAntiOn_of_hasDerivAt_neg (convex_Icc _ _) hcont_r
    · intro r hr; rw [interior_Icc] at hr
      exact hasDerivAt_g (by omega) (by linarith [hr.1, hrm_lo])
    · intro r hr; rw [interior_Icc] at hr
      have hr0 : 0 < r := by linarith [hr.1, hrm_lo]
      have hd : 0 < 2 * r ^ 2 * Real.sqrt r * (1 + ((2 : ℝ) - 1) * r) ^ 2 := by
        have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
        positivity
      exact div_neg_of_neg_of_pos (hQneg r hr) hd
  have hg_left : g 2 ((1 : ℝ) / 3) = 0 := by
    have := g_at_left (n := 2) (by omega)
    norm_num at this
    exact this
  have hg_one : g 2 1 = 1 := g_at_one (by omega)
  have hgrm_gt1 : 1 < g 2 rm := by
    rw [← hg_one]; exact hanti ⟨le_rfl, hrm.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hrm.2
  have h1mem : (1 : ℝ) ∈ Icc (g 2 ((1 : ℝ) / 3)) (g 2 rm) := by
    rw [hg_left]; exact ⟨by norm_num, hgrm_gt1.le⟩
  obtain ⟨rbar, hrbar_cc, hrbar_eq⟩ := intermediate_value_Icc hrm_lo.le hcont_l h1mem
  have hrbar_lo : (1 : ℝ) / 3 < rbar := by
    rcases hrbar_cc.1.eq_or_lt with h | h
    · exfalso; rw [← h, hg_left] at hrbar_eq; norm_num at hrbar_eq
    · exact h
  have hrbar_lt_rm : rbar < rm := by
    rcases hrbar_cc.2.eq_or_lt with h | h
    · exfalso; rw [h] at hrbar_eq; linarith
    · exact h
  refine ⟨rbar, ⟨⟨hrbar_lo, by linarith [hrm.2]⟩, hrbar_eq⟩, ?_⟩
  intro y ⟨hy, hyeq⟩
  by_cases hle : y ≤ rm
  · rcases lt_trichotomy y rbar with hlt | heq | hgt
    · exfalso; linarith [hmono ⟨hy.1.le, hle⟩ hrbar_cc hlt]
    · exact heq
    · exfalso; linarith [hmono hrbar_cc ⟨hy.1.le, hle⟩ hgt]
  · exfalso
    have : 1 < g 2 y := by
      rw [← hg_one]; exact hanti ⟨by linarith, hy.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hy.2
    linarith

lemma r2_lt_rbar2 {q r2 rbar : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr2 : r2 ∈ Ioo (0 : ℝ) 1) (hrbar : rbar ∈ Ioo ((1 : ℝ) / 3) 1)
    (heq2 : g 2 r2 = q) (heq_bar : g 2 rbar = 1) :
    r2 < rbar := by
  obtain ⟨rm, hrm, _, hQpos, hQneg⟩ := exists_peak_Q (n := 2) le_rfl
  have hrm_lo : (1 : ℝ) / 3 < rm := by norm_num at hrm; exact hrm.1
  have hcont_l : ContinuousOn (g 2) (Icc ((1 : ℝ) / 3) rm) :=
    (continuousOn_g (by omega)).mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, hrm.2]⟩)
  have hcont_r : ContinuousOn (g 2) (Icc rm 1) :=
    (continuousOn_g (by omega)).mono (fun r hr => ⟨by linarith [hr.1, hrm.1], hr.2⟩)
  have hmono : StrictMonoOn (g 2) (Icc ((1 : ℝ) / 3) rm) := by
    apply strictMonoOn_of_hasDerivAt_pos (convex_Icc _ _) hcont_l
    · intro r hr; rw [interior_Icc] at hr
      exact hasDerivAt_g (by omega) (by linarith [hr.1])
    · intro r hr; rw [interior_Icc] at hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hd : 0 < 2 * r ^ 2 * Real.sqrt r * (1 + ((2 : ℝ) - 1) * r) ^ 2 := by
        have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0; positivity
      exact div_pos (hQpos r (by norm_num; exact hr)) hd
  have hanti : StrictAntiOn (g 2) (Icc rm 1) := by
    apply strictAntiOn_of_hasDerivAt_neg (convex_Icc _ _) hcont_r
    · intro r hr; rw [interior_Icc] at hr
      exact hasDerivAt_g (by omega) (by linarith [hr.1, hrm_lo])
    · intro r hr; rw [interior_Icc] at hr
      have hr0 : 0 < r := by linarith [hr.1, hrm_lo]
      have hd : 0 < 2 * r ^ 2 * Real.sqrt r * (1 + ((2 : ℝ) - 1) * r) ^ 2 := by
        have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0; positivity
      exact div_neg_of_neg_of_pos (hQneg r hr) hd
  have hg_one : g 2 1 = 1 := g_at_one (by omega)
  have hrbar_lt_rm : rbar < rm := by
    by_contra h; push Not at h
    have : 1 < g 2 rbar := by
      rw [← hg_one]; exact hanti ⟨h, hrbar.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hrbar.2
    linarith
  have hr2_gt_third : (1 : ℝ) / 3 < r2 := by
    obtain ⟨rs, hrs, hrs_eq, _, _⟩ := g_sign_structure (n := 2) (by omega) hq
    have hrs_pos : 0 < rs := lt_trans (by positivity) hrs.1
    have := g_root_unique (n := 2) (by omega) hq hr2 ⟨hrs_pos, hrs.2⟩ heq2 hrs_eq
    rw [this]; norm_num at hrs; exact hrs.1
  have hr2_lt_rm : r2 < rm := by
    by_contra h; push Not at h
    have : 1 < g 2 r2 := by
      rw [← hg_one]; exact hanti ⟨h, hr2.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hr2.2
    linarith [hq.2]
  by_contra h; push Not at h
  have : g 2 rbar ≤ g 2 r2 :=
    hmono.monotoneOn ⟨hrbar.1.le, hrbar_lt_rm.le⟩ ⟨hr2_gt_third.le, hr2_lt_rm.le⟩ h
  linarith [hq.2]

lemma Theta_lt_at_q_one {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    Theta r q < Theta r 1 := by
  unfold Theta
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
  have hsr_lt1 : Real.sqrt r < 1 := by
    calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hr.1.le hr.2
      _ = 1 := Real.sqrt_one
  have hnum_pos : 0 < Real.sqrt (r * (1 - r)) :=
    Real.sqrt_pos.mpr (mul_pos hr.1 (sub_pos.mpr hr.2))
  have hden_q : 0 < 1 - q * Real.sqrt r := by nlinarith [hq.1, hq.2, hsr_pos]
  have hden_1 : 0 < 1 - 1 * Real.sqrt r := by linarith
  have hnum_lt : q * Real.sqrt (r * (1 - r)) < 1 * Real.sqrt (r * (1 - r)) :=
    mul_lt_mul_of_pos_right hq.2 hnum_pos
  have hden_lt : 1 - 1 * Real.sqrt r < 1 - q * Real.sqrt r := by nlinarith [hq.2, hsr_pos]
  calc q * Real.sqrt (r * (1 - r)) / (1 - q * Real.sqrt r)
      < 1 * Real.sqrt (r * (1 - r)) / (1 - q * Real.sqrt r) :=
        div_lt_div_of_pos_right hnum_lt hden_q
    _ < 1 * Real.sqrt (r * (1 - r)) / (1 - 1 * Real.sqrt r) :=
        div_lt_div_of_pos_left (by linarith) hden_1 hden_lt

lemma Theta_one_strictMonoOn : StrictMonoOn (fun r => Theta r 1) (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  unfold Theta
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha.1
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb.1
  have hsa1 : Real.sqrt a < 1 := by
    calc Real.sqrt a < Real.sqrt 1 := Real.sqrt_lt_sqrt ha.1.le ha.2
      _ = 1 := Real.sqrt_one
  have hsb1 : Real.sqrt b < 1 := by
    calc Real.sqrt b < Real.sqrt 1 := Real.sqrt_lt_sqrt hb.1.le hb.2
      _ = 1 := Real.sqrt_one
  have hsr_lt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.1.le hab
  -- Rewrite √(r*(1-r)) / (1 - √r) = √r * √((1 + √r) / (1 - √r))
  have hrw : ∀ r ∈ Ioo (0 : ℝ) 1,
      1 * Real.sqrt (r * (1 - r)) / (1 - 1 * Real.sqrt r) =
        Real.sqrt r * Real.sqrt ((1 + Real.sqrt r) / (1 - Real.sqrt r)) := by
    intro r hr
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr.1
    have hsr1 : Real.sqrt r < 1 := by
      calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hr.1.le hr.2
        _ = 1 := Real.sqrt_one
    have h1mr : 1 - r = (1 - Real.sqrt r) * (1 + Real.sqrt r) := by
      nlinarith [Real.sq_sqrt hr.1.le]
    have h1ms : 0 < 1 - Real.sqrt r := sub_pos.mpr hsr1
    have h1ps : 0 < 1 + Real.sqrt r := by linarith
    rw [one_mul, one_mul, h1mr, Real.sqrt_mul hr.1.le,
        Real.sqrt_mul h1ms.le, Real.sqrt_div h1ps.le]
    have hsq : Real.sqrt (1 - Real.sqrt r) ^ 2 = 1 - Real.sqrt r := Real.sq_sqrt h1ms.le
    field_simp [Real.sqrt_ne_zero'.mpr h1ms]
    nlinarith [hsq]
  dsimp only
  rw [hrw a ha, hrw b hb]
  have hfrac_lt : (1 + Real.sqrt a) / (1 - Real.sqrt a) < (1 + Real.sqrt b) / (1 - Real.sqrt b) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hsa1) (sub_pos.mpr hsb1)]
    nlinarith
  have hsqrt_frac_lt : Real.sqrt ((1 + Real.sqrt a) / (1 - Real.sqrt a)) <
      Real.sqrt ((1 + Real.sqrt b) / (1 - Real.sqrt b)) :=
    Real.sqrt_lt_sqrt (div_nonneg (by linarith) (sub_pos.mpr hsa1).le) hfrac_lt
  exact mul_lt_mul'' hsr_lt hsqrt_frac_lt hsa.le (Real.sqrt_nonneg _)

/-- **Theorem B(d) (uniform oligopoly ceiling):**
For all `n ≥ 2` and all `q ∈ (0, 1)`,
`Agg_n < σ * √(Σ₀ * Δ) * Θ(r̄₂, 1)` and `π_n < (σ * √(Σ₀ * Δ) / 2) * Θ(r̄₂, 1)`. -/
theorem oligopoly_ceiling {n : ℕ} (hn : 2 ≤ n) {σ Sigma0 Δ q r2 rn rbar : ℝ}
    (hσ : 0 < σ) (hSigma0 : 0 < Sigma0) (hΔ : 0 < Δ) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr2 : r2 ∈ Ioo (0 : ℝ) 1) (hrn : rn ∈ Ioo (0 : ℝ) 1)
    (hrbar : rbar ∈ Ioo ((1 : ℝ) / 3) 1)
    (heq2 : g 2 r2 = q) (heqn : g n rn = q) (heq_bar : g 2 rbar = 1) :
    AggProfit σ Sigma0 Δ rn q < σ * Real.sqrt (Sigma0 * Δ) * Theta rbar 1 ∧
    PiProfit σ Sigma0 Δ rn q n < (σ * Real.sqrt (Sigma0 * Δ) / 2) * Theta rbar 1 := by
  have hrbar_ioo : rbar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hrbar.1], hrbar.2⟩
  have hTheta_n_le_2 : Theta rn q ≤ Theta r2 q := by
    by_cases h2 : n = 2
    · subst h2
      rw [g_root_unique (n := 2) (by omega) hq hrn hr2 heqn heq2]
    · have hrn_lt_r2 : rn < r2 :=
        root_lt_of_lt (m := 2) (n := n) (by omega) (by omega) hq hr2 hrn heq2 heqn
      obtain ⟨r1, hr1, heq1, _, _⟩ := g_sign_structure (n := 1) le_rfl hq
      have hr1_ioo : r1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr1.1], hr1.2⟩
      have hr2_lt_r1 : r2 < r1 :=
        root_lt_of_lt (m := 1) (n := 2) le_rfl (by omega) hq hr1_ioo hr2 heq1 heq2
      exact (Theta_strictMonoOn_to_r1 hq hr1_ioo heq1
        ⟨hrn.1, by linarith⟩ ⟨hr2.1, hr2_lt_r1.le⟩ hrn_lt_r2).le
  have hr2_lt_bar : r2 < rbar := r2_lt_rbar2 hq hr2 hrbar heq2 heq_bar
  have hTheta_2_lt_C2 : Theta r2 q < Theta rbar 1 :=
    lt_trans (Theta_lt_at_q_one hr2 hq) (Theta_one_strictMonoOn hr2 hrbar_ioo hr2_lt_bar)
  have hTheta_lt_C2 : Theta rn q < Theta rbar 1 := lt_of_le_of_lt hTheta_n_le_2 hTheta_2_lt_C2
  have hscale : 0 < σ * Real.sqrt (Sigma0 * Δ) := by positivity
  have hagg : AggProfit σ Sigma0 Δ rn q < σ * Real.sqrt (Sigma0 * Δ) * Theta rbar 1 := by
    unfold AggProfit
    exact mul_lt_mul_of_pos_left hTheta_lt_C2 hscale
  have hpi : PiProfit σ Sigma0 Δ rn q n < (σ * Real.sqrt (Sigma0 * Δ) / 2) * Theta rbar 1 := by
    unfold PiProfit
    have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hagg_pos : 0 < AggProfit σ Sigma0 Δ rn q := by
      unfold AggProfit; exact mul_pos hscale (Theta_pos hrn hq)
    calc AggProfit σ Sigma0 Δ rn q / (n : ℝ)
        ≤ AggProfit σ Sigma0 Δ rn q / 2 := div_le_div_of_nonneg_left hagg_pos.le (by norm_num) h2_le_n
      _ < (σ * Real.sqrt (Sigma0 * Δ) * Theta rbar 1) / 2 := div_lt_div_of_pos_right hagg (by norm_num)
      _ = (σ * Real.sqrt (Sigma0 * Δ) / 2) * Theta rbar 1 := by ring
  exact ⟨hagg, hpi⟩

/-! ### 8. Bundled Headline Theorem -/

/-- **Bundled Headline Theorem (F-03 / Law III Theorem B(a)–(d), all `n ≥ 1`):**
1. For every `n ≥ 1` and `q ∈ (0, 1)`, `g_n(r) = q` has a unique root `r*_n(q) ∈ (1/(n+1), 1)`.
2. `r*_{n+1}(q) < r*_n(q)` strictly for every `n ≥ 1`.
3. `Θ(·, q)` is strictly increasing on ALL of `(0, r*_1(q)]`.
4. `Agg_{n+1}(q) < Agg_n(q)` and `0 < π_{n+1}(q) < π_n(q)` strictly for ALL `n ≥ 1`, `q ∈ (0, 1)`.
5. For every `n ≥ 2` and `q ∈ (0, 1)`, `Agg_n(q) < σ * √(Σ₀ * Δ) * Θ(r̄₂, 1)` and
   `π_n(q) < (σ * √(Σ₀ * Δ) / 2) * Θ(r̄₂, 1)`, where `r̄₂ ∈ (1/3, 1)` is the unique root of `g_2(r) = 1`. -/
theorem lawIII_strict_monotonicity_headline :
    (∀ n : ℕ, 1 ≤ n → ∀ q : ℝ, q ∈ Ioo (0 : ℝ) 1 →
      ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ g n r = q) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ σ Sigma0 Δ q r1 rn rn1 : ℝ,
      0 < σ → 0 < Sigma0 → 0 < Δ → q ∈ Ioo (0 : ℝ) 1 →
      r1 ∈ Ioo (0 : ℝ) 1 → rn ∈ Ioo (0 : ℝ) 1 → rn1 ∈ Ioo (0 : ℝ) 1 →
      g 1 r1 = q → g n rn = q → g (n + 1) rn1 = q →
      rn1 < rn ∧
      AggProfit σ Sigma0 Δ rn1 q < AggProfit σ Sigma0 Δ rn q ∧
      0 < PiProfit σ Sigma0 Δ rn1 q (n + 1) ∧
      PiProfit σ Sigma0 Δ rn1 q (n + 1) < PiProfit σ Sigma0 Δ rn q n) ∧
    (∃! rbar : ℝ, rbar ∈ Ioo ((1 : ℝ) / 3) 1 ∧ g 2 rbar = 1) := by
  refine ⟨?_, ?_, existsUnique_rbar2⟩
  · intro n hn q hq
    obtain ⟨rstar, hrs, hrs_eq, _, _⟩ := g_sign_structure hn hq
    have hrs_pos : 0 < rstar := lt_trans (by positivity) hrs.1
    have hrs_ioo : rstar ∈ Ioo (0 : ℝ) 1 := ⟨hrs_pos, hrs.2⟩
    refine ⟨rstar, ⟨hrs_ioo, hrs_eq⟩, ?_⟩
    intro y ⟨hy, hyeq⟩
    exact g_root_unique hn hq hy hrs_ioo hyeq hrs_eq
  · intro n hn σ Sigma0 Δ q r1 rn rn1 hσ hSigma0 hΔ hq hr1 hrn hrn1 heq1 heqn heqn1
    have hlt := root_strict_anti hn hq hrn hrn1 heqn heqn1
    have hagg := agg_strict_anti hn hσ hSigma0 hΔ hq hr1 hrn hrn1 heq1 heqn heqn1
    have hpi := pi_strict_anti hn hσ hSigma0 hΔ hq hr1 hrn hrn1 heq1 heqn heqn1
    exact ⟨hlt, hagg, hpi.1, hpi.2⟩

#print axioms lawIII_strict_monotonicity_headline
#print axioms pi_strict_anti
#print axioms agg_strict_anti
#print axioms oligopoly_ceiling

end LawIIIMonotonicity
