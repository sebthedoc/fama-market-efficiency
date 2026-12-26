import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disproof: Single-Sample Bilateral Trade with a Broker Has No Constant Profit Approximation

Paper: MohammadTaghi Hajiaghayi, Gary Peng, Suho Shin,
"Single-Sample Bilateral Trade with a Broker", arXiv:2603.03016v1 (3 Mar 2026; WWW 2026),
Section 5 ("Concluding Remarks"), p. 19.

Question (verbatim):
  "First, it remains open whether our mechanism achieves a constant approximation to the
   optimal profit for general problem instances."

Answer: NO. Even for symmetric (F = G), bounded, absolutely continuous (atomless)
distributions supported on [0, ∞) (which also satisfy stochastic dominance G(x) ≥ F(x)),
the single-sample posted-price broker mechanism achieves an arbitrarily small fraction of
the optimal profit Pro*.

Counterexample family (ε ∈ (0, 1/2), δ = ε²):
  F_ε = G_ε = (1 - ε) * Unif[0, δ] + ε * Unif[1, 1 + δ].

We prove:
1. All CDF validity properties of `F_bump ε` (continuity, nonnegativity, bounded by 1,
   monotonicity, boundary values `F_bump ε 0 = 0` and `F_bump ε (1 + ε²) = 1`).
2. `Pro (F G : ℝ → ℝ) (p q : ℝ)` and the piecewise-constant density `f_bump ε` with
   `∫ x in 0..(1 + ε²), f_bump ε x = 1`.
3. Actual double-`intervalIntegral` expected profit bounds for BOTH:
   - the asymmetric mechanism `mechProfitAsym ε ≤ directUB ε ≤ 2 * ε²`, and
   - the footnote-7 symmetric mechanism `mechProfitSym ε ≤ 4 * ε²` (posting `max(p, q)` to the
     buyer and `min(p, q)` to the seller).
4. Posted-price profit lower bound `Pro (F_bump ε) (F_bump ε) 1 (ε²) = ε * (1 - ε) * (1 - ε²) ≥ (3/8) * ε`
   (and since posted-price mechanisms are DSIC and ex-post IR, `Pro* ≥ Pro(1, ε²)`).
5. Headline theorems `no_constant_approx_mechAsym` and `no_constant_approx_mechSym`:
   for every `c > 0`, there exists `ε ∈ (0, 1/2)` with mechanism profit `< c * Pro(1, ε²)`.
6. Exact Lemma 4.1 integral bound `(1/4) * ∫ x in 0..(1 + ε²), (F_bump ε x)² * (1 - F_bump ε x)² ≤ (9/32) * ε²`
   and headline theorem `no_constant_approx_lemma41`.
7. Discrete two-point corollary `no_constant_approx_discrete`.
-/

noncomputable section

namespace HajiaghayiBrokerCounterexample

open MeasureTheory intervalIntegral

/-- Piecewise-linear CDF of the symmetric 2-bump distribution
    `F_ε = (1 - ε) * Unif[0, ε²] + ε * Unif[1, 1 + ε²]`. -/
def F_bump (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ ε ^ 2 then (1 - ε) * x / ε ^ 2
  else if x ≤ 1 then 1 - ε
  else if x ≤ 1 + ε ^ 2 then (1 - ε) + ε * (x - 1) / ε ^ 2
  else 1

lemma F_bump_zero (ε : ℝ) : F_bump ε 0 = 0 := by
  simp [F_bump]

lemma F_bump_delta {ε : ℝ} (hε : 0 < ε) : F_bump ε (ε ^ 2) = 1 - ε := by
  have hd : 0 < ε ^ 2 := by positivity
  unfold F_bump
  have h1 : ¬ (ε ^ 2 ≤ 0) := not_le.mpr hd
  simp only [h1, ite_false, le_refl, ite_true]
  field_simp

lemma F_bump_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : F_bump ε 1 = 1 - ε := by
  have hd : ε ^ 2 < 1 := by nlinarith
  unfold F_bump
  have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  have h2 : ¬ ((1 : ℝ) ≤ ε ^ 2) := not_le.mpr hd
  simp [h1, h2]

lemma F_bump_end {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : F_bump ε (1 + ε ^ 2) = 1 := by
  have hd : 0 < ε ^ 2 := by positivity
  unfold F_bump
  have h1 : ¬ (1 + ε ^ 2 ≤ 0) := by linarith
  have h2 : ¬ (1 + ε ^ 2 ≤ ε ^ 2) := by linarith
  have h3 : ¬ (1 + ε ^ 2 ≤ 1) := by linarith
  simp only [h1, h2, h3, ite_false, le_refl, ite_true]
  field_simp
  ring

lemma F_bump_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (x : ℝ) :
    0 ≤ F_bump ε x := by
  have hd : 0 < ε ^ 2 := by positivity
  have h1e : 0 ≤ 1 - ε := by linarith
  unfold F_bump
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hx : 0 < x := lt_of_not_ge h1
    exact div_nonneg (mul_nonneg h1e hx.le) hd.le
  · linarith
  · have hx : 1 < x := lt_of_not_ge h3
    have hfrac : 0 ≤ ε * (x - 1) / ε ^ 2 := div_nonneg (by nlinarith) hd.le
    linarith
  · norm_num

lemma F_bump_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (x : ℝ) :
    F_bump ε x ≤ 1 := by
  have hd : 0 < ε ^ 2 := by positivity
  unfold F_bump
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hdiv : x / ε ^ 2 ≤ 1 := (div_le_one hd).mpr h2
    have hmul : (1 - ε) * (x / ε ^ 2) ≤ (1 - ε) * 1 :=
      mul_le_mul_of_nonneg_left hdiv (by linarith)
    calc (1 - ε) * x / ε ^ 2 = (1 - ε) * (x / ε ^ 2) := by ring
      _ ≤ 1 - ε := by linarith
      _ ≤ 1 := by linarith
  · linarith
  · have hsub : x - 1 ≤ ε ^ 2 := by linarith
    have hdiv : (x - 1) / ε ^ 2 ≤ 1 := (div_le_one hd).mpr hsub
    have hmul : ε * ((x - 1) / ε ^ 2) ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left hdiv hε0.le
    calc (1 - ε) + ε * (x - 1) / ε ^ 2 = (1 - ε) + ε * ((x - 1) / ε ^ 2) := by ring
      _ ≤ (1 - ε) + ε := by linarith
      _ = 1 := by ring
  · norm_num

lemma F_bump_mono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Monotone (F_bump ε) := by
  have hd : 0 < ε ^ 2 := by positivity
  have hd1 : ε ^ 2 < 1 := by nlinarith
  intro x y hxy
  have h1e : 0 ≤ 1 - ε := by linarith
  have h_le_mid : ∀ z : ℝ, z ≤ ε ^ 2 → (1 - ε) * z / ε ^ 2 ≤ 1 - ε := fun z hz => by
    rw [div_le_iff₀ hd]; nlinarith
  have h_mid_le : ∀ z : ℝ, 1 < z → 1 - ε ≤ 1 - ε + ε * (z - 1) / ε ^ 2 := fun z hz => by
    have : 0 ≤ ε * (z - 1) / ε ^ 2 := div_nonneg (by nlinarith) hd.le
    linarith
  have h_tail_le : ∀ z : ℝ, z ≤ 1 + ε ^ 2 → 1 - ε + ε * (z - 1) / ε ^ 2 ≤ 1 := fun z hz => by
    have : ε * (z - 1) / ε ^ 2 ≤ ε := by rw [div_le_iff₀ hd]; nlinarith
    linarith
  have h_x_nonneg : ∀ z : ℝ, 0 < z → 0 ≤ (1 - ε) * z / ε ^ 2 := fun z hz =>
    div_nonneg (mul_nonneg h1e hz.le) hd.le
  unfold F_bump
  split_ifs with hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4
  all_goals
    first
    | exact le_rfl
    | linarith
    | (exfalso; linarith)
    | (have := h_x_nonneg y (by linarith); linarith)
    | (have := h_mid_le y (by linarith); linarith)
    | (have := h_le_mid x (by linarith); linarith)
    | (have := h_le_mid x (by linarith); have := h_mid_le y (by linarith); linarith)
    | (have := h_tail_le x (by linarith); linarith)
    | (exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy h1e) hd.le)
    | (have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show x - 1 ≤ y - 1 by linarith) hε0.le) hd.le; linarith)

lemma F_bump_on_middle {ε x : ℝ} (hε0 : 0 < ε)
    (hx1 : ε ^ 2 < x) (hx2 : x ≤ 1) :
    F_bump ε x = 1 - ε := by
  have hd : 0 < ε ^ 2 := by positivity
  unfold F_bump
  have h1 : ¬ (x ≤ 0) := by linarith
  have h2 : ¬ (x ≤ ε ^ 2) := not_le.mpr hx1
  simp [h1, h2, hx2]

lemma F_bump_continuous {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Continuous (F_bump ε) := by
  have hd : ε ^ 2 ≠ 0 := by positivity
  unfold F_bump
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
        intro x hx; rw [hx]; field_simp; ring
      · intro x hx
        rw [hx]; simp [show (1 : ℝ) ≤ 1 + ε ^ 2 by nlinarith]
    · intro x hx
      rw [hx]
      have hd1 : ε ^ 2 ≤ 1 := by nlinarith
      simp only [hd1, ite_true]
      field_simp
  · intro x hx
    rw [hx]
    simp [show (0 : ℝ) ≤ ε ^ 2 by positivity]

/-! ## Posted-price profit, density `f_bump`, and actual double-integral mechanism profits -/

/-- Profit of deterministic posted prices `(p, q)` facing buyer value CDF `F` and seller cost CDF `G`.
    Trade occurs iff `v ≥ p` and `c ≤ q` (with `q ≤ p`), earning broker profit `p - q`. -/
def Pro (F G : ℝ → ℝ) (p q : ℝ) : ℝ :=
  if q ≤ p then (p - q) * (1 - F p) * G q else 0

/-- Piecewise-constant probability density function of `F_bump ε` on half-open intervals
    `(0, ε²]` and `(1, 1 + ε²]` (matching `Set.Ioc` everywhere with no boundary exceptions). -/
def f_bump (ε x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ ε ^ 2 then (1 - ε) / ε ^ 2
  else if 1 < x ∧ x ≤ 1 + ε ^ 2 then ε / ε ^ 2
  else 0

lemma f_bump_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (x : ℝ) :
    0 ≤ f_bump ε x := by
  unfold f_bump
  split_ifs
  · exact div_nonneg (by linarith) (sq_nonneg ε)
  · exact div_nonneg hε0.le (sq_nonneg ε)
  · norm_num

lemma f_bump_on_first {ε x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ ε ^ 2) :
    f_bump ε x = (1 - ε) / ε ^ 2 := by
  unfold f_bump
  exact ite_eq_left ⟨hx0, hx1⟩

lemma f_bump_on_middle {ε x : ℝ} (hx1 : ε ^ 2 < x) (hx2 : x ≤ 1) :
    f_bump ε x = 0 := by
  unfold f_bump
  have h1 : ¬ (0 < x ∧ x ≤ ε ^ 2) := fun h => by linarith
  have h2 : ¬ (1 < x ∧ x ≤ 1 + ε ^ 2) := fun h => by linarith
  simp [h1, h2]

lemma f_bump_on_second {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx1 : 1 < x) (hx2 : x ≤ 1 + ε ^ 2) :
    f_bump ε x = ε / ε ^ 2 := by
  unfold f_bump
  have hd : ε ^ 2 < 1 := by nlinarith
  have h1 : ¬ (0 < x ∧ x ≤ ε ^ 2) := fun h => by linarith
  simp [h1, hx1, hx2]

/-- Total mass of `f_bump ε` over its support `[0, 1 + ε²]` is `1`. -/
lemma f_bump_integral_eq_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∫ x in (0 : ℝ)..(1 + ε ^ 2), f_bump ε x = 1 := by
  have hd : 0 < ε ^ 2 := by positivity
  have hd1 : ε ^ 2 < 1 := by nlinarith
  have hi1 : IntervalIntegrable (f_bump ε) volume 0 (ε ^ 2) :=
    intervalIntegrable_const.congr (fun x hx => by
      rw [Set.uIoc_of_le hd.le] at hx
      exact (f_bump_on_first hx.1 hx.2).symm)
  have hi2 : IntervalIntegrable (f_bump ε) volume (ε ^ 2) 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr (fun x hx => by
      rw [Set.uIoc_of_le hd1.le] at hx
      exact (f_bump_on_middle hx.1 hx.2).symm)
  have hi3 : IntervalIntegrable (f_bump ε) volume 1 (1 + ε ^ 2) :=
    intervalIntegrable_const.congr (fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact (f_bump_on_second hε0 hε1 hx.1 hx.2).symm)
  have h1 : ∫ x in (0 : ℝ)..(ε ^ 2), f_bump ε x = 1 - ε := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 - ε) / ε ^ 2)
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Set.uIoc_of_le hd.le] at hx
        exact f_bump_on_first hx.1 hx.2))]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have h2 : ∫ x in (ε ^ 2)..(1 : ℝ), f_bump ε x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Set.uIoc_of_le hd1.le] at hx
        exact f_bump_on_middle hx.1 hx.2))]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
  have h3 : ∫ x in (1 : ℝ)..(1 + ε ^ 2), f_bump ε x = ε := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => ε / ε ^ 2)
      (Filter.Eventually.of_forall (fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact f_bump_on_second hε0 hε1 hx.1 hx.2))]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2, h3]
  ring

/-- Expected profit of the asymmetric single-sample broker mechanism (draw `p ~ F_ε, q ~ F_ε`,
    post `p` to buyer and `q` to seller). -/
def mechProfitAsym (ε : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..(1 + ε ^ 2), ∫ q in (0 : ℝ)..(1 + ε ^ 2),
    Pro (F_bump ε) (F_bump ε) p q * f_bump ε p * f_bump ε q

/-- Expected profit of the footnote-7 symmetric single-sample broker mechanism (since `F = G`,
    draw `p, q ~ F_ε`, post `max(p, q)` to buyer and `min(p, q)` to seller). -/
def mechProfitSym (ε : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..(1 + ε ^ 2), ∫ q in (0 : ℝ)..(1 + ε ^ 2),
    Pro (F_bump ε) (F_bump ε) (max p q) (min p q) * f_bump ε p * f_bump ε q

lemma Pro_nonneg {ε p q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    0 ≤ Pro (F_bump ε) (F_bump ε) p q := by
  unfold Pro
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (by linarith) (by linarith [F_bump_le_one hε0 hε1 p]))
      (F_bump_nonneg hε0 hε1 q)
  · norm_num

lemma Pro_le_of_le {ε p q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {B : ℝ} (hB : 0 ≤ B)
    (hpq : p - q ≤ B) :
    Pro (F_bump ε) (F_bump ε) p q ≤ B := by
  unfold Pro
  split_ifs with h
  · have h1 : 0 ≤ p - q := by linarith
    have h2 : 0 ≤ 1 - F_bump ε p := by linarith [F_bump_le_one hε0 hε1 p]
    have h3 : 1 - F_bump ε p ≤ 1 := by linarith [F_bump_nonneg hε0 hε1 p]
    have h4 : 0 ≤ F_bump ε q := F_bump_nonneg hε0 hε1 q
    have h5 : F_bump ε q ≤ 1 := F_bump_le_one hε0 hε1 q
    have h23 : (1 - F_bump ε p) * F_bump ε q ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left h23 h1
    linarith
  · exact hB

/-- Helper: bound an `intervalIntegral` over `[0, 1 + ε²]` using the piecewise-constant upper bound
    `C1` on `(0, ε²]`, `0` on `(ε², 1]`, and `C3` on `(1, 1 + ε²]`. -/
lemma three_piece_integral_le {f : ℝ → ℝ} {ε C1 C3 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hC1 : 0 ≤ C1) (hC3 : 0 ≤ C3)
    (hb1 : ∀ x ∈ Set.Ioc (0 : ℝ) (ε ^ 2), f x ≤ C1)
    (hb2 : ∀ x ∈ Set.Ioc (ε ^ 2) (1 : ℝ), f x = 0)
    (hb3 : ∀ x ∈ Set.Ioc (1 : ℝ) (1 + ε ^ 2), f x ≤ C3) :
    ∫ x in (0 : ℝ)..(1 + ε ^ 2), f x ≤ C1 * ε ^ 2 + C3 * ε ^ 2 := by
  have hd : 0 < ε ^ 2 := by positivity
  have hd1 : ε ^ 2 < 1 := by nlinarith
  let g : ℝ → ℝ := fun x =>
    if x ≤ ε ^ 2 then C1 else if x ≤ 1 then 0 else C3
  have hg_int1 : IntervalIntegrable g volume 0 (ε ^ 2) :=
    (intervalIntegrable_const (c := C1)).congr (fun x hx => by
      rw [Set.uIoc_of_le hd.le] at hx
      simp [g, hx.2])
  have hg_int2 : IntervalIntegrable g volume (ε ^ 2) 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr (fun x hx => by
      rw [Set.uIoc_of_le hd1.le] at hx
      simp [g, not_le.mpr hx.1, hx.2])
  have hg_int3 : IntervalIntegrable g volume 1 (1 + ε ^ 2) :=
    (intervalIntegrable_const (c := C3)).congr (fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      have h1 : ¬(x ≤ ε ^ 2) := by linarith [hx.1]
      have h2 : ¬(x ≤ 1) := not_le.mpr hx.1
      simp [g, h1, h2])
  have hg_int : IntervalIntegrable g volume 0 (1 + ε ^ 2) := (hg_int1.trans hg_int2).trans hg_int3
  have hg_val : ∫ x in (0 : ℝ)..(1 + ε ^ 2), g x = C1 * ε ^ 2 + C3 * ε ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int1.trans hg_int2) hg_int3,
        ← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
    have hv1 : ∫ x in (0 : ℝ)..(ε ^ 2), g x = C1 * ε ^ 2 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => C1)
        (Filter.Eventually.of_forall (fun x hx => by
          rw [Set.uIoc_of_le hd.le] at hx; simp [g, hx.2]))]
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hv2 : ∫ x in (ε ^ 2)..(1 : ℝ), g x = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall (fun x hx => by
          rw [Set.uIoc_of_le hd1.le] at hx; simp [g, not_le.mpr hx.1, hx.2]))]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero]
    have hv3 : ∫ x in (1 : ℝ)..(1 + ε ^ 2), g x = C3 * ε ^ 2 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => C3)
        (Filter.Eventually.of_forall (fun x hx => by
          rw [Set.uIoc_of_le (by linarith)] at hx
          simp [g, show ¬(x ≤ ε ^ 2) by linarith [hx.1], not_le.mpr hx.1]))]
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hv1, hv2, hv3]; ring
  by_cases hf : IntervalIntegrable f volume 0 (1 + ε ^ 2)
  · calc ∫ x in (0 : ℝ)..(1 + ε ^ 2), f x
        ≤ ∫ x in (0 : ℝ)..(1 + ε ^ 2), g x := by
          apply intervalIntegral.integral_mono_ae_restrict (by linarith) hf hg_int
          rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
          refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
          intro x hx
          simp only [g]
          by_cases h1 : x ≤ ε ^ 2
          · rw [ite_eq_left h1]; exact hb1 x ⟨hx.1, h1⟩
          · rw [ite_eq_right h1]
            by_cases h2 : x ≤ 1
            · rw [ite_eq_left h2]; rw [hb2 x ⟨lt_of_not_ge h1, h2⟩]
            · rw [ite_eq_right h2]; exact hb3 x ⟨lt_of_not_ge h2, hx.2⟩
      _ = C1 * ε ^ 2 + C3 * ε ^ 2 := hg_val
  · rw [intervalIntegral.integral_undef hf]
    exact add_nonneg (mul_nonneg hC1 hd.le) (mul_nonneg hC3 hd.le)

/-- Posted-price profit lower bound from deterministic prices `(p, q) = (1, ε²)`. -/
def optLB (ε : ℝ) : ℝ :=
  (1 - ε ^ 2) * (1 - F_bump ε 1) * F_bump ε (ε ^ 2)

/-- `optLB ε` equals the exact posted-price profit `Pro (F_bump ε) (F_bump ε) 1 (ε²)`. -/
lemma optLB_eq_Pro {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    optLB ε = Pro (F_bump ε) (F_bump ε) 1 (ε ^ 2) := by
  unfold optLB Pro
  rw [ite_eq_left (by nlinarith : ε ^ 2 ≤ 1)]

lemma optLB_eq_posted_profit {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    optLB ε = ε * (1 - ε) * (1 - ε ^ 2) := by
  unfold optLB
  rw [F_bump_one hε0 hε1, F_bump_delta hε0]
  ring

lemma optLB_ge_three_eighths {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (3 / 8 : ℝ) * ε ≤ optLB ε := by
  rw [optLB_eq_posted_profit hε0 hε1]
  have h1 : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
  have h2 : (3 / 4 : ℝ) ≤ 1 - ε ^ 2 := by nlinarith
  have hprod : (3 / 8 : ℝ) ≤ (1 - ε) * (1 - ε ^ 2) := by nlinarith
  nlinarith

/-- Direct four-quadrant upper bound on `E[Pro(p, q)]` for `F_bump ε = G_bump ε`
    (independent of Lemma 4.1). -/
def directUB (ε : ℝ) : ℝ :=
  ε ^ 2 + ε ^ 4 + (1 + ε ^ 2) * ε ^ 2 * (1 - ε) ^ 2

lemma directUB_le_two_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    directUB ε ≤ 2 * ε ^ 2 := by
  unfold directUB
  have hfac : 2 - 2 * ε + 3 * ε ^ 2 - 2 * ε ^ 3 + ε ^ 4 ≤ 2 := by
    have hinner : 0 ≤ 2 - 3 * ε + 2 * ε ^ 2 - ε ^ 3 := by
      have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
      nlinarith
    have : 0 ≤ ε * (2 - 3 * ε + 2 * ε ^ 2 - ε ^ 3) := mul_nonneg hε0.le hinner
    nlinarith
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  calc ε ^ 2 + ε ^ 4 + (1 + ε ^ 2) * ε ^ 2 * (1 - ε) ^ 2
      = ε ^ 2 * (2 - 2 * ε + 3 * ε ^ 2 - 2 * ε ^ 3 + ε ^ 4) := by ring
    _ ≤ ε ^ 2 * 2 := mul_le_mul_of_nonneg_left hfac hsq
    _ = 2 * ε ^ 2 := by ring

/-- Actual double-integral upper bound on the asymmetric single-sample mechanism's expected profit:
    `mechProfitAsym ε ≤ directUB ε` for every `ε ∈ (0, 1/2)`. -/
theorem mechProfitAsym_le_directUB {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    mechProfitAsym ε ≤ directUB ε := by
  have hd : 0 < ε ^ 2 := by positivity
  have hd1 : ε ^ 2 < 1 := by nlinarith
  have h1e : 0 ≤ 1 - ε := by linarith
  have hbound := three_piece_integral_le
    (f := fun p => ∫ q in (0 : ℝ)..(1 + ε ^ 2),
      Pro (F_bump ε) (F_bump ε) p q * f_bump ε p * f_bump ε q)
    hε0 hε1
    (C1 := 1)
    (C3 := (1 + ε ^ 2) * (1 - ε) ^ 2 + ε ^ 2)
    (by norm_num) (by positivity)
    (fun p hp => by
      have hfp : f_bump ε p = (1 - ε) / ε ^ 2 := f_bump_on_first hp.1 hp.2
      have h := three_piece_integral_le
        (f := fun q => Pro (F_bump ε) (F_bump ε) p q * f_bump ε p * f_bump ε q)
        hε0 hε1
        (C1 := ε ^ 2 * ((1 - ε) / ε ^ 2) * ((1 - ε) / ε ^ 2))
        (C3 := 0)
        (by positivity) (le_refl 0)
        (fun q hq => by
          rw [hfp, f_bump_on_first hq.1 hq.2]
          have hpro := Pro_le_of_le hε0 hε1 hd.le (by linarith [hp.2, hq.1] : p - q ≤ ε ^ 2)
          have hfnn : 0 ≤ ((1 - ε) / ε ^ 2) * ((1 - ε) / ε ^ 2) := by positivity
          nlinarith)
        (fun q hq => by
          rw [f_bump_on_middle hq.1 hq.2, mul_zero])
        (fun q hq => by
          have hlt : ¬(q ≤ p) := by linarith [hp.2, hq.1]
          simp [Pro, hlt])
      have hsimp : ε ^ 2 * ((1 - ε) / ε ^ 2) * ((1 - ε) / ε ^ 2) * ε ^ 2 + 0 * ε ^ 2 =
          (1 - ε) ^ 2 := by
        field_simp; ring
      have h1e_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      linarith)
    (fun p hp => by simp [f_bump_on_middle hp.1 hp.2])
    (fun p hp => by
      have hfp : f_bump ε p = ε / ε ^ 2 := f_bump_on_second hε0 hε1 hp.1 hp.2
      have h := three_piece_integral_le
        (f := fun q => Pro (F_bump ε) (F_bump ε) p q * f_bump ε p * f_bump ε q)
        hε0 hε1
        (C1 := (1 + ε ^ 2) * ε * (1 - ε) * (ε / ε ^ 2) * ((1 - ε) / ε ^ 2))
        (C3 := ε ^ 2 * (ε / ε ^ 2) * (ε / ε ^ 2))
        (by positivity) (by positivity)
        (fun q hq => by
          rw [hfp, f_bump_on_first hq.1 hq.2]
          have hpro : Pro (F_bump ε) (F_bump ε) p q ≤ (1 + ε ^ 2) * ε * (1 - ε) := by
            unfold Pro
            rw [ite_eq_left (by linarith [hp.1, hq.2])]
            have h1 : p - q ≤ 1 + ε ^ 2 := by linarith [hp.2, hq.1]
            have h2 : 1 - F_bump ε p ≤ ε := by
              have := F_bump_mono hε0 hε1 hp.1.le
              rw [F_bump_one hε0 hε1] at this; linarith
            have h3 : F_bump ε q ≤ 1 - ε := by
              have := F_bump_mono hε0 hε1 hq.2
              rw [F_bump_delta hε0] at this; exact this
            have h2nn : 0 ≤ 1 - F_bump ε p := by linarith [F_bump_le_one hε0 hε1 p]
            have h3nn : 0 ≤ F_bump ε q := F_bump_nonneg hε0 hε1 q
            have h1nn : 0 ≤ p - q := by linarith [hp.1, hq.2]
            have hprod : (1 - F_bump ε p) * F_bump ε q ≤ ε * (1 - ε) :=
              mul_le_mul h2 h3 h3nn hε0.le
            have hprod_nn : 0 ≤ (1 - F_bump ε p) * F_bump ε q := mul_nonneg h2nn h3nn
            nlinarith
          have hfnn : 0 ≤ (ε / ε ^ 2) * ((1 - ε) / ε ^ 2) := by positivity
          nlinarith)
        (fun q hq => by rw [f_bump_on_middle hq.1 hq.2, mul_zero])
        (fun q hq => by
          rw [hfp, f_bump_on_second hε0 hε1 hq.1 hq.2]
          have hpro := Pro_le_of_le hε0 hε1 hd.le (by linarith [hp.2, hq.1] : p - q ≤ ε ^ 2)
          have hfnn : 0 ≤ (ε / ε ^ 2) * (ε / ε ^ 2) := by positivity
          nlinarith)
      have hsimp :
          (1 + ε ^ 2) * ε * (1 - ε) * (ε / ε ^ 2) * ((1 - ε) / ε ^ 2) * ε ^ 2 +
            ε ^ 2 * (ε / ε ^ 2) * (ε / ε ^ 2) * ε ^ 2 =
          (1 + ε ^ 2) * (1 - ε) ^ 2 + ε ^ 2 := by
        field_simp
      linarith)
  unfold mechProfitAsym directUB
  linarith

/-- Actual double-integral upper bound on the footnote-7 symmetric mechanism's expected profit:
    `mechProfitSym ε ≤ 4 * ε²` for every `ε ∈ (0, 1/2)`. -/
theorem mechProfitSym_le_four_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    mechProfitSym ε ≤ 4 * ε ^ 2 := by
  have hd : 0 < ε ^ 2 := by positivity
  have hd1 : ε ^ 2 < 1 := by nlinarith
  have h1e : 0 ≤ 1 - ε := by linarith
  have hbound := three_piece_integral_le
    (f := fun p => ∫ q in (0 : ℝ)..(1 + ε ^ 2),
      Pro (F_bump ε) (F_bump ε) (max p q) (min p q) * f_bump ε p * f_bump ε q)
    hε0 hε1
    (C1 := 1 + (1 + ε ^ 2) * (1 - ε) ^ 2)
    (C3 := (1 + ε ^ 2) * (1 - ε) ^ 2 + ε ^ 2)
    (by positivity) (by positivity)
    (fun p hp => by
      have hfp : f_bump ε p = (1 - ε) / ε ^ 2 := f_bump_on_first hp.1 hp.2
      have h := three_piece_integral_le
        (f := fun q => Pro (F_bump ε) (F_bump ε) (max p q) (min p q) * f_bump ε p * f_bump ε q)
        hε0 hε1
        (C1 := ε ^ 2 * ((1 - ε) / ε ^ 2) * ((1 - ε) / ε ^ 2))
        (C3 := (1 + ε ^ 2) * ε * (1 - ε) * ((1 - ε) / ε ^ 2) * (ε / ε ^ 2))
        (by positivity) (by positivity)
        (fun q hq => by
          rw [hfp, f_bump_on_first hq.1 hq.2]
          have hpro := Pro_le_of_le (p := max p q) (q := min p q) hε0 hε1 hd.le (by
            have hmax : max p q ≤ ε ^ 2 := max_le hp.2 hq.2
            have hmin : 0 ≤ min p q := le_min hp.1.le hq.1.le
            linarith)
          have hfnn : 0 ≤ ((1 - ε) / ε ^ 2) * ((1 - ε) / ε ^ 2) := by positivity
          nlinarith)
        (fun q hq => by rw [f_bump_on_middle hq.1 hq.2, mul_zero])
        (fun q hq => by
          rw [hfp, f_bump_on_second hε0 hε1 hq.1 hq.2]
          have hmax_eq : max p q = q := max_eq_right (by linarith [hp.2, hq.1])
          have hmin_eq : min p q = p := min_eq_left (by linarith [hp.2, hq.1])
          rw [hmax_eq, hmin_eq]
          have hpro : Pro (F_bump ε) (F_bump ε) q p ≤ (1 + ε ^ 2) * ε * (1 - ε) := by
            unfold Pro
            rw [ite_eq_left (by linarith [hp.2, hq.1])]
            have h1 : q - p ≤ 1 + ε ^ 2 := by linarith [hp.1, hq.2]
            have h2 : 1 - F_bump ε q ≤ ε := by
              have := F_bump_mono hε0 hε1 hq.1.le
              rw [F_bump_one hε0 hε1] at this; linarith
            have h3 : F_bump ε p ≤ 1 - ε := by
              have := F_bump_mono hε0 hε1 hp.2
              rw [F_bump_delta hε0] at this; exact this
            have h2nn : 0 ≤ 1 - F_bump ε q := by linarith [F_bump_le_one hε0 hε1 q]
            have h3nn : 0 ≤ F_bump ε p := F_bump_nonneg hε0 hε1 p
            have h1nn : 0 ≤ q - p := by linarith [hp.2, hq.1]
            have hprod : (1 - F_bump ε q) * F_bump ε p ≤ ε * (1 - ε) :=
              mul_le_mul h2 h3 h3nn hε0.le
            have hprod_nn : 0 ≤ (1 - F_bump ε q) * F_bump ε p := mul_nonneg h2nn h3nn
            nlinarith
          have hfnn : 0 ≤ ((1 - ε) / ε ^ 2) * (ε / ε ^ 2) := by positivity
          nlinarith)
      have hsimp :
          ε ^ 2 * ((1 - ε) / ε ^ 2) * ((1 - ε) / ε ^ 2) * ε ^ 2 +
            (1 + ε ^ 2) * ε * (1 - ε) * ((1 - ε) / ε ^ 2) * (ε / ε ^ 2) * ε ^ 2 =
          (1 - ε) ^ 2 + (1 + ε ^ 2) * (1 - ε) ^ 2 := by
        field_simp
      have h1e_le : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      linarith)
    (fun p hp => by simp [f_bump_on_middle hp.1 hp.2])
    (fun p hp => by
      have hfp : f_bump ε p = ε / ε ^ 2 := f_bump_on_second hε0 hε1 hp.1 hp.2
      have h := three_piece_integral_le
        (f := fun q => Pro (F_bump ε) (F_bump ε) (max p q) (min p q) * f_bump ε p * f_bump ε q)
        hε0 hε1
        (C1 := (1 + ε ^ 2) * ε * (1 - ε) * (ε / ε ^ 2) * ((1 - ε) / ε ^ 2))
        (C3 := ε ^ 2 * (ε / ε ^ 2) * (ε / ε ^ 2))
        (by positivity) (by positivity)
        (fun q hq => by
          rw [hfp, f_bump_on_first hq.1 hq.2]
          have hmax_eq : max p q = p := max_eq_left (by linarith [hp.1, hq.2])
          have hmin_eq : min p q = q := min_eq_right (by linarith [hp.1, hq.2])
          rw [hmax_eq, hmin_eq]
          have hpro : Pro (F_bump ε) (F_bump ε) p q ≤ (1 + ε ^ 2) * ε * (1 - ε) := by
            unfold Pro
            rw [ite_eq_left (by linarith [hp.1, hq.2])]
            have h1 : p - q ≤ 1 + ε ^ 2 := by linarith [hp.2, hq.1]
            have h2 : 1 - F_bump ε p ≤ ε := by
              have := F_bump_mono hε0 hε1 hp.1.le
              rw [F_bump_one hε0 hε1] at this; linarith
            have h3 : F_bump ε q ≤ 1 - ε := by
              have := F_bump_mono hε0 hε1 hq.2
              rw [F_bump_delta hε0] at this; exact this
            have h2nn : 0 ≤ 1 - F_bump ε p := by linarith [F_bump_le_one hε0 hε1 p]
            have h3nn : 0 ≤ F_bump ε q := F_bump_nonneg hε0 hε1 q
            have h1nn : 0 ≤ p - q := by linarith [hp.1, hq.2]
            have hprod : (1 - F_bump ε p) * F_bump ε q ≤ ε * (1 - ε) :=
              mul_le_mul h2 h3 h3nn hε0.le
            have hprod_nn : 0 ≤ (1 - F_bump ε p) * F_bump ε q := mul_nonneg h2nn h3nn
            nlinarith
          have hfnn : 0 ≤ (ε / ε ^ 2) * ((1 - ε) / ε ^ 2) := by positivity
          nlinarith)
        (fun q hq => by rw [f_bump_on_middle hq.1 hq.2, mul_zero])
        (fun q hq => by
          rw [hfp, f_bump_on_second hε0 hε1 hq.1 hq.2]
          have hpro := Pro_le_of_le (p := max p q) (q := min p q) hε0 hε1 hd.le (by
            have hmax : max p q ≤ 1 + ε ^ 2 := max_le hp.2 hq.2
            have hmin : 1 ≤ min p q := le_min hp.1.le hq.1.le
            linarith)
          have hfnn : 0 ≤ (ε / ε ^ 2) * (ε / ε ^ 2) := by positivity
          nlinarith)
      have hsimp :
          (1 + ε ^ 2) * ε * (1 - ε) * (ε / ε ^ 2) * ((1 - ε) / ε ^ 2) * ε ^ 2 +
            ε ^ 2 * (ε / ε ^ 2) * (ε / ε ^ 2) * ε ^ 2 =
          (1 + ε ^ 2) * (1 - ε) ^ 2 + ε ^ 2 := by
        field_simp
      linarith)
  unfold mechProfitSym
  have hub := directUB_le_two_sq hε0 hε1
  unfold directUB at hub
  nlinarith

/-- Headline theorem (direct four-quadrant bound):
    No constant `c > 0` satisfies `directUB ε ≥ c * optLB ε` for all `ε ∈ (0, 1/2)`. -/
theorem no_constant_approx_direct :
    ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ directUB ε < c * optLB ε := by
  intro c hc
  refine ⟨min (1 / 4) (c / 12), ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (by linarith)
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · set ε := min (1 / 4) (c / 12)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεc : ε ≤ c / 12 := min_le_right _ _
    have hUB : directUB ε ≤ 2 * ε ^ 2 := directUB_le_two_sq hε0 hε1
    have hLB : (3 / 8 : ℝ) * ε ≤ optLB ε := optLB_ge_three_eighths hε0 hε1
    have h1 : 2 * ε ^ 2 < c * ((3 / 8 : ℝ) * ε) := by nlinarith
    have h2 : c * ((3 / 8 : ℝ) * ε) ≤ c * optLB ε :=
      mul_le_mul_of_nonneg_left hLB hc.le
    linarith

/-- Main theorem (asymmetric single-sample mechanism):
    for every `c > 0`, there exist `ε ∈ (0, 1/2)` and posted prices `(1, ε²)` such that the
    mechanism's actual double-integral expected profit is strictly less than `c * Pro(1, ε²)`.
    Since every posted-price mechanism is DSIC and ex-post IR, `Pro* ≥ Pro(1, ε²)`. -/
theorem no_constant_approx_mechAsym :
    ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      mechProfitAsym ε < c * Pro (F_bump ε) (F_bump ε) 1 (ε ^ 2) := by
  intro c hc
  obtain ⟨ε, hε0, hε1, hlt⟩ := no_constant_approx_direct c hc
  refine ⟨ε, hε0, hε1, ?_⟩
  rw [← optLB_eq_Pro hε0 hε1]
  exact lt_of_le_of_lt (mechProfitAsym_le_directUB hε0 hε1) hlt

/-- Main theorem (footnote-7 symmetric single-sample mechanism, `max(p, q)` / `min(p, q)`):
    for every `c > 0`, there exist `ε ∈ (0, 1/2)` and posted prices `(1, ε²)` such that the
    symmetric mechanism's actual double-integral expected profit is strictly less than
    `c * Pro(1, ε²)`. -/
theorem no_constant_approx_mechSym :
    ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      mechProfitSym ε < c * Pro (F_bump ε) (F_bump ε) 1 (ε ^ 2) := by
  intro c hc
  refine ⟨min (1 / 4) (c / 24), ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (by linarith)
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · set ε := min (1 / 4) (c / 24)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεc : ε ≤ c / 24 := min_le_right _ _
    rw [← optLB_eq_Pro hε0 hε1]
    have hUB : mechProfitSym ε ≤ 4 * ε ^ 2 := mechProfitSym_le_four_sq hε0 hε1
    have hLB : (3 / 8 : ℝ) * ε ≤ optLB ε := optLB_ge_three_eighths hε0 hε1
    have h1 : 4 * ε ^ 2 < c * ((3 / 8 : ℝ) * ε) := by nlinarith
    have h2 : c * ((3 / 8 : ℝ) * ε) ≤ c * optLB ε := mul_le_mul_of_nonneg_left hLB hc.le
    linarith

/-- Clean AM-GM bound on `[0, 1]`. -/
lemma amgm_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 * (1 - t) ^ 2 ≤ 1 / 16 := by
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have h2 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith

/-- Exact Lemma 4.1 profit expression for `F_bump ε = G_bump ε`. -/
def lemma41Profit (ε : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..(1 + ε ^ 2), (F_bump ε x) ^ 2 * (1 - F_bump ε x) ^ 2

lemma F_bump_piece_integrable {ε a b : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IntervalIntegrable (fun x => (F_bump ε x) ^ 2 * (1 - F_bump ε x) ^ 2) volume a b := by
  have hcont := F_bump_continuous hε0 hε1
  exact ((hcont.pow 2).mul ((continuous_const.sub hcont).pow 2)).intervalIntegrable a b

lemma lemma41_integral_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    lemma41Profit ε ≤ (9 / 32 : ℝ) * ε ^ 2 := by
  have hd : 0 < ε ^ 2 := by positivity
  have hd1 : ε ^ 2 < 1 := by nlinarith
  set g : ℝ → ℝ := fun x => (F_bump ε x) ^ 2 * (1 - F_bump ε x) ^ 2
  have hi1 : IntervalIntegrable g volume 0 (ε ^ 2) := F_bump_piece_integrable hε0 hε1
  have hi2 : IntervalIntegrable g volume (ε ^ 2) 1 := F_bump_piece_integrable hε0 hε1
  have hi3 : IntervalIntegrable g volume 1 (1 + ε ^ 2) := F_bump_piece_integrable hε0 hε1
  have hsplit : ∫ x in (0 : ℝ)..(1 + ε ^ 2), g x =
      (∫ x in (0 : ℝ)..(ε ^ 2), g x) +
      (∫ x in (ε ^ 2)..(1 : ℝ), g x) +
      (∫ x in (1 : ℝ)..(1 + ε ^ 2), g x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hb1 : ∫ x in (0 : ℝ)..(ε ^ 2), g x ≤ ε ^ 2 / 16 := by
    calc ∫ x in (0 : ℝ)..(ε ^ 2), g x
        ≤ ∫ _x in (0 : ℝ)..(ε ^ 2), (1 / 16 : ℝ) := by
          apply intervalIntegral.integral_mono_on hd.le hi1 intervalIntegrable_const
          intro x _
          exact amgm_sq_le (F_bump_nonneg hε0 hε1 x) (F_bump_le_one hε0 hε1 x)
      _ = ε ^ 2 / 16 := by simp; ring
  have hb3 : ∫ x in (1 : ℝ)..(1 + ε ^ 2), g x ≤ ε ^ 2 / 16 := by
    calc ∫ x in (1 : ℝ)..(1 + ε ^ 2), g x
        ≤ ∫ _x in (1 : ℝ)..(1 + ε ^ 2), (1 / 16 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by linarith) hi3 intervalIntegrable_const
          intro x _
          exact amgm_sq_le (F_bump_nonneg hε0 hε1 x) (F_bump_le_one hε0 hε1 x)
      _ = ε ^ 2 / 16 := by simp; ring
  have hb2 : ∫ x in (ε ^ 2)..(1 : ℝ), g x ≤ ε ^ 2 := by
    calc ∫ x in (ε ^ 2)..(1 : ℝ), g x
        ≤ ∫ _x in (ε ^ 2)..(1 : ℝ), ((1 - ε) ^ 2 * ε ^ 2) := by
          apply intervalIntegral.integral_mono_on hd1.le hi2 intervalIntegrable_const
          intro x hx
          by_cases hxe : x = ε ^ 2
          · subst hxe
            simp only [g, F_bump_delta hε0]
            ring_nf; rfl
          · have hfx : F_bump ε x = 1 - ε :=
              F_bump_on_middle hε0 (lt_of_le_of_ne hx.1 (Ne.symm hxe)) hx.2
            simp only [g, hfx]
            ring_nf; rfl
      _ = (1 - ε ^ 2) * ((1 - ε) ^ 2 * ε ^ 2) := by simp; ring
      _ ≤ 1 * (1 * ε ^ 2) := by
        have h1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
        have h2 : (1 - ε) ^ 2 * ε ^ 2 ≤ 1 * ε ^ 2 := by nlinarith
        have h3 : 1 - ε ^ 2 ≤ 1 := by nlinarith
        nlinarith
      _ = ε ^ 2 := by ring
  unfold lemma41Profit
  rw [show (∫ x in (0 : ℝ)..(1 + ε ^ 2), (F_bump ε x) ^ 2 * (1 - F_bump ε x) ^ 2) =
      ∫ x in (0 : ℝ)..(1 + ε ^ 2), g x from rfl, hsplit]
  linarith

/-- Headline theorem (Lemma 4.1 integral bound):
    No constant `c > 0` satisfies `lemma41Profit ε ≥ c * optLB ε` for all `ε ∈ (0, 1/2)`. -/
theorem no_constant_approx_lemma41 :
    ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ lemma41Profit ε < c * optLB ε := by
  intro c hc
  refine ⟨min (1 / 4) c, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) hc
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · set ε := min (1 / 4) c
    have hε0 : 0 < ε := lt_min (by norm_num) hc
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεc : ε ≤ c := min_le_right _ _
    have hUB : lemma41Profit ε ≤ (9 / 32 : ℝ) * ε ^ 2 := lemma41_integral_le hε0 hε1
    have hLB : (3 / 8 : ℝ) * ε ≤ optLB ε := optLB_ge_three_eighths hε0 hε1
    have h1 : (9 / 32 : ℝ) * ε ^ 2 < c * ((3 / 8 : ℝ) * ε) := by nlinarith
    have h2 : c * ((3 / 8 : ℝ) * ε) ≤ c * optLB ε :=
      mul_le_mul_of_nonneg_left hLB hc.le
    linarith

/-! ## Discrete two-point corollary: `F_ε = G_ε = (1 - ε) δ₀ + ε δ₁` -/

def discreteAlg (ε : ℝ) : ℝ := ε ^ 2 * (1 - ε) ^ 2
def discreteOptLB (ε : ℝ) : ℝ := ε * (1 - ε)

lemma discrete_ratio_bound (ε : ℝ) :
    discreteAlg ε = ε * (1 - ε) * discreteOptLB ε := by
  unfold discreteAlg discreteOptLB; ring

theorem no_constant_approx_discrete :
    ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ discreteAlg ε < c * discreteOptLB ε := by
  intro c hc
  refine ⟨min (1 / 4) (c / 2), ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (by linarith)
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · set ε := min (1 / 4) (c / 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεc : ε ≤ c / 2 := min_le_right _ _
    rw [discrete_ratio_bound ε]
    have hpos : 0 < discreteOptLB ε := by unfold discreteOptLB; nlinarith
    have hlt : ε * (1 - ε) < c := by nlinarith
    exact mul_lt_mul_of_pos_right hlt hpos

#print axioms F_bump_continuous
#print axioms F_bump_mono
#print axioms f_bump_integral_eq_one
#print axioms optLB_eq_Pro
#print axioms optLB_eq_posted_profit
#print axioms mechProfitAsym_le_directUB
#print axioms mechProfitSym_le_four_sq
#print axioms no_constant_approx_mechAsym
#print axioms no_constant_approx_mechSym
#print axioms no_constant_approx_direct
#print axioms lemma41_integral_le
#print axioms no_constant_approx_lemma41
#print axioms no_constant_approx_discrete

end HajiaghayiBrokerCounterexample
