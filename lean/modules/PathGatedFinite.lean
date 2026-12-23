import Mathlib

set_option autoImplicit false

/-!
# Wave 69 — PathGatedFinite (35th Standalone Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` and `ℚ` establishing the
finite-amplitude Student-`t_ν` shifted-likelihood-ratio dichotomy versus the
exponential/Gaussian tail regime:

1. **Finite-amplitude Student-`t_ν` shifted-LR supremum bound:**
   - Defines the exact quadratic ratio `quadRatio c x d = (1 + (x + d)² / c) / (1 + x² / c)`
     and its exact uniform supremum
     `qBoundExact c D = 1 + (D² + D * √(D² + 4 * c)) / (2 * c)` for `c > 0`, `D ≥ 0`.
   - Proves `quadRatio_le_qBoundExact` uniformly for all `x ∈ ℝ` and all `|d| ≤ D`
     via the exact completing-the-square identity for the positive root `λ` of
     `c * λ² - D² * λ - D² = 0`.
   - Proves exact attainment `quadRatio_attains_qBoundExact` at `d = D`, `x* = D / λ`
     (for `D > 0`), confirming `qBoundExact c D` is the tight supremum, and proves
     dominance over the elementary AM-GM bound `qBoundSimple c D = 1 + D / √c + D² / c`.
   - Lifts to the shifted Student-`t_ν` likelihood ratio
     `shiftedLR c p x d = (quadRatio c x d) ^ p ≤ (qBoundExact c D) ^ p` for all `p > 0`,
     with exact instantiation `c = ν * s_v²`, `p = (ν + 1) / 2`.

2. **Monotonicity in shift cap `D` and finite-amplitude `B_feas(ε, K)` positivity:**
   - Proves `qBoundExact_mono_D` / `qBoundExact_strictMono_D` and
     `lrBoundExact_mono_D` / `lrBoundExact_strictMono_D` for `0 ≤ D₁ ≤ D₂` (`D₁ < D₂`).
   - Defines `logLRMax c D p = p * log (qBoundExact c D)`, proves
     `log_lrBoundExact_eq`, `logLRMax_pos` (`c > 0, D > 0, p > 0`), and monotonicity in `D`.
   - Defines `B_feas_finite G c D p = G / logLRMax c D p` and
     `B_feas_epsK G ε K c p = B_feas_finite G c (ε * K) p`.
   - Proves `B_feas_finite_pos`, `B_feas_finite_anti_D`, `B_feas_finite_strictAnti_D`,
     and `B_feas_epsK_pos` (plus antitonicity in `ε` and `K`).

3. **Exponential / Gaussian contrast (`μ_max = +∞` for any fixed `d > 0`):**
   - Proves `exp_mul_dominates_const`: for `a > 0` and any `M : ℝ`, `∃ x > 0, M < exp (a * x)`.
   - Proves `tendsto_exp_mul_atTop`: `Tendsto (fun x : ℝ => exp (a * x)) atTop atTop`.
   - Defines `gaussShiftedLR σ d x = exp ((x² - (x - d)²) / (2 * σ²))` and proves
     both `gaussShiftedLR_unbounded` and `gaussLogLR_unbounded` for any `σ > 0`, `d > 0`,
     as well as the exact contrast theorem `studentT_vs_gaussian_dichotomy`.

4. **Concrete Semantic Witnesses (over `ℝ` / `ℚ`):**
   - Pythagorean triple `(3, 4, 5)` exact rational attainment witness at `c = 4, D = 3, x* = 1`.
   - Student-`t_5` (`c = 5, p = 3, D = 1`) numerical bound and evaluation witness.
   - Monotonicity & `B_feas` positivity witness at `c = 4, p = 2, G = 1`.
   - Tiny-shift Gaussian vs Student-`t_5` contrast witness at `σ = 1, d = 1/100`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `extern`.
-/

namespace Wave69
namespace PathGatedFinite

open Filter Topology

/-! ## Section 1: Finite-Amplitude Student-`t_ν` Shifted-LR Supremum Bound -/

/-- The shifted quadratic ratio `(1 + (x + d)² / c) / (1 + x² / c)`. -/
noncomputable def quadRatio (c x d : ℝ) : ℝ :=
  (1 + (x + d) ^ 2 / c) / (1 + x ^ 2 / c)

/-- The positive root `λ(c, D) = (D² + D * √(D² + 4 c)) / (2 c)` of `c λ² - D² λ - D² = 0`. -/
noncomputable def lambdaExact (c D : ℝ) : ℝ :=
  (D ^ 2 + D * Real.sqrt (D ^ 2 + 4 * c)) / (2 * c)

/-- Exact uniform supremum of `quadRatio c x d` over `x ∈ ℝ` and `|d| ≤ D`. -/
noncomputable def qBoundExact (c D : ℝ) : ℝ :=
  1 + lambdaExact c D

/-- Elementary AM-GM upper bound `1 + D / √c + D² / c` on `quadRatio c x d`. -/
noncomputable def qBoundSimple (c D : ℝ) : ℝ :=
  1 + D / Real.sqrt c + D ^ 2 / c

/-- Shifted Student-`t_ν` likelihood-ratio factor `((1 + (x + d)² / c) / (1 + x² / c)) ^ p`. -/
noncomputable def shiftedLR (c p x d : ℝ) : ℝ :=
  (quadRatio c x d) ^ p

/-- Exact uniform upper bound `(qBoundExact c D) ^ p` on `shiftedLR c p x d`. -/
noncomputable def lrBoundExact (c D p : ℝ) : ℝ :=
  (qBoundExact c D) ^ p

/-- Equivalent cleared-denominator form `(c + (x + d)²) / (c + x²)` of `quadRatio`. -/
theorem quadRatio_eq_div {c : ℝ} (hc : 0 < c) (x d : ℝ) :
    quadRatio c x d = (c + (x + d) ^ 2) / (c + x ^ 2) := by
  unfold quadRatio
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hden1 : 1 + x ^ 2 / c ≠ 0 := ne_of_gt (by positivity)
  have hden2 : c + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hc0, hden1, hden2]

/-- Strict positivity of `quadRatio c x d` whenever `c > 0`. -/
theorem quadRatio_pos {c : ℝ} (hc : 0 < c) (x d : ℝ) :
    0 < quadRatio c x d := by
  rw [quadRatio_eq_div hc]
  exact div_pos (by positivity) (by positivity)

/-- Characteristic quadratic equation: `c * λ² - D² * λ - D² = 0` for `c > 0, D ≥ 0`. -/
theorem lambdaExact_quad_eq {c D : ℝ} (hc : 0 < c) :
    c * (lambdaExact c D) ^ 2 - D ^ 2 * lambdaExact c D - D ^ 2 = 0 := by
  unfold lambdaExact
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hrad_nonneg : 0 ≤ D ^ 2 + 4 * c := by positivity
  have hsq : Real.sqrt (D ^ 2 + 4 * c) ^ 2 = D ^ 2 + 4 * c := Real.sq_sqrt hrad_nonneg
  field_simp [hc0]
  have hsq' : Real.sqrt (D ^ 2 + c * 4) ^ 2 = D ^ 2 + 4 * c := by
    rw [show c * 4 = 4 * c by ring, hsq]
  nlinarith [hsq']

/-- Nonnegativity of `lambdaExact c D` for `c > 0, D ≥ 0`. -/
theorem lambdaExact_nonneg {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    0 ≤ lambdaExact c D := by
  unfold lambdaExact
  positivity

/-- Strict positivity of `lambdaExact c D` for `c > 0, D > 0`. -/
theorem lambdaExact_pos {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    0 < lambdaExact c D := by
  unfold lambdaExact
  have hrad : 0 < Real.sqrt (D ^ 2 + 4 * c) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (by positivity) (by positivity)

/-- At zero shift cap `D = 0`, `lambdaExact c 0 = 0` and `qBoundExact c 0 = 1`. -/
@[simp] theorem lambdaExact_zero (c : ℝ) : lambdaExact c 0 = 0 := by
  unfold lambdaExact
  simp

@[simp] theorem qBoundExact_zero (c : ℝ) : qBoundExact c 0 = 1 := by
  unfold qBoundExact
  simp

/-- Positivity of `qBoundExact c D` for `c > 0, D ≥ 0` (`1 ≤ qBoundExact c D`). -/
theorem one_le_qBoundExact {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    1 ≤ qBoundExact c D := by
  unfold qBoundExact
  linarith [lambdaExact_nonneg hc hD]

theorem one_lt_qBoundExact {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    1 < qBoundExact c D := by
  unfold qBoundExact
  linarith [lambdaExact_pos hc hD]

theorem qBoundExact_pos {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    0 < qBoundExact c D :=
  lt_of_lt_of_le zero_lt_one (one_le_qBoundExact hc hD)

/-- Exact uniform quadratic ratio upper bound over all `x ∈ ℝ` and all `|d| ≤ D`. -/
theorem quadRatio_le_qBoundExact {c D x d : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hd : |d| ≤ D) :
    quadRatio c x d ≤ qBoundExact c D := by
  rw [quadRatio_eq_div hc, div_le_iff₀ (by positivity)]
  unfold qBoundExact
  by_cases hD0 : D = 0
  · subst hD0
    have hd0 : d = 0 := abs_nonpos_iff.mp hd
    subst hd0
    simp
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    set lam := lambdaExact c D
    have hlam_pos : 0 < lam := lambdaExact_pos hc hDpos
    have hquad : c * lam ^ 2 - D ^ 2 * lam - D ^ 2 = 0 := lambdaExact_quad_eq hc
    have hdsq : d ^ 2 ≤ D ^ 2 := by
      have habs : |d| ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hd 2
      simpa [sq_abs] using habs
    have hdiff : 0 ≤ lam * ((1 + lam) * (c + x ^ 2) - (c + (x + d) ^ 2)) := by
      have hid :
          lam * ((1 + lam) * (c + x ^ 2) - (c + (x + d) ^ 2)) =
            (lam * x - d) ^ 2 + (c * lam ^ 2 - D ^ 2 * lam - D ^ 2) +
              (D ^ 2 - d ^ 2) * (lam + 1) := by
        ring
      rw [hid, hquad]
      nlinarith [sq_nonneg (lam * x - d), hdsq, hlam_pos]
    have hmain : 0 ≤ (1 + lam) * (c + x ^ 2) - (c + (x + d) ^ 2) :=
      nonneg_of_mul_nonneg_right hdiff hlam_pos
    linarith

/-- Exact attainment: for `c > 0` and `D > 0`, `quadRatio c x* D = qBoundExact c D`
at the unique maximizer `x* = D / lambdaExact c D`. -/
theorem quadRatio_attains_qBoundExact {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    quadRatio c (D / lambdaExact c D) D = qBoundExact c D := by
  rw [quadRatio_eq_div hc, div_eq_iff (ne_of_gt (by positivity : 0 < c + (D / lambdaExact c D) ^ 2))]
  unfold qBoundExact
  set lam := lambdaExact c D
  have hlam_pos : 0 < lam := lambdaExact_pos hc hD
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hquad : c * lam ^ 2 - D ^ 2 * lam - D ^ 2 = 0 := lambdaExact_quad_eq hc
  have hid :
      lam * ((1 + lam) * (c + (D / lam) ^ 2) - (c + (D / lam + D) ^ 2)) =
        c * lam ^ 2 - D ^ 2 * lam - D ^ 2 := by
    field_simp [hlam_ne]
    ring
  rw [hquad] at hid
  have hzero : (1 + lam) * (c + (D / lam) ^ 2) - (c + (D / lam + D) ^ 2) = 0 := by
    exact (mul_eq_zero.mp hid).resolve_left hlam_ne
  linarith

/-- Elementary AM-GM upper bound: `quadRatio c x d ≤ 1 + D / √c + D² / c`. -/
theorem quadRatio_le_qBoundSimple {c D x d : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hd : |d| ≤ D) :
    quadRatio c x d ≤ qBoundSimple c D := by
  rw [quadRatio_eq_div hc, div_le_iff₀ (by positivity)]
  unfold qBoundSimple
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt (le_of_lt hc)
  have hsc_ne : Real.sqrt c ≠ 0 := ne_of_gt hsc_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hamgm : 2 * x * d ≤ (x ^ 2 + c) * (D / Real.sqrt c) := by
    have h1 : 2 * x * d ≤ 2 * |x| * |d| := by
      have hxd : x * d ≤ |x * d| := le_abs_self (x * d)
      rw [abs_mul] at hxd
      linarith
    have h2 : 2 * |x| * |d| ≤ 2 * |x| * D := by nlinarith [abs_nonneg x]
    have h3 : 2 * |x| * Real.sqrt c ≤ x ^ 2 + c := by
      have hsq : 0 ≤ (|x| - Real.sqrt c) ^ 2 := sq_nonneg _
      nlinarith [sq_abs x, hsc_sq]
    have h4 : 2 * |x| * D ≤ (x ^ 2 + c) * (D / Real.sqrt c) := by
      have hmul : 2 * |x| * Real.sqrt c * (D / Real.sqrt c) ≤ (x ^ 2 + c) * (D / Real.sqrt c) :=
        mul_le_mul_of_nonneg_right h3 (div_nonneg hD (le_of_lt hsc_pos))
      have hsimp : 2 * |x| * Real.sqrt c * (D / Real.sqrt c) = 2 * |x| * D := by
        field_simp [hsc_ne]
      linarith
    linarith
  have hdsq : d ^ 2 ≤ (c + x ^ 2) * (D ^ 2 / c) := by
    have h1 : d ^ 2 ≤ D ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
    have h2 : c * (D ^ 2 / c) = D ^ 2 := by field_simp [hc_ne]
    nlinarith [sq_nonneg x, div_nonneg (sq_nonneg D) (le_of_lt hc)]
  nlinarith

/-- Sharpness comparison: the exact quadratic supremum `qBoundExact` never exceeds
the elementary AM-GM bound `qBoundSimple`. -/
theorem qBoundExact_le_qBoundSimple {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    qBoundExact c D ≤ qBoundSimple c D := by
  by_cases hD0 : D = 0
  · subst hD0
    unfold qBoundExact qBoundSimple
    simp
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    calc
      qBoundExact c D = quadRatio c (D / lambdaExact c D) D :=
        (quadRatio_attains_qBoundExact hc hDpos).symm
      _ ≤ qBoundSimple c D :=
        quadRatio_le_qBoundSimple hc hD (by simp [abs_of_pos hDpos])

/-- Finite-amplitude Student-`t_ν` shifted-LR uniform supremum bound:
`((1 + (x + d)² / c) / (1 + x² / c)) ^ p ≤ (qBoundExact c D) ^ p`
uniformly over all `x ∈ ℝ` and all `|d| ≤ D`, for `c > 0`, `p > 0`. -/
theorem shiftedLR_le_lrBoundExact {c D p x d : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hp : 0 < p) (hd : |d| ≤ D) :
    shiftedLR c p x d ≤ lrBoundExact c D p := by
  unfold shiftedLR lrBoundExact
  exact Real.rpow_le_rpow
    (le_of_lt (quadRatio_pos hc x d))
    (quadRatio_le_qBoundExact hc hD hd)
    (le_of_lt hp)

/-- Strict positivity of `shiftedLR c p x d` and `lrBoundExact c D p`. -/
theorem shiftedLR_pos {c : ℝ} (hc : 0 < c) (p x d : ℝ) :
    0 < shiftedLR c p x d :=
  Real.rpow_pos_of_pos (quadRatio_pos hc x d) p

theorem lrBoundExact_pos {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (p : ℝ) :
    0 < lrBoundExact c D p :=
  Real.rpow_pos_of_pos (qBoundExact_pos hc hD) p

/-- Attainment of the exact shifted Student-`t_ν` LR supremum for `D > 0`. -/
theorem shiftedLR_attains_lrBoundExact {c D p : ℝ} (hc : 0 < c) (hD : 0 < D) :
    shiftedLR c p (D / lambdaExact c D) D = lrBoundExact c D p := by
  unfold shiftedLR lrBoundExact
  rw [quadRatio_attains_qBoundExact hc hD]

/-- Exact Student-`t_ν` specialization with `c = ν * s_v²`, `p = (ν + 1) / 2`. -/
theorem studentT_shiftedLR_le_bound {nu s_v D x d : ℝ}
    (hnu : 0 < nu) (hsv : 0 < s_v) (hD : 0 ≤ D) (hd : |d| ≤ D) :
    shiftedLR (nu * s_v ^ 2) ((nu + 1) / 2) x d ≤
      lrBoundExact (nu * s_v ^ 2) D ((nu + 1) / 2) :=
  shiftedLR_le_lrBoundExact (by positivity) hD (by linarith) hd

/-! ## Section 2: Monotonicity in Shift Cap `D` and `B_feas(ε, K)` Positivity -/

/-- Monotonicity of `lambdaExact c D` in the shift cap `D`. -/
theorem lambdaExact_mono_D {c D1 D2 : ℝ} (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 ≤ D2) :
    lambdaExact c D1 ≤ lambdaExact c D2 := by
  unfold lambdaExact
  have hsq : D1 ^ 2 ≤ D2 ^ 2 := pow_le_pow_left₀ hD1 h12 2
  have hrad : Real.sqrt (D1 ^ 2 + 4 * c) ≤ Real.sqrt (D2 ^ 2 + 4 * c) :=
    Real.sqrt_le_sqrt (by linarith)
  have hprod : D1 * Real.sqrt (D1 ^ 2 + 4 * c) ≤ D2 * Real.sqrt (D2 ^ 2 + 4 * c) :=
    mul_le_mul h12 hrad (Real.sqrt_nonneg _) (le_trans hD1 h12)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Strict monotonicity of `lambdaExact c D` in `D`. -/
theorem lambdaExact_strictMono_D {c D1 D2 : ℝ} (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 < D2) :
    lambdaExact c D1 < lambdaExact c D2 := by
  unfold lambdaExact
  have hD2 : 0 < D2 := lt_of_le_of_lt hD1 h12
  have hsq : D1 ^ 2 < D2 ^ 2 := by nlinarith
  have hrad : Real.sqrt (D1 ^ 2 + 4 * c) < Real.sqrt (D2 ^ 2 + 4 * c) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hprod : D1 * Real.sqrt (D1 ^ 2 + 4 * c) < D2 * Real.sqrt (D2 ^ 2 + 4 * c) := by
    calc
      D1 * Real.sqrt (D1 ^ 2 + 4 * c)
          ≤ D2 * Real.sqrt (D1 ^ 2 + 4 * c) :=
            mul_le_mul_of_nonneg_right (le_of_lt h12) (Real.sqrt_nonneg _)
      _ < D2 * Real.sqrt (D2 ^ 2 + 4 * c) :=
            mul_lt_mul_of_pos_left hrad hD2
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Monotonicity of `qBoundExact c D` in `D`. -/
theorem qBoundExact_mono_D {c D1 D2 : ℝ} (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 ≤ D2) :
    qBoundExact c D1 ≤ qBoundExact c D2 := by
  unfold qBoundExact
  linarith [lambdaExact_mono_D hc hD1 h12]

/-- Strict monotonicity of `qBoundExact c D` in `D`. -/
theorem qBoundExact_strictMono_D {c D1 D2 : ℝ} (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 < D2) :
    qBoundExact c D1 < qBoundExact c D2 := by
  unfold qBoundExact
  linarith [lambdaExact_strictMono_D hc hD1 h12]

/-- Monotonicity of `lrBoundExact c D p` in the shift cap `D` (`p > 0`). -/
theorem lrBoundExact_mono_D {c D1 D2 p : ℝ}
    (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 ≤ D2) (hp : 0 < p) :
    lrBoundExact c D1 p ≤ lrBoundExact c D2 p := by
  unfold lrBoundExact
  exact Real.rpow_le_rpow
    (le_of_lt (qBoundExact_pos hc hD1))
    (qBoundExact_mono_D hc hD1 h12)
    (le_of_lt hp)

/-- Strict monotonicity of `lrBoundExact c D p` in `D` (`p > 0`). -/
theorem lrBoundExact_strictMono_D {c D1 D2 p : ℝ}
    (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 < D2) (hp : 0 < p) :
    lrBoundExact c D1 p < lrBoundExact c D2 p := by
  unfold lrBoundExact
  exact Real.rpow_lt_rpow
    (le_of_lt (qBoundExact_pos hc hD1))
    (qBoundExact_strictMono_D hc hD1 h12)
    hp

/-- Worst-case log likelihood ratio `log_LR_max = p * log (qBoundExact c D)`. -/
noncomputable def logLRMax (c D p : ℝ) : ℝ :=
  p * Real.log (qBoundExact c D)

/-- Identity connecting `log (lrBoundExact c D p)` to `logLRMax c D p`. -/
theorem log_lrBoundExact_eq {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (p : ℝ) :
    Real.log (lrBoundExact c D p) = logLRMax c D p := by
  unfold lrBoundExact logLRMax
  rw [Real.log_rpow (qBoundExact_pos hc hD)]

/-- Strict positivity of `logLRMax c D p` for `c > 0, D > 0, p > 0`. -/
theorem logLRMax_pos {c D p : ℝ} (hc : 0 < c) (hD : 0 < D) (hp : 0 < p) :
    0 < logLRMax c D p := by
  unfold logLRMax
  exact mul_pos hp (Real.log_pos (one_lt_qBoundExact hc hD))

/-- Monotonicity of `logLRMax c D p` in `D`. -/
theorem logLRMax_mono_D {c D1 D2 p : ℝ}
    (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 ≤ D2) (hp : 0 < p) :
    logLRMax c D1 p ≤ logLRMax c D2 p := by
  unfold logLRMax
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (qBoundExact_pos hc hD1) (qBoundExact_mono_D hc hD1 h12))
    (le_of_lt hp)

/-- Strict monotonicity of `logLRMax c D p` in `D`. -/
theorem logLRMax_strictMono_D {c D1 D2 p : ℝ}
    (hc : 0 < c) (hD1 : 0 ≤ D1) (h12 : D1 < D2) (hp : 0 < p) :
    logLRMax c D1 p < logLRMax c D2 p := by
  unfold logLRMax
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (qBoundExact_pos hc hD1) (qBoundExact_strictMono_D hc hD1 h12))
    hp

/-- Finite-amplitude feasibility floor `B_feas = G / log_LR_max`. -/
noncomputable def B_feas_finite (G c D p : ℝ) : ℝ :=
  G / logLRMax c D p

/-- Parameterized finite-amplitude feasibility floor `B_feas(ε, K) = G / log_LR_max(ε * K)`. -/
noncomputable def B_feas_epsK (G eps K c p : ℝ) : ℝ :=
  B_feas_finite G c (eps * K) p

/-- Strict positivity of `B_feas_finite` for `G > 0, c > 0, D > 0, p > 0`. -/
theorem B_feas_finite_pos {G c D p : ℝ}
    (hG : 0 < G) (hc : 0 < c) (hD : 0 < D) (hp : 0 < p) :
    0 < B_feas_finite G c D p := by
  unfold B_feas_finite
  exact div_pos hG (logLRMax_pos hc hD hp)

/-- Antitonicity of `B_feas_finite` in the shift cap `D`. -/
theorem B_feas_finite_anti_D {G c D1 D2 p : ℝ}
    (hG : 0 < G) (hc : 0 < c) (hD1 : 0 < D1) (h12 : D1 ≤ D2) (hp : 0 < p) :
    B_feas_finite G c D2 p ≤ B_feas_finite G c D1 p := by
  unfold B_feas_finite
  exact div_le_div_of_nonneg_left (le_of_lt hG) (logLRMax_pos hc hD1 hp)
    (logLRMax_mono_D hc (le_of_lt hD1) h12 hp)

/-- Strict antitonicity of `B_feas_finite` in the shift cap `D`. -/
theorem B_feas_finite_strictAnti_D {G c D1 D2 p : ℝ}
    (hG : 0 < G) (hc : 0 < c) (hD1 : 0 < D1) (h12 : D1 < D2) (hp : 0 < p) :
    B_feas_finite G c D2 p < B_feas_finite G c D1 p := by
  unfold B_feas_finite
  exact div_lt_div_of_pos_left hG (logLRMax_pos hc hD1 hp)
    (logLRMax_strictMono_D hc (le_of_lt hD1) h12 hp)

/-- Strict positivity of `B_feas(ε, K)` whenever `G > 0, ε > 0, K > 0, c > 0, p > 0`. -/
theorem B_feas_epsK_pos {G eps K c p : ℝ}
    (hG : 0 < G) (heps : 0 < eps) (hK : 0 < K) (hc : 0 < c) (hp : 0 < p) :
    0 < B_feas_epsK G eps K c p :=
  B_feas_finite_pos hG hc (mul_pos heps hK) hp

/-- Antitonicity of `B_feas(ε, K)` in amplitude cap `K`. -/
theorem B_feas_epsK_anti_K {G eps K1 K2 c p : ℝ}
    (hG : 0 < G) (heps : 0 < eps) (hK1 : 0 < K1) (h12 : K1 ≤ K2) (hc : 0 < c) (hp : 0 < p) :
    B_feas_epsK G eps K2 c p ≤ B_feas_epsK G eps K1 c p :=
  B_feas_finite_anti_D hG hc (mul_pos heps hK1)
    (mul_le_mul_of_nonneg_left h12 (le_of_lt heps)) hp

/-- Antitonicity of `B_feas(ε, K)` in shift parameter `ε`. -/
theorem B_feas_epsK_anti_eps {G eps1 eps2 K c p : ℝ}
    (hG : 0 < G) (heps1 : 0 < eps1) (h12 : eps1 ≤ eps2) (hK : 0 < K) (hc : 0 < c) (hp : 0 < p) :
    B_feas_epsK G eps2 K c p ≤ B_feas_epsK G eps1 K c p :=
  B_feas_finite_anti_D hG hc (mul_pos heps1 hK)
    (mul_le_mul_of_nonneg_right h12 (le_of_lt hK)) hp

/-! ## Section 3: Exponential / Gaussian Contrast (`μ_max = +∞` for fixed `d > 0`) -/

/-- For any rate `a > 0` and any constant `M : ℝ`, `exp (a * x)` strictly exceeds `M`
for some `x > 0`. -/
theorem exp_mul_dominates_const {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ M < Real.exp (a * x) := by
  let x : ℝ := (max M 0 + 1) / a
  refine ⟨x, div_pos (by linarith [le_max_right M 0]) ha, ?_⟩
  have hax : a * x = max M 0 + 1 := by
    dsimp [x]
    field_simp [ne_of_gt ha]
  have hexp : a * x + 1 ≤ Real.exp (a * x) := Real.add_one_le_exp (a * x)
  linarith [le_max_left M 0]

/-- Divergence to `+∞`: `exp (a * x) → +∞` as `x → +∞` for every `a > 0`. -/
theorem tendsto_exp_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp (a * x)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)

/-- Shifted Gaussian likelihood ratio `p_σ(x - d) / p_σ(x) = exp ((x² - (x - d)²) / (2 σ²))`. -/
noncomputable def gaussShiftedLR (σ d x : ℝ) : ℝ :=
  Real.exp ((x ^ 2 - (x - d) ^ 2) / (2 * σ ^ 2))

/-- Exact algebraic reduction of the Gaussian shifted-LR exponent to an affine function of `x`. -/
theorem gaussShiftedLR_eq_exp_affine {σ : ℝ} (hσ : 0 < σ) (d x : ℝ) :
    gaussShiftedLR σ d x = Real.exp ((d / σ ^ 2) * x - d ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussShiftedLR
  congr 1
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  field_simp [hσ0]
  ring

/-- Gaussian log-LR equals `(d / σ²) * x - d² / (2 σ²)`. -/
theorem gaussLogLR_eq_affine {σ : ℝ} (hσ : 0 < σ) (d x : ℝ) :
    Real.log (gaussShiftedLR σ d x) = (d / σ ^ 2) * x - d ^ 2 / (2 * σ ^ 2) := by
  rw [gaussShiftedLR_eq_exp_affine hσ, Real.log_exp]

/-- Even for an arbitrarily small fixed bounded shift `d > 0`, the Gaussian shifted LR
dominates every constant `M : ℝ` (`sup_{x ∈ ℝ} LR = +∞`). -/
theorem gaussShiftedLR_unbounded {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ M < gaussShiftedLR σ d x := by
  have ha : 0 < d / σ ^ 2 := by positivity
  let offset : ℝ := Real.exp (d ^ 2 / (2 * σ ^ 2))
  have hoff_pos : 0 < offset := Real.exp_pos _
  obtain ⟨x, hx_pos, hx_gt⟩ := exp_mul_dominates_const ha (M * offset)
  refine ⟨x, hx_pos, ?_⟩
  rw [gaussShiftedLR_eq_exp_affine hσ, sub_eq_add_neg, Real.exp_add]
  have hinv : Real.exp (-(d ^ 2 / (2 * σ ^ 2))) = offset⁻¹ := by
    dsimp [offset]
    rw [Real.exp_neg]
  rw [hinv]
  calc
    M = (M * offset) * offset⁻¹ := by field_simp [ne_of_gt hoff_pos]
    _ < Real.exp (d / σ ^ 2 * x) * offset⁻¹ :=
      mul_lt_mul_of_pos_right hx_gt (inv_pos.mpr hoff_pos)

/-- Even for a fixed bounded shift `d > 0`, the Gaussian shifted log-LR dominates every
constant `M : ℝ` (`μ_max = +∞`). -/
theorem gaussLogLR_unbounded {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) (M : ℝ) :
    ∃ x : ℝ, 0 < x ∧ M < Real.log (gaussShiftedLR σ d x) := by
  have ha : 0 < d / σ ^ 2 := by positivity
  let x : ℝ := (max M 0 + d ^ 2 / (2 * σ ^ 2) + 1) / (d / σ ^ 2)
  refine ⟨x, div_pos (by positivity) ha, ?_⟩
  rw [gaussLogLR_eq_affine hσ]
  have hmul : (d / σ ^ 2) * x = max M 0 + d ^ 2 / (2 * σ ^ 2) + 1 := by
    dsimp [x]
    field_simp [ne_of_gt ha]
  linarith [le_max_left M 0]

/-- Tail-regime dichotomy: under a bounded shift `d ∈ (0, D]`, the Student-`t_ν` shifted LR
is uniformly bounded across all `x ∈ ℝ`, whereas the Gaussian shifted LR is unbounded. -/
theorem studentT_vs_gaussian_dichotomy {c p σ d D : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hσ : 0 < σ) (hd : 0 < d) (hD : d ≤ D) :
    (∀ x : ℝ, shiftedLR c p x d ≤ lrBoundExact c D p) ∧
    (∀ M : ℝ, ∃ x : ℝ, 0 < x ∧ M < gaussShiftedLR σ d x) :=
  ⟨fun x => shiftedLR_le_lrBoundExact hc (le_trans (le_of_lt hd) hD) hp
      (by simpa [abs_of_pos hd] using hD),
   fun M => gaussShiftedLR_unbounded hσ hd M⟩

/-! ## Section 4: Concrete Semantic Witnesses (over `ℝ` / `ℚ`) -/

/-- Witness 1 (Pythagorean triple `3-4-5`): exact rational attainment at `c = 4, D = 3, x* = 1`.
Here `D² + 4 c = 9 + 16 = 25 = 5²`, `λ = 3`, and `qBoundExact 4 3 = 4 = quadRatio 4 1 3`. -/
theorem witness_pythagorean_exact_attainment :
    lambdaExact 4 3 = 3 ∧
    qBoundExact 4 3 = 4 ∧
    quadRatio 4 1 3 = 4 ∧
    quadRatio 4 1 3 = qBoundExact 4 3 := by
  have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 + 4 * 4) = 5 := by
    have : (3 : ℝ) ^ 2 + 4 * 4 = 5 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hlam : lambdaExact 4 3 = 3 := by
    unfold lambdaExact
    rw [hsqrt]
    norm_num
  have hqb : qBoundExact 4 3 = 4 := by
    unfold qBoundExact
    rw [hlam]
    norm_num
  have hqr : quadRatio 4 1 3 = 4 := by
    unfold quadRatio
    norm_num
  exact ⟨hlam, hqb, hqr, by rw [hqr, hqb]⟩

/-- Witness 2 (Student-`t_5` with `c = 5, p = 3, D = 1`): exact evaluation at `x = 1, d = 1`
gives `(3/2)³ = 27/8`, strictly below the uniform bound `lrBoundExact 5 1 3 < 4`. -/
theorem witness_student_t5_finite_bound :
    shiftedLR 5 3 1 1 = (27 : ℝ) / 8 ∧
    shiftedLR 5 3 1 1 ≤ lrBoundExact 5 1 3 ∧
    lrBoundExact 5 1 3 < 4 := by
  have heval : shiftedLR 5 3 1 1 = (27 : ℝ) / 8 := by
    unfold shiftedLR quadRatio
    have hq : (1 + (1 + 1 : ℝ) ^ 2 / 5) / (1 + 1 ^ 2 / 5) = (3 : ℝ) / 2 := by norm_num
    rw [hq]
    norm_num
  have hle : shiftedLR 5 3 1 1 ≤ lrBoundExact 5 1 3 :=
    shiftedLR_le_lrBoundExact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlt : lrBoundExact 5 1 3 < 4 := by
    unfold lrBoundExact qBoundExact lambdaExact
    have hsqrt_le : Real.sqrt ((1 : ℝ) ^ 2 + 4 * 5) < (4.6 : ℝ) := by
      rw [show (1 : ℝ) ^ 2 + 4 * 5 = 21 by norm_num]
      calc
        Real.sqrt 21 < Real.sqrt ((4.6 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 4.6 := Real.sqrt_sq (by norm_num)
    have hbase_lt : (1 : ℝ) + (1 ^ 2 + 1 * Real.sqrt (1 ^ 2 + 4 * 5)) / (2 * 5) < 1.56 := by
      linarith
    have hpow :
        ((1 : ℝ) + (1 ^ 2 + 1 * Real.sqrt (1 ^ 2 + 4 * 5)) / (2 * 5)) ^ (3 : ℝ) <
          (1.56 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hbase_lt (by norm_num)
    have hnum : (1.56 : ℝ) ^ (3 : ℝ) < 4 := by
      norm_num
    linarith
  exact ⟨heval, hle, hlt⟩

/-- Witness 3 (Monotonicity in `D` and `B_feas` positivity): for `c = 4, p = 2, G = 1`,
`qBoundExact 4 0 < qBoundExact 4 3`, `0 < logLRMax 4 3 2`, and `0 < B_feas_finite 1 4 3 2`. -/
theorem witness_monotonicity_and_bfeas :
    qBoundExact 4 0 < qBoundExact 4 3 ∧
    0 < logLRMax 4 3 2 ∧
    0 < B_feas_finite 1 4 3 2 :=
  ⟨qBoundExact_strictMono_D (by norm_num) (by norm_num) (by norm_num),
   logLRMax_pos (by norm_num) (by norm_num) (by norm_num),
   B_feas_finite_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Witness 4 (Tiny bounded shift `d = 1/100` contrast): Gaussian shifted LR exceeds `10⁶`
while Student-`t_5` (`c = 5, p = 3, D = 1/100`) stays uniformly below `2`. -/
theorem witness_tiny_shift_gaussian_contrast :
    (∀ x : ℝ, shiftedLR 5 3 x ((1 : ℝ) / 100) < 2) ∧
    (∃ x : ℝ, 0 < x ∧ (1000000 : ℝ) < gaussShiftedLR 1 ((1 : ℝ) / 100) x) := by
  refine ⟨?_, gaussShiftedLR_unbounded (by norm_num) (by norm_num) 1000000⟩
  intro x
  have h1 : shiftedLR 5 3 x ((1 : ℝ) / 100) ≤ lrBoundExact 5 ((1 : ℝ) / 100) 3 :=
    shiftedLR_le_lrBoundExact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : lrBoundExact 5 ((1 : ℝ) / 100) 3 < 2 := by
    have hq_le : qBoundExact 5 ((1 : ℝ) / 100) ≤ qBoundSimple 5 ((1 : ℝ) / 100) :=
      qBoundExact_le_qBoundSimple (by norm_num) (by norm_num)
    have hsc : (2 : ℝ) < Real.sqrt 5 := by
      calc
        (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsimple_lt : qBoundSimple 5 ((1 : ℝ) / 100) < 1.1 := by
      unfold qBoundSimple
      have hdiv : ((1 : ℝ) / 100) / Real.sqrt 5 < (1 : ℝ) / 200 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hbase_lt : qBoundExact 5 ((1 : ℝ) / 100) < 1.1 := lt_of_le_of_lt hq_le hsimple_lt
    unfold lrBoundExact
    have hpow := Real.rpow_lt_rpow (le_of_lt (qBoundExact_pos (by norm_num) (by norm_num)))
      hbase_lt (by norm_num : (0 : ℝ) < 3)
    have hnum : (1.1 : ℝ) ^ (3 : ℝ) < 2 := by norm_num
    linarith
  exact lt_of_le_of_lt h1 h2

/-- Witness 5 (Rational arithmetic check over `ℚ`): exact Pythagorean ratio
`(1 + (1 + 3)² / 4) / (1 + 1² / 4) = 4` and Student-`t_5` sample `(9/6)³ = 27/8`. -/
theorem witness_rat_checks :
    ((1 + ((1 : ℚ) + 3) ^ 2 / 4) / (1 + (1 : ℚ) ^ 2 / 4) = 4) ∧
    (((1 + ((1 : ℚ) + 1) ^ 2 / 5) / (1 + (1 : ℚ) ^ 2 / 5)) ^ 3 = 27 / 8) := by
  constructor <;> norm_num

end PathGatedFinite
end Wave69
