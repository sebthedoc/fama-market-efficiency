import Mathlib

set_option autoImplicit false

/-!
# Finite-Horizon Exponential Boundary-Layer Margin Core (Lean Module #40)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the exact algebraic
exponential-decay boundary-layer margin core of `wave90-t4p-h2-finiteh/W90_H2_FINITEH.md`:

1. **Monotone Exponential Boundary-Layer Decay `exp(-a H / 2)`:**
   - Definitions `decay a H := Real.exp (-a * H / 2)`, `tailErr C a H := C * decay a H`,
     and `effMargin margin C a H := -margin + tailErr C a H`.
   - Strict positivity, strict antitonicity in `H` (for `a > 0`) and in `a` (for `H > 0`),
     semigroup identity `decay a (H₁ + H₂) = decay a H₁ * decay a H₂`,
     buffer-length identity `decay a (2 * L) = Real.exp (-a * L)`,
     energy-rate squaring identity `decay (2 * a) H = (decay a H) ^ 2`,
     and asymptotic limit `decay a H → 0` as `H → +∞`.

2. **Exact Sufficiency Equivalence & Monotone Margin Preservation:**
   - Core exact equivalence (`tailErr_lt_margin_iff`):
     for `C > 0`, `margin > 0`, `a > 0`, and any `H : ℝ`,
     `C * Real.exp (-a * H / 2) < margin ↔ H > (2 / a) * Real.log (C / margin)`.
   - Equivalent buffer-length form (`L = H / 2`), weak threshold form (`≤ ↔ ≥`),
     and outer-deterrence form `effMargin margin C a H < 0 ↔ H > (2 / a) * Real.log (C / margin)`.
   - Regime C (`O(exp(-2 a L)) = O(exp(-a H))`) exact equivalence and strict horizon improvement
     `H₀_energy < H₀_amplitude` whenever `C > margin > 0` and `a > 0`.
   - Monotone preservation: once certified at `H_cert`, strict negativity holds for ALL `H ≥ H_cert`.

3. **Fast-vs-Slow Mode Dominance & Bi-Exponential Tail Energies:**
   - Strict dominance `Real.exp (-d_v * L) < Real.exp (-a * L)` for `d_v > a` and `L > 0`,
     exact suppression ratio `exp(-d_v L) / exp(-a L) = exp(-(d_v - a) L) < 1`,
     and squared-mode dominance `Real.exp (-2 * d_v * L) < Real.exp (-2 * a * L)`.
   - Bi-exponential tail energy `biExpEnergy w_s w_f a d_v L`, normalized tail energy
     `normTailEnergy`, strict antitonicity in `L`, exact slow-mode upper bound
     `normTailEnergy < exp(-2 a L)`, and Cauchy–Schwarz `epsCov` / `epsVar` bounds.
   - Unbuffered Cesàro time-average kernel `cesaroAvg lam H = (1 - exp(-2 lam H)) / (2 lam H)`
     and proof that exponential interior buffering strictly beats the `1 / (2 lam L)` Cesàro bound.

4. **Origin Curvature & Excluded Local Ball Radius:**
   - `rLoc lam_min delta_D := Real.sqrt (2 * delta_D / lam_min)`.
   - Exact quadratic dominance `r > rLoc lam_min delta_D → delta_D < (1 / 2) * lam_min * r ^ 2`
     and monotonicity of `rLoc` in `delta_D`.

5. **Exact Witness 5 Rational Semantic Witnesses (`wave90-t4p-h2-finiteh/`):**
   - Exact stationary identity `d_v = Σ / v - a = 47 / 10` (`4.7`),
     OU stationary variance `Σ / (2 a) = 5 / 3`, spectral gap `d_v - a = 22 / 5` (`4.4 > 0`).
   - Exact baseline filter kernel energy split: `l_v² / (2 a) = 22 / 15` (`94%`),
     `l_v² / (2 d_v) = 22 / 235` (`6%`), total `100%`.
   - Exact fast-vs-slow mode dominance at Witness 5 and `> 10^142` suppression at `H = 149` (`L = 74.5`).
   - Exact Witness 5 Hessian sign & Wave 83 Step 3B consistency checks.
   - Exact Regime A certification at `H = 149` (`effMargin < 0`), sharpness at `H = 148`
     (`effMargin > 0`), and unconditional preservation for ALL `H ≥ 149`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.FiniteHorizonH2

/-! ## Section 1: Monotone Exponential Boundary-Layer Decay -/

/-- Interior-buffer exponential decay factor `exp(-a H / 2)` for horizon `H` (buffer `L = H / 2`). -/
noncomputable def decay (a H : ℝ) : ℝ :=
  Real.exp (-a * H / 2)

/-- Boundary-layer amplitude tail error `C * exp(-a H / 2)`. -/
noncomputable def tailErr (C a H : ℝ) : ℝ :=
  C * decay a H

/-- Effective outer deterrence upper bound `-margin + C * exp(-a H / 2)`. -/
noncomputable def effMargin (margin C a H : ℝ) : ℝ :=
  -margin + tailErr C a H

/-- Strict positivity of `decay a H`. -/
theorem decay_pos (a H : ℝ) : 0 < decay a H :=
  Real.exp_pos (-a * H / 2)

/-- Strict positivity of `tailErr C a H` when `C > 0`. -/
theorem tailErr_pos {C : ℝ} (hC : 0 < C) (a H : ℝ) : 0 < tailErr C a H :=
  mul_pos hC (decay_pos a H)

/-- Normalization at zero horizon: `decay a 0 = 1`. -/
@[simp]
theorem decay_zero (a : ℝ) : decay a 0 = 1 := by
  simp [decay]

/-- Buffer-length rewriting identity: `decay a (2 * L) = exp(-a * L)`. -/
theorem decay_two_mul (a L : ℝ) : decay a (2 * L) = Real.exp (-a * L) := by
  unfold decay
  congr 1
  ring

/-- Semigroup identity across horizons: `decay a (H₁ + H₂) = decay a H₁ * decay a H₂`. -/
theorem decay_add (a H₁ H₂ : ℝ) : decay a (H₁ + H₂) = decay a H₁ * decay a H₂ := by
  unfold decay
  rw [← Real.exp_add]
  congr 1
  ring

/-- Energy-rate squaring relation: `decay (2 * a) H = (decay a H) ^ 2`. -/
theorem decay_double_rate (a H : ℝ) : decay (2 * a) H = (decay a H) ^ 2 := by
  unfold decay
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Strict monotone decay in horizon `H` for any positive decay rate `a > 0`. -/
theorem decay_strictAnti_H {a : ℝ} (ha : 0 < a) : StrictAnti (decay a) := by
  intro H₁ H₂ hlt
  unfold decay
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Monotone (weak) decay in horizon `H` for `a > 0`. -/
theorem decay_le_of_le {a H₁ H₂ : ℝ} (ha : 0 < a) (hle : H₁ ≤ H₂) :
    decay a H₂ ≤ decay a H₁ :=
  (decay_strictAnti_H ha).antitone hle

/-- Strict antitonicity of `decay` in the rate parameter `a` for any positive horizon `H > 0`. -/
theorem decay_strictAnti_rate {a₁ a₂ H : ℝ} (hH : 0 < H) (hlt : a₁ < a₂) :
    decay a₂ H < decay a₁ H := by
  unfold decay
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Strict monotone decay of `tailErr C a H` in `H` when `C > 0` and `a > 0`. -/
theorem tailErr_strictAnti_H {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    StrictAnti (tailErr C a) := by
  intro H₁ H₂ hlt
  exact mul_lt_mul_of_pos_left (decay_strictAnti_H ha hlt) hC

/-- Weak monotone decay of `tailErr C a H` in `H` when `C ≥ 0` and `a > 0`. -/
theorem tailErr_le_of_le {C a H₁ H₂ : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hle : H₁ ≤ H₂) :
    tailErr C a H₂ ≤ tailErr C a H₁ :=
  mul_le_mul_of_nonneg_left (decay_le_of_le ha hle) hC

/-- Strict monotone decrease of `effMargin margin C a H` in `H` when `C > 0` and `a > 0`. -/
theorem effMargin_strictAnti_H {margin C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    StrictAnti (effMargin margin C a) := by
  intro H₁ H₂ hlt
  unfold effMargin
  linarith [tailErr_strictAnti_H hC ha hlt]

/-- Weak monotone decrease of `effMargin margin C a H` in `H` when `C ≥ 0` and `a > 0`. -/
theorem effMargin_le_of_le {margin C a H₁ H₂ : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hle : H₁ ≤ H₂) :
    effMargin margin C a H₂ ≤ effMargin margin C a H₁ := by
  unfold effMargin
  linarith [tailErr_le_of_le hC ha hle]

/-- Boundary-layer decay vanishes as `H → +∞` for any `a > 0`. -/
theorem decay_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (decay a) Filter.atTop (nhds 0) := by
  unfold decay
  refine Real.tendsto_exp_atBot.comp ?_
  have hneg : -a / 2 < 0 := by linarith
  have h_eq : (fun H : ℝ => -a * H / 2) = fun H => (-a / 2) * H := by
    ext H; ring
  rw [h_eq]
  exact Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id

/-- Effective outer deterrence bound converges to `-margin` as `H → +∞`. -/
theorem effMargin_tendsto_neg_margin {margin C a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (effMargin margin C a) Filter.atTop (nhds (-margin)) := by
  unfold effMargin tailErr
  have h := (decay_tendsto_zero ha).const_mul C
  simpa using h.const_add (-margin)

/-! ## Section 2: Exact Sufficiency Equivalence & Monotone Preservation -/

/-- Exact sufficiency equivalence for the exponential boundary-layer tail bound:
    `C * exp(-a H / 2) < margin ↔ H > (2 / a) * log(C / margin)`. -/
theorem tailErr_lt_margin_iff {C margin a : ℝ}
    (hC : 0 < C) (hm : 0 < margin) (ha : 0 < a) (H : ℝ) :
    tailErr C a H < margin ↔ H > (2 / a) * Real.log (C / margin) := by
  unfold tailErr decay
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hdiv_pos : 0 < C / margin := div_pos hC hm
  constructor
  · intro h
    have h1 : Real.exp (-a * H / 2) < margin / C := by
      exact (lt_div_iff₀' hC).mpr h
    have h2 : -a * H / 2 < Real.log (margin / C) := by
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    rw [Real.log_div (ne_of_gt hm) (ne_of_gt hC)] at h2
    have h3 : Real.log (C / margin) < a * H / 2 := by
      rw [Real.log_div (ne_of_gt hC) (ne_of_gt hm)]
      linarith
    have h4 : (2 / a) * Real.log (C / margin) < (2 / a) * (a * H / 2) :=
      mul_lt_mul_of_pos_left h3 (by positivity)
    have hsimp : (2 / a) * (a * H / 2) = H := by field_simp [ha_ne]
    linarith
  · intro h
    have h1 : (2 / a) * Real.log (C / margin) < H := h
    have h2 : Real.log (C / margin) < a * H / 2 := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < a / 2)
      have hsimp : (a / 2) * ((2 / a) * Real.log (C / margin)) = Real.log (C / margin) := by
        field_simp [ha_ne]
      linarith
    have h3 : -a * H / 2 < Real.log (margin / C) := by
      rw [Real.log_div (ne_of_gt hm) (ne_of_gt hC)]
      rw [Real.log_div (ne_of_gt hC) (ne_of_gt hm)] at h2
      linarith
    have h4 : Real.exp (-a * H / 2) < margin / C := by
      have := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_log (div_pos hm hC)] at this
    exact (lt_div_iff₀' hC).mp h4

/-- Weak threshold equivalence:
    `C * exp(-a H / 2) ≤ margin ↔ H ≥ (2 / a) * log(C / margin)`. -/
theorem tailErr_le_margin_iff {C margin a : ℝ}
    (hC : 0 < C) (hm : 0 < margin) (ha : 0 < a) (H : ℝ) :
    tailErr C a H ≤ margin ↔ H ≥ (2 / a) * Real.log (C / margin) := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : ¬ tailErr C a H < margin := by
      intro htail
      have := (tailErr_lt_margin_iff hC hm ha H).mp htail
      linarith
    have heq : tailErr C a H = margin := le_antisymm h (le_of_not_gt this)
    -- If H < threshold then strict antitonicity contradicts tailErr = margin.
    have hmid : H < (2 / a) * Real.log (C / margin) := hlt
    have hrev : tailErr C a ((2 / a) * Real.log (C / margin)) < tailErr C a H :=
      tailErr_strictAnti_H hC ha hmid
    have hthresh : tailErr C a ((2 / a) * Real.log (C / margin)) = margin := by
      unfold tailErr decay
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have harg : -a * ((2 / a) * Real.log (C / margin)) / 2 = Real.log (margin / C) := by
        rw [Real.log_div (ne_of_gt hm) (ne_of_gt hC), Real.log_div (ne_of_gt hC) (ne_of_gt hm)]
        field_simp [ha_ne]
        ring
      rw [harg, Real.exp_log (div_pos hm hC)]
      field_simp [ne_of_gt hC]
    linarith
  · intro h
    by_contra hgt
    push Not at hgt
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hthresh : tailErr C a ((2 / a) * Real.log (C / margin)) = margin := by
      unfold tailErr decay
      have harg : -a * ((2 / a) * Real.log (C / margin)) / 2 = Real.log (margin / C) := by
        rw [Real.log_div (ne_of_gt hm) (ne_of_gt hC), Real.log_div (ne_of_gt hC) (ne_of_gt hm)]
        field_simp [ha_ne]
        ring
      rw [harg, Real.exp_log (div_pos hm hC)]
      field_simp [ne_of_gt hC]
    have hle : tailErr C a H ≤ tailErr C a ((2 / a) * Real.log (C / margin)) :=
      tailErr_le_of_le (le_of_lt hC) ha h
    linarith

/-- Buffer-length form (`L = H / 2`):
    `C * exp(-a L) < margin ↔ L > (1 / a) * log(C / margin)`. -/
theorem buffer_lt_margin_iff {C margin a : ℝ}
    (hC : 0 < C) (hm : 0 < margin) (ha : 0 < a) (L : ℝ) :
    C * Real.exp (-a * L) < margin ↔ L > (1 / a) * Real.log (C / margin) := by
  have h := tailErr_lt_margin_iff hC hm ha (2 * L)
  have heq : tailErr C a (2 * L) = C * Real.exp (-a * L) := by
    unfold tailErr; rw [decay_two_mul]
  rw [heq] at h
  rw [h]
  have ha_ne : a ≠ 0 := ne_of_gt ha
  constructor <;> intro hL
  · have : 2 * L > 2 * ((1 / a) * Real.log (C / margin)) := by
      convert hL using 1; ring
    linarith
  · have : 2 * L > 2 * ((1 / a) * Real.log (C / margin)) := by linarith
    convert this using 1; ring

/-- Outer deterrence negativity equivalence:
    `effMargin margin C a H < 0 ↔ H > (2 / a) * log(C / margin)`. -/
theorem effMargin_lt_zero_iff {C margin a : ℝ}
    (hC : 0 < C) (hm : 0 < margin) (ha : 0 < a) (H : ℝ) :
    effMargin margin C a H < 0 ↔ H > (2 / a) * Real.log (C / margin) := by
  unfold effMargin
  constructor
  · intro h
    exact (tailErr_lt_margin_iff hC hm ha H).mp (by linarith)
  · intro h
    linarith [(tailErr_lt_margin_iff hC hm ha H).mpr h]

/-- Regime C (score `L²`-energy `O(exp(-2 a L)) = O(exp(-a H))`) exact sufficiency equivalence. -/
theorem energy_lt_margin_iff {C margin a : ℝ}
    (hC : 0 < C) (hm : 0 < margin) (ha : 0 < a) (H : ℝ) :
    C * Real.exp (-a * H) < margin ↔ H > (1 / a) * Real.log (C / margin) :=
  buffer_lt_margin_iff hC hm ha H

/-- Strict horizon reduction from amplitude decay (`O(exp(-a L))`) to energy decay (`O(exp(-2 a L))`). -/
theorem energy_threshold_lt_amplitude_threshold {C margin a : ℝ}
    (hCm : margin < C) (hm : 0 < margin) (ha : 0 < a) :
    (1 / a) * Real.log (C / margin) < (2 / a) * Real.log (C / margin) := by
  have hlog : 0 < Real.log (C / margin) := Real.log_pos ((one_lt_div hm).mpr hCm)
  have hinv : 0 < 1 / a := div_pos one_pos ha
  have h2 : (2 / a) * Real.log (C / margin) = 2 * ((1 / a) * Real.log (C / margin)) := by ring
  rw [h2]
  linarith [mul_pos hinv hlog]

/-- Monotone preservation: once `tailErr < margin` holds at `H_cert`, it holds for ALL `H ≥ H_cert`. -/
theorem tailErr_lt_margin_of_ge {C margin a H_cert H : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hcert : tailErr C a H_cert < margin) (hge : H_cert ≤ H) :
    tailErr C a H < margin :=
  lt_of_le_of_lt (tailErr_le_of_le hC ha hge) hcert

/-- Monotone preservation of outer deterrence negativity for ALL `H ≥ H_cert`. -/
theorem effMargin_neg_of_ge {C margin a H_cert H : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hcert : effMargin margin C a H_cert < 0) (hge : H_cert ≤ H) :
    effMargin margin C a H < 0 :=
  lt_of_le_of_lt (effMargin_le_of_le hC ha hge) hcert

/-- Preservation directly from exceeding the exact log-threshold horizon. -/
theorem effMargin_neg_of_gt_threshold {C margin a H_cert H : ℝ}
    (hC : 0 < C) (hm : 0 < margin) (ha : 0 < a)
    (hthresh : (2 / a) * Real.log (C / margin) < H_cert) (hge : H_cert ≤ H) :
    effMargin margin C a H < 0 :=
  (effMargin_lt_zero_iff hC hm ha H).mpr (lt_of_lt_of_le hthresh hge)

/-! ## Section 3: Fast-vs-Slow Mode Dominance & Bi-Exponential Tail Energies -/

/-- Exact fast-vs-slow mode dominance: `exp(-d_v L) < exp(-a L)` for `d_v > a` and `L > 0`. -/
theorem fast_lt_slow {a d_v L : ℝ} (hd : a < d_v) (hL : 0 < L) :
    Real.exp (-d_v * L) < Real.exp (-a * L) :=
  Real.exp_lt_exp.mpr (by nlinarith)

/-- Exact squared-mode dominance for energy tails: `exp(-2 d_v L) < exp(-2 a L)` for `d_v > a`, `L > 0`. -/
theorem fast_sq_lt_slow_sq {a d_v L : ℝ} (hd : a < d_v) (hL : 0 < L) :
    Real.exp (-2 * d_v * L) < Real.exp (-2 * a * L) :=
  Real.exp_lt_exp.mpr (by nlinarith)

/-- Exact ratio identity quantifying fast-mode suppression relative to the slow OU mode. -/
theorem fast_div_slow_eq (a d_v L : ℝ) :
    Real.exp (-d_v * L) / Real.exp (-a * L) = Real.exp (-(d_v - a) * L) := by
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Strict suppression ratio `< 1` for `d_v > a` and `L > 0`. -/
theorem fast_div_slow_lt_one {a d_v L : ℝ} (hd : a < d_v) (hL : 0 < L) :
    Real.exp (-d_v * L) / Real.exp (-a * L) < 1 := by
  rw [fast_div_slow_eq]
  exact Real.exp_lt_one_iff.mpr (by nlinarith)

/-- Two-sided bi-exponential kernel tail energy `w_s * exp(-2 a L) + w_f * exp(-2 d_v L)`. -/
noncomputable def biExpEnergy (w_s w_f a d_v L : ℝ) : ℝ :=
  w_s * Real.exp (-2 * a * L) + w_f * Real.exp (-2 * d_v * L)

/-- Normalized tail energy ratio `ε_norm(L) = biExpEnergy(L) / (w_s + w_f)`. -/
noncomputable def normTailEnergy (w_s w_f a d_v L : ℝ) : ℝ :=
  biExpEnergy w_s w_f a d_v L / (w_s + w_f)

/-- Nonnegativity of bi-exponential tail energy when weights are nonnegative. -/
theorem biExpEnergy_nonneg {w_s w_f : ℝ} (hws : 0 ≤ w_s) (hwf : 0 ≤ w_f) (a d_v L : ℝ) :
    0 ≤ biExpEnergy w_s w_f a d_v L := by
  unfold biExpEnergy
  positivity

/-- Normalization at zero buffer: `normTailEnergy w_s w_f a d_v 0 = 1`. -/
theorem normTailEnergy_zero {w_s w_f : ℝ} (hsum : w_s + w_f ≠ 0) (a d_v : ℝ) :
    normTailEnergy w_s w_f a d_v 0 = 1 := by
  unfold normTailEnergy biExpEnergy
  simp [div_self hsum]

/-- Strict antitonicity of `biExpEnergy` in buffer length `L` when `0 < a < d_v`. -/
theorem biExpEnergy_strictAnti_L {w_s w_f a d_v : ℝ}
    (hws : 0 ≤ w_s) (hwf : 0 < w_f) (ha : 0 < a) (hd : a < d_v) :
    StrictAnti (biExpEnergy w_s w_f a d_v) := by
  intro L₁ L₂ hlt
  unfold biExpEnergy
  have h1 : Real.exp (-2 * a * L₂) ≤ Real.exp (-2 * a * L₁) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-2 * d_v * L₂) < Real.exp (-2 * d_v * L₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hm1 : w_s * Real.exp (-2 * a * L₂) ≤ w_s * Real.exp (-2 * a * L₁) :=
    mul_le_mul_of_nonneg_left h1 hws
  have hm2 : w_f * Real.exp (-2 * d_v * L₂) < w_f * Real.exp (-2 * d_v * L₁) :=
    mul_lt_mul_of_pos_left h2 hwf
  linarith

/-- Sharp slow-mode upper bound on `biExpEnergy` (replacing fast rate `d_v` by slow rate `a`). -/
theorem biExpEnergy_le_slow {w_s w_f a d_v L : ℝ}
    (hwf : 0 ≤ w_f) (hd : a ≤ d_v) (hL : 0 ≤ L) :
    biExpEnergy w_s w_f a d_v L ≤ (w_s + w_f) * Real.exp (-2 * a * L) := by
  unfold biExpEnergy
  have h : Real.exp (-2 * d_v * L) ≤ Real.exp (-2 * a * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hm : w_f * Real.exp (-2 * d_v * L) ≤ w_f * Real.exp (-2 * a * L) :=
    mul_le_mul_of_nonneg_left h hwf
  linarith

/-- Strict slow-mode upper bound on `normTailEnergy`: `ε_norm(L) < exp(-2 a L)`. -/
theorem normTailEnergy_lt_slow {w_s w_f a d_v L : ℝ}
    (hws : 0 ≤ w_s) (hwf : 0 < w_f) (hd : a < d_v) (hL : 0 < L) :
    normTailEnergy w_s w_f a d_v L < Real.exp (-2 * a * L) := by
  unfold normTailEnergy biExpEnergy
  have hsum : 0 < w_s + w_f := by linarith
  have hfast : w_f * Real.exp (-2 * d_v * L) < w_f * Real.exp (-2 * a * L) :=
    mul_lt_mul_of_pos_left (fast_sq_lt_slow_sq hd hL) hwf
  rw [div_lt_iff₀ hsum]
  linarith

/-- Cauchy–Schwarz covariance perturbation bound `M_Δ * √ε_norm`. -/
noncomputable def epsCov (M_Delta eps_norm : ℝ) : ℝ :=
  M_Delta * Real.sqrt eps_norm

/-- Cauchy–Schwarz variance perturbation bound `2 M_Δ * k_tail + k_tail²`. -/
noncomputable def epsVar (M_Delta k_tail : ℝ) : ℝ :=
  2 * M_Delta * k_tail + k_tail ^ 2

/-- Strict slow-mode amplitude bound on `epsCov`: `epsCov M_Δ (ε_norm(L)) < M_Δ * exp(-a L)`. -/
theorem epsCov_normTail_lt_slow {M_Delta w_s w_f a d_v L : ℝ}
    (hM : 0 < M_Delta) (hws : 0 ≤ w_s) (hwf : 0 < w_f) (hd : a < d_v) (hL : 0 < L) :
    epsCov M_Delta (normTailEnergy w_s w_f a d_v L) < M_Delta * Real.exp (-a * L) := by
  unfold epsCov
  have hnorm : normTailEnergy w_s w_f a d_v L < Real.exp (-2 * a * L) :=
    normTailEnergy_lt_slow hws hwf hd hL
  have hsq : Real.exp (-2 * a * L) = (Real.exp (-a * L)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsqrt : Real.sqrt (normTailEnergy w_s w_f a d_v L) < Real.exp (-a * L) := by
    rw [hsq] at hnorm
    calc Real.sqrt (normTailEnergy w_s w_f a d_v L)
        < Real.sqrt ((Real.exp (-a * L)) ^ 2) :=
          Real.sqrt_lt_sqrt (by
            unfold normTailEnergy
            exact div_nonneg (biExpEnergy_nonneg hws (le_of_lt hwf) a d_v L) (by linarith)) hnorm
      _ = Real.exp (-a * L) := Real.sqrt_sq (le_of_lt (Real.exp_pos _))
  exact mul_lt_mul_of_pos_left hsqrt hM

/-- Monotonicity of `epsVar` in the tail norm `k_tail ≥ 0` when `M_Δ ≥ 0`. -/
theorem epsVar_mono {M_Delta k₁ k₂ : ℝ} (hM : 0 ≤ M_Delta) (hk₁ : 0 ≤ k₁) (hle : k₁ ≤ k₂) :
    epsVar M_Delta k₁ ≤ epsVar M_Delta k₂ := by
  unfold epsVar
  have hsq : k₁ ^ 2 ≤ k₂ ^ 2 := by nlinarith
  nlinarith

/-- Unbuffered Cesàro `[0, H]` time-average kernel `(1 - exp(-2 λ H)) / (2 λ H)`. -/
noncomputable def cesaroAvg (lam H : ℝ) : ℝ :=
  (1 - Real.exp (-2 * lam * H)) / (2 * lam * H)

/-- Strict positivity of the unbuffered Cesàro average kernel for `λ > 0`, `H > 0`. -/
theorem cesaroAvg_pos {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) :
    0 < cesaroAvg lam H := by
  unfold cesaroAvg
  have hnum : 0 < 1 - Real.exp (-2 * lam * H) := by
    linarith [Real.exp_lt_one_iff.mpr (show -2 * lam * H < 0 by nlinarith)]
  exact div_pos hnum (by positivity)

/-- Upper bound `cesaroAvg λ H < 1 / (2 λ H)` for `λ > 0`, `H > 0`. -/
theorem cesaroAvg_lt_inv {lam H : ℝ} (hlam : 0 < lam) (hH : 0 < H) :
    cesaroAvg lam H < 1 / (2 * lam * H) := by
  unfold cesaroAvg
  exact div_lt_div_of_pos_right (by linarith [Real.exp_pos (-2 * lam * H)]) (by positivity)

/-- Interior exponential buffering strictly beats the algebraic `1 / (2 λ L)` tail rate. -/
theorem exp_lt_inv_two_mul {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    Real.exp (-2 * lam * L) < 1 / (2 * lam * L) := by
  have hx : 0 < 2 * lam * L := by positivity
  have h1 : 2 * lam * L < Real.exp (2 * lam * L) := by
    linarith [Real.add_one_lt_exp (ne_of_gt hx)]
  have hinv : Real.exp (-(2 * lam * L)) = (Real.exp (2 * lam * L))⁻¹ := Real.exp_neg _
  have hneg : -2 * lam * L = -(2 * lam * L) := by ring
  rw [hneg, hinv, one_div]
  exact inv_strictAnti₀ hx h1

/-! ## Section 4: Origin Curvature & Local Excluded Ball Radius -/

/-- Radius `r_loc = √(2 δD / λ_min)` outside which origin quadratic curvature dominates `δD`. -/
noncomputable def rLoc (lam_min delta_D : ℝ) : ℝ :=
  Real.sqrt (2 * delta_D / lam_min)

/-- Exact quadratic curvature dominance outside the ball of radius `rLoc lam_min delta_D`. -/
theorem curvature_dominates_of_gt_rLoc {lam_min delta_D r : ℝ}
    (hlam : 0 < lam_min) (hd : 0 ≤ delta_D)
    (hgt : rLoc lam_min delta_D < r) :
    delta_D < (1 / 2) * lam_min * r ^ 2 := by
  unfold rLoc at hgt
  have hsq_nonneg : 0 ≤ 2 * delta_D / lam_min := by positivity
  have hsq : 2 * delta_D / lam_min < r ^ 2 := by
    have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hgt
    rw [Real.mul_self_sqrt hsq_nonneg, ← sq] at this
    exact this
  have hmul : 2 * delta_D < lam_min * r ^ 2 := by
    linarith [(div_lt_iff₀ hlam).mp hsq]
  linarith

/-- Monotonicity of `rLoc` in the perturbation bound `δD` (smaller error gives smaller ball). -/
theorem rLoc_mono {lam_min d₁ d₂ : ℝ} (hlam : 0 < lam_min) (hle : d₁ ≤ d₂) :
    rLoc lam_min d₁ ≤ rLoc lam_min d₂ := by
  unfold rLoc
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlam))

/-! ## Section 5: Exact Witness 5 Rational Semantic Witnesses (`wave90-t4p-h2-finiteh/`) -/

/-- Witness 5 slow OU rate `a = 0.3`. -/
noncomputable def a_W5 : ℝ := 3 / 10

/-- Witness 5 fast Kalman-Bucy innovation rate `d_v = 4.7`. -/
noncomputable def d_v_W5 : ℝ := 47 / 10

/-- Witness 5 exogenous signal variance parameter `Σ = 1`. -/
def Sigma_W5 : ℝ := 1

/-- Witness 5 stationary estimation error variance `v = 0.20`. -/
noncomputable def v_W5 : ℝ := 1 / 5

/-- Witness 5 Wave 83 outer certified margin slack `m_outer = 7.503043057 × 10⁻⁹`. -/
noncomputable def margin_W5 : ℝ := 7503043057 / 10 ^ 18

/-- Witness 5 Regime A leading slow-mode amplitude constant `C_amp = 33.697712407`. -/
noncomputable def C_amp_W5 : ℝ := 33697712407 / 10 ^ 9

/-- Witness 5 exact origin minimum curvature `λ_min(-H) = 159.197701674776037`. -/
noncomputable def lam_min_W5 : ℝ := 159197701674776037 / 10 ^ 15

/-- Witness 5 Regime A certified integer horizon `H_0^cert = 149`. -/
def H0_cert_A : ℝ := 149

/-- Witness 5 exact identity `d_v = Σ / v - a = 47 / 10`. -/
theorem witness5_dv_identity : Sigma_W5 / v_W5 - a_W5 = d_v_W5 := by
  unfold Sigma_W5 v_W5 a_W5 d_v_W5; norm_num

/-- Witness 5 exact OU stationary variance `Σ / (2 a) = 5 / 3`. -/
theorem witness5_ou_var : Sigma_W5 / (2 * a_W5) = 5 / 3 := by
  unfold Sigma_W5 a_W5; norm_num

/-- Witness 5 exact positive spectral gap `d_v - a = 22 / 5 = 4.4 > 0`. -/
theorem witness5_spectral_gap : d_v_W5 - a_W5 = 22 / 5 ∧ a_W5 < d_v_W5 := by
  unfold d_v_W5 a_W5; constructor <;> norm_num

/-- Witness 5 exact baseline filter energy split: `l_v² = 22 / 25`, slow `94%`, fast `6%`. -/
theorem witness5_filter_energy_split :
    let lv_sq : ℝ := Sigma_W5 - 2 * a_W5 * v_W5
    let e_slow : ℝ := lv_sq / (2 * a_W5)
    let e_fast : ℝ := lv_sq / (2 * d_v_W5)
    lv_sq = 22 / 25 ∧
    e_slow = 22 / 15 ∧
    e_fast = 22 / 235 ∧
    e_slow / (e_slow + e_fast) = 47 / 50 ∧
    e_fast / (e_slow + e_fast) = 3 / 50 := by
  unfold Sigma_W5 a_W5 v_W5 d_v_W5
  norm_num

/-- Witness 5 exact origin Hessian consistency with Wave 83 Step 3B uniform bounds. -/
theorem witness5_hessian_checks :
    let H_LL : ℝ := -458735571697669669 / 10 ^ 15
    let H_LI : ℝ := -254211974892338465 / 10 ^ 15
    let H_II : ℝ := -374942469352144313 / 10 ^ 15
    let detH : ℝ := H_LL * H_II - H_LI ^ 2
    H_LL ≤ -2430413971 / 10 ^ 7 ∧
    H_II ≤ -3170106582 / 10 ^ 7 ∧
    H_LL + H_II < 0 ∧
    292250366 / 10 ^ 5 ≤ detH := by
  norm_num

/-- Witness 5 origin quadratic lower bound on corners of `[-0.001, 0.001]²`. -/
theorem witness5_origin_quad_corner :
    (1 / 2) * lam_min_W5 * (1 / 1000 : ℝ) ^ 2 = 795988508373880185 / 10 ^ 22 ∧
    (1 / 2) * lam_min_W5 * (1 / 1000 : ℝ) ^ 2 < 161382538992 / 10 ^ 15 := by
  unfold lam_min_W5
  constructor <;> norm_num

/-- Witness 5 fast-vs-slow mode dominance for every positive buffer `L > 0`. -/
theorem witness5_fast_lt_slow {L : ℝ} (hL : 0 < L) :
    Real.exp (-d_v_W5 * L) < Real.exp (-a_W5 * L) :=
  fast_lt_slow witness5_spectral_gap.2 hL

/-- Helper: elementary lower bound on `exp(x)` for `x ≥ 0` from the degree-2 Taylor polynomial. -/
private theorem exp_ge_quad {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem pow_lt_pow_real (n : ℕ) {x y : ℝ} (hxy : x < y) (hx : 0 ≤ x) (hn : n ≠ 0) :
    x ^ n < y ^ n := pow_lt_pow_left₀ hxy hx hn

private theorem inv_exp_lt_inv_factored (x : ℝ)
    (h : ((10 : ℝ) ^ 13) ^ 10 * (10 : ℝ) ^ 12 < Real.exp x) :
    Real.exp (-x) < 1 / (((10 : ℝ) ^ 13) ^ 10 * (10 : ℝ) ^ 12) := by
  rw [Real.exp_neg, one_div]
  have hpos : (0 : ℝ) < ((10 : ℝ) ^ 13) ^ 10 * (10 : ℝ) ^ 12 :=
    mul_pos (pow_pos (pow_pos (by norm_num) 13) 10) (pow_pos (by norm_num) 12)
  exact (inv_lt_inv₀ (Real.exp_pos x) hpos).mpr h

/-- Witness 5 fast-mode suppression at `H = 149` (`L = 74.5`):
    `exp(-d_v L) / exp(-a L) < 10⁻¹⁴²` (written in factored form `((10¹³)¹⁰ · 10²)⁻¹`, `13·10+12 = 142`). -/
theorem witness5_fast_suppression_149 :
    Real.exp (-d_v_W5 * (149 / 2)) / Real.exp (-a_W5 * (149 / 2)) <
      1 / (((10 : ℝ) ^ 13) ^ 10 * (10 : ℝ) ^ 12) := by
  rw [fast_div_slow_eq]
  have harg : -(d_v_W5 - a_W5) * (149 / 2) = -((327 : ℝ) + 4 / 5) := by
    unfold d_v_W5 a_W5; norm_num
  rw [harg]
  apply inv_exp_lt_inv_factored ((327 : ℝ) + 4 / 5)
  have he1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he08 : (2.12 : ℝ) ≤ Real.exp (4 / 5) := by
    have := exp_ge_quad (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    norm_num at this
    linarith
  have h10 : (22025 : ℝ) < Real.exp 10 := by
    have hnum : (22025 : ℝ) < (2.71828 : ℝ) ^ 10 := by norm_num
    have hpow : (2.71828 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_real 10 he1 (by norm_num) (by decide)
    have hre : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]; simp
    linarith
  have h320 : (22025 : ℝ) ^ 32 < Real.exp 320 := by
    have hpow : (22025 : ℝ) ^ 32 < (Real.exp 10) ^ 32 :=
      pow_lt_pow_real 32 h10 (by norm_num) (by decide)
    have hre : (Real.exp 10) ^ 32 = Real.exp 320 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h78 : (2323 : ℝ) < Real.exp ((7 : ℝ) + 4 / 5) := by
    have hnum : (2323 : ℝ) < (2.71828 : ℝ) ^ 7 * 2.12 := by norm_num
    have hpow : (2.71828 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_real 7 he1 (by norm_num) (by decide)
    have hprod : (2.71828 : ℝ) ^ 7 * 2.12 < (Real.exp 1) ^ 7 * Real.exp (4 / 5) :=
      calc (2.71828 : ℝ) ^ 7 * 2.12
          < (Real.exp 1) ^ 7 * 2.12 := mul_lt_mul_of_pos_right hpow (by norm_num)
        _ ≤ (Real.exp 1) ^ 7 * Real.exp (4 / 5) :=
            mul_le_mul_of_nonneg_left he08 (le_of_lt (pow_pos (Real.exp_pos 1) 7))
    have hre : (Real.exp 1) ^ 7 * Real.exp (4 / 5) = Real.exp ((7 : ℝ) + 4 / 5) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
    linarith
  have hre_add : Real.exp 320 * Real.exp ((7 : ℝ) + 4 / 5) = Real.exp ((327 : ℝ) + 4 / 5) := by
    rw [← Real.exp_add]; norm_num
  have hprod : (22025 : ℝ) ^ 32 * 2323 < Real.exp ((327 : ℝ) + 4 / 5) := by
    rw [← hre_add]
    exact mul_lt_mul'' h320 h78 (pow_nonneg (by norm_num) 32) (by norm_num)
  have hfact : ((10 : ℝ) ^ 13) ^ 10 * (10 : ℝ) ^ 12 < (22025 : ℝ) ^ 32 * 2323 := by
    have h3 : (10 : ℝ) ^ 13 < (22025 : ℝ) ^ 3 := by norm_num
    have h30 : ((10 : ℝ) ^ 13) ^ 10 < ((22025 : ℝ) ^ 3) ^ 10 :=
      pow_lt_pow_real 10 h3 (pow_nonneg (by norm_num) 13) (by decide)
    have hrem : (10 : ℝ) ^ 12 < (22025 : ℝ) ^ 2 * 2323 := by norm_num
    calc ((10 : ℝ) ^ 13) ^ 10 * (10 : ℝ) ^ 12
        < ((22025 : ℝ) ^ 3) ^ 10 * ((22025 : ℝ) ^ 2 * 2323) :=
          mul_lt_mul'' h30 hrem (pow_nonneg (pow_nonneg (by norm_num) 13) 10) (pow_nonneg (by norm_num) 12)
      _ = (22025 : ℝ) ^ 32 * 2323 := by ring
  exact lt_trans hfact hprod

/-- Witness 5 Regime A certification at `H = 149`: `effMargin < 0` (rigorous proof, no `native_decide`). -/
theorem witness5_regimeA_cert_149 :
    effMargin margin_W5 C_amp_W5 a_W5 H0_cert_A < 0 := by
  unfold effMargin tailErr decay margin_W5 C_amp_W5 a_W5 H0_cert_A
  have harg : -(3 / 10 : ℝ) * 149 / 2 = -((22 : ℝ) + 7 / 20) := by norm_num
  rw [harg, Real.exp_neg]
  have hsplit : Real.exp ((22 : ℝ) + 7 / 20) = (Real.exp 1) ^ 22 * Real.exp (7 / 20) := by
    rw [Real.exp_add, ← Real.exp_nat_mul]
    simp
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2.718 : ℝ) ^ 22 < (Real.exp 1) ^ 22 :=
    pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have he35 : (1.41125 : ℝ) ≤ Real.exp (7 / 20) := by
    have := exp_ge_quad (show (0 : ℝ) ≤ 7 / 20 by norm_num)
    norm_num at this
    linarith
  have hprod : (2.718 : ℝ) ^ 22 * 1.41125 < Real.exp ((22 : ℝ) + 7 / 20) := by
    rw [hsplit]
    calc (2.718 : ℝ) ^ 22 * 1.41125
        < (Real.exp 1) ^ 22 * 1.41125 := mul_lt_mul_of_pos_right hpow (by norm_num)
      _ ≤ (Real.exp 1) ^ 22 * Real.exp (7 / 20) :=
          mul_le_mul_of_nonneg_left he35 (le_of_lt (pow_pos (Real.exp_pos 1) 22))
  have hlb : (33697712407 / 10 ^ 9 : ℝ) / (7503043057 / 10 ^ 18) <
      (2.718 : ℝ) ^ 22 * 1.41125 := by norm_num
  have hgt : (33697712407 / 10 ^ 9 : ℝ) / (7503043057 / 10 ^ 18) <
      Real.exp ((22 : ℝ) + 7 / 20) := lt_trans hlb hprod
  have hexp_pos : 0 < Real.exp ((22 : ℝ) + 7 / 20) := Real.exp_pos _
  have hlt : (33697712407 / 10 ^ 9 : ℝ) * (Real.exp ((22 : ℝ) + 7 / 20))⁻¹ <
      7503043057 / 10 ^ 18 := by
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < 7503043057 / 10 ^ 18 by norm_num)).mp hgt
    have h2 : (33697712407 / 10 ^ 9 : ℝ) / Real.exp ((22 : ℝ) + 7 / 20) <
        7503043057 / 10 ^ 18 :=
      (div_lt_iff₀ hexp_pos).mpr (by linarith)
    rwa [div_eq_mul_inv] at h2
  linarith

/-- Witness 5 Regime A unconditional preservation: `effMargin < 0` for ALL `H ≥ 149`. -/
theorem witness5_regimeA_all_ge_149 {H : ℝ} (hH : H0_cert_A ≤ H) :
    effMargin margin_W5 C_amp_W5 a_W5 H < 0 :=
  effMargin_neg_of_ge (by unfold C_amp_W5; norm_num) (by unfold a_W5; norm_num)
    witness5_regimeA_cert_149 hH

/-- Witness 5 Regime A sharpness at `H = 148`: `effMargin > 0` (so `149` is the exact integer ceiling). -/
theorem witness5_regimeA_fails_148 :
    0 < effMargin margin_W5 C_amp_W5 a_W5 148 := by
  unfold effMargin tailErr decay margin_W5 C_amp_W5 a_W5
  have harg : -(3 / 10 : ℝ) * 148 / 2 = -((22 : ℝ) + 1 / 5) := by norm_num
  rw [harg, Real.exp_neg]
  have hsplit : Real.exp ((22 : ℝ) + 1 / 5) = (Real.exp 1) ^ 22 * Real.exp (1 / 5) := by
    rw [Real.exp_add, ← Real.exp_nat_mul]
    simp
  have he1 : Real.exp 1 < (2.7183 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp 1) ^ 22 < (2.7183 : ℝ) ^ 22 :=
    pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have he02 : Real.exp (1 / 5) < (1.2215 : ℝ) := by
    have hb := Real.exp_bound (x := (1 / 5 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    have hupper := (abs_sub_le_iff.mp hb).1
    simp [Finset.sum_range_succ, Nat.factorial] at hupper
    linarith
  have hprod : Real.exp ((22 : ℝ) + 1 / 5) < (2.7183 : ℝ) ^ 22 * 1.2215 := by
    rw [hsplit]
    exact mul_lt_mul'' hpow he02 (by positivity) (by positivity)
  have hub : (2.7183 : ℝ) ^ 22 * 1.2215 <
      (33697712407 / 10 ^ 9 : ℝ) / (7503043057 / 10 ^ 18) := by norm_num
  have hlt : Real.exp ((22 : ℝ) + 1 / 5) <
      (33697712407 / 10 ^ 9 : ℝ) / (7503043057 / 10 ^ 18) := lt_trans hprod hub
  have hexp_pos : 0 < Real.exp ((22 : ℝ) + 1 / 5) := Real.exp_pos _
  have hgt : (7503043057 / 10 ^ 18 : ℝ) <
      (33697712407 / 10 ^ 9 : ℝ) * (Real.exp ((22 : ℝ) + 1 / 5))⁻¹ := by
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < 7503043057 / 10 ^ 18 by norm_num)).mp hlt
    have h2 : (7503043057 / 10 ^ 18 : ℝ) <
        (33697712407 / 10 ^ 9 : ℝ) / Real.exp ((22 : ℝ) + 1 / 5) :=
      (lt_div_iff₀ hexp_pos).mpr (by linarith)
    rwa [div_eq_mul_inv] at h2
  linarith

end Fama.FiniteHorizonH2
