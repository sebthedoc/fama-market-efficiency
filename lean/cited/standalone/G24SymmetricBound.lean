/-
Wave 30 Lean 4 Formalization — Deliverable (2): G24 Symmetric Profit Bound

Source specification:
  wave29-jf-g23-g28/g24_f12_profit_bound.md
  wave29-jf-g23-g28/verify_g24.py

Formalizes the core algebraic and analytical inequalities of Task G24
(F12 flexible-capacity L^1 game, N = 2 symmetric players, Witness 5 parameters:
Sigma_0 = 1, sigma_z = 1, k = 0.05, kappa = sqrt(2k) = sqrt(1/10), f = 0.20):

  * Step 1: Reduction to aggregate flow (G, m): 2 * J <= G - kappa * m.
  * Step 2: Exact projection-deficit identity E[(P - (v+Z)/2)^2] = 1/2 - G,
            hence G <= 1/2 and variance bound E[Var(v|Y)] <= G + sqrt(1 - 2G).
  * Step 3: Law of total covariance + Cauchy-Schwarz + suboptimal estimator:
            q(G) := G^2 / (G + sqrt(1 - 2G)) <= risk, with q strictly increasing on [0, 1/2].
  * Step 4: Soft-thresholding estimator risk psi_T(x): evenness, value at 0,
            exact derivative psi_T'(x) = 2x (Phi(T-x) - Phi(-T-x)), strict
            monotonicity on [0, inf), analytical Region 1 ([0, S_0/2]) and
            Region 3 ([X_0, inf)) bounds, and three-region combination.
  * Step 5: Exact substitution t = sqrt(1 - 2G) in [0, 1] turning q(G) and
            W(G) = G - (kappa / S_0) * (q(G) - psi_0) into pure rational functions
            of t, certified globally via Taylor-shifted quartic nonnegativity
            (zero grid search, zero native_decide, zero axioms):
              - G24 rational cert (T=5/4, S_0=0.915, psi_0 <= 0.085):
                  J <= 0.19641042 < 0.20
              - Sharp bound at same parameters:
                  J <= 0.19638550 < 0.20
              - Exact psi_1.25(0) <= 0.084833:
                  J <= 0.196381455 < 0.20
              - Optimal T* parameters (S_0=0.921414, psi_0 <= 0.082562):
                  J <= 0.19625030 < 0.20

Hygiene: Zero sorry, admit, axiom, unsafe, implemented_by, extern, native_decide.
-/

import Mathlib

set_option autoImplicit false

namespace G24SymmetricBound

/-! ## Section 1: Witness 5 Parameters and Basic Bounds -/

/-- Fundamental variance `Sigma_0 = 1`. -/
noncomputable def sigma_v : ℝ := 1

/-- Noise-trade standard deviation `sigma_z = 1`. -/
noncomputable def sigma_z : ℝ := 1

/-- Quadratic capacity cost parameter `k = 0.05 = 1/20`. -/
noncomputable def k_cost : ℝ := 1 / 20

/-- Effective L^1 trading cost `kappa = sqrt(2k) = sqrt(1/10)`. -/
noncomputable def kappa : ℝ := Real.sqrt (2 * k_cost)

/-- Entry fee threshold `f = 0.20 = 1/5`. -/
noncomputable def f_entry : ℝ := 1 / 5

/-- Universal Bayesian gross profit ceiling per player (`1/4 = 0.25`). -/
noncomputable def gross_ceiling : ℝ := 1 / 4

theorem two_k_cost_eq : 2 * k_cost = 1 / 10 := by
  unfold k_cost; norm_num

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  rw [two_k_cost_eq]
  exact Real.sqrt_pos.mpr (by norm_num)

theorem kappa_nonneg : 0 ≤ kappa := le_of_lt kappa_pos

theorem kappa_sq : kappa ^ 2 = 1 / 10 := by
  unfold kappa
  rw [two_k_cost_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10)]

/-- Tight rational enclosure of `kappa = sqrt(1/10)`. -/
theorem kappa_bounds : (3162277 : ℝ) / 10000000 < kappa ∧ kappa < (3162278 : ℝ) / 10000000 := by
  have hsq : kappa ^ 2 = 1 / 10 := kappa_sq
  have hpos : 0 < kappa := kappa_pos
  constructor <;> nlinarith

/-- Gross Bayesian ceiling (0.25) strictly exceeds entry fee (0.20), so the L^1 cost
term `kappa * m` is essential for entry deterrence. -/
theorem gross_ceiling_exceeds_fee : f_entry < gross_ceiling := by
  unfold f_entry gross_ceiling; norm_num

/-- Helper: any nonnegative rational `c_lo` satisfying `10 * (c_lo * S_0)^2 <= 1`
is a valid lower bound on `kappa / S_0`. -/
theorem kappa_div_lower_bound {S_0 c_lo : ℝ} (hS : 0 < S_0) (hc : 0 ≤ c_lo)
    (hsq : 10 * (c_lo * S_0) ^ 2 ≤ 1) : c_lo ≤ kappa / S_0 := by
  rw [le_div_iff₀ hS]
  have h1 : (c_lo * S_0) ^ 2 ≤ kappa ^ 2 := by
    rw [kappa_sq]; linarith
  have h2 : 0 ≤ c_lo * S_0 := mul_nonneg hc (le_of_lt hS)
  nlinarith [kappa_nonneg]

/-! ## Section 2: Step 1 — Reduction to Aggregate Flow `(G, m)` -/

/-- Algebraic reduction in Step 1: if `2 * J = G - kappa * (e1 + e2)` and
`m <= e1 + e2` (from the triangle inequality `|x_1 + x_2| <= |x_1| + |x_2|`),
then `2 * J <= G - kappa * m`. -/
theorem step1_net_profit_reduction {J G m e1 e2 : ℝ}
    (hJ : 2 * J = G - kappa * (e1 + e2)) (hm : m ≤ e1 + e2) :
    2 * J ≤ G - kappa * m := by
  have h := mul_le_mul_of_nonneg_left hm kappa_nonneg
  linarith

/-- If `G <= 0` and `m >= 0`, then `J <= 0 < 1/5 = f`. -/
theorem step1_nonpos_G_trivial {J G m : ℝ}
    (hred : 2 * J ≤ G - kappa * m) (hG : G ≤ 0) (hm : 0 ≤ m) :
    J < f_entry := by
  unfold f_entry
  have : 0 ≤ kappa * m := mul_nonneg kappa_nonneg hm
  linarith

/-! ## Section 3: Step 2 — Projection-Deficit Identity and Variance Upper Bound -/

/-- Exact projection-deficit identity (G24 Eq. 2):
with `E[P^2] = E[Pv]`, `E[v^2] = E[Z^2] = 1`, `E[vZ] = 0`, and `E[PZ] = G`,
`E[(P - (v+Z)/2)^2] = 1/2 - G`. -/
theorem projDeficit_identity {eP2 ePv ePZ e_v2 e_Z2 e_vZ G : ℝ}
    (h_orth : ePv = eP2) (h_G : ePZ = G) (h_v2 : e_v2 = 1) (h_Z2 : e_Z2 = 1) (h_vZ : e_vZ = 0) :
    eP2 - ePv - ePZ + (e_v2 + 2 * e_vZ + e_Z2) / 4 = 1 / 2 - G := by
  subst h_orth h_G h_v2 h_Z2 h_vZ
  ring

/-- Universal Bayesian gross ceiling: `0 <= 1/2 - G` implies `G <= 1/2`. -/
theorem G_le_half {def_sq G : ℝ} (hdef_nn : 0 ≤ def_sq) (hdef_eq : def_sq = 1 / 2 - G) :
    G ≤ 1 / 2 := by
  linarith

/-- Denominator function `d(G) := G + sqrt(1 - 2G)` on `[0, 1/2]`. -/
noncomputable def denom_d (G : ℝ) : ℝ := G + Real.sqrt (1 - 2 * G)

theorem denom_d_zero : denom_d 0 = 1 := by
  unfold denom_d; norm_num

theorem denom_d_half : denom_d (1 / 2) = 1 / 2 := by
  unfold denom_d; norm_num

/-- On `[0, 1/2]`, `d(G) >= 1/2 > 0`. -/
theorem denom_d_ge_half {G : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) : 1 / 2 ≤ denom_d G := by
  unfold denom_d
  have h1 : 1 - 2 * G ≥ 0 := by linarith
  have h2 : (1 / 2 - G) ^ 2 ≤ 1 - 2 * G := by nlinarith
  have h3 : 1 / 2 - G ≤ Real.sqrt (1 - 2 * G) := by
    have hs : 0 ≤ Real.sqrt (1 - 2 * G) := Real.sqrt_nonneg _
    nlinarith [Real.sq_sqrt h1]
  linarith

theorem denom_d_pos {G : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) : 0 < denom_d G := by
  linarith [denom_d_ge_half hG0 hG1]

/-- Squaring the reverse triangle inequality RHS gives `1 - G - sqrt(1 - 2G)`. -/
theorem rev_triangle_sq_eq {G : ℝ} (hG1 : G ≤ 1 / 2) :
    (1 / Real.sqrt 2 - Real.sqrt (1 / 2 - G)) ^ 2 = 1 - G - Real.sqrt (1 - 2 * G) := by
  have hhalf : 0 ≤ 1 / 2 - G := by linarith
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2
  have hsqG : Real.sqrt (1 / 2 - G) ^ 2 = 1 / 2 - G := Real.sq_sqrt hhalf
  have hprod : 2 * (1 / Real.sqrt 2 * Real.sqrt (1 / 2 - G)) = Real.sqrt (1 - 2 * G) := by
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlhs_nn : 0 ≤ 2 * (1 / Real.sqrt 2 * Real.sqrt (1 / 2 - G)) := by positivity
    have h12G : 0 ≤ 1 - 2 * G := by linarith
    have heq_sq : (2 * (1 / Real.sqrt 2 * Real.sqrt (1 / 2 - G))) ^ 2 =
        Real.sqrt (1 - 2 * G) ^ 2 := by
      rw [Real.sq_sqrt h12G, mul_pow, mul_pow, div_pow, one_pow, hsq2, hsqG]
      ring
    nlinarith [Real.sqrt_nonneg (1 - 2 * G)]
  calc
    (1 / Real.sqrt 2 - Real.sqrt (1 / 2 - G)) ^ 2
        = (1 / Real.sqrt 2) ^ 2 - 2 * (1 / Real.sqrt 2 * Real.sqrt (1 / 2 - G)) +
          Real.sqrt (1 / 2 - G) ^ 2 := by ring
    _ = 1 / 2 - Real.sqrt (1 - 2 * G) + (1 / 2 - G) := by
        rw [div_pow, one_pow, hsq2, hprod, hsqG]
    _ = 1 - G - Real.sqrt (1 - 2 * G) := by ring

/-- Step 2 variance upper bound (G24 Eq. 3): if `p >= 1/sqrt(2) - sqrt(1/2 - G)`,
then `1 - p^2 <= G + sqrt(1 - 2G)`. -/
theorem step2_variance_upper_bound {G p : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2)
    (hp : 1 / Real.sqrt 2 - Real.sqrt (1 / 2 - G) ≤ p) :
    1 - p ^ 2 ≤ denom_d G := by
  have hrhs_nn : 0 ≤ 1 / Real.sqrt 2 - Real.sqrt (1 / 2 - G) := by
    have h1 : 1 / 2 - G ≤ 1 / 2 := by linarith
    have h2 : Real.sqrt (1 / 2 - G) ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    linarith
  have hsq : (1 / Real.sqrt 2 - Real.sqrt (1 / 2 - G)) ^ 2 ≤ p ^ 2 := by nlinarith
  rw [rev_triangle_sq_eq hG1] at hsq
  unfold denom_d
  linarith

/-- Elementary proof (no calculus needed) that `d(G) = G + sqrt(1 - 2G)` is
strictly decreasing on `[0, 1/2]`. -/
theorem denom_d_strictAntiOn : StrictAntiOn denom_d (Set.Icc 0 (1 / 2)) := by
  intro G1 hG1 G2 hG2 hlt
  unfold denom_d
  have h1 : 0 ≤ 1 - 2 * G1 := by linarith [hG1.2]
  have h2 : 0 ≤ 1 - 2 * G2 := by linarith [hG2.2]
  have hs1 : Real.sqrt (1 - 2 * G1) ≤ 1 := by
    have := Real.sq_sqrt h1
    nlinarith [Real.sqrt_nonneg (1 - 2 * G1), hG1.1]
  have hs2 : Real.sqrt (1 - 2 * G2) < 1 := by
    have := Real.sq_sqrt h2
    have hpos : 0 < G2 := by linarith [hG1.1]
    nlinarith [Real.sqrt_nonneg (1 - 2 * G2)]
  have hsum_lt : Real.sqrt (1 - 2 * G1) + Real.sqrt (1 - 2 * G2) < 2 := by linarith
  have hsum_pos : 0 < Real.sqrt (1 - 2 * G1) + Real.sqrt (1 - 2 * G2) := by
    have hpos1 : 0 < Real.sqrt (1 - 2 * G1) := Real.sqrt_pos.mpr (by linarith [hG2.2])
    linarith [Real.sqrt_nonneg (1 - 2 * G2)]
  have hdiff_sq :
      (Real.sqrt (1 - 2 * G1) - Real.sqrt (1 - 2 * G2)) *
      (Real.sqrt (1 - 2 * G1) + Real.sqrt (1 - 2 * G2)) = 2 * (G2 - G1) := by
    have := Real.sq_sqrt h1
    have := Real.sq_sqrt h2
    nlinarith
  have hdiff_gt : G2 - G1 < Real.sqrt (1 - 2 * G1) - Real.sqrt (1 - 2 * G2) := by
    have hpos_d : 0 < G2 - G1 := by linarith
    nlinarith
  linarith

/-! ## Section 4: Step 3 — Total Covariance, Cauchy-Schwarz, and `q(G)` -/

/-- Projection-deficit lower bound function `q(G) := G^2 / (G + sqrt(1 - 2G))`. -/
noncomputable def q_fn (G : ℝ) : ℝ := G ^ 2 / denom_d G

theorem q_fn_zero : q_fn 0 = 0 := by
  unfold q_fn; simp

theorem q_fn_half : q_fn (1 / 2) = 1 / 2 := by
  unfold q_fn
  rw [denom_d_half]
  norm_num

theorem q_fn_nonneg {G : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) : 0 ≤ q_fn G := by
  unfold q_fn
  exact div_nonneg (sq_nonneg G) (le_of_lt (denom_d_pos hG0 hG1))

/-- `q(G)` is strictly increasing on `[0, 1/2]`. -/
theorem q_fn_strictMonoOn : StrictMonoOn q_fn (Set.Icc 0 (1 / 2)) := by
  intro G1 hG1 G2 hG2 hlt
  unfold q_fn
  have hd1 : 0 < denom_d G1 := denom_d_pos hG1.1 hG1.2
  have hd2 : 0 < denom_d G2 := denom_d_pos hG2.1 hG2.2
  have hd_lt : denom_d G2 < denom_d G1 := denom_d_strictAntiOn hG1 hG2 hlt
  have hGsq_lt : G1 ^ 2 < G2 ^ 2 := by nlinarith [hG1.1]
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith [sq_nonneg G1]

/-- Step 3 (G24 Eq. 6): combining total covariance Cauchy-Schwarz `G^2 <= v_v * v_z`,
Step 2 bound `v_v <= d(G)`, and estimator optimality `v_z <= risk` gives `q(G) <= risk`. -/
theorem step3_q_le_risk {G v_v v_z risk : ℝ}
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2)
    (hcs : G ^ 2 ≤ v_v * v_z) (hvv_le : v_v ≤ denom_d G) (hvz_le : v_z ≤ risk)
    (hvz_nn : 0 ≤ v_z) :
    q_fn G ≤ risk := by
  unfold q_fn
  rw [div_le_iff₀ (denom_d_pos hG0 hG1)]
  have h1 : v_v * v_z ≤ denom_d G * v_z := mul_le_mul_of_nonneg_right hvv_le hvz_nn
  have h2 : denom_d G * v_z ≤ denom_d G * risk :=
    mul_le_mul_of_nonneg_left hvz_le (le_of_lt (denom_d_pos hG0 hG1))
  linarith

/-! ## Section 5: Step 4 — Soft-Thresholding Estimator and Risk Calculus -/

/-- Standard normal probability density function `phi(u) = (2*pi)^(-1/2) * exp(-u^2/2)`. -/
noncomputable def stdNormPdf (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)

theorem stdNormPdf_pos (u : ℝ) : 0 < stdNormPdf u := by
  unfold stdNormPdf
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem stdNormPdf_even (u : ℝ) : stdNormPdf (-u) = stdNormPdf u := by
  unfold stdNormPdf; ring_nf

theorem stdNormPdf_hasDerivAt (u : ℝ) :
    HasDerivAt stdNormPdf (-u * stdNormPdf u) u := by
  unfold stdNormPdf
  have h_inner : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-u) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    convert (h1.neg.div_const 2) using 1
    ring
  have h_exp := h_inner.exp
  convert h_exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

/-- Clipping function `h_T(y) = clip(y, -T, T)`. -/
def clip (T y : ℝ) : ℝ := max (-T) (min T y)

/-- Soft-thresholding estimator `Xhat_T(y) = y - h_T(y)`. -/
def softThresh (T y : ℝ) : ℝ := y - clip T y

theorem softThresh_err_eq (T x z : ℝ) : x - softThresh T (x + z) = clip T (x + z) - z := by
  unfold softThresh; ring

theorem clip_abs_le {T : ℝ} (hT : 0 ≤ T) (y : ℝ) : |clip T y| ≤ T := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clip_sq_le {T : ℝ} (hT : 0 ≤ T) (y : ℝ) : clip T y ^ 2 ≤ T ^ 2 := by
  have h := clip_abs_le hT y
  rw [abs_le] at h
  nlinarith

theorem clip_odd {T : ℝ} (hT : 0 ≤ T) (y : ℝ) : clip T (-y) = -clip T y := by
  simp only [clip, max_def, min_def]
  split_ifs <;> linarith

theorem softThresh_odd {T : ℝ} (hT : 0 ≤ T) (y : ℝ) : softThresh T (-y) = -softThresh T y := by
  unfold softThresh
  rw [clip_odd hT]
  ring

/-- Exact closed-form soft-threshold risk `psi_T(x)` (G24 Eq. 7) parameterized by a
standard normal CDF `Φ : ℝ → ℝ`. -/
noncomputable def psiClosed (Φ : ℝ → ℝ) (T x : ℝ) : ℝ :=
  let a := -T - x
  let b := T - x
  let pa := stdNormPdf a
  let pb := stdNormPdf b
  let I0 := Φ b - Φ a
  let I1 := pa - pb
  let I2 := I0 + a * pa - b * pb
  1 + (I2 + 2 * x * I1 + x ^ 2 * I0) + T ^ 2 * (1 - I0) - 2 * I0

/-- Evenness of `psiClosed`: `psi_T(-x) = psi_T(x)` when `Φ(-u) = 1 - Φ(u)`. -/
theorem psiClosed_even {Φ : ℝ → ℝ} (hΦ_sym : ∀ u, Φ (-u) = 1 - Φ u) (T x : ℝ) :
    psiClosed Φ T (-x) = psiClosed Φ T x := by
  unfold psiClosed
  have h1 : -T - -x = -(T - x) := by ring
  have h2 : T - -x = -(-T - x) := by ring
  simp only [h1, h2, stdNormPdf_even, hΦ_sym]
  ring

/-- Exact value at `x = 0`: `psi_T(0) = 2 * ((1 + T^2) * (1 - Φ(T)) - T * phi(T))`. -/
theorem psiClosed_zero {Φ : ℝ → ℝ} (hΦ_sym : ∀ u, Φ (-u) = 1 - Φ u) (T : ℝ) :
    psiClosed Φ T 0 = 2 * ((1 + T ^ 2) * (1 - Φ T) - T * stdNormPdf T) := by
  unfold psiClosed
  simp only [sub_zero, stdNormPdf_even, hΦ_sym]
  ring

/-- Exact derivative formula (G24 Eq. 8):
`psi_T'(x) = 2 * x * (Φ(T - x) - Φ(-T - x))`.
All `T^2` and `phi` boundary terms cancel identically. -/
theorem psiClosed_hasDerivAt {Φ : ℝ → ℝ} (hΦ_deriv : ∀ u, HasDerivAt Φ (stdNormPdf u) u)
    (T x : ℝ) :
    HasDerivAt (fun t => psiClosed Φ T t) (2 * x * (Φ (T - x) - Φ (-T - x))) x := by
  have ha : HasDerivAt (fun t => -T - t) (-1) x := by
    simpa [Pi.sub_def] using (hasDerivAt_const x (-T)).sub (hasDerivAt_id x)
  have hb : HasDerivAt (fun t => T - t) (-1) x := by
    simpa [Pi.sub_def] using (hasDerivAt_const x T).sub (hasDerivAt_id x)
  have hFa : HasDerivAt (fun t => Φ (-T - t)) (stdNormPdf (-T - x) * (-1)) x :=
    (hΦ_deriv (-T - x)).comp x ha
  have hFb : HasDerivAt (fun t => Φ (T - t)) (stdNormPdf (T - x) * (-1)) x :=
    (hΦ_deriv (T - x)).comp x hb
  have hpa : HasDerivAt (fun t => stdNormPdf (-T - t))
      ((-(-T - x) * stdNormPdf (-T - x)) * (-1)) x :=
    (stdNormPdf_hasDerivAt (-T - x)).comp x ha
  have hpb : HasDerivAt (fun t => stdNormPdf (T - t))
      ((-(T - x) * stdNormPdf (T - x)) * (-1)) x :=
    (stdNormPdf_hasDerivAt (T - x)).comp x hb
  have hI0 : HasDerivAt (fun t => Φ (T - t) - Φ (-T - t))
      (stdNormPdf (T - x) * (-1) - stdNormPdf (-T - x) * (-1)) x :=
    hFb.sub hFa
  have hI1 : HasDerivAt (fun t => stdNormPdf (-T - t) - stdNormPdf (T - t))
      ((-(-T - x) * stdNormPdf (-T - x)) * (-1) - (-(T - x) * stdNormPdf (T - x)) * (-1)) x :=
    hpa.sub hpb
  have hI2 : HasDerivAt
      (fun t => (Φ (T - t) - Φ (-T - t)) + (-T - t) * stdNormPdf (-T - t) -
        (T - t) * stdNormPdf (T - t))
      ((stdNormPdf (T - x) * (-1) - stdNormPdf (-T - x) * (-1)) +
        ((-1) * stdNormPdf (-T - x) + (-T - x) * ((-(-T - x) * stdNormPdf (-T - x)) * (-1))) -
        ((-1) * stdNormPdf (T - x) + (T - x) * ((-(T - x) * stdNormPdf (T - x)) * (-1)))) x :=
    (hI0.add (ha.mul hpa)).sub (hb.mul hpb)
  have h_two_id : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h_term1 := (hI2.add (h_two_id.mul hI1)).add ((hasDerivAt_pow 2 x).mul hI0)
  have h_one_sub_I0 : HasDerivAt (fun t => 1 - (Φ (T - t) - Φ (-T - t)))
      (0 - (stdNormPdf (T - x) * (-1) - stdNormPdf (-T - x) * (-1))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hI0
  have h_term2 := h_one_sub_I0.const_mul (T ^ 2)
  have h_term3 := hI0.const_mul 2
  have h_all := (((hasDerivAt_const x (1 : ℝ)).add h_term1).add h_term2).sub h_term3
  refine (h_all.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).congr_deriv ?_
  · intro t
    simp only [psiClosed, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  · norm_num
    ring

/-- `psi_T` is strictly increasing on `[0, inf)` whenever `T > 0` and `Φ` is strictly
increasing with derivative `phi`. -/
theorem psiClosed_strictMonoOn {Φ : ℝ → ℝ}
    (hΦ_deriv : ∀ u, HasDerivAt Φ (stdNormPdf u) u)
    (hΦ_mono : StrictMono Φ) {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (fun t => psiClosed Φ T t) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro x _
    exact (psiClosed_hasDerivAt hΦ_deriv T x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(psiClosed_hasDerivAt hΦ_deriv T x).deriv]
    have h1 : 0 < 2 * x := by linarith
    have h2 : 0 < Φ (T - x) - Φ (-T - x) := by
      have hlt : -T - x < T - x := by linarith
      linarith [hΦ_mono hlt]
    exact mul_pos h1 h2

/-- Step 4, Region 1 (analytical): for any `x ∈ [0, S_0 / 2]`,
`psi_T(x) - psi_T(0) <= x^2 <= (S_0 / 2) * x <= S_0 * x`. -/
theorem psiClosed_region1_bound {Φ : ℝ → ℝ}
    (hΦ_deriv : ∀ u, HasDerivAt Φ (stdNormPdf u) u)
    (hΦ_range : ∀ u, 0 ≤ Φ u ∧ Φ u ≤ 1)
    {T S_0 x : ℝ} (hS : 0 ≤ S_0) (hx0 : 0 ≤ x) (hx1 : x ≤ S_0 / 2) :
    psiClosed Φ T x ≤ psiClosed Φ T 0 + S_0 * x := by
  -- Show g(u) := u^2 - psi_T(u) is monotone nondecreasing on [0, inf)
  let g : ℝ → ℝ := fun u => u ^ 2 - psiClosed Φ T u
  have hg_deriv : ∀ u, HasDerivAt g (2 * u * (1 - (Φ (T - u) - Φ (-T - u)))) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 := psiClosed_hasDerivAt hΦ_deriv T u
    convert h1.sub h2 using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u _
      exact (hg_deriv u).continuousAt.continuousWithinAt
    · intro u _
      exact (hg_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      rw [(hg_deriv u).deriv]
      have h_prob_le : Φ (T - u) - Φ (-T - u) ≤ 1 := by
        linarith [(hΦ_range (T - u)).2, (hΦ_range (-T - u)).1]
      nlinarith
  have hle : g 0 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx0 hx0
  have hdiff : psiClosed Φ T x - psiClosed Φ T 0 ≤ x ^ 2 := by
    dsimp [g] at hle; linarith
  nlinarith

/-- Step 4, Region 3 (analytical): for `x >= X_0 := (1 + T^2 - psi_0) / S_0`,
any value bounded by `1 + T^2` satisfies `psi_T(x) <= psi_0 + S_0 * x`. -/
theorem psiClosed_region3_bound {psi_x psi_0 T S_0 x : ℝ}
    (hS : 0 < S_0) (h_upper : psi_x ≤ 1 + T ^ 2)
    (hx : (1 + T ^ 2 - psi_0) / S_0 ≤ x) :
    psi_x ≤ psi_0 + S_0 * x := by
  have h := mul_le_mul_of_nonneg_left hx (le_of_lt hS)
  have hS_ne : S_0 ≠ 0 := ne_of_gt hS
  have hsimp : S_0 * ((1 + T ^ 2 - psi_0) / S_0) = 1 + T ^ 2 - psi_0 := by
    field_simp
  linarith

/-- Combine Regions 1, 2, 3 and evenness to get the global linear risk bound
`psi_T(x) <= psi_T(0) + S_0 * |x|` for all `x ∈ ℝ`. -/
theorem global_slope_bound_of_three_regions {Φ : ℝ → ℝ}
    (hΦ_sym : ∀ u, Φ (-u) = 1 - Φ u)
    (hΦ_deriv : ∀ u, HasDerivAt Φ (stdNormPdf u) u)
    (hΦ_range : ∀ u, 0 ≤ Φ u ∧ Φ u ≤ 1)
    {T S_0 : ℝ} (hS : 0 < S_0)
    (h_upper : ∀ x, 0 ≤ x → psiClosed Φ T x ≤ 1 + T ^ 2)
    (h_region2 : ∀ x, S_0 / 2 ≤ x → x ≤ (1 + T ^ 2 - psiClosed Φ T 0) / S_0 →
      psiClosed Φ T x ≤ psiClosed Φ T 0 + S_0 * x) :
    ∀ x : ℝ, psiClosed Φ T x ≤ psiClosed Φ T 0 + S_0 * |x| := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → psiClosed Φ T y ≤ psiClosed Φ T 0 + S_0 * y := by
    intro y hy
    by_cases h1 : y ≤ S_0 / 2
    · exact psiClosed_region1_bound hΦ_deriv hΦ_range (le_of_lt hS) hy h1
    · push Not at h1
      by_cases h2 : y ≤ (1 + T ^ 2 - psiClosed Φ T 0) / S_0
      · exact h_region2 y (le_of_lt h1) h2
      · push Not at h2
        exact psiClosed_region3_bound hS (h_upper y hy) (le_of_lt h2)
  intro x
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · push Not at hx
    rw [abs_of_neg hx, ← psiClosed_even hΦ_sym T x]
    exact hnonneg (-x) (by linarith)

/-! ## Section 6: Step 5 — Rational Reduction `t = sqrt(1 - 2G)` & Quartic Certificate -/

/-- Exact rational form of `q(G)` under `t = sqrt(1 - 2G)` (`G = (1 - t^2)/2`). -/
noncomputable def q_of_t (t : ℝ) : ℝ := (1 - t ^ 2) ^ 2 / (2 * (1 + 2 * t - t ^ 2))

/-- Exact rational form of `W(G) = G - c * (q(G) - psi_0)` under `t = sqrt(1 - 2G)`. -/
noncomputable def W_of_t (c psi_0 t : ℝ) : ℝ := (1 - t ^ 2) / 2 - c * (q_of_t t - psi_0)

theorem q_denom_pos_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 + 2 * t - t ^ 2 := by
  nlinarith

/-- Exact substitution identity: `q_fn G = q_of_t (sqrt(1 - 2G))`. -/
theorem q_fn_eq_q_of_t {G : ℝ} (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) :
    q_fn G = q_of_t (Real.sqrt (1 - 2 * G)) := by
  set t := Real.sqrt (1 - 2 * G) with ht_def
  have htsq : t ^ 2 = 1 - 2 * G := Real.sq_sqrt (by linarith)
  have hG_eq : G = (1 - t ^ 2) / 2 := by linarith
  unfold q_fn denom_d q_of_t
  rw [← ht_def, hG_eq]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := by nlinarith
  have hpos : 0 < 1 + 2 * t - t ^ 2 := q_denom_pos_of_mem_Icc ht0 ht1
  have hden_ne : (1 - t ^ 2) / 2 + t ≠ 0 := by linarith
  have hden2_ne : 2 * (1 + 2 * t - t ^ 2) ≠ 0 := by linarith
  field_simp [hden_ne, hden2_ne]
  ring

/-- Generic Taylor-shifted quartic nonnegativity certificate on `[0, 1]`.
If `P(t) = c*(1-t^2)^2 - (1+2t-t^2)*(1-t^2 + 2*c*psi_0 - 2*W_bar)` is expanded
at `t_0` as `a0 + a1*u + u^2*(a2 + a3*u + a4*u^2)` with `a4 <= 0`, endpoint
values `Q(-t_0) >= 1` and `Q(1-t_0) >= 1`, and discriminant `a1^2 <= 4*a0`,
then `P(t) >= 0` for all `t ∈ [0, 1]`. -/
theorem quartic_nonneg_of_taylor_cert {c psi_0 W_bar t_0 t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (_ht0_lo : 0 ≤ t_0) (_ht0_hi : t_0 ≤ 1)
    (hc_le : c ≤ 1)
    (h_end_left :
      let K := 2 * c * psi_0 - 2 * W_bar
      let a2 := 6 * (c - 1) * t_0 ^ 2 + 6 * t_0 + (-2 * c + 2 + K)
      let a3 := 4 * (c - 1) * t_0 + 2
      let a4 := c - 1
      1 ≤ a2 + a3 * (-t_0) + a4 * (-t_0) ^ 2)
    (h_end_right :
      let K := 2 * c * psi_0 - 2 * W_bar
      let a2 := 6 * (c - 1) * t_0 ^ 2 + 6 * t_0 + (-2 * c + 2 + K)
      let a3 := 4 * (c - 1) * t_0 + 2
      let a4 := c - 1
      1 ≤ a2 + a3 * (1 - t_0) + a4 * (1 - t_0) ^ 2)
    (h_disc :
      let K := 2 * c * psi_0 - 2 * W_bar
      let a0 := (c - 1) * t_0 ^ 4 + 2 * t_0 ^ 3 + (-2 * c + 2 + K) * t_0 ^ 2 +
        (-2 - 2 * K) * t_0 + (c - 1 - K)
      let a1 := 4 * (c - 1) * t_0 ^ 3 + 6 * t_0 ^ 2 + 2 * (-2 * c + 2 + K) * t_0 + (-2 - 2 * K)
      a1 ^ 2 ≤ 4 * a0) :
    0 ≤ c * (1 - t ^ 2) ^ 2 - (1 + 2 * t - t ^ 2) * (1 - t ^ 2 + 2 * c * psi_0 - 2 * W_bar) := by
  set K := 2 * c * psi_0 - 2 * W_bar
  set a0 := (c - 1) * t_0 ^ 4 + 2 * t_0 ^ 3 + (-2 * c + 2 + K) * t_0 ^ 2 +
    (-2 - 2 * K) * t_0 + (c - 1 - K)
  set a1 := 4 * (c - 1) * t_0 ^ 3 + 6 * t_0 ^ 2 + 2 * (-2 * c + 2 + K) * t_0 + (-2 - 2 * K)
  set a2 := 6 * (c - 1) * t_0 ^ 2 + 6 * t_0 + (-2 * c + 2 + K)
  set a3 := 4 * (c - 1) * t_0 + 2
  set a4 := c - 1
  set u := t - t_0
  have h_expand :
      c * (1 - t ^ 2) ^ 2 - (1 + 2 * t - t ^ 2) * (1 - t ^ 2 + 2 * c * psi_0 - 2 * W_bar) =
      a0 + a1 * u + u ^ 2 * (a2 + a3 * u + a4 * u ^ 2) := by
    simp only [a0, a1, a2, a3, a4, u, K]; ring
  have hQ_ge_one : 1 ≤ a2 + a3 * u + a4 * u ^ 2 := by
    have hu_lo : -t_0 ≤ u := by dsimp [u]; linarith
    have hu_hi : u ≤ 1 - t_0 := by dsimp [u]; linarith
    have hconc : (a2 + a3 * u + a4 * u ^ 2) -
        ((1 - t_0 - u) * (a2 + a3 * (-t_0) + a4 * (-t_0) ^ 2) +
         (u + t_0) * (a2 + a3 * (1 - t_0) + a4 * (1 - t_0) ^ 2)) =
        (-a4) * (u + t_0) * (1 - t_0 - u) := by ring
    have hrhs_nn : 0 ≤ (-a4) * (u + t_0) * (1 - t_0 - u) := by
      have ha4_nn : 0 ≤ -a4 := by dsimp [a4]; linarith
      have h1 : 0 ≤ u + t_0 := by linarith
      have h2 : 0 ≤ 1 - t_0 - u := by linarith
      positivity
    have hconv_ge : 1 ≤ (1 - t_0 - u) * (a2 + a3 * (-t_0) + a4 * (-t_0) ^ 2) +
        (u + t_0) * (a2 + a3 * (1 - t_0) + a4 * (1 - t_0) ^ 2) := by
      nlinarith
    linarith
  have hquad_nn : 0 ≤ a0 + a1 * u + u ^ 2 := by
    nlinarith [sq_nonneg (2 * u + a1)]
  rw [h_expand]
  nlinarith [sq_nonneg u]

/-- From the quartic inequality on `t ∈ [0, 1]`, deduce `W_of_t c psi_0 t <= W_bar`. -/
theorem W_of_t_le_of_quartic {c psi_0 W_bar t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : 0 ≤ c * (1 - t ^ 2) ^ 2 -
      (1 + 2 * t - t ^ 2) * (1 - t ^ 2 + 2 * c * psi_0 - 2 * W_bar)) :
    W_of_t c psi_0 t ≤ W_bar := by
  unfold W_of_t q_of_t
  set d := 1 + 2 * t - t ^ 2
  have hd : 0 < d := q_denom_pos_of_mem_Icc ht0 ht1
  have h2d : 0 < 2 * d := by linarith
  have hmul : (2 * d) * ((1 - t ^ 2) / 2 - c * ((1 - t ^ 2) ^ 2 / (2 * d) - psi_0)) =
      d * (1 - t ^ 2 + 2 * c * psi_0) - c * (1 - t ^ 2) ^ 2 := by
    have hdiv : (2 * d) * ((1 - t ^ 2) ^ 2 / (2 * d)) = (1 - t ^ 2) ^ 2 :=
      mul_div_cancel₀ _ (ne_of_gt h2d)
    calc
      (2 * d) * ((1 - t ^ 2) / 2 - c * ((1 - t ^ 2) ^ 2 / (2 * d) - psi_0))
          = d * (1 - t ^ 2) - c * ((2 * d) * ((1 - t ^ 2) ^ 2 / (2 * d))) +
            2 * d * c * psi_0 := by ring
      _ = d * (1 - t ^ 2) - c * (1 - t ^ 2) ^ 2 + 2 * d * c * psi_0 := by rw [hdiv]
      _ = d * (1 - t ^ 2 + 2 * c * psi_0) - c * (1 - t ^ 2) ^ 2 := by ring
  nlinarith

/-- Bridge from `W_of_t c_lo psi_0 (sqrt(1 - 2G)) <= W_bar` to `G - kappa * m <= W_bar`
for all `G ∈ [0, 1/2]` and `m >= 0` satisfying `q_fn G <= psi_0 + S_0 * m`. -/
theorem net_profit_le_of_W_of_t_bound {G m S_0 psi_0 c_lo W_bar : ℝ}
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) (hm : 0 ≤ m)
    (hS : 0 < S_0) (hc_lo : c_lo ≤ kappa / S_0) (h_small : q_fn (35 / 100) ≥ psi_0)
    (hW_small : (35 : ℝ) / 100 ≤ W_bar)
    (h_risk : q_fn G ≤ psi_0 + S_0 * m)
    (hW : ∀ t, 0 ≤ t → t ≤ 1 → W_of_t c_lo psi_0 t ≤ W_bar) :
    G - kappa * m ≤ W_bar := by
  by_cases hG_sm : G ≤ 35 / 100
  · have : 0 ≤ kappa * m := mul_nonneg kappa_nonneg hm
    linarith
  · push Not at hG_sm
    have hq_ge : psi_0 ≤ q_fn G := by
      have hlt : q_fn (35 / 100) < q_fn G :=
        q_fn_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨hG0, hG1⟩ hG_sm
      linarith
    have hm_ge : (q_fn G - psi_0) / S_0 ≤ m := by
      rw [div_le_iff₀ hS]; linarith
    have h1 : G - kappa * m ≤ G - (kappa / S_0) * (q_fn G - psi_0) := by
      have := mul_le_mul_of_nonneg_left hm_ge kappa_nonneg
      have hrew : kappa * ((q_fn G - psi_0) / S_0) = kappa / S_0 * (q_fn G - psi_0) := by ring
      linarith
    have h2 : G - (kappa / S_0) * (q_fn G - psi_0) ≤ G - c_lo * (q_fn G - psi_0) := by
      have := mul_le_mul_of_nonneg_right hc_lo (sub_nonneg.mpr hq_ge)
      linarith
    set t := Real.sqrt (1 - 2 * G) with ht_def
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht1 : t ≤ 1 := by
      have htsq : t ^ 2 = 1 - 2 * G := Real.sq_sqrt (by linarith)
      nlinarith
    have hG_eq : G = (1 - t ^ 2) / 2 := by
      have htsq : t ^ 2 = 1 - 2 * G := Real.sq_sqrt (by linarith)
      linarith
    have hW_eq : G - c_lo * (q_fn G - psi_0) = W_of_t c_lo psi_0 t := by
      unfold W_of_t
      rw [← q_fn_eq_q_of_t hG0 hG1, hG_eq]
    linarith [hW t ht0 ht1]

/-- Elementary check that `q_fn (35/100) >= 85/1000` (in fact `~0.13646`). -/
theorem q_fn_35_hundredths_ge : (85 : ℝ) / 1000 ≤ q_fn (35 / 100) := by
  unfold q_fn denom_d
  have h1 : (0 : ℝ) ≤ 1 - 2 * (35 / 100) := by norm_num
  have hsq : Real.sqrt (1 - 2 * (35 / 100)) ≤ 3 / 5 := by
    have : Real.sqrt (1 - 2 * (35 / 100)) ^ 2 = 3 / 10 := by
      rw [Real.sq_sqrt h1]; norm_num
    nlinarith [Real.sqrt_nonneg (1 - 2 * (35 / 100))]
  have hden_pos : 0 < 35 / 100 + Real.sqrt (1 - 2 * (35 / 100)) := by
    linarith [Real.sqrt_nonneg (1 - 2 * (35 / 100))]
  rw [le_div_iff₀ hden_pos]
  nlinarith

/-! ## Section 7: Headline Theorems (Strict Upper Bounds `< 0.20`) -/

/-- **G24 Certified Bound** (`T = 5/4`, `S_0 = 0.915`, `psi_0 <= 0.085`):
for every `t ∈ [0, 1]`, `W_of_t (345604/1000000) (85/1000) t <= 39282084/100000000`. -/
theorem g24_cert_W_of_t_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    W_of_t (345604 / 1000000) (85 / 1000) t ≤ 39282084 / 100000000 := by
  apply W_of_t_le_of_quartic ht0 ht1
  exact quartic_nonneg_of_taylor_cert (t_0 := 228 / 1000) ht0 ht1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **G24 Certified Profit Bound (per player):**
`J <= 0.19641042 < 0.20 = f`. -/
theorem g24_cert_bound_J {J G m : ℝ}
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) (hm : 0 ≤ m)
    (hred : 2 * J ≤ G - kappa * m)
    (hrisk : q_fn G ≤ 85 / 1000 + (915 / 1000) * m) :
    J ≤ 19641042 / 100000000 ∧ J < f_entry := by
  have hc_lo : (345604 : ℝ) / 1000000 ≤ kappa / (915 / 1000) :=
    kappa_div_lower_bound (by norm_num) (by norm_num) (by norm_num)
  have h2J : G - kappa * m ≤ 39282084 / 100000000 :=
    net_profit_le_of_W_of_t_bound hG0 hG1 hm (by norm_num) hc_lo q_fn_35_hundredths_ge
      (by norm_num) hrisk (fun t ht0 ht1 => g24_cert_W_of_t_bound ht0 ht1)
  constructor
  · linarith
  · unfold f_entry; linarith

/-- **G24 Sharp Bound at Certified Parameters** (`T = 5/4`, `S_0 = 0.915`, `psi_0 <= 0.085`):
`J <= 0.19638550 < 0.20 = f`. -/
theorem g24_sharp_bound_J {J G m : ℝ}
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) (hm : 0 ≤ m)
    (hred : 2 * J ≤ G - kappa * m)
    (hrisk : q_fn G ≤ 85 / 1000 + (915 / 1000) * m) :
    J ≤ 1963855 / 10000000 ∧ J < f_entry := by
  have hc_lo : (345604 : ℝ) / 1000000 ≤ kappa / (915 / 1000) :=
    kappa_div_lower_bound (by norm_num) (by norm_num) (by norm_num)
  have hW : ∀ t, 0 ≤ t → t ≤ 1 →
      W_of_t (345604 / 1000000) (85 / 1000) t ≤ 392771 / 1000000 := by
    intro t ht0 ht1
    apply W_of_t_le_of_quartic ht0 ht1
    exact quartic_nonneg_of_taylor_cert (t_0 := 228 / 1000) ht0 ht1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2J : G - kappa * m ≤ 392771 / 1000000 :=
    net_profit_le_of_W_of_t_bound hG0 hG1 hm (by norm_num) hc_lo q_fn_35_hundredths_ge
      (by norm_num) hrisk hW
  constructor
  · linarith
  · unfold f_entry; linarith

/-- **G24 Exact `psi_1.25(0)` Bound** (`S_0 = 0.915`, `psi_0 <= 0.084833`):
`J <= 0.196381455 < 0.20 = f`. -/
theorem g24_exact_psi0_bound_J {J G m : ℝ}
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) (hm : 0 ≤ m)
    (hred : 2 * J ≤ G - kappa * m)
    (hrisk : q_fn G ≤ 84833 / 1000000 + (915 / 1000) * m) :
    J ≤ 196381455 / 1000000000 ∧ J < f_entry := by
  have hc_lo : (345604 : ℝ) / 1000000 ≤ kappa / (915 / 1000) :=
    kappa_div_lower_bound (by norm_num) (by norm_num) (by norm_num)
  have h_small : (84833 : ℝ) / 1000000 ≤ q_fn (35 / 100) := by
    linarith [q_fn_35_hundredths_ge]
  have hW : ∀ t, 0 ≤ t → t ≤ 1 →
      W_of_t (345604 / 1000000) (84833 / 1000000) t ≤ 39276291 / 100000000 := by
    intro t ht0 ht1
    apply W_of_t_le_of_quartic ht0 ht1
    exact quartic_nonneg_of_taylor_cert (t_0 := 228 / 1000) ht0 ht1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2J : G - kappa * m ≤ 39276291 / 100000000 :=
    net_profit_le_of_W_of_t_bound hG0 hG1 hm (by norm_num) hc_lo h_small
      (by norm_num) hrisk hW
  constructor
  · linarith
  · unfold f_entry; linarith

/-- **G24 Optimal `T*` Bound** (`S_0 = 0.921414`, `psi_0 <= 0.082562`):
`J <= 0.19625030 < 0.20 = f`. -/
theorem g24_optimal_T_star_bound_J {J G m : ℝ}
    (hG0 : 0 ≤ G) (hG1 : G ≤ 1 / 2) (hm : 0 ≤ m)
    (hred : 2 * J ≤ G - kappa * m)
    (hrisk : q_fn G ≤ 82562 / 1000000 + (921414 / 1000000) * m) :
    J ≤ 1962503 / 10000000 ∧ J < f_entry := by
  have hc_lo : (3431983 : ℝ) / 10000000 ≤ kappa / (921414 / 1000000) :=
    kappa_div_lower_bound (by norm_num) (by norm_num) (by norm_num)
  have h_small : (82562 : ℝ) / 1000000 ≤ q_fn (35 / 100) := by
    linarith [q_fn_35_hundredths_ge]
  have hW : ∀ t, 0 ≤ t → t ≤ 1 →
      W_of_t (3431983 / 10000000) (82562 / 1000000) t ≤ 3925006 / 10000000 := by
    intro t ht0 ht1
    apply W_of_t_le_of_quartic ht0 ht1
    exact quartic_nonneg_of_taylor_cert (t_0 := 2267 / 10000) ht0 ht1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2J : G - kappa * m ≤ 3925006 / 10000000 :=
    net_profit_le_of_W_of_t_bound hG0 hG1 hm (by norm_num) hc_lo h_small
      (by norm_num) hrisk hW
  constructor
  · linarith
  · unfold f_entry; linarith

/-- **End-to-end G24 Entry Deterrence Chain (Steps 1–5):**
combines Steps 1, 2, 3, and 5 for any symmetric strategy profile moments satisfying
the Bayesian projection-deficit and soft-threshold risk inequalities (including `G <= 0`). -/
theorem g24_unconditional_entry_deterrence
    {J G m e1 e2 p v_v v_z def_sq : ℝ}
    (hm : 0 ≤ m) (hJ : 2 * J = G - kappa * (e1 + e2)) (hm_tri : m ≤ e1 + e2)
    (hdef_nn : 0 ≤ def_sq) (hdef_eq : def_sq = 1 / 2 - G)
    (hp : 0 ≤ G → 1 / Real.sqrt 2 - Real.sqrt (1 / 2 - G) ≤ p)
    (hcs : G ^ 2 ≤ v_v * v_z) (hvv_le : v_v ≤ 1 - p ^ 2) (hvz_nn : 0 ≤ v_z)
    (hrisk : v_z ≤ 85 / 1000 + (915 / 1000) * m) :
    J ≤ 19641042 / 100000000 ∧ J < f_entry := by
  have hred : 2 * J ≤ G - kappa * m := step1_net_profit_reduction hJ hm_tri
  have hG1 : G ≤ 1 / 2 := G_le_half hdef_nn hdef_eq
  by_cases hG0 : G ≤ 0
  · have hlt : J < f_entry := step1_nonpos_G_trivial hred hG0 hm
    have hle : J ≤ 19641042 / 100000000 := by
      have : 0 ≤ kappa * m := mul_nonneg kappa_nonneg hm
      linarith
    exact ⟨hle, hlt⟩
  · push Not at hG0
    have hG0' : 0 ≤ G := le_of_lt hG0
    have hvv_d : v_v ≤ denom_d G :=
      le_trans hvv_le (step2_variance_upper_bound hG0' hG1 (hp hG0'))
    have hq_le : q_fn G ≤ 85 / 1000 + (915 / 1000) * m :=
      step3_q_le_risk hG0' hG1 hcs hvv_d hrisk hvz_nn
    exact g24_cert_bound_J hG0' hG1 hm hred hq_le

/-! ## Section 8: Concrete Semantic Witnesses and Negative Witness -/

/-- Witness at the near-maximizer `t = 228/1000` (`G = 0.474008`):
`W_of_t (345604/1000000) (85/1000) (228/1000) > 0.39276`, confirming tightness. -/
theorem witness_W_at_optimal_G :
    (39276 : ℝ) / 100000 < W_of_t (345604 / 1000000) (85 / 1000) (228 / 1000) := by
  unfold W_of_t q_of_t
  norm_num

/-- **Negative witness:** any bound tighter than `0.3927` (`J <= 0.19635`) fails for
the certified soft-threshold parameters `(c_lo = 345604/1000000, psi_0 = 85/1000)`. -/
theorem witness_tighter_bound_fails :
    ¬ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      W_of_t (345604 / 1000000) (85 / 1000) t ≤ 3927 / 10000 := by
  intro hall
  have h := hall (228 / 1000) (by norm_num) (by norm_num)
  linarith [witness_W_at_optimal_G]

/-- Boundary check at `G = 0` (`t = 1`): `W_of_t c psi_0 1 = c * psi_0`. -/
theorem witness_boundary_G_zero (c psi_0 : ℝ) : W_of_t c psi_0 1 = c * psi_0 := by
  unfold W_of_t q_of_t; norm_num

/-- Boundary check at `G = 1/2` (`t = 0`): `q_of_t 0 = 1/2` and `W_of_t < 0.36`. -/
theorem witness_boundary_G_half :
    q_of_t 0 = 1 / 2 ∧ W_of_t (345604 / 1000000) (85 / 1000) 0 < 36 / 100 := by
  unfold W_of_t q_of_t; norm_num

/-- Comparison against entry fee `1/5`, gross ceiling `1/4`, and total gross `1/2`. -/
theorem witness_beats_naive_bounds :
    (1962503 : ℝ) / 10000000 < 196381455 / 1000000000 ∧
    (196381455 : ℝ) / 1000000000 < 1963855 / 10000000 ∧
    (1963855 : ℝ) / 10000000 < 19641042 / 100000000 ∧
    (19641042 : ℝ) / 100000000 < f_entry ∧
    f_entry < gross_ceiling ∧
    gross_ceiling < 1 / 2 := by
  unfold f_entry gross_ceiling; norm_num

end G24SymmetricBound
