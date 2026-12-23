/-
  AstraUnrest00411Core.lean
  Standalone Lean 4 formalization of the tightened unrestricted single-bond
  certificates from ASTRA_V18_TIER4_VERDICT.md, Section B (Carbon F07 P1).

  Formalized components:
    1. Exact tightened polynomial nonnegativity:
         λ^2 * (r^2 + x)(s^2 + x)(d_w^2 + x)
           - [(p*s + f_1*r)^2 + (f_1 - p)^2 * x](a^2 + x) > 0
       for all x ≥ 0 and d_w ≥ 1.9897639 (covering the verified w ∈ [0.43672624658702,
       0.43672624658704]), together with the exact coefficient lower bounds from
       ASTRA_V18_TIER4_VERDICT.md Section B:
         - Baseline (λ = 0.50899):   (c0, c1, c2, c3) > (.02125, .09323, 18.143, .25907)
         - Optimized (λ = 0.4998188): (c0, c1, c2, c3) > (.00001478, .00004737, 21.595, .24981)
       and the rational transfer-norm squared bounds |H(iω)|^2 ≤ λ^2 for all ω : ℝ.
    2. Rigorous lower bound on exp(3/2) via the 16-term Taylor partial sum
       `Real.sum_le_exp_of_nonneg`:
         4.4816890703 < exp(3/2), hence exp(-3/2) < 1 / 4.4816890703.
    3. Exact closed-form bracket `B(u)`, residual variance `V(u)`, and rational
       interval enclosures of `V(w)` and `V(0.22)` for both tightened filters
       over `w ∈ [0.43672624658702, 0.43672624658704]`, plus the monotonicity
       check `0.3 * B(0.18) - B'(0.18) > 0`.
    4. Exact certification of the full expression
         certBound p f1 r s γ λ T w z
           = z * (1/√(1 + 2γV(0.22)) - 1/√(1 + 2γV(w)))
             - T * z^2 * λ^2 * [4γ^2 V(w) / (1 + 4γV(w))^(3/2)]
               / [2 * (1 - T * z * λ^2 * 4γ exp(-3/2))]
       proving for ALL T ∈ [7.50667866457335, 7.50667866457337] and
       w ∈ [0.43672624658702, 0.43672624658704]:
         - `certBound > 0.00411242741725` at z = 0.0304709537, λ = 0.4998188
         - `certBound > 0.00352682734513` at z = 0.027,        λ = 0.50899
         - `certBound > 0.00120316976469` at z = 0.007295470542, λ = 0.50899
    5. Semantic witnesses and `#print axioms` audit targets.

  Toolchain: leanprover/lean4:v4.36.0
  Hygiene:   set_option autoImplicit false; zero sorry/admit/axiom/native_decide/
             unsafe/extern/sorryAx.
-/

import Mathlib

set_option autoImplicit false

namespace Wave40AstraUnrest00411

open Real Finset

/-! ## Section 1: Witness 5 Primitives, Enclosures & Polynomial Definitions -/

/-- Witness 5 drift parameter `a = 0.3` and noise std `τ = 0.1`. -/
noncomputable def a_w5 : ℝ := 3 / 10
noncomputable def tau_w5 : ℝ := 1 / 10

/-- Tightened Witness 5 enclosures from ASTRA_V18_TIER4_VERDICT.md Section B. -/
noncomputable def T_hi_v18 : ℝ := 750667866457337 / 100000000000000
noncomputable def w_lo_v18 : ℝ := 43672624658702 / 100000000000000
noncomputable def w_hi_v18 : ℝ := 43672624658704 / 100000000000000
noncomputable def dw0_v18  : ℝ := 19897639146 / 10000000000

/-- Baseline tightened filter (`λ = 0.50899`). -/
noncomputable def lam_base : ℝ := 50899 / 100000
noncomputable def p_base   : ℝ := 9846 / 10000
noncomputable def f1_base  : ℝ := 10671 / 10000
noncomputable def r_base   : ℝ := 3040 / 10000
noncomputable def s_base   : ℝ := 81244 / 10000
noncomputable def gam_base : ℝ := 42085 / 10000

/-- Optimized tightened filter (`λ = 0.4998188`). -/
noncomputable def lam_opt : ℝ := 4998188 / 10000000
noncomputable def p_opt   : ℝ := 969757 / 1000000
noncomputable def f1_opt  : ℝ := 1101085 / 1000000
noncomputable def r_opt   : ℝ := 303636 / 1000000
noncomputable def s_opt   : ℝ := 9080828 / 1000000
noncomputable def gam_opt : ℝ := 2605084 / 1000000

/-- Polynomial numerator of `λ^2 - |H(iω)|^2` in `x = ω^2`:
    `λ^2 * (r^2 + x)(s^2 + x)(d_w^2 + x) - [(p*s + f_1*r)^2 + (f_1 - p)^2 * x](a^2 + x)`. -/
def polyDiff (p f1 r s a d_w lam x : ℝ) : ℝ :=
  lam ^ 2 * (r ^ 2 + x) * (s ^ 2 + x) * (d_w ^ 2 + x) -
    ((p * s + f1 * r) ^ 2 + (f1 - p) ^ 2 * x) * (a ^ 2 + x)

/-- Ascending polynomial coefficients `(c0, c1, c2, c3)` of `polyDiff`. -/
def c0Of (p f1 r s a d_w lam : ℝ) : ℝ :=
  lam ^ 2 * (r ^ 2 * s ^ 2 * d_w ^ 2) - (p * s + f1 * r) ^ 2 * a ^ 2

def c1Of (p f1 r s a d_w lam : ℝ) : ℝ :=
  lam ^ 2 * (r ^ 2 * s ^ 2 + r ^ 2 * d_w ^ 2 + s ^ 2 * d_w ^ 2) -
    ((p * s + f1 * r) ^ 2 + (f1 - p) ^ 2 * a ^ 2)

def c2Of (p f1 r s d_w lam : ℝ) : ℝ :=
  lam ^ 2 * (r ^ 2 + s ^ 2 + d_w ^ 2) - (f1 - p) ^ 2

def c3Of (lam : ℝ) : ℝ :=
  lam ^ 2

theorem polyDiff_expand (p f1 r s a d_w lam x : ℝ) :
    polyDiff p f1 r s a d_w lam x =
      c0Of p f1 r s a d_w lam +
      c1Of p f1 r s a d_w lam * x +
      c2Of p f1 r s d_w lam * x ^ 2 +
      c3Of lam * x ^ 3 := by
  unfold polyDiff c0Of c1Of c2Of c3Of
  ring

theorem polyDiff_mono_dw {p f1 r s a d0 d lam x : ℝ}
    (hd0 : 0 ≤ d0) (hd : d0 ≤ d) (hx : 0 ≤ x) :
    polyDiff p f1 r s a d0 lam x ≤ polyDiff p f1 r s a d lam x := by
  unfold polyDiff
  have hsq : d0 ^ 2 ≤ d ^ 2 := by nlinarith
  have hfac : 0 ≤ lam ^ 2 * (r ^ 2 + x) * (s ^ 2 + x) := by positivity
  nlinarith

/-- Baseline (`λ = 0.50899`) coefficient bounds from ASTRA_V18_TIER4_VERDICT.md Section B:
    `(c0, c1, c2, c3) > (0.02125, 0.09323, 18.143, 0.25907)`. -/
theorem base_coeff_bounds :
    2125 / 100000 < c0Of p_base f1_base r_base s_base a_w5 dw0_v18 lam_base ∧
    9323 / 100000 < c1Of p_base f1_base r_base s_base a_w5 dw0_v18 lam_base ∧
    18143 / 1000 < c2Of p_base f1_base r_base s_base dw0_v18 lam_base ∧
    25907 / 100000 < c3Of lam_base := by
  unfold c0Of c1Of c2Of c3Of p_base f1_base r_base s_base a_w5 dw0_v18 lam_base
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Optimized (`λ = 0.4998188`) coefficient bounds from ASTRA_V18_TIER4_VERDICT.md Section B:
    `(c0, c1, c2, c3) > (0.00001478, 0.00004737, 21.595, 0.24981)`. -/
theorem opt_coeff_bounds :
    1478 / 100000000 < c0Of p_opt f1_opt r_opt s_opt a_w5 dw0_v18 lam_opt ∧
    4737 / 100000000 < c1Of p_opt f1_opt r_opt s_opt a_w5 dw0_v18 lam_opt ∧
    21595 / 1000 < c2Of p_opt f1_opt r_opt s_opt dw0_v18 lam_opt ∧
    24981 / 100000 < c3Of lam_opt := by
  unfold c0Of c1Of c2Of c3Of p_opt f1_opt r_opt s_opt a_w5 dw0_v18 lam_opt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Strict polynomial positivity for baseline (`λ = 0.50899`) for all `x ≥ 0` and `d_w ≥ 1.9897639`. -/
theorem polyDiff_base_pos {d_w x : ℝ} (hdw : dw0_v18 ≤ d_w) (hx : 0 ≤ x) :
    0 < polyDiff p_base f1_base r_base s_base a_w5 d_w lam_base x := by
  have hd0 : 0 ≤ dw0_v18 := by unfold dw0_v18; norm_num
  have hmono := polyDiff_mono_dw (p := p_base) (f1 := f1_base) (r := r_base) (s := s_base)
    (a := a_w5) (lam := lam_base) hd0 hdw hx
  have ⟨hc0, hc1, hc2, hc3⟩ := base_coeff_bounds
  have hexp := polyDiff_expand p_base f1_base r_base s_base a_w5 dw0_v18 lam_base x
  have hpos :
      0 < c0Of p_base f1_base r_base s_base a_w5 dw0_v18 lam_base +
          c1Of p_base f1_base r_base s_base a_w5 dw0_v18 lam_base * x +
          c2Of p_base f1_base r_base s_base dw0_v18 lam_base * x ^ 2 +
          c3Of lam_base * x ^ 3 := by
    have h1 : 0 ≤ c1Of p_base f1_base r_base s_base a_w5 dw0_v18 lam_base * x :=
      mul_nonneg (by linarith) hx
    have h2 : 0 ≤ c2Of p_base f1_base r_base s_base dw0_v18 lam_base * x ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg x)
    have h3 : 0 ≤ c3Of lam_base * x ^ 3 :=
      mul_nonneg (by linarith) (pow_nonneg hx 3)
    linarith
  linarith

/-- Strict polynomial positivity for optimized (`λ = 0.4998188`) for all `x ≥ 0` and `d_w ≥ 1.9897639`. -/
theorem polyDiff_opt_pos {d_w x : ℝ} (hdw : dw0_v18 ≤ d_w) (hx : 0 ≤ x) :
    0 < polyDiff p_opt f1_opt r_opt s_opt a_w5 d_w lam_opt x := by
  have hd0 : 0 ≤ dw0_v18 := by unfold dw0_v18; norm_num
  have hmono := polyDiff_mono_dw (p := p_opt) (f1 := f1_opt) (r := r_opt) (s := s_opt)
    (a := a_w5) (lam := lam_opt) hd0 hdw hx
  have ⟨hc0, hc1, hc2, hc3⟩ := opt_coeff_bounds
  have hexp := polyDiff_expand p_opt f1_opt r_opt s_opt a_w5 dw0_v18 lam_opt x
  have hpos :
      0 < c0Of p_opt f1_opt r_opt s_opt a_w5 dw0_v18 lam_opt +
          c1Of p_opt f1_opt r_opt s_opt a_w5 dw0_v18 lam_opt * x +
          c2Of p_opt f1_opt r_opt s_opt dw0_v18 lam_opt * x ^ 2 +
          c3Of lam_opt * x ^ 3 := by
    have h1 : 0 ≤ c1Of p_opt f1_opt r_opt s_opt a_w5 dw0_v18 lam_opt * x :=
      mul_nonneg (by linarith) hx
    have h2 : 0 ≤ c2Of p_opt f1_opt r_opt s_opt dw0_v18 lam_opt * x ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg x)
    have h3 : 0 ≤ c3Of lam_opt * x ^ 3 :=
      mul_nonneg (by linarith) (pow_nonneg hx 3)
    linarith
  linarith

/-- Squared transfer magnitude `|H(iω)|^2`. -/
noncomputable def transferNormSq (p f1 r s a d_w ω : ℝ) : ℝ :=
  (((p * s + f1 * r) ^ 2 + (f1 - p) ^ 2 * ω ^ 2) * (a ^ 2 + ω ^ 2)) /
    ((r ^ 2 + ω ^ 2) * (s ^ 2 + ω ^ 2) * (d_w ^ 2 + ω ^ 2))

theorem transferNormSq_base_le {d_w ω : ℝ} (hdw : dw0_v18 ≤ d_w) :
    transferNormSq p_base f1_base r_base s_base a_w5 d_w ω ≤ lam_base ^ 2 := by
  have hden_pos : 0 < (r_base ^ 2 + ω ^ 2) * (s_base ^ 2 + ω ^ 2) * (d_w ^ 2 + ω ^ 2) := by
    have hr : 0 < r_base ^ 2 := by unfold r_base; norm_num
    have hs : 0 < s_base ^ 2 := by unfold s_base; norm_num
    have hd : 0 < d_w ^ 2 := by
      have : 0 < dw0_v18 := by unfold dw0_v18; norm_num
      nlinarith
    positivity
  unfold transferNormSq
  rw [div_le_iff₀ hden_pos]
  have hp := polyDiff_base_pos hdw (sq_nonneg ω)
  unfold polyDiff at hp
  linarith

theorem transferNormSq_opt_le {d_w ω : ℝ} (hdw : dw0_v18 ≤ d_w) :
    transferNormSq p_opt f1_opt r_opt s_opt a_w5 d_w ω ≤ lam_opt ^ 2 := by
  have hden_pos : 0 < (r_opt ^ 2 + ω ^ 2) * (s_opt ^ 2 + ω ^ 2) * (d_w ^ 2 + ω ^ 2) := by
    have hr : 0 < r_opt ^ 2 := by unfold r_opt; norm_num
    have hs : 0 < s_opt ^ 2 := by unfold s_opt; norm_num
    have hd : 0 < d_w ^ 2 := by
      have : 0 < dw0_v18 := by unfold dw0_v18; norm_num
      nlinarith
    positivity
  unfold transferNormSq
  rw [div_le_iff₀ hden_pos]
  have hp := polyDiff_opt_pos hdw (sq_nonneg ω)
  unfold polyDiff at hp
  linarith

/-! ## Section 2: Certified Lower Bound on `exp(3/2)` via 16-Term Taylor Sum -/

/-- Rational lower bound on `exp(3/2)` proved via the 16-term Taylor partial sum. -/
theorem exp_three_halves_gt :
    (44816890703 / 10000000000 : ℝ) < Real.exp (3 / 2) := by
  have hsum :
      (∑ i ∈ Finset.range 16, (3 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤
        Real.exp (3 / 2) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 16
  have hnum :
      (44816890703 / 10000000000 : ℝ) <
        ∑ i ∈ Finset.range 16, (3 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hnum hsum

theorem exp_neg_three_halves_lt :
    Real.exp (-(3 / 2 : ℝ)) < 10000000000 / 44816890703 := by
  have hpos : (0 : ℝ) < 44816890703 / 10000000000 := by norm_num
  have hlt := exp_three_halves_gt
  rw [Real.exp_neg]
  have hinv : (Real.exp (3 / 2))⁻¹ < (44816890703 / 10000000000 : ℝ)⁻¹ :=
    inv_strictAnti₀ hpos hlt
  have heq : (44816890703 / 10000000000 : ℝ)⁻¹ = 10000000000 / 44816890703 := by norm_num
  linarith

/-! ## Section 3: Closed-Form `B(u)`, `V(u)`, Monotonicity & Rational Interval Enclosures -/

/-- Bracket function `B(u) = p / (r + a) + f1 / (s + 1/u - a)`. -/
noncomputable def B_u (p f1 r s u : ℝ) : ℝ :=
  p / (r + a_w5) + f1 / (s + 1 / u - a_w5)

/-- Derivative `B'(u) = f1 / (u^2 * (s + 1/u - a)^2)`. -/
noncomputable def B_prime_u (f1 s u : ℝ) : ℝ :=
  f1 / (u ^ 2 * (s + 1 / u - a_w5) ^ 2)

/-- Closed-form stationary residual variance `V(u)`. -/
noncomputable def V_u (p f1 r s u : ℝ) : ℝ :=
  1 / (2 * a_w5) + tau_w5 ^ 2 + p ^ 2 / (2 * r) + f1 ^ 2 / (2 * s) -
    2 * Real.sqrt (1 - 2 * a_w5 * u) * B_u p f1 r s u

/-- Monotonicity bracket check `0.3 * B(0.18) - B'(0.18) > 0` for both tightened filters. -/
theorem monotonicity_bracket_both :
    0 < a_w5 * B_u p_base f1_base r_base s_base (18 / 100) -
        B_prime_u f1_base s_base (18 / 100) ∧
    0 < a_w5 * B_u p_opt f1_opt r_opt s_opt (18 / 100) -
        B_prime_u f1_opt s_opt (18 / 100) := by
  constructor <;> norm_num [a_w5, B_u, B_prime_u, p_base, f1_base, r_base, s_base,
    p_opt, f1_opt, r_opt, s_opt]

/-- Helper: `B_u` is monotone on `(0, ∞)` when `f1 ≥ 0` and `s - a > 0`. -/
theorem B_u_mono {p f1 r s u1 u2 : ℝ}
    (hf1 : 0 ≤ f1) (hsa : 0 ≤ s - a_w5) (hu1 : 0 < u1) (h12 : u1 ≤ u2) :
    B_u p f1 r s u1 ≤ B_u p f1 r s u2 := by
  unfold B_u
  have hu2 : 0 < u2 := lt_of_lt_of_le hu1 h12
  have hinv : 1 / u2 ≤ 1 / u1 := one_div_le_one_div_of_le hu1 h12
  have hd2_pos : 0 < s + 1 / u2 - a_w5 := by
    have : 0 < 1 / u2 := one_div_pos.mpr hu2
    linarith
  have hdiv : f1 / (s + 1 / u1 - a_w5) ≤ f1 / (s + 1 / u2 - a_w5) :=
    div_le_div_of_nonneg_left hf1 hd2_pos (by linarith)
  linarith

/-- Rational interval enclosure of `√(1 - 2*a*w)` for `w ∈ [w_lo_v18, w_hi_v18]`. -/
theorem sqrt_Aw_enclosure {w : ℝ} (hlo : w_lo_v18 ≤ w) (hhi : w ≤ w_hi_v18) :
    (8590484573339131 / 10000000000000000 : ℝ) ≤ Real.sqrt (1 - 2 * a_w5 * w) ∧
      Real.sqrt (1 - 2 * a_w5 * w) ≤ 8590484573339202 / 10000000000000000 := by
  have ha : 0 < a_w5 := by unfold a_w5; norm_num
  have harg_lo : (8590484573339131 / 10000000000000000 : ℝ) ^ 2 ≤ 1 - 2 * a_w5 * w := by
    have h1 : 1 - 2 * a_w5 * w_hi_v18 ≤ 1 - 2 * a_w5 * w := by nlinarith
    have h2 : (8590484573339131 / 10000000000000000 : ℝ) ^ 2 ≤ 1 - 2 * a_w5 * w_hi_v18 := by
      unfold a_w5 w_hi_v18; norm_num
    linarith
  have harg_hi : 1 - 2 * a_w5 * w ≤ (8590484573339202 / 10000000000000000 : ℝ) ^ 2 := by
    have h1 : 1 - 2 * a_w5 * w ≤ 1 - 2 * a_w5 * w_lo_v18 := by nlinarith
    have h2 : 1 - 2 * a_w5 * w_lo_v18 ≤ (8590484573339202 / 10000000000000000 : ℝ) ^ 2 := by
      unfold a_w5 w_lo_v18; norm_num
    linarith
  constructor
  · exact (Real.le_sqrt (by norm_num) (le_trans (sq_nonneg _) harg_lo)).mpr harg_lo
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, harg_hi⟩

/-- Rational interval enclosure of `√(1 - 2*a*0.22)`. -/
theorem sqrt_A22_enclosure :
    (9316651759081692 / 10000000000000000 : ℝ) ≤ Real.sqrt (1 - 2 * a_w5 * (22 / 100)) ∧
      Real.sqrt (1 - 2 * a_w5 * (22 / 100)) ≤ 9316651759081693 / 10000000000000000 := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by unfold a_w5; norm_num)).mpr (by unfold a_w5; norm_num)
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by unfold a_w5; norm_num⟩

/-- Exact rational enclosure of `V(w)` for the baseline filter (`λ = 0.50899`). -/
theorem Vw_base_enclosure {w : ℝ} (hlo : w_lo_v18 ≤ w) (hhi : w ≤ w_hi_v18) :
    (3592206284810364 / 10000000000000000 : ℝ) ≤ V_u p_base f1_base r_base s_base w ∧
      V_u p_base f1_base r_base s_base w ≤ 3592206284810630 / 10000000000000000 := by
  have ⟨hs_lo, hs_hi⟩ := sqrt_Aw_enclosure hlo hhi
  have hB_lo : B_u p_base f1_base r_base s_base w_lo_v18 ≤ B_u p_base f1_base r_base s_base w :=
    B_u_mono (by unfold f1_base; norm_num) (by unfold s_base a_w5; norm_num)
      (by unfold w_lo_v18; norm_num) hlo
  have hB_hi : B_u p_base f1_base r_base s_base w ≤ B_u p_base f1_base r_base s_base w_hi_v18 :=
    B_u_mono (by unfold f1_base; norm_num) (by unfold s_base a_w5; norm_num)
      (lt_of_lt_of_le (by unfold w_lo_v18; norm_num) hlo) hhi
  have hB_pos : 0 ≤ B_u p_base f1_base r_base s_base w_lo_v18 := by
    unfold B_u p_base f1_base r_base s_base a_w5 w_lo_v18; norm_num
  have hB_hi_nn : 0 ≤ B_u p_base f1_base r_base s_base w := le_trans hB_pos hB_lo
  have hprod_hi :
      Real.sqrt (1 - 2 * a_w5 * w) * B_u p_base f1_base r_base s_base w ≤
        (8590484573339202 / 10000000000000000) * B_u p_base f1_base r_base s_base w_hi_v18 :=
    mul_le_mul hs_hi hB_hi hB_hi_nn (by norm_num)
  have hprod_lo :
      (8590484573339131 / 10000000000000000) * B_u p_base f1_base r_base s_base w_lo_v18 ≤
        Real.sqrt (1 - 2 * a_w5 * w) * B_u p_base f1_base r_base s_base w :=
    mul_le_mul hs_lo hB_lo hB_pos (Real.sqrt_nonneg _)
  unfold V_u
  constructor
  · have hnum :
        (3592206284810364 / 10000000000000000 : ℝ) ≤
          1 / (2 * a_w5) + tau_w5 ^ 2 + p_base ^ 2 / (2 * r_base) + f1_base ^ 2 / (2 * s_base) -
            2 * ((8590484573339202 / 10000000000000000) *
              B_u p_base f1_base r_base s_base w_hi_v18) := by
      norm_num [a_w5, tau_w5, p_base, f1_base, r_base, s_base, B_u, w_hi_v18]
    linarith
  · have hnum :
        1 / (2 * a_w5) + tau_w5 ^ 2 + p_base ^ 2 / (2 * r_base) + f1_base ^ 2 / (2 * s_base) -
            2 * ((8590484573339131 / 10000000000000000) *
              B_u p_base f1_base r_base s_base w_lo_v18) ≤
          (3592206284810630 / 10000000000000000 : ℝ) := by
      norm_num [a_w5, tau_w5, p_base, f1_base, r_base, s_base, B_u, w_lo_v18]
    linarith

/-- Exact rational enclosure of `V(0.22)` for the baseline filter (`λ = 0.50899`). -/
theorem V22_base_enclosure :
    (1429972005327680 / 10000000000000000 : ℝ) ≤ V_u p_base f1_base r_base s_base (22 / 100) ∧
      V_u p_base f1_base r_base s_base (22 / 100) ≤ 1429972005327685 / 10000000000000000 := by
  have ⟨hs_lo, hs_hi⟩ := sqrt_A22_enclosure
  have hB_pos : 0 ≤ B_u p_base f1_base r_base s_base (22 / 100) := by
    unfold B_u p_base f1_base r_base s_base a_w5; norm_num
  have hprod_hi := mul_le_mul_of_nonneg_right hs_hi hB_pos
  have hprod_lo := mul_le_mul_of_nonneg_right hs_lo hB_pos
  unfold V_u
  constructor
  · have hnum :
        (1429972005327680 / 10000000000000000 : ℝ) ≤
          1 / (2 * a_w5) + tau_w5 ^ 2 + p_base ^ 2 / (2 * r_base) + f1_base ^ 2 / (2 * s_base) -
            2 * ((9316651759081693 / 10000000000000000) *
              B_u p_base f1_base r_base s_base (22 / 100)) := by
      norm_num [a_w5, tau_w5, p_base, f1_base, r_base, s_base, B_u]
    linarith
  · have hnum :
        1 / (2 * a_w5) + tau_w5 ^ 2 + p_base ^ 2 / (2 * r_base) + f1_base ^ 2 / (2 * s_base) -
            2 * ((9316651759081692 / 10000000000000000) *
              B_u p_base f1_base r_base s_base (22 / 100)) ≤
          (1429972005327685 / 10000000000000000 : ℝ) := by
      norm_num [a_w5, tau_w5, p_base, f1_base, r_base, s_base, B_u]
    linarith

/-- Exact rational enclosure of `V(w)` for the optimized filter (`λ = 0.4998188`). -/
theorem Vw_opt_enclosure {w : ℝ} (hlo : w_lo_v18 ≤ w) (hhi : w ≤ w_hi_v18) :
    (3609838356707255 / 10000000000000000 : ℝ) ≤ V_u p_opt f1_opt r_opt s_opt w ∧
      V_u p_opt f1_opt r_opt s_opt w ≤ 3609838356707514 / 10000000000000000 := by
  have ⟨hs_lo, hs_hi⟩ := sqrt_Aw_enclosure hlo hhi
  have hB_lo : B_u p_opt f1_opt r_opt s_opt w_lo_v18 ≤ B_u p_opt f1_opt r_opt s_opt w :=
    B_u_mono (by unfold f1_opt; norm_num) (by unfold s_opt a_w5; norm_num)
      (by unfold w_lo_v18; norm_num) hlo
  have hB_hi : B_u p_opt f1_opt r_opt s_opt w ≤ B_u p_opt f1_opt r_opt s_opt w_hi_v18 :=
    B_u_mono (by unfold f1_opt; norm_num) (by unfold s_opt a_w5; norm_num)
      (lt_of_lt_of_le (by unfold w_lo_v18; norm_num) hlo) hhi
  have hB_pos : 0 ≤ B_u p_opt f1_opt r_opt s_opt w_lo_v18 := by
    unfold B_u p_opt f1_opt r_opt s_opt a_w5 w_lo_v18; norm_num
  have hB_hi_nn : 0 ≤ B_u p_opt f1_opt r_opt s_opt w := le_trans hB_pos hB_lo
  have hprod_hi :
      Real.sqrt (1 - 2 * a_w5 * w) * B_u p_opt f1_opt r_opt s_opt w ≤
        (8590484573339202 / 10000000000000000) * B_u p_opt f1_opt r_opt s_opt w_hi_v18 :=
    mul_le_mul hs_hi hB_hi hB_hi_nn (by norm_num)
  have hprod_lo :
      (8590484573339131 / 10000000000000000) * B_u p_opt f1_opt r_opt s_opt w_lo_v18 ≤
        Real.sqrt (1 - 2 * a_w5 * w) * B_u p_opt f1_opt r_opt s_opt w :=
    mul_le_mul hs_lo hB_lo hB_pos (Real.sqrt_nonneg _)
  unfold V_u
  constructor
  · have hnum :
        (3609838356707255 / 10000000000000000 : ℝ) ≤
          1 / (2 * a_w5) + tau_w5 ^ 2 + p_opt ^ 2 / (2 * r_opt) + f1_opt ^ 2 / (2 * s_opt) -
            2 * ((8590484573339202 / 10000000000000000) *
              B_u p_opt f1_opt r_opt s_opt w_hi_v18) := by
      norm_num [a_w5, tau_w5, p_opt, f1_opt, r_opt, s_opt, B_u, w_hi_v18]
    linarith
  · have hnum :
        1 / (2 * a_w5) + tau_w5 ^ 2 + p_opt ^ 2 / (2 * r_opt) + f1_opt ^ 2 / (2 * s_opt) -
            2 * ((8590484573339131 / 10000000000000000) *
              B_u p_opt f1_opt r_opt s_opt w_lo_v18) ≤
          (3609838356707514 / 10000000000000000 : ℝ) := by
      norm_num [a_w5, tau_w5, p_opt, f1_opt, r_opt, s_opt, B_u, w_lo_v18]
    linarith

/-- Exact rational enclosure of `V(0.22)` for the optimized filter (`λ = 0.4998188`). -/
theorem V22_opt_enclosure :
    (1445872575777341 / 10000000000000000 : ℝ) ≤ V_u p_opt f1_opt r_opt s_opt (22 / 100) ∧
      V_u p_opt f1_opt r_opt s_opt (22 / 100) ≤ 1445872575777346 / 10000000000000000 := by
  have ⟨hs_lo, hs_hi⟩ := sqrt_A22_enclosure
  have hB_pos : 0 ≤ B_u p_opt f1_opt r_opt s_opt (22 / 100) := by
    unfold B_u p_opt f1_opt r_opt s_opt a_w5; norm_num
  have hprod_hi := mul_le_mul_of_nonneg_right hs_hi hB_pos
  have hprod_lo := mul_le_mul_of_nonneg_right hs_lo hB_pos
  unfold V_u
  constructor
  · have hnum :
        (1445872575777341 / 10000000000000000 : ℝ) ≤
          1 / (2 * a_w5) + tau_w5 ^ 2 + p_opt ^ 2 / (2 * r_opt) + f1_opt ^ 2 / (2 * s_opt) -
            2 * ((9316651759081693 / 10000000000000000) *
              B_u p_opt f1_opt r_opt s_opt (22 / 100)) := by
      norm_num [a_w5, tau_w5, p_opt, f1_opt, r_opt, s_opt, B_u]
    linarith
  · have hnum :
        1 / (2 * a_w5) + tau_w5 ^ 2 + p_opt ^ 2 / (2 * r_opt) + f1_opt ^ 2 / (2 * s_opt) -
            2 * ((9316651759081692 / 10000000000000000) *
              B_u p_opt f1_opt r_opt s_opt (22 / 100)) ≤
          (1445872575777346 / 10000000000000000 : ℝ) := by
      norm_num [a_w5, tau_w5, p_opt, f1_opt, r_opt, s_opt, B_u]
    linarith

/-! ## Section 4: Exact Certificate Lower Bounds (ASTRA_V18_TIER4_VERDICT.md Section B) -/

/-- Exact advantage `A = 1/√(1 + 2γV(0.22)) - 1/√(1 + 2γV(w))`. -/
noncomputable def advOf (p f1 r s gam w : ℝ) : ℝ :=
  1 / Real.sqrt (1 + 2 * gam * V_u p f1 r s (22 / 100)) -
    1 / Real.sqrt (1 + 2 * gam * V_u p f1 r s w)

/-- Exact proof expression from ASTRA_V18_TIER4_VERDICT.md Section B:
    `z*A - T*z^2*λ^2 * [4γ^2*V(w) / (√(1+4γV(w)))^3] / [2 * (1 - T*z*λ^2 * 4γ*exp(-3/2))]`. -/
noncomputable def certBound (p f1 r s gam lam T w z : ℝ) : ℝ :=
  let Vw := V_u p f1 r s w
  let resp := 4 * gam ^ 2 * Vw / (Real.sqrt (1 + 4 * gam * Vw)) ^ 3
  let denom := 1 - T * z * lam ^ 2 * (4 * gam * Real.exp (-(3 / 2 : ℝ)))
  z * advOf p f1 r s gam w - T * z ^ 2 * lam ^ 2 * resp / (2 * denom)

/-- Helper: general lower bound on `certBound` from abstract enclosures (keeps kernel checks fast). -/
theorem certBound_lower_of_enclosures
    {p f1 r s gam lam T T_hi exp_ub w z Vw_lo Vw_hi V22_hi r22_hi rw_lo t4_lo target : ℝ}
    (hgam : 0 ≤ gam) (hz : 0 ≤ z) (hT0 : 0 ≤ T) (hT_hi : T ≤ T_hi)
    (hexp_lt : Real.exp (-(3 / 2 : ℝ)) ≤ exp_ub)
    (hVw_lo : Vw_lo ≤ V_u p f1 r s w) (hVw_hi : V_u p f1 r s w ≤ Vw_hi)
    (hV22_nn : 0 ≤ V_u p f1 r s (22 / 100))
    (hV22_hi : V_u p f1 r s (22 / 100) ≤ V22_hi)
    (hVw_lo_nn : 0 ≤ Vw_lo)
    (hr22_pos : 0 < r22_hi) (hr22_sq : 1 + 2 * gam * V22_hi ≤ r22_hi ^ 2)
    (hrw_pos : 0 < rw_lo) (hrw_sq : rw_lo ^ 2 ≤ 1 + 2 * gam * Vw_lo)
    (ht4_pos : 0 < t4_lo) (ht4_sq : t4_lo ^ 2 ≤ 1 + 4 * gam * Vw_lo)
    (hdenom_pos : 0 < 1 - T_hi * z * lam ^ 2 * (4 * gam * exp_ub))
    (hfinal :
      target <
        z * (1 / r22_hi - 1 / rw_lo) -
          T_hi * z ^ 2 * lam ^ 2 * (4 * gam ^ 2 * Vw_hi / t4_lo ^ 3) /
            (2 * (1 - T_hi * z * lam ^ 2 * (4 * gam * exp_ub)))) :
    target < certBound p f1 r s gam lam T w z := by
  set Vw := V_u p f1 r s w
  set V22 := V_u p f1 r s (22 / 100)
  have hT_hi_nn : 0 ≤ T_hi := le_trans hT0 hT_hi
  have hV22_sqrt : Real.sqrt (1 + 2 * gam * V22) ≤ r22_hi := by
    refine Real.sqrt_le_iff.mpr ⟨le_of_lt hr22_pos, ?_⟩
    have hmul : 2 * gam * V22 ≤ 2 * gam * V22_hi :=
      mul_le_mul_of_nonneg_left hV22_hi (by linarith)
    linarith [hr22_sq, hmul]
  have hVw_sqrt : rw_lo ≤ Real.sqrt (1 + 2 * gam * Vw) := by
    have hmul : 2 * gam * Vw_lo ≤ 2 * gam * Vw :=
      mul_le_mul_of_nonneg_left hVw_lo (by linarith)
    exact (Real.le_sqrt (le_of_lt hrw_pos) (by linarith [sq_nonneg rw_lo, hrw_sq, hmul])).mpr
      (by linarith [hrw_sq, hmul])
  have hadv_pos22 : 0 < Real.sqrt (1 + 2 * gam * V22) :=
    Real.sqrt_pos.mpr (by linarith [mul_nonneg (show 0 ≤ 2 * gam by linarith) hV22_nn])
  have hadv_ge : 1 / r22_hi - 1 / rw_lo ≤ advOf p f1 r s gam w := by
    unfold advOf
    change 1 / r22_hi - 1 / rw_lo ≤
      1 / Real.sqrt (1 + 2 * gam * V22) - 1 / Real.sqrt (1 + 2 * gam * Vw)
    have h1 := one_div_le_one_div_of_le hadv_pos22 hV22_sqrt
    have h2 := one_div_le_one_div_of_le hrw_pos hVw_sqrt
    linarith
  have ht4_le : t4_lo ≤ Real.sqrt (1 + 4 * gam * Vw) := by
    have hmul : 4 * gam * Vw_lo ≤ 4 * gam * Vw :=
      mul_le_mul_of_nonneg_left hVw_lo (by linarith)
    exact (Real.le_sqrt (le_of_lt ht4_pos) (by linarith [sq_nonneg t4_lo, ht4_sq, hmul])).mpr
      (by linarith [ht4_sq, hmul])
  have hV_nn : 0 ≤ Vw := le_trans hVw_lo_nn hVw_lo
  have hnum_r_nn : 0 ≤ 4 * gam ^ 2 * Vw :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg gam)) hV_nn
  have hresp_le :
      4 * gam ^ 2 * Vw / (Real.sqrt (1 + 4 * gam * Vw)) ^ 3 ≤
        4 * gam ^ 2 * Vw_hi / t4_lo ^ 3 := by
    have hnum_le : 4 * gam ^ 2 * Vw ≤ 4 * gam ^ 2 * Vw_hi :=
      mul_le_mul_of_nonneg_left hVw_hi (mul_nonneg (by norm_num) (sq_nonneg gam))
    have ht4_pow_pos : 0 < t4_lo ^ 3 := pow_pos ht4_pos 3
    have ht4_pow_le : t4_lo ^ 3 ≤ (Real.sqrt (1 + 4 * gam * Vw)) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt ht4_pos) ht4_le 3
    exact le_trans
      (div_le_div_of_nonneg_left hnum_r_nn ht4_pow_pos ht4_pow_le)
      (div_le_div_of_nonneg_right hnum_le (le_of_lt ht4_pow_pos))
  have hdenom_ge :
      1 - T_hi * z * lam ^ 2 * (4 * gam * exp_ub) ≤
        1 - T * z * lam ^ 2 * (4 * gam * Real.exp (-(3 / 2 : ℝ))) := by
    have hzl : 0 ≤ z * lam ^ 2 := mul_nonneg hz (sq_nonneg lam)
    have hTz_le : T * z * lam ^ 2 ≤ T_hi * z * lam ^ 2 := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hT_hi hzl
    have hm_le : 4 * gam * Real.exp (-(3 / 2 : ℝ)) ≤ 4 * gam * exp_ub :=
      mul_le_mul_of_nonneg_left hexp_lt (by linarith)
    have hm_nn : 0 ≤ 4 * gam * Real.exp (-(3 / 2 : ℝ)) :=
      mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    have hTz_hi_nn : 0 ≤ T_hi * z * lam ^ 2 := mul_nonneg (mul_nonneg hT_hi_nn hz) (sq_nonneg lam)
    have hprod_le := mul_le_mul hTz_le hm_le hm_nn hTz_hi_nn
    linarith
  have hpen_le :
      T * z ^ 2 * lam ^ 2 *
          (4 * gam ^ 2 * Vw / (Real.sqrt (1 + 4 * gam * Vw)) ^ 3) /
          (2 * (1 - T * z * lam ^ 2 * (4 * gam * Real.exp (-(3 / 2 : ℝ))))) ≤
        T_hi * z ^ 2 * lam ^ 2 * (4 * gam ^ 2 * Vw_hi / t4_lo ^ 3) /
          (2 * (1 - T_hi * z * lam ^ 2 * (4 * gam * exp_ub))) := by
    have hTzl_nn : 0 ≤ T * z ^ 2 * lam ^ 2 :=
      mul_nonneg (mul_nonneg hT0 (sq_nonneg z)) (sq_nonneg lam)
    have hTzl_hi_nn : 0 ≤ T_hi * z ^ 2 * lam ^ 2 :=
      mul_nonneg (mul_nonneg hT_hi_nn (sq_nonneg z)) (sq_nonneg lam)
    have hresp_nn : 0 ≤ 4 * gam ^ 2 * Vw / (Real.sqrt (1 + 4 * gam * Vw)) ^ 3 :=
      div_nonneg hnum_r_nn (pow_nonneg (Real.sqrt_nonneg _) 3)
    have hnum_nn := mul_nonneg hTzl_nn hresp_nn
    have h1 : T * z ^ 2 * lam ^ 2 ≤ T_hi * z ^ 2 * lam ^ 2 := by
      have hzl2 : 0 ≤ z ^ 2 * lam ^ 2 := mul_nonneg (sq_nonneg z) (sq_nonneg lam)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hT_hi hzl2
    have hnum_le := mul_le_mul h1 hresp_le hresp_nn hTzl_hi_nn
    have hd_lo_pos : 0 < 2 * (1 - T_hi * z * lam ^ 2 * (4 * gam * exp_ub)) := by linarith
    exact le_trans
      (div_le_div_of_nonneg_left hnum_nn hd_lo_pos (by linarith))
      (div_le_div_of_nonneg_right hnum_le (le_of_lt hd_lo_pos))
  unfold certBound
  dsimp only
  have hzadv := mul_le_mul_of_nonneg_left hadv_ge hz
  linarith [hfinal, hzadv, hpen_le]

/-- Main F07 certificate: **`certBound > 0.00411242741725`** at `z = 0.0304709537`,
    `λ = 0.4998188`, for all `0 ≤ T ≤ 7.50667866457337` and
    `w ∈ [0.43672624658702, 0.43672624658704]`. -/
theorem certBound_opt_gt_00411242741725 {T w : ℝ}
    (hT0 : 0 ≤ T) (hT_hi : T ≤ T_hi_v18)
    (hw_lo : w_lo_v18 ≤ w) (hw_hi : w ≤ w_hi_v18) :
    (411242741725 / 100000000000000 : ℝ) <
      certBound p_opt f1_opt r_opt s_opt gam_opt lam_opt T w (304709537 / 10000000000) := by
  have ⟨hVw_lo, hVw_hi⟩ := Vw_opt_enclosure hw_lo hw_hi
  have ⟨hV22_lo, hV22_hi⟩ := V22_opt_enclosure
  have hgam_nn : 0 ≤ gam_opt := by unfold gam_opt; norm_num
  have hVw_pos : 0 ≤ (3609838356707255 / 10000000000000000 : ℝ) := by norm_num
  have hV22_nn : 0 ≤ V_u p_opt f1_opt r_opt s_opt (22 / 100) := by linarith
  refine certBound_lower_of_enclosures
    (T_hi := T_hi_v18)
    (exp_ub := 10000000000 / 44816890703)
    (Vw_lo := 3609838356707255 / 10000000000000000)
    (Vw_hi := 3609838356707514 / 10000000000000000)
    (V22_hi := 1445872575777346 / 10000000000000000)
    (r22_hi := 13241313766538691 / 10000000000000000)
    (rw_lo := 1697287962936423 / 1000000000000000)
    (t4_lo := 21821028523554395 / 10000000000000000)
    hgam_nn (by norm_num) hT0 hT_hi (le_of_lt exp_neg_three_halves_lt)
    hVw_lo hVw_hi hV22_nn hV22_hi hVw_pos
    (by norm_num) (by unfold gam_opt; norm_num)
    (by norm_num) (by unfold gam_opt; norm_num)
    (by norm_num) (by unfold gam_opt; norm_num)
    (by unfold T_hi_v18 lam_opt gam_opt; norm_num)
    (by unfold T_hi_v18 lam_opt gam_opt; norm_num)

/-- Tightened baseline certificate: **`certBound > 0.00352682734513`** at `z = 0.027`,
    `λ = 0.50899`. -/
theorem certBound_base_gt_00352682734513 {T w : ℝ}
    (hT0 : 0 ≤ T) (hT_hi : T ≤ T_hi_v18)
    (hw_lo : w_lo_v18 ≤ w) (hw_hi : w ≤ w_hi_v18) :
    (352682734513 / 100000000000000 : ℝ) <
      certBound p_base f1_base r_base s_base gam_base lam_base T w (27 / 1000) := by
  have ⟨hVw_lo, hVw_hi⟩ := Vw_base_enclosure hw_lo hw_hi
  have ⟨hV22_lo, hV22_hi⟩ := V22_base_enclosure
  have hgam_nn : 0 ≤ gam_base := by unfold gam_base; norm_num
  have hVw_pos : 0 ≤ (3592206284810364 / 10000000000000000 : ℝ) := by norm_num
  have hV22_nn : 0 ≤ V_u p_base f1_base r_base s_base (22 / 100) := by linarith
  refine certBound_lower_of_enclosures
    (T_hi := T_hi_v18)
    (exp_ub := 10000000000 / 44816890703)
    (Vw_lo := 3592206284810364 / 10000000000000000)
    (Vw_hi := 3592206284810630 / 10000000000000000)
    (V22_hi := 1429972005327685 / 10000000000000000)
    (r22_hi := 14844552660435115 / 10000000000000000)
    (rw_lo := 20058813598827033 / 10000000000000000)
    (t4_lo := 26546412299687064 / 10000000000000000)
    hgam_nn (by norm_num) hT0 hT_hi (le_of_lt exp_neg_three_halves_lt)
    hVw_lo hVw_hi hV22_nn hV22_hi hVw_pos
    (by norm_num) (by unfold gam_base; norm_num)
    (by norm_num) (by unfold gam_base; norm_num)
    (by norm_num) (by unfold gam_base; norm_num)
    (by unfold T_hi_v18 lam_base gam_base; norm_num)
    (by unfold T_hi_v18 lam_base gam_base; norm_num)

/-- Tightened baseline no-clipping certificate: **`certBound > 0.00120316976469`** at
    `z = 0.007295470542`, `λ = 0.50899`. -/
theorem certBound_base_gt_00120316976469 {T w : ℝ}
    (hT0 : 0 ≤ T) (hT_hi : T ≤ T_hi_v18)
    (hw_lo : w_lo_v18 ≤ w) (hw_hi : w ≤ w_hi_v18) :
    (120316976469 / 100000000000000 : ℝ) <
      certBound p_base f1_base r_base s_base gam_base lam_base T w (7295470542 / 1000000000000) := by
  have ⟨hVw_lo, hVw_hi⟩ := Vw_base_enclosure hw_lo hw_hi
  have ⟨hV22_lo, hV22_hi⟩ := V22_base_enclosure
  have hgam_nn : 0 ≤ gam_base := by unfold gam_base; norm_num
  have hVw_pos : 0 ≤ (3592206284810364 / 10000000000000000 : ℝ) := by norm_num
  have hV22_nn : 0 ≤ V_u p_base f1_base r_base s_base (22 / 100) := by linarith
  refine certBound_lower_of_enclosures
    (T_hi := T_hi_v18)
    (exp_ub := 10000000000 / 44816890703)
    (Vw_lo := 3592206284810364 / 10000000000000000)
    (Vw_hi := 3592206284810630 / 10000000000000000)
    (V22_hi := 1429972005327685 / 10000000000000000)
    (r22_hi := 14844552660435115 / 10000000000000000)
    (rw_lo := 20058813598827033 / 10000000000000000)
    (t4_lo := 26546412299687064 / 10000000000000000)
    hgam_nn (by norm_num) hT0 hT_hi (le_of_lt exp_neg_three_halves_lt)
    hVw_lo hVw_hi hV22_nn hV22_hi hVw_pos
    (by norm_num) (by unfold gam_base; norm_num)
    (by norm_num) (by unfold gam_base; norm_num)
    (by norm_num) (by unfold gam_base; norm_num)
    (by unfold T_hi_v18 lam_base gam_base; norm_num)
    (by unfold T_hi_v18 lam_base gam_base; norm_num)

/-! ## Section 5: Semantic Witnesses -/

/-- Witness: all three tightened certificates hold simultaneously at `T = T_hi_v18`,
    `w = w_hi_v18`, `d_w = dw0_v18`. -/
theorem witness_v18_all_certs :
    (411242741725 / 100000000000000 : ℝ) <
      certBound p_opt f1_opt r_opt s_opt gam_opt lam_opt T_hi_v18 w_hi_v18
        (304709537 / 10000000000) ∧
    (352682734513 / 100000000000000 : ℝ) <
      certBound p_base f1_base r_base s_base gam_base lam_base T_hi_v18 w_hi_v18 (27 / 1000) ∧
    (120316976469 / 100000000000000 : ℝ) <
      certBound p_base f1_base r_base s_base gam_base lam_base T_hi_v18 w_hi_v18
        (7295470542 / 1000000000000) ∧
    transferNormSq p_opt f1_opt r_opt s_opt a_w5 dw0_v18 1 ≤ lam_opt ^ 2 ∧
    transferNormSq p_base f1_base r_base s_base a_w5 dw0_v18 1 ≤ lam_base ^ 2 := by
  have hT0 : 0 ≤ T_hi_v18 := by unfold T_hi_v18; norm_num
  have hwl : w_lo_v18 ≤ w_hi_v18 := by unfold w_lo_v18 w_hi_v18; norm_num
  exact ⟨
    certBound_opt_gt_00411242741725 hT0 le_rfl hwl le_rfl,
    certBound_base_gt_00352682734513 hT0 le_rfl hwl le_rfl,
    certBound_base_gt_00120316976469 hT0 le_rfl hwl le_rfl,
    transferNormSq_opt_le le_rfl,
    transferNormSq_base_le le_rfl
  ⟩

/-! ## Axiom Audit Targets -/

#print axioms polyDiff_expand
#print axioms base_coeff_bounds
#print axioms opt_coeff_bounds
#print axioms polyDiff_base_pos
#print axioms polyDiff_opt_pos
#print axioms transferNormSq_base_le
#print axioms transferNormSq_opt_le
#print axioms exp_three_halves_gt
#print axioms exp_neg_three_halves_lt
#print axioms monotonicity_bracket_both
#print axioms sqrt_Aw_enclosure
#print axioms sqrt_A22_enclosure
#print axioms Vw_base_enclosure
#print axioms V22_base_enclosure
#print axioms Vw_opt_enclosure
#print axioms V22_opt_enclosure
#print axioms certBound_opt_gt_00411242741725
#print axioms certBound_base_gt_00352682734513
#print axioms certBound_base_gt_00120316976469
#print axioms witness_v18_all_certs

end Wave40AstraUnrest00411
