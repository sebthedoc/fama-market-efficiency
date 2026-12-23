import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Evidence Decay Core (E02–E03 / F03)

Standalone Lean 4 formalization of:
1. Constant-gain Gaussian KL divergence, elementary quadratic log bounds,
   Experiment A conditional KL decay, Pinsker algebra, and the TV sandwich.
2. Necessary bond lower bound, monotonicity properties, and strict depth tightening.
3. Exact critical tilting integral identity, symmetry, positivity, two-sided algebraic
   bounds, critical limit (`γ → a`), and subcritical/supercritical regime scaling bounds.
4. Positivity of reversion variance `W_rev`, smoothed variance `W_sm`, and the
   sign-test lower-bound constant `signTestConst`, plus concrete semantic witnesses.
-/

namespace EvidenceDecayCore

/-! ## 1. Constant-gain Gaussian KL + Pinsker Sandwich Algebra -/

/-- One-dimensional Gaussian KL divergence `KL(N(μ₁, v₁) ‖ N(μ₀, v₀))`. -/
noncomputable def gaussianKL (μ₁ v₁ μ₀ v₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((μ₁ - μ₀) ^ 2 / v₀ + v₁ / v₀ - 1 - Real.log (v₁ / v₀))

/-- For all `x > -1`, `0 ≤ x - log(1 + x)`. -/
theorem sub_log_one_add_nonneg {x : ℝ} (hx : -1 < x) :
    0 ≤ x - Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos hpos
  linarith

/-- For all `x ≥ 0`, `x - log(1 + x) ≤ x^2 / 2`. -/
theorem sub_log_one_add_le_half_sq {x : ℝ} (hx : 0 ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => t ^ 2 / 2 - (t - Real.log (1 + t))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have hpos : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      simpa [mul_div_cancel_left₀] using this
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h3 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [div_eq_mul_inv] using h2.log hpos
    have h4 : HasDerivAt (fun s : ℝ => s - Real.log (1 + s)) (1 - 1 / (1 + t)) t :=
      (hasDerivAt_id t).sub h3
    have hf := h1.sub h4
    convert hf using 1
    field_simp [hpos]
    ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      exact div_nonneg (sq_nonneg t) (by linarith)
  have hf0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.log_one, sub_self] at hf0
  linarith

/-- For all `-1 < x ≤ 0`, `x - log(1 + x) ≤ x^2 / (2 * (1 + x))`. -/
theorem sub_log_one_add_le_neg_quad {x : ℝ} (hx : -1 < x) (hx0 : x ≤ 0) :
    x - Real.log (1 + x) ≤ x ^ 2 / (2 * (1 + x)) := by
  let g : ℝ → ℝ := fun t => t ^ 2 / (2 * (1 + t)) - (t - Real.log (1 + t))
  have hderiv : ∀ t ∈ Set.Ioc (-1 : ℝ) 0,
      HasDerivAt g (-(t ^ 2) / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have hpos : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h2pos : (2 * (1 + t) : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hpos
    have h1t : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hnum : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hden : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by
      simpa using h1t.const_mul 2
    have hq : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * (1 + s)))
        ((2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t :=
      hnum.div hden h2pos
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [div_eq_mul_inv] using h1t.log hpos
    have hsub : HasDerivAt (fun s : ℝ => s - Real.log (1 + s)) (1 - 1 / (1 + t)) t :=
      (hasDerivAt_id t).sub hlog
    have hg := hq.sub hsub
    convert hg using 1
    field_simp [hpos]
    ring
  have hanti : AntitoneOn g (Set.Ioc (-1 : ℝ) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc (-1 : ℝ) 0 := interior_subset ht
      rw [(hderiv t ht').deriv]
      have h1t_pos : 0 < 1 + t := by linarith [ht'.1]
      have hden_pos : 0 < 2 * (1 + t) ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) hden_pos.le
  have hg_le : g 0 ≤ g x := hanti ⟨hx, hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one,
    zero_div, Real.log_one, sub_self] at hg_le
  linarith

/-- Unified quadratic upper bound on `x - log(1 + x)` for all `x > -1`. -/
theorem sub_log_one_add_le_quad {x : ℝ} (hx : -1 < x) :
    x - Real.log (1 + x) ≤ x ^ 2 / (2 * (1 + min x 0)) := by
  by_cases h : 0 ≤ x
  · have hm : min x 0 = 0 := min_eq_right h
    rw [hm, add_zero, mul_one]
    exact sub_log_one_add_le_half_sq h
  · push Not at h
    have hm : min x 0 = x := min_eq_left h.le
    rw [hm]
    exact sub_log_one_add_le_neg_quad hx h.le

/-- Exact algebraic form of the Experiment A conditional KL expression. -/
theorem klA_eq (W v τ2 x_A : ℝ) :
    (1 / 2 : ℝ) * (W / (v + τ2) + (x_A - Real.log (1 + x_A))) =
      W / (2 * (v + τ2)) + (1 / 2 : ℝ) * (x_A - Real.log (1 + x_A)) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `gaussianKL` specializes directly to the Experiment A expression. -/
theorem gaussianKL_expA_eq (μ₁ μ₀ v τ2 δV : ℝ) (hv : v + τ2 ≠ 0) :
    gaussianKL μ₁ (v + τ2 + δV) μ₀ (v + τ2) =
      (μ₁ - μ₀) ^ 2 / (2 * (v + τ2)) +
        (1 / 2 : ℝ) * (δV / (v + τ2) - Real.log (1 + δV / (v + τ2))) := by
  have hratio : (v + τ2 + δV) / (v + τ2) = 1 + δV / (v + τ2) := by
    field_simp [hv]
  unfold gaussianKL
  rw [hratio]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Upper bound yielding `KL_A ≤ C_A_KL * exp(-2*a*u)` under exponentially decaying
mean-shift variance `W = W_e * exp(-2*a*u)` and variance shift `δV = δV_e * exp(-2*a*u)`. -/
theorem klA_le_decay {W_e δV_e v τ2 a u m : ℝ}
    (hv : 0 < v + τ2) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hm_pos : 0 < 1 + m)
    (hm_le : m ≤ min (δV_e * Real.exp (-2 * a * u) / (v + τ2)) 0) :
    let W := W_e * Real.exp (-2 * a * u)
    let δV := δV_e * Real.exp (-2 * a * u)
    let x_A := δV / (v + τ2)
    let C_A_KL := W_e / (2 * (v + τ2)) +
      δV_e ^ 2 / (4 * (1 + m) * (v + τ2) ^ 2)
    (1 / 2 : ℝ) * (W / (v + τ2) + (x_A - Real.log (1 + x_A))) ≤
      C_A_KL * Real.exp (-2 * a * u) := by
  intro W δV x_A C_A_KL
  have hxA_gt : -1 < x_A := by
    have : m ≤ x_A := hm_le.trans (min_le_left _ _)
    linarith
  have hlog : x_A - Real.log (1 + x_A) ≤ x_A ^ 2 / (2 * (1 + min x_A 0)) :=
    sub_log_one_add_le_quad hxA_gt
  have hden_le : 2 * (1 + m) ≤ 2 * (1 + min x_A 0) := by linarith
  have hden_pos : 0 < 2 * (1 + m) := by linarith
  have hlog' : x_A - Real.log (1 + x_A) ≤ x_A ^ 2 / (2 * (1 + m)) :=
    hlog.trans (div_le_div_of_nonneg_left (sq_nonneg x_A) hden_pos hden_le)
  have hexp_le_one : Real.exp (-2 * a * u) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hsq_decay : Real.exp (-2 * a * u) ^ 2 ≤ Real.exp (-2 * a * u) := by
    have hepos : 0 ≤ Real.exp (-2 * a * u) := (Real.exp_pos _).le
    nlinarith
  have hterm1 : W / (2 * (v + τ2)) = (W_e / (2 * (v + τ2))) * Real.exp (-2 * a * u) := by
    simp only [W]
    ring
  have hterm2_eq : (1 / 2 : ℝ) * (x_A ^ 2 / (2 * (1 + m))) =
      (δV_e ^ 2 / (4 * (1 + m) * (v + τ2) ^ 2)) * Real.exp (-2 * a * u) ^ 2 := by
    simp only [x_A, δV]
    field_simp [hv.ne', (by linarith : (1 + m : ℝ) ≠ 0)]
    ring
  have hcoeff_nonneg : 0 ≤ δV_e ^ 2 / (4 * (1 + m) * (v + τ2) ^ 2) := by
    positivity
  have hterm2 : (1 / 2 : ℝ) * (x_A - Real.log (1 + x_A)) ≤
      (δV_e ^ 2 / (4 * (1 + m) * (v + τ2) ^ 2)) * Real.exp (-2 * a * u) := by
    calc (1 / 2 : ℝ) * (x_A - Real.log (1 + x_A))
        ≤ (1 / 2 : ℝ) * (x_A ^ 2 / (2 * (1 + m))) := by linarith
      _ = (δV_e ^ 2 / (4 * (1 + m) * (v + τ2) ^ 2)) * Real.exp (-2 * a * u) ^ 2 := hterm2_eq
      _ ≤ (δV_e ^ 2 / (4 * (1 + m) * (v + τ2) ^ 2)) * Real.exp (-2 * a * u) :=
        mul_le_mul_of_nonneg_left hsq_decay hcoeff_nonneg
  rw [klA_eq]
  simp only [C_A_KL]
  linarith

/-- Pinsker decay propagation: `tv ≤ √(kl/2)` and `kl ≤ C_KL * exp(-2*a*u)` imply
`tv ≤ √(C_KL/2) * exp(-a*u)`. -/
theorem tv_le_sqrt_exp_decay {tv kl C_KL a u : ℝ}
    (hP : tv ≤ Real.sqrt (kl / 2))
    (hkl : kl ≤ C_KL * Real.exp (-2 * a * u))
    (hC : 0 ≤ C_KL) :
    tv ≤ Real.sqrt (C_KL / 2) * Real.exp (-a * u) := by
  have h1 : kl / 2 ≤ (C_KL / 2) * Real.exp (-2 * a * u) := by linarith
  have h2 : Real.sqrt (kl / 2) ≤ Real.sqrt ((C_KL / 2) * Real.exp (-2 * a * u)) :=
    Real.sqrt_le_sqrt h1
  have hexp_sq : Real.exp (-2 * a * u) = Real.exp (-a * u) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_sq, Real.sqrt_mul (by linarith : 0 ≤ C_KL / 2),
      Real.sqrt_sq (Real.exp_pos (-a * u)).le] at h2
  exact hP.trans h2

/-- Combined sandwich cancellation: lower bound on `TV_A`, data processing `TV_A ≤ TV_B`,
and upper bound on `TV_B` yield `c_lo ≤ C_B_up`. -/
theorem sandwich_const_le {c_lo C_B_up TV_A TV_B a u : ℝ}
    (hlo : c_lo * Real.exp (-a * u) ≤ TV_A)
    (hd : TV_A ≤ TV_B)
    (hup : TV_B ≤ C_B_up * Real.exp (-a * u)) :
    c_lo ≤ C_B_up := by
  have hmul : c_lo * Real.exp (-a * u) ≤ C_B_up * Real.exp (-a * u) :=
    hlo.trans (hd.trans hup)
  exact le_of_mul_le_mul_right hmul (Real.exp_pos (-a * u))

/-! ## 2. Necessary Bond Monotonicity -/

/-- Positive part `(x)₊ = max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Necessary bond lower bound `(G - ε)₊ * exp(a * D) / C`. -/
noncomputable def bondLB (G ε a D C : ℝ) : ℝ :=
  posPart (G - ε) * Real.exp (a * D) / C

/-- Necessary bond lower bound from a TV-sensitivity inequality and an exponential
TV decay upper bound. -/
theorem necessary_bond_lower_bound {G ε r K TV C a D : ℝ}
    (hgap : posPart (G - ε) ≤ r * K * TV)
    (hTV_pos : 0 < TV)
    (hTV_le : TV ≤ C * Real.exp (-a * D))
    (hC_pos : 0 < C) :
    bondLB G ε a D C ≤ r * K := by
  have hdiv : posPart (G - ε) / TV ≤ r * K :=
    (div_le_iff₀ hTV_pos).mpr hgap
  have hpos_nonneg : 0 ≤ posPart (G - ε) := le_max_right _ _
  have hlb_eq : bondLB G ε a D C = posPart (G - ε) / (C * Real.exp (-a * D)) := by
    unfold bondLB
    have hinv : Real.exp (a * D) = (Real.exp (-a * D))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hinv]
    field_simp [hC_pos.ne', (Real.exp_pos (-a * D)).ne']
  rw [hlb_eq]
  exact (div_le_div_of_nonneg_left hpos_nonneg hTV_pos hTV_le).trans hdiv

/-- `bondLB` is monotone in gain `G` when `C > 0`. -/
theorem bondLB_mono_G {ε a D C G₁ G₂ : ℝ} (hC : 0 < C) (hG : G₁ ≤ G₂) :
    bondLB G₁ ε a D C ≤ bondLB G₂ ε a D C := by
  unfold bondLB posPart
  apply div_le_div_of_nonneg_right _ hC.le
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact max_le_max_right 0 (by linarith)

/-- `bondLB` is antitone in tolerance `ε` when `C > 0`. -/
theorem bondLB_anti_eps {G a D C ε₁ ε₂ : ℝ} (hC : 0 < C) (hε : ε₁ ≤ ε₂) :
    bondLB G ε₂ a D C ≤ bondLB G ε₁ a D C := by
  unfold bondLB posPart
  apply div_le_div_of_nonneg_right _ hC.le
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact max_le_max_right 0 (by linarith)

/-- `bondLB` is monotone in depth `D` when `a ≥ 0` and `C > 0`. -/
theorem bondLB_mono_D {G ε a C D₁ D₂ : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hD : D₁ ≤ D₂) :
    bondLB G ε a D₁ C ≤ bondLB G ε a D₂ C := by
  unfold bondLB
  apply div_le_div_of_nonneg_right _ hC.le
  apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- `bondLB` is antitone in leading constant `C` for `0 < C₁ ≤ C₂`. -/
theorem bondLB_anti_C {G ε a D C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC : C₁ ≤ C₂) :
    bondLB G ε a D C₂ ≤ bondLB G ε a D C₁ := by
  unfold bondLB
  have hnum : 0 ≤ posPart (G - ε) * Real.exp (a * D) :=
    mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  exact div_le_div_of_nonneg_left hnum hC₁ hC

/-- Strict depth tightening of the necessary bond lower bound when `G > ε`, `a > 0`, `C > 0`. -/
theorem bondLB_strictMono_D {G ε a C D₁ D₂ : ℝ}
    (hG : ε < G) (ha : 0 < a) (hC : 0 < C) (hD : D₁ < D₂) :
    bondLB G ε a D₁ C < bondLB G ε a D₂ C := by
  unfold bondLB
  have hpos : 0 < posPart (G - ε) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hexp : Real.exp (a * D₁) < Real.exp (a * D₂) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hexp hpos) hC

/-! ## 3. Exact Critical Tilting Limit Identity & Algebraic Bounds -/

/-- Closed-form tilting integral `∫₀^D exp(-γ D + (γ - a) u) du`. -/
noncomputable def tiltingIntegral (γ a D : ℝ) : ℝ :=
  if γ = a then D * Real.exp (-a * D)
  else (Real.exp (-a * D) - Real.exp (-γ * D)) / (γ - a)

/-- Exact symmetry between the decay rates `γ` and `a`. -/
theorem tiltingIntegral_symm (γ a D : ℝ) :
    tiltingIntegral γ a D = tiltingIntegral a γ D := by
  unfold tiltingIntegral
  by_cases h : γ = a
  · subst h
    simp
  · have h' : a ≠ γ := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have h1 : γ - a ≠ 0 := sub_ne_zero.mpr h
    have h2 : a - γ ≠ 0 := sub_ne_zero.mpr h'
    field_simp [h1, h2]
    ring

/-- Strict positivity of `tiltingIntegral γ a D` for all `D > 0`. -/
theorem tiltingIntegral_pos (γ a D : ℝ) (hD : 0 < D) :
    0 < tiltingIntegral γ a D := by
  unfold tiltingIntegral
  by_cases h : γ = a
  · simp only [h, ↓reduceIte]
    exact mul_pos hD (Real.exp_pos _)
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hnum : Real.exp (-a * D) - Real.exp (-γ * D) < 0 := by
        linarith [Real.exp_lt_exp.mpr (by nlinarith : -a * D < -γ * D)]
      have hden : γ - a < 0 := sub_neg.mpr hlt
      exact div_pos_of_neg_of_neg hnum hden
    · have hnum : 0 < Real.exp (-a * D) - Real.exp (-γ * D) := by
        linarith [Real.exp_lt_exp.mpr (by nlinarith : -γ * D < -a * D)]
      have hden : 0 < γ - a := sub_pos.mpr hgt
      exact div_pos hnum hden

/-- Exact closed-form interval integral identity for `tiltingIntegral`. -/
theorem tiltingIntegral_eq_integral (γ a D : ℝ) :
    ∫ u in (0 : ℝ)..D, Real.exp (-γ * D + (γ - a) * u) = tiltingIntegral γ a D := by
  unfold tiltingIntegral
  by_cases h : γ = a
  · subst h
    simp only [↓reduceIte, sub_self, zero_mul, add_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  · simp only [h, ↓reduceIte]
    have hne : γ - a ≠ 0 := sub_ne_zero.mpr h
    let F : ℝ → ℝ := fun u => Real.exp (-γ * D + (γ - a) * u) / (γ - a)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) D,
        HasDerivAt F (Real.exp (-γ * D + (γ - a) * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun s : ℝ => -γ * D + (γ - a) * s) (γ - a) u := by
        simpa using ((hasDerivAt_id u).const_mul (γ - a)).const_add (-γ * D)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-γ * D + (γ - a) * s))
          (Real.exp (-γ * D + (γ - a) * u) * (γ - a)) u := hlin.exp
      convert hexp.div_const (γ - a) using 1
      field_simp [hne]
    have hint : IntervalIntegrable (fun u : ℝ => Real.exp (-γ * D + (γ - a) * u))
        MeasureTheory.volume 0 D := by
      exact (Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable 0 D
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, mul_zero, add_zero]
    have hsimp : -γ * D + (γ - a) * D = -a * D := by ring
    rw [hsimp, sub_div]

/-- Two-sided algebraic bounds in the supercritical regime `a < γ` for `D ≥ 0`. -/
theorem tiltingIntegral_bounds_of_lt {γ a D : ℝ} (h : a < γ) (hD : 0 ≤ D) :
    D * Real.exp (-γ * D) ≤ tiltingIntegral γ a D ∧
      tiltingIntegral γ a D ≤ D * Real.exp (-a * D) := by
  have hne : γ ≠ a := ne_of_gt h
  have hsub : 0 < γ - a := sub_pos.mpr h
  have hdiff : -γ * D + (γ - a) * D = -a * D := by ring
  rw [← tiltingIntegral_eq_integral]
  have hcont : Continuous (fun u : ℝ => Real.exp (-γ * D + (γ - a) * u)) :=
    Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))
  constructor
  · have hconst : ∫ _u in (0 : ℝ)..D, Real.exp (-γ * D) = D * Real.exp (-γ * D) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hD (continuous_const.intervalIntegrable 0 D)
      (hcont.intervalIntegrable 0 D)
    intro u hu
    apply Real.exp_le_exp.mpr
    nlinarith [hu.1]
  · have hconst : ∫ _u in (0 : ℝ)..D, Real.exp (-a * D) = D * Real.exp (-a * D) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hD (hcont.intervalIntegrable 0 D)
      (continuous_const.intervalIntegrable 0 D)
    intro u hu
    apply Real.exp_le_exp.mpr
    nlinarith [hu.2]

/-- Two-sided algebraic bounds in the subcritical regime `γ < a` for `D ≥ 0`. -/
theorem tiltingIntegral_bounds_of_gt {γ a D : ℝ} (h : γ < a) (hD : 0 ≤ D) :
    D * Real.exp (-a * D) ≤ tiltingIntegral γ a D ∧
      tiltingIntegral γ a D ≤ D * Real.exp (-γ * D) := by
  rw [tiltingIntegral_symm]
  exact tiltingIntegral_bounds_of_lt h hD

/-- Unified two-sided algebraic bounds for all `γ, a` and `D ≥ 0`. -/
theorem tiltingIntegral_bounds_unified (γ a : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    min (D * Real.exp (-a * D)) (D * Real.exp (-γ * D)) ≤ tiltingIntegral γ a D ∧
      tiltingIntegral γ a D ≤ max (D * Real.exp (-a * D)) (D * Real.exp (-γ * D)) := by
  rcases lt_trichotomy γ a with hlt | heq | hgt
  · have hb := tiltingIntegral_bounds_of_gt hlt hD
    exact ⟨(min_le_left _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩
  · subst heq
    simp [tiltingIntegral]
  · have hb := tiltingIntegral_bounds_of_lt hgt hD
    exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_left _ _)⟩

/-- Exact critical limit identity: `tiltingIntegral γ a D → D * exp(-a * D)` as `γ → a`. -/
theorem tiltingIntegral_tendsto_critical (a D : ℝ) (hD : 0 ≤ D) :
    Filter.Tendsto (fun γ => tiltingIntegral γ a D) (nhds a) (nhds (D * Real.exp (-a * D))) := by
  have hcont : Filter.Tendsto (fun γ => D * Real.exp (-γ * D)) (nhds a)
      (nhds (D * Real.exp (-a * D))) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_neg.mul continuous_const))).tendsto a
  have hmin : Filter.Tendsto (fun γ => min (D * Real.exp (-a * D)) (D * Real.exp (-γ * D)))
      (nhds a) (nhds (D * Real.exp (-a * D))) := by
    have h := (tendsto_const_nhds (x := D * Real.exp (-a * D))).min hcont
    rwa [min_self] at h
  have hmax : Filter.Tendsto (fun γ => max (D * Real.exp (-a * D)) (D * Real.exp (-γ * D)))
      (nhds a) (nhds (D * Real.exp (-a * D))) := by
    have h := (tendsto_const_nhds (x := D * Real.exp (-a * D))).max hcont
    rwa [max_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
    (fun γ => (tiltingIntegral_bounds_unified γ a hD).1)
    (fun γ => (tiltingIntegral_bounds_unified γ a hD).2)

/-- Subcritical regime scaling upper bound: for `γ < a`,
`tiltingIntegral γ a D ≤ exp(-γ * D) / (a - γ)`. -/
theorem tiltingIntegral_le_subcritical_scale {γ a D : ℝ} (h : γ < a) :
    tiltingIntegral γ a D ≤ Real.exp (-γ * D) / (a - γ) := by
  unfold tiltingIntegral
  have hne : γ ≠ a := ne_of_lt h
  simp only [hne, ↓reduceIte]
  have heq : (Real.exp (-a * D) - Real.exp (-γ * D)) / (γ - a) =
      (Real.exp (-γ * D) - Real.exp (-a * D)) / (a - γ) := by
    have h1 : γ - a ≠ 0 := sub_ne_zero.mpr hne
    have h2 : a - γ ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [h1, h2]
    ring
  rw [heq]
  have hpos : 0 < a - γ := sub_pos.mpr h
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * D)]) hpos.le

/-- Supercritical regime scaling upper bound: for `a < γ`,
`tiltingIntegral γ a D ≤ exp(-a * D) / (γ - a)`. -/
theorem tiltingIntegral_le_supercritical_scale {γ a D : ℝ} (h : a < γ) :
    tiltingIntegral γ a D ≤ Real.exp (-a * D) / (γ - a) := by
  rw [tiltingIntegral_symm]
  exact tiltingIntegral_le_subcritical_scale h

/-! ## 4. `W_e > 0` Positivity & Semantic Witnesses -/

/-- Reversion variance `W_rev(u) = W_e * exp(-2 * a * u)`. -/
noncomputable def W_rev (W_e a u : ℝ) : ℝ :=
  W_e * Real.exp (-2 * a * u)

/-- Reversion variance is strictly positive iff `W_e > 0`. -/
theorem W_rev_pos_iff (W_e a u : ℝ) :
    0 < W_rev W_e a u ↔ 0 < W_e := by
  unfold W_rev
  exact mul_pos_iff_of_pos_right (Real.exp_pos (-2 * a * u))

/-- For `W_e > 0` and `a > 0`, `W_rev W_e a` is strictly decreasing in `u`. -/
theorem W_rev_strictAnti {W_e a : ℝ} (hW : 0 < W_e) (ha : 0 < a) :
    StrictAnti (fun u => W_rev W_e a u) := by
  intro u₁ u₂ hu
  unfold W_rev
  apply mul_lt_mul_of_pos_left _ hW
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- Smoothed variance `W_sm = W_rev + ‖Δ‖²`. -/
noncomputable def W_sm (W_e a u diffNormSq : ℝ) : ℝ :=
  W_rev W_e a u + diffNormSq

/-- Smoothed variance is strictly positive when `W_e > 0` and `diffNormSq ≥ 0`. -/
theorem W_sm_pos {W_e a u diffNormSq : ℝ} (hW : 0 < W_e) (hdiff : 0 ≤ diffNormSq) :
    0 < W_sm W_e a u diffNormSq := by
  unfold W_sm
  exact add_pos_of_pos_of_nonneg ((W_rev_pos_iff W_e a u).mpr hW) hdiff

/-- Sign-test lower-bound constant `c_lo`. -/
noncomputable def signTestConst (W_e v_min v_max τ2 : ℝ) : ℝ :=
  let y0 := Real.sqrt W_e / Real.sqrt (v_min + τ2)
  (1 / Real.pi) * (Real.arctan y0 / y0) * (Real.sqrt W_e / Real.sqrt (v_max + τ2))

/-- Strict positivity of `signTestConst` when `W_e > 0`, `v_min + τ² > 0`, and `v_max + τ² > 0`. -/
theorem signTestConst_pos {W_e v_min v_max τ2 : ℝ}
    (hW : 0 < W_e) (hmin : 0 < v_min + τ2) (hmax : 0 < v_max + τ2) :
    0 < signTestConst W_e v_min v_max τ2 := by
  unfold signTestConst
  have hy0 : 0 < Real.sqrt W_e / Real.sqrt (v_min + τ2) :=
    div_pos (Real.sqrt_pos.mpr hW) (Real.sqrt_pos.mpr hmin)
  have harc : 0 < Real.arctan (Real.sqrt W_e / Real.sqrt (v_min + τ2)) :=
    Real.arctan_pos.mpr hy0
  have hpi : 0 < (1 : ℝ) / Real.pi := div_pos one_pos Real.pi_pos
  have hrat : 0 < Real.sqrt W_e / Real.sqrt (v_max + τ2) :=
    div_pos (Real.sqrt_pos.mpr hW) (Real.sqrt_pos.mpr hmax)
  exact mul_pos (mul_pos hpi (div_pos harc hy0)) hrat

/-- Semantic witness 1: tilting integral positivity, unified bounds, and critical limit
at Witness 5-like rational parameters `γ = 3/4, a = 1/2, D = 4`. -/
theorem witness_tilting_bounds_pos :
    0 < tiltingIntegral (3 / 4 : ℝ) (1 / 2 : ℝ) 4 ∧
      4 * Real.exp (-(3 / 4 : ℝ) * 4) ≤ tiltingIntegral (3 / 4 : ℝ) (1 / 2 : ℝ) 4 ∧
      tiltingIntegral (3 / 4 : ℝ) (1 / 2 : ℝ) 4 ≤ 4 * Real.exp (-(1 / 2 : ℝ) * 4) ∧
      tiltingIntegral (3 / 4 : ℝ) (1 / 2 : ℝ) 4 ≤ Real.exp (-(1 / 2 : ℝ) * 4) / (1 / 4 : ℝ) := by
  have hlt : (1 / 2 : ℝ) < (3 / 4 : ℝ) := by norm_num
  have hpos := tiltingIntegral_pos (3 / 4 : ℝ) (1 / 2 : ℝ) 4 (by norm_num)
  have hb := tiltingIntegral_bounds_of_lt hlt (by norm_num : (0 : ℝ) ≤ 4)
  have hsc := tiltingIntegral_le_supercritical_scale hlt (D := 4)
  have hdiff : (3 / 4 : ℝ) - (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [hdiff] at hsc
  exact ⟨hpos, hb.1, hb.2, hsc⟩

/-- Semantic witness 2: necessary bond lower bound and strict depth tightening at
`G = 1, ε = 1/4, a = 1/2, C = 3/2, D₁ = 2, D₂ = 4`. -/
theorem witness_bond_necessity_exact :
    bondLB 1 (1 / 4) (1 / 2) 2 (3 / 2) = (1 / 2 : ℝ) * Real.exp 1 ∧
      bondLB 1 (1 / 4) (1 / 2) 2 (3 / 2) < bondLB 1 (1 / 4) (1 / 2) 4 (3 / 2) := by
  constructor
  · unfold bondLB posPart
    norm_num
    ring
  · exact bondLB_strictMono_D (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Semantic witness 3: positive reversion variance, smoothed variance, sign-test constant,
and sandwich constant inequality at `W_e = 1/4, v_min = 1/2, v_max = 1, τ² = 1/2, a = 1/2, u = 2`. -/
theorem witness_sandwich_and_We_pos :
    0 < W_rev (1 / 4) (1 / 2) 2 ∧
      0 < W_sm (1 / 4) (1 / 2) 2 (1 / 8) ∧
      0 < signTestConst (1 / 4) (1 / 2) 1 (1 / 2) ∧
      (∀ {TV_A TV_B : ℝ},
        (1 / 10 : ℝ) * Real.exp (-(1 / 2 : ℝ) * 2) ≤ TV_A →
        TV_A ≤ TV_B →
        TV_B ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * 2) →
        (1 / 10 : ℝ) ≤ (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (W_rev_pos_iff (1 / 4) (1 / 2) 2).mpr (by norm_num)
  · exact W_sm_pos (by norm_num) (by norm_num)
  · exact signTestConst_pos (by norm_num) (by norm_num) (by norm_num)
  · intro TV_A TV_B hlo hd hup
    exact sandwich_const_le hlo hd hup

end EvidenceDecayCore
