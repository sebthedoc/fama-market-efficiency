/-
`PhiStarLowerBound.lean`

Algebraic and analytic inequalities behind the universal lower bound `φ* ≥ 1/3`
of the non-Gaussian Law III results (Corollaries "extremal" and "binary law").

Notation: `ξ ~ N(0,1)`, the fundamental is `v = h ξ`, `E h = 0`, `Σ₀ = E h² > 0`,
`κ = E[ξ h ξ] / √Σ₀`, `a_j = ∫₀¹ (1-u²)^j du`,
`φ* = Σ_j w_j (1 - a_j)` with `w_j` the Hermite weights.

Assumed as model inputs, not proved here: the equilibrium theorem, Mehler's
formula, and Hermite completeness (`Σ w_j = 1`, `w_0 = 0`, `w_1 = κ²`).
These enter as explicit hypotheses.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace PhiStar

/-! ## 1. Binary closed form `φ*` -/

noncomputable def phiBinary : ℝ := 1 - 4 * (√2 - 1) / π

/-- `∫₀¹ arcsin(1-u²) du = 2√2 - 2`. -/
theorem integral_arcsin_one_sub_sq :
    ∫ u in (0:ℝ)..1, arcsin (1 - u ^ 2) = 2 * √2 - 2 := by
  have hderiv : ∀ u ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (fun u => u * arcsin (1 - u ^ 2) - 2 * √(2 - u ^ 2))
        (arcsin (1 - u ^ 2)) u := by
    intro u ⟨h0, h1⟩
    have hu2 : u ^ 2 < 1 := by nlinarith
    have hu2' : 0 < u ^ 2 := by positivity
    have h2 : (0:ℝ) < 2 - u ^ 2 := by linarith
    have hin : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub 1
    have hin2 : HasDerivAt (fun u : ℝ => 2 - u ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub 2
    have has : HasDerivAt (fun u : ℝ => arcsin (1 - u ^ 2))
        (1 / √(1 - (1 - u ^ 2) ^ 2) * (-(2 * u))) u :=
      (hasDerivAt_arcsin (by nlinarith) (by nlinarith)).comp u hin
    have hs : HasDerivAt (fun u : ℝ => √(2 - u ^ 2))
        (-(2 * u) / (2 * √(2 - u ^ 2))) u := hin2.sqrt h2.ne'
    have hroot : √(1 - (1 - u ^ 2) ^ 2) = u * √(2 - u ^ 2) := by
      rw [show 1 - (1 - u ^ 2) ^ 2 = u ^ 2 * (2 - u ^ 2) by ring,
        sqrt_mul (sq_nonneg u), sqrt_sq h0.le]
    have hsq : √(2 - u ^ 2) ≠ 0 := (sqrt_pos.mpr h2).ne'
    refine (((hasDerivAt_id u).mul has).sub (hs.const_mul 2)).congr_deriv ?_
    rw [hroot]
    simp only [id]
    field_simp
    ring
  have hcont : Continuous (fun u : ℝ => arcsin (1 - u ^ 2)) :=
    continuous_arcsin.comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((continuous_id.mul hcont).sub (by fun_prop)).continuousOn hderiv
      (hcont.intervalIntegrable _ _)]
  norm_num
  ring

/-- The closed form is the time integral of the binary error after `u = e^{-νt}`. -/
theorem phiBinary_eq_integral :
    ∫ u in (0:ℝ)..1, (1 - 2 / π * arcsin (1 - u ^ 2)) = phiBinary := by
  have hcont : Continuous (fun u : ℝ => arcsin (1 - u ^ 2)) :=
    continuous_arcsin.comp (by fun_prop)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hcont.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, integral_arcsin_one_sub_sq, phiBinary]
  simp
  ring

theorem phiBinary_bounds : 0.472 < phiBinary ∧ phiBinary < 0.473 := by
  have hs0 : (0:ℝ) ≤ √2 := sqrt_nonneg 2
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hl : (1.41421:ℝ) < √2 := by nlinarith
  have hu : √2 < (1.41422:ℝ) := by nlinarith
  have hpl := pi_gt_d4
  have hpu := pi_lt_d4
  have h1 : 4 * (√2 - 1) / π < 0.528 := by
    rw [div_lt_iff₀ pi_pos]; linarith
  have h2 : 0.527 < 4 * (√2 - 1) / π := by
    rw [lt_div_iff₀ pi_pos]; linarith
  unfold phiBinary
  constructor <;> linarith

theorem third_lt_phiBinary : 1 / 3 < phiBinary := by
  have h := phiBinary_bounds.1
  linarith [show (1:ℝ) / 3 < 0.472 by norm_num]

/-! ## 2. Binary monopoly rent factor `κ` -/

noncomputable def kappaBinary : ℝ := √(2 / π)

theorem kappaBinary_bounds : 0.797 < kappaBinary ∧ kappaBinary < 0.798 := by
  have hpl := pi_gt_d4
  have hpu := pi_lt_d4
  unfold kappaBinary
  constructor
  · rw [lt_sqrt (by norm_num), lt_div_iff₀ pi_pos]; linarith
  · rw [sqrt_lt' (by norm_num), div_lt_iff₀ pi_pos]; linarith

theorem kappaBinary_lt_one : kappaBinary < 1 :=
  kappaBinary_bounds.2.trans (by norm_num)

/-! ## 3a. The functional `φ*` and its sharp bounds -/

/-- `a_j = ∫₀¹ (1-u²)^j du`. -/
noncomputable def a (j : ℕ) : ℝ := ∫ u in (0:ℝ)..1, (1 - u ^ 2) ^ j

private lemma intble (j : ℕ) :
    IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ j) volume 0 1 :=
  (by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ j).intervalIntegrable _ _

theorem a_nonneg (j : ℕ) : 0 ≤ a j := by
  refine intervalIntegral.integral_nonneg zero_le_one fun u hu => ?_
  have : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  positivity

theorem a_antitone : Antitone a := by
  refine antitone_nat_of_succ_le fun j => ?_
  refine intervalIntegral.integral_mono_on zero_le_one (intble _) (intble _) fun u hu => ?_
  have h0 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  exact pow_le_pow_of_le_one h0 (by nlinarith) (Nat.le_succ j)

/-- `(2j+3) a_{j+1} = (2j+2) a_j`, hence `a_j = (2j)!!/(2j+1)!!`. -/
theorem a_rec (j : ℕ) : (2 * j + 3) * a (j + 1) = (2 * j + 2) * a j := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u * (1 - u ^ 2) ^ (j + 1))
      ((2 * j + 3) * (1 - u ^ 2) ^ (j + 1) - (2 * j + 2) * (1 - u ^ 2) ^ j) u := by
    intro u
    have hin : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub 1
    refine ((hasDerivAt_id u).mul (hin.pow (j + 1))).congr_deriv ?_
    simp only [id, Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun u _ => hd u) (((intble (j+1)).const_mul _).sub ((intble j).const_mul _))
  rw [intervalIntegral.integral_sub ((intble (j+1)).const_mul _) ((intble j).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp [a] at h ⊢
  linarith

theorem a_zero : a 0 = 1 := by simp [a]

theorem a_one : a 1 = 2 / 3 := by
  have h := a_rec 0
  rw [a_zero] at h; norm_num at h; linarith

theorem a_two : a 2 = 8 / 15 := by
  have h := a_rec 1
  rw [a_one] at h; norm_num at h; linarith

noncomputable def phiStar (w : ℕ → ℝ) : ℝ := ∑' j, w j * (1 - a j)

/-- Hermite weights of a centred, non-degenerate `h`. -/
structure Weights (w : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  zero : w 0 = 0
  sum_one : HasSum w 1

namespace Weights
variable {w : ℕ → ℝ}

theorem summable_phi (hw : Weights w) : Summable fun j => w j * (1 - a j) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hw.sum_one.summable
  · have : a j ≤ 1 := a_zero ▸ a_antitone (Nat.zero_le j)
    exact mul_nonneg (hw.nonneg j) (by linarith)
  · exact mul_le_of_le_one_right (hw.nonneg j) (by linarith [a_nonneg j])

theorem le_one (hw : Weights w) : w 1 ≤ 1 :=
  le_hasSum hw.sum_one 1 fun j _ => hw.nonneg j

/-- `1/3 + (2/15)(1 - w₁) ≤ φ*`. -/
theorem lower (hw : Weights w) : 1 / 3 + 2 / 15 * (1 - w 1) ≤ phiStar w := by
  have hg : HasSum (fun j => 7 / 15 * w j - if j = 1 then 2 / 15 * w 1 else 0)
      (7 / 15 * 1 - 2 / 15 * w 1) :=
    (hw.sum_one.mul_left _).sub (hasSum_ite_eq 1 _)
  have h := hasSum_le (fun j => ?_) hg hw.summable_phi.hasSum
  · unfold phiStar; linarith
  · rcases j with _ | _ | j
    · simp [hw.zero]
    · simp [a_one]; linarith
    · have : a (j + 2) ≤ 8 / 15 := a_two ▸ a_antitone (Nat.le_add_left 2 j)
      simp
      nlinarith [hw.nonneg (j + 2)]

/-- `φ* ≤ 1 - (2/3) w₁`. -/
theorem upper (hw : Weights w) : phiStar w ≤ 1 - 2 / 3 * w 1 := by
  have hg : HasSum (fun j => w j - if j = 1 then 2 / 3 * w 1 else 0)
      (1 - 2 / 3 * w 1) := hw.sum_one.sub (hasSum_ite_eq 1 _)
  refine hasSum_le (fun j => ?_) hw.summable_phi.hasSum hg
  by_cases h : j = 1
  · subst h; simp [a_one]; linarith
  · simp [h]; nlinarith [hw.nonneg j, a_nonneg j]

theorem third_le (hw : Weights w) : 1 / 3 ≤ phiStar w := by
  linarith [hw.lower, hw.le_one]

/-- `φ* = 1/3` exactly when all weight is on the linear Hermite mode. -/
theorem eq_third_iff (hw : Weights w) : phiStar w = 1 / 3 ↔ w 1 = 1 := by
  constructor
  · intro h; linarith [hw.lower, hw.le_one]
  · intro h
    have := hw.upper
    rw [h] at this
    exact le_antisymm (by linarith) hw.third_le

end Weights

/-! ## 3b. Cauchy–Schwarz: `κ ≤ 1`, equality only for the Gaussian law -/

local notation "γ" => gaussianReal 0 1

private lemma memLp_x : MemLp (fun x : ℝ => x) 2 γ :=
  memLp_id_gaussianReal' 2 (by norm_num)

private lemma integral_sq_x : ∫ x, x ^ 2 ∂γ = 1 := by
  have h := variance_of_integral_eq_zero (μ := γ) (X := fun x : ℝ => x)
    aemeasurable_id' integral_id_gaussianReal
  rw [← h, variance_fun_id_gaussianReal]; simp

/-- Exact Cauchy–Schwarz defect against the linear mode. -/
theorem defect (h : ℝ → ℝ) (hh : MemLp h 2 γ) :
    ∫ x, (h x - (∫ y, y * h y ∂γ) * x) ^ 2 ∂γ
      = (∫ x, h x ^ 2 ∂γ) - (∫ y, y * h y ∂γ) ^ 2 := by
  set c := ∫ y, y * h y ∂γ with hc
  have h1 : Integrable (fun x => h x ^ 2) γ := hh.integrable_sq
  have h2 : Integrable (fun x : ℝ => x * h x) γ := memLp_x.integrable_mul hh
  have h3 : Integrable (fun x : ℝ => x ^ 2) γ := memLp_x.integrable_sq
  have he : (fun x => (h x - c * x) ^ 2)
      = fun x => h x ^ 2 - (2 * c) * (x * h x) + c ^ 2 * x ^ 2 := by
    funext x; ring
  have h12 : Integrable (fun x => h x ^ 2 - (2 * c) * (x * h x)) γ :=
    h1.sub (h2.const_mul _)
  rw [he, integral_add h12 (h3.const_mul _),
    integral_sub h1 (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_x, ← hc]
  ring

theorem cauchy_schwarz (h : ℝ → ℝ) (hh : MemLp h 2 γ) :
    (∫ x, x * h x ∂γ) ^ 2 ≤ ∫ x, h x ^ 2 ∂γ := by
  have := defect h hh
  have h0 : 0 ≤ ∫ x, (h x - (∫ y, y * h y ∂γ) * x) ^ 2 ∂γ :=
    integral_nonneg fun x => sq_nonneg _
  linarith

/-- Equality holds iff `h` is linear (a.e.). -/
theorem cauchy_schwarz_eq_iff (h : ℝ → ℝ) (hh : MemLp h 2 γ) :
    (∫ x, x * h x ∂γ) ^ 2 = ∫ x, h x ^ 2 ∂γ
      ↔ h =ᵐ[γ] fun x => (∫ y, y * h y ∂γ) * x := by
  set c := ∫ y, y * h y ∂γ with hc
  have hd := defect h hh
  rw [← hc] at hd
  have hi : Integrable (fun x => (h x - c * x) ^ 2) γ :=
    (hh.sub (memLp_x.const_mul c)).integrable_sq
  have hz := integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (h x - c * x)) hi
  constructor
  · intro he
    have : ∫ x, (h x - c * x) ^ 2 ∂γ = 0 := by rw [hd, he, sub_self]
    filter_upwards [hz.mp this] with x hx
    have hx' : (h x - c * x) ^ 2 = 0 := by simpa using hx
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hx')
  · intro he
    have : ∫ x, (h x - c * x) ^ 2 ∂γ = 0 := by
      refine hz.mpr ?_
      filter_upwards [he] with x hx
      simp [hx]
    linarith

noncomputable def kappa (h : ℝ → ℝ) : ℝ := (∫ x, x * h x ∂γ) / √(∫ x, h x ^ 2 ∂γ)

theorem kappa_sq (h : ℝ → ℝ) :
    kappa h ^ 2 = (∫ x, x * h x ∂γ) ^ 2 / ∫ x, h x ^ 2 ∂γ := by
  rw [kappa, div_pow, sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

theorem kappa_le_one (h : ℝ → ℝ) (hh : MemLp h 2 γ) : kappa h ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (sqrt_nonneg _)
  exact le_sqrt_of_sq_le (cauchy_schwarz h hh)

/-- If `κ² = 1` then `v = h ξ` has the law `N(0, Σ₀)`. -/
theorem gaussian_of_kappa_sq_eq_one (h : ℝ → ℝ) (hh : MemLp h 2 γ)
    (hk : kappa h ^ 2 = 1) :
    Measure.map h γ = gaussianReal 0 (∫ x, h x ^ 2 ∂γ).toNNReal := by
  rw [kappa_sq] at hk
  have hS : (∫ x, h x ^ 2 ∂γ) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hk; exact zero_ne_one hk
  have he : (∫ x, x * h x ∂γ) ^ 2 = ∫ x, h x ^ 2 ∂γ := (div_eq_one_iff_eq hS).mp hk
  rw [Measure.map_congr ((cauchy_schwarz_eq_iff h hh).mp he),
    gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (integral_nonneg fun x => sq_nonneg _), ← he]
  rfl

/-- **Uniqueness.** With `w₁ = κ²` (Hermite), `φ* = 1/3` forces the Gaussian law. -/
theorem gaussian_of_phiStar_eq_third (h : ℝ → ℝ) (hh : MemLp h 2 γ)
    {w : ℕ → ℝ} (hw : Weights w) (hw1 : w 1 = kappa h ^ 2)
    (hphi : phiStar w = 1 / 3) :
    Measure.map h γ = gaussianReal 0 (∫ x, h x ^ 2 ∂γ).toNNReal :=
  gaussian_of_kappa_sq_eq_one h hh (hw1 ▸ (hw.eq_third_iff.mp hphi))

/-- **Attainment.** For `h x = s x`, `s > 0`, one has `κ = 1`. -/
theorem kappa_linear {s : ℝ} (hs : 0 < s) : kappa (fun x => s * x) = 1 := by
  have h1 : ∫ x, x * (s * x) ∂γ = s := by
    simp_rw [show ∀ x : ℝ, x * (s * x) = s * x ^ 2 from fun x => by ring]
    rw [integral_const_mul, integral_sq_x, mul_one]
  have h2 : ∫ x, (s * x) ^ 2 ∂γ = s ^ 2 := by
    simp_rw [mul_pow]
    rw [integral_const_mul, integral_sq_x, mul_one]
  rw [kappa, h1, h2, sqrt_sq hs.le, div_self hs.ne']

/-- The Gaussian weights `w_j = δ_{j1}` give `φ* = 1/3`. -/
theorem phiStar_gaussian : phiStar (fun j => if j = 1 then 1 else 0) = 1 / 3 := by
  have hw : Weights (fun j => if j = 1 then (1:ℝ) else 0) :=
    ⟨fun j => by split_ifs <;> norm_num, by norm_num, hasSum_ite_eq 1 1⟩
  exact hw.eq_third_iff.mpr (by norm_num)

/-! ## Binary law: `E|ξ| = √(2/π)` -/

theorem integral_abs_gaussian : ∫ x, |x| ∂γ = kappaBinary := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : (fun x => gaussianPDFReal 0 1 x • |x|)
      = fun x => (fun y => (√(2 * π))⁻¹ * (y * rexp (-(1/2) * y ^ 2))) |x| := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one, sq_abs]
    rw [show -x ^ 2 / 2 = -(1/2) * x ^ 2 by ring]
    ring
  rw [he, integral_comp_abs (f := fun y => (√(2 * π))⁻¹ * (y * rexp (-(1/2) * y ^ 2))),
    integral_const_mul]
  have hI : ∫ y in Set.Ioi (0:ℝ), y * rexp (-(1/2) * y ^ 2) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    have e : ∫ y in Set.Ioi (0:ℝ), y * rexp (-(1/2) * y ^ 2)
        = ∫ y in Set.Ioi (0:ℝ), y ^ (1:ℝ) * rexp (-(1/2) * y ^ (2:ℝ)) := by
      simp only [rpow_one, rpow_two]
    rw [e, h, show (-((1:ℝ) + 1) / 2) = -1 by norm_num,
      show ((1:ℝ) + 1) / 2 = 1 by norm_num, rpow_neg_one, Gamma_one]
    norm_num
  rw [hI, mul_one, kappaBinary, sqrt_mul zero_le_two, sqrt_div zero_le_two]
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h2' : √2 ≠ 0 := by positivity
  have hp : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp
  linarith

end PhiStar

#print axioms PhiStar.integral_arcsin_one_sub_sq
#print axioms PhiStar.phiBinary_eq_integral
#print axioms PhiStar.phiBinary_bounds
#print axioms PhiStar.third_lt_phiBinary
#print axioms PhiStar.kappaBinary_bounds
#print axioms PhiStar.kappaBinary_lt_one
#print axioms PhiStar.a_rec
#print axioms PhiStar.a_two
#print axioms PhiStar.Weights.lower
#print axioms PhiStar.Weights.upper
#print axioms PhiStar.Weights.eq_third_iff
#print axioms PhiStar.cauchy_schwarz_eq_iff
#print axioms PhiStar.kappa_le_one
#print axioms PhiStar.gaussian_of_phiStar_eq_third
#print axioms PhiStar.kappa_linear
#print axioms PhiStar.phiStar_gaussian
#print axioms PhiStar.integral_abs_gaussian
