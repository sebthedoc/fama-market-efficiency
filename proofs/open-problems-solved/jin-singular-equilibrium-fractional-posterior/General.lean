import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic

/-!
# General Fixed-Power Non-Selection Under Fractional Posteriors

Companion formalization to `Main.lean` and `PROOF.md` for David J. Jin,
*"Singular Equilibrium and Selection of Narratives"*, arXiv:2610.11615v1 (8 Oct 2026),
Supplemental Appendix S.7 ("Multiple KL-Minimizing Distributions"), p. S13 (PDF p. 57).

This file proves, in the general finite-outcome, `d`-dimensional setting under Jin's
Assumptions 1 and S.1 (in fact slightly weaker hypotheses: Lipschitz `Q` instead of
complex-analytic `Q`, and bounded positive prior density instead of `C^∞`):

For i.i.d. draws `Y_s ~ P*` and **every** fixed fractional power `α > 0`,
almost surely, for any measurable neighborhood `U₁ ⊆ Θ` of class 1 on which
renormalizability (Assumption S.1(iv)) holds, and any distinct KL-minimizing class `Q θ₂ ≠ Q θ₁`:
- For every `ε > 0`, `μ_t^α(U₁) < ε` holds infinitely often as `t → ∞` (in particular,
  `μ_t^α(U₁)` does **not** tend to `1` almost surely).

No sample-path hypothesis and no lemma of Jin (2026) is assumed.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory Filter Topology

namespace JinGeneral

/-! ### 1. Fractional posterior definition -/

/-- Unnormalized fractional likelihood integral over a measurable set `S ⊆ ℝ^d`
with respect to prior density `μ₀` and inverse temperature `α > 0`. -/
def fracZ {Y : Type*} {d : ℕ}
    (Q : (Fin d → ℝ) → Y → ℝ) (μ₀ : (Fin d → ℝ) → ℝ)
    (α : ℝ) {t : ℕ} (ys : Fin t → Y) (S : Set (Fin d → ℝ)) : ℝ :=
  ∫ θ in S, Real.exp (α * ∑ s : Fin t, Real.log (Q θ (ys s))) * μ₀ θ

/-- Fractional posterior probability assigned to `S ⊆ Θ` after observations `ys`. -/
def fracPost {Y : Type*} {d : ℕ}
    (Θ : Set (Fin d → ℝ)) (Q : (Fin d → ℝ) → Y → ℝ) (μ₀ : (Fin d → ℝ) → ℝ)
    (α : ℝ) {t : ℕ} (ys : Fin t → Y) (S : Set (Fin d → ℝ)) : ℝ :=
  fracZ Q μ₀ α ys S / fracZ Q μ₀ α ys Θ

/-- Within-class relative fractional likelihood integral with reference distribution `Qref`. -/
def fracZRel {Y : Type*} {d : ℕ}
    (Q : (Fin d → ℝ) → Y → ℝ) (μ₀ : (Fin d → ℝ) → ℝ) (Qref : Y → ℝ)
    (α : ℝ) {t : ℕ} (ys : Fin t → Y) (S : Set (Fin d → ℝ)) : ℝ :=
  ∫ θ in S, Real.exp (-α * ∑ s : Fin t, Real.log (Qref (ys s) / Q θ (ys s))) * μ₀ θ

/-- Empirical count of outcome `y` in `ys : Fin t → Y`. -/
def empCount {Y : Type*} [DecidableEq Y] {t : ℕ} (ys : Fin t → Y) (y : Y) : ℝ :=
  ((Finset.univ.filter (fun s => ys s = y)).card : ℝ)

/-! ### 2. Elementary analytic helpers -/

lemma exp_le_one_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hx' := abs_le.mp hx
  have h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + y + y ^ 2 - Real.exp y := by
    have hderiv_g : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t)
        (1 + 2 * y - Real.exp y) y := by
      intro y
      have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) (0 + 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
      have hb : HasDerivAt (fun t : ℝ => (1 : ℝ) + t + t ^ 2) ((0 + 1) + (2 : ℕ) * y ^ (2 - 1)) y :=
        ha.add (hasDerivAt_pow 2 y)
      convert hb.sub (Real.hasDerivAt_exp y) using 1; ring
    have hderiv_g' : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + 2 * t - Real.exp t)
        (2 - Real.exp y) y := by
      intro y
      have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) + 2 * t) (0 + 2 * 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).const_mul 2)
      convert ha.sub (Real.hasDerivAt_exp y) using 1; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by
      have : Real.exp (Real.log 2) < Real.exp 1 := by
        rw [Real.exp_log (by norm_num)]; linarith [Real.exp_one_gt_d9]
      exact Real.exp_lt_exp.mp this
    have hg'_nn : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + 2 * y - Real.exp y := by
      intro y hy
      by_cases hyl : y ≤ Real.log 2
      · have hmono : MonotoneOn (fun t : ℝ => 1 + 2 * t - Real.exp t) (Set.Icc 0 (Real.log 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
            (fun t _ => (hderiv_g' t).differentiableAt.differentiableWithinAt) ?_
          intro t ht
          rw [(hderiv_g' t).deriv]
          have h2 : Real.exp t ≤ 2 := by
            calc Real.exp t ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (interior_subset ht).2
              _ = 2 := Real.exp_log (by norm_num)
          linarith
        simpa using hmono ⟨le_rfl, hlog2_pos.le⟩ ⟨hy.1, hyl⟩ hy.1
      · push Not at hyl
        have hanti : AntitoneOn (fun t : ℝ => 1 + 2 * t - Real.exp t) (Set.Icc (Real.log 2) 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
            (fun t _ => (hderiv_g' t).differentiableAt.differentiableWithinAt) ?_
          intro t ht
          rw [(hderiv_g' t).deriv]
          have h2 : (2 : ℝ) ≤ Real.exp t := by
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp t := Real.exp_le_exp.mpr (interior_subset ht).1
          linarith
        have h1' := hanti ⟨hyl.le, hy.2⟩ ⟨hlog2_lt1.le, le_rfl⟩ hy.2
        linarith [Real.exp_one_lt_d9]
    have hmono_g : MonotoneOn (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
        (fun t _ => (hderiv_g t).differentiableAt.differentiableWithinAt) ?_
      intro t ht; rw [(hderiv_g t).deriv]; exact hg'_nn t (interior_subset ht)
    intro y hy; simpa using hmono_g ⟨le_rfl, zero_le_one⟩ hy hy.1
  by_cases hx0 : 0 ≤ x
  · linarith [h1 x ⟨hx0, hx'.2⟩]
  · push Not at hx0
    have hderiv_g : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t)
        (1 + 2 * y - Real.exp y) y := by
      intro y
      have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) (0 + 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
      have hb : HasDerivAt (fun t : ℝ => (1 : ℝ) + t + t ^ 2) ((0 + 1) + (2 : ℕ) * y ^ (2 - 1)) y :=
        ha.add (hasDerivAt_pow 2 y)
      convert hb.sub (Real.hasDerivAt_exp y) using 1; ring
    have hanti_g : AntitoneOn (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t) (Set.Icc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
        (fun t _ => (hderiv_g t).differentiableAt.differentiableWithinAt) ?_
      intro t ht; rw [(hderiv_g t).deriv]; linarith [Real.add_one_le_exp t, (interior_subset ht).2]
    simpa using hanti_g ⟨hx'.1, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0.le

lemma abs_log_div_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log (a / b)| ≤ |a - b| / c := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [show b / a = (a / b)⁻¹ by field_simp, Real.log_inv] at h
    have hdiff : (a / b)⁻¹ - 1 ≤ |a - b| / c := by
      rw [show (a / b)⁻¹ - 1 = (b - a) / a by field_simp]
      exact (div_le_div_of_nonneg_right (by rw [show b - a = -(a - b) by ring]; exact neg_le_abs _)
        ha0.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hc ha)
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have hdiff : a / b - 1 ≤ |a - b| / c := by
      rw [show a / b - 1 = (a - b) / b by field_simp]
      exact (div_le_div_of_nonneg_right (le_abs_self _) hb0.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hc hb)
    linarith

lemma sum_obs_eq_empCount {Y : Type*} [Fintype Y] [DecidableEq Y] {t : ℕ}
    (ys : Fin t → Y) (g : Y → ℝ) :
    ∑ s : Fin t, g (ys s) = ∑ y : Y, empCount ys y * g y := by
  unfold empCount
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := ys) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ s ∈ Finset.univ.filter (fun s => ys s = y), g (ys s)
      = ∑ _s ∈ Finset.univ.filter (fun s => ys s = y), g y :=
          Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
    _ = ((Finset.univ.filter (fun s => ys s = y)).card : ℝ) * g y := by
          rw [Finset.sum_const, nsmul_eq_mul]

lemma empCount_eq_sum_range {Y : Type*} [DecidableEq Y] {t : ℕ} (ys : ℕ → Y) (y : Y) :
    empCount (fun s : Fin t => ys s) y =
      ∑ s ∈ Finset.range t, (if ys s = y then (1 : ℝ) else 0) := by
  unfold empCount
  rw [← Fin.sum_univ_eq_sum_range (fun s => if ys s = y then (1 : ℝ) else 0) t, Finset.sum_boole]

/-- Elementary telescoping summability: `∑ t^(-2) < ∞`. -/
lemma summable_nat_rpow_neg_two : Summable (fun t : ℕ => (t : ℝ) ^ (-2 : ℝ)) := by
  have htel : Summable (fun t : ℕ => (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ))) := by
    refine summable_of_sum_range_le (c := 1) (fun _ => by positivity) fun m => ?_
    have heq : ∑ t ∈ Finset.range m, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ)) =
        1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
    rw [heq]; linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]
  have hshift : Summable (fun t : ℕ => (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) :=
    htel.congr fun t => by push_cast; rfl
  refine Summable.of_norm_bounded_eventually_nat (hshift.mul_left 2) ?_
  filter_upwards [eventually_ge_atTop 4] with t ht
  have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by linarith), Real.rpow_two,
      show (t : ℝ) ^ 2 = (t : ℝ) * (t : ℝ) by ring, ← one_div,
      show 2 * ((1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) =
        2 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### 3. General Chernoff bound for bounded mean-zero i.i.d. sums -/

lemma integral_exp_le_of_abs_le_B
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {B : ℝ} (hB : 0 < B) (hmeas : Measurable Z)
    (hbd : ∀ ω, |Z ω| ≤ B) (hmean : ∫ ω, Z ω ∂P = 0)
    {lam : ℝ} (hlam : |lam| ≤ 1 / B) :
    ∫ ω, Real.exp (lam * Z ω) ∂P ≤ Real.exp ((B * lam) ^ 2) := by
  have hint_Z : Integrable Z P := Integrable.of_bound hmeas.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd ω)
  have hprod_bd : ∀ ω, |lam * Z ω| ≤ 1 := fun ω => by
    rw [abs_mul]
    calc |lam| * |Z ω| ≤ (1 / B) * B := mul_le_mul hlam (hbd ω) (abs_nonneg _) (by positivity)
      _ = 1 := by field_simp [hB.ne']
  have hint_exp : Integrable (fun ω => Real.exp (lam * Z ω)) P :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable
      (hmeas.aestronglyMeasurable.const_mul lam)) (Real.exp 1)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hprod_bd ω)))
  have hint_rhs : Integrable (fun ω => 1 + lam * Z ω + (B * lam) ^ 2) P :=
    ((integrable_const (1 : ℝ)).add (hint_Z.const_mul lam)).add (integrable_const _)
  have hle : ∀ ω, Real.exp (lam * Z ω) ≤ 1 + lam * Z ω + (B * lam) ^ 2 := fun ω => by
    have h1 := exp_le_one_add_sq (hprod_bd ω)
    have hsq : (lam * Z ω) ^ 2 ≤ (B * lam) ^ 2 := by
      have hz : (Z ω) ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp (hbd ω)]
      nlinarith [sq_nonneg lam]
    linarith
  calc ∫ ω, Real.exp (lam * Z ω) ∂P
      ≤ ∫ ω, (1 + lam * Z ω + (B * lam) ^ 2) ∂P := integral_mono hint_exp hint_rhs hle
    _ = (∫ ω, (1 + lam * Z ω) ∂P) + ∫ _ω, (B * lam) ^ 2 ∂P :=
          integral_add ((integrable_const (1 : ℝ)).add (hint_Z.const_mul lam)) (integrable_const _)
    _ = ((∫ _ω, (1 : ℝ) ∂P) + lam * ∫ ω, Z ω ∂P) + (B * lam) ^ 2 := by
          rw [integral_add (integrable_const (1 : ℝ)) (hint_Z.const_mul lam),
              integral_const_mul, integral_const]; simp
    _ = 1 + (B * lam) ^ 2 := by rw [integral_const, hmean]; simp
    _ ≤ Real.exp ((B * lam) ^ 2) := by linarith [Real.add_one_le_exp ((B * lam) ^ 2)]

lemma chernoff_upper_B
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hindep : iIndepFun Z P)
    (hmeas : ∀ s, Measurable (Z s))
    (hbd : ∀ s ω, |Z s ω| ≤ B)
    (hmean : ∀ s, ∫ ω, Z s ω ∂P = 0)
    {t : ℕ} (ht : 0 < t) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * B * (t : ℝ)) :
    P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} ≤
      ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * B ^ 2 * (t : ℝ)))) := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let lam : ℝ := u / (2 * B ^ 2 * (t : ℝ))
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam_bd : |lam| ≤ 1 / B := by
    rw [abs_of_nonneg hlam0]; dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) hB]
    nlinarith
  let f : ℕ → Ω → ℝ := fun s ω => Real.exp (lam * Z s ω)
  have hf_indep : iIndepFun f P :=
    hindep.comp (fun _ x => Real.exp (lam * x))
      (fun _ => Real.continuous_exp.measurable.comp (measurable_const_mul lam))
  have hf_meas_m : ∀ s, Measurable (f s) := fun s =>
    Real.continuous_exp.measurable.comp ((measurable_const_mul lam).comp (hmeas s))
  have hprod_eq : (fun ω => Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)) =
      (fun ω => ∏ s ∈ Finset.range t, f s ω) := by
    ext ω; rw [Finset.mul_sum, Real.exp_sum]
  have hint_prod : Integrable (fun ω => Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((Finset.measurable_sum _ fun s _ => hmeas s).const_mul lam).aestronglyMeasurable)
      (Real.exp t) (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        rw [Finset.mul_sum]
        calc ∑ s ∈ Finset.range t, lam * Z s ω
            ≤ ∑ _s ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
                have h1 : lam * Z s ω ≤ |lam * Z s ω| := le_abs_self _
                rw [abs_mul] at h1
                have h2 : |lam| * |Z s ω| ≤ (1 / B) * B :=
                  mul_le_mul hlam_bd (hbd s ω) (abs_nonneg _) (by positivity)
                have h3 : (1 / B) * B = 1 := by field_simp [hB.ne']
                linarith
          _ = t := by simp)
  have hmgf : ∫ ω, Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω) ∂P ≤
      Real.exp ((t : ℝ) * (B * lam) ^ 2) := by
    have hprod_ind : ∀ n : ℕ,
        ∫ ω, (∏ s ∈ Finset.range n, f s ω) ∂P = ∏ s ∈ Finset.range n, ∫ ω, f s ω ∂P := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : (fun ω => ∏ s ∈ Finset.range (n + 1), f s ω) =
            (fun ω => (∏ s ∈ Finset.range n, f s ω) * f n ω) := by
          ext ω; exact Finset.prod_range_succ (fun s => f s ω) n
        have hdisj : Disjoint (Finset.range n) {n} := by simp [Finset.mem_range]
        have hind1 := hf_indep.indepFun_finset (Finset.range n) {n} hdisj hf_meas_m
        have hind : IndepFun (fun ω => ∏ s ∈ Finset.range n, f s ω) (f n) P := by
          have h := hind1.comp
            (φ := fun g : Finset.range n → ℝ => ∏ s : Finset.range n, g s)
            (ψ := fun g : ({n} : Finset ℕ) → ℝ => g ⟨n, Finset.mem_singleton_self n⟩)
            (Finset.measurable_prod _ fun s _ => @measurable_pi_apply (Finset.range n) (fun _ => ℝ) _ s)
            (@measurable_pi_apply ({n} : Finset ℕ) (fun _ => ℝ) _ ⟨n, Finset.mem_singleton_self n⟩)
          convert h using 1
          · ext ω; exact (Finset.prod_attach (Finset.range n) (fun s => f s ω)).symm
          · rfl
        have hmp : AEStronglyMeasurable (fun ω => ∏ s ∈ Finset.range n, f s ω) P :=
          (Finset.measurable_prod _ fun s _ => hf_meas_m s).aestronglyMeasurable
        rw [hstep, Finset.prod_range_succ, ← ih]
        exact hind.integral_mul_eq_mul_integral hmp (hf_meas_m n).aestronglyMeasurable
    rw [hprod_eq, hprod_ind t]
    calc ∏ s ∈ Finset.range t, ∫ ω, f s ω ∂P
        ≤ ∏ _s ∈ Finset.range t, Real.exp ((B * lam) ^ 2) := by
            gcongr with s _
            exact integral_exp_le_of_abs_le_B hB (hmeas s) (hbd s) (hmean s) hlam_bd
      _ = Real.exp ((t : ℝ) * (B * lam) ^ 2) := by
            rw [← Real.exp_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} ⊆
      {ω | Real.exp (lam * u) ≤ Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)} :=
    fun _ hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam0)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hint_prod (Real.exp (lam * u))
  have hmR : (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
      (P {ω | Real.exp (lam * u) ≤ Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hP_le : (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
      Real.exp (-(u ^ 2) / (4 * B ^ 2 * (t : ℝ))) := by
    have h1 : Real.exp (lam * u) * (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
        Real.exp ((t : ℝ) * (B * lam) ^ 2) :=
      (mul_le_mul_of_nonneg_left hmR (Real.exp_pos _).le).trans (hmarkov.trans hmgf)
    have h2 : (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
        Real.exp ((t : ℝ) * (B * lam) ^ 2 - lam * u) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]; linarith
    have heq : (t : ℝ) * (B * lam) ^ 2 - lam * u = -(u ^ 2) / (4 * B ^ 2 * (t : ℝ)) := by
      dsimp [lam]; field_simp [hB.ne', htR.ne']; ring
    rwa [heq] at h2
  calc P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}
      = ENNReal.ofReal (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * B ^ 2 * (t : ℝ)))) := ENNReal.ofReal_le_ofReal hP_le

lemma chernoff_abs_B
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 < B)
    (hindep : iIndepFun Z P)
    (hmeas : ∀ s, Measurable (Z s))
    (hbd : ∀ s ω, |Z s ω| ≤ B)
    (hmean : ∀ s, ∫ ω, Z s ω ∂P = 0)
    {t : ℕ} (ht : 0 < t) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * B * (t : ℝ)) :
    P {ω | u ≤ |∑ s ∈ Finset.range t, Z s ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (4 * B ^ 2 * (t : ℝ)))) := by
  have hsub : {ω | u ≤ |∑ s ∈ Finset.range t, Z s ω|} ⊆
      {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} ∪
      {ω | u ≤ ∑ s ∈ Finset.range t, (-Z s ω)} := by
    intro ω hω; change u ≤ |∑ s ∈ Finset.range t, Z s ω| at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    by_cases h : 0 ≤ ∑ s ∈ Finset.range t, Z s ω
    · left; rwa [abs_of_nonneg h] at hω
    · right; push Not at h; rwa [abs_of_neg h] at hω
  have hup := chernoff_upper_B hB hindep hmeas hbd hmean ht hu0 hu2
  have hlo := chernoff_upper_B hB (hindep.comp (fun _ x => -x) (fun _ => measurable_neg))
    (fun s => (hmeas s).neg) (fun s ω => by change |-Z s ω| ≤ B; rw [abs_neg]; exact hbd s ω)
    (fun s => by change ∫ ω, -Z s ω ∂P = 0; rw [integral_neg, hmean s, neg_zero]) ht hu0 hu2
  calc P {ω | u ≤ |∑ s ∈ Finset.range t, Z s ω|}
      ≤ P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} + P {ω | u ≤ ∑ s ∈ Finset.range t, (-Z s ω)} :=
          (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * B ^ 2 * (t : ℝ)))) +
          ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * B ^ 2 * (t : ℝ)))) := add_le_add hup hlo
    _ = ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (4 * B ^ 2 * (t : ℝ)))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf

/-! ### 4. Step (d): One-sided tail lower bound without symmetry -/

/-- Moments of a finite sum of i.i.d. bounded mean-zero variables:
`E[S] = 0`, `E[S^2] = n * σ^2`, `E[S^4] ≤ (3 * σ^4 + B^4) * n^2`. -/
lemma block_moments_gen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {B σ2 : ℝ} (hB : 0 < B)
    (hindep : iIndepFun X P)
    (hmeas : ∀ s, Measurable (X s))
    (hbd : ∀ s ω, |X s ω| ≤ B)
    (hmean : ∀ s, ∫ ω, X s ω ∂P = 0)
    (hvar : ∀ s, ∫ ω, (X s ω) ^ 2 ∂P = σ2)
    (I : Finset ℕ) :
    let S : Ω → ℝ := fun ω => ∑ s ∈ I, X s ω
    (∫ ω, S ω ∂P = 0) ∧
    (∫ ω, (S ω) ^ 2 ∂P = (I.card : ℝ) * σ2) ∧
    (∫ ω, (S ω) ^ 4 ∂P ≤ (3 * σ2 ^ 2 + B ^ 4) * (I.card : ℝ) ^ 2) := by
  intro S
  have hpow_int : ∀ (f : Ω → ℝ) (m : ℕ) (M : ℝ),
      AEStronglyMeasurable f P → (∀ ω, |f ω| ≤ M) → Integrable (fun ω => (f ω) ^ m) P :=
    fun f m M hf hM => Integrable.of_bound (hf.pow m) (M ^ m) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM ω) m)
  have hκ_ge_B4 : B ^ 4 ≤ 3 * σ2 ^ 2 + B ^ 4 := by nlinarith [sq_nonneg σ2]
  have hσ2_nn : 0 ≤ σ2 := by
    rw [← hvar 0]; exact integral_nonneg fun _ => sq_nonneg _
  classical
  induction I using Finset.induction_on with
  | empty => simp [S]
  | insert a J ha ih =>
    rcases ih with ⟨ih1, ih2, ih4⟩
    let SJ : Ω → ℝ := fun ω => ∑ s ∈ J, X s ω
    have hSJ_m : Measurable SJ := Finset.measurable_sum J fun s _ => hmeas s
    have hSJ_bd : ∀ ω, |SJ ω| ≤ (J.card : ℝ) * B := fun ω => by
      calc |∑ s ∈ J, X s ω| ≤ ∑ s ∈ J, |X s ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ J, B := Finset.sum_le_sum fun s _ => hbd s ω
        _ = (J.card : ℝ) * B := by simp
    have hS_eq : ∀ ω, ∑ s ∈ insert a J, X s ω = SJ ω + X a ω := fun ω => by
      rw [Finset.sum_insert ha]; ring
    have hind_SJ : IndepFun SJ (X a) P := by
      have hraw := hindep.indepFun_finset J {a} (Finset.disjoint_singleton_right.mpr ha) hmeas
      have h := hraw.comp
        (φ := fun g : J → ℝ => ∑ s : J, g s)
        (ψ := fun g : ({a} : Finset ℕ) → ℝ => g ⟨a, Finset.mem_singleton_self a⟩)
        (Finset.measurable_sum _ fun s _ => @measurable_pi_apply J (fun _ => ℝ) _ s)
        (@measurable_pi_apply ({a} : Finset ℕ) (fun _ => ℝ) _ ⟨a, Finset.mem_singleton_self a⟩)
      convert h using 1
      · ext ω; exact (Finset.sum_attach J (fun s => X s ω)).symm
      · rfl
    have hmul_eq : ∀ p q : ℕ,
        ∫ ω, (SJ ω) ^ p * (X a ω) ^ q ∂P =
          (∫ ω, (SJ ω) ^ p ∂P) * (∫ ω, (X a ω) ^ q ∂P) := fun p q =>
      (hind_SJ.comp (measurable_id.pow_const p) (measurable_id.pow_const q)).integral_mul_eq_mul_integral
        (hSJ_m.pow_const p).aestronglyMeasurable ((hmeas a).pow_const q).aestronglyMeasurable
    have hpi : ∀ p q : ℕ, Integrable (fun ω => (SJ ω) ^ p * (X a ω) ^ q) P := fun p q =>
      Integrable.of_bound
        ((hSJ_m.pow_const p).mul ((hmeas a).pow_const q)).aestronglyMeasurable
        (((J.card : ℝ) * B) ^ p * B ^ q) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hSJ_bd ω) p)
            (pow_le_pow_left₀ (abs_nonneg _) (hbd a ω) q) (by positivity) (by positivity))
    have hcard : ((insert a J).card : ℝ) = (J.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    have ih1' : ∫ ω, SJ ω ∂P = 0 := ih1
    have ih2' : ∫ ω, (SJ ω) ^ 2 ∂P = (J.card : ℝ) * σ2 := ih2
    have ih4' : ∫ ω, (SJ ω) ^ 4 ∂P ≤ (3 * σ2 ^ 2 + B ^ 4) * (J.card : ℝ) ^ 2 := ih4
    have hX1 := hmean a
    have hX2 := hvar a
    have hX4_le : ∫ ω, (X a ω) ^ 4 ∂P ≤ B ^ 4 := by
      have hint := hpow_int (X a) 4 B (hmeas a).aestronglyMeasurable (hbd a)
      calc ∫ ω, (X a ω) ^ 4 ∂P ≤ ∫ _ω, B ^ 4 ∂P := integral_mono hint (integrable_const _) fun ω => by
            have := pow_le_pow_left₀ (abs_nonneg _) (hbd a ω) 4
            rwa [← abs_pow, abs_of_nonneg (by positivity)] at this
        _ = B ^ 4 := by simp
    change (∫ ω, ∑ s ∈ insert a J, X s ω ∂P = 0) ∧
      (∫ ω, (∑ s ∈ insert a J, X s ω) ^ 2 ∂P = ((insert a J).card : ℝ) * σ2) ∧
      (∫ ω, (∑ s ∈ insert a J, X s ω) ^ 4 ∂P ≤ (3 * σ2 ^ 2 + B ^ 4) * ((insert a J).card : ℝ) ^ 2)
    have h1 : ∫ ω, ∑ s ∈ insert a J, X s ω ∂P = 0 := by
      have hSJ_i : Integrable SJ P := by simpa using hpow_int SJ 1 ((J.card : ℝ) * B) hSJ_m.aestronglyMeasurable hSJ_bd
      have hXa_i : Integrable (X a) P := by simpa using hpow_int (X a) 1 B (hmeas a).aestronglyMeasurable (hbd a)
      rw [show (fun ω => ∑ s ∈ insert a J, X s ω) = fun ω => SJ ω + X a ω from funext hS_eq,
          integral_add hSJ_i hXa_i, ih1', hX1, add_zero]
    have h2 : ∫ ω, (∑ s ∈ insert a J, X s ω) ^ 2 ∂P = ((insert a J).card : ℝ) * σ2 := by
      have hexp : (fun ω => (∑ s ∈ insert a J, X s ω) ^ 2) =
          fun ω => ((SJ ω) ^ 2 * (X a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1)) +
            (SJ ω) ^ 0 * (X a ω) ^ 2 := by ext ω; rw [hS_eq ω]; ring
      rw [hexp]
      have hs1' : ∫ ω, ((SJ ω) ^ 2 * (X a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1) +
            (SJ ω) ^ 0 * (X a ω) ^ 2) ∂P =
          (∫ ω, ((SJ ω) ^ 2 * (X a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1)) ∂P) +
            ∫ ω, (SJ ω) ^ 0 * (X a ω) ^ 2 ∂P :=
        integral_add (f := fun ω => (SJ ω) ^ 2 * (X a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1))
          (g := fun ω => (SJ ω) ^ 0 * (X a ω) ^ 2)
          ((hpi 2 0).add ((hpi 1 1).const_mul 2)) (hpi 0 2)
      have hs2 : ∫ ω, ((SJ ω) ^ 2 * (X a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1)) ∂P =
          (∫ ω, (SJ ω) ^ 2 * (X a ω) ^ 0 ∂P) + 2 * ∫ ω, (SJ ω) ^ 1 * (X a ω) ^ 1 ∂P := by
        rw [← integral_const_mul]
        exact integral_add (f := fun ω => (SJ ω) ^ 2 * (X a ω) ^ 0)
          (g := fun ω => 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1)) (hpi 2 0) ((hpi 1 1).const_mul 2)
      calc ∫ ω, ((SJ ω) ^ 2 * (X a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1) +
              (SJ ω) ^ 0 * (X a ω) ^ 2) ∂P
          = (∫ ω, ((SJ ω) ^ 2 * (X a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (X a ω) ^ 1)) ∂P) +
              ∫ ω, (SJ ω) ^ 0 * (X a ω) ^ 2 ∂P := hs1'
        _ = (∫ ω, (SJ ω) ^ 2 * (X a ω) ^ 0 ∂P + 2 * ∫ ω, (SJ ω) ^ 1 * (X a ω) ^ 1 ∂P) +
              ∫ ω, (SJ ω) ^ 0 * (X a ω) ^ 2 ∂P := by rw [hs2]
        _ = ((insert a J).card : ℝ) * σ2 := by
              rw [hmul_eq 2 0, hmul_eq 1 1, hmul_eq 0 2]
              simp only [pow_zero, pow_one, integral_const, smul_eq_mul, Measure.real,
                measure_univ, ENNReal.toReal_one, one_mul, mul_one]
              rw [ih1', ih2', hX1, hX2, hcard]; ring
    have h4 : ∫ ω, (∑ s ∈ insert a J, X s ω) ^ 4 ∂P ≤
        (3 * σ2 ^ 2 + B ^ 4) * ((insert a J).card : ℝ) ^ 2 := by
      have hexp : (fun ω => (∑ s ∈ insert a J, X s ω) ^ 4) =
          fun ω => ((((SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1)) +
            6 * ((SJ ω) ^ 2 * (X a ω) ^ 2)) + 4 * ((SJ ω) ^ 1 * (X a ω) ^ 3)) +
            (SJ ω) ^ 0 * (X a ω) ^ 4 := by ext ω; rw [hS_eq ω]; ring
      rw [hexp]
      have hs1 := integral_add (μ := P)
        (f := fun ω => (SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1) +
          6 * ((SJ ω) ^ 2 * (X a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (X a ω) ^ 3))
        (g := fun ω => (SJ ω) ^ 0 * (X a ω) ^ 4)
        ((((hpi 4 0).add ((hpi 3 1).const_mul 4)).add ((hpi 2 2).const_mul 6)).add
          ((hpi 1 3).const_mul 4)) (hpi 0 4)
      have hs2 : ∫ ω, ((SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1) +
          6 * ((SJ ω) ^ 2 * (X a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (X a ω) ^ 3)) ∂P =
        (∫ ω, ((SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1) +
          6 * ((SJ ω) ^ 2 * (X a ω) ^ 2)) ∂P) + 4 * ∫ ω, (SJ ω) ^ 1 * (X a ω) ^ 3 ∂P := by
        rw [← integral_const_mul]
        exact integral_add (f := fun ω => (SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1) +
          6 * ((SJ ω) ^ 2 * (X a ω) ^ 2))
          (g := fun ω => 4 * ((SJ ω) ^ 1 * (X a ω) ^ 3))
          (((hpi 4 0).add ((hpi 3 1).const_mul 4)).add ((hpi 2 2).const_mul 6))
          ((hpi 1 3).const_mul 4)
      have hs3 : ∫ ω, ((SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1) +
          6 * ((SJ ω) ^ 2 * (X a ω) ^ 2)) ∂P =
        (∫ ω, ((SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1)) ∂P) +
          6 * ∫ ω, (SJ ω) ^ 2 * (X a ω) ^ 2 ∂P := by
        rw [← integral_const_mul]
        exact integral_add (f := fun ω => (SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1))
          (g := fun ω => 6 * ((SJ ω) ^ 2 * (X a ω) ^ 2))
          ((hpi 4 0).add ((hpi 3 1).const_mul 4)) ((hpi 2 2).const_mul 6)
      have hs4 : ∫ ω, ((SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1)) ∂P =
        (∫ ω, (SJ ω) ^ 4 * (X a ω) ^ 0 ∂P) + 4 * ∫ ω, (SJ ω) ^ 3 * (X a ω) ^ 1 ∂P := by
        rw [← integral_const_mul]
        exact integral_add (f := fun ω => (SJ ω) ^ 4 * (X a ω) ^ 0)
          (g := fun ω => 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1)) (hpi 4 0) ((hpi 3 1).const_mul 4)
      have hval : ∫ ω, ((SJ ω) ^ 4 * (X a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (X a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (X a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (X a ω) ^ 3) +
            (SJ ω) ^ 0 * (X a ω) ^ 4) ∂P =
          (∫ ω, (SJ ω) ^ 4 ∂P) + 6 * (J.card : ℝ) * σ2 ^ 2 + ∫ ω, (X a ω) ^ 4 ∂P := by
        rw [hs1, hs2, hs3, hs4, hmul_eq 4 0, hmul_eq 3 1, hmul_eq 2 2, hmul_eq 1 3, hmul_eq 0 4]
        simp only [pow_zero, pow_one, integral_const, smul_eq_mul, Measure.real,
          measure_univ, ENNReal.toReal_one, one_mul, mul_one]
        rw [ih1', ih2', hX1, hX2]; ring
      rw [hval, hcard]
      have hcard_nn : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
      have hB4_nn : 0 ≤ B ^ 4 := by positivity
      nlinarith [ih4', hX4_le, sq_nonneg σ2, mul_nonneg hcard_nn hB4_nn]
    exact ⟨h1, h2, h4⟩

set_option maxHeartbeats 400000 in
/-- One-sided tail lower bound for ANY mean-zero bounded i.i.d. block sum (no symmetry needed!):
with `κ := 3 * σ2^2 + B^4`, `c2 := σ2 * √σ2 / (4 * √(2 * κ))`, `p0 := σ2^2 / (128 * κ)`:
`P(S_I ≥ (c2 / 2) * √n) ≥ p0`. -/
lemma block_one_sided_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {B σ2 : ℝ} (hB : 0 < B) (hσ2 : 0 < σ2)
    (hindep : iIndepFun X P)
    (hmeas : ∀ s, Measurable (X s))
    (hbd : ∀ s ω, |X s ω| ≤ B)
    (hmean : ∀ s, ∫ ω, X s ω ∂P = 0)
    (hvar : ∀ s, ∫ ω, (X s ω) ^ 2 ∂P = σ2)
    {I : Finset ℕ} (hI : I.Nonempty) :
    let κ : ℝ := 3 * σ2 ^ 2 + B ^ 4
    let c2 : ℝ := σ2 * Real.sqrt σ2 / (4 * Real.sqrt (2 * κ))
    let p0 : ℝ := σ2 ^ 2 / (128 * κ)
    ENNReal.ofReal p0 ≤
      P {ω | (c2 / 2) * Real.sqrt (I.card : ℝ) ≤ ∑ s ∈ I, X s ω} := by
  intro κ c2 p0
  let S : Ω → ℝ := fun ω => ∑ s ∈ I, X s ω
  have hS_m : Measurable S := Finset.measurable_sum I fun s _ => hmeas s
  have hS_bd : ∀ ω, |S ω| ≤ (I.card : ℝ) * B := fun ω => by
    calc |∑ s ∈ I, X s ω| ≤ ∑ s ∈ I, |X s ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ I, B := Finset.sum_le_sum fun s _ => hbd s ω
      _ = (I.card : ℝ) * B := by simp
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hc2_pos : 0 < c2 := by dsimp [c2]; positivity
  have hn_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  have hsn_pos : 0 < Real.sqrt (I.card : ℝ) := Real.sqrt_pos.mpr hn_pos
  have ⟨hE1, hE2, hE4⟩ := block_moments_gen hB hindep hmeas hbd hmean hvar I
  have hS_int : Integrable S P := Integrable.of_bound hS_m.aestronglyMeasurable
    ((I.card : ℝ) * B) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hS_bd ω)
  have hS2_int : Integrable (fun ω => (S ω) ^ 2) P :=
    Integrable.of_bound (hS_m.pow_const 2).aestronglyMeasurable (((I.card : ℝ) * B) ^ 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 2)
  have hS4_int : Integrable (fun ω => (S ω) ^ 4) P :=
    Integrable.of_bound (hS_m.pow_const 4).aestronglyMeasurable (((I.card : ℝ) * B) ^ 4)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 4)
  have hSabs_int : Integrable (fun ω => |S ω|) P := hS_int.abs
  -- Step 1: Lower bound E[|S|] using a^2 ≤ u * a + u^(-2) * a^4
  let u : ℝ := Real.sqrt (2 * κ / σ2) * Real.sqrt (I.card : ℝ)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_sq : u ^ 2 = (2 * κ / σ2) * (I.card : ℝ) := by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
  have hEabs_lo : (I.card : ℝ) * σ2 / (2 * u) ≤ ∫ ω, |S ω| ∂P := by
    have hpt : ∀ ω, (S ω) ^ 2 ≤ u * |S ω| + (u ^ 2)⁻¹ * (S ω) ^ 4 := fun ω => by
      by_cases h : |S ω| ≤ u
      · have h1 : (S ω) ^ 2 ≤ u * |S ω| := by
          rw [← sq_abs (S ω)]; nlinarith [abs_nonneg (S ω)]
        have h2 : 0 ≤ (u ^ 2)⁻¹ * (S ω) ^ 4 := by positivity
        linarith
      · push Not at h
        have h1 : u ^ 2 ≤ (S ω) ^ 2 := by
          rw [← sq_abs (S ω)]; nlinarith [abs_nonneg (S ω)]
        have h2 : (S ω) ^ 2 ≤ (u ^ 2)⁻¹ * (S ω) ^ 4 := by
          rw [show (u ^ 2)⁻¹ * (S ω) ^ 4 = ((S ω) ^ 2 * (S ω) ^ 2) / u ^ 2 by ring]
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (S ω)]
        have h3 : 0 ≤ u * |S ω| := by positivity
        linarith
    have hI := integral_mono hS2_int ((hSabs_int.const_mul u).add (hS4_int.const_mul (u ^ 2)⁻¹)) hpt
    rw [hE2] at hI
    have hrhs : ∫ ω, (u * |S ω| + (u ^ 2)⁻¹ * (S ω) ^ 4) ∂P =
        u * ∫ ω, |S ω| ∂P + (u ^ 2)⁻¹ * ∫ ω, (S ω) ^ 4 ∂P := by
      rw [integral_add (hSabs_int.const_mul u) (hS4_int.const_mul (u ^ 2)⁻¹),
          integral_const_mul, integral_const_mul]
    have hI' : (I.card : ℝ) * σ2 ≤ ∫ ω, (u * |S ω| + (u ^ 2)⁻¹ * (S ω) ^ 4) ∂P := hI
    rw [hrhs] at hI'
    have h4bd : (u ^ 2)⁻¹ * ∫ ω, (S ω) ^ 4 ∂P ≤ (I.card : ℝ) * σ2 / 2 := by
      calc (u ^ 2)⁻¹ * ∫ ω, (S ω) ^ 4 ∂P
          ≤ (u ^ 2)⁻¹ * (κ * (I.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hE4 (by positivity)
        _ = (I.card : ℝ) * σ2 / 2 := by
            rw [hu_sq]; field_simp [hκ_pos.ne', hσ2.ne', hn_pos.ne']
    rw [div_le_iff₀ (by positivity)]; linarith [hI', h4bd]
  -- Step 2: E[S_+] = (1/2) * E[|S|] since E[S] = 0
  let Sp : Ω → ℝ := fun ω => max (S ω) 0
  have hSp_eq : ∀ ω, Sp ω = (|S ω| + S ω) / 2 := fun ω => by
    dsimp [Sp]
    by_cases h : 0 ≤ S ω
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · push Not at h; rw [max_eq_right h.le, abs_of_neg h]; ring
  have hSp_int : Integrable Sp P := by
    rw [show Sp = fun ω => (|S ω| + S ω) / 2 from funext hSp_eq]
    exact (hSabs_int.add hS_int).div_const 2
  have hESp_lo : c2 * Real.sqrt (I.card : ℝ) ≤ ∫ ω, Sp ω ∂P := by
    have hval : ∫ ω, Sp ω ∂P = (∫ ω, |S ω| ∂P) / 2 := by
      rw [show Sp = fun ω => (|S ω| + S ω) / 2 from funext hSp_eq, integral_div,
          integral_add hSabs_int hS_int, hE1, add_zero]
    have hconst : (I.card : ℝ) * σ2 / (4 * u) = c2 * Real.sqrt (I.card : ℝ) := by
      dsimp [u, c2]
      have hsq : Real.sqrt (I.card : ℝ) ^ 2 = I.card := Real.sq_sqrt hn_pos.le
      have hs1 : Real.sqrt (2 * κ / σ2) = Real.sqrt (2 * κ) / Real.sqrt σ2 :=
        Real.sqrt_div (by positivity) σ2
      rw [hs1]
      have hsqσ : Real.sqrt σ2 ^ 2 = σ2 := Real.sq_sqrt hσ2.le
      have h1 : Real.sqrt (2 * κ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2 : Real.sqrt σ2 ≠ 0 := (Real.sqrt_pos.mpr hσ2).ne'
      have h3 : Real.sqrt (I.card : ℝ) ≠ 0 := hsn_pos.ne'
      have h_lhs : (I.card : ℝ) * σ2 / (4 * (Real.sqrt (2 * κ) / Real.sqrt σ2 * Real.sqrt (I.card : ℝ)))
          = Real.sqrt σ2 * σ2 * Real.sqrt (I.card : ℝ) / (4 * Real.sqrt (2 * κ)) := by
        field_simp [h1, h2, h3]; nlinarith [hsq]
      rw [h_lhs]; ring
    rw [hval]
    have : (I.card : ℝ) * σ2 / (4 * u) = ((I.card : ℝ) * σ2 / (2 * u)) / 2 := by ring
    linarith [hEabs_lo, hconst]
  -- Step 3: Paley–Zygmund on S_+
  let E : Set Ω := {ω | (c2 / 2) * Real.sqrt (I.card : ℝ) ≤ S ω}
  have hE_m : MeasurableSet E := hS_m measurableSet_Ici
  have hind_int : Integrable (E.indicator (fun _ => (1 : ℝ))) P := (integrable_const 1).indicator hE_m
  let t : ℝ := c2 / (4 * σ2 * Real.sqrt (I.card : ℝ))
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hpt2 : ∀ ω, Sp ω ≤ (c2 / 2) * Real.sqrt (I.card : ℝ) + t * (S ω) ^ 2 +
      (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, mul_one]
      have hsq : 0 ≤ (Real.sqrt t * S ω - 1 / (2 * Real.sqrt t)) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hexp : (Real.sqrt t * S ω - 1 / (2 * Real.sqrt t)) ^ 2 =
          t * (S ω) ^ 2 - S ω + 1 / (4 * t) := by field_simp [hst_ne]; rw [hst]; ring
      have hS_le : Sp ω ≤ t * (S ω) ^ 2 + 1 / (4 * t) := by
        dsimp [Sp]; apply max_le
        · linarith
        · positivity
      linarith [show 0 ≤ (c2 / 2) * Real.sqrt (I.card : ℝ) by positivity]
    · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have hlt : S ω < (c2 / 2) * Real.sqrt (I.card : ℝ) := lt_of_not_ge hω
      have hle : Sp ω ≤ (c2 / 2) * Real.sqrt (I.card : ℝ) := max_le hlt.le (by positivity)
      have hnn : 0 ≤ t * (S ω) ^ 2 := by positivity
      linarith
  have hI2 := integral_mono hSp_int
    (((integrable_const ((c2 / 2) * Real.sqrt (I.card : ℝ))).add (hS2_int.const_mul t)).add
      (hind_int.const_mul (1 / (4 * t)))) hpt2
  have hrhs2 : ∫ ω, ((c2 / 2) * Real.sqrt (I.card : ℝ) + t * (S ω) ^ 2 +
      (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P =
      (c2 / 2) * Real.sqrt (I.card : ℝ) + t * ∫ ω, (S ω) ^ 2 ∂P + (1 / (4 * t)) * (P E).toReal := by
    have ha := integral_add (μ := P)
      ((integrable_const ((c2 / 2) * Real.sqrt (I.card : ℝ))).add (hS2_int.const_mul t))
      (hind_int.const_mul (1 / (4 * t)))
    have hb := integral_add (μ := P)
      (integrable_const ((c2 / 2) * Real.sqrt (I.card : ℝ))) (hS2_int.const_mul t)
    calc ∫ ω, ((c2 / 2) * Real.sqrt (I.card : ℝ) + t * (S ω) ^ 2 +
            (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P
        = (∫ ω, ((c2 / 2) * Real.sqrt (I.card : ℝ) + t * (S ω) ^ 2) ∂P) +
            ∫ ω, (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω ∂P := ha
      _ = ((∫ _ω, (c2 / 2) * Real.sqrt (I.card : ℝ) ∂P) + t * ∫ ω, (S ω) ^ 2 ∂P) +
            (1 / (4 * t)) * ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P := by
              rw [hb]
              have hc1 : ∫ ω, t * (S ω) ^ 2 ∂P = t * ∫ ω, (S ω) ^ 2 ∂P := integral_const_mul t _
              have hc2 : ∫ ω, (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω ∂P =
                  (1 / (4 * t)) * ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P :=
                integral_const_mul (1 / (4 * t)) _
              rw [hc1, hc2]
      _ = (c2 / 2) * Real.sqrt (I.card : ℝ) + t * ∫ ω, (S ω) ^ 2 ∂P +
            (1 / (4 * t)) * (P E).toReal := by
              rw [integral_const, integral_indicator_const _ hE_m, smul_eq_mul, smul_eq_mul, mul_one]
              rw [show P.real Set.univ = 1 by simp [Measure.real]]
              rw [show P.real E = (P E).toReal from rfl, one_mul]
  have hI2' : c2 * Real.sqrt (I.card : ℝ) ≤
      ∫ ω, ((c2 / 2) * Real.sqrt (I.card : ℝ) + t * (S ω) ^ 2 +
        (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P := hESp_lo.trans hI2
  rw [hrhs2, hE2] at hI2'
  have hterm1 : t * ((I.card : ℝ) * σ2) = (c2 / 4) * Real.sqrt (I.card : ℝ) := by
    dsimp [t]; have hsq := Real.sq_sqrt hn_pos.le
    field_simp [hσ2.ne', hsn_pos.ne']; nlinarith [hsq]
  have hterm2 : 1 / (4 * t) = σ2 * Real.sqrt (I.card : ℝ) / c2 := by
    dsimp [t]; field_simp [hc2_pos.ne', hσ2.ne', hsn_pos.ne']
  rw [hterm1, hterm2] at hI2'
  have hp_lo : c2 ^ 2 / (4 * σ2) ≤ (P E).toReal := by
    have h1 : (c2 / 4) * Real.sqrt (I.card : ℝ) ≤ σ2 * Real.sqrt (I.card : ℝ) / c2 * (P E).toReal := by
      linarith
    have h2 : c2 / 4 ≤ (σ2 / c2) * (P E).toReal := by
      have : σ2 * Real.sqrt (I.card : ℝ) / c2 * (P E).toReal =
          ((σ2 / c2) * (P E).toReal) * Real.sqrt (I.card : ℝ) := by ring
      rw [this] at h1; exact le_of_mul_le_mul_right h1 hsn_pos
    rw [div_le_iff₀ (by positivity)]
    have hmul : 4 * c2 * (c2 / 4) ≤ 4 * c2 * ((σ2 / c2) * (P E).toReal) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hlhs : 4 * c2 * (c2 / 4) = c2 ^ 2 := by ring
    have hrhs' : 4 * c2 * ((σ2 / c2) * (P E).toReal) = (P E).toReal * (4 * σ2) := by
      field_simp [hc2_pos.ne']
    rw [hlhs, hrhs'] at hmul
    exact hmul
  have hp0_eq : p0 = c2 ^ 2 / (4 * σ2) := by
    dsimp [p0, c2]
    have hsq1 : Real.sqrt σ2 ^ 2 = σ2 := Real.sq_sqrt hσ2.le
    have hsq2 : Real.sqrt (2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
    rw [div_pow, mul_pow, mul_pow, hsq1, hsq2]
    field_simp [hσ2.ne', hκ_pos.ne']; ring
  calc ENNReal.ofReal p0 ≤ ENNReal.ofReal (P E).toReal := ENNReal.ofReal_le_ofReal (hp0_eq ▸ hp_lo)
    _ = P E := ENNReal.ofReal_toReal (measure_ne_top _ _)

/-! ### 5. Main Theorem: Fixed-power fractional posteriors never select across classes -/

set_option maxHeartbeats 800000 in
/-- General fixed-power non-selection theorem (Jin 2026, arXiv:2610.11615v1, Supp. App. S.7, p. S13).

For any finite outcome space `Y`, full-support true law `P*`, compact convex parameter space
`Θ ⊆ ℝ^d` with nonempty interior, positive Lipschitz subjective distributions `Q_θ`, bounded
positive prior density `μ₀`, two distinct KL-minimizing classes `Q θ₁ ≠ Q θ₂`, and Jin's
renormalizability condition (Assumption S.1(iv)) on a measurable neighborhood `U₁ ⊆ Θ` of class 1:

For i.i.d. draws `Ys : ℕ → Ω → Y` from `P*` and **every** fixed fractional power `α > 0`,
almost surely for every `ε > 0`, `μ_t^α(U₁) < ε` infinitely often.
In particular, `μ_t^α(U₁)` does **not** tend to `1` almost surely. -/
theorem fixed_power_no_selection_ae
    {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    -- True law P* with full support (Assumption 1(i), p. 6)
    (pStar : Y → ℝ) (hpStar_pos : ∀ y, 0 < pStar y) (hpStar_sum : ∑ y, pStar y = 1)
    -- Parameter space Θ compact, convex, nonempty interior (Assumption 1(ii), p. 6)
    (Θ : Set (Fin d → ℝ)) (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (θ_int : Fin d → ℝ) (r_int : ℝ) (hr_int : 0 < r_int)
    (hΘ_int : Metric.closedBall θ_int r_int ⊆ Θ)
    -- Subjective distributions Q_θ positive and Lipschitz on Θ (Assumptions 1(i) & S.1(iii))
    (Q : (Fin d → ℝ) → Y → ℝ) (hQ_pos : ∀ θ ∈ Θ, ∀ y, 0 < Q θ y)
    (L : ℝ) (hL : 0 < L)
    (hQ_lip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y, |Q θ₁ y - Q θ₂ y| ≤ L * ‖θ₁ - θ₂‖)
    -- Bounded strictly positive prior density (Assumption 1(iii), p. 7)
    (μ₀ : (Fin d → ℝ) → ℝ) (hμ_meas : Measurable μ₀)
    (cμ Cμ : ℝ) (hcμ : 0 < cμ) (hμ_bd : ∀ θ ∈ Θ, cμ ≤ μ₀ θ ∧ μ₀ θ ≤ Cμ)
    -- Two distinct KL-minimizing classes (Assumption S.1(i), p. S12)
    (θ₁ θ₂ : Fin d → ℝ) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ)
    (hQ_ne : Q θ₁ ≠ Q θ₂)
    (hkl_eq : ∑ y, pStar y * Real.log (Q θ₂ y / Q θ₁ y) = 0)
    -- Renormalizability on measurable neighborhood U₁ ⊆ Θ of class 1 (Assumption S.1(iv), p. S12)
    (U₁ : Set (Fin d → ℝ)) (hU_meas : MeasurableSet U₁) (hU_sub : U₁ ⊆ Θ)
    (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hrenorm : ∀ θ ∈ U₁,
      C₁ * ∑ y, pStar y * (Real.log (Q θ₁ y / Q θ y)) ^ 2 ≤
        ∑ y, pStar y * Real.log (Q θ₁ y / Q θ y))
    -- i.i.d. data drawn from P*
    (Ys : ℕ → Ω → Y) (hindep : iIndepFun Ys P)
    (hY_meas : ∀ n, Measurable (Ys n))
    (hY_dist : ∀ n y, P {ω | Ys n ω = y} = ENNReal.ofReal (pStar y))
    -- Fixed fractional power α > 0
    (α : ℝ) (hα : 0 < α) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ t : ℕ in atTop, fracPost Θ Q μ₀ α (fun s : Fin t => Ys s ω) U₁ < ε := by
  have hΘ_meas : MeasurableSet Θ := hΘ_comp.isClosed.measurableSet
  -- Uniform lower bound q_min > 0 on Q θ y over Θ × Y
  have hqmin_ex : ∃ qmin : ℝ, 0 < qmin ∧ ∀ θ ∈ Θ, ∀ y, qmin ≤ Q θ y := by
    have hcont : ∀ y, ContinuousOn (fun θ => Q θ y) Θ := fun y =>
      (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun a ha b hb => by
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL.le]
        exact hQ_lip a ha b hb y).continuousOn
    have hne : Θ.Nonempty := ⟨θ₁, hθ₁⟩
    have hmin_y : ∀ y, ∃ qy : ℝ, 0 < qy ∧ ∀ θ ∈ Θ, qy ≤ Q θ y := fun y => by
      rcases hΘ_comp.exists_isMinOn hne (hcont y) with ⟨θy, hθy, hmin⟩
      exact ⟨Q θy y, hQ_pos θy hθy y, fun θ hθ => hmin hθ⟩
    choose qy hqy_pos hqy_le using hmin_y
    refine ⟨Finset.univ.inf' Finset.univ_nonempty qy, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff _).mpr fun y _ => hqy_pos y
    · exact fun θ hθ y => (Finset.inf'_le qy (Finset.mem_univ y)).trans (hqy_le y θ hθ)
  rcases hqmin_ex with ⟨qmin, hqmin_pos, hqmin_le⟩
  -- Minimum objective probability p_min > 0
  let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty pStar
  have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff _).mpr fun y _ => hpStar_pos y
  have hpmin_le : ∀ y, pmin ≤ pStar y := fun y => Finset.inf'_le pStar (Finset.mem_univ y)
  -- Finite Lebesgue volume of compact Θ
  have hvol_lt_top : volume Θ < ⊤ := hΘ_comp.measure_lt_top
  have hvol_nn : 0 ≤ (volume Θ).toReal := ENNReal.toReal_nonneg
  -- Diameter bound D > 0 for Θ
  have hD_ex : ∃ D : ℝ, 0 < D ∧ ∀ θ ∈ Θ, ‖θ - θ₂‖ ≤ D := by
    rcases hΘ_comp.isBounded.subset_closedBall θ₂ with ⟨R, hR⟩
    refine ⟨max R 1, by positivity, fun θ hθ => ?_⟩
    have h := hR hθ
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    exact h.trans (le_max_left R 1)
  rcases hD_ex with ⟨D, hD_pos, hD_le⟩
  -- Constants for steps (a) and (b)
  let c1 : ℝ := 4 * (Fintype.card Y : ℝ) ^ 2 / (C₁ * pmin)
  let Cup : ℝ := Cμ * (volume Θ).toReal
  let c0 : ℝ := min 1 (1 / D)
  have hc0_pos : 0 < c0 := lt_min zero_lt_one (by positivity)
  let c2 : ℝ := (2 * c0 * r_int) ^ d
  have hc2_pos : 0 < c2 := by positivity
  let c3 : ℝ := L * (1 + r_int / D) / qmin
  let c4 : ℝ := Real.exp (-α * c3) * cμ * c2
  have hc4_pos : 0 < c4 := by dsimp [c4]; positivity
  -- Step (a): Uniform empirical frequency bound |N_y(t) - t * P*(y)| ≤ 4 * √(t * log t)
  have hbal_ae : ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop, ∀ y : Y,
      |empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y| ≤
        4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := by
    have hy : ∀ y : Y, ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
        |empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y| ≤
          4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := by
      intro y
      let Z : ℕ → Ω → ℝ := fun n ω => (if Ys n ω = y then (1 : ℝ) else 0) - pStar y
      have hZ_ind : iIndepFun Z P :=
        hindep.comp (fun _ z => (if z = y then (1 : ℝ) else 0) - pStar y)
          (fun _ => measurable_of_countable _)
      have hZ_m : ∀ n, Measurable (Z n) := fun n =>
        (measurable_of_countable (fun z : Y => (if z = y then (1 : ℝ) else 0) - pStar y)).comp (hY_meas n)
      have hZ_bd : ∀ n ω, |Z n ω| ≤ 1 := fun n ω => by
        dsimp [Z]
        have hp_le1 : pStar y ≤ 1 := by
          calc pStar y ≤ ∑ y' : Y, pStar y' :=
                Finset.single_le_sum (fun y' _ => (hpStar_pos y').le) (Finset.mem_univ y)
            _ = 1 := hpStar_sum
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hpStar_pos y]
      have hZ_mean : ∀ n, ∫ ω, Z n ω ∂P = 0 := fun n => by
        dsimp [Z]
        have hset : MeasurableSet {ω | Ys n ω = y} := (hY_meas n) (measurableSet_singleton y)
        have hi : (fun ω => if Ys n ω = y then (1 : ℝ) else 0) =
            Set.indicator {ω | Ys n ω = y} (fun _ => (1 : ℝ)) := by
          ext ω; by_cases h : Ys n ω = y <;> simp [h]
        have hint : Integrable (fun ω => if Ys n ω = y then (1 : ℝ) else 0) P :=
          Integrable.of_bound
            ((measurable_of_countable (fun z : Y => if z = y then (1 : ℝ) else 0)).comp
              (hY_meas n)).aestronglyMeasurable 1
            (Eventually.of_forall fun ω => by split_ifs <;> norm_num)
        rw [integral_sub hint (integrable_const _), hi, integral_indicator_const _ hset,
            smul_eq_mul, mul_one, integral_const, smul_eq_mul]
        simp [Measure.real, hY_dist n y, (hpStar_pos y).le]
      let A : ℕ → Set Ω := fun t =>
        {ω | 4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤ |∑ s ∈ Finset.range t, Z s ω|}
      have hsum_ne_top : ∑' t : ℕ, P (A t) ≠ ⊤ := by
        have htail : Summable (fun t : ℕ => 2 * (t : ℝ) ^ (-2 : ℝ)) :=
          summable_nat_rpow_neg_two.mul_left 2
        have hle_ev : ∀ᶠ t : ℕ in atTop, P (A t) ≤ ENNReal.ofReal (2 * (t : ℝ) ^ (-2 : ℝ)) := by
          filter_upwards [eventually_ge_atTop 16] with t ht
          have ht_pos : 0 < t := by omega
          have htR : (16 : ℝ) ≤ t := by exact_mod_cast ht
          have ht0 : (0 : ℝ) < t := by linarith
          have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith)
          have hu2 : 4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤ 2 * 1 * (t : ℝ) := by
            have hlog_le : Real.log (t : ℝ) ≤ (t : ℝ) / 4 := by
              have h1 := Real.log_le_sub_one_of_pos (show 0 < (t : ℝ) / 8 by positivity)
              have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
                have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
                rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num,
                    Real.log_mul (by norm_num) (by norm_num),
                    Real.log_mul (by norm_num) (by norm_num)]
                linarith
              rw [Real.log_div ht0.ne' (by norm_num)] at h1
              linarith
            have hsq : (4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) ^ 2 ≤ (2 * (t : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
            nlinarith [Real.sqrt_nonneg ((t : ℝ) * Real.log (t : ℝ))]
          have hb := chernoff_abs_B (B := 1) one_pos hZ_ind hZ_m hZ_bd hZ_mean ht_pos
            (u := 4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) (by positivity) hu2
          have hexp : Real.exp (-((4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) ^ 2) / (4 * 1 ^ 2 * (t : ℝ))) =
              (t : ℝ) ^ (-4 : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have : -(4 ^ 2 * ((t : ℝ) * Real.log (t : ℝ))) / (4 * 1 ^ 2 * (t : ℝ)) =
                -4 * Real.log (t : ℝ) := by field_simp [ht0.ne']
            rw [this, Real.rpow_def_of_pos ht0]; ring_nf
          rw [hexp] at hb
          refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
          have : (t : ℝ) ^ (-4 : ℝ) ≤ (t : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        rcases eventually_atTop.mp hle_ev with ⟨N, hN⟩
        have htop_tail : ∑' t : ℕ, (if t < N then (1 : ENNReal) else ENNReal.ofReal (2 * (t : ℝ) ^ (-2 : ℝ))) ≠ ⊤ := by
          have hfin : ∑' t : ℕ, (if t < N then (1 : ENNReal) else 0) ≠ ⊤ := by
            rw [tsum_eq_sum (s := Finset.range N) (fun t ht => by
              simp only [Finset.mem_range, not_lt] at ht; simp [not_lt.mpr ht])]
            exact ENNReal.sum_ne_top.mpr fun _ _ => by split_ifs <;> norm_num
          have hinf : ∑' t : ℕ, ENNReal.ofReal (2 * (t : ℝ) ^ (-2 : ℝ)) ≠ ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) htail]
            exact ENNReal.ofReal_ne_top
          have hsplit : ∑' t : ℕ, (if t < N then (1 : ENNReal) else ENNReal.ofReal (2 * (t : ℝ) ^ (-2 : ℝ))) ≤
              (∑' t : ℕ, (if t < N then (1 : ENNReal) else 0)) +
              ∑' t : ℕ, ENNReal.ofReal (2 * (t : ℝ) ^ (-2 : ℝ)) := by
            rw [← tsum_add]
            refine tsum_le_tsum fun t => ?_
            split_ifs <;> simp
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, hinf⟩) hsplit
        refine ne_top_of_le_ne_top htop_tail (tsum_le_tsum fun t => ?_)
        by_cases h : t < N
        · simp only [h, ↓reduceIte]; exact prob_le_one
        · simp only [h, ↓reduceIte]; exact hN t (Nat.le_of_not_lt h)
      have hbc : P (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
      have hnot : ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by rw [ae_iff]; simpa using hbc
      filter_upwards [hnot] with ω hω
      have hnot_inf : ¬ ∀ N : ℕ, ∃ t ≥ N, ω ∈ A t := by
        intro hall; apply hω; rw [limsup_eq_iInf_iSup_of_nat]
        exact Set.mem_iInter.mpr fun N => by
          rcases hall N with ⟨t, ht, hmem⟩
          exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hmem⟩⟩
      push Not at hnot_inf
      rcases hnot_inf with ⟨N, hN⟩
      filter_upwards [eventually_ge_atTop N] with t ht
      have hlt : |∑ s ∈ Finset.range t, Z s ω| < 4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := by
        have := hN t ht; change ¬ (4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤ _) at this
        exact lt_of_not_ge this
      have hsum_eq : ∑ s ∈ Finset.range t, Z s ω =
          empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y := by
        dsimp [Z]; rw [Finset.sum_sub_distrib, ← empCount_eq_sum_range, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      rw [hsum_eq] at hlt; exact hlt.le
    filter_upwards [ae_all_iff.mpr hy] with ω hω
    exact eventually_all.mpr hω
  -- Step (d): Between-class walk W_t = ∑ log(Q θ₂(Y_s) / Q θ₁(Y_s))
  let g : Y → ℝ := fun y => Real.log (Q θ₂ y / Q θ₁ y)
  let X : ℕ → Ω → ℝ := fun n ω => g (Ys n ω)
  have hX_ind : iIndepFun X P := hindep.comp (fun _ y => g y) (fun _ => measurable_of_countable _)
  have hX_m : ∀ n, Measurable (X n) := fun n =>
    (measurable_of_countable g).comp (hY_meas n)
  let B : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty (fun y => |g y|))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hX_bd : ∀ n ω, |X n ω| ≤ B := fun n ω =>
    (Finset.le_sup' (fun y => |g y|) (Finset.mem_univ (Ys n ω))).trans (le_max_right _ _)
  have hint_sum_aux : ∀ (s : Finset Y) (f : Y → Ω → ℝ),
      (∀ i ∈ s, Integrable (f i) P) →
      Integrable (fun ω => ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with ⟨ih_int, ih_eq⟩
      have h1 : (fun ω => ∑ i ∈ insert a t, f i ω) = fun ω => f a ω + ∑ i ∈ t, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [h1]
      exact ⟨(hf a (Finset.mem_insert_self a t)).add ih_int, by
        rw [integral_add (hf a (Finset.mem_insert_self a t)) ih_int, Finset.sum_insert ha, ih_eq]⟩
  have hX_mean : ∀ n, ∫ ω, X n ω ∂P = 0 := fun n => by
    have hsum_eq : (fun ω => X n ω) =
        fun ω => ∑ y : Y, Set.indicator {ω' | Ys n ω' = y} (fun _ => g y) ω := by
      ext ω; simp only [X, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single (Ys n ω)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_int : ∀ y : Y, Integrable (fun ω => Set.indicator {ω' | Ys n ω' = y} (fun _ => g y) ω) P :=
      fun y => (integrable_const (g y)).indicator ((hY_meas n) (measurableSet_singleton y))
    have heq_int := (hint_sum_aux Finset.univ (fun y ω => Set.indicator {ω' | Ys n ω' = y} (fun _ => g y) ω)
      fun y _ => hsum_int y).2
    rw [hsum_eq]
    calc ∫ ω, ∑ y : Y, Set.indicator {ω' | Ys n ω' = y} (fun _ => g y) ω ∂P
        = ∑ y : Y, ∫ ω, Set.indicator {ω' | Ys n ω' = y} (fun _ => g y) ω ∂P := heq_int
      _ = ∑ y : Y, pStar y * g y := Finset.sum_congr rfl fun y _ => by
            have hset : MeasurableSet {ω' | Ys n ω' = y} := (hY_meas n) (measurableSet_singleton y)
            rw [integral_indicator_const (g y) hset, smul_eq_mul]
            simp [Measure.real, hY_dist n y, (hpStar_pos y).le]
      _ = 0 := hkl_eq
  let σ2 : ℝ := ∑ y : Y, pStar y * (g y) ^ 2
  have hσ2_pos : 0 < σ2 := by
    have hne : ∃ y : Y, Q θ₁ y ≠ Q θ₂ y := by
      by_contra h; push Not at h; exact hQ_ne (funext h)
    rcases hne with ⟨y0, hy0⟩
    have hg0 : g y0 ≠ 0 := by
      dsimp [g]
      have hdiv_ne1 : Q θ₂ y0 / Q θ₁ y0 ≠ 1 := by
        intro heq; apply hy0
        have := (div_eq_one_iff_eq (hQ_pos θ₁ hθ₁ y0).ne').mp heq
        exact this.symm
      exact Real.log_ne_zero_of_pos_of_ne_one
        (div_pos (hQ_pos θ₂ hθ₂ y0) (hQ_pos θ₁ hθ₁ y0)) hdiv_ne1
    have hterm : 0 < pStar y0 * (g y0) ^ 2 := mul_pos (hpStar_pos y0) (sq_pos_of_ne_zero hg0)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun y _ => mul_nonneg (hpStar_pos y).le (sq_nonneg _)) (Finset.mem_univ y0))
  have hX_var : ∀ n, ∫ ω, (X n ω) ^ 2 ∂P = σ2 := fun n => by
    have hsum_eq : (fun ω => (X n ω) ^ 2) =
        fun ω => ∑ y : Y, Set.indicator {ω' | Ys n ω' = y} (fun _ => (g y) ^ 2) ω := by
      ext ω; simp only [X, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single (Ys n ω)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_int : ∀ y : Y, Integrable (fun ω => Set.indicator {ω' | Ys n ω' = y} (fun _ => (g y) ^ 2) ω) P :=
      fun y => (integrable_const ((g y) ^ 2)).indicator ((hY_meas n) (measurableSet_singleton y))
    have heq_int := (hint_sum_aux Finset.univ (fun y ω => Set.indicator {ω' | Ys n ω' = y} (fun _ => (g y) ^ 2) ω)
      fun y _ => hsum_int y).2
    rw [hsum_eq]
    calc ∫ ω, ∑ y : Y, Set.indicator {ω' | Ys n ω' = y} (fun _ => (g y) ^ 2) ω ∂P
        = ∑ y : Y, ∫ ω, Set.indicator {ω' | Ys n ω' = y} (fun _ => (g y) ^ 2) ω ∂P := heq_int
      _ = σ2 := Finset.sum_congr rfl fun y _ => by
            have hset : MeasurableSet {ω' | Ys n ω' = y} := (hY_meas n) (measurableSet_singleton y)
            rw [integral_indicator_const ((g y) ^ 2) hset, smul_eq_mul]
            simp [Measure.real, hY_dist n y, (hpStar_pos y).le]
  -- Super-exponential blocks t_k = 2^(4^k), so (t_k)^4 = t_{k+1}
  let tk : ℕ → ℕ := fun k => 2 ^ (4 ^ k)
  let Ik : ℕ → Finset ℕ := fun k => Finset.Ico (tk k) (tk (k + 1))
  let Bk : ℕ → Ω → ℝ := fun k ω => ∑ s ∈ Ik k, X s ω
  have htk_pos : ∀ k, 0 < tk k := fun k => by dsimp [tk]; positivity
  have htk_mono : StrictMono tk := fun a b hab =>
    Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hab)
  have hIk_ne : ∀ k, (Ik k).Nonempty := fun k => Finset.nonempty_Ico.mpr (htk_mono (Nat.lt_succ_self k))
  have hIk_card : ∀ k, (Ik k).card = tk (k + 1) - tk k := fun k => Nat.card_Ico _ _
  have hIk_disj : Pairwise (fun a b => Disjoint (Ik a) (Ik b)) := by
    intro a b hab; rw [Finset.disjoint_left]; intro x hxa hxb
    simp only [Ik, Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with h | h
    · have : tk (a + 1) ≤ tk b := htk_mono.monotone (Nat.succ_le_of_lt h); omega
    · have : tk (b + 1) ≤ tk a := htk_mono.monotone (Nat.succ_le_of_lt h); omega
  let κ : ℝ := 3 * σ2 ^ 2 + B ^ 4
  let cw : ℝ := σ2 * Real.sqrt σ2 / (4 * Real.sqrt (2 * κ))
  let p0 : ℝ := σ2 ^ 2 / (128 * κ)
  have hcw_pos : 0 < cw := by dsimp [cw, κ]; positivity
  have hp0_pos : 0 < p0 := by dsimp [p0, κ]; positivity
  let Ep : ℕ → Set Ω := fun k => {ω | (cw / 2) * Real.sqrt ((Ik k).card : ℝ) ≤ Bk k ω}
  have hEp_m : ∀ k, MeasurableSet (Ep k) := fun k =>
    (Finset.measurable_sum _ fun s _ => hX_m s) measurableSet_Ici
  have hEp_ind : iIndepSet Ep P := by
    have hprod_pre : ∀ (s : Finset ℕ) (C : ℕ → Set ℝ), (∀ k ∈ s, MeasurableSet (C k)) →
        P (⋂ k ∈ s, (Bk k) ⁻¹' C k) = ∏ k ∈ s, P ((Bk k) ⁻¹' C k) := by
      intro s C hCm
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.set_biInter_insert, Finset.prod_insert ha,
            ← ih (fun k hk => hCm k (Finset.mem_insert_of_mem hk))]
        let U : Finset ℕ := t.biUnion Ik
        have hdisj : Disjoint (Ik a) U := by
          rw [Finset.disjoint_left]; intro x hxa hxt
          rcases Finset.mem_biUnion.mp hxt with ⟨b, hbt, hxb⟩
          have hne : a ≠ b := fun h => ha (h ▸ hbt)
          exact Finset.disjoint_left.mp (hIk_disj hne) hxa hxb
        have hind_raw := hX_ind.indepFun_finset (Ik a) U hdisj hX_m
        let φ : (Ik a → ℝ) → ℝ := fun v => ∑ s : Ik a, v s
        let Sset : Set (U → ℝ) := {v | ∀ k : t,
          (∑ s ∈ (Ik k.1).attach, v ⟨s.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, s.2⟩⟩) ∈ C k.1}
        have hφ_m : Measurable φ :=
          Finset.measurable_sum _ fun s _ => @measurable_pi_apply (Ik a) (fun _ => ℝ) _ s
        have hSset_m : MeasurableSet Sset := by
          have heq : Sset = ⋂ k : t, (fun v : U → ℝ => ∑ s ∈ (Ik k.1).attach,
              v ⟨s.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, s.2⟩⟩) ⁻¹' C k.1 := by ext v; simp [Sset]
          rw [heq]; refine MeasurableSet.iInter fun k => ?_
          exact (Finset.measurable_sum _ fun s _ =>
            @measurable_pi_apply U (fun _ => ℝ) _ ⟨s.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, s.2⟩⟩)
            (hCm k.1 (Finset.mem_insert_of_mem k.2))
        have hpre1 : (Bk a) ⁻¹' C a = (fun ω (s : Ik a) => X s ω) ⁻¹' (φ ⁻¹' C a) := by
          ext ω; simp only [Set.mem_preimage, φ, Bk, Finset.univ_eq_attach]
          rw [Finset.sum_attach (Ik a) (fun s => X s ω)]
        have hpre2 : (⋂ k ∈ t, (Bk k) ⁻¹' C k) = (fun ω (s : U) => X s ω) ⁻¹' Sset := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Sset]
          constructor
          · intro h k; convert h k.1 k.2 using 1; dsimp [Bk]; exact Finset.sum_attach (Ik k.1) (fun s => X s ω)
          · intro h k hk; convert h ⟨k, hk⟩ using 1; dsimp [Bk]; exact (Finset.sum_attach (Ik k) (fun s => X s ω)).symm
        rw [hpre1, hpre2]
        exact hind_raw.measure_inter_preimage_eq_mul (φ ⁻¹' C a) Sset
          (hφ_m (hCm a (Finset.mem_insert_self a t))) hSset_m
    rw [iIndepSet_iff]
    intro s f hf
    have hex : ∀ k : ℕ, k ∈ s → ∃ C : Set ℝ, MeasurableSet C ∧ f k = (Bk k) ⁻¹' C := by
      intro k hk
      have hgen : ∀ A : Set Ω, MeasurableSet[MeasurableSpace.generateFrom {Ep k}] A →
          ∃ C : Set ℝ, MeasurableSet C ∧ A = (Bk k) ⁻¹' C := by
        intro A hA
        induction hA with
        | basic A' hA' => exact ⟨Set.Ici _, measurableSet_Ici, hA'⟩
        | empty => exact ⟨∅, MeasurableSet.empty, rfl⟩
        | compl A' _ ih => rcases ih with ⟨C, hCm, hAC⟩; exact ⟨Cᶜ, hCm.compl, by rw [hAC]; rfl⟩
        | iUnion g _ ih =>
          choose C hCm hgC using ih
          exact ⟨⋃ n, C n, MeasurableSet.iUnion hCm, by ext ω; simp [hgC]⟩
      exact hgen (f k) (hf k hk)
    classical
    let C : ℕ → Set ℝ := fun k => if hk : k ∈ s then (hex k hk).choose else Set.univ
    have hCm : ∀ k ∈ s, MeasurableSet (C k) := fun k hk => by
      dsimp [C]; simp only [hk, ↓reduceDIte]; exact (hex k hk).choose_spec.1
    have hfeq : ∀ k ∈ s, f k = (Bk k) ⁻¹' C k := fun k hk => by
      dsimp [C]; simp only [hk, ↓reduceDIte]; exact (hex k hk).choose_spec.2
    rw [Set.iInter₂_congr hfeq, Finset.prod_congr rfl fun k hk => by rw [hfeq k hk]]
    exact hprod_pre s C hCm
  have hEp_inf : ∑' k : ℕ, P (Ep k) = ⊤ := by
    have hle : ∑' _k : ℕ, ENNReal.ofReal p0 ≤ ∑' k : ℕ, P (Ep k) :=
      tsum_le_tsum fun k => block_one_sided_lower hB_pos hσ2_pos hX_ind hX_m hX_bd hX_mean hX_var (hIk_ne k)
    have htop : ∑' _k : ℕ, ENNReal.ofReal p0 = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hp0_pos).ne'
    exact top_unique (htop ▸ hle)
  have hae_Ep : ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, ω ∈ Ep k := by
    have h1 : P (limsup Ep atTop) = 1 := measure_limsup_eq_one hEp_m hEp_ind hEp_inf
    have hlm : MeasurableSet (limsup Ep atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k =>
        MeasurableSet.iUnion fun _ => hEp_m k
    rw [ae_iff]
    have hcompl : {ω | ¬ ∃ᶠ k : ℕ in atTop, ω ∈ Ep k} = (limsup Ep atTop)ᶜ := by
      ext ω; simp [limsup_eq_iInf_iSup_of_nat, Filter.frequently_atTop]
    rw [hcompl, measure_compl hlm (measure_ne_top _ _), h1, measure_univ, tsub_self]
  -- Chernoff upper bound on |W_{t_k}| ≤ B * t_k^(3/4) eventually a.s.
  let Ak : ℕ → Set Ω := fun k => {ω | B * (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ |∑ s ∈ Finset.range (tk k), X s ω|}
  have hAk_ne_top : ∑' k : ℕ, P (Ak k) ≠ ⊤ := by
    have hle : ∑' k : ℕ, P (Ak k) ≤
        ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4)) := by
      refine tsum_le_tsum fun k => ?_
      have ht_pos : 0 < tk k := htk_pos k
      have htR : (1 : ℝ) ≤ tk k := by exact_mod_cast ht_pos
      have ht0 : (0 : ℝ) < tk k := by linarith
      have hu2 : B * (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * B * (tk k : ℝ) := by
        have : (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ tk k := by
          calc (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (tk k : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le htR (by norm_num)
            _ = tk k := Real.rpow_one _
        nlinarith
      have hb := chernoff_abs_B hB_pos hX_ind hX_m hX_bd hX_mean ht_pos
        (u := B * (tk k : ℝ) ^ (3 / 4 : ℝ)) (by positivity) hu2
      have heq : -((B * (tk k : ℝ) ^ (3 / 4 : ℝ)) ^ 2) / (4 * B ^ 2 * (tk k : ℝ)) =
          -((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4 := by
        rw [mul_pow, ← Real.rpow_natCast ((tk k : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul ht0.le]
        push_cast
        rw [show -(B ^ 2 * (tk k : ℝ) ^ ((3 / 4 : ℝ) * 2)) / (4 * B ^ 2 * (tk k : ℝ)) =
            -((tk k : ℝ) ^ ((3 / 4 : ℝ) * 2) / (tk k : ℝ)) / 4 by field_simp [hB_pos.ne']]
        rw [← Real.rpow_sub_one ht0.ne']; congr 3; ring
      rwa [heq] at hb
    have hgeom : Summable (fun k : ℕ => 2 * (Real.exp (-(1 / 4 : ℝ))) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left 2
    have htail : Summable (fun k : ℕ => 2 * Real.exp (-((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4)) := by
      refine Summable.of_norm_bounded_eventually_nat hgeom ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (k : ℝ) ≤ (tk k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (tk k : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (tk k : ℝ) from (Real.sqrt_eq_rpow _).symm]
        apply Real.le_sqrt_of_sq_le
        have h1 : ∀ n : ℕ, 2 ≤ n → n ^ 2 ≤ 4 ^ n := by
          intro n hn; induction n with
          | zero => omega
          | succ m ih =>
            by_cases hm : m ≤ 1
            · interval_cases m <;> norm_num at hn; omega
            · have hm2 : 2 ≤ m := by omega
              calc (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
                _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 (ih hm2)
                _ = 4 ^ (m + 1) := by ring
        exact_mod_cast le_trans (h1 k hk) (Nat.lt_two_pow_self.le)
      have hexp : Real.exp (-((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4) ≤ (Real.exp (-(1 / 4 : ℝ))) ^ k := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
      linarith
    exact ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) htail]
      exact ENNReal.ofReal_ne_top) hle
  have hae_Ak : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |∑ s ∈ Finset.range (tk k), X s ω| ≤ B * (tk k : ℝ) ^ (3 / 4 : ℝ) := by
    have hbc : P (limsup Ak atTop) = 0 := measure_limsup_atTop_eq_zero hAk_ne_top
    have hnot : ∀ᵐ ω ∂P, ω ∉ limsup Ak atTop := by rw [ae_iff]; simpa using hbc
    filter_upwards [hnot] with ω hω
    have hnot_inf : ¬ ∀ N : ℕ, ∃ k ≥ N, ω ∈ Ak k := by
      intro hall; apply hω; rw [limsup_eq_iInf_iSup_of_nat]
      exact Set.mem_iInter.mpr fun N => by
        rcases hall N with ⟨k, hk, hmem⟩
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hmem⟩⟩
    push Not at hnot_inf
    rcases hnot_inf with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (lt_of_not_ge (hN k hk)).le
  -- Combine steps (a), (b), (c), (d)
  filter_upwards [hbal_ae, hae_Ep, hae_Ak] with ω hbalω hEpω hAkω
  intro ε hε
  -- Deterministic growth of α * (cw/4) * √(t_{k+1}) - (d + α * c1) * log(t_{k+1})
  let M : ℝ := Real.log ((Cup + 1) / (ε * c4)) + 1
  have htk_ev : ∀ᶠ k : ℕ in atTop,
      (cw / 4) * Real.sqrt (tk (k + 1) : ℝ) ≤
        (cw / 2) * Real.sqrt ((Ik k).card : ℝ) - B * (tk k : ℝ) ^ (3 / 4 : ℝ) := by
    have hsmall_ev : ∀ᶠ k : ℕ in atTop,
        B * (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (cw / 8) * Real.sqrt (tk (k + 1) : ℝ) := by
      have hratio : Tendsto (fun k : ℕ => (tk k : ℝ) / Real.sqrt (tk (k + 1) : ℝ)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp htk_mono.tendsto_atTop)) ?_ ?_
        · exact Eventually.of_forall fun _ => by positivity
        · filter_upwards [eventually_ge_atTop 2] with k hk
          have hsq : (tk k : ℝ) ^ 2 ≤ Real.sqrt (tk (k + 1) : ℝ) := by
            apply Real.le_sqrt_of_sq_le
            have hnat : (tk k) ^ 4 ≤ tk (k + 1) := by
              dsimp [tk]; rw [← pow_mul]
              exact Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ])
            rw [show ((tk k : ℝ) ^ 2) ^ 2 = ((tk k ^ 4 : ℕ) : ℝ) by push_cast; ring]
            exact_mod_cast hnat
          have hpos : (0 : ℝ) < tk k := Nat.cast_pos.mpr (htk_pos k)
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (htk_pos (k + 1))))]
          dsimp only [Function.comp_apply]
          have : (tk k : ℝ)⁻¹ * Real.sqrt (tk (k + 1) : ℝ) ≥ (tk k : ℝ) := by
            rw [ge_iff_le, le_inv_mul_iff₀ hpos]; linarith
          linarith
      filter_upwards [(tendsto_order.mp hratio).2 (cw / (8 * B)) (by positivity)] with k hk
      have h1 : (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (tk k : ℝ) := by
        calc (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (tk k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast htk_pos k) (by norm_num)
          _ = tk k := Real.rpow_one _
      have h2 := (div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (htk_pos (k + 1))))).mp hk
      have h3 : B * (tk k : ℝ) ≤ (cw / 8) * Real.sqrt (tk (k + 1) : ℝ) := by
        calc B * (tk k : ℝ) ≤ B * (cw / (8 * B) * Real.sqrt (tk (k + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left h2.le hB_pos.le
          _ = (cw / 8) * Real.sqrt (tk (k + 1) : ℝ) := by field_simp [hB_pos.ne']
      nlinarith
    filter_upwards [eventually_ge_atTop 2, hsmall_ev] with k hk hsm
    have hcard_lo : (9 / 16 : ℝ) * (tk (k + 1) : ℝ) ≤ ((Ik k).card : ℝ) := by
      rw [hIk_card k]
      have hle : 4 * tk k ≤ tk (k + 1) := by
        dsimp [tk]
        have h4 : 16 ≤ 4 ^ k := by
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        calc 4 * 2 ^ (4 ^ k) = 2 ^ (4 ^ k + 2) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, add_comm]
          _ ≤ 2 ^ (4 ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
      have hcast : ((tk (k + 1) - tk k : ℕ) : ℝ) = (tk (k + 1) : ℝ) - (tk k : ℝ) :=
        Nat.cast_sub (htk_mono (Nat.lt_succ_self k)).le
      rw [hcast]
      have hleR : 4 * (tk k : ℝ) ≤ (tk (k + 1) : ℝ) := by exact_mod_cast hle
      linarith
    have hsq_lo : (3 / 4 : ℝ) * Real.sqrt (tk (k + 1) : ℝ) ≤ Real.sqrt ((Ik k).card : ℝ) := by
      rw [show (3 / 4 : ℝ) * Real.sqrt (tk (k + 1) : ℝ) = Real.sqrt ((9 / 16 : ℝ) * (tk (k + 1) : ℝ)) by
        rw [Real.sqrt_mul (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt hcard_lo
    nlinarith
  have hdom_ev : ∀ᶠ k : ℕ in atTop,
      α * ((cw / 4) * Real.sqrt (tk (k + 1) : ℝ)) -
        ((d : ℝ) + α * c1) * Real.log (tk (k + 1) : ℝ) ≥ M := by
    have hlog_div : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine Filter.Tendsto.congr' ?_ h
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.sqrt_eq_rpow]
    have hmain : Tendsto (fun x : ℝ =>
        α * ((cw / 4) * Real.sqrt x) - ((d : ℝ) + α * c1) * Real.log x) atTop atTop := by
      have hc : 0 < α * (cw / 4) := by positivity
      have heq : (fun x : ℝ => α * ((cw / 4) * Real.sqrt x) - ((d : ℝ) + α * c1) * Real.log x) =ᶠ[atTop]
          (fun x : ℝ => Real.sqrt x * (α * (cw / 4) - ((d : ℝ) + α * c1) * (Real.log x / Real.sqrt x))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp [hne]
      refine Filter.Tendsto.congr' heq.symm ?_
      refine Filter.Tendsto.atTop_mul_pos hc Real.tendsto_sqrt_atTop ?_
      simpa using (tendsto_const_nhds (x := α * (cw / 4))).sub (hlog_div.const_mul ((d : ℝ) + α * c1))
    have hsub : Tendsto (fun k : ℕ => (tk (k + 1) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (htk_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    exact (tendsto_atTop.mp (hmain.comp hsub)) M
  have hfreq := hEpω.and_eventually (hAkω.and (htk_ev.and (hdom_ev.and
    (Filter.Tendsto.eventually (htk_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)) hbalω))))
  rw [Filter.frequently_atTop] at hfreq ⊢
  intro N
  rcases hfreq N with ⟨k, hk, hmem, hak, hgr, hbig, hbal_t⟩
  let t : ℕ := tk (k + 1)
  have ht_pos : 0 < t := htk_pos (k + 1)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
  have ht0 : (0 : ℝ) < t := by linarith
  have hNt : N ≤ t := by
    have h1 : k + 1 ≤ 4 ^ (k + 1) := (Nat.lt_pow_self (a := 4) (n := k + 1) (by norm_num)).le
    have h2 : 4 ^ (k + 1) < t := Nat.lt_two_pow_self
    omega
  refine ⟨t, hNt, ?_⟩
  -- Factorizations of Z_t^α(U₁) and Z_t^α(Θ)
  have hfac_U : fracZ Q μ₀ α (fun s : Fin t => Ys s ω) U₁ =
      Real.exp (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
      fracZRel Q μ₀ (Q θ₁) α (fun s : Fin t => Ys s ω) U₁ := by
    unfold fracZ fracZRel
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun hU_meas fun θ hθ => ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2
    have hlog_sum : ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω)) =
        ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω)) - ∑ s : Fin t, Real.log (Q θ (Ys s ω)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ =>
        Real.log_div (hQ_pos θ₁ hθ₁ _).ne' (hQ_pos θ (hU_sub hθ) _).ne'
    rw [hlog_sum]; ring
  have hfac_Θ : fracZ Q μ₀ α (fun s : Fin t => Ys s ω) Θ =
      Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω))) *
      fracZRel Q μ₀ (Q θ₂) α (fun s : Fin t => Ys s ω) Θ := by
    unfold fracZ fracZRel
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun hΘ_meas fun θ hθ => ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2
    have hlog_sum : ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω)) =
        ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω)) - ∑ s : Fin t, Real.log (Q θ (Ys s ω)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ =>
        Real.log_div (hQ_pos θ₂ hθ₂ _).ne' (hQ_pos θ hθ _).ne'
    rw [hlog_sum]; ring
  -- Step (a) bound on Z_t^{(1), α}(U₁)
  have hZ1_le : fracZRel Q μ₀ (Q θ₁) α (fun s : Fin t => Ys s ω) U₁ ≤
      Cup * Real.exp (α * c1 * Real.log (t : ℝ)) := by
    unfold fracZRel
    have hpt : ∀ θ ∈ U₁,
        Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω))) * μ₀ θ ≤
        Real.exp (α * c1 * Real.log (t : ℝ)) * Cμ := by
      intro θ hθ
      have hsum_lo : -(c1 * Real.log (t : ℝ)) ≤
          ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω)) := by
        let fθ : Y → ℝ := fun y => Real.log (Q θ₁ y / Q θ y)
        let m : ℝ := ∑ y : Y, pStar y * (fθ y) ^ 2
        have hm_nn : 0 ≤ m := Finset.sum_nonneg fun y _ => mul_nonneg (hpStar_pos y).le (sq_nonneg _)
        have hf_bd : ∀ y, |fθ y| ≤ Real.sqrt (m / pmin) := fun y => by
          apply Real.le_sqrt_of_sq_le
          rw [sq_abs, le_div_iff₀ hpmin_pos]
          calc (fθ y) ^ 2 * pmin ≤ pStar y * (fθ y) ^ 2 := by
                have := mul_le_mul_of_nonneg_right (hpmin_le y) (sq_nonneg (fθ y)); linarith
            _ ≤ m := Finset.single_le_sum (fun y' _ => mul_nonneg (hpStar_pos y').le (sq_nonneg _))
                (Finset.mem_univ y)
        have hdecomp : ∑ s : Fin t, fθ (Ys s ω) =
            (t : ℝ) * (∑ y : Y, pStar y * fθ y) +
            ∑ y : Y, (empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y) * fθ y := by
          rw [sum_obs_eq_empCount (fun s : Fin t => Ys s ω) fθ, Finset.mul_sum,
              ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
        have hdev : -(4 * (Fintype.card Y : ℝ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) *
            Real.sqrt (m / pmin)) ≤
            ∑ y : Y, (empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y) * fθ y := by
          have habs : |∑ y : Y, (empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y) * fθ y| ≤
              4 * (Fintype.card Y : ℝ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) *
              Real.sqrt (m / pmin) := by
            calc |∑ y : Y, (empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y) * fθ y|
                ≤ ∑ y : Y, |empCount (fun s : Fin t => Ys s ω) y - (t : ℝ) * pStar y| * |fθ y| :=
                    (Finset.abs_sum_le_sum_abs _ _).trans_eq
                      (Finset.sum_congr rfl fun y _ => abs_mul _ _)
              _ ≤ ∑ _y : Y, (4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) * Real.sqrt (m / pmin) :=
                    Finset.sum_le_sum fun y _ => mul_le_mul (hbal_t y) (hf_bd y) (abs_nonneg _) (by positivity)
              _ = 4 * (Fintype.card Y : ℝ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) *
                    Real.sqrt (m / pmin) := by simp; ring
          exact (abs_le.mp habs).1
        have hren : (t : ℝ) * (C₁ * m) ≤ (t : ℝ) * (∑ y : Y, pStar y * fθ y) :=
          mul_le_mul_of_nonneg_left (hrenorm θ hθ) ht0.le
        have hcs : -(c1 * Real.log (t : ℝ)) ≤
            (t : ℝ) * (C₁ * m) - 4 * (Fintype.card Y : ℝ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) *
              Real.sqrt (m / pmin) := by
          let A : ℝ := (t : ℝ) * C₁
          let Bc : ℝ := 4 * (Fintype.card Y : ℝ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) / Real.sqrt pmin
          have hA : 0 < A := by positivity
          have hsq : 0 ≤ (Real.sqrt A * Real.sqrt m - Bc / (2 * Real.sqrt A)) ^ 2 := sq_nonneg _
          have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
          have hsM : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_nn
          have hsP : Real.sqrt pmin ^ 2 = pmin := Real.sq_sqrt hpmin_pos.le
          have hsL : Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ^ 2 = (t : ℝ) * Real.log (t : ℝ) :=
            Real.sq_sqrt (mul_nonneg ht0.le (Real.log_nonneg htR))
          have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
          have hquad : -(Bc ^ 2 / (4 * A)) ≤ A * m - Bc * Real.sqrt m := by
            have : (Real.sqrt A * Real.sqrt m - Bc / (2 * Real.sqrt A)) ^ 2 =
                A * m - Bc * Real.sqrt m + Bc ^ 2 / (4 * A) := by
              have hne : Real.sqrt A ≠ 0 := hsA_ne
              have he1 : (Real.sqrt A * Real.sqrt m - Bc / (2 * Real.sqrt A)) ^ 2 =
                  Real.sqrt A ^ 2 * Real.sqrt m ^ 2 -
                    2 * (Real.sqrt A * Real.sqrt m) * (Bc / (2 * Real.sqrt A)) +
                    Bc ^ 2 / (4 * Real.sqrt A ^ 2) := by ring
              rw [he1, hsA, hsM]
              field_simp [hne, hA.ne']
            linarith
          have hBc_eq : Bc * Real.sqrt m =
              4 * (Fintype.card Y : ℝ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) * Real.sqrt (m / pmin) := by
            dsimp [Bc]; rw [Real.sqrt_div hm_nn pmin]; ring
          have hval : Bc ^ 2 / (4 * A) = c1 * Real.log (t : ℝ) := by
            dsimp [Bc, A, c1]
            rw [div_pow, mul_pow, mul_pow, hsL, hsP]
            field_simp [ht0.ne', hC₁.ne', hpmin_pos.ne']
          rw [hBc_eq, hval] at hquad
          dsimp [A] at hquad; linarith
        linarith
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) ((hμ_bd θ (hU_sub hθ)).2)
        (by linarith [(hμ_bd θ (hU_sub hθ)).1]) (Real.exp_pos _).le
    have hint_const : IntegrableOn (fun _ : Fin d → ℝ => Real.exp (α * c1 * Real.log (t : ℝ)) * Cμ) Θ volume :=
      integrableOn_const hvol_lt_top.ne
    have hcont_f : ContinuousOn (fun θ => Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω)))) Θ := by
      refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
      have hsum_c : ∀ (S : Finset (Fin t)), ContinuousOn (fun θ => ∑ s ∈ S, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω))) Θ := by
        intro S; induction S using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          have hQ_c : ContinuousOn (fun θ => Q θ (Ys a ω)) Θ :=
            (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx y hy => by
              rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL.le]
              exact hQ_lip x hx y hy _).continuousOn
          have hlog_c : ContinuousOn (fun θ => Real.log (Q θ₁ (Ys a ω) / Q θ (Ys a ω))) Θ :=
            (continuousOn_const.div hQ_c (fun θ hθ => (hQ_pos θ hθ _).ne')).log
              (fun θ hθ => (div_pos (hQ_pos θ₁ hθ₁ _) (hQ_pos θ hθ _)).ne')
          have heq : (fun θ => ∑ s ∈ insert a s, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω))) =
              fun θ => Real.log (Q θ₁ (Ys a ω) / Q θ (Ys a ω)) + ∑ s ∈ s, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω)) := by
            ext θ; exact Finset.sum_insert ha
          rw [heq]; exact hlog_c.add ih
      exact hsum_c Finset.univ
    have hint_U : IntegrableOn (fun θ => Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω))) * μ₀ θ) U₁ volume := by
      refine Integrable.mono' (hint_const.mono_set hU_sub) ?_ ?_
      · exact ((hcont_f.mono hU_sub).aestronglyMeasurable hU_meas).mul (hμ_meas.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem hU_meas] with θ hθ
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [(hμ_bd θ (hU_sub hθ)).1]))]
        exact hpt θ hθ
    calc ∫ θ in U₁, Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω) / Q θ (Ys s ω))) * μ₀ θ
        ≤ ∫ _θ in U₁, (Real.exp (α * c1 * Real.log (t : ℝ)) * Cμ) :=
            setIntegral_mono_on hint_U (hint_const.mono_set hU_sub) hU_meas hpt
      _ = (volume U₁).toReal * (Real.exp (α * c1 * Real.log (t : ℝ)) * Cμ) := by
            rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ (volume Θ).toReal * (Real.exp (α * c1 * Real.log (t : ℝ)) * Cμ) :=
            mul_le_mul_of_nonneg_right
              (ENNReal.toReal_mono hvol_lt_top.ne (measure_mono hU_sub))
              (mul_nonneg (Real.exp_pos _).le (by
                have hθ1_bd := hμ_bd θ₁ hθ₁; linarith [hθ1_bd.1, hθ1_bd.2]))
      _ = Cup * Real.exp (α * c1 * Real.log (t : ℝ)) := by dsimp [Cup]; ring
  -- Step (b) bound on Z_t^{(2), α}(Θ)
  have hZ2_ge : c4 * Real.exp (-(d : ℝ) * Real.log (t : ℝ)) ≤
      fracZRel Q μ₀ (Q θ₂) α (fun s : Fin t => Ys s ω) Θ := by
    let st : ℝ := min 1 (1 / (D * (t : ℝ)))
    have hst_pos : 0 < st := lt_min zero_lt_one (by positivity)
    have hst_le1 : st ≤ 1 := min_le_left _ _
    have hst_lo : c0 / (t : ℝ) ≤ st := by
      dsimp [st, c0]
      refine le_min ?_ ?_
      · calc min 1 (1 / D) / (t : ℝ) ≤ 1 / (t : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) ht0.le
          _ ≤ 1 := by rw [div_le_one ht0]; exact htR
      · calc min 1 (1 / D) / (t : ℝ) ≤ (1 / D) / (t : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) ht0.le
          _ = 1 / (D * (t : ℝ)) := by ring
    let center : Fin d → ℝ := (1 - st) • θ₂ + st • θ_int
    let Kt : Set (Fin d → ℝ) := Metric.closedBall center (st * r_int)
    have hKt_sub : Kt ⊆ Θ := by
      intro θ hθ
      let x : Fin d → ℝ := θ_int + st⁻¹ • (θ - center)
      have hx_mem : x ∈ Metric.closedBall θ_int r_int := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hθ ⊢
        simp only [x, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hst_pos).le]
        have := mul_le_mul_of_nonneg_left hθ (inv_pos.mpr hst_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hst_pos.ne', one_mul] at this
      have hconv_eq : θ = (1 - st) • θ₂ + st • x := by
        ext i; simp only [x, center, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hst_pos.ne']; ring
      rw [hconv_eq]
      exact hΘ_conv hθ₂ (hΘ_int hx_mem) (by linarith) hst_pos.le (by ring)
    have hKt_vol : (volume Kt).toReal ≥ c2 * Real.exp (-(d : ℝ) * Real.log (t : ℝ)) := by
      have hball_vol : volume Kt = ENNReal.ofReal ((2 * (st * r_int)) ^ d) := by
        have hKt_eq : Kt = Set.pi Set.univ (fun i => Set.Icc (center i - st * r_int) (center i + st * r_int)) := by
          ext θ
          simp only [Kt, Metric.mem_closedBall, dist_eq_norm, Set.mem_pi, Set.mem_univ,
            Set.mem_Icc, true_implies]
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          constructor
          · intro h i
            have hi := h i; simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hi
            constructor <;> linarith
          · intro h i
            have hi := h i; simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]
            constructor <;> linarith
        rw [hKt_eq]
        have hprod_eq : ∏ i : Fin d, volume (Set.Icc (center i - st * r_int) (center i + st * r_int)) =
            ENNReal.ofReal ((2 * (st * r_int)) ^ d) := by
          calc ∏ i : Fin d, volume (Set.Icc (center i - st * r_int) (center i + st * r_int))
              = ∏ _i : Fin d, ENNReal.ofReal (2 * (st * r_int)) :=
                  Finset.prod_congr rfl fun i _ => by
                    rw [Real.volume_Icc]; congr 1; ring
            _ = (ENNReal.ofReal (2 * (st * r_int))) ^ d := by simp
            _ = ENNReal.ofReal ((2 * (st * r_int)) ^ d) := (ENNReal.ofReal_pow (by positivity) d).symm
        exact (MeasureTheory.volume_pi_pi (fun i : Fin d => Set.Icc (center i - st * r_int) (center i + st * r_int))).trans hprod_eq
      rw [hball_vol, ENNReal.toReal_ofReal (by positivity)]
      have hpow_lo : (2 * c0 * r_int / (t : ℝ)) ^ d ≤ (2 * (st * r_int)) ^ d :=
        pow_le_pow_left₀ (by positivity) (by
          have := mul_le_mul_of_nonneg_right hst_lo (show 0 ≤ 2 * r_int by positivity)
          linarith [show c0 / (t : ℝ) * (2 * r_int) = 2 * c0 * r_int / (t : ℝ) by ring]) d
      have hrew : (2 * c0 * r_int / (t : ℝ)) ^ d = c2 * Real.exp (-(d : ℝ) * Real.log (t : ℝ)) := by
        dsimp [c2]; rw [div_pow, div_eq_mul_inv]; congr 1
        rw [show -(d : ℝ) * Real.log (t : ℝ) = Real.log (t : ℝ) * (-(d : ℝ)) by ring,
            Real.exp_mul, Real.exp_log ht0, Real.rpow_neg ht0.le, Real.rpow_natCast]
      linarith
    have hpt_Kt : ∀ θ ∈ Kt,
        Real.exp (-α * c3) * cμ ≤
        Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))) * μ₀ θ := by
      intro θ hθ
      have hdist_θ : ‖θ - θ₂‖ ≤ (1 + r_int / D) / (t : ℝ) := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hθ
        have htri : ‖θ - θ₂‖ ≤ ‖θ - center‖ + ‖center - θ₂‖ := by
          rw [show θ - θ₂ = (θ - center) + (center - θ₂) by ring]; exact norm_add_le _ _
        have hc_dist : ‖center - θ₂‖ = st * ‖θ_int - θ₂‖ := by
          rw [show center - θ₂ = st • (θ_int - θ₂) by
            ext i; simp only [center, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
            norm_smul, Real.norm_of_nonneg hst_pos.le]
        have h1 : st * D ≤ 1 / (t : ℝ) := by
          have := mul_le_mul_of_nonneg_right (min_le_right 1 (1 / (D * (t : ℝ)))) hD_pos.le
          have heq : 1 / (D * (t : ℝ)) * D = 1 / (t : ℝ) := by field_simp [hD_pos.ne']
          linarith
        have h2 : st * r_int ≤ (r_int / D) / (t : ℝ) := by
          calc st * r_int = (st * D) * (r_int / D) := by field_simp [hD_pos.ne']
            _ ≤ (1 / (t : ℝ)) * (r_int / D) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (r_int / D) / (t : ℝ) := by ring
        have h3 : ‖θ_int - θ₂‖ ≤ D := hD_le θ_int (hΘ_int (Metric.mem_closedBall_self hr_int.le))
        have h4 : st * ‖θ_int - θ₂‖ ≤ st * D := mul_le_mul_of_nonneg_left h3 hst_pos.le
        calc ‖θ - θ₂‖ ≤ ‖θ - center‖ + ‖center - θ₂‖ := htri
          _ ≤ st * r_int + st * ‖θ_int - θ₂‖ := by rw [hc_dist]; linarith
          _ ≤ (r_int / D) / (t : ℝ) + 1 / (t : ℝ) := by linarith
          _ = (1 + r_int / D) / (t : ℝ) := by ring
      have hsum_hi : ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω)) ≤ c3 := by
        calc ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))
            ≤ ∑ _s : Fin t, c3 / (t : ℝ) := Finset.sum_le_sum fun s _ => by
                have h1 := (abs_le.mp (abs_log_div_le hqmin_pos
                  (hqmin_le θ₂ hθ₂ (Ys s ω)) (hqmin_le θ (hKt_sub hθ) (Ys s ω)))).2
                have h2 := hQ_lip θ₂ hθ₂ θ (hKt_sub hθ) (Ys s ω)
                rw [norm_sub_rev] at h2
                calc Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))
                    ≤ L * ‖θ - θ₂‖ / qmin := h1.trans (div_le_div_of_nonneg_right h2 hqmin_pos.le)
                  _ ≤ L * ((1 + r_int / D) / (t : ℝ)) / qmin :=
                        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_θ hL.le) hqmin_pos.le
                  _ = c3 / (t : ℝ) := by dsimp [c3]; ring
          _ = c3 := by simp [Finset.sum_const]; field_simp [ht0.ne']
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) ((hμ_bd θ (hKt_sub hθ)).1) hcμ.le (Real.exp_pos _).le
    have hcont2 : ContinuousOn (fun θ => Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω)))) Θ := by
      refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
      have hsum_c : ∀ (S : Finset (Fin t)), ContinuousOn (fun θ => ∑ s ∈ S, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))) Θ := by
        intro S; induction S using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          have hQ_c : ContinuousOn (fun θ => Q θ (Ys a ω)) Θ :=
            (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx y hy => by
              rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL.le]
              exact hQ_lip x hx y hy _).continuousOn
          have hlog_c : ContinuousOn (fun θ => Real.log (Q θ₂ (Ys a ω) / Q θ (Ys a ω))) Θ :=
            (continuousOn_const.div hQ_c (fun θ hθ => (hQ_pos θ hθ _).ne')).log
              (fun θ hθ => (div_pos (hQ_pos θ₂ hθ₂ _) (hQ_pos θ hθ _)).ne')
          have heq : (fun θ => ∑ s ∈ insert a s, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))) =
              fun θ => Real.log (Q θ₂ (Ys a ω) / Q θ (Ys a ω)) + ∑ s ∈ s, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω)) := by
            ext θ; exact Finset.sum_insert ha
          rw [heq]; exact hlog_c.add ih
      exact hsum_c Finset.univ
    have hint_Θ : IntegrableOn (fun θ => Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))) * μ₀ θ) Θ volume := by
      rcases hΘ_comp.exists_isMaxOn ⟨θ₂, hθ₂⟩ hcont2 with ⟨θm, _, hmax⟩
      refine Integrable.mono' (integrableOn_const hvol_lt_top.ne (C := Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θm (Ys s ω))) * Cμ))
        ((hcont2.aestronglyMeasurable hΘ_meas).mul hμ_meas.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hΘ_meas] with θ hθ
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [(hμ_bd θ hθ).1]))]
      exact mul_le_mul (hmax hθ) (hμ_bd θ hθ).2 (by linarith [(hμ_bd θ hθ).1]) (Real.exp_pos _).le
    have hKt_m : MeasurableSet Kt := Metric.isClosed_closedBall.measurableSet
    calc c4 * Real.exp (-(d : ℝ) * Real.log (t : ℝ))
        = (Real.exp (-α * c3) * cμ) * (c2 * Real.exp (-(d : ℝ) * Real.log (t : ℝ))) := by dsimp [c4]; ring
      _ ≤ (Real.exp (-α * c3) * cμ) * (volume Kt).toReal :=
            mul_le_mul_of_nonneg_left hKt_vol (by positivity)
      _ = ∫ _θ in Kt, (Real.exp (-α * c3) * cμ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ θ in Kt, Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))) * μ₀ θ :=
            setIntegral_mono_on (integrableOn_const (lt_of_le_of_lt (measure_mono hKt_sub) hvol_lt_top).ne)
              (hint_Θ.mono_set hKt_sub) hKt_m hpt_Kt
      _ ≤ ∫ θ in Θ, Real.exp (-α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω) / Q θ (Ys s ω))) * μ₀ θ :=
            setIntegral_mono_set hint_Θ
              (ae_restrict_of_forall_mem hΘ_meas fun θ hθ =>
                mul_nonneg (Real.exp_pos _).le (by linarith [(hμ_bd θ hθ).1]))
              (Eventually.of_forall hKt_sub)
  -- Step (c): Combine bounds and walk lower bound
  have hwalk_lo : (cw / 4) * Real.sqrt (t : ℝ) ≤ ∑ s : Fin t, X (s : ℕ) ω := by
    rw [Fin.sum_univ_eq_sum_range (fun s => X s ω) t]
    have hsplit : ∑ s ∈ Finset.range (tk (k + 1)), X s ω =
        ∑ s ∈ Finset.range (tk k), X s ω + Bk k ω :=
      (Finset.sum_range_add_sum_Ico (fun s => X s ω) (htk_mono (Nat.lt_succ_self k)).le).symm
    rw [show t = tk (k + 1) from rfl, hsplit]
    linarith [(abs_le.mp hak).1, show (cw / 2) * Real.sqrt ((Ik k).card : ℝ) ≤ Bk k ω from hmem, hgr]
  have hllr_eq : ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω)) - ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω)) =
      ∑ s : Fin t, X (s : ℕ) ω := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ =>
      (Real.log_div (hQ_pos θ₂ hθ₂ _).ne' (hQ_pos θ₁ hθ₁ _).ne').symm
  have hZΘ_pos : 0 < fracZ Q μ₀ α (fun s : Fin t => Ys s ω) Θ := by
    rw [hfac_Θ]
    exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by positivity) hZ2_ge)
  unfold fracPost
  rw [div_lt_iff₀ hZΘ_pos, hfac_U, hfac_Θ]
  have hnum_le : Real.exp (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
        fracZRel Q μ₀ (Q θ₁) α (fun s : Fin t => Ys s ω) U₁ ≤
      Real.exp (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
        (Cup * Real.exp (α * c1 * Real.log (t : ℝ))) :=
    mul_le_mul_of_nonneg_left hZ1_le (Real.exp_pos _).le
  have hden_ge : ε * (Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω))) *
        (c4 * Real.exp (-(d : ℝ) * Real.log (t : ℝ)))) ≤
      ε * (Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω))) *
        fracZRel Q μ₀ (Q θ₂) α (fun s : Fin t => Ys s ω) Θ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ2_ge (Real.exp_pos _).le) hε.le
  have hcmp : Cup * Real.exp (α * c1 * Real.log (t : ℝ)) <
      ε * c4 * Real.exp (α * ∑ s : Fin t, X (s : ℕ) ω - (d : ℝ) * Real.log (t : ℝ)) := by
    have hlt1 : Cup < Cup + 1 := by linarith
    have hCup_nn : 0 ≤ Cup := mul_nonneg (by have := hμ_bd θ₁ hθ₁; linarith [this.1, this.2]) hvol_nn
    have hM : Real.log ((Cup + 1) / (ε * c4)) <
        α * ∑ s : Fin t, X (s : ℕ) ω - ((d : ℝ) + α * c1) * Real.log (t : ℝ) := by
      dsimp [M] at hbig; nlinarith [hbig, hwalk_lo, hα]
    have h2 : (Cup + 1) / (ε * c4) <
        Real.exp (α * ∑ s : Fin t, X (s : ℕ) ω - ((d : ℝ) + α * c1) * Real.log (t : ℝ)) := by
      rw [← Real.exp_log (div_pos (by linarith : 0 < Cup + 1) (mul_pos hε hc4_pos))]
      exact Real.exp_lt_exp.mpr hM
    have h3 : Cup + 1 < ε * c4 *
        Real.exp (α * ∑ s : Fin t, X (s : ℕ) ω - ((d : ℝ) + α * c1) * Real.log (t : ℝ)) := by
      rwa [div_lt_iff₀ (mul_pos hε hc4_pos), mul_comm] at h2
    have h4 := mul_lt_mul_of_pos_right (hlt1.trans h3) (Real.exp_pos (α * c1 * Real.log (t : ℝ)))
    calc Cup * Real.exp (α * c1 * Real.log (t : ℝ))
        < ε * c4 * (Real.exp (α * ∑ s : Fin t, X (s : ℕ) ω - ((d : ℝ) + α * c1) * Real.log (t : ℝ)) *
            Real.exp (α * c1 * Real.log (t : ℝ))) := by linarith
      _ = ε * c4 * Real.exp (α * ∑ s : Fin t, X (s : ℕ) ω - (d : ℝ) * Real.log (t : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
  have hfinal := mul_lt_mul_of_pos_left hcmp (Real.exp_pos (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))))
  have heq_r : Real.exp (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
        (ε * c4 * Real.exp (α * ∑ s : Fin t, X (s : ℕ) ω - (d : ℝ) * Real.log (t : ℝ))) =
      ε * (Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω))) *
        (c4 * Real.exp (-(d : ℝ) * Real.log (t : ℝ)))) := by
    rw [show α * ∑ s : Fin t, X (s : ℕ) ω - (d : ℝ) * Real.log (t : ℝ) =
      (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω)) - α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) +
      (-(d : ℝ) * Real.log (t : ℝ)) by rw [← mul_sub, hllr_eq]; ring]
    rw [Real.exp_add]
    have : Real.exp (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
        Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω)) - α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) =
        Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
            (ε * c4 * (Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω)) - α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
              Real.exp (-(d : ℝ) * Real.log (t : ℝ))))
        = (Real.exp (α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω))) *
            Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω)) - α * ∑ s : Fin t, Real.log (Q θ₁ (Ys s ω)))) *
            (ε * c4 * Real.exp (-(d : ℝ) * Real.log (t : ℝ))) := by ring
      _ = Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω))) *
            (ε * c4 * Real.exp (-(d : ℝ) * Real.log (t : ℝ))) := by rw [this]
      _ = ε * (Real.exp (α * ∑ s : Fin t, Real.log (Q θ₂ (Ys s ω))) *
            (c4 * Real.exp (-(d : ℝ) * Real.log (t : ℝ)))) := by ring
  linarith

end JinGeneral

#print axioms JinGeneral.fixed_power_no_selection_ae
