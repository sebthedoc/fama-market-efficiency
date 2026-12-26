/-
  Bichuch and Feinstein, "Axioms for Automated Market Makers", arXiv:2210.01227v4,
  Remark 20: the conjecture that under scale invariance and a fee γ ∈ (0,1) the
  divergence loss is positive outside [p_*, p^*] is FALSE.

  Counterexample: u(x,y) = log x + ∫_1^{y/x} ds / (s + g s) on the open quadrant and
  -∞ on the boundary, with g r = 1000 r / (10000 r + 1) + 10 r^8 and γ = 1/2.
  The pricing oracle is P(x,y) = u_A / u_B = g (y/x).
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.Basic

open Real Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section
namespace BF

/-! ### The price of the reserve ratio -/

/-- price of asset A when the ratio (reserve B)/(reserve A) is `r` -/
def g (r : ℝ) : ℝ := 1000 * r / (10000 * r + 1) + 10 * r ^ 8
/-- `g r = r * k r` -/
def k (r : ℝ) : ℝ := 1000 / (10000 * r + 1) + 10 * r ^ 7
def g' (r : ℝ) : ℝ := 1000 / (10000 * r + 1) ^ 2 + 80 * r ^ 7

lemma g_eq (r : ℝ) : g r = r * k r := by unfold g k; ring
lemma g_zero : g 0 = 0 := by norm_num [g]
lemma k_pos {r : ℝ} (hr : 0 ≤ r) : 0 < k r := by
  have h1 : (0:ℝ) < 10000 * r + 1 := by linarith
  have h2 : 0 ≤ 10 * r ^ 7 := by positivity
  have h3 : 0 < 1000 / (10000 * r + 1) := by positivity
  unfold k; linarith
lemma g_pos {r : ℝ} (hr : 0 < r) : 0 < g r := by
  rw [g_eq]; exact mul_pos hr (k_pos hr.le)
lemma g_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ g r := by
  rw [g_eq]; exact mul_nonneg hr (k_pos hr).le
lemma g'_pos {r : ℝ} (hr : 0 ≤ r) : 0 < g' r := by
  have h1 : (0:ℝ) < 10000 * r + 1 := by linarith
  have h2 : 0 ≤ 80 * r ^ 7 := by positivity
  have h3 : 0 < 1000 / (10000 * r + 1) ^ 2 := by positivity
  unfold g'; linarith

lemma hasDerivAt_g {r : ℝ} (hr : 0 ≤ r) : HasDerivAt g (g' r) r := by
  have h1 : (10000 * r + 1) ≠ 0 := by
    have : (0:ℝ) < 10000 * r + 1 := by linarith
    exact this.ne'
  have a : HasDerivAt (fun r : ℝ => 1000 * r) 1000 r := by
    simpa using (hasDerivAt_id r).const_mul (1000:ℝ)
  have b : HasDerivAt (fun r : ℝ => 10000 * r + 1) 10000 r := by
    simpa using ((hasDerivAt_id r).const_mul (10000:ℝ)).add_const 1
  have c : HasDerivAt (fun r : ℝ => 10 * r ^ 8) (80 * r ^ 7) r := by
    refine ((hasDerivAt_pow 8 r).const_mul (10:ℝ)).congr_deriv ?_
    norm_num; ring
  refine ((a.div b h1).add c).congr_deriv ?_
  unfold g'; congr 1; field_simp; ring

lemma g_le_g {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
  have hm : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hasDerivAt_g hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (hasDerivAt_g (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hasDerivAt_g (le_of_lt hx)).deriv]; exact (g'_pos (le_of_lt hx)).le
  exact hm ha (ha.trans hab) hab

/-! ### The utility function -/

def w (s : ℝ) : ℝ := 1 / (s + g s)
def H (r : ℝ) : ℝ := ∫ s in (1:ℝ)..r, w s

lemma den_pos {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) : 0 < s + c * g s :=
  add_pos_of_pos_of_nonneg hs (mul_nonneg hc (g_nonneg hs.le))

lemma cont_inv {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    ContinuousAt (fun s => 1 / (s + c * g s)) s :=
  continuousAt_const.div (continuousAt_id.add (continuousAt_const.mul
    (hasDerivAt_g hs.le).continuousAt)) (den_pos hc hs).ne'

lemma intInv {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s => 1 / (s + c * g s)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  have : 0 < s := lt_of_lt_of_le (lt_min ha hb) hs.1
  exact (cont_inv hc this).continuousWithinAt

lemma measInv (c : ℝ) : StronglyMeasurable (fun s => 1 / (s + c * g s)) := by
  apply Measurable.stronglyMeasurable
  unfold g; fun_prop

lemma w_eq : w = fun s => 1 / (s + 1 * g s) := by funext s; simp [w]

lemma hasDerivAt_H {r : ℝ} (hr : 0 < r) : HasDerivAt H (w r) r := by
  rw [show H = fun r => ∫ s in (1:ℝ)..r, 1 / (s + 1 * g s) by funext x; simp [H, w], w_eq]
  exact intervalIntegral.integral_hasDerivAt_right (intInv zero_le_one one_pos hr)
    (measInv 1).stronglyMeasurableAtFilter (cont_inv zero_le_one hr)

/-- the AMM: finite on the open quadrant, `-∞` elsewhere -/
def uR (x y : ℝ) : ℝ := log x + H (y / x)
def u (x y : ℝ) : EReal := if 0 < x ∧ 0 < y then (uR x y : EReal) else ⊥

/-- partial derivatives -/
def uA (x y : ℝ) : ℝ := g (y / x) / (y + x * g (y / x))
def uB (x y : ℝ) : ℝ := 1 / (y + x * g (y / x))
/-- pricing oracle -/
def P (x y : ℝ) : ℝ := uA x y / uB x y

lemma D_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < y + x * g (y / x) :=
  add_pos hy (mul_pos hx (g_pos (div_pos hy hx)))

lemma P_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : P x y = g (y / x) := by
  have := (D_pos hx hy).ne'
  unfold P uA uB; field_simp

lemma hasDerivAt_uA {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t => uR t y) (uA x y) x := by
  have hr : 0 < y / x := div_pos hy hx
  have h1 : HasDerivAt (fun t => y / t) (-y / x ^ 2) x := by
    refine ((hasDerivAt_const x y).div (hasDerivAt_id x) hx.ne').congr_deriv ?_
    simp
  have h2 := (hasDerivAt_log hx.ne').add ((hasDerivAt_H hr).comp x h1)
  refine h2.congr_deriv ?_
  have h3 := (D_pos hx hy).ne'
  have h4 : y / x + g (y / x) ≠ 0 := (add_pos hr (g_pos hr)).ne'
  unfold uA w
  field_simp
  ring

lemma hasDerivAt_uB {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t => uR x t) (uB x y) y := by
  have hr : 0 < y / x := div_pos hy hx
  have h1 : HasDerivAt (fun t => t / x) (1 / x) y := (hasDerivAt_id y).div_const x
  have h2 := ((hasDerivAt_H hr).comp y h1).const_add (log x)
  refine h2.congr_deriv ?_
  have h3 := (D_pos hx hy).ne'
  have h4 : y / x + g (y / x) ≠ 0 := (add_pos hr (g_pos hr)).ne'
  unfold uB w
  field_simp

/-! ### (SI), (UfB), (QC) -/

lemma UfB : (∀ x y : ℝ, u x 0 = ⊥ ∧ u 0 y = ⊥) ∧ ∀ x y : ℝ, 0 < x → 0 < y → ⊥ < u x y := by
  refine ⟨fun x y => ⟨by simp [u], by simp [u]⟩, fun x y hx hy => ?_⟩
  simp [u, hx, hy]

lemma SI (x y x' y' t : ℝ) (ht : 0 ≤ t) (h : u x' y' ≤ u x y) :
    u (t * x') (t * y') ≤ u (t * x) (t * y) := by
  rcases ht.eq_or_lt with h0 | ht
  · subst h0; simp [u]
  have key : ∀ x y : ℝ, u (t * x) (t * y) = (log t : EReal) + u x y := by
    intro x y
    unfold u
    by_cases hc : 0 < x ∧ 0 < y
    · rw [if_pos hc, if_pos ⟨mul_pos ht hc.1, mul_pos ht hc.2⟩, ← EReal.coe_add]
      congr 1
      unfold uR
      rw [log_mul ht.ne' hc.1.ne', mul_div_mul_left _ _ ht.ne']
      ring
    · have : ¬ (0 < t * x ∧ 0 < t * y) := fun h =>
        hc ⟨pos_of_mul_pos_right h.1 ht.le, pos_of_mul_pos_right h.2 ht.le⟩
      rw [if_neg hc, if_neg this, EReal.add_bot]
  rw [key, key]
  exact add_le_add_right h _

def ψ (r : ℝ) : ℝ := exp (H r)

lemma concave_ψ : ConcaveOn ℝ (Ioi 0) ψ := by
  have d1 : ∀ r ∈ Ioi (0:ℝ), HasDerivAt ψ (ψ r * w r) r := fun r hr => (hasDerivAt_H hr).exp
  have d2 : ∀ r ∈ Ioi (0:ℝ), HasDerivAt (fun r => ψ r * w r)
      (-(ψ r * g' r) / (r + g r) ^ 2) r := by
    intro r hr
    have hr' : (0:ℝ) < r := hr
    have hne : r + g r ≠ 0 := (add_pos hr' (g_pos hr')).ne'
    have hw : HasDerivAt w (-(1 + g' r) / (r + g r) ^ 2) r := by
      refine ((hasDerivAt_const r (1:ℝ)).div
        ((hasDerivAt_id r).add (hasDerivAt_g hr'.le)) hne).congr_deriv ?_
      simp
    refine ((d1 r hr).mul hw).congr_deriv ?_
    unfold w; field_simp; ring
  have anti : AntitoneOn (fun r => ψ r * w r) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (d2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioi] at hx
      exact (d2 x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hx
      rw [(d2 x hx).deriv]
      have hx' : (0:ℝ) < x := hx
      have : 0 ≤ ψ x * g' x := mul_nonneg (exp_pos _).le (g'_pos hx'.le).le
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr this) (sq_nonneg _)
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    (fun x hx => (d1 x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) ?_
  · rw [interior_Ioi] at hx
    exact (d1 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro a ha b hb hab
    rw [(d1 a ha).deriv, (d1 b hb).deriv]
    exact anti ha hb hab

lemma exp_uR {x y : ℝ} (hx : 0 < x) : exp (uR x y) = x * ψ (y / x) := by
  rw [uR, exp_add, exp_log hx]; rfl

lemma QC (x1 y1 x2 y2 a b : ℝ) (h1 : 0 ≤ x1 ∧ 0 ≤ y1) (h2 : 0 ≤ x2 ∧ 0 ≤ y2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    min (u x1 y1) (u x2 y2) ≤ u (a * x1 + b * x2) (a * y1 + b * y2) := by
  by_cases c1 : 0 < x1 ∧ 0 < y1
  swap
  · have : u x1 y1 = ⊥ := if_neg c1
    rw [this]; simp
  by_cases c2 : 0 < x2 ∧ 0 < y2
  swap
  · have : u x2 y2 = ⊥ := if_neg c2
    rw [this]; simp
  have pos : ∀ p q : ℝ, 0 < p → 0 < q → 0 < a * p + b * q := by
    intro p q hp hq
    rcases ha.eq_or_lt with h | h
    · have hb1 : b = 1 := by linarith
      subst h; rw [hb1]; simpa using hq
    · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hb hq.le)
  set X := a * x1 + b * x2 with hX
  set Y := a * y1 + b * y2 with hY
  have hXp : 0 < X := pos _ _ c1.1 c2.1
  have hYp : 0 < Y := pos _ _ c1.2 c2.2
  rw [show u x1 y1 = (uR x1 y1 : EReal) from if_pos c1,
    show u x2 y2 = (uR x2 y2 : EReal) from if_pos c2,
    show u X Y = (uR X Y : EReal) from if_pos ⟨hXp, hYp⟩]
  have J := concave_ψ.2 (show y1 / x1 ∈ Ioi (0:ℝ) from div_pos c1.2 c1.1)
    (show y2 / x2 ∈ Ioi (0:ℝ) from div_pos c2.2 c2.1) (div_nonneg (mul_nonneg ha c1.1.le) hXp.le)
    (div_nonneg (mul_nonneg hb c2.1.le) hXp.le) (by rw [← add_div, ← hX, div_self hXp.ne'])
  have e : (a * x1 / X) • (y1 / x1) + (b * x2 / X) • (y2 / x2) = Y / X := by
    have := c1.1.ne'
    have := c2.1.ne'
    have := hXp.ne'
    simp only [smul_eq_mul]
    rw [hY]; field_simp
  rw [e] at J
  simp only [smul_eq_mul] at J
  have J' : a * exp (uR x1 y1) + b * exp (uR x2 y2) ≤ exp (uR X Y) := by
    rw [exp_uR c1.1, exp_uR c2.1, exp_uR hXp]
    have := mul_le_mul_of_nonneg_left J hXp.le
    have e2 : X * (a * x1 / X * ψ (y1 / x1) + b * x2 / X * ψ (y2 / x2))
        = a * (x1 * ψ (y1 / x1)) + b * (x2 * ψ (y2 / x2)) := by
      have := hXp.ne'
      field_simp
    linarith [e2]
  have key : min (uR x1 y1) (uR x2 y2) ≤ uR X Y := by
    apply exp_le_exp.1
    set m := min (uR x1 y1) (uR x2 y2) with hm
    have m1 : exp m ≤ exp (uR x1 y1) := exp_le_exp.2 (min_le_left _ _)
    have m2 : exp m ≤ exp (uR x2 y2) := exp_le_exp.2 (min_le_right _ _)
    have : exp m = a * exp m + b * exp m := by rw [← add_mul, hab, one_mul]
    rw [this]
    exact (add_le_add (mul_le_mul_of_nonneg_left m1 ha)
      (mul_le_mul_of_nonneg_left m2 hb)).trans J'
  rcases min_le_iff.1 key with h | h
  · exact min_le_of_left_le (EReal.coe_le_coe_iff.2 h)
  · exact min_le_of_right_le (EReal.coe_le_coe_iff.2 h)

/-! ### (I+) -/

lemma differentiable_u {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => uR z.1 z.2) (x, y) := by
  unfold uR
  refine DifferentiableAt.add (differentiableAt_fst.log hx.ne') ?_
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.2 / z.1) (x, y) := by
    simp only [div_eq_mul_inv]
    exact differentiableAt_snd.mul (differentiableAt_fst.inv hx.ne')
  exact DifferentiableAt.comp (g := H) (x, y)
    (hasDerivAt_H (div_pos hy hx)).differentiableAt hd

lemma uA_k {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    uA x y = (1 - (1 + k (y / x))⁻¹) * x⁻¹ := by
  have h1 : 0 < 1 + k (y / x) := by linarith [k_pos (div_pos hy hx).le]
  have e : y + x * g (y / x) = y * (1 + k (y / x)) := by
    rw [g_eq]; field_simp
  unfold uA
  rw [e, g_eq]
  have := hx.ne'
  have := hy.ne'
  have := h1.ne'
  field_simp
  ring

lemma uB_k {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    uB x y = (1 + k (y / x))⁻¹ * y⁻¹ := by
  have e : y + x * g (y / x) = y * (1 + k (y / x)) := by
    rw [g_eq]; field_simp
  unfold uB
  rw [e, one_div, mul_inv, mul_comm]

lemma k_zero : Tendsto k (𝓝 0) (𝓝 1000) := by
  have : ContinuousAt k 0 := by
    have a : ContinuousAt (fun r : ℝ => 10000 * r + 1) 0 :=
      (continuousAt_id.const_mul (10000:ℝ)).add continuousAt_const
    have b : ContinuousAt (fun r : ℝ => 1000 / (10000 * r + 1)) 0 :=
      continuousAt_const.div a (show (10000:ℝ) * 0 + 1 ≠ 0 by norm_num)
    exact b.add ((continuousAt_id.pow 7).const_mul (10:ℝ))
  have h := this.tendsto
  have e : k 0 = 1000 := by norm_num [k]
  rwa [e] at h

lemma inv_k_top : Tendsto (fun r => (1 + k r)⁻¹) atTop (𝓝 0) := by
  apply Tendsto.inv_tendsto_atTop
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  have h7 : r ≤ r ^ 7 := le_self_pow₀ hr (by norm_num)
  have h0 : 0 < 1000 / (10000 * r + 1) := by
    have : (0:ℝ) < 10000 * r + 1 := by linarith
    positivity
  change r ≤ 1 + (1000 / (10000 * r + 1) + 10 * r ^ 7)
  linarith

lemma inv_k_zero : Tendsto (fun r => (1 + k r)⁻¹) (𝓝 0) (𝓝 (1001:ℝ)⁻¹) := by
  have := (k_zero.const_add 1).inv₀ (by norm_num)
  norm_num at this ⊢
  exact this

/-- x̄ → ∞ -/
lemma lim_x_top {x y : ℝ} (_hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun t => uA t y) atTop (𝓝 0) ∧
    Tendsto (fun t => uB t y) atTop (𝓝 ((1001:ℝ)⁻¹ * y⁻¹)) ∧
    0 < (1001:ℝ)⁻¹ * y⁻¹ := by
  have hr : Tendsto (fun t : ℝ => y / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨?_, ?_, by positivity⟩
  · have := (tendsto_const_nhds.sub (inv_k_zero.comp hr) (a := (1:ℝ))).mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (uA_k ht hy).symm
  · refine ((inv_k_zero.comp hr).mul_const y⁻¹).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (uB_k ht hy).symm

/-- ȳ → ∞ -/
lemma lim_y_top {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t => uB x t) atTop (𝓝 0) ∧
    Tendsto (fun t => uA x t) atTop (𝓝 x⁻¹) ∧ 0 < x⁻¹ := by
  have hr : Tendsto (fun t : ℝ => t / x) atTop atTop := tendsto_id.atTop_div_const hx
  refine ⟨?_, ?_, by positivity⟩
  · have := (inv_k_top.comp hr).mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (uB_k hx ht).symm
  · have := (tendsto_const_nhds.sub (inv_k_top.comp hr) (a := (1:ℝ))).mul_const x⁻¹
    rw [sub_zero, one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (uA_k hx ht).symm

/-- x̄ → 0+ -/
lemma lim_x_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t => uA t y) (𝓝[>] 0) atTop ∧
    Tendsto (fun t => uB t y) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => y / t) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hy
  constructor
  · have h1 := tendsto_const_nhds.sub (inv_k_top.comp hr) (a := (1:ℝ))
    rw [sub_zero] at h1
    have := h1.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (uA_k ht hy).symm
  · have := (inv_k_top.comp hr).mul_const y⁻¹
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (uB_k ht hy).symm

/-- ȳ → 0+ -/
lemma lim_y_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t => uB x t) (𝓝[>] 0) atTop ∧
    Tendsto (fun t => uA x t) (𝓝[>] 0) (𝓝 ((1 - (1001:ℝ)⁻¹) * x⁻¹)) := by
  have hr : Tendsto (fun t : ℝ => t / x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t / x) (𝓝 0) (𝓝 (0 / x)) := tendsto_id.div_const x
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  constructor
  · have := (inv_k_zero.comp hr).pos_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (uB_k hx ht).symm
  · have := (tendsto_const_nhds.sub (inv_k_zero.comp hr) (a := (1:ℝ))).mul_const x⁻¹
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (uA_k hx ht).symm

/-! ### (SC) -/

lemma C2 : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => uR z.1 z.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hg : ContDiffOn ℝ 1 g (Ioi (0:ℝ)) := by
    unfold g
    refine ContDiffOn.add (ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => ?_)) (by fun_prop)
    have : (0:ℝ) < x := hx
    have : (0:ℝ) < 10000 * x + 1 := by linarith
    exact this.ne'
  have hw : ContDiffOn ℝ 1 w (Ioi (0:ℝ)) := by
    unfold w
    refine ContDiffOn.div contDiffOn_const (contDiffOn_id.add hg) (fun x hx => ?_)
    have hx' : (0:ℝ) < x := hx
    exact (add_pos hx' (g_pos hx')).ne'
  have hH : ContDiffOn ℝ 2 H (Ioi (0:ℝ)) := by
    have : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [this, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hasDerivAt_H hx).differentiableAt.differentiableWithinAt,
      by simp, hw.congr (fun x hx => (hasDerivAt_H hx).deriv)⟩
  unfold uR
  refine ContDiffOn.add (contDiffOn_fst.log (fun z hz => (show (0:ℝ) < z.1 from hz.1).ne')) ?_
  refine hH.comp (contDiffOn_snd.div contDiffOn_fst
    (fun z hz => (show (0:ℝ) < z.1 from hz.1).ne')) (fun z hz => ?_)
  exact div_pos (show (0:ℝ) < z.2 from hz.2) (show (0:ℝ) < z.1 from hz.1)

lemma SC {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < uA x y ∧ 0 < uB x y ∧ ∃ uAA uAB uBB : ℝ,
      HasDerivAt (fun t => uA t y) uAA x ∧ HasDerivAt (fun t => uA x t) uAB y ∧
      HasDerivAt (fun t => uB t y) uAB x ∧ HasDerivAt (fun t => uB x t) uBB y ∧
      uB x y * uAA ≤ uA x y * uAB ∧ uA x y * uBB ≤ uB x y * uAB := by
  have hr : 0 < y / x := div_pos hy hx
  have hD := D_pos hx hy
  have hg := g_pos hr
  have hg' := g'_pos hr.le
  set r := y / x with hrdef
  set D := y + x * g r with hDdef
  have hDr : D = x * (r + g r) := by
    rw [hDdef, hrdef]; field_simp
  have dx : HasDerivAt (fun t => y / t) (-r / x) x := by
    refine ((hasDerivAt_const x y).div (hasDerivAt_id x) hx.ne').congr_deriv ?_
    rw [hrdef]; simp; field_simp
  have dy : HasDerivAt (fun t => t / x) (1 / x) y := (hasDerivAt_id y).div_const x
  have gx : HasDerivAt (fun t => g (y / t)) (g' r * (-r / x)) x :=
    (hasDerivAt_g hr.le).comp (h := fun t => y / t) x dx
  have gy : HasDerivAt (fun t => g (t / x)) (g' r * (1 / x)) y :=
    (hasDerivAt_g hr.le).comp (h := fun t => t / x) y dy
  have Dx : HasDerivAt (fun t => y + t * g (y / t)) (g r - r * g' r) x := by
    refine (((hasDerivAt_id x).mul gx).const_add y).congr_deriv ?_
    simp only [id, ← hrdef]; field_simp; ring
  have Dy : HasDerivAt (fun t => t + x * g (t / x)) (1 + g' r) y := by
    refine ((hasDerivAt_id y).add (gy.const_mul x)).congr_deriv ?_
    field_simp
  have hDne : D ≠ 0 := hD.ne'
  refine ⟨div_pos hg hD, div_pos one_pos hD,
    -(r ^ 2 * g' r + g r ^ 2) / D ^ 2, (r * g' r - g r) / D ^ 2, -(1 + g' r) / D ^ 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (gx.div Dx hDne).congr_deriv ?_
    simp only [← hrdef, ← hDdef]
    congr 1; rw [hDr]; field_simp; ring
  · refine (gy.div Dy hDne).congr_deriv ?_
    simp only [← hrdef, ← hDdef]
    congr 1; rw [hDr]; field_simp; ring
  · refine ((hasDerivAt_const x (1:ℝ)).div Dx hDne).congr_deriv ?_
    simp only [← hrdef, ← hDdef]
    congr 1; ring
  · refine ((hasDerivAt_const y (1:ℝ)).div Dy hDne).congr_deriv ?_
    simp only [← hrdef, ← hDdef]
    congr 1; ring
  · have e1 : uB x y = 1 / D := rfl
    have e2 : uA x y = g r / D := rfl
    rw [e1, e2, div_mul_div_comm, div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ r * g' r * (r + g r) := by
      have := add_pos hr hg
      positivity
    nlinarith
  · have e1 : uB x y = 1 / D := rfl
    have e2 : uA x y = g r / D := rfl
    rw [e1, e2, div_mul_div_comm, div_mul_div_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ g' r * (r + g r) := by
      have := add_pos hr hg
      positivity
    nlinarith

/-! ### The swap functions (existence) -/

/-- "time" needed to push the reserve ratio from 1 down to `r` -/
def T (c r : ℝ) : ℝ := ∫ s in r..1, 1 / (s + c * g s)

lemma hasDerivAt_T {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    HasDerivAt (T c) (-(1 / (r + c * g r))) r :=
  intervalIntegral.integral_hasDerivAt_left (intInv hc hr one_pos)
    (measInv c).stronglyMeasurableAtFilter (cont_inv hc hr)

lemma T_anti {c : ℝ} (hc : 0 ≤ c) : StrictAntiOn (T c) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hasDerivAt_T hc hx).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_T hc hx).deriv]
  exact neg_neg_of_pos (div_pos one_pos (den_pos hc hx))

lemma T_one (c : ℝ) : T c 1 = 0 := by simp [T]

lemma int_shift {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h) :
    ∫ s in a..b, 1 / (s + h) = log ((b + h) / (a + h)) := by
  rw [intervalIntegral.integral_comp_add_right (fun s => 1 / s) h,
    integral_one_div_of_pos (by linarith) (by linarith)]

lemma intSh {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun s => 1 / (s + h)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  rw [uIcc_of_le hab] at hs
  have : 0 < s + h := by linarith [hs.1]
  have a : ContinuousAt (fun s : ℝ => s + h) s := continuousAt_id.add continuousAt_const
  exact (ContinuousAt.div continuousAt_const a this.ne').continuousWithinAt

lemma T_upper {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    T c a - T c b ≤ log ((b + c * g a) / (a + c * g a)) := by
  have hb : 0 < b := ha.trans_le hab
  have e : T c a - T c b = ∫ s in a..b, 1 / (s + c * g s) := by
    unfold T
    rw [← intervalIntegral.integral_add_adjacent_intervals (intInv hc ha hb) (intInv hc hb one_pos)]
    ring
  have hh := mul_nonneg hc (g_nonneg ha.le)
  rw [e, ← int_shift ha hab hh]
  refine intervalIntegral.integral_mono_on hab (intInv hc ha hb) (intSh ha hab hh) (fun s hs => ?_)
  have hs0 : 0 < s := ha.trans_le hs.1
  refine one_div_le_one_div_of_le (by linarith) ?_
  have := mul_le_mul_of_nonneg_left (g_le_g ha.le hs.1) hc
  linarith

lemma T_lower {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    log ((b + c * g b) / (a + c * g b)) ≤ T c a - T c b := by
  have hb : 0 < b := ha.trans_le hab
  have e : T c a - T c b = ∫ s in a..b, 1 / (s + c * g s) := by
    unfold T
    rw [← intervalIntegral.integral_add_adjacent_intervals (intInv hc ha hb) (intInv hc hb one_pos)]
    ring
  have hh := mul_nonneg hc (g_nonneg hb.le)
  rw [e, ← int_shift ha hab hh]
  refine intervalIntegral.integral_mono_on hab (intSh ha hab hh) (intInv hc ha hb) (fun s hs => ?_)
  have hs0 : 0 < s := ha.trans_le hs.1
  refine one_div_le_one_div_of_le (den_pos hc hs0) ?_
  have := mul_le_mul_of_nonneg_left (g_le_g hs0.le hs.2) hc
  linarith

/-- reserve ratio after time `t` -/
def R (c t : ℝ) : ℝ := Function.invFunOn (T c) (Ioc 0 (3/2)) t

lemma R_spec {c t : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (ht : T c (3/2) ≤ t) :
    R c t ∈ Ioc (0:ℝ) (3/2) ∧ T c (R c t) = t := by
  have : ∃ r ∈ Ioc (0:ℝ) (3/2), T c r = t := by
    set r0 := exp (-(1011 * (max t 0))) with hr0
    have hr0p : 0 < r0 := exp_pos _
    have hr01 : r0 ≤ 1 := by
      rw [hr0, exp_le_one_iff]
      have := le_max_right t 0
      linarith
    have big : max t 0 ≤ T c r0 := by
      have h1 : ∫ s in r0..1, (1011:ℝ)⁻¹ * (1 / s) ≤ T c r0 := by
        refine intervalIntegral.integral_mono_on hr01 ?_ (intInv hc hr0p one_pos) (fun s hs => ?_)
        · apply ContinuousOn.intervalIntegrable
          intro s hs
          rw [uIcc_of_le hr01] at hs
          have : 0 < s := hr0p.trans_le hs.1
          exact (continuousAt_const.mul (continuousAt_const.div continuousAt_id
            this.ne')).continuousWithinAt
        · have hs0 : 0 < s := hr0p.trans_le hs.1
          rw [one_div, ← mul_inv, ← one_div]
          refine one_div_le_one_div_of_le (den_pos hc hs0) ?_
          have h7 : s ^ 7 ≤ 1 := pow_le_one₀ hs0.le hs.2
          have hk : k s ≤ 1010 := by
            have : 1000 / (10000 * s + 1) ≤ 1000 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            unfold k; linarith
          have hg : g s ≤ s * 1010 := by
            rw [g_eq]; exact mul_le_mul_of_nonneg_left hk hs0.le
          have : c * g s ≤ 1 * g s := mul_le_mul_of_nonneg_right hc1 (g_nonneg hs0.le)
          linarith
      have h2 : ∫ s in r0..1, (1011:ℝ)⁻¹ * (1 / s) = max t 0 := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hr0p one_pos,
          one_div, log_inv, hr0, log_exp]
        ring
      linarith
    have hle : r0 ≤ 3/2 := hr01.trans (by norm_num)
    have cont : ContinuousOn (T c) (Icc r0 (3/2)) := fun x hx =>
      (hasDerivAt_T hc (hr0p.trans_le hx.1)).continuousAt.continuousWithinAt
    have mem : t ∈ Icc (T c (3/2)) (T c r0) := ⟨ht, (le_max_left _ _).trans big⟩
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' hle cont mem
    exact ⟨r, ⟨hr0p.trans_le hr.1, hr.2⟩, e⟩
  exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩

attribute [local irreducible] R

lemma T_neg {c : ℝ} (hc : 0 ≤ c) : T c (3/2) < 0 := by
  have := T_anti hc (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (3/2:ℝ) ∈ Ioi 0 by norm_num)
    (by norm_num)
  rwa [T_one] at this

lemma R_T {c r : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr : r ∈ Ioc (0:ℝ) (3/2)) : R c (T c r) = r := by
  have h32 : T c (3/2) ≤ T c r :=
    (T_anti hc).antitoneOn hr.1 (show (3/2:ℝ) ∈ Ioi 0 by norm_num) hr.2
  have s := R_spec hc hc1 h32
  exact (T_anti hc).injOn s.1.1 hr.1 s.2

lemma hasDerivAt_R {c t : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (ht : T c (3/2) < t) :
    HasDerivAt (R c) (-(R c t + c * g (R c t))) t := by
  obtain ⟨hm, he⟩ := R_spec hc hc1 ht.le
  obtain ⟨r, hr⟩ : ∃ r, R c t = r := ⟨_, rfl⟩
  rw [hr] at hm he ⊢
  have hr32 : r < 3/2 := by
    refine lt_of_le_of_ne hm.2 (fun h => ?_)
    rw [h] at he; linarith
  have cont : ContinuousAt (R c) t := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    set δ := min (ε/2) (min (r/2) (3/2 - r)) with hδ
    have δ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hm.1]) (by linarith))
    have δ1 : δ ≤ ε/2 := min_le_left _ _
    have δ2 : δ ≤ r/2 := (min_le_right _ _).trans (min_le_left _ _)
    have δ3 : δ ≤ 3/2 - r := (min_le_right _ _).trans (min_le_right _ _)
    have lo : 0 < r - δ := by linarith [hm.1]
    have hi : 0 < r + δ := by linarith [hm.1]
    have h1 : T c (r + δ) < t :=
      (T_anti hc hm.1 hi (show r < r + δ by linarith)).trans_eq he
    have h2 : t < T c (r - δ) :=
      he.symm.trans_lt (T_anti hc lo hm.1 (show r - δ < r by linarith))
    filter_upwards [Ioo_mem_nhds h1 h2, Ioi_mem_nhds ht] with s hs hs32
    obtain ⟨sm, se⟩ := R_spec hc hc1 (le_of_lt hs32)
    have a1 : R c s < r + δ :=
      ((T_anti hc).lt_iff_gt hi sm.1).1 (hs.1.trans_eq se.symm)
    have a2 : r - δ < R c s :=
      ((T_anti hc).lt_iff_gt sm.1 lo).1 (se.trans_lt hs.2)
    rw [Real.dist_eq, hr, abs_lt]
    constructor <;> linarith
  have inv : ∀ᶠ s in 𝓝 t, T c (R c s) = s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (R_spec hc hc1 (le_of_lt hs)).2
  have hne : -(1 / (r + c * g r)) ≠ 0 :=
    neg_ne_zero.2 (div_pos one_pos (den_pos hc hm.1)).ne'
  have := HasDerivAt.of_local_left_inverse cont (show HasDerivAt (T c) (-(1 / (r + c * g r))) (R c t) by
    rw [hr]; exact hasDerivAt_T hc hm.1) hne inv
  refine this.congr_deriv ?_
  rw [inv_neg, one_div, inv_inv]

/-- amount of B received for `x` units of A from the pool (1,1), with `c = 1 - γ` -/
def Y (c x : ℝ) : ℝ := 1 - (1 + x) * R c (log (1 + x))

lemma ratio_Y {c x : ℝ} (hx : 0 ≤ x) : (1 - Y c x) / (1 + x) = R c (log (1 + x)) := by
  have : (1 + x) ≠ 0 := by positivity
  unfold Y; field_simp; ring

lemma R_range {c x : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    R c (log (1 + x)) ∈ Ioc (0:ℝ) 1 := by
  have h0 : 0 ≤ log (1 + x) := log_nonneg (by linarith)
  obtain ⟨hm, he⟩ := R_spec hc hc1 ((T_neg hc).le.trans h0)
  refine ⟨hm.1, ?_⟩
  by_contra h
  have := T_anti hc (show (1:ℝ) ∈ Ioi 0 by norm_num) hm.1 (not_le.1 h)
  rw [T_one, he] at this
  linarith

lemma hasDerivAt_Y {c x : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    HasDerivAt (Y c) (c * g (R c (log (1 + x)))) x := by
  have h1 : (0:ℝ) < 1 + x := by linarith
  have h0 : T c (3/2) < log (1 + x) := (T_neg hc).trans_le (log_nonneg (by linarith))
  have a : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
  have l : HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + x)) x := a.log h1.ne'
  have r := (hasDerivAt_R hc hc1 h0).comp (h := fun x => log (1 + x)) x l
  refine ((a.mul r).const_sub 1).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

lemma Y_zero {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : Y c 0 = 0 := by
  have : R c 0 = 1 := by
    have := R_T hc hc1 (r := 1) ⟨one_pos, by norm_num⟩
    rwa [T_one] at this
  simp [Y, this]

lemma Y_range {c x : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) : 0 ≤ Y c x ∧ Y c x < 1 := by
  constructor
  · have mono : MonotoneOn (Y c) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hasDerivAt_Y hc hc1 ht).continuousAt.continuousWithinAt)
        (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Ici] at ht
        exact (hasDerivAt_Y hc hc1 (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        rw [(hasDerivAt_Y hc hc1 (le_of_lt ht)).deriv]
        exact mul_nonneg hc (g_nonneg (R_range hc hc1 (le_of_lt ht)).1.le)
    have := mono (show (0:ℝ) ∈ Ici 0 by simp) hx hx
    rwa [Y_zero hc hc1] at this
  · have := mul_pos (show (0:ℝ) < 1 + x by linarith) (R_range hc hc1 hx).1
    unfold Y; linarith

lemma P_along {c x : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    P (1 + x) (1 - Y c x) = g (R c (log (1 + x))) := by
  have h1 : (0:ℝ) < 1 + x := by linarith
  have h2 := (Y_range hc hc1 hx).2
  rw [P_eq h1 (by linarith), ratio_Y hx]

/-- equation (5.1) of the paper, `c = 1 - γ`, pool (1,1) -/
def IsSwap (c : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Ici 0) ∧ (∀ x, 0 ≤ x → 0 ≤ y x ∧ y x < 1) ∧
  ∀ x, 0 ≤ x → y x = c * ∫ z in (0:ℝ)..x, P (1 + z) (1 - y z)

lemma cont_price {y : ℝ → ℝ} (hy : ContinuousOn y (Ici 0))
    (hr : ∀ x, 0 ≤ x → 0 ≤ y x ∧ y x < 1) :
    ContinuousOn (fun z => g ((1 - y z) / (1 + z))) (Ici 0) := by
  have q : ContinuousOn (fun z => (1 - y z) / (1 + z)) (Ici 0) :=
    (continuousOn_const.sub hy).div (by fun_prop)
      (fun z hz => by have : (0:ℝ) ≤ z := hz; positivity)
  intro z hz
  have h0 : 0 ≤ (1 - y z) / (1 + z) :=
    div_nonneg (by linarith [(hr z hz).2]) (by have : (0:ℝ) ≤ z := hz; positivity)
  exact ContinuousAt.comp_continuousWithinAt (g := g) (f := fun z => (1 - y z) / (1 + z))
    (hasDerivAt_g h0).continuousAt (q z hz)

lemma price_eq {y : ℝ → ℝ} (hr : ∀ x, 0 ≤ x → 0 ≤ y x ∧ y x < 1) {z : ℝ} (hz : 0 ≤ z) :
    P (1 + z) (1 - y z) = g ((1 - y z) / (1 + z)) :=
  P_eq (by linarith) (by linarith [(hr z hz).2])

theorem swap_exists {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : IsSwap c (Y c) := by
  have cont : ContinuousOn (Y c) (Ici 0) := fun x hx =>
    (hasDerivAt_Y hc hc1 hx).continuousAt.continuousWithinAt
  have rng : ∀ x, 0 ≤ x → 0 ≤ Y c x ∧ Y c x < 1 := fun x hx => Y_range hc hc1 hx
  refine ⟨cont, rng, fun x hx => ?_⟩
  have e : ∫ z in (0:ℝ)..x, c * P (1 + z) (1 - Y c z) = Y c x - Y c 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => ?_) ?_
    · rw [uIcc_of_le hx] at hz
      rw [P_along hc hc1 hz.1]
      exact hasDerivAt_Y hc hc1 hz.1
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx]
      refine ((continuousOn_const (c := c)).mul
        ((cont_price cont rng).mono (Icc_subset_Ici_self))).congr (fun z hz => ?_)
      simp only [Pi.mul_apply]
      rw [price_eq rng hz.1]
  rw [intervalIntegral.integral_const_mul, Y_zero hc hc1, sub_zero] at e
  exact e.symm

lemma swap_deriv {c : ℝ} {y : ℝ → ℝ} (h : IsSwap c y) {x : ℝ} (hx : 0 < x) :
    HasDerivAt y (c * g ((1 - y x) / (1 + x))) x := by
  obtain ⟨cont, rng, eq⟩ := h
  have cp := cont_price cont rng
  have int : IntervalIntegrable (fun z => g ((1 - y z) / (1 + z))) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx.le]; exact cp.mono Icc_subset_Ici_self
  have d : HasDerivAt (fun t => ∫ z in (0:ℝ)..t, g ((1 - y z) / (1 + z)))
      (g ((1 - y x) / (1 + x))) x := by
    refine intervalIntegral.integral_hasDerivAt_right int ?_ (cp.continuousAt (Ici_mem_nhds hx))
    exact (cp.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx
  refine (d.const_mul c).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  have ht' : (0:ℝ) < t := ht
  rw [eq t ht'.le]
  congr 1
  refine intervalIntegral.integral_congr (fun z hz => ?_)
  rw [uIcc_of_le ht'.le] at hz
  exact price_eq rng hz.1

/-- the swap function of equation (5.1) is unique -/
theorem swap_unique {c : ℝ} (hc : 0 ≤ c) {y1 y2 : ℝ → ℝ} (h1 : IsSwap c y1) (h2 : IsSwap c y2) :
    ∀ x, 0 ≤ x → y1 x = y2 x := by
  intro x hx
  set d := fun t => (y1 t - y2 t) ^ 2 with hd
  have anti : AntitoneOn d (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ((h1.1.sub h2.1).pow 2)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (((swap_deriv h1 ht).sub (swap_deriv h2 ht)).pow 2).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      have ht' : (0:ℝ) < t := ht
      have D : HasDerivAt d (((2:ℕ):ℝ) * (y1 t - y2 t) ^ (2-1) *
          (c * g ((1 - y1 t) / (1 + t)) - c * g ((1 - y2 t) / (1 + t)))) t :=
        ((swap_deriv h1 ht).sub (swap_deriv h2 ht)).pow 2
      rw [D.deriv]
      have r1 := (h1.2.1 t ht'.le).2
      have r2 := (h2.2.1 t ht'.le).2
      have key : ∀ a b : ℝ, a < 1 → b < 1 → a ≤ b →
          g ((1 - b) / (1 + t)) ≤ g ((1 - a) / (1 + t)) := fun a b _ hb hab =>
        g_le_g (div_nonneg (by linarith) (by positivity))
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rcases le_total (y1 t) (y2 t) with h | h
      · have := mul_le_mul_of_nonneg_left (key _ _ r1 r2 h) hc
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have := mul_le_mul_of_nonneg_left (key _ _ r2 r1 h) hc
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have d0 : d 0 = 0 := by
    have a := h1.2.2 0 le_rfl
    have b := h2.2.2 0 le_rfl
    simp at a b
    simp [hd, a, b]
  have := anti (show (0:ℝ) ∈ Ici 0 by simp) hx hx
  rw [d0] at this
  have : (y1 x - y2 x) ^ 2 = 0 := le_antisymm this (sq_nonneg _)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

/-! ### The price oracle agrees with Definition 3.5: `P = Y'(0)` for the fee-free swap -/

/-- zero-fee swap of Definition 3.3, pool (1,1) -/
def Y0 (x : ℝ) : ℝ := sSup {y | y ∈ Icc (0:ℝ) 1 ∧ u 1 1 ≤ u (1 + x) (1 - y)}

lemma Y0_eq {x : ℝ} (hx : 0 ≤ x) : Y0 x = Y 1 x := by
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have level : ∀ t, 0 ≤ t → uR (1 + t) (1 - Y 1 t) = uR 1 1 := by
    intro t ht
    have d : ∀ s, 0 ≤ s → HasDerivAt (fun s => uR (1 + s) (1 - Y 1 s)) 0 s := by
      intro s hs
      have hr := (R_range h01 le_rfl hs).1
      have h1 : (0:ℝ) < 1 + s := by linarith
      have a : HasDerivAt (fun s : ℝ => 1 + s) 1 s := (hasDerivAt_id s).const_add 1
      have q : HasDerivAt (fun s => (1 - Y 1 s) / (1 + s))
          (-(R 1 (log (1+s)) + g (R 1 (log (1+s)))) / (1 + s)) s := by
        refine (((hasDerivAt_Y h01 le_rfl hs).const_sub 1).div a h1.ne').congr_deriv ?_
        rw [← ratio_Y (c := 1) hs]
        have := h1.ne'
        field_simp
        ring
      have e : (1 - Y 1 s) / (1 + s) = R 1 (log (1+s)) := ratio_Y hs
      have hH : HasDerivAt H (w (R 1 (log (1+s)))) ((1 - Y 1 s) / (1 + s)) := by
        rw [e]; exact hasDerivAt_H hr
      have := (a.log h1.ne').add (hH.comp (h := fun s => (1 - Y 1 s) / (1 + s)) s q)
      refine this.congr_deriv ?_
      have : R 1 (log (1+s)) + g (R 1 (log (1+s))) ≠ 0 := (add_pos hr (g_pos hr)).ne'
      have := h1.ne'
      unfold w; field_simp; ring
    have := constant_of_has_deriv_right_zero (a := 0) (b := t)
      (f := fun s => uR (1 + s) (1 - Y 1 s))
      (fun s hs => (d s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (d s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simpa [Y_zero h01 le_rfl] using this
  have hr := Y_range h01 le_rfl hx
  have u11 : u 1 1 = (uR 1 1 : EReal) := if_pos ⟨one_pos, one_pos⟩
  have h1x : (0:ℝ) < 1 + x := by linarith
  have mem : Y 1 x ∈ {y | y ∈ Icc (0:ℝ) 1 ∧ u 1 1 ≤ u (1 + x) (1 - y)} := by
    refine ⟨⟨hr.1, hr.2.le⟩, ?_⟩
    rw [u11, show u (1+x) (1 - Y 1 x) = (uR (1+x) (1 - Y 1 x) : EReal) from
      if_pos ⟨h1x, by linarith [hr.2]⟩, level x hx]
  have ub : ∀ y ∈ {y | y ∈ Icc (0:ℝ) 1 ∧ u 1 1 ≤ u (1 + x) (1 - y)}, y ≤ Y 1 x := by
    rintro y ⟨_, hu⟩
    by_contra h
    push Not at h
    by_cases hy1 : y < 1
    · rw [u11, show u (1+x) (1 - y) = (uR (1+x) (1 - y) : EReal) from
        if_pos ⟨h1x, by linarith⟩, EReal.coe_le_coe_iff, ← level x hx] at hu
      have sm : StrictMonoOn (fun t => uR (1+x) t) (Ioi 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
          (fun t ht => (hasDerivAt_uB h1x ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
        rw [interior_Ioi] at ht
        rw [(hasDerivAt_uB h1x ht).deriv]
        exact div_pos one_pos (D_pos h1x ht)
      have := sm (show (0:ℝ) < 1 - y by linarith) (show (0:ℝ) < 1 - Y 1 x by linarith [hr.2])
        (sub_lt_sub_left h 1)
      exact absurd hu (not_le.2 this)
    · have : u (1+x) (1 - y) = ⊥ := if_neg (fun h => hy1 (by linarith [h.2]))
      rw [this, u11] at hu
      exact absurd hu (not_le.2 (EReal.bot_lt_coe _))
  exact le_antisymm (csSup_le ⟨_, mem⟩ ub) (le_csSup ⟨_, ub⟩ mem)

/-- `P(1,1) = Y'(0)` (right derivative), so `P` is the pricing oracle of Definition 3.5 -/
theorem P_is_oracle : HasDerivWithinAt Y0 (P 1 1) (Ici 0) 0 := by
  have h := (hasDerivAt_Y (c := 1) zero_le_one le_rfl (x := 0) le_rfl).hasDerivWithinAt (s := Ici 0)
  have hR : R 1 (log (1 + 0)) = 1 := by
    have := R_T (c := 1) zero_le_one le_rfl (r := 1) ⟨one_pos, by norm_num⟩
    rw [T_one] at this; simpa using this
  rw [hR, one_mul] at h
  have e : P 1 1 = g 1 := by rw [P_eq one_pos one_pos, div_one]
  rw [e]
  exact h.congr (fun t ht => Y0_eq ht) (Y0_eq le_rfl)

/-! ### Divergence loss -/

/-- Definition 5.3, branch `p ≤ P(a,b)`; `x` is the swap size `x_p` -/
def Δ (a b α β p x : ℝ) (y : ℝ → ℝ) : ℝ :=
  (p * α + β) - (P a b * α + β) / (P a b * (a + α) + (b + β)) *
    (p * (a + α + x) + (b + β - y x))

lemma Δ_half {p x : ℝ} {y : ℝ → ℝ} : Δ (1/2) (1/2) (1/2) (1/2) p x y = (y x - p * x) / 2 := by
  have e : P (1/2) (1/2) = g 1 := by
    rw [P_eq (by norm_num) (by norm_num)]; norm_num
  have h : g 1 + 1 ≠ 0 := by have := g_pos one_pos; positivity
  unfold Δ
  rw [e]
  have : (g 1 * (1/2) + 1/2) / (g 1 * (1/2 + 1/2) + (1/2 + 1/2)) = 1/2 := by
    rw [show g 1 * (1/2 + 1/2) + (1/2 + 1/2) = g 1 + 1 by ring, div_eq_iff h]; ring
  rw [this]; ring

/-- the swap size that moves the ratio to `r` -/
def xr (r : ℝ) : ℝ := exp (T (1/2) r) - 1

lemma xr_props {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < xr r ∧ R (1/2) (log (1 + xr r)) = r := by
  have hT : 0 < T (1/2) r := by
    have := T_anti (c := 1/2) (by norm_num) hr (show (1:ℝ) ∈ Ioi 0 by norm_num) hr1
    rwa [T_one] at this
  constructor
  · have := one_lt_exp_iff.2 hT
    unfold xr; linarith
  · unfold xr
    rw [add_sub_cancel, log_exp]
    exact R_T (by norm_num) (by norm_num) ⟨hr, by linarith⟩

lemma Y_at {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Y (1/2) (xr r) - g r * xr r = (1 + g r) - exp (T (1/2) r) * (r + g r) := by
  unfold Y
  rw [(xr_props hr hr1).2]
  unfold xr; ring

lemma T_half : exp (T (1/2) (1/2)) < (1 + g (1/2)) / (1/2 + g (1/2)) := by
  have hc : (0:ℝ) ≤ 1/2 := by norm_num
  have s : ∀ a b : ℝ, 0 < a → a ≤ b → T (1/2) a - T (1/2) b
      ≤ log ((b + 1/2 * g a) / (a + 1/2 * g a)) := fun a b ha hab => T_upper hc ha hab
  have h1 := s (1/2) (3/5) (by norm_num) (by norm_num)
  have h2 := s (3/5) (7/10) (by norm_num) (by norm_num)
  have h3 := s (7/10) (4/5) (by norm_num) (by norm_num)
  have h4 := s (4/5) (9/10) (by norm_num) (by norm_num)
  have h5 := s (9/10) 1 (by norm_num) (by norm_num)
  rw [T_one] at h5
  have pos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (b + 1/2 * g a) / (a + 1/2 * g a) := by
    intro a b ha hb
    have := g_pos ha
    positivity
  have p1 := pos (1/2) (3/5) (by norm_num) (by norm_num)
  have p2 := pos (3/5) (7/10) (by norm_num) (by norm_num)
  have p3 := pos (7/10) (4/5) (by norm_num) (by norm_num)
  have p4 := pos (4/5) (9/10) (by norm_num) (by norm_num)
  have p5 := pos (9/10) 1 (by norm_num) (by norm_num)
  have sum : T (1/2) (1/2) ≤ log (
      ((3/5) + 1/2 * g (1/2)) / ((1/2) + 1/2 * g (1/2)) *
      (((7/10) + 1/2 * g (3/5)) / ((3/5) + 1/2 * g (3/5))) *
      (((4/5) + 1/2 * g (7/10)) / ((7/10) + 1/2 * g (7/10))) *
      (((9/10) + 1/2 * g (4/5)) / ((4/5) + 1/2 * g (4/5))) *
      ((1 + 1/2 * g (9/10)) / ((9/10) + 1/2 * g (9/10)))) := by
    rw [log_mul (mul_pos (mul_pos (mul_pos p1 p2) p3) p4).ne' p5.ne',
      log_mul (mul_pos (mul_pos p1 p2) p3).ne' p4.ne', log_mul (mul_pos p1 p2).ne' p3.ne',
      log_mul p1.ne' p2.ne']
    linarith
  refine lt_of_le_of_lt ((exp_le_exp.2 sum).trans_eq (exp_log ?_)) ?_
  · exact mul_pos (mul_pos (mul_pos (mul_pos p1 p2) p3) p4) p5
  · norm_num [g]

lemma T_cent : (1 + g (1/100)) / (1/100 + g (1/100)) < exp (T (1/2) (1/100)) := by
  have hc : (0:ℝ) ≤ 1/2 := by norm_num
  have s : ∀ a b : ℝ, 0 < a → a ≤ b →
      log ((b + 1/2 * g b) / (a + 1/2 * g b)) ≤ T (1/2) a - T (1/2) b :=
    fun a b ha hab => T_lower hc ha hab
  have h1 := s (1/100) (3/10) (by norm_num) (by norm_num)
  have h2 := s (3/10) (9/20) (by norm_num) (by norm_num)
  have h3 := s (9/20) (1/2) (by norm_num) (by norm_num)
  have h4 := s (1/2) (3/5) (by norm_num) (by norm_num)
  have h5 := s (3/5) (7/10) (by norm_num) (by norm_num)
  have h6 := s (7/10) (4/5) (by norm_num) (by norm_num)
  have h7 := s (4/5) (9/10) (by norm_num) (by norm_num)
  have h8 := s (9/10) 1 (by norm_num) (by norm_num)
  rw [T_one] at h8
  have pos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (b + 1/2 * g b) / (a + 1/2 * g b) := by
    intro a b ha hb
    have := g_pos hb
    positivity
  have p1 := pos (1/100) (3/10) (by norm_num) (by norm_num)
  have p2 := pos (3/10) (9/20) (by norm_num) (by norm_num)
  have p3 := pos (9/20) (1/2) (by norm_num) (by norm_num)
  have p4 := pos (1/2) (3/5) (by norm_num) (by norm_num)
  have p5 := pos (3/5) (7/10) (by norm_num) (by norm_num)
  have p6 := pos (7/10) (4/5) (by norm_num) (by norm_num)
  have p7 := pos (4/5) (9/10) (by norm_num) (by norm_num)
  have p8 := pos (9/10) 1 (by norm_num) (by norm_num)
  have m2 := mul_pos p1 p2
  have m3 := mul_pos m2 p3
  have m4 := mul_pos m3 p4
  have m5 := mul_pos m4 p5
  have m6 := mul_pos m5 p6
  have m7 := mul_pos m6 p7
  have m8 := mul_pos m7 p8
  have sum : log (
      ((3/10) + 1/2 * g (3/10)) / ((1/100) + 1/2 * g (3/10)) *
      (((9/20) + 1/2 * g (9/20)) / ((3/10) + 1/2 * g (9/20))) *
      (((1/2) + 1/2 * g (1/2)) / ((9/20) + 1/2 * g (1/2))) *
      (((3/5) + 1/2 * g (3/5)) / ((1/2) + 1/2 * g (3/5))) *
      (((7/10) + 1/2 * g (7/10)) / ((3/5) + 1/2 * g (7/10))) *
      (((4/5) + 1/2 * g (4/5)) / ((7/10) + 1/2 * g (4/5))) *
      (((9/10) + 1/2 * g (9/10)) / ((4/5) + 1/2 * g (9/10))) *
      ((1 + 1/2 * g 1) / ((9/10) + 1/2 * g 1))) ≤ T (1/2) (1/100) := by
    rw [log_mul m7.ne' p8.ne', log_mul m6.ne' p7.ne', log_mul m5.ne' p6.ne',
      log_mul m4.ne' p5.ne', log_mul m3.ne' p4.ne', log_mul m2.ne' p3.ne', log_mul p1.ne' p2.ne']
    linarith
  refine lt_of_lt_of_le ?_ ((exp_log m8).symm.trans_le (exp_le_exp.2 sum))
  norm_num [g]

/-! ### The conjecture and its refutation -/

/-- Assumption 5.1 and (SI), for the utility `u` with its partial derivatives `uA`, `uB`. -/
def Admissible : Prop :=
  -- (UfB)
  ((∀ x y : ℝ, u x 0 = ⊥ ∧ u 0 y = ⊥) ∧ ∀ x y : ℝ, 0 < x → 0 < y → ⊥ < u x y) ∧
  -- (QC) on the closed quadrant
  (∀ x1 y1 x2 y2 a b : ℝ, 0 ≤ x1 ∧ 0 ≤ y1 → 0 ≤ x2 ∧ 0 ≤ y2 → 0 ≤ a → 0 ≤ b → a + b = 1 →
    min (u x1 y1) (u x2 y2) ≤ u (a * x1 + b * x2) (a * y1 + b * y2)) ∧
  -- (SI)
  (∀ x y x' y' t : ℝ, 0 ≤ t → u x' y' ≤ u x y → u (t * x') (t * y') ≤ u (t * x) (t * y)) ∧
  -- differentiable, with partial derivatives uA, uB
  (∀ x y : ℝ, 0 < x → 0 < y → DifferentiableAt ℝ (fun z : ℝ × ℝ => uR z.1 z.2) (x, y) ∧
    HasDerivAt (fun t => uR t y) (uA x y) x ∧ HasDerivAt (fun t => uR x t) (uB x y) y) ∧
  -- (I+)
  (∀ x y : ℝ, 0 < x → 0 < y →
    Tendsto (fun t => uA t y) atTop (𝓝 0) ∧ Tendsto (fun t => uB x t) atTop (𝓝 0) ∧
    (∃ L, 0 < L ∧ Tendsto (fun t => uB t y) atTop (𝓝 L)) ∧
    (∃ L, 0 < L ∧ Tendsto (fun t => uA x t) atTop (𝓝 L)) ∧
    Tendsto (fun t => uA t y) (𝓝[>] 0) atTop ∧ Tendsto (fun t => uB x t) (𝓝[>] 0) atTop ∧
    (∃ L, Tendsto (fun t => uB t y) (𝓝[>] 0) (𝓝 L)) ∧
    (∃ L, Tendsto (fun t => uA x t) (𝓝[>] 0) (𝓝 L))) ∧
  -- (SC)
  ContDiffOn ℝ 2 (fun z : ℝ × ℝ => uR z.1 z.2) (Ioi 0 ×ˢ Ioi 0) ∧
  (∀ x y : ℝ, 0 < x → 0 < y → 0 < uA x y ∧ 0 < uB x y ∧ ∃ uAA uAB uBB : ℝ,
    HasDerivAt (fun t => uA t y) uAA x ∧ HasDerivAt (fun t => uA x t) uAB y ∧
    HasDerivAt (fun t => uB t y) uAB x ∧ HasDerivAt (fun t => uB x t) uBB y ∧
    uB x y * uAA ≤ uA x y * uAB ∧ uA x y * uBB ≤ uB x y * uAB)

theorem admissible : Admissible := by
  refine ⟨UfB, QC, SI, fun x y hx hy =>
    ⟨differentiable_u hx hy, hasDerivAt_uA hx hy, hasDerivAt_uB hx hy⟩,
    fun x y hx hy => ?_, C2, fun x y hx hy => SC hx hy⟩
  obtain ⟨a1, a2, a3⟩ := lim_x_top hx hy
  obtain ⟨b1, b2, b3⟩ := lim_y_top hx
  obtain ⟨c1, c2⟩ := lim_x_zero hy
  obtain ⟨d1, d2⟩ := lim_y_zero hx
  exact ⟨a1, b1, ⟨_, a3, a2⟩, ⟨_, b3, b2⟩, c1, d1, ⟨_, c2⟩, ⟨_, d2⟩⟩

/-- **Remark 20 is false.** The AMM `u` satisfies (UfB), (QC), (SI), (I+), (SC); the fee is
γ = 1/2; the reserves are a = b = 1/2 and the added liquidity α = β = 1/2 (δ = 1).
`y` is the unique solution of (5.1). There are two prices `pB < pA < P(a,b)`, each reached by a
swap `x_p > 0`, with divergence loss POSITIVE at `pA` and NEGATIVE at the lower price `pB`. -/
theorem divergence_loss_changes_sign_twice :
    Admissible ∧
    P (1/2 + 1/2) (1/2 + 1/2) = P (1/2) (1/2) ∧
    ∃ y : ℝ → ℝ, IsSwap (1 - 1/2) y ∧ (∀ y', IsSwap (1 - 1/2) y' → ∀ x, 0 ≤ x → y' x = y x) ∧
    ∃ pA pB xA xB : ℝ, 0 < pB ∧ pB < pA ∧ pA < P (1/2) (1/2) ∧ 0 < xA ∧ 0 < xB ∧
      pA = P (1/2 + 1/2 + xA) (1/2 + 1/2 - y xA) ∧
      pB = P (1/2 + 1/2 + xB) (1/2 + 1/2 - y xB) ∧
      0 < Δ (1/2) (1/2) (1/2) (1/2) pA xA y ∧
      Δ (1/2) (1/2) (1/2) (1/2) pB xB y < 0 := by
  have e1 : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have e2 : (1:ℝ) - 1/2 = 1/2 := by norm_num
  rw [e1, e2]
  have h0 : (0:ℝ) ≤ 1/2 := by norm_num
  have h1 : (1:ℝ)/2 ≤ 1 := by norm_num
  have P1 : P (1/2) (1/2) = g 1 := by rw [P_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨admissible, by rw [P1, P_eq one_pos one_pos, div_one], Y (1/2), swap_exists h0 h1,
    fun y' hy' x hx => swap_unique h0 hy' (swap_exists h0 h1) x hx, ?_⟩
  have A := xr_props (r := 1/2) (by norm_num) (by norm_num)
  have B := xr_props (r := 1/100) (by norm_num) (by norm_num)
  refine ⟨g (1/2), g (1/100), xr (1/2), xr (1/100), g_pos (by norm_num), by norm_num [g],
    by rw [P1]; norm_num [g], A.1, B.1, ?_, ?_, ?_, ?_⟩
  · rw [P_along h0 h1 A.1.le, A.2]
  · rw [P_along h0 h1 B.1.le, B.2]
  · rw [Δ_half]
    apply div_pos _ two_pos
    rw [Y_at (by norm_num) (by norm_num), sub_pos]
    have hp : (0:ℝ) < 1/2 + g (1/2) := by
      have := g_pos (r := 1/2) (by norm_num); linarith
    exact (lt_div_iff₀ hp).1 T_half
  · rw [Δ_half]
    apply div_neg_of_neg_of_pos _ two_pos
    rw [Y_at (by norm_num) (by norm_num), sub_neg]
    have hp : (0:ℝ) < 1/100 + g (1/100) := by
      have := g_pos (r := 1/100) (by norm_num); linarith
    exact (div_lt_iff₀ hp).1 T_cent

/-- No threshold `p_*` exists with Δ < 0 on `(p_*, P(a,b))` and Δ > 0 below `p_*`. -/
theorem remark20_false :
    Admissible ∧ ∃ y : ℝ → ℝ, IsSwap (1 - 1/2) y ∧
    ¬ ∃ plo : ℝ, plo < P (1/2) (1/2) ∧
      (∀ p x, 0 < x → p = P (1/2 + 1/2 + x) (1/2 + 1/2 - y x) → plo < p → p < P (1/2) (1/2) →
        Δ (1/2) (1/2) (1/2) (1/2) p x y < 0) ∧
      (∀ p x, 0 < x → p = P (1/2 + 1/2 + x) (1/2 + 1/2 - y x) → 0 < p → p < plo →
        0 < Δ (1/2) (1/2) (1/2) (1/2) p x y) := by
  obtain ⟨adm, _, y, hy, _, pA, pB, xA, xB, pB0, hBA, hA, xA0, xB0, eA, eB, dA, dB⟩ :=
    divergence_loss_changes_sign_twice
  refine ⟨adm, y, hy, ?_⟩
  rintro ⟨plo, _, inside, outside⟩
  have hlo : plo ≤ pB := by
    by_contra h
    exact absurd (outside pB xB xB0 eB pB0 (not_le.1 h)) (not_lt.2 dB.le)
  exact absurd (inside pA xA xA0 eA (hlo.trans_lt hBA) hA) (not_lt.2 dA.le)

end BF

#print axioms BF.remark20_false
#print axioms BF.divergence_loss_changes_sign_twice
#print axioms BF.P_is_oracle
