import KV.Dictionary

/-!
# From `(X, w)` to `(q, F)`: smoothness, the two equations, and limits

`inv w` is the inverse of `w` on `(0, ∞)`; `qOf`, `FOf` are the functions of the print. `dict` collects
their values at `v = w y`, and `tendsto_zero`, `tendsto_top` carry limits over.
-/

open Filter Topology Set

set_option linter.unusedSectionVars false

noncomputable section

namespace KV

namespace Params
variable {p : Params}

/-- The inverse of `w`. -/
def inv (w : ℝ → ℝ) : ℝ → ℝ := Function.invFun w

/-- `q(v) = e^{y(v)} v^γ`. -/
def qOf (p : Params) (w : ℝ → ℝ) (v : ℝ) : ℝ := Real.exp (inv w v) * v ^ p.γ

/-- `F(v) = -α (X(y(v)) - v) - y(v)`. -/
def FOf (p : Params) (X w : ℝ → ℝ) (v : ℝ) : ℝ := -p.α * (X (inv w v) - v) - inv w v

section
variable {X w : ℝ → ℝ} (hw : p.IsW X w)
include hw

lemma w_anti : StrictAnti w := (p.w_strictAnti_bij hw).1

lemma w_inv {v : ℝ} (hv : 0 < v) : w (inv w v) = v := by
  have : v ∈ range w := by rw [(p.w_strictAnti_bij hw).2]; exact hv
  exact Function.invFun_eq this

lemma inv_w (y : ℝ) : inv w (w y) = y := Function.leftInverse_invFun (w_anti hw).injective y

lemma lt_inv {v m : ℝ} (hv : 0 < v) (h : v < w m) : m < inv w v := by
  rw [← w_inv hw hv] at h; exact (w_anti hw).lt_iff_gt.mp h

lemma inv_lt {v m : ℝ} (hv : 0 < v) (h : w m < v) : inv w v < m := by
  rw [← w_inv hw hv] at h; exact (w_anti hw).lt_iff_gt.mp h

lemma continuousAt_inv {v : ℝ} (hv : 0 < v) : ContinuousAt (inv w) v := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : v < w (inv w v - ε) := by
    conv_lhs => rw [← w_inv hw hv]
    exact w_anti hw (by linarith)
  have h2 : w (inv w v + ε) < v := by
    conv_rhs => rw [← w_inv hw hv]
    exact w_anti hw (by linarith)
  filter_upwards [Ioo_mem_nhds h2 h1] with u hu
  have hu0 : 0 < u := (hw.w_pos _).trans hu.1
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [lt_inv hw hu0 hu.2]
  · linarith [inv_lt hw hu0 hu.1]

lemma hasDerivAt_w (y : ℝ) : HasDerivAt w (deriv w y) y :=
  (hw.smooth.differentiable (by norm_num) y).hasDerivAt

lemma hasDerivAt_inv {v : ℝ} (hv : 0 < v) :
    HasDerivAt (inv w) (1 / deriv w (inv w v)) v := by
  rw [one_div]
  refine HasDerivAt.of_local_left_inverse (continuousAt_inv hw hv) (hasDerivAt_w hw _)
    (hw.w'_neg _).ne ?_
  filter_upwards [lt_mem_nhds hv] with u hu using w_inv hw hu

lemma contDiff_dw : ContDiff ℝ 2 (deriv w) := by
  have h := hw.smooth
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] at h
  exact (contDiff_succ_iff_deriv.mp h).2.2

lemma hasDerivAt_dw (y : ℝ) : HasDerivAt (deriv w) (deriv (deriv w) y) y :=
  ((contDiff_dw hw).differentiable (by norm_num) y).hasDerivAt

lemma contDiffOn_inv : ContDiffOn ℝ 2 (inv w) (Ioi 0) := by
  have hd : ∀ v ∈ Ioi (0 : ℝ), deriv (inv w) v = 1 / deriv w (inv w v) := fun v hv =>
    (hasDerivAt_inv hw hv).deriv
  have step : ∀ n : ℕ, n ≤ 2 → ContDiffOn ℝ n (inv w) (Ioi 0) →
      ContDiffOn ℝ (n + 1 : ℕ) (inv w) (Ioi 0) := by
    intro n hn h
    push_cast
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
      ⟨fun v hv => (hasDerivAt_inv hw hv).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ hd
    have h2 : ContDiff ℝ n (deriv w) := (contDiff_dw hw).of_le (by exact_mod_cast hn)
    exact contDiffOn_const.div (h2.comp_contDiffOn h) fun v _ => (hw.w'_neg _).ne
  have h0 : ContDiffOn ℝ (0 : ℕ) (inv w) (Ioi 0) :=
    contDiffOn_zero.mpr fun v hv => (continuousAt_inv hw hv).continuousWithinAt
  exact_mod_cast step 1 (by norm_num) (step 0 (by norm_num) h0)

/-- Limits at `0⁺` are limits as `y → +∞`. -/
lemma tendsto_zero {g : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto (fun y => g (w y)) atTop l) :
    Tendsto g (𝓝[>] 0) l := by
  have h1 : Tendsto (inv w) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [Ioo_mem_nhdsGT (hw.w_pos m)] with v hv using (lt_inv hw hv.1 hv.2).le
  refine (h.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  simp only [Function.comp, w_inv hw hv]

/-- Limits at `+∞` are limits as `y → -∞`. -/
lemma tendsto_top {g : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto (fun y => g (w y)) atBot l) :
    Tendsto g atTop l := by
  have h1 : Tendsto (inv w) atTop atBot := by
    refine tendsto_atBot.mpr fun m => ?_
    filter_upwards [eventually_gt_atTop (w m)] with v hv
    exact (inv_lt hw ((hw.w_pos m).trans hv) hv).le
  refine (h.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  simp only [Function.comp, w_inv hw hv]

lemma A_eq {v : ℝ} (hv : 0 < v) : p.A (p.qOf w) v = -1 / deriv w (inv w v) :=
  p.deriv_qOf_and_A (w := w) (y := inv w) hv (hasDerivAt_inv hw hv) (hw.w'_neg _).ne

lemma deriv_A_eq {v : ℝ} (hv : 0 < v) :
    deriv (p.A (p.qOf w)) v = deriv (deriv w) (inv w v) / deriv w (inv w v) ^ 3 := by
  have hev : p.A (p.qOf w) =ᶠ[𝓝 v] fun v => -1 / deriv w (inv w v) := by
    filter_upwards [lt_mem_nhds hv] with u hu using A_eq hw hu
  rw [hev.deriv_eq]
  have hn := (hw.w'_neg (inv w v)).ne
  have h1 := (hasDerivAt_const v (-1 : ℝ)).div
    ((hasDerivAt_dw hw (inv w v)).comp v (hasDerivAt_inv hw hv)) hn
  refine (h1.congr_deriv ?_).deriv
  simp only [Function.comp]
  field_simp; ring

lemma q_rpow {v : ℝ} (hv : 0 < v) :
    (p.qOf w v) ^ (-1 / p.γ) = Real.exp (-inv w v / p.γ) / v := p.qOf_rpow (inv w) hv

variable (hX : p.IsX X)
include hX

lemma hasDerivAt_X (y : ℝ) : HasDerivAt X (deriv X y) y :=
  (hX.smooth.differentiable (by norm_num) y).hasDerivAt

lemma hasDerivAt_dX (y : ℝ) : HasDerivAt (deriv X) (deriv (deriv X) y) y := by
  have h := hX.smooth
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] at h
  exact ((contDiff_succ_iff_deriv.mp h).2.2.differentiable (by norm_num) y).hasDerivAt

lemma dF_eq {v : ℝ} (hv : 0 < v) :
    deriv (p.FOf X w) v = -1 / deriv w (inv w v)
      * (1 + p.α * (deriv X (inv w v) - deriv w (inv w v))) := by
  have hn := (hw.w'_neg (inv w v)).ne
  have hi := hasDerivAt_inv hw hv
  have h1 := ((((hasDerivAt_X hw hX (inv w v)).comp v hi).sub (hasDerivAt_id v)).const_mul
    (-p.α)).sub hi
  refine (h1.congr_deriv ?_).deriv
  field_simp; ring

lemma ddF_eq {v : ℝ} (hv : 0 < v) :
    deriv (deriv (p.FOf X w)) v =
      (-p.α * (deriv (deriv X) (inv w v) - deriv (deriv w) (inv w v)) * deriv w (inv w v)
        + (1 + p.α * (deriv X (inv w v) - deriv w (inv w v))) * deriv (deriv w) (inv w v))
        / deriv w (inv w v) ^ 3 := by
  have hev : deriv (p.FOf X w) =ᶠ[𝓝 v] fun v => -1 / deriv w (inv w v)
      * (1 + p.α * (deriv X (inv w v) - deriv w (inv w v))) := by
    filter_upwards [lt_mem_nhds hv] with u hu using dF_eq hw hX hu
  rw [hev.deriv_eq]
  have hn := (hw.w'_neg (inv w v)).ne
  have hi := hasDerivAt_inv hw hv
  have hdw := (hasDerivAt_dw hw (inv w v)).comp v hi
  have hdX := (hasDerivAt_dX hw hX (inv w v)).comp v hi
  have h1 := ((hasDerivAt_const v (-1 : ℝ)).div hdw hn).mul
    (((hdX.sub hdw).const_mul p.α).const_add 1)
  refine (h1.congr_deriv ?_).deriv
  simp only [Function.comp, Pi.sub_apply, Pi.div_apply]
  field_simp; ring

lemma qOf_smooth : ContDiffOn ℝ 2 (p.qOf w) (Ioi 0) :=
  (Real.contDiff_exp.comp_contDiffOn (contDiffOn_inv hw)).mul
    (contDiffOn_id.rpow_const_of_ne fun _ hv => (ne_of_gt hv))

lemma FOf_smooth : ContDiffOn ℝ 2 (p.FOf X w) (Ioi 0) :=
  (contDiffOn_const.mul (((hX.smooth.of_le (by norm_num)).comp_contDiffOn
    (contDiffOn_inv hw)).sub contDiffOn_id)).sub (contDiffOn_inv hw)

lemma den_pos {v : ℝ} (hv : 0 < v) :
    0 < p.α + p.A (p.qOf w) v - deriv (p.FOf X w) v := by
  rw [A_eq hw hv, dF_eq hw hX hv]
  exact p.dict_denom_pos _ _ (hw.w'_neg _) (hX.X'_neg _)

lemma eq26 {v : ℝ} (hv : 0 < v) : p.Eq26 (p.qOf w) (p.FOf X w) v := by
  unfold Eq26
  rw [q_rpow hw hv, A_eq hw hv, deriv_A_eq hw hv, dF_eq hw hX hv]
  have hW := hw.eqW (inv w v)
  unfold EqW bfun at hW
  rw [w_inv hw hv] at hW
  exact p.dict_eq26_of_eqW (inv w v) v _ _ _ hv.ne' (hw.w'_neg _).ne (hX.X'_neg _).ne hW

lemma eq27 {v : ℝ} (hv : 0 < v) : p.Eq27 (p.qOf w) (p.FOf X w) v := by
  unfold Eq27
  rw [q_rpow hw hv, A_eq hw hv, ddF_eq hw hX hv, dF_eq hw hX hv]
  have hW := hw.eqW (inv w v)
  unfold EqW bfun at hW
  rw [w_inv hw hv] at hW
  exact p.dict_eq27_of_eqXW (inv w v) v _ _ _ _ _ hv.ne' (hw.w'_neg _).ne (hX.X'_neg _).ne hW
    (hX.eqX (inv w v))

/-- `A(v) v = R(y)` at `v = w y`. -/
lemma A_mul (y : ℝ) : p.A (p.qOf w) (w y) * w y = Rfun w y := by
  rw [A_eq hw (hw.w_pos y), inv_w hw]; unfold Rfun; ring

/-- `q = T^γ` at `v = w y`. -/
lemma q_eq_T (y : ℝ) : p.qOf w (w y) = p.Tfun w y ^ p.γ := by
  unfold qOf Tfun
  rw [inv_w hw, Real.mul_rpow (Real.exp_pos _).le (hw.w_pos y).le, ← Real.exp_mul,
    div_mul_cancel₀ _ p.γ_pos.ne']

lemma F_eq (y : ℝ) : p.FOf X w (w y) = -p.α * (X y - w y) - y := by
  unfold FOf; rw [inv_w hw]

end

end Params

end KV
