import KV.Main

/-!
# `F' > 0` for every `γ`

In `y`, `f = α (w - X) - y` satisfies `b f'' + (b + ρ - r) f' - r f = g₀` with `g₀` strictly
increasing, since `P = -X'` falls and `P > 1/α`. The two-point lemma with the level `-g₀/r` gives
`f' ≤ 0`, a tangent point is excluded by `g₀' > 0`, and `F'(w) = f'/w'`.
-/

open Filter Topology Set

noncomputable section

namespace KV
namespace Params
variable {p : Params} {X w : ℝ → ℝ}

/-- The right side, `-(ρ - r) + α c₀ + b (2 α P - 1)`. -/
def g0 (p : Params) (X : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(p.ρ - p.r) + p.α * p.c0 + p.S / 2 * (p.α ^ 2 - (p.α - 1 / (-deriv X y)) ^ 2)

/-- `f'` and `f''`. -/
def f1 (p : Params) (X w : ℝ → ℝ) (y : ℝ) : ℝ := p.α * (deriv w y - deriv X y) - 1
def f2 (p : Params) (X w : ℝ → ℝ) (y : ℝ) : ℝ :=
  (p.g0 X y + p.r * p.FOf X w (w y) - (p.bfun X y + (p.ρ - p.r)) * p.f1 X w y) / p.bfun X y

section
variable (hX : p.IsX X)
include hX

lemma invP (y : ℝ) : 0 < 1 / (-deriv X y) ∧ 1 / (-deriv X y) < p.α := by
  have h1 := hX.P_pos y
  have h2 := hX.P_gt y
  have ha := p.α_pos
  refine ⟨one_div_pos.mpr h1, ?_⟩
  rw [div_lt_iff₀ ha] at h2
  rw [div_lt_iff₀ h1]; linarith

lemma g0_mono : StrictMono (p.g0 X) := by
  intro a b hab
  have h1 : 1 / (-deriv X a) < 1 / (-deriv X b) :=
    one_div_lt_one_div_of_lt (hX.P_pos b) (hX.P_anti hab)
  have h2 := (invP hX b).2
  have h3 : (p.α - 1 / (-deriv X b)) ^ 2 < (p.α - 1 / (-deriv X a)) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have := mul_lt_mul_of_pos_left h3 (half_pos p.S_pos)
  unfold g0
  linarith

lemma g0_lt (y : ℝ) : p.g0 X y < -(p.ρ - p.r) + p.α * p.c0 + p.S / 2 * p.α ^ 2 := by
  have h2 := (invP hX y).2
  have : 0 < p.S / 2 * (p.α - 1 / (-deriv X y)) ^ 2 :=
    mul_pos (half_pos p.S_pos) (pow_pos (by linarith) 2)
  unfold g0; linarith

lemma g0_gt (y : ℝ) : -(p.ρ - p.r) + p.α * p.c0 < p.g0 X y := by
  obtain ⟨h1, h2⟩ := invP hX y
  have h3 : (p.α - 1 / (-deriv X y)) ^ 2 < p.α ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have : 0 < p.S / 2 * (p.α ^ 2 - (p.α - 1 / (-deriv X y)) ^ 2) :=
    mul_pos (half_pos p.S_pos) (by linarith)
  unfold g0; linarith

lemma dg0 (y : ℝ) : ∃ c, 0 < c ∧ HasDerivAt (p.g0 X) c y := by
  have hP := hX.P_pos y
  have h1 : HasDerivAt (deriv X) (deriv (deriv X) y) y :=
    (hX.dX_cd.differentiable (by norm_num) y).hasDerivAt
  have h2 := ((((((hasDerivAt_const y (1 : ℝ)).div h1.neg hP.ne').const_sub p.α).pow 2).const_sub
    (p.α ^ 2)).const_mul (p.S / 2)).const_add (-(p.ρ - p.r) + p.α * p.c0)
  refine ⟨_, ?_, h2.congr_deriv (g' := p.S * (p.α - 1 / (-deriv X y))
    * (deriv (deriv X) y / (-deriv X y) ^ 2)) ?_⟩
  · exact mul_pos (mul_pos p.S_pos (by linarith [(invP hX y).2]))
      (div_pos (hX.X''_pos y) (pow_pos hP 2))
  · simp only [Pi.neg_apply, Pi.div_apply]
    ring

variable (hw : p.IsW X w)
include hw

lemma df (y : ℝ) : HasDerivAt (fun y => p.FOf X w (w y)) (p.f1 X w y) y := by
  have e : (fun y => p.FOf X w (w y)) = fun y => -p.α * (X y - w y) - y :=
    funext fun y => F_eq hw hX y
  rw [e]
  refine ((((hasDerivAt_X hw hX y).sub
    (hw.smooth.differentiable (by norm_num) y).hasDerivAt).const_mul (-p.α)).sub
    (hasDerivAt_id y)).congr_deriv ?_
  unfold f1; ring

lemma ddf (y : ℝ) : HasDerivAt (p.f1 X w) (p.f2 X w y) y := by
  refine ((((hasDerivAt_dw hw y).sub (hasDerivAt_dX hw hX y)).const_mul p.α).sub_const 1
    ).congr_deriv ?_
  have hb := (hX.b_pos y).ne'
  have hP := (hX.X'_neg y).ne
  have ha := p.α_pos.ne'
  have h1 := hw.eqW y
  have h2 := hX.eqX y
  unfold f2
  rw [eq_div_iff hb, F_eq hw hX y]
  have e1 : p.S / 2 * (deriv (deriv X) y - deriv X y) / (deriv X y) ^ 2
      = p.bfun X y * (deriv (deriv X) y - deriv X y) := by unfold bfun; field_simp
  have e2 : p.S / 2 * (p.α ^ 2 - (p.α - 1 / (-deriv X y)) ^ 2)
      = p.bfun X y * (2 * p.α * (-deriv X y) - 1) := by unfold bfun; field_simp; ring
  have e3 : p.α * (p.r / p.α * y) = p.r * y := by field_simp
  unfold EqW at h1
  unfold EqX Csrc at h2
  rw [e1] at h2
  unfold g0 f1
  rw [e2]
  linear_combination p.α * h1 - p.α * h2 - e3

/-- `f''' > 0` where `f' = f'' = 0`. -/
lemma dddf {y : ℝ} (h1 : p.f1 X w y = 0) (h2 : p.f2 X w y = 0) :
    ∃ c, 0 < c ∧ HasDerivAt (p.f2 X w) c y := by
  obtain ⟨c, hc, hg⟩ := dg0 hX y
  have hb := hX.b_pos y
  have hB := (hX.b_cd.differentiable (by norm_num) y).hasDerivAt
  have hf1 := ddf hX hw y
  have hf := df hX hw y
  rw [h2] at hf1
  rw [h1] at hf
  have hn : p.g0 X y + p.r * p.FOf X w (w y) - (p.bfun X y + (p.ρ - p.r)) * p.f1 X w y = 0 :=
    (div_eq_zero_iff.mp h2).resolve_right hb.ne'
  refine ⟨c / p.bfun X y, div_pos hc hb, ((((hg.add (hf.const_mul p.r)).sub
    ((hB.add_const (p.ρ - p.r)).mul hf1)).div hB hb.ne')).congr_deriv ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [hn, h1]
  field_simp
  ring

lemma f1_neg (y : ℝ) : p.f1 X w y < 0 := by
  have hr := p.r_pos
  have ha := p.α_pos.ne'
  have hm : ∀ y, IsLocalMin (fun y => p.FOf X w (w y)) y → -(p.g0 X y) / p.r ≤ p.FOf X w (w y) := by
    intro y hy
    by_contra hc
    push Not at hc
    rw [lt_div_iff₀ hr] at hc
    have h0 := hy.hasDerivAt_eq_zero (df hX hw y)
    refine not_isLocalMin (Eventually.of_forall (df hX hw)) h0 (ddf hX hw y) ?_ hy
    unfold f2
    rw [h0]
    exact div_neg_of_neg_of_pos (by linarith) (hX.b_pos y)
  have hM : ∀ y, IsLocalMax (fun y => p.FOf X w (w y)) y → p.FOf X w (w y) ≤ -(p.g0 X y) / p.r := by
    intro y hy
    by_contra hc
    push Not at hc
    rw [div_lt_iff₀ hr] at hc
    have h0 := hy.hasDerivAt_eq_zero (df hX hw y)
    refine not_isLocalMax (Eventually.of_forall (df hX hw)) h0 (ddf hX hw y) ?_ hy
    unfold f2
    rw [h0]
    exact div_pos (by linarith) (hX.b_pos y)
  have hb : p.r * (p.α * p.bInf) = p.α * p.c0 - (p.ρ - p.r) := by
    unfold bInf; field_simp
  have hZ : p.r * (p.α * p.ZInf) = p.S / 2 * p.α ^ 2 := by unfold ZInf; field_simp
  have tb : Tendsto (fun y => p.FOf X w (w y)) atBot (𝓝 (-(p.α * p.c0 - (p.ρ - p.r)) / p.r)) := by
    have e : -(p.α * p.c0 - (p.ρ - p.r)) / p.r
        = Real.log p.r + (p.α * p.m + p.ρbar - p.r) / p.r := by
      rw [← bInf_eq, ← hb]; field_simp
    rw [e]
    exact (F_top' hw hX).comp hw.w_bot
  have tt : Tendsto (fun y => p.FOf X w (w y)) atTop
      (𝓝 (-(p.α * p.c0 - (p.ρ - p.r) + p.S / 2 * p.α ^ 2) / p.r)) := by
    have e : -(p.α * p.c0 - (p.ρ - p.r) + p.S / 2 * p.α ^ 2) / p.r
        = Real.log p.r + (p.α * p.m + p.ρbar - p.r - p.z * (p.ρ - p.r)) / p.r := by
      have h1 := bInf_eq p
      have h2 := ZInf_eq p
      rw [← hb, ← hZ, sub_div _ (p.z * (p.ρ - p.r)), ← h2, ← add_sub_assoc, ← h1]
      field_simp; ring
    rw [e]
    exact (F_zero' hw hX).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hw.w_top, Eventually.of_forall fun y => hw.w_pos y⟩)
  have hle : ∀ y, p.f1 X w y ≤ 0 := by
    intro y
    have h := deriv_nonpos_of_level (g := fun y => -(p.g0 X y) / p.r)
      (fun y => (df hX hw y).differentiableAt)
      (fun a b hab => div_lt_div_of_pos_right (neg_lt_neg (g0_mono hX hab)) hr) hm hM
      (left_of_tendsto tb fun y => div_lt_div_of_pos_right (by linarith [g0_gt hX y]) hr)
      (right_of_tendsto tt fun y => div_lt_div_of_pos_right (by linarith [g0_lt hX y]) hr) y
    rwa [(df hX hw y).deriv] at h
  refine lt_of_le_of_ne (hle y) fun h0 => ?_
  have hmax : IsLocalMax (p.f1 X w) y := Eventually.of_forall fun z => by
    show p.f1 X w z ≤ p.f1 X w y
    rw [h0]; exact hle z
  have h1 := hmax.hasDerivAt_eq_zero (ddf hX hw y)
  obtain ⟨c, hc, h2⟩ := dddf hX hw h0 h1
  exact not_isLocalMax (Eventually.of_forall (ddf hX hw)) h1 h2 hc hmax

/-- `F' > 0` on `(0, ∞)`, for every `γ`. -/
theorem F'_pos {v : ℝ} (hv : 0 < v) : 0 < deriv (p.FOf X w) v := by
  rw [dF_eq hw hX hv, neg_div, ← div_neg]
  have h1 := f1_neg hX hw (inv w v)
  unfold f1 at h1
  exact mul_pos (one_div_pos.mpr (neg_pos.mpr (hw.w'_neg _))) (by linarith)

end
end Params

/-- For all parameters the constructed solution also has `F' > 0`. -/
theorem exists_with_F'_pos (p : Params) : ∃ q F : ℝ → ℝ, p.IsSolution q F ∧ p.Monotone' q ∧
    p.Limits q F ∧ Params.DerivLimits F ∧ ∀ v, 0 < v → 0 < deriv F v := by
  obtain ⟨X, hX⟩ := p.exists_isX
  obtain ⟨w, hw, h, -⟩ := Params.exists_isW hX
  exact ⟨p.qOf w, p.FOf X w, Params.isSolution hw hX, Params.monotone' hX hw h,
    Params.limits hw hX, Params.derivLimits hw hX, fun _ hv => Params.F'_pos hX hw hv⟩

end KV
#print axioms KV.exists_with_F'_pos
#print axioms KV.Params.F'_pos
