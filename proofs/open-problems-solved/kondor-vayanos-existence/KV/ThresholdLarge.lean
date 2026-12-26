import KV.StatementT
import KV.NoConvex
import KV.Threshold
import KV.Unique3

/-!
# The exact line `γ = ρ/r`

`largeSStatement`: for `γ > ρ/r` and `S` large, no solution has `A` nonincreasing.
`thresholdStatement`: `A` is strictly decreasing for every `S`, in every solution, iff `γ ≤ ρ/r`.
See THRESHOLD.md, sections 2 and 3b.
-/

open Filter Topology Set

namespace KV
namespace Params
variable {p : Params} {X w v : ℝ → ℝ}

/-- `√(S/2)`. -/
noncomputable def sh (p : Params) : ℝ := Real.sqrt (p.S / 2)

lemma sh_pos : 0 < p.sh := Real.sqrt_pos.mpr (half_pos p.S_pos)

lemma sh_sq : p.sh ^ 2 = p.S / 2 := Real.sq_sqrt (half_pos p.S_pos).le

/-- `β² = b` for `β = √(S/2)/P`. -/
lemma beta_sq (y : ℝ) : (p.sh / -deriv X y) ^ 2 = p.bfun X y := by
  rw [div_pow, sh_sq]; unfold bfun; rw [div_div]

/-- The data of Lemma J from equation (X). -/
lemma IsX.jData (hX : p.IsX X) : JData (1 / p.γ) p.r (p.ρ - p.r) (1 / (p.γ * p.sh)) (p.α * p.sh)
    (fun y => p.sh / -deriv X y) (fun y => p.sh * deriv (deriv X) y / (-deriv X y) ^ 2) := by
  have s0 := p.sh_pos
  have hα := p.α_pos
  have hγ := p.γ_pos
  refine ⟨fun y => div_pos s0 (hX.P_pos y), fun y => ?_, fun y => ?_, fun y => ?_⟩
  · have h1 : HasDerivAt (deriv X) (deriv (deriv X) y) y :=
      (hX.dX_cd.differentiable (by norm_num) y).hasDerivAt
    exact ((hasDerivAt_const y p.sh).div h1.neg (hX.P_pos y).ne').congr_deriv (by
      simp only [Pi.neg_apply]; ring)
  · have := hX.P_pos y; have := hX.X''_pos y; positivity
  · have e : (fun y => p.sh * deriv (deriv X) y / (-deriv X y) ^ 2 + p.sh / -deriv X y
        - (p.ρ - p.r) / (p.sh / -deriv X y))
        = fun y => (p.r * X y - (p.Esrc y - p.r / p.α * y + p.c0)) / p.sh := by
      funext y
      have h1 := hX.eqX y
      have hP := (hX.X'_neg y).ne
      have h2 := p.sh_sq
      unfold EqX Csrc at h1
      rw [← h2] at h1
      unfold Esrc
      rw [eq_div_iff s0.ne']
      field_simp at h1 ⊢
      linear_combination h1
    rw [e]
    have h1 : HasDerivAt X (deriv X y) y :=
      (hX.smooth.differentiable (by norm_num) y).hasDerivAt
    have h2 := ((h1.const_mul p.r).sub (((p.hasDerivAt_E y).sub
      ((hasDerivAt_id y).const_mul (p.r / p.α))).add_const p.c0)).div_const p.sh
    refine h2.congr_deriv ?_
    have hP := (hX.X'_neg y).ne
    rw [Esrc_eq]
    field_simp
    ring

/-- For `γ > ρ/r` and `S` large, `w'` is not monotone. -/
theorem not_monotone_dw (p : Params) (hr : p.ρ < p.γ * p.r) : ∃ S₀ : ℝ, 0 < S₀ ∧
    ∀ (S : ℝ) (hS : 0 < S), S₀ ≤ S → ∀ X w v : ℝ → ℝ, (p.withS S hS).IsX X →
      (p.withS S hS).WSol X w v → ¬ Monotone v := by
  have hγ := p.γ_pos
  have r0 := p.r_pos
  have hα := p.α_pos
  have hd := p.dr_pos
  have hγ1 : 1 < p.γ := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc r0.le
    linarith [p.r_lt_ρ]
  have k0 : 0 < 1 / p.γ := one_div_pos.mpr hγ
  have k1 : 1 / p.γ ≤ 1 := by rw [div_le_one hγ]; exact hγ1.le
  have hQ := p.QInf_pos'
  have hμ : 1 / p.γ < p.r / (p.r + (p.ρ - p.r)) := by
    rw [add_sub_cancel, div_lt_div_iff₀ hγ (r0.trans p.r_lt_ρ)]; linarith
  obtain ⟨ε, hε, η, hη, M, hM, hη1, hW⟩ :=
    no_convex k0 k1 r0 hd (one_div_pos.mpr hQ) hμ
  obtain ⟨R₀, hR₀, hJ⟩ := jump k0 k1 r0 hd (Real.sqrt_pos.mpr hε) (Real.sqrt_pos.mpr hM) hη hη1
  refine ⟨2 * (R₀ + Real.sqrt ε + 1) ^ 2 / p.α ^ 2, by positivity, ?_⟩
  intro S hS hSS X w v hX h hv
  have s0 := (p.withS S hS).sh_pos
  have s2 := (p.withS S hS).sh_sq
  have hR : R₀ + Real.sqrt ε + 1 ≤ p.α * (p.withS S hS).sh := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, s2]
    rw [div_le_iff₀ (by positivity)] at hSS
    change _ ≤ p.α ^ 2 * (S / 2)
    linarith
  have sε := Real.sqrt_pos.mpr hε
  have hb : (p.withS S hS).binf = (p.α * (p.withS S hS).sh) ^ 2 := by
    rw [mul_pow, s2]; unfold binf; change p.α ^ 2 * S / 2 = p.α ^ 2 * (S / 2); ring
  have hεb : ε < (p.withS S hS).binf := by
    rw [hb, ← Real.sq_sqrt hε.le]
    exact pow_lt_pow_left₀ (by linarith) sε.le two_ne_zero
  -- the point where `b = ε`
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, (p.withS S hS).bfun X y₀ = ε := by
    obtain ⟨a, ha⟩ := (hX.b_bdd hε).exists
    obtain ⟨c, hc⟩ := (hX.b_top.eventually (lt_mem_nhds hεb)).exists
    have hac : a ≤ c := by
      by_contra hn; push Not at hn; linarith [hX.b_mono hn]
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc hac hX.b_cont.continuousOn ⟨ha.le, hc.le⟩
    exact ⟨y, hy⟩
  have hβ0 := fun y => (hX.jData).pos y
  have hy₁ := hJ _ (show p.α * (p.withS S hS).sh ≥ R₀ by linarith) _ (by have := s0; exact one_div_pos.mpr (mul_pos hγ s0)) _ _
    hX.jData y₀ (by
      rw [← hy₀, ← beta_sq, Real.sqrt_sq (hβ0 y₀).le])
  have hMb : M ≤ (p.withS S hS).bfun X (y₀ + η) := by
    rw [← beta_sq, ← Real.sq_sqrt hM.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hy₁ 2
  have hv0 : ∀ y, v y < 0 := fun y => by
    have := h.lt_of_one_lt hX hγ1 y
    have : 0 < w y / (p.withS S hS).γ := div_pos (h.pos hX y) hγ
    linarith
  -- `Q` increases from `Q_∞`
  have hQm : StrictMono ((p.withS S hS).Qf w) := strictMono_of_deriv_pos fun y => by
    rw [(h.dQ hX y).deriv]
    have h1 := h.lt_of_one_lt hX hγ1 y
    have h2 := div_pos (h.Q_pos hX y) (h.pos hX y)
    have := mul_pos h2 (show 0 < -(v y + w y / (p.withS S hS).γ) by linarith)
    linarith
  have hwK : ∀ y, w y ≤ 1 / p.QInf * Real.exp (-(1 / p.γ) * y) := by
    intro y
    have h1 : p.QInf ≤ (p.withS S hS).Qf w y := hQm.monotone.le_of_tendsto (h.Q_bot hX) y
    have h2 : (p.withS S hS).Qf w y = Real.exp (-(1 / p.γ) * y) / w y := by
      unfold Qf; rw [Esrc_eq]; rfl
    rw [h2, le_div_iff₀ (h.pos hX y)] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hQ]
    linarith
  refine hW w (fun y => -v y) (fun y => -(p.withS S hS).a2 X w v y) ((p.withS S hS).bfun X) y₀
    (fun y => by rw [neg_neg]; exact h.sol.dw y) (fun y => (h.sol.d2 y).neg) (fun y => ?_)
    (fun y => by linarith [hv0 y]) (fun y => by linarith [h.neg_lt_of_one_lt hX hγ1 y]) hwK
    hX.b_pos (fun y => ?_) (fun y hy => hy₀ ▸ hX.b_mono.monotone hy)
    (fun y hy => hMb.trans (hX.b_mono.monotone hy))
  · have := hv.deriv_nonneg (x := y)
    rw [(h.sol.d2 y).deriv] at this
    linarith
  · have hb := (hX.b_pos y).ne'
    have e : Real.exp (-(1 / p.γ) * y) = (p.withS S hS).Esrc y := by rw [Esrc_eq]; rfl
    rw [e]
    unfold a2
    change (p.withS S hS).bfun X y * _ = _ - p.r * w y - (p.ρ - p.r) * _
    change (p.withS S hS).bfun X y * (-(-v y + (p.r * w y - (p.ρ - p.r) * v y
      - (p.withS S hS).Esrc y) / (p.withS S hS).bfun X y) + -v y) = _
    field_simp
    ring

/-- `A` depends only on the values of `q` near the point. -/
lemma A_congr {q q' : ℝ → ℝ} (h : EqOn q q' (Ioi 0)) {u : ℝ} (hu : 0 < u) : p.A q u = p.A q' u := by
  have : q =ᶠ[𝓝 u] q' := by filter_upwards [Ioi_mem_nhds hu] with x hx using h hx
  unfold A
  rw [this.deriv_eq, h hu]

end Params

theorem largeSStatement : LargeSStatement := by
  intro p hr
  obtain ⟨S₀, h0, H⟩ := p.not_monotone_dw hr
  refine ⟨S₀, h0, fun S hS hSS q F hs hA => ?_⟩
  obtain ⟨X, hX⟩ := (p.withS S hS).exists_isX
  obtain ⟨w, hw, h, -⟩ := Params.exists_isW hX
  have e := (uniqueStatement _ q F _ _ hs (Params.isSolution hw hX)).1
  refine H S hS hSS X w (deriv w) hX h fun a b hab => ?_
  have h1 := hA (hw.w_pos b) (hw.w_pos a) ((Params.w_anti hw).antitone hab)
  rw [Params.A_congr e (hw.w_pos a), Params.A_congr e (hw.w_pos b), Params.A_eq hw (hw.w_pos a),
    Params.A_eq hw (hw.w_pos b), Params.inv_w hw, Params.inv_w hw, neg_div, neg_div,
    neg_le_neg_iff, one_div_le_one_div_of_neg (hw.w'_neg b) (hw.w'_neg a)] at h1
  exact h1

theorem thresholdStatement : ThresholdStatement := by
  intro p
  constructor
  · intro H
    by_contra hc
    push Not at hc
    obtain ⟨S₀, h0, h1⟩ := largeSStatement p hc
    obtain ⟨q, F, hs, -⟩ := fullStatement (p.withS S₀ h0)
    exact h1 S₀ h0 le_rfl q F hs (H S₀ h0 q F hs).antitoneOn
  · intro hr S hS q F hs
    obtain ⟨q', F', hs', -, -, -, hA⟩ := full_of_ratio (p.withS S hS) hr
    have e := (uniqueStatement _ q F q' F' hs hs').1
    intro a ha b hb hab
    rw [Params.A_congr e ha, Params.A_congr e hb]
    exact hA ha hb hab

end KV
#print axioms KV.largeSStatement
#print axioms KV.thresholdStatement
