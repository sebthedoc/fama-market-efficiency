import KV.ExistX4

/-!
# Equation (X): the solution in the sense of `IsX`
-/

open Set Filter Topology

noncomputable section

namespace KV

namespace Params
variable {p : Params}

lemma hasDerivAt_X0 (p : Params) (y : ℝ) : HasDerivAt p.X0 (-p.P0 y) y := by
  have h := (((p.hasDerivAt_exp_γ y).div_const p.QInf).sub
    ((hasDerivAt_id y).div_const p.α)).add_const p.bInf
  have h1 := p.γ_pos.ne'; have h2 := p.QInf_pos.ne'; have h3 := p.α_pos.ne'
  refine h.congr_deriv ?_
  unfold P0; field_simp; ring

/-- `C - r X₀ - (ρ - r) P₀ = 0`. -/
lemma X0_id (p : Params) (y : ℝ) : p.Csrc y - p.r * p.X0 y - (p.ρ - p.r) * p.P0 y = 0 := by
  have h1 := p.γ_pos.ne'; have h2 := p.QInf_pos.ne'; have h3 := p.α_pos.ne'; have h4 := p.r_pos.ne'
  have h5 : p.γ * p.QInf = p.r * p.γ + (p.ρ - p.r) := by unfold QInf; field_simp
  have h6 : Real.exp (-y / p.γ) - p.r * (Real.exp (-y / p.γ) / p.QInf)
      - (p.ρ - p.r) * (Real.exp (-y / p.γ) / (p.γ * p.QInf)) = 0 := by
    field_simp
    have hE := (Real.exp_pos (-y / p.γ)).ne'
    linear_combination Real.exp (-(y / p.γ)) * h5
  have h7 : p.r * p.bInf = p.c0 - (p.ρ - p.r) / p.α := by unfold bInf; field_simp
  unfold Csrc X0 P0
  linear_combination h6 - h7

lemma contDiff_P0 (p : Params) (n : ℕ) : ContDiff ℝ n p.P0 := by unfold P0; fun_prop
lemma contDiff_X0 (p : Params) (n : ℕ) : ContDiff ℝ n p.X0 := by unfold X0; fun_prop

namespace ZSol
variable {Z P : ℝ → ℝ}

lemma contDiff (h : p.ZSol Z P) (n : ℕ) : ContDiff ℝ n Z ∧ ContDiff ℝ n P := by
  have dZ : deriv Z = fun y => p.P0 y - P y := funext fun y => (h.dZ y).deriv
  have dP : deriv P = fun y => p.gP (p.P0 y) (Z y) (P y) := funext fun y => (h.dP y).deriv
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y => (h.dZ y).continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y => (h.dP y).continuousAt)⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    have i0 := p.contDiff_P0 n
    push_cast
    constructor
    · refine contDiff_succ_iff_deriv.mpr ⟨fun y => (h.dZ y).differentiableAt, by simp, ?_⟩
      rw [dZ]; exact i0.sub i2
    · refine contDiff_succ_iff_deriv.mpr ⟨fun y => (h.dP y).differentiableAt, by simp, ?_⟩
      rw [dP]; unfold gP; fun_prop

theorem isX (h : p.ZSol Z P) : p.IsX (fun y => p.X0 y + Z y) := by
  have d1 : ∀ y, HasDerivAt (fun y => p.X0 y + Z y) (-P y) y := fun y =>
    ((p.hasDerivAt_X0 y).add (h.dZ y)).congr_deriv (by ring)
  have e1 : deriv (fun y => p.X0 y + Z y) = fun y => -P y := funext fun y => (d1 y).deriv
  have e2 : ∀ y, deriv (fun y => -P y) y = -G p Z P y := fun y => (h.dP y).neg.deriv
  refine
    { smooth := (p.contDiff_X0 3).add (h.contDiff 3).1
      X'_neg := fun y => by rw [e1]; linarith [h.P_pos y]
      X''_pos := fun y => by rw [e1, e2]; linarith [h.G_neg y]
      eqX := fun y => ?_
      X'_bot := by simp only [e1, neg_neg]; exact h.P_bot
      X'_top := by simp only [e1, neg_neg]; exact h.P_top
      Z_bot := by simpa using h.Z_bot
      Z_top := by simpa using h.Z_top
      Z'_bot := ?_
      b_rate := ?_ }
  · unfold EqX
    rw [e1, e2]
    have hP := (h.P_pos y).ne'; have hS := p.S_pos.ne'
    have h1 := p.X0_id y
    have h2 : p.S / 2 * (-G p Z P y - -P y) / (-P y) ^ 2
        = p.r * Z y + (p.ρ - p.r) * (P y - p.P0 y) := by
      unfold G gP; field_simp; ring
    rw [h2]
    linear_combination h1
  · simp only [e1]
    exact h.Z'_bot.congr fun y => by ring
  · obtain ⟨C, hC, hb⟩ := h.b_rate
    refine ⟨C, hC, hb.mono fun y hy => ?_⟩
    unfold bfun
    rwa [e1, neg_neg]

end ZSol

/-- Existence for (X), for all parameters. -/
theorem exists_isX (p : Params) : ∃ X : ℝ → ℝ, p.IsX X := by
  obtain ⟨Z, P, h⟩ := p.exists_ZSol
  exact ⟨_, h.isX⟩

end Params

end KV

#print axioms KV.Params.exists_isX
