import KV.Short2

/-!
# The definition `IsShortSolution` is not empty

For `γ = 1` the constant `q = 1/ρ`, with `A = 1/w`, solves (26) with `F = 0`. Kondor and Vayanos state
this case themselves (Internet Appendix, after the derivation of (26)); it is an instance and not a result.
-/

open Set Filter Topology

noncomputable section

namespace KV

lemma A_const (p : Params) (c v : ℝ) : p.A (fun _ => c) v = p.γ / v := by
  unfold Params.A; simp

/-- `q = 1/ρ` for `γ = 1`. -/
theorem short_gamma_one (p : Params) (h : p.γ = 1) : p.IsShortSolution (fun _ => 1 / p.ρ) := by
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  have hA : p.A (fun _ => 1 / p.ρ) = fun v => 1 / v := funext fun v => by rw [A_const, h]
  refine ⟨fun _ _ => one_div_pos.mpr hρ, contDiffOn_const, fun v hv => ?_, fun v hv => ?_,
    ⟨1, one_pos, ?_⟩, ⟨1 / p.ρ, one_div_pos.mpr hρ, tendsto_const_nhds⟩⟩
  · rw [hA]
    have := one_div_pos.mpr hv; have := p.α_pos
    exact (by positivity : 0 < p.α + 1 / v).ne'
  · have hd : deriv (fun v : ℝ => 1 / v) v = -(1 / v ^ 2) := by
      simp [one_div]
    have hr := (sub_pos.mpr p.r_lt_ρ).ne'
    unfold Params.Eq26
    have e : (1 / p.ρ) ^ (-1 / p.γ) = p.ρ := by
      rw [h, div_one, Real.rpow_neg_one, one_div, inv_inv]
    simp only [hA, hd, e]
    have e2 : -(1 / v ^ 2) + (1 / v) ^ 2 = 0 := by ring
    rw [e2, mul_zero, zero_div, sub_zero, div_self hr]
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : (0:ℝ) < v := hv
    rw [hA]; field_simp

/-- `r = 1/50, ρ = 1/25, α = 2, γ = 1, z = 9/4`. -/
def shortEx : Params where
  r := 1 / 50
  ρ := 1 / 25
  ρbar := 1 / 25
  α := 2
  γ := 1
  S := 9 / 400
  m := 0
  r_pos := by norm_num
  r_lt_ρ := by norm_num
  α_pos := by norm_num
  γ_pos := by norm_num
  S_pos := by norm_num

/-- A solution at these numbers is `q = 25`, and it is the only one on `(0, ∞)`. -/
theorem shortEx_solution : shortEx.IsShortSolution (fun _ => 25) ∧
    ∀ q, shortEx.IsShortSolution q → EqOn q (fun _ => 25) (Ioi 0) := by
  have h : shortEx.IsShortSolution (fun _ => 25) := by
    have := short_gamma_one shortEx rfl
    rwa [show (1 : ℝ) / shortEx.ρ = 25 by norm_num [shortEx]] at this
  exact ⟨h, fun q hq => shortUniqueStatement shortEx q _ hq h⟩

end KV
#print axioms KV.shortEx_solution
