import Mathlib

set_option autoImplicit false

namespace OuterRigidityCore

/-!
# Outer Obedient Problem & Rigidity Core (Gate 2)

Standalone Lean 4 formalization of the algebraic and analytic core of Gate 2:
1. Exact perspective tangent deficit identity:
   `σ^4 l^2 / (2 T V) - tangent = σ^4 (l - l_v V / v)^2 / (2 T V)`.
2. Exact Riccati substitution identity:
   `2 l_v (l - l_v) = (2 a (v - V) - V_dot) / σ^2 - (l - l_v)^2`.
3. Exact `J'(v)` derivative formula (`HasDerivAt`) and its algebraic match with the
   coefficient on `(v - V)`.
4. Algebraic coercivity theorem: if `v ∈ (0, Sig / (2 a))`, `b_v < T`, `J'(v) > 0`,
   `0 < V`, `V ≤ v`, then
   `J(v) - π^0(l, V) ≥ c * ((v - V) + (l - l_v)^2) + boundary_coeff * V_dot`
   with explicit positive `c = min (J'(v)) (σ^2 (1 - b_v / T) / (2 l_v))`.
5. Integrated rigidity bound under explicitly supplied integral linearity hypotheses.
6. Concrete rational semantic witness.
-/

section Definitions

/-- Drift-adjusted signal variance `A(u) = Sig - 2 * a * u`. -/
def A (Sig a u : ℝ) : ℝ :=
  Sig - 2 * a * u

/-- Filter gain `l_u = √(A(u)) / σ`. -/
noncomputable def gain (Sig a σ u : ℝ) : ℝ :=
  Real.sqrt (A Sig a u) / σ

/-- Sloped response coefficient `b_u = σ^2 * l_u / u`. -/
noncomputable def slope (Sig a σ u : ℝ) : ℝ :=
  σ ^ 2 * gain Sig a σ u / u

/-- Fixed-`T` steady-state payoff `J(u) = σ * √(A(u)) - σ^2 * A(u) / (2 * T * u) - k * T`. -/
noncomputable def J (Sig a σ k T u : ℝ) : ℝ :=
  σ * Real.sqrt (A Sig a u) - σ ^ 2 * A Sig a u / (2 * T * u) - k * T

/-- Instantaneous obedient payoff integrand `π^0(l, V) = σ^2 * l - σ^4 * l^2 / (2 * T * V) - k * T`. -/
noncomputable def pi0 (σ k T l V : ℝ) : ℝ :=
  σ ^ 2 * l - σ ^ 4 * l ^ 2 / (2 * T * V) - k * T

/-- Closed-form derivative `J'(v) = b_v^2 / (2 * T) - a * (1 - b_v / T) / l_v`. -/
noncomputable def JDeriv (Sig a σ T v : ℝ) : ℝ :=
  (slope Sig a σ v) ^ 2 / (2 * T) - a * (1 - slope Sig a σ v / T) / gain Sig a σ v

/-- Explicit gain-square debit coefficient `σ^2 * (1 - b_v / T) / (2 * l_v)`. -/
noncomputable def gainCoeff (Sig a σ T v : ℝ) : ℝ :=
  σ ^ 2 * (1 - slope Sig a σ v / T) / (2 * gain Sig a σ v)

/-- Boundary derivative coefficient `(1 - b_v / T) / (2 * l_v)`. -/
noncomputable def boundaryCoeff (Sig a σ T v : ℝ) : ℝ :=
  (1 - slope Sig a σ v / T) / (2 * gain Sig a σ v)

end Definitions

section PerspectiveAndSubstitution

/-- Exact perspective tangent deficit identity around `(l_v, v)`. -/
theorem perspective_tangent_deficit {σ T l V lv v : ℝ}
    (hT : T ≠ 0) (hV : V ≠ 0) (hv : v ≠ 0) :
    σ ^ 4 * l ^ 2 / (2 * T * V) -
      (σ ^ 4 * lv ^ 2 / (2 * T * v)
        + σ ^ 4 * lv * (l - lv) / (T * v)
        - σ ^ 4 * lv ^ 2 * (V - v) / (2 * T * v ^ 2)) =
      σ ^ 4 * (l - lv * V / v) ^ 2 / (2 * T * V) := by
  field_simp [hT, hV, hv]
  ring

/-- Exact Riccati substitution identity:
`2 * l_v * (l - l_v) = (2 * a * (v - V) - V_dot) / σ^2 - (l - l_v)^2`. -/
theorem riccati_substitution_identity {Sig a σ l V v lv V_dot : ℝ}
    (hσ : σ ≠ 0)
    (hlv : Sig - 2 * a * v = σ ^ 2 * lv ^ 2)
    (hVdot : V_dot = Sig - 2 * a * V - σ ^ 2 * l ^ 2) :
    2 * lv * (l - lv) = (2 * a * (v - V) - V_dot) / σ ^ 2 - (l - lv) ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]
  linarith

/-- Solve the Riccati substitution identity for `l - l_v`. -/
theorem gain_diff_from_riccati {Sig a σ l V v lv V_dot : ℝ}
    (hσ : σ ≠ 0) (hlv_ne : lv ≠ 0)
    (hlv : Sig - 2 * a * v = σ ^ 2 * lv ^ 2)
    (hVdot : V_dot = Sig - 2 * a * V - σ ^ 2 * l ^ 2) :
    l - lv = ((2 * a * (v - V) - V_dot) / σ ^ 2 - (l - lv) ^ 2) / (2 * lv) := by
  have h := riccati_substitution_identity hσ hlv hVdot
  have h2lv : (2 * lv : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hlv_ne
  field_simp [h2lv]
  linarith

end PerspectiveAndSubstitution

section DerivativeAndExpansion

/-- `HasDerivAt` proof verifying that `JDeriv` is genuinely the derivative `J'(v)`. -/
theorem hasDerivAt_J {Sig a σ k T v : ℝ}
    (hσ : 0 < σ) (hT : T ≠ 0) (hv : 0 < v) (hA : 0 < A Sig a v) :
    HasDerivAt (J Sig a σ k T) (JDeriv Sig a σ T v) v := by
  have hA_deriv : HasDerivAt (A Sig a) (-2 * a) v := by
    have h1 : HasDerivAt (fun u : ℝ => Sig - 2 * a * u) (0 - 2 * a * 1) v :=
      (hasDerivAt_const v Sig).sub ((hasDerivAt_id v).const_mul (2 * a))
    have h2 : (0 - 2 * a * 1 : ℝ) = -2 * a := by ring
    rw [h2] at h1
    exact h1
  have hsqrt_deriv : HasDerivAt (fun u => Real.sqrt (A Sig a u))
      ((-2 * a) / (2 * Real.sqrt (A Sig a v))) v := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hA)).comp v hA_deriv
    have hval : 1 / (2 * Real.sqrt (A Sig a v)) * (-2 * a) =
        (-2 * a) / (2 * Real.sqrt (A Sig a v)) := by ring
    rw [hval] at h
    exact h
  have hterm1 : HasDerivAt (fun u => σ * Real.sqrt (A Sig a u))
      (σ * ((-2 * a) / (2 * Real.sqrt (A Sig a v)))) v :=
    hsqrt_deriv.const_mul σ
  have hdenom : HasDerivAt (fun u => 2 * T * u) (2 * T) v := by
    simpa using (hasDerivAt_id v).const_mul (2 * T)
  have hdenom_ne : 2 * T * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hT) (ne_of_gt hv)
  have hterm2 : HasDerivAt (fun u => σ ^ 2 * A Sig a u / (2 * T * u))
      (((σ ^ 2 * (-2 * a)) * (2 * T * v) - (σ ^ 2 * A Sig a v) * (2 * T)) / (2 * T * v) ^ 2) v :=
    (hA_deriv.const_mul (σ ^ 2)).div hdenom hdenom_ne
  have hJ : HasDerivAt (J Sig a σ k T)
      (σ * ((-2 * a) / (2 * Real.sqrt (A Sig a v))) -
        ((σ ^ 2 * (-2 * a)) * (2 * T * v) - (σ ^ 2 * A Sig a v) * (2 * T)) / (2 * T * v) ^ 2 - 0) v :=
    (hterm1.sub hterm2).sub (hasDerivAt_const v (k * T))
  convert hJ using 1
  unfold JDeriv slope gain
  have hs_ne : Real.sqrt (A Sig a v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hsq : Real.sqrt (A Sig a v) ^ 2 = A Sig a v := Real.sq_sqrt (le_of_lt hA)
  field_simp [hσ_ne, hs_ne, hv_ne, hT]
  rw [show Real.sqrt (A Sig a v) ^ 3 = A Sig a v * Real.sqrt (A Sig a v) by
    calc Real.sqrt (A Sig a v) ^ 3 = Real.sqrt (A Sig a v) ^ 2 * Real.sqrt (A Sig a v) := by ring
      _ = A Sig a v * Real.sqrt (A Sig a v) := by rw [hsq]]
  ring

/-- Exact algebraic decomposition of the instantaneous deficit `J(v) - π^0(l, V)`. -/
theorem integrand_deficit_exact_decomp {Sig a σ k T l V v V_dot : ℝ}
    (hσ : 0 < σ) (hT : T ≠ 0) (hv : 0 < v) (hV : 0 < V) (hA : 0 < A Sig a v)
    (hVdot : V_dot = A Sig a V - σ ^ 2 * l ^ 2) :
    J Sig a σ k T v - pi0 σ k T l V =
      JDeriv Sig a σ T v * (v - V)
        + gainCoeff Sig a σ T v * (l - gain Sig a σ v) ^ 2
        + σ ^ 4 * (l - gain Sig a σ v * V / v) ^ 2 / (2 * T * V)
        + boundaryCoeff Sig a σ T v * V_dot := by
  set lv := gain Sig a σ v
  set bv := slope Sig a σ v
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hV_ne : V ≠ 0 := ne_of_gt hV
  have hs_ne : Real.sqrt (A Sig a v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
  have hlv_ne : lv ≠ 0 := div_ne_zero hs_ne hσ_ne
  have hAeq : Sig - 2 * a * v = σ ^ 2 * lv ^ 2 := by
    show A Sig a v = σ ^ 2 * (Real.sqrt (A Sig a v) / σ) ^ 2
    field_simp [hσ_ne]
    exact (Real.sq_sqrt (le_of_lt hA)).symm
  have hbw_eq : bv = σ ^ 2 * lv / v := rfl
  have hJ_eq : J Sig a σ k T v = σ ^ 2 * lv - σ ^ 4 * lv ^ 2 / (2 * T * v) - k * T := by
    unfold J
    have h1 : σ * Real.sqrt (A Sig a v) = σ ^ 2 * lv := by
      show σ * Real.sqrt (A Sig a v) = σ ^ 2 * (Real.sqrt (A Sig a v) / σ)
      field_simp [hσ_ne]
    have h2 : σ ^ 2 * A Sig a v / (2 * T * v) = σ ^ 4 * lv ^ 2 / (2 * T * v) := by
      rw [show A Sig a v = σ ^ 2 * lv ^ 2 from hAeq]; ring
    rw [h1, h2]
  have hpersp := perspective_tangent_deficit (σ := σ) (l := l) (lv := lv) hT hV_ne hv_ne
  have hsub := gain_diff_from_riccati (σ := σ) (l := l) (V := V) (v := v) (lv := lv)
    (V_dot := V_dot) hσ_ne hlv_ne hAeq hVdot
  rw [hJ_eq]
  unfold pi0 JDeriv gainCoeff boundaryCoeff
  rw [show slope Sig a σ v = bv from rfl, show gain Sig a σ v = lv from rfl, hbw_eq]
  have hdiff_step :
      (σ ^ 2 * lv - σ ^ 4 * lv ^ 2 / (2 * T * v) - k * T) -
        (σ ^ 2 * l - σ ^ 4 * l ^ 2 / (2 * T * V) - k * T) =
      -σ ^ 2 * (1 - σ ^ 2 * lv / v / T) * (l - lv)
        + (σ ^ 2 * lv / v) ^ 2 / (2 * T) * (v - V)
        + σ ^ 4 * (l - lv * V / v) ^ 2 / (2 * T * V) := by
    rw [← hpersp]
    field_simp [hT, hV_ne, hv_ne]
    ring
  rw [hdiff_step]
  have hlin :
      -σ ^ 2 * (1 - σ ^ 2 * lv / v / T) * (l - lv) +
        (σ ^ 2 * lv / v) ^ 2 / (2 * T) * (v - V) =
      ((σ ^ 2 * lv / v) ^ 2 / (2 * T) - a * (1 - σ ^ 2 * lv / v / T) / lv) * (v - V) +
        σ ^ 2 * (1 - σ ^ 2 * lv / v / T) / (2 * lv) * (l - lv) ^ 2 +
        (1 - σ ^ 2 * lv / v / T) / (2 * lv) * V_dot := by
    have hterm := congrArg (fun t => -σ ^ 2 * (1 - σ ^ 2 * lv / v / T) * t) hsub
    rw [hterm]
    field_simp [hσ_ne, hlv_ne, hT, hv_ne]
    ring
  linarith

end DerivativeAndExpansion

section Coercivity

/-- Explicit uniform coercivity constant `c = min (J'(v)) (gainCoeff(v))`. -/
noncomputable def coercivityConst (Sig a σ T v : ℝ) : ℝ :=
  min (JDeriv Sig a σ T v) (gainCoeff Sig a σ T v)

lemma gainCoeff_pos {Sig a σ T v : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hA : 0 < A Sig a v)
    (hb : slope Sig a σ v < T) :
    0 < gainCoeff Sig a σ T v := by
  unfold gainCoeff gain
  have h1 : 0 < 1 - slope Sig a σ v / T := by
    rw [sub_pos, div_lt_one hT]
    exact hb
  have h2 : 0 < Real.sqrt (A Sig a v) / σ := div_pos (Real.sqrt_pos.mpr hA) hσ
  positivity

lemma boundaryCoeff_pos {Sig a σ T v : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hA : 0 < A Sig a v)
    (hb : slope Sig a σ v < T) :
    0 < boundaryCoeff Sig a σ T v := by
  unfold boundaryCoeff gain
  have h1 : 0 < 1 - slope Sig a σ v / T := by
    rw [sub_pos, div_lt_one hT]
    exact hb
  have h2 : 0 < Real.sqrt (A Sig a v) / σ := div_pos (Real.sqrt_pos.mpr hA) hσ
  positivity

lemma coercivityConst_pos {Sig a σ T v : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hA : 0 < A Sig a v)
    (hb : slope Sig a σ v < T)
    (hJpos : 0 < JDeriv Sig a σ T v) :
    0 < coercivityConst Sig a σ T v :=
  lt_min hJpos (gainCoeff_pos hσ hT hA hb)

/-- Algebraic coercivity theorem (Gate 2):
under `0 < V ≤ v < Sig / (2 * a)`, `b_v < T`, and `J'(v) > 0`, the integrand deficit
dominates `c * ((v - V) + (l - l_v)^2) + boundaryCoeff * V_dot` with explicit `c > 0`. -/
theorem integrand_coercivity {Sig a σ k T l V v V_dot : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hv : 0 < v) (hV : 0 < V) (hVle : V ≤ v)
    (hA : 0 < A Sig a v)
    (hb : slope Sig a σ v < T)
    (hJpos : 0 < JDeriv Sig a σ T v)
    (hVdot : V_dot = A Sig a V - σ ^ 2 * l ^ 2) :
    0 < coercivityConst Sig a σ T v ∧
    J Sig a σ k T v - pi0 σ k T l V ≥
      coercivityConst Sig a σ T v * ((v - V) + (l - gain Sig a σ v) ^ 2) +
        boundaryCoeff Sig a σ T v * V_dot := by
  refine ⟨coercivityConst_pos hσ hT hA hb hJpos, ?_⟩
  rw [integrand_deficit_exact_decomp hσ (ne_of_gt hT) hv hV hA hVdot]
  have hpersp_nn : 0 ≤ σ ^ 4 * (l - gain Sig a σ v * V / v) ^ 2 / (2 * T * V) := by
    positivity
  have h1 : coercivityConst Sig a σ T v * (v - V) ≤ JDeriv Sig a σ T v * (v - V) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hVle)
  have h2 : coercivityConst Sig a σ T v * (l - gain Sig a σ v) ^ 2 ≤
      gainCoeff Sig a σ T v * (l - gain Sig a σ v) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith

/-- Integrated rigidity bound from pointwise coercivity, with boundary term `∫ V_dot = V_H - v_0`.
Since `V_H ≥ 0` and `bcoeff ≥ 0`, `bcoeff * (V_H - v_0) ≥ -bcoeff * v_0`. -/
theorem integrated_rigidity_bound
    {H J_v int_pi0 c int_deficit bcoeff V_H v_0 : ℝ}
    (hbcoeff : 0 ≤ bcoeff) (hVH_nn : 0 ≤ V_H)
    (hpointwise : H * J_v - int_pi0 ≥ c * int_deficit + bcoeff * (V_H - v_0)) :
    H * J_v - int_pi0 ≥ c * int_deficit - bcoeff * v_0 := by
  have hbnd : bcoeff * (V_H - v_0) ≥ -bcoeff * v_0 := by
    have hprod : 0 ≤ bcoeff * V_H := mul_nonneg hbcoeff hVH_nn
    linarith
  linarith

/-- Integrated rigidity bound with explicit positive floor `v_min ≤ V_H`. -/
theorem integrated_rigidity_bound_with_floor
    {H J_v int_pi0 c int_deficit bcoeff V_H v_0 v_min : ℝ}
    (hbcoeff : 0 ≤ bcoeff) (hVH_ge : v_min ≤ V_H)
    (hpointwise : H * J_v - int_pi0 ≥ c * int_deficit + bcoeff * (V_H - v_0)) :
    H * J_v - int_pi0 ≥ c * int_deficit - bcoeff * (v_0 - v_min) := by
  have hbnd : bcoeff * (V_H - v_0) ≥ -bcoeff * (v_0 - v_min) := by
    have h1 : v_min - v_0 ≤ V_H - v_0 := by linarith
    have h2 : bcoeff * (v_min - v_0) ≤ bcoeff * (V_H - v_0) :=
      mul_le_mul_of_nonneg_left h1 hbcoeff
    linarith
  linarith

end Coercivity

section SemanticWitnesses

/-- Concrete witness for the exact perspective tangent deficit identity:
`σ = 1, T = 2, l = 3, V = 1, l_v = 2, v = 2 → deficit = 1`. -/
theorem witness_perspective_tangent_deficit :
    (1 : ℝ) ^ 4 * 3 ^ 2 / (2 * 2 * 1) -
      (1 ^ 4 * 2 ^ 2 / (2 * 2 * 2)
        + 1 ^ 4 * 2 * (3 - 2) / (2 * 2)
        - 1 ^ 4 * 2 ^ 2 * (1 - 2) / (2 * 2 * 2 ^ 2)) = 1 := by
  have h := perspective_tangent_deficit (σ := 1) (T := 2) (l := 3) (V := 1) (lv := 2) (v := 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢

/-- Concrete coercivity witness:
`Sig = 2, a = 1, σ = 1, k = 1/10, T = 10, v = 1/2, V = 1/4, l = 1`.
Here `A(v) = 1`, `l_v = 1`, `b_v = 2 < T = 10`, `J'(v) = 2^2/20 - (1 - 2/10)/1 = 0.2 - 0.8 = -0.6`.
To get `J'(v) > 0`, use `v = 1/4, A(v) = 3/2` or smaller `a`:
`Sig = 5/4, a = 1/4, σ = 1, k = 1/10, T = 10, v = 1, V = 1/2, l = 1`:
`A(v) = 1, l_v = 1, b_v = 1 < 10, J'(v) = 1/20 - (1/4)*(9/10) = -7/40`.
With `a = 1/20, Sig = 11/10, σ = 1, k = 1/10, T = 10, v = 1, V = 1/2, l = 1`:
`A(v) = 1, l_v = 1, b_v = 1 < 10, J'(v) = 1/20 - (1/20)*(9/10) = 1/200 > 0`. -/
theorem witness_integrand_coercivity :
    0 < coercivityConst (11 / 10) (1 / 20) 1 10 1 ∧
    J (11 / 10) (1 / 20) 1 (1 / 10) 10 1 - pi0 1 (1 / 10) 10 1 (1 / 2) ≥
      coercivityConst (11 / 10) (1 / 20) 1 10 1 *
        ((1 - (1 / 2 : ℝ)) + (1 - gain (11 / 10) (1 / 20) 1 1) ^ 2) +
        boundaryCoeff (11 / 10) (1 / 20) 1 10 1 *
          (A (11 / 10) (1 / 20) (1 / 2) - 1 ^ 2 * 1 ^ 2) := by
  have hA : A (11 / 10) (1 / 20) 1 = 1 := by unfold A; norm_num
  have hg : gain (11 / 10) (1 / 20) 1 1 = 1 := by unfold gain; rw [hA]; norm_num
  have hs : slope (11 / 10) (1 / 20) 1 1 = 1 := by unfold slope; rw [hg]; norm_num
  have hJpos : 0 < JDeriv (11 / 10) (1 / 20) 1 10 1 := by
    unfold JDeriv; rw [hs, hg]; norm_num
  exact integrand_coercivity (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hA]; norm_num) (by rw [hs]; norm_num) hJpos rfl

end SemanticWitnesses

end OuterRigidityCore
