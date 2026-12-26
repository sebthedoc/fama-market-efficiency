import Mathlib

/-!
T2.md, Steps 1 and 2: the functions `c`, `z`, `H`, `G` of `x`, and the derivative of `G`.
-/

open Set Filter Topology

namespace MVT2

/-- Equation (2) of T2.md, left side minus right side. -/
noncomputable def ff (N e x z : ℝ) : ℝ :=
  (2*z-1)*(1+e*(1-x)*z) - N*√((1-x)*(z*(1-z)))

lemma ff_strictMono {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx1 : x < 1) {z w : ℝ}
    (hz : 1/2 ≤ z) (hzw : z < w) (hw : w ≤ 1) : ff N e x z < ff N e x w := by
  unfold ff
  have hs : 0 < 1 - x := by linarith
  have hes : 0 < e*(1-x) := mul_pos he hs
  have h1 : √((1-x)*(w*(1-w))) ≤ √((1-x)*(z*(1-z))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) hs.le)
  have h2 := mul_le_mul_of_nonneg_left h1 hN
  have h3 : (2*z-1)*(1+e*(1-x)*z) < (2*w-1)*(1+e*(1-x)*w) := by
    have h4 : e*(1-x)*z < e*(1-x)*w := mul_lt_mul_of_pos_left hzw hes
    have h5 : 0 < e*(1-x)*z := mul_pos hes (by linarith)
    nlinarith
  linarith

lemma ff_neg {N e x z : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx1 : x < 1)
    (hz0 : 0 < z) (hz : z < 1/2) : ff N e x z < 0 := by
  unfold ff
  have hes : 0 < e*(1-x)*z := mul_pos (mul_pos he (by linarith)) hz0
  have h2 := mul_nonneg hN (Real.sqrt_nonneg ((1-x)*(z*(1-z))))
  nlinarith

lemma ff_exists {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx1 : x < 1) :
    ∃ z, 1/2 ≤ z ∧ z < 1 ∧ ff N e x z = 0 := by
  have hs : 0 < 1 - x := by linarith
  have hc : ContinuousOn (ff N e x) (Icc (1/2) 1) := by unfold ff; fun_prop
  have h0 : ff N e x (1/2) ≤ 0 := by
    unfold ff
    have h2 := mul_nonneg hN (Real.sqrt_nonneg ((1-x)*(1/2*(1-1/2))))
    linarith
  have h1 : 0 < ff N e x 1 := by
    unfold ff
    have : 0 < e*(1-x) := mul_pos he hs
    simp; linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (by norm_num) hc ⟨h0, h1.le⟩
  refine ⟨z, hz.1, lt_of_le_of_ne hz.2 ?_, hz0⟩
  rintro rfl; linarith

open Classical in
/-- The root `z(x)` of equation (2) in `[1/2, 1)`. -/
noncomputable def zz (N e x : ℝ) : ℝ :=
  if h : ∃ z, 1/2 ≤ z ∧ z < 1 ∧ ff N e x z = 0 then h.choose else 1/2

lemma zz_spec {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx1 : x < 1) :
    1/2 ≤ zz N e x ∧ zz N e x < 1 ∧ ff N e x (zz N e x) = 0 := by
  have h := ff_exists hN he hx1
  unfold zz; rw [dite_eq_left h]; exact h.choose_spec

lemma zz_unique {N e x z : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx1 : x < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hz : ff N e x z = 0) : z = zz N e x := by
  obtain ⟨h1, h2, h3⟩ := zz_spec hN he hx1
  have hz2 : 1/2 ≤ z := by
    by_contra h; have := ff_neg hN he hx1 hz0 (not_le.mp h); linarith
  rcases lt_trichotomy z (zz N e x) with h | h | h
  · have := ff_strictMono hN he hx1 hz2 h h2.le; linarith
  · exact h
  · have := ff_strictMono hN he hx1 h1 h hz1.le; linarith

/-- A general form of the implicit function theorem in the plane. -/
lemma implicit_deriv {f : ℝ × ℝ → ℝ} {ζ : ℝ → ℝ} {x₀ A B : ℝ} (hB : B ≠ 0)
    (hf : HasStrictFDerivAt f
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, ζ x₀))
    (h0 : f (x₀, ζ x₀) = 0)
    (hu : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, ζ x₀), f p = 0 → p.2 = ζ p.1) :
    HasDerivAt ζ (-A/B) x₀ := by
  have hinv : ((A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 B hB), ?_⟩
    ext; simp
  have h1 := hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have h2 := hf.tendsto_implicitFunctionOfProdDomain hinv
  have h3 := hf.eventually_apply_implicitFunctionOfProdDomain hinv
  set ψ := hf.implicitFunctionOfProdDomain hinv
  have h4 : ψ =ᶠ[𝓝 x₀] ζ := by
    have h5 : Tendsto (fun x => (x, ψ x)) (𝓝 x₀) (𝓝 (x₀, ζ x₀)) :=
      tendsto_id.prodMk_nhds h2
    filter_upwards [h5.eventually hu, h3] with x hx hx3
    exact hx (hx3.trans h0)
  have hψ : HasDerivAt ψ (-A/B) x₀ := by
    have h6 := h1.hasFDerivAt.hasDerivAt
    convert h6 using 1
    have hi : ((A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ) =
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 B hB) : ℝ →L[ℝ] ℝ) := by
      ext; simp
    rw [hi, ContinuousLinearMap.inverse_equiv]
    simp [ContinuousLinearEquiv.unitsEquivAut]
    field_simp
  exact hψ.congr_of_eventuallyEq h4.symm

lemma zz_hasDerivAt {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx1 : x < 1) {z : ℝ}
    (hzz : z = zz N e x) :
    HasDerivAt (zz N e)
      ((2*z-1)*(e*(1-x)*z-1)/(2*(1-x)*
        (2*(1+e*(1-x)*z) + (2*z-1)*(e*(1-x)) + (2*z-1)^2*(1+e*(1-x)*z)/(2*(z*(1-z)))))) x := by
  obtain ⟨h1, h2, h3⟩ := zz_spec hN he hx1
  rw [← hzz] at h1 h2 h3
  have hs : 0 < 1 - x := by linarith
  have hz0 : 0 < z := by linarith
  have hd : 0 < 1 - z := by linarith
  have hW : 0 < (1-x)*(z*(1-z)) := by positivity
  have hS := Real.sqrt_pos.mpr hW
  have hSS := Real.sq_sqrt hW.le
  set S := √((1-x)*(z*(1-z))) with hSdef
  have hroot : N*S = (2*z-1)*(1+e*(1-x)*z) := by unfold ff at h3; linarith
  have hes : 0 < e*(1-x) := mul_pos he hs
  have hm : 0 ≤ 2*z-1 := by linarith
  set B := 2*(1+e*(1-x)*z) + (2*z-1)*(e*(1-x)) + (2*z-1)^2*(1+e*(1-x)*z)/(2*(z*(1-z))) with hB
  have hBpos : 0 < B := by positivity
  have hf : HasStrictFDerivAt (fun p : ℝ × ℝ => ff N e p.1 p.2)
      (((2*z-1)*(1-e*(1-x)*z)/(2*(1-x))) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, zz N e x) := by
    rw [← hzz]
    have p1 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, z) :=
      hasStrictFDerivAt_fst
    have p2 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, z) :=
      hasStrictFDerivAt_snd
    have q1 := (p1.const_sub 1)
    have q2 := (p2.const_sub 1)
    have r1 := ((p2.const_mul 2).sub_const 1).mul (((q1.const_mul e).mul p2).const_add 1)
    have r2 := ((q1.mul (p2.mul q2)).sqrt hW.ne').const_mul N
    have r := r1.sub r2
    unfold ff
    refine r.congr_fderiv ?_
    have hS2 : S ≠ 0 := hS.ne'
    have hNS : N/S = (2*z-1)*(1+e*(1-x)*z)/((1-x)*(z*(1-z))) := by
      rw [← hroot, ← hSS]; field_simp
    ext
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      simp
      rw [← hSdef]
      have : N*(S⁻¹*2⁻¹*(z*(1-z))) = N/S*(z*(1-z)/2) := by field_simp
      have e1 : (2*z-1)*(1-e*(1-x)*z)/(2*(1-x)) =
        -(2*z-1)*(e*z) + (2*z-1)*(1+e*(1-x)*z)/((1-x)*(z*(1-z)))*(z*(1-z)/2) := by
        field_simp; ring
      rw [e1, ← hNS]; field_simp
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      simp
      rw [← hSdef]
      have e1 : B = 2*(1+e*(1-x)*z) + (2*z-1)*(e*(1-x)) +
        (2*z-1)*(1+e*(1-x)*z)/((1-x)*(z*(1-z)))*((1-x)*(2*z-1)/2) := by
        rw [hB]; field_simp
      rw [e1, ← hNS]; field_simp; ring
  have hd' := implicit_deriv hBpos.ne' hf (zz_spec hN he hx1).2.2 (by
    rw [← hzz]
    have o1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, z), p.1 < 1 :=
      continuous_fst.continuousAt.eventually_lt continuousAt_const hx1
    have o2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, z), p.2 < 1 :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const h2
    have o3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, z), 0 < p.2 :=
      continuousAt_const.eventually_lt continuous_snd.continuousAt hz0
    filter_upwards [o1, o2, o3] with p q1 q2 q3 hp
    exact zz_unique hN he q1 q3 q2 hp)
  convert hd' using 1
  field_simp
  ring

end MVT2
