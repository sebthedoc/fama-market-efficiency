import Mathlib

/-!
PROOF.md, Step 3: the inequality at the maximum point, in real numbers only.
-/

namespace KX

/-- The two terms with the Sharpe ratio, after completing the square. `x2 = σ_F² (X_A² + X_B²)`,
`τ = Z₃ + R D`, `u = σ ψ'`, `T = R - ε h`, `Q = W - R T`, `F` the term of the drift of supply. -/
lemma s3_core {x2 τ u R T W Q ψ γ F : ℝ} (hW : 0 < W) (hψ : 0 < ψ) (hγ : 0 < γ)
    (hx : γ*R^2 ≤ x2) (hR : W*ψ < R) (hT : W*ψ < T) (hQ : Q = W - R*T) (hQ0 : 0 < Q)
    (hu : u^2 ≤ 2*γ*ψ^4) (hF : F ≤ γ/2*ψ) :
    F ≤ (x2+τ^2)/(R*Q) - W*u*τ/Q := by
  have hWψ : 0 < W*ψ := by positivity
  have hR0 : 0 < R := hWψ.trans hR
  have hT0 : 0 < T := hWψ.trans hT
  have hQW : Q ≤ W := by have := mul_pos hR0 hT0; linarith
  -- `W ψ² < 1`
  have h1 : (W*ψ)*(W*ψ) < W := by
    have := mul_lt_mul'' hR hT hWψ.le hWψ.le
    linarith
  have h2 : W*ψ^2 ≤ 1 := by
    have : W*(W*ψ^2) ≤ W*1 := by linarith
    exact le_of_mul_le_mul_left this hW
  have h3 : (W*u)^2 ≤ 2*γ := by
    have a : (W*u)^2 ≤ W^2*(2*γ*ψ^4) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hu (by positivity)
    have b : (W*ψ^2)^2 ≤ 1 := pow_le_one₀ (by positivity) h2
    have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*γ)
    linarith
  have h4 : γ/2*R^2 ≤ x2 + τ^2 - R*(W*u)*τ := by
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
    nlinarith [sq_nonneg (τ - R*(W*u)/2)]
  have e : (x2+τ^2)/(R*Q) - W*u*τ/Q = (x2 + τ^2 - R*(W*u)*τ)/(R*Q) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have h5 : F*(R*Q) ≤ γ/2*ψ*(R*Q) := mul_le_mul_of_nonneg_right hF (by positivity)
  have h6 : γ/2*ψ*(R*Q) ≤ γ/2*ψ*(R*W) := by gcongr
  have h7 : γ/2*ψ*(R*W) ≤ γ/2*R^2 := by
    have := mul_le_mul_of_nonneg_left hR.le (by positivity : 0 ≤ γ/2*R)
    linarith
  linarith

/-- The majorant `ψ = a √(y² + c²)` and its derivatives. -/
noncomputable def s3_psi (a c y : ℝ) : ℝ := a*√(y^2+c^2)

lemma s3_root_pos {c : ℝ} (hc : 0 < c) (y : ℝ) : 0 < √(y^2+c^2) := Real.sqrt_pos.mpr (by positivity)

lemma s3_psi_deriv (a : ℝ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (s3_psi a c) (a*(y/√(y^2+c^2))) y := by
  have h := (((hasDerivAt_pow 2 y).add_const (c^2)).sqrt (by positivity)).const_mul a
  refine h.congr_deriv ?_
  have := s3_root_pos hc y
  norm_num; field_simp; simp

lemma s3_psi_deriv2 (a : ℝ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    HasDerivAt (fun y => a*(y/√(y^2+c^2))) (a*(c^2/√(y^2+c^2)^3)) y := by
  have hq := s3_root_pos hc y
  have hr : HasDerivAt (fun y => √(y^2+c^2)) (y/√(y^2+c^2)) y := by
    have h := ((hasDerivAt_pow 2 y).add_const (c^2)).sqrt (by positivity)
    refine h.congr_deriv ?_
    norm_num; field_simp
  have h := ((hasDerivAt_id y).div hr hq.ne').const_mul a
  refine h.congr_deriv ?_
  have h2 := Real.sq_sqrt (by positivity : 0 ≤ y^2+c^2)
  simp only [id]
  field_simp
  rw [h2]; ring

/-- What Step 3 needs of `ψ`. -/
lemma s3_psi_facts {a c r s γ : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) (hγ : 0 < γ)
    (hs : s^2 ≤ 2*r*c^2) (h1 : 2*s^2 ≤ 27*a^2*γ*c^4) (y : ℝ) :
    0 < s3_psi a c y ∧ (s*(a*(y/√(y^2+c^2))))^2 ≤ 2*γ*(s3_psi a c y)^4 ∧
      0 ≤ y*(a*(y/√(y^2+c^2))) ∧ s^2/2*(a*(c^2/√(y^2+c^2)^3)) ≤ r*s3_psi a c y := by
  have hq0 := s3_root_pos hc y
  have hq2 : √(y^2+c^2)^2 = y^2+c^2 := Real.sq_sqrt (by positivity)
  have hqc : c ≤ √(y^2+c^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
  unfold s3_psi
  generalize √(y^2+c^2) = q at *
  have hc4 : c^4 ≤ q^4 := pow_le_pow_left₀ hc.le hqc 4
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have e : (s*(a*(y/q)))^2 = s^2*a^2*y^2/q^2 := by field_simp
    have f : 27/4*c^4*y^2 ≤ q^6 := by
      have e6 : q^6 = (y^2+c^2)^3 := by rw [← hq2]; ring
      have : (y^2+c^2)^3 - 27/4*c^4*y^2 = (y^2-c^2/2)^2*(y^2+4*c^2) := by ring
      have h0 : 0 ≤ (y^2-c^2/2)^2*(y^2+4*c^2) := by positivity
      rw [e6]; linarith
    rw [e, div_le_iff₀ (by positivity)]
    have f1 := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2*γ*a^4)
    have f2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ a^2*y^2/2)
    linarith
  · have : y*(a*(y/q)) = a*(y^2/q) := by ring
    rw [this]; positivity
  · have e : s^2/2*(a*(c^2/q^3)) = a*(s^2/2*c^2/q^3) := by ring
    have e' : r*(a*q) = a*(r*q) := by ring
    rw [e, e']
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (r*c^2)*c^2 := by gcongr; linarith
      _ = r*c^4 := by ring
      _ ≤ r*q^4 := mul_le_mul_of_nonneg_left hc4 hr.le
      _ = _ := by ring

end KX
