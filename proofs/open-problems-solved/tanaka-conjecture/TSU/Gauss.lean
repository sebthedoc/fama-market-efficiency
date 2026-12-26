import TSU.Statement

/-!
# Layer (b2): the density of a nonsingular multivariate Gaussian measure
-/

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal MatrixOrder

namespace TSU

variable {n : ℕ}

/-- `xᵀ M x`. -/
noncomputable def quad (M : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) : ℝ := x.ofLp ⬝ᵥ M *ᵥ x.ofLp

/-- logarithm of the Gaussian density with mean `m` and covariance `S`. -/
noncomputable def logN (S : Matrix (Fin n) (Fin n) ℝ) (m x : Vec n) : ℝ :=
  -((n : ℝ) / 2) * log (2 * π) - (1 / 2) * log S.det - (1 / 2) * quad S⁻¹ (x - m)

@[fun_prop]
theorem measurable_quad (M : Matrix (Fin n) (Fin n) ℝ) : Measurable (quad M) := by
  have : Continuous (quad M) := by unfold quad dotProduct mulVec dotProduct; fun_prop
  exact this.measurable

@[fun_prop]
theorem measurable_act (M : Matrix (Fin n) (Fin n) ℝ) : Measurable (act M) := by
  have : Continuous (act M) := by
    unfold act
    exact (PiLp.continuous_toLp 2 _).comp
      (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))
  exact this.measurable

theorem act_eq_clm (M : Matrix (Fin n) (Fin n) ℝ) (x : Vec n) :
    act M x = toEuclideanCLM (𝕜 := ℝ) M x := by
  ext i; simp [act]

theorem stdGaussian_eq_withDensity :
    stdGaussian (Vec n) = volume.withDensity
      (fun x => ENNReal.ofReal (exp (-((n : ℝ) / 2) * log (2 * π) - (1 / 2) * ‖x‖ ^ 2))) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hsplit : ∀ x : Vec n, exp (-((n : ℝ) / 2) * log (2 * π) - (1 / 2) * ‖x‖ ^ 2)
      = (2 * π) ^ (-((n : ℝ) / 2)) * exp (-(1 / 2) * ‖x‖ ^ 2) := by
    intro x
    rw [rpow_def_of_pos hpi, ← exp_add]; ring_nf
  have hInt : Integrable (fun x : Vec n =>
      exp (-((n : ℝ) / 2) * log (2 * π) - (1 / 2) * ‖x‖ ^ 2)) := by
    simp_rw [hsplit]
    refine Integrable.const_mul ?_ _
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec n) (b := (1 / 2 : ℂ))
      (by norm_num) 0 0
    refine (this.re).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [zero_mul, add_zero]
    have e : (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-(1 / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_exp]; rfl
  have : IsFiniteMeasure ((volume : Measure (Vec n)).withDensity
      (fun x => ENNReal.ofReal (exp (-((n : ℝ) / 2) * log (2 * π) - (1 / 2) * ‖x‖ ^ 2)))) :=
    isFiniteMeasure_withDensity_ofReal hInt.2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vec n) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have e1 : ∀ x : Vec n, (ENNReal.ofReal
      (exp (-((n : ℝ) / 2) * log (2 * π) - (1 / 2) * ‖x‖ ^ 2))).toReal
        • Complex.exp ((inner ℝ x t : ℝ) * Complex.I)
      = (((2 * π) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)
        * Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * (inner ℝ t x : ℝ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (exp_pos _).le, hsplit, Complex.real_smul, Complex.ofReal_mul,
      mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast; ring
  simp_rw [e1]
  rw [integral_const_mul, h]
  have e2 : ((π : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (Vec n) : ℂ) / 2)
      = (((2 * π) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hpi.le]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    push_cast
    congr 1; ring
  rw [e2, ← mul_assoc, ← Complex.ofReal_mul, ← rpow_add hpi]
  simp only [neg_add_cancel, rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {φ : α → β} (hφ : Measurable φ) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ φ)).map φ = (μ.map φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hφ]
  rfl

theorem multivariateGaussian_eq_withDensity {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (m : Vec n) :
    multivariateGaussian m S = volume.withDensity (fun x => ENNReal.ofReal (exp (logN S m x))) := by
  set R := CFC.sqrt S with hR
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S (nonneg_iff_posSemidef.2 hS.posSemidef)
  have hRpsd : R.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)
  have hRT : Rᵀ = R := hRpsd.isHermitian
  have hdet : R.det * R.det = S.det := by rw [← det_mul, hRR]
  have hSd : 0 < S.det := hS.det_pos
  have hRd : 0 < R.det := lt_of_le_of_ne hRpsd.det_nonneg fun h => by
    rw [← h] at hdet; simp at hdet; linarith
  have hRu : IsUnit R.det := hRd.ne'.isUnit
  set φ : Vec n → Vec n := fun x => m + toEuclideanCLM (𝕜 := ℝ) R x with hφ
  have hφm : Measurable φ := by fun_prop
  have hq : ∀ x, quad S⁻¹ (φ x - m) = ‖x‖ ^ 2 := by
    intro x
    have e : (φ x - m).ofLp = R *ᵥ x.ofLp := by simp [hφ]
    have e2 : R * (S⁻¹ * R) = 1 := by
      rw [← hRR, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRu,
        Matrix.mul_one, Matrix.mul_nonsing_inv _ hRu]
    rw [quad, e, mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, hRT, e2, one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hl : log S.det = 2 * log R.det := by rw [← hdet, log_mul hRd.ne' hRd.ne']; ring
  have hvol : (volume : Measure (Vec n)).map φ = ENNReal.ofReal (R.det)⁻¹ • volume := by
    have h1 : φ = (fun x => m + x) ∘ (toEuclideanCLM (𝕜 := ℝ) R : Vec n →L[ℝ] Vec n) := rfl
    have hd : LinearMap.det ((toEuclideanCLM (𝕜 := ℝ) R : Vec n →L[ℝ] Vec n) : Vec n →ₗ[ℝ] Vec n)
        = R.det := by
      rw [← LinearMap.det_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis R]
      congr 1
    rw [h1, ← Measure.map_map (measurable_const_add m) (by fun_prop)]
    have h2 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec n))
      (f := ((toEuclideanCLM (𝕜 := ℝ) R : Vec n →L[ℝ] Vec n) : Vec n →ₗ[ℝ] Vec n))
      (by rw [hd]; exact hRd.ne')
    rw [hd, abs_of_pos (inv_pos.2 hRd)] at h2
    erw [h2]
    rw [Measure.map_smul, (measurePreserving_add_left volume m).map_eq]
    exact (measurable_const_add m).aemeasurable
  have hcomp : (fun x : Vec n =>
      ENNReal.ofReal (exp (-((n : ℝ) / 2) * log (2 * π) - (1 / 2) * ‖x‖ ^ 2)))
      = (fun y => ENNReal.ofReal R.det * ENNReal.ofReal (exp (logN S m y))) ∘ φ := by
    funext x
    simp only [Function.comp, logN, hq, hl]
    rw [← ENNReal.ofReal_mul hRd.le]
    congr 1
    have : R.det * exp (-((n : ℝ) / 2) * log (2 * π) - 1 / 2 * (2 * log R.det) - 1 / 2 * ‖x‖ ^ 2)
        = exp (log R.det + (-((n : ℝ) / 2) * log (2 * π) - 1 / 2 * (2 * log R.det)
          - 1 / 2 * ‖x‖ ^ 2)) := by rw [exp_add, exp_log hRd]
    rw [this]; ring_nf
  have hmeas : Measurable fun y : Vec n => ENNReal.ofReal (exp (logN S m y)) := by
    unfold logN; fun_prop
  rw [multivariateGaussian, stdGaussian_eq_withDensity, hcomp]
  change Measure.map φ _ = _
  rw [map_withDensity_comp hφm (by fun_prop), hvol, withDensity_smul_measure]
  have : (fun y : Vec n => ENNReal.ofReal R.det * ENNReal.ofReal (exp (logN S m y)))
      = ENNReal.ofReal R.det • fun y => ENNReal.ofReal (exp (logN S m y)) := rfl
  rw [this, withDensity_smul _ hmeas, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hRd).le,
    inv_mul_cancel₀ hRd.ne']
  simp

@[fun_prop]
theorem measurable_logN {α : Type*} [MeasurableSpace α] (S : Matrix (Fin n) (Fin n) ℝ)
    {f g : α → Vec n} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => logN S (f a) (g a) := by unfold logN; fun_prop

/-- Sum of independent Gaussians: `Φ x + w` with `x ~ N(z, P)`, `w ~ N(0, Q)`. -/
theorem gaussian_step {P Q Φ : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (z : Vec n) :
    ((multivariateGaussian z P).prod (multivariateGaussian 0 Q)).map
      (fun p => act Φ p.1 + p.2) = multivariateGaussian (act Φ z) (Φ * P * Φᵀ + Q) := by
  have hV : (Φ * P * Φᵀ + Q).PosSemidef := (hP.mul_mul_conjTranspose_same Φ).add hQ
  have : IsProbabilityMeasure (((multivariateGaussian z P).prod (multivariateGaussian 0 Q)).map
      (fun p => act Φ p.1 + p.2)) := isProb_map (by fun_prop : Measurable fun p : Vec n × Vec n => act Φ p.1 + p.2).aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hin : ∀ x : Vec n, inner ℝ (act Φ x) t = inner ℝ x (act Φᵀ t) := by
    intro x
    simp only [act, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have e : ∀ p : Vec n × Vec n, Complex.exp ((inner ℝ (act Φ p.1 + p.2) t : ℝ) * Complex.I)
      = Complex.exp ((inner ℝ p.1 (act Φᵀ t) : ℝ) * Complex.I)
        * Complex.exp ((inner ℝ p.2 t : ℝ) * Complex.I) := by
    intro p
    rw [inner_add_left, hin, ← Complex.exp_add]; push_cast; ring_nf
  simp_rw [e]
  rw [integral_prod_mul (f := fun x : Vec n => Complex.exp ((inner ℝ x (act Φᵀ t) : ℝ) * Complex.I))
    (g := fun x : Vec n => Complex.exp ((inner ℝ x t : ℝ) * Complex.I)), ← charFun_apply,
    ← charFun_apply, charFun_multivariateGaussian hP, charFun_multivariateGaussian hQ,
    charFun_multivariateGaussian hV, ← Complex.exp_add]
  congr 1
  have e3 : (act Φᵀ t).ofLp ⬝ᵥ P *ᵥ (act Φᵀ t).ofLp = t.ofLp ⬝ᵥ (Φ * P * Φᵀ) *ᵥ t.ofLp := by
    simp only [act]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t.ofLp, ← mulVec_transpose]
  have e4 : inner ℝ (act Φᵀ t) z = inner ℝ t (act Φ z) := by
    rw [real_inner_comm, ← hin, real_inner_comm]
  rw [e3, e4, add_mulVec, dotProduct_add]
  simp only [inner_zero_right]
  push_cast; ring

end TSU
