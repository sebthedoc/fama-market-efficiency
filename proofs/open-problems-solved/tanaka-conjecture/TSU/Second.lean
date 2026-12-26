import TSU.Gauss
/-! # Layer (b4): second moments -/

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- matrix of second moments `E u uᵀ` -/
noncomputable def sec (P : Measure Ω) (u : Ω → Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, u ω i * u ω j ∂P

theorem MemLp.coord {u : Ω → Vec n} (hu : MemLp u 2 P) (i : Fin n) :
    MemLp (fun ω => u ω i) 2 P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Vec n →L[ℝ] ℝ).comp_memLp' hu

theorem memLp_of_coord {u : Ω → Vec n} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) : MemLp u 2 P := by
  have h : u = fun ω => ∑ i, (u ω i) • (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    funext ω
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (u ω)
    simpa using this.symm
  rw [h]
  exact memLp_finsetSum _ fun i _ => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (EuclideanSpace.basisFun (Fin n) ℝ i)).comp_memLp' (hu i)

theorem memLp_act (M : Matrix (Fin n) (Fin n) ℝ) {u : Ω → Vec n} (hu : MemLp u 2 P) :
    MemLp (fun ω => act M (u ω)) 2 P := by
  simp_rw [act_eq_clm]
  exact (toEuclideanCLM (𝕜 := ℝ) M : Vec n →L[ℝ] Vec n).comp_memLp' hu

theorem integrable_quad (M : Matrix (Fin n) (Fin n) ℝ) {u : Ω → Vec n} (hu : MemLp u 2 P) :
    Integrable (fun ω => quad M (u ω)) P := by
  simp only [quad, dotProduct, mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have := ((MemLp.coord hu i).integrable_mul (MemLp.coord hu j)).const_mul (M i j)
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]; ring

theorem integral_quad (M : Matrix (Fin n) (Fin n) ℝ) {u : Ω → Vec n} (hu : MemLp u 2 P) :
    ∫ ω, quad M (u ω) ∂P = (M * sec P u).trace := by
  have hi : ∀ i j, Integrable (fun ω => u ω i * (M i j * u ω j)) P := fun i j => by
    refine (((MemLp.coord hu i).integrable_mul (MemLp.coord hu j)).const_mul (M i j)).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  simp only [quad, dotProduct, mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sec, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only; ring

theorem sec_posSemidef {u : Ω → Vec n} (hu : MemLp u 2 P) : (sec P u).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j; simp [sec, mul_comm]
  · have e : star v ⬝ᵥ sec P u *ᵥ v = ∫ ω, (∑ i, v i * u ω i) ^ 2 ∂P := by
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, sec, Matrix.of_apply]
      have hi : ∀ i j, Integrable (fun ω => v i * (u ω i * u ω j * v j)) P := fun i j =>
        (((MemLp.coord hu i).integrable_mul (MemLp.coord hu j)).mul_const (v j)).const_mul (v i)
      simp_rw [sq, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hi i j).congr (Filter.Eventually.of_forall fun ω => by simp only; ring)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ =>
        (hi i j).congr (Filter.Eventually.of_forall fun ω => by simp only; ring)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
    rw [e]
    exact integral_nonneg fun ω => sq_nonneg _

/-- second moments of `Φ e + w` when `e` and `w` are uncorrelated -/
theorem sec_step (Φ : Matrix (Fin n) (Fin n) ℝ) {e w : Ω → Vec n} (he : MemLp e 2 P)
    (hw : MemLp w 2 P) (h0 : ∀ i j, ∫ ω, e ω i * w ω j ∂P = 0) :
    sec P (fun ω => act Φ (e ω) + w ω) = Φ * sec P e * Φᵀ + sec P w := by
  have hee : ∀ k l, Integrable (fun ω => e ω k * e ω l) P := fun k l =>
    (MemLp.coord he k).integrable_mul (MemLp.coord he l)
  have hew : ∀ k l, Integrable (fun ω => e ω k * w ω l) P := fun k l =>
    (MemLp.coord he k).integrable_mul (MemLp.coord hw l)
  have hww : ∀ k l, Integrable (fun ω => w ω k * w ω l) P := fun k l =>
    (MemLp.coord hw k).integrable_mul (MemLp.coord hw l)
  ext i j
  have e1 : ∀ ω, (act Φ (e ω) + w ω) i * (act Φ (e ω) + w ω) j
      = (∑ l, ∑ k, Φ i k * (e ω k * e ω l) * Φ j l)
        + ((∑ k, Φ i k * (e ω k * w ω j)) + (∑ l, Φ j l * (e ω l * w ω i)) + w ω i * w ω j) := by
    intro ω
    have a : ∀ i, (act Φ (e ω) + w ω) i = (∑ k, Φ i k * e ω k) + w ω i := by
      intro i; simp [act, mulVec, dotProduct]
    rw [a, a, add_mul, mul_add, mul_add, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_comm]
    have b1 : ∑ l, ∑ k, Φ i k * e ω k * (Φ j l * e ω l)
        = ∑ l, ∑ k, Φ i k * (e ω k * e ω l) * Φ j l :=
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    have b2 : ∑ k, Φ i k * e ω k * w ω j = ∑ k, Φ i k * (e ω k * w ω j) :=
      Finset.sum_congr rfl fun k _ => by ring
    have b3 : ∑ l, w ω i * (Φ j l * e ω l) = ∑ l, Φ j l * (e ω l * w ω i) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [b1, b2, b3]; ring
  simp only [sec, Matrix.of_apply, Matrix.add_apply]
  simp_rw [e1]
  have i1 : Integrable (fun ω => ∑ l, ∑ k, Φ i k * (e ω k * e ω l) * Φ j l) P :=
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ =>
      ((hee k l).const_mul _).mul_const _
  have i2 : Integrable (fun ω => ∑ k, Φ i k * (e ω k * w ω j)) P :=
    integrable_finsetSum _ fun k _ => (hew k j).const_mul _
  have i3 : Integrable (fun ω => ∑ l, Φ j l * (e ω l * w ω i)) P :=
    integrable_finsetSum _ fun k _ => (hew k i).const_mul _
  have i4 : Integrable (fun ω => (∑ k, Φ i k * (e ω k * w ω j))
      + (∑ l, Φ j l * (e ω l * w ω i))) P := i2.add i3
  have i5 : Integrable (fun ω => (∑ k, Φ i k * (e ω k * w ω j))
      + (∑ l, Φ j l * (e ω l * w ω i)) + w ω i * w ω j) P := i4.add (hww i j)
  rw [integral_add i1 i5, integral_add i4 (hww i j),
    integral_add i2 i3, integral_finsetSum _ fun k _ => (hew k j).const_mul _,
    integral_finsetSum _ fun k _ => (hew k i).const_mul _]
  simp_rw [integral_const_mul, h0]
  simp only [mul_zero, Finset.sum_const_zero, zero_add]
  congr 1
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ =>
      ((hee k l).const_mul _).mul_const _]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => ((hee k l).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_const_mul]

theorem memLp_of_law {S : Matrix (Fin n) (Fin n) ℝ} {u : Ω → Vec n} (hu : Measurable u)
    (h : P.map u = multivariateGaussian 0 S) : MemLp u 2 P := by
  have h1 : MemLp id 2 (P.map u) := by rw [h]; exact IsGaussian.memLp_two_id
  exact (memLp_map_measure_iff (by fun_prop) hu.aemeasurable).1 h1

theorem integral_coord_of_law {S : Matrix (Fin n) (Fin n) ℝ} {u : Ω → Vec n} (hu : Measurable u)
    (h : P.map u = multivariateGaussian 0 S) (i : Fin n) : ∫ ω, u ω i ∂P = 0 := by
  have h2 : ∫ ω, u ω i ∂P = ∫ y, (EuclideanSpace.proj (𝕜 := ℝ) i : Vec n →L[ℝ] ℝ) y ∂(P.map u) := by
    rw [integral_map hu.aemeasurable (by fun_prop)]; rfl
  rw [h2, h, ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
  simp

theorem sec_of_law {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {u : Ω → Vec n}
    (hu : Measurable u) (h : P.map u = multivariateGaussian 0 S) : sec P u = S := by
  have hL := memLp_of_law hu h
  ext i j
  have h1 := covariance_eval_multivariateGaussian (μ := 0) hS i j
  rw [← h, covariance_map (by fun_prop) (by fun_prop) hu.aemeasurable] at h1
  change cov[fun ω => u ω i, fun ω => u ω j; P] = S i j at h1
  rw [covariance_eq_sub (MemLp.coord hL i) (MemLp.coord hL j)] at h1
  have m1 := integral_coord_of_law hu h i
  simp only [Function.comp_def, m1, zero_mul, sub_zero, Pi.mul_apply] at h1
  exact h1

end TSU
