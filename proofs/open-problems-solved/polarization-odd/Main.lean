import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

open MeasureTheory Finset

namespace Polar

/-- The polarization of `n` beliefs: the mean of the squares minus the square of the mean. -/
noncomputable def polar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1/(n:ℝ)) * ∑ i, x i ^ 2 - ((1/(n:ℝ)) * ∑ i, x i)^2

/-- `v` is the expected polarization of `n` agents under some joint information, prior `μ`. -/
def Achievable (n : ℕ) (μ v : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (A : Set Ω) (G : Fin n → MeasurableSpace Ω),
    MeasurableSet A ∧ (∀ i, G i ≤ mΩ) ∧ P.real A = μ ∧
    v = ∫ ω, polar (fun i => (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω) ∂P

section upper
variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit m in
lemma ind_int {A : Set Ω} (hA : MeasurableSet A) : Integrable (A.indicator (fun _ => (1:ℝ))) P :=
  (integrable_const (1:ℝ)).indicator hA

lemma post_mem {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∀ᵐ ω ∂P, (P[A.indicator (fun _ => (1:ℝ)) | m]) ω ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hm : m ≤ mΩ
  · have h0 : 0 ≤ᵐ[P] P[A.indicator (fun _ => (1:ℝ)) | m] :=
      condExp_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    have h1 : P[A.indicator (fun _ => (1:ℝ)) | m] ≤ᵐ[P] P[(fun _ => (1:ℝ)) | m] :=
      condExp_mono (ind_int hA) (integrable_const _)
        (Filter.Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
    rw [condExp_const hm] at h1
    filter_upwards [h0, h1] with ω a b
    exact ⟨a, b⟩
  · rw [condExp_of_not_le hm]
    exact Filter.Eventually.of_forall fun ω => ⟨le_rfl, zero_le_one⟩

set_option maxHeartbeats 1000000 in
/-- a bounded measurable function of a posterior is orthogonal to its error -/
lemma orth {A : Set Ω} (hA : MeasurableSet[mΩ] A) (hm : m ≤ mΩ)
    {l : ℝ → ℝ} (hl : Measurable l) {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |l x| ≤ M) :
    Integrable (fun ω => l ((P[A.indicator (fun _ => (1:ℝ)) | m]) ω) *
      (A.indicator (fun _ => (1:ℝ)) ω - (P[A.indicator (fun _ => (1:ℝ)) | m]) ω)) P ∧
    ∫ ω, l ((P[A.indicator (fun _ => (1:ℝ)) | m]) ω) *
      (A.indicator (fun _ => (1:ℝ)) ω - (P[A.indicator (fun _ => (1:ℝ)) | m]) ω) ∂P = 0 := by
  set X := P[A.indicator (fun _ => (1:ℝ)) | m] with hX
  have sm : StronglyMeasurable[m] X := stronglyMeasurable_condExp
  have sl : StronglyMeasurable[m] (fun ω => l (X ω)) := (hl.comp sm.measurable).stronglyMeasurable
  have bd : ∀ᵐ ω ∂P, ‖l (X ω)‖ ≤ M := by
    filter_upwards [post_mem (m := m) hA] with ω h using hM _ h
  have i1 : Integrable (fun ω => l (X ω) * A.indicator (fun _ => (1:ℝ)) ω) P :=
    (ind_int hA).bdd_mul (sl.mono hm).aestronglyMeasurable bd
  have i2 : Integrable (fun ω => l (X ω) * X ω) P :=
    integrable_condExp.bdd_mul (sl.mono hm).aestronglyMeasurable bd
  have e : ∫ ω, l (X ω) * A.indicator (fun _ => (1:ℝ)) ω ∂P = ∫ ω, l (X ω) * X ω ∂P := by
    rw [← integral_condExp hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left sl i1 (ind_int hA))
  constructor
  · exact (i1.sub i2).congr (Filter.Eventually.of_forall fun ω => (mul_sub _ _ _).symm)
  · simp only [mul_sub]
    rw [integral_sub i1 i2, e, sub_self]

omit m in
lemma polar_int {n : ℕ} {A : Set Ω} (hA : MeasurableSet A) {G : Fin n → MeasurableSpace Ω} (hG : ∀ i, G i ≤ mΩ) :
    Integrable (fun ω => polar (fun i => (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω)) P := by
  have ms : ∀ i, AEStronglyMeasurable (P[A.indicator (fun _ => (1:ℝ)) | G i]) P := fun i =>
    (stronglyMeasurable_condExp.mono (hG i)).aestronglyMeasurable
  have hall : ∀ᵐ ω ∂P, ∀ i, (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω ∈ Set.Icc (0:ℝ) 1 :=
    ae_all_iff.2 fun i => post_mem (m := G i) hA
  have m1 : AEStronglyMeasurable (fun ω => polar (fun i => (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω)) P := by
    have a1 := Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => (ms i).pow 2
    have a2 := Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ms i
    exact (a1.const_mul (1/(n:ℝ))).sub ((a2.const_mul (1/(n:ℝ))).pow 2)
  refine Integrable.of_bound m1 (|1/(n:ℝ)| * n + (|1/(n:ℝ)| * n)^2) ?_
  filter_upwards [hall] with ω h
  have s1 : |∑ i, (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω ^ 2| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (h i).1 (h i).2
  have s2 : |∑ i, (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    rw [abs_of_nonneg (h i).1]; exact (h i).2
  unfold polar
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_pow, abs_mul, abs_mul]
  gcongr

omit m in
/-- the bound by a multiplier `l` and two numbers -/
lemma upper {n : ℕ} {l : ℝ → ℝ} (hl : Measurable l) {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |l x| ≤ M)
    {u1 u0 : ℝ}
    (h1 : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → polar x + ∑ i, l (x i) * (1 - x i) ≤ u1)
    (h0 : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) → polar x + ∑ i, l (x i) * (0 - x i) ≤ u0)
    {μ v : ℝ} (hv : Achievable n μ v) : v ≤ μ * u1 + (1-μ) * u0 := by
  obtain ⟨Ω, mΩ, P, hP, A, G, hA, hG, hμ, rfl⟩ := hv
  have o := fun i => orth (P := P) hA (hG i) hl hM
  have e : ∫ ω, polar (fun i => (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω) ∂P
      = ∫ ω, (polar (fun i => (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω) + ∑ i, l ((P[A.indicator (fun _ => (1:ℝ)) | G i]) ω) *
      (A.indicator (fun _ => (1:ℝ)) ω - (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω)) ∂P := by
    rw [integral_add (polar_int hA hG) (integrable_finsetSum _ fun i _ => (o i).1),
      integral_finsetSum _ (fun i _ => (o i).1)]
    simp [fun i => (o i).2]
  rw [e]
  have r : ∫ ω, (u0 + (u1-u0) * A.indicator (fun _ => (1:ℝ)) ω) ∂P = μ * u1 + (1-μ) * u0 := by
    rw [integral_add (integrable_const _) ((ind_int hA).const_mul _), integral_const_mul,
      integral_indicator_const _ hA, hμ]
    simp; ring
  rw [← r]
  refine integral_mono_ae ((polar_int hA hG).add (integrable_finsetSum _ fun i _ => (o i).1))
    ((integrable_const _).add ((ind_int hA).const_mul _)) ?_
  filter_upwards [ae_all_iff.2 fun i => post_mem (P := P) (m := G i) hA] with ω h
  by_cases w : ω ∈ A
  · have := h1 _ h
    simp only [Set.indicator_of_mem w]; linarith
  · have := h0 _ h
    simp only [Set.indicator_of_notMem w]; linarith
end upper

lemma polar_neg {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) : polar (fun i => 1 - x i) = polar x := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  unfold polar
  simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp; ring

lemma symm {n : ℕ} (hn : n ≠ 0) {μ v : ℝ} (h : Achievable n μ v) : Achievable n (1-μ) v := by
  obtain ⟨Ω, mΩ, P, hP, A, G, hA, hG, hμ, rfl⟩ := h
  refine ⟨Ω, mΩ, P, hP, Aᶜ, G, hA.compl, hG, by rw [probReal_compl_eq_one_sub hA, hμ], ?_⟩
  have c : ∀ i, P[Aᶜ.indicator (fun _ => (1:ℝ)) | G i] =ᵐ[P] fun ω => 1 - (P[A.indicator (fun _ => (1:ℝ)) | G i]) ω := by
    intro i
    have : Aᶜ.indicator (fun _ => (1:ℝ)) = (fun _ => (1:ℝ)) - A.indicator (fun _ => (1:ℝ)) := by
      rw [Set.indicator_compl]
    rw [this]
    have k := condExp_sub (μ := P) (integrable_const (1:ℝ)) (ind_int hA) (G i)
    rw [condExp_const (hG i)] at k
    filter_upwards [k] with ω hω
    rw [hω]; rfl
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 c] with ω h
  simp only [h]
  exact (polar_neg hn _).symm

/-- finitely many weighted profiles, handed out in random (cyclic) order, are a joint information -/
lemma realize {n : ℕ} [NeZero n] {K ι : Type} [Fintype K] [Fintype ι] (e : ι ≃ Fin n)
    (w : K → ℝ) (θ : K → Prop) [DecidablePred θ] (l : K → ι → ℝ) (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1)
    (bal : ∀ g : ℝ → ℝ, ∑ k, w k * ∑ j, g (l k j) * ((if θ k then 1 else 0) - l k j) = 0) :
    Achievable n (∑ k, w k * (if θ k then 1 else 0)) (∑ k, w k * polar (fun i => l k (e.symm i))) := by
  classical
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let _ : MeasurableSpace (K × Fin n) := ⊤
  let p : K × Fin n → ℝ := fun ω => w ω.1 / n
  have p0 : ∀ ω, 0 ≤ p ω := fun ω => div_nonneg (hw _) (Nat.cast_nonneg _)
  let P : Measure (K × Fin n) := ∑ ω, ENNReal.ofReal (p ω) • Measure.dirac ω
  have int : ∀ f : K × Fin n → ℝ, ∫ ω, f ω ∂P = ∑ ω, p ω * f ω := by
    intro f
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (p0 ω), smul_eq_mul]
    · intro ω _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => p0 ω, Fintype.sum_prod_type]
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ n0, h1]
    simp
  let A : Set (K × Fin n) := {ω | θ ω.1}
  let X : Fin n → K × Fin n → ℝ := fun i ω => l ω.1 (e.symm (i + ω.2))
  have indA : ∀ ω, A.indicator (fun _ => (1:ℝ)) ω = if θ ω.1 then 1 else 0 := fun ω => by
    simp [A, Set.indicator_apply]
  have mt : ∀ f : K × Fin n → ℝ, Measurable f := fun f => measurable_from_top
  have fin : ∀ f : K × Fin n → ℝ, Integrable f P := fun f => Integrable.of_finite
  have hX : ∀ i, X i =ᵐ[P] P[A.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap (X i) inferInstance] := by
    intro i
    refine ae_eq_condExp_of_forall_setIntegral_eq le_top (fin _) (fun s _ _ => (fin _).integrableOn) ?_ ?_
    · rintro s ⟨t, ht, rfl⟩ _
      rw [← integral_indicator (by trivial), ← integral_indicator (by trivial), int, int, ← sub_eq_zero,
        ← Finset.sum_sub_distrib]
      have b := bal (t.indicator (fun _ => (1:ℝ)))
      have : ∑ k, w k * ∑ j, t.indicator (fun _ => (1:ℝ)) (l k j) * ((if θ k then 1 else 0) - l k j)
         = - ∑ ω, (p ω * (X i ⁻¹' t).indicator (X i) ω * n - p ω * (X i ⁻¹' t).indicator (A.indicator fun _ => (1:ℝ)) ω * n) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Equiv.sum_comp ((Equiv.addLeft i).trans e.symm)]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases q : l k (e.symm (i + j)) ∈ t
        · have q' : (k, j) ∈ X i ⁻¹' t := q
          simp only [Equiv.trans_apply, Equiv.coe_addLeft, Set.indicator_of_mem q, Set.indicator_of_mem q', indA, X, p]
          field_simp; ring
        · have q' : (k, j) ∉ X i ⁻¹' t := q
          simp only [Equiv.trans_apply, Equiv.coe_addLeft, Set.indicator_of_notMem q, Set.indicator_of_notMem q']
          ring
      rw [b] at this
      simp only [← sub_mul, ← Finset.sum_mul] at this
      have k := mul_eq_zero.1 (neg_eq_zero.1 this.symm)
      exact k.resolve_right n0
    · exact (Measurable.stronglyMeasurable (comap_measurable (X i))).aestronglyMeasurable
  refine ⟨K × Fin n, ⊤, P, hP, A, fun i => MeasurableSpace.comap (X i) inferInstance, trivial, fun i => le_top, ?_, ?_⟩
  · have : P.real A = ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂P := by
      rw [integral_indicator_const _ (by trivial)]; simp
    rw [this, int, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases q : θ k <;> simp [indA, p, q]
    field_simp
  · have : ∫ ω, polar (fun i => (P[A.indicator (fun _ => (1:ℝ)) | MeasurableSpace.comap (X i) inferInstance]) ω) ∂P
        = ∫ ω, polar (fun i => X i ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 hX] with ω h
      simp only [h]
    rw [this, int, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have r : ∀ j, polar (fun i => X i (k, j)) = polar (fun i => l k (e.symm i)) := by
      intro j
      unfold polar
      simp only [X]
      rw [Equiv.sum_comp (Equiv.addRight j) (fun i => l k (e.symm i)^2) |>.symm,
        Equiv.sum_comp (Equiv.addRight j) (fun i => l k (e.symm i)) |>.symm]
      rfl
    simp only [r, p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

noncomputable section

/-- the multiplier: a straight line below `b`, the curve `-(b²+x²)(1-x)/x` above -/
def F (b x : ℝ) : ℝ := if x ≤ b then -2*b*(1-x) else -(b^2+x^2)*(1-x)/x

/-- what an agent with posterior `x` leaves on the table -/
def C (h b x : ℝ) : ℝ := x^2 - x + b^2 - 2*h^2 - 2*h*(h-x) - F b x

lemma bracket {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hqr : q ≤ 2*r) :
    0 ≤ (1+r)/2 - q + q^2*(1-r)*(1+r)^2/4 := by
  by_cases h : r ≤ 1/3
  · nlinarith [mul_nonneg (mul_nonneg (sq_nonneg q) (sub_nonneg.2 hr1)) (sq_nonneg (1+r))]
  · push Not at h
    have h1 : (4/9 : ℝ)*1 ≤ (1-r)*(1+r)^2 + (4/9)*1 := by nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sq_nonneg (1+r))]
    -- tangent to q²: q² ≥ 2 q0 q - q0² with q0 = 1, then q0 = 2r
    by_cases h2 : r ≤ 1/2
    · have e1 : q^2 ≥ 4*r*q - 4*r^2 := by nlinarith [sq_nonneg (q-2*r)]
      have e2 : 0 ≤ (1-r)*(1+r)^2/4 := by have := mul_nonneg (sub_nonneg.2 hr1) (sq_nonneg (1+r)); linarith
      have e3 : (1-r)*(1+r)^2/4*(4*r*q-4*r^2) ≤ (1-r)*(1+r)^2/4*q^2 := mul_le_mul_of_nonneg_left e1 e2
      have e4 : (1-r)*(1+r)^2*r ≤ 1 := by nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr1), mul_nonneg (mul_nonneg hr0 hr0) (sub_nonneg.2 hr1), mul_nonneg (mul_nonneg (mul_nonneg hr0 hr0) hr0) (sub_nonneg.2 hr1)]
      have e5 : 0 ≤ (1-3*r)/2 + r^2*(1-r)*(1+r)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h2)) hr0, mul_nonneg (mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h2)) (mul_nonneg hr0 hr0), mul_nonneg (mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h2)) (mul_nonneg (mul_nonneg hr0 hr0) hr0)]
      nlinarith [mul_nonneg (sub_nonneg.2 hqr) (sub_nonneg.2 e4)]
    · push Not at h2
      have e1 : q^2 ≥ 2*q - 1 := by nlinarith [sq_nonneg (q-1)]
      have e2 : 0 ≤ (1-r)*(1+r)^2/4 := by have := mul_nonneg (sub_nonneg.2 hr1) (sq_nonneg (1+r)); linarith
      have e3 : (1-r)*(1+r)^2/4*(2*q-1) ≤ (1-r)*(1+r)^2/4*q^2 := mul_le_mul_of_nonneg_left e1 e2
      have e4 : (1-r)*(1+r)^2/2 ≤ 1 := by nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr1), mul_nonneg (mul_nonneg hr0 hr0) (sub_nonneg.2 hr1)]
      have e5 : 0 ≤ (1-r)*((1+r)^2-2)/4 := by
        have : 0 ≤ (1+r)^2-2 := by nlinarith
        have := mul_nonneg (sub_nonneg.2 hr1) this; linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 e4)]

lemma item {z s g : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    0 ≤ z^3*(1-s)^2/4 + s*(g-1/2) + 1 - 3/2*z + z^3/(4*g) := by
  have hz3 : 0 ≤ z^3 := by positivity
  have hz31 : z^3 ≤ 1 := pow_le_one₀ hz0 hz1
  have hc : 0 ≤ 1 - 3/2*z + z^3/2 := by nlinarith [mul_nonneg (sq_nonneg (1-z)) (by linarith : (0:ℝ) ≤ z+2)]
  by_cases h : s ≤ z^3/4
  · have h1 : z^3/4*(2-g) ≤ z^3/(4*g) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hz3 (sq_nonneg (g-1))]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hg1), mul_nonneg hs0 (sub_nonneg.2 hz31), mul_nonneg hz3 (sq_nonneg s)]
  · push Not at h
    set q := Real.sqrt (z^3) with hq
    set r := Real.sqrt s with hr
    have q2 : q^2 = z^3 := Real.sq_sqrt hz3
    have r2 : r^2 = s := Real.sq_sqrt hs0
    have q0 : 0 ≤ q := Real.sqrt_nonneg _
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have q1 : q ≤ 1 := by nlinarith
    have r1 : r ≤ 1 := by nlinarith
    have qr : q ≤ 2*r := by nlinarith
    have h1 : r*q ≤ z^3/(4*g) + s*g := by
      rw [← q2, ← r2]
      have : q^2/(4*g) + r^2*g - r*q = (q-2*r*g)^2/(4*g) := by field_simp; ring
      have : 0 ≤ (q-2*r*g)^2/(4*g) := by positivity
      linarith
    have h2 : 3/2*z ≤ q + 1/2 := by
      by_contra hh
      push Not at hh
      have a : 1/3 < z := by linarith
      have b : (q)^2 < (3/2*z-1/2)^2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (z-1)) (by linarith : (0:ℝ) ≤ z-1/4)]
    have h3 := mul_nonneg (sub_nonneg.2 r1) (bracket q0 q1 r0 r1 qr)
    rw [← q2, ← r2] at *
    nlinarith

lemma C_high {h b x : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3) (hx : h ≤ x) :
    C h b x = 2*h*(x-h)^2/x := by
  have x0 : x ≠ 0 := by linarith
  unfold C F
  split_ifs with hxb
  · have e1 : x = h := by linarith
    have e2 : b = h := by linarith
    have e3 : h = 1/2 := by
      rw [e2] at hb2
      have : h^2*(1-2*h) = 0 := by linarith
      rcases mul_eq_zero.1 this with k | k
      · exact absurd k (by positivity)
      · linarith
    rw [e1, e2, e3]; norm_num
  · rw [hb2]; field_simp; ring

lemma C_low {h b x v : ℝ} (hh : 0 < h) (hh1 : h ≤ 1/2) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3)
    (hx0 : 0 ≤ x) (hx : x ≤ h) (hv : 0 ≤ v) (hv1 : v ≤ 1-h) :
    2*(h-x)*v - 2*h*v^2/(h+v) ≤ C h b x := by
  have hg : 0 < h+v := by linarith
  by_cases hxb : x ≤ b
  · set z := Real.sqrt (2*h) with hz
    have z2 : z^2 = 2*h := Real.sq_sqrt (by linarith)
    have z0 : 0 < z := Real.sqrt_pos.2 (by linarith)
    have z1 : z ≤ 1 := by nlinarith
    have hhz : h = z^2/2 := by linarith
    have hbz : b = z^3/2 := by
      have : b^2 = (z^3/2)^2 := by rw [hb2, hhz]; ring
      exact (sq_eq_sq₀ hb (by positivity)).1 this
    have z3 : 0 < z^3 := by positivity
    have hs0 : 0 ≤ 2*x/z^3 := by positivity
    have hs1 : 2*x/z^3 ≤ 1 := by rw [div_le_one z3]; linarith
    have key := item z0.le z1 hs0 hs1 hg (by linarith : h+v ≤ 1)
    have key2 := mul_nonneg z3.le key
    unfold C F
    rw [ite_eq_left hxb]
    have e : x^2 - x + b^2 - 2*h^2 - 2*h*(h-x) - -2*b*(1-x) - (2*(h-x)*v - 2*h*v^2/(h+v))
        = z^3*(z^3*(1-2*x/z^3)^2/4 + 2*x/z^3*(h+v-1/2) + 1 - 3/2*z + z^3/(4*(h+v))) := by
      have : 0 < z^2/2+v := by rw [← hhz]; exact hg
      rw [hbz, hhz]; field_simp; ring
    linarith
  · push Not at hxb
    have x0 : 0 < x := by linarith
    have : C h b x = 2*h*(x-h)^2/x := by
      unfold C F; rw [ite_eq_right (not_le.2 hxb), hb2]; field_simp; ring
    rw [this]
    have e : 2*h*(x-h)^2/x - (2*(h-x)*v - 2*h*v^2/(h+v))
       = 2*(h*(h-x)^2*(h+v) + h*v^2*x - (h-x)*v*x*(h+v))/(x*(h+v)) := by field_simp; ring
    have : 0 ≤ h*(h-x)^2*(h+v) + h*v^2*x - (h-x)*v*x*(h+v) := by
      by_cases hc : 2*x ≤ h
      · nlinarith [mul_nonneg hh.le (sq_nonneg (h-x)), mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hc)) hv, mul_nonneg (mul_nonneg (mul_nonneg hh.le (sub_nonneg.2 hx)) (sub_nonneg.2 hc)) hv, sq_nonneg (x*v), mul_nonneg (mul_nonneg hh.le (sq_nonneg (h-x))) hh.le, mul_nonneg (mul_nonneg hh.le (sq_nonneg (h-x))) hv]
      · push Not at hc
        have k1 : 0 ≤ h^3*(h-x)^2*(4*x-h) := mul_nonneg (by positivity) (by linarith)
        have k2 : 4*x^2*(h*(h-x)^2*(h+v) + h*v^2*x - (h-x)*v*x*(h+v))
            = (2*x^2*v + h*(h-x)*(h-2*x))^2 + h^3*(h-x)^2*(4*x-h) := by ring
        have k3 : 0 ≤ 4*x^2*(h*(h-x)^2*(h+v) + h*v^2*x - (h-x)*v*x*(h+v)) := by rw [k2]; positivity
        exact nonneg_of_mul_nonneg_right k3 (by positivity)
    have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) this) (mul_pos x0 hg).le
    linarith

lemma C_nonneg {h b x : ℝ} (hh : 0 < h) (hh1 : h ≤ 1/2) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3)
    (hx0 : 0 ≤ x) : 0 ≤ C h b x := by
  rcases le_total x h with hx | hx
  · have := C_low hh hh1 hb hbh hb2 hx0 hx le_rfl (by linarith)
    simpa using this
  · rw [C_high hh hb hbh hb2 hx]
    have : 0 < x := by linarith
    positivity

/-- the polynomial part, written with the distances from `h` -/
def G (h x y w : ℝ) : ℝ := 2*(x*y+x*w+y*w) - 2*(1+h)*(x+y+w) + 2 + 6*h^2 - 2*h^3

lemma C_ge_sq {h b x : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3) (hx : h ≤ x) (hx1 : x ≤ 1) :
    2*h*(x-h)^2 ≤ C h b x := by
  rw [C_high hh hb hbh hb2 hx, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hh.le (sq_nonneg (x-h))) (sub_nonneg.2 hx1)]

/-- all three at least `h` -/
lemma case0 {h b x y w : ℝ} (hh : 0 < h) (hh1 : h ≤ 1/2) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3)
    (hx : h ≤ x) (hx1 : x ≤ 1) (hy : h ≤ y) (hy1 : y ≤ 1) (hw : h ≤ w) (hw1 : w ≤ 1) :
    0 ≤ G h x y w + C h b x + C h b y + C h b w := by
  have a := C_ge_sq hh hb hbh hb2 hx hx1
  have b' := C_ge_sq hh hb hbh hb2 hy hy1
  have c := C_ge_sq hh hb hbh hb2 hw hw1
  have key : 0 ≤ (1-x)*(1-y) + (w-h)*(x+y-h-1) := by
    rcases le_total (h+1) (x+y) with k | k
    · nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 k)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 k)]
  have id : G h x y w + 2*h*(x-h)^2 + 2*h*(y-h)^2 + 2*h*(w-h)^2
      = 2*(1-2*h)*((1-x)*(1-y) + (w-h)*(x+y-h-1)) + 2*h*(x+y+w-2*h-1)^2 := by unfold G; ring
  have : 0 ≤ (1-2*h)*((1-x)*(1-y) + (w-h)*(x+y-h-1)) := mul_nonneg (by linarith) key
  have : 0 ≤ 2*h*(x+y+w-2*h-1)^2 := by positivity
  linarith

/-- `x` below `h`, the others at least `h` -/
lemma case1 {h b x y w : ℝ} (hh : 0 < h) (hh1 : h ≤ 1/2) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3)
    (hx0 : 0 ≤ x) (hx : x ≤ h) (hy : h ≤ y) (hy1 : y ≤ 1) (hw : h ≤ w) (hw1 : w ≤ 1) :
    0 ≤ G h x y w + C h b x + C h b y + C h b w := by
  have hq := mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hw1)
  have hq' : 0 ≤ (1-2*h)*((1-y)*(1-w)) := mul_nonneg (by linarith) hq
  have id : G h x y w = 2*(1-2*h)*((1-y)*(1-w)) + 2*h*(y+w-h-1)^2 - 2*h*(y-h)^2 - 2*h*(w-h)^2
      - 2*(h-x)*(y+w-h-1) := by unfold G; ring
  rcases le_total (y+w) (h+1) with k | k
  · have a := C_nonneg hh hh1 hb hbh hb2 hx0
    have b' := C_ge_sq hh hb hbh hb2 hy hy1
    have c := C_ge_sq hh hb hbh hb2 hw hw1
    have : 0 ≤ 2*h*(y+w-h-1)^2 := by positivity
    have : 0 ≤ (h-x)*(h+1-(y+w)) := mul_nonneg (by linarith) (by linarith)
    rw [id]; linarith
  · set v := y+w-h-1 with hv
    have v0 : 0 ≤ v := by linarith
    have v1 : v ≤ 1-h := by linarith
    have a := C_low hh hh1 hb hbh hb2 hx0 hx v0 v1
    have hg : 0 < h+v := by linarith
    have hi : ∀ t : ℝ, h ≤ t → t ≤ 1 → h+v ≤ t → 2*h*(t-h)^2 + 2*h*((1-t)*(v^2/(h+v))) ≤ C h b t := by
      intro t ht ht1 hvt
      have t0 : 0 < t := by linarith
      rw [C_high hh hb hbh hb2 ht]
      have e : 2*h*(t-h)^2/t - (2*h*(t-h)^2 + 2*h*((1-t)*(v^2/(h+v))))
          = 2*h*(1-t)*((t-h)^2*(h+v) - v^2*t)/(t*(h+v)) := by field_simp; ring
      have e2 : 0 ≤ (t-h)^2*(h+v) - v^2*t := by
        have : (t-h)^2*(h+v) - v^2*t = (t-h-v)*((t-h)*(h+v) + v*h) := by ring
        rw [this]
        exact mul_nonneg (by linarith) (by nlinarith [mul_nonneg (sub_nonneg.2 ht) hg.le, mul_nonneg v0 hh.le])
      have : 0 ≤ 2*h*(1-t)*((t-h)^2*(h+v) - v^2*t)/(t*(h+v)) :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) e2) (by positivity)
      linarith
    have b' := hi y hy hy1 (by linarith)
    have c := hi w hw hw1 (by linarith)
    have e : 2*h*v^2 + 2*h*((1-y)*(v^2/(h+v))) + 2*h*((1-w)*(v^2/(h+v))) - 2*h*v^2/(h+v) = 0 := by
      have : (1-y)+(1-w) = 1-h-v := by rw [hv]; ring
      have : (1-y) = 1-h-v-(1-w) := by linarith
      rw [this]; field_simp; ring
    rw [id]; linarith

/-- `x` and `y` below `h` -/
lemma case2 {h b x y w : ℝ} (hh : 0 < h) (hh1 : h ≤ 1/2) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3)
    (hx0 : 0 ≤ x) (hx : x ≤ h) (hy0 : 0 ≤ y) (hy : y ≤ h) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ G h x y w + C h b x + C h b y + C h b w := by
  have a := C_nonneg hh hh1 hb hbh hb2 hx0
  have b' := C_nonneg hh hh1 hb hbh hb2 hy0
  have c : 0 ≤ G h x y w + C h b w := by
    have m : 0 ≤ (h-x)*(h-y) := mul_nonneg (by linarith) (by linarith)
    have m2 : 0 ≤ (h-x + (h-y))*(1-w) := mul_nonneg (by linarith) (by linarith)
    rcases le_total h w with k | k
    · have c := C_ge_sq hh hb hbh hb2 k hw1
      have id : G h x y w + 2*h*(w-h)^2 = 2*(h-x)*(h-y) + 2*(h-x+(h-y))*(1-w)
          + 2*(1-2*h)*(1-h)*(1-w) + 2*h*(1-w)^2 := by unfold G; ring
      have : 0 ≤ (1-2*h)*(1-h)*(1-w) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have : 0 ≤ 2*h*(1-w)^2 := by positivity
      linarith
    · have c := C_nonneg hh hh1 hb hbh hb2 hw0
      have id : G h x y w = 2*(h-x)*(h-y) + 2*(h-x+(h-y))*(1-w)
          + 2*(1-2*h)*(1-h)*(1-w) + 2*h*(1-w)^2 - 2*h*(w-h)^2 := by unfold G; ring
      have : 0 ≤ (1-2*h)*(1-h)*(1-w) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have : 0 ≤ h*((1-w)^2-(w-h)^2) := mul_nonneg hh.le (by nlinarith)
      linarith
  linarith

lemma all_cases {h b x y w : ℝ} (hh : 0 < h) (hh1 : h ≤ 1/2) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ G h x y w + C h b x + C h b y + C h b w := by
  have s1 : G h x y w = G h y x w := by unfold G; ring
  have s2 : G h x y w = G h w x y := by unfold G; ring
  have s3 : G h x y w = G h x w y := by unfold G; ring
  have s4 : G h x y w = G h y w x := by unfold G; ring
  rcases le_total x h with kx | kx <;> rcases le_total y h with ky | ky <;> rcases le_total w h with kw | kw
  · exact case2 hh hh1 hb hbh hb2 hx0 kx hy0 ky hw0 hw1
  · exact case2 hh hh1 hb hbh hb2 hx0 kx hy0 ky hw0 hw1
  · have := case2 hh hh1 hb hbh hb2 hx0 kx hw0 kw hy0 hy1; linarith
  · exact case1 hh hh1 hb hbh hb2 hx0 kx ky hy1 kw hw1
  · have := case2 hh hh1 hb hbh hb2 hy0 ky hw0 kw hx0 hx1; linarith
  · have := case1 hh hh1 hb hbh hb2 hy0 ky kx hx1 kw hw1; linarith
  · have := case1 hh hh1 hb hbh hb2 hw0 kw kx hx1 ky hy1; linarith
  · exact case0 hh hh1 hb hbh hb2 kx hx1 ky hy1 kw hw1

/-- state 1: the bound that the structure (1, h, h) reaches -/
lemma state1 {h b x y w : ℝ} (hh : 0 < h) (hh1 : h ≤ 1/2) (hb : 0 ≤ b) (hbh : b ≤ h) (hb2 : b^2 = 2*h^3)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    F b x + F b y + F b w + 3*(x+y+w) - (x+y+w)^2
      ≤ (1+2*h)*(2-2*h) - 2*(h+2*h^2)*(1-h) := by
  have := all_cases hh hh1 hb hbh hb2 hx0 hx1 hy0 hy1 hw0 hw1
  unfold C G at this
  rw [hb2] at this
  nlinarith

end

/-! ### The attained bound -/

/-- `n = 2m+1` agents, prior `μ`: four weighted profiles in which every agent is calibrated and the
sum of the beliefs is `n(θ+μ)/2` in every profile. -/
def Sys (n : ℕ) (μ : ℝ) : Prop :=
  ∃ (w : Fin 4 → ℝ) (l : Fin 4 → Fin n → ℝ), (∀ k, 0 ≤ w k) ∧ w 0 + w 1 = μ ∧ w 2 + w 3 = 1 - μ ∧
    (∀ g : ℝ → ℝ, ∑ k, w k * ∑ j, g (l k j) * ((if k = 0 ∨ k = 1 then 1 else 0) - l k j) = 0) ∧
    (∀ k, ∑ j, l k j = n * ((if k = 0 ∨ k = 1 then 1 else 0) + μ) / 2)

lemma Sys.achieves {n : ℕ} (hn : n ≠ 0) {μ : ℝ} (h : Sys n μ) : Achievable n μ (μ*(1-μ)/4) := by
  haveI : NeZero n := ⟨hn⟩
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨w, l, hw, h1, h0, bal, hs⟩ := h
  have r := realize (Equiv.refl (Fin n)) w (fun k => k = 0 ∨ k = 1) l hw
    (by rw [Fin.sum_univ_four]; linarith) bal
  have b := bal (fun x => x - μ)
  have pol : ∀ k, polar (l k) = ((if k = 0 ∨ k = 1 then 1 else 0) - μ)^2/4
      - (1/(n:ℝ)) * ∑ j, (l k j - μ) * ((if k = 0 ∨ k = 1 then 1 else 0) - l k j) := by
    intro k
    have e : ∑ j, (l k j - μ) * ((if k = 0 ∨ k = 1 then 1 else 0) - l k j)
        = ((if k = 0 ∨ k = 1 then 1 else 0) + μ) * ∑ j, l k j - ∑ j, l k j ^2
          - n * (μ * (if k = 0 ∨ k = 1 then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have : (n:ℝ) * (μ * (if k = 0 ∨ k = 1 then 1 else 0)) = ∑ _j : Fin n, (μ * (if k = 0 ∨ k = 1 then 1 else 0)) := by simp
      rw [this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; unfold polar; rw [hs k]; field_simp; ring
  have e1 : ∑ k, w k * (if k = 0 ∨ k = 1 then (1:ℝ) else 0) = μ := by
    rw [Fin.sum_univ_four]; simp; linarith
  have e2 : ∑ k, w k * polar (fun i => l k ((Equiv.refl (Fin n)).symm i)) = μ*(1-μ)/4 := by
    have : ∀ k, w k * polar (fun i => l k ((Equiv.refl (Fin n)).symm i))
        = w k * (((if k = 0 ∨ k = 1 then 1 else 0) - μ)^2/4)
         - (1/(n:ℝ)) * (w k * ∑ j, (l k j - μ) * ((if k = 0 ∨ k = 1 then 1 else 0) - l k j)) := by
      intro k
      have := pol k
      simp only [Equiv.refl_symm, Equiv.refl_apply]
      rw [this]; ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, b, Fin.sum_univ_four]
    simp
    linear_combination ((1-μ)^2/4) * h1 + (μ^2/4) * h0
  rw [e1, e2] at r
  exact r

/-- one agent told the state and one told nothing can always be added -/
lemma Sys.add_pair {n : ℕ} {μ : ℝ} (h : Sys n μ) : Sys (n+2) μ := by
  obtain ⟨w, l, hw, h1, h0, bal, hs⟩ := h
  refine ⟨w, fun k => Fin.cons (if k = 0 ∨ k = 1 then 1 else 0) (Fin.cons μ (l k)), hw, h1, h0, ?_, ?_⟩
  · intro g
    have b := bal g
    simp only [Fin.sum_univ_succ (n := n+1), Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_four] at b ⊢
    simp at b ⊢
    linear_combination b + g μ * (1-μ) * h1 - g μ * μ * h0
  · intro k
    simp only [Fin.sum_univ_succ (n := n+1), Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, hs k]
    push_cast; ring

/-- the four profiles for a prior between `1/n` and `2/n` -/
lemma Sys.base {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (h1 : 1/(2*(m:ℝ)+1) ≤ μ) (h2 : μ ≤ 2/(2*(m:ℝ)+1)) : Sys (2*m+1) μ := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (m:ℝ) ≠ 0 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (2*(m:ℝ)+1)*μ/2 := ⟨_, rfl⟩
  have hμ : μ = 2*a/(2*(m:ℝ)+1) := by rw [ha]; field_simp
  have a1 : 1/2 ≤ a := by rw [div_le_iff₀ (by positivity)] at h1; linarith
  have a2 : a ≤ 1 := by rw [le_div_iff₀ (by positivity)] at h2; linarith
  have μ0 : 0 ≤ μ := le_trans (by positivity) h1
  have μ1 : μ ≤ 1 := h2.trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + (2*(m:ℝ)-2)*a := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; nlinarith
  let e : Unit ⊕ (Fin m ⊕ Fin m) ≃ Fin (2*m+1) :=
    Fintype.equivOfCardEq (by simp; ring)
  let c : ℝ := 1/(2*m)
  let z : ℝ := (a-1/2)/m
  let L : Fin 4 → Unit ⊕ (Fin m ⊕ Fin m) → ℝ :=
    ![Sum.elim (fun _ => a) (Sum.elim (fun _ => 1) (fun _ => c)),
      Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => z)),
      Sum.elim (fun _ => a) (Sum.elim (fun _ => 0) (fun _ => 0)),
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => c) (fun _ => z))]
  let W : Fin 4 → ℝ := ![(1-μ)*a/D, μ - (1-μ)*a/D, (1-μ)*(1-a)/D, (1-μ) - (1-μ)*(1-a)/D]
  refine ⟨W, fun k j => L k (e.symm j), ?_, by simp [W], by simp [W], ?_, ?_⟩
  · intro k
    fin_cases k
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) D0.le
    · show 0 ≤ μ - (1-μ)*a/D
      rw [sub_nonneg, div_le_iff₀ D0, hD, hμ, ← sub_nonneg]
      have : 2*a/(2*(m:ℝ)+1)*(1+(2*(m:ℝ)-2)*a) - (1-2*a/(2*(m:ℝ)+1))*a = a*(2*m-1)*(2*a-1)/(2*(m:ℝ)+1) := by
        field_simp; ring
      rw [this]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) D0.le
    · show 0 ≤ (1-μ) - (1-μ)*(1-a)/D
      have : (1-a)/D ≤ 1 := by rw [div_le_one D0, hD]; nlinarith
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1-μ)
      rw [mul_div_assoc]; linarith
  · intro g
    have r : ∀ k, ∑ j, g (L k (e.symm j)) * ((if k = 0 ∨ k = 1 then 1 else 0) - L k (e.symm j))
        = ∑ i, g (L k i) * ((if k = 0 ∨ k = 1 then 1 else 0) - L k i) := fun k =>
      Equiv.sum_comp e.symm (fun i => g (L k i) * ((if k = 0 ∨ k = 1 then 1 else 0) - L k i))
    simp only [r]
    rw [Fin.sum_univ_four]
    simp [L, W, Fintype.sum_sum_type]
    have E1 : (1-μ)*a/D*(1-a) - (1-μ)*(1-a)/D*a = 0 := by ring
    have E2 : (1-μ)*a/D*(1-c) - ((1-μ) - (1-μ)*(1-a)/D)*c = 0 := by
      simp only [c]; field_simp; rw [hD]; ring
    have E3 : (μ - (1-μ)*a/D)*(1-z) - ((1-μ) - (1-μ)*(1-a)/D)*z = 0 := by
      simp only [z]; field_simp; rw [hD, hμ]; field_simp; ring
    linear_combination g a * E1 + m * g c * E2 + m * g z * E3
  · intro k
    have r : ∑ j, L k (e.symm j) = ∑ i, L k i := Equiv.sum_comp e.symm (L k)
    rw [r]
    fin_cases k <;> simp [L, Fintype.sum_sum_type, c, z] <;> field_simp <;> rw [ha] <;> ring

lemma Sys.all (m : ℕ) (hm : 1 ≤ m) : ∀ μ : ℝ, 1/(2*(m:ℝ)+1) ≤ μ → μ ≤ 2/3 → Sys (2*m+1) μ := by
  induction m, hm using Nat.le_induction with
  | base => intro μ h1 h2; exact Sys.base le_rfl h1 (by norm_num; linarith)
  | succ m hm ih =>
    intro μ h1 h2
    rcases le_total μ (2/(2*((m+1:ℕ):ℝ)+1)) with h | h
    · exact Sys.base (by omega) h1 h
    · have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      refine (ih μ (le_trans ?_ h) h2).add_pair
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- no joint information gives more than `μ(1-μ)/4`, for any number of agents -/
lemma quarter {n : ℕ} (hn : n ≠ 0) {μ v : ℝ} (h : Achievable n μ v) : v ≤ μ*(1-μ)/4 := by
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have key : ∀ (θ : ℝ) (x : Fin n → ℝ), polar x + ∑ i, (x i/n - μ/n) * (θ - x i) ≤ (θ-μ)^2/4 := by
    intro θ x
    have : ∑ i, (x i/n - μ/n) * (θ - x i) = (θ+μ) * ((1/(n:ℝ)) * ∑ i, x i) - (1/(n:ℝ)) * ∑ i, x i^2 - μ*θ := by
      have c : μ*θ = ∑ _i : Fin n, μ*θ/n := by simp; field_simp
      rw [c, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; unfold polar
    nlinarith [sq_nonneg ((1/(n:ℝ)) * ∑ i, x i - (θ+μ)/2)]
  have := upper (l := fun x => x/n - μ/n) (by fun_prop) (M := 1/n + |μ/n|) (u1 := (1-μ)^2/4) (u0 := (0-μ)^2/4)
    (by
      intro x hx
      refine (abs_sub _ _).trans ?_
      have : |x/n| ≤ 1/n := by
        rw [abs_div, abs_of_nonneg hx.1, abs_of_nonneg (Nat.cast_nonneg n)]
        exact div_le_div_of_nonneg_right hx.2 (Nat.cast_nonneg n)
      linarith)
    (fun x _ => key 1 x) (fun x _ => key 0 x) h
  linarith

/-! ### Three agents, prior at most one third -/

/-- the multiplier for three agents -/
noncomputable def lam (b x : ℝ) : ℝ := ((if x ≤ b then -2*b else -(b^2+x^2)/x) + 3*x)/9

lemma lam_meas (b : ℝ) : Measurable (lam b) := by
  unfold lam
  refine Measurable.div_const (Measurable.add (Measurable.ite measurableSet_Iic measurable_const (by fun_prop)) (measurable_const.mul measurable_id)) _

lemma lam_bdd {b : ℝ} (hb : 0 < b) : ∀ x ∈ Set.Icc (0:ℝ) 1, |lam b x| ≤ (2*b + (b^2+1)/b + 3)/9 := by
  intro x hx
  unfold lam
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 9)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
  have e : |3*x| ≤ 3 := by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  have p : 0 ≤ (b^2+1)/b := by positivity
  split_ifs with h
  · have : |-2*b| = 2*b := by rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · push Not at h
    have : |-(b^2+x^2)/x| ≤ (b^2+1)/b := by
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ b^2+x^2), abs_of_pos (hb.trans h)]
      exact div_le_div₀ (by positivity) (by nlinarith [hx.1, hx.2]) hb h.le
    linarith

lemma state0 {b x y w : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    (if x ≤ b then 2*b*x else b^2+x^2) + (if y ≤ b then 2*b*y else b^2+y^2)
      + (if w ≤ b then 2*b*w else b^2+w^2) - (x+y+w)^2 ≤ b^2 := by
  have m1 := mul_nonneg hx hy
  have m2 := mul_nonneg hx hw
  have m3 := mul_nonneg hy hw
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> (try push Not at h1) <;> (try push Not at h2) <;> (try push Not at h3)
  · nlinarith [sq_nonneg (x+y+w-b)]
  · nlinarith [sq_nonneg (x+y), mul_nonneg (add_nonneg hx hy) (sub_nonneg.2 h3.le)]
  · nlinarith [sq_nonneg (x+w), mul_nonneg (add_nonneg hx hw) (sub_nonneg.2 h2.le)]
  · nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3), mul_nonneg hx (sub_nonneg.2 h3.le), mul_nonneg hx (sub_nonneg.2 h2.le), sq_nonneg x]
  · nlinarith [sq_nonneg (y+w), mul_nonneg (add_nonneg hy hw) (sub_nonneg.2 h1.le)]
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h3), mul_nonneg hy (sub_nonneg.2 h3.le), mul_nonneg hy (sub_nonneg.2 h1.le), sq_nonneg y]
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_nonneg hw (sub_nonneg.2 h1.le), mul_nonneg hw (sub_nonneg.2 h2.le), sq_nonneg w]
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_pos (sub_pos.2 h1) (sub_pos.2 h3), mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]

lemma polar3 (x : Fin 3 → ℝ) : polar x = (3*(x 0^2+x 1^2+x 2^2) - (x 0+x 1+x 2)^2)/9 := by
  unfold polar; simp only [Fin.sum_univ_three]; push_cast; ring

/-- The value for three agents and a prior of at most one third. -/
noncomputable def low (μ : ℝ) : ℝ := 2*μ*(1-μ)*(1+3*μ)/(9*(1+μ)^2)

lemma low_upper {μ v : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1/3) (hv : Achievable 3 μ v) : v ≤ low μ := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 2*μ/(1+μ) := ⟨_, rfl⟩
  have hp : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ 1/2 := by rw [hh, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.sqrt (2*h^3) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have b2 : b^2 = 2*h^3 := by rw [hb]; exact Real.sq_sqrt (by positivity)
  have bh : b ≤ h := by
    refine abs_le_of_sq_le_sq' ?_ hp.le |>.2
    rw [b2]; nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.2 hh1)]
  have r := upper (lam_meas b) (lam_bdd b0) (n := 3)
    (u1 := ((1+2*h)*(2-2*h) - 2*(h+2*h^2)*(1-h))/9) (u0 := b^2/9) ?_ ?_ hv
  · refine r.trans (le_of_eq ?_)
    rw [b2, hh]; unfold low
    have : 1+μ ≠ 0 := by positivity
    field_simp; ring
  · intro x hx
    have s := state1 hp hh1 b0.le bh b2 (hx 0).1 (hx 0).2 (hx 1).1 (hx 1).2 (hx 2).1 (hx 2).2
    have e : ∀ t : ℝ, lam b t * (1-t) = (F b t + 3*t*(1-t))/9 := by
      intro t; unfold lam F; split_ifs <;> ring
    rw [polar3, Fin.sum_univ_three, e, e, e]
    linarith
  · intro x hx
    have s := state0 b0 (hx 0).1 (hx 1).1 (hx 2).1
    have e : ∀ t : ℝ, lam b t * (0-t) = ((if t ≤ b then 2*b*t else b^2+t^2) - 3*t^2)/9 := by
      intro t; unfold lam; split_ifs with q
      · ring
      · push Not at q
        have : t ≠ 0 := (b0.trans q).ne'
        field_simp; ring
    rw [polar3, Fin.sum_univ_three, e, e, e]
    linarith

lemma low_attained {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : Achievable 3 μ (low μ) := by
  have p : 1+μ ≠ 0 := by positivity
  have r := realize (n := 3) (Equiv.refl (Fin 3)) (![μ, 1-μ] : Fin 2 → ℝ) (fun k => k = 0)
    ![![1, 2*μ/(1+μ), 2*μ/(1+μ)], ![2*μ/(1+μ), 0, 0]]
    (by intro k; fin_cases k <;> simp <;> linarith) (by simp) (by
      intro g
      simp [Fin.sum_univ_three]
      field_simp; ring)
  convert r using 1
  · simp
  · simp only [Fin.sum_univ_two, polar3]
    simp; unfold low; field_simp; ring

/-- The maximal expected polarization of three agents. -/
noncomputable def V3 (μ : ℝ) : ℝ :=
  if μ ≤ 1/3 then 2*μ*(1-μ)*(1+3*μ)/(9*(1+μ)^2)
  else if μ ≤ 2/3 then μ*(1-μ)/4
  else 2*μ*(1-μ)*(4-3*μ)/(9*(2-μ)^2)

/-- For every odd number of agents `n = 2m+1 ≥ 3` and every prior in `[1/n, 1-1/n]` the maximum is
`μ(1-μ)/4`. -/
theorem odd_agents (m : ℕ) (hm : 1 ≤ m) (μ : ℝ) (h1 : 1/((2*m+1:ℕ):ℝ) ≤ μ) (h2 : μ ≤ 1 - 1/((2*m+1:ℕ):ℝ)) :
    IsGreatest {v | Achievable (2*m+1) μ v} (μ*(1-μ)/4) := by
  refine ⟨?_, fun v hv => quarter (by omega) hv⟩
  push_cast at h1 h2
  rcases le_total μ (2/3) with h | h
  · exact (Sys.all m hm μ h1 h).achieves (by omega)
  · have := symm (by omega) ((Sys.all m hm (1-μ) (by linarith) (by linarith)).achieves (by omega))
    have e : (1-μ)*(1-(1-μ))/4 = μ*(1-μ)/4 := by ring
    rw [e, sub_sub_cancel] at this
    exact this

/-- Three agents, every prior: the maximal expected polarization is `V3 μ`. -/
theorem three_agents (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : IsGreatest {v | Achievable 3 μ v} (V3 μ) := by
  unfold V3
  split_ifs with a b
  · refine ⟨low_attained h0 h1, fun v hv => ?_⟩
    rcases h0.eq_or_lt with rfl | p
    · have := quarter (by norm_num) hv
      simpa using this
    · exact low_upper p a hv
  · push Not at a
    have := odd_agents 1 le_rfl μ (by norm_num; linarith) (by norm_num; linarith)
    exact this
  · push Not at b
    have e : 2*μ*(1-μ)*(4-3*μ)/(9*(2-μ)^2) = low (1-μ) := by unfold low; ring_nf
    rw [e]
    constructor
    · have := symm (by norm_num) (low_attained (μ := 1-μ) (by linarith) (by linarith))
      simpa using this
    · intro v hv
      rcases h1.eq_or_lt with rfl | p
      · have := quarter (by norm_num) hv
        simpa [low] using this
      · exact low_upper (by linarith) (by linarith) (symm (by norm_num) hv)

end Polar

#print axioms Polar.odd_agents
#print axioms Polar.three_agents
