import TSUM.Defs

/-! # Facts on `Φ_h` and `Q_h` (1.1, 1.2, semigroup law, derivative at 0) -/

open Matrix MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace TSUM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Integrals entry by entry -/

/-- entrywise integral -/
noncomputable def mint (F : ℝ → Matrix ι ι ℝ) (a b : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ s in a..b, F s i j

/-- entrywise integrable -/
def MInt (F : ℝ → Matrix ι ι ℝ) (a b : ℝ) : Prop :=
  ∀ i j, IntervalIntegrable (fun s => F s i j) volume a b

omit [DecidableEq ι] in
theorem trace_mul_eq (M N : Matrix ι ι ℝ) : (M * N).trace = ∑ i, ∑ j, M i j * N j i := by
  simp [Matrix.trace, Matrix.mul_apply]

omit [DecidableEq ι] in
theorem quad_eq (N : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ N *ᵥ y = ∑ i, ∑ j, x i * (N i j * y j) := by
  simp [dotProduct, mulVec, Finset.mul_sum]

omit [DecidableEq ι] in
theorem lr_eq (L N R : Matrix ι ι ℝ) (i j : ι) :
    (L * N * R) i j = ∑ l, ∑ k, L i k * N k l * R l j := by
  simp [Matrix.mul_apply, Finset.sum_mul]

omit [DecidableEq ι] in
theorem ii_sum {f : ι → ℝ → ℝ} {a b : ℝ} (h : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun s => ∑ i, f i s) volume a b := by
  have h1 := IntervalIntegrable.sum Finset.univ fun i _ => h i
  have e : (fun s => ∑ i, f i s) = ∑ i, f i := by ext s; simp
  rw [e]; exact h1

omit [DecidableEq ι] in
theorem i_sum {f : ι → ℝ → ℝ} {a b : ℝ} (h : ∀ i, IntervalIntegrable (f i) volume a b) :
    ∫ s in a..b, ∑ i, f i s = ∑ i, ∫ s in a..b, f i s :=
  intervalIntegral.integral_finsetSum fun i _ => h i

/-- finite double sums -/
theorem dsum {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (h : MInt F a b) (c : ι → ι → ℝ) :
    IntervalIntegrable (fun s => ∑ i, ∑ j, c i j * F s i j) volume a b ∧
    ∫ s in a..b, ∑ i, ∑ j, c i j * F s i j = ∑ i, ∑ j, c i j * ∫ s in a..b, F s i j := by
  have h1 : ∀ i j, IntervalIntegrable (fun s => c i j * F s i j) volume a b :=
    fun i j => (h i j).const_mul _
  have h2 : ∀ i, IntervalIntegrable (fun s => ∑ j, c i j * F s i j) volume a b :=
    fun i => ii_sum (h1 i)
  refine ⟨ii_sum h2, ?_⟩
  rw [i_sum h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [i_sum (h1 i)]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _

omit [DecidableEq ι] in
theorem quad_eq' (N : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ N *ᵥ y = ∑ i, ∑ j, (x i * y j) * N i j := by
  rw [quad_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
theorem lr_eq' (L N R : Matrix ι ι ℝ) (i j : ι) :
    (L * N * R) i j = ∑ k, ∑ l, (L i k * R l j) * N k l := by
  rw [lr_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
theorem trace_mul_eq' (M N : Matrix ι ι ℝ) : (M * N).trace = ∑ i, ∑ j, M j i * N i j := by
  rw [trace_mul_eq, Finset.sum_comm]

theorem MInt.quad {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (h : MInt F a b) (x y : ι → ℝ) :
    IntervalIntegrable (fun s => x ⬝ᵥ F s *ᵥ y) volume a b := by
  simp only [quad_eq']
  exact (dsum h _).1

theorem quad_mint {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (h : MInt F a b) (x y : ι → ℝ) :
    x ⬝ᵥ mint F a b *ᵥ y = ∫ s in a..b, x ⬝ᵥ F s *ᵥ y := by
  simp only [quad_eq']
  exact (dsum h _).2.symm

theorem MInt.lr {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (h : MInt F a b) (L R : Matrix ι ι ℝ) :
    MInt (fun s => L * F s * R) a b := by
  intro i j
  simp only [lr_eq']
  exact (dsum h _).1

theorem lr_mint {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (h : MInt F a b) (L R : Matrix ι ι ℝ) :
    L * mint F a b * R = mint (fun s => L * F s * R) a b := by
  ext i j
  rw [lr_eq']
  simp only [mint, Matrix.of_apply, lr_eq']
  exact (dsum h _).2.symm

theorem MInt.trace_mul {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (h : MInt F a b) (M : Matrix ι ι ℝ) :
    IntervalIntegrable (fun s => (M * F s).trace) volume a b := by
  simp only [trace_mul_eq']
  exact (dsum h _).1

theorem trace_mul_mint {F : ℝ → Matrix ι ι ℝ} {a b : ℝ} (h : MInt F a b) (M : Matrix ι ι ℝ) :
    (M * mint F a b).trace = ∫ s in a..b, (M * F s).trace := by
  simp only [trace_mul_eq']
  exact (dsum h _).2.symm

end TSUM
