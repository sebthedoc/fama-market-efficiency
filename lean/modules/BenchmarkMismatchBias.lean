import Mathlib

set_option autoImplicit false

/-!
# Benchmark Mismatch Bias in Reported Excess Returns (Lean Module #37)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of:

1. **Exact benchmark-mismatch decomposition** over `ℝ`:
   `r - b_BB = (r - b_ADD) + (b_ADD - b_BB)`, pointwise, in weighted finite-sample sums,
   in normalized probability-simplex weighted expectations, and in uniform finite-sample averages.
2. **Fake-alpha sign-reversal theorem** over `ℝ`:
   - Negative true style-matched alpha (`r - b_ADD < 0`) appears strictly positive vs `b_BB`
     iff `b_ADD - b_BB > b_ADD - r` (equivalently, `b_ADD - b_BB > |r - b_ADD|`).
   - Positive true style-matched alpha (`0 < r - b_ADD`) appears strictly negative vs `b_BB`
     iff `b_BB - b_ADD > r - b_ADD` (equivalently, `b_BB - b_ADD > |r - b_ADD|`).
   - Any strict sign reversal implies `|b_ADD - b_BB| > |r - b_ADD|`.
   - When `b_ADD = b_BB`, the two excess-return measures coincide and no sign reversal can occur.
3. **Exact rational smoking-gun witnesses** matching Wave 68 (`Opportunistic Credit Fund`):
   - `r = 3.28`, `b_BB = 0.28`, `b_ADD = 4.13`
   - `r - b_BB = +3.00`, `r - b_ADD = -0.85`, `b_ADD - b_BB = +3.85`
   - Both exact `ℚ` witnesses and lifted `ℝ` instantiations of the general theorems,
     plus a converse sign-reversal witness and a weighted two-fund portfolio witness.
4. **Fallback-contamination bound** over `ℝ`:
   - Two-regime mixture model: `E_dirty = (1 - p_dirty) * E_clean + p_dirty * E_fallback`
     with `0 ≤ p_dirty ≤ 1` and `|E_fallback - E_clean| ≤ M` yields
     `|E_dirty - E_clean| ≤ p_dirty * M`, with exact sharpness when `E_fallback = E_clean + M`.
   - Weighted finite-sample subset contamination model: if clean entries agree on `s \ D`
     and dirty entries differ by at most `M` on `D ⊆ s`, then
     `|E_dirty - E_clean| ≤ p_dirty * M` where `p_dirty = ∑ i ∈ D, w i`.
   - Zero-contamination corollary and exact rational numerical witness.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.BenchmarkMismatchBias

/-! ## Section 1: Exact Benchmark-Mismatch Decomposition -/

/-- Apparent excess return relative to a broad-based benchmark `b_BB`. -/
def excessBB (r b_BB : ℝ) : ℝ := r - b_BB

/-- True style-matched excess return relative to an additional style benchmark `b_ADD`. -/
def excessADD (r b_ADD : ℝ) : ℝ := r - b_ADD

/-- Benchmark mismatch gap between the style-matched benchmark and the broad-based benchmark. -/
def mismatch (b_ADD b_BB : ℝ) : ℝ := b_ADD - b_BB

/-- Weighted finite-sample sum over an index set `s`. -/
def weightedSum {ι : Type*} (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * x i

/-- Normalized weighted finite-sample expectation over an index set `s`. -/
noncomputable def weightedExp {ι : Type*} (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * x i) / (∑ i ∈ s, w i)

/-- Uniform finite-sample average over an index set `s`. -/
noncomputable def sampleMean {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, x i) / (s.card : ℝ)

/-- Pointwise exact benchmark-mismatch decomposition:
`r - b_BB = (r - b_ADD) + (b_ADD - b_BB)`. -/
theorem benchmark_mismatch_decomposition (r b_BB b_ADD : ℝ) :
    r - b_BB = (r - b_ADD) + (b_ADD - b_BB) := by
  ring

/-- Named wrapper of the pointwise decomposition. -/
theorem excessBB_eq_excessADD_add_mismatch (r b_BB b_ADD : ℝ) :
    excessBB r b_BB = excessADD r b_ADD + mismatch b_ADD b_BB := by
  simp only [excessBB, excessADD, mismatch]
  ring

/-- Exact decomposition under zero mismatch: `b_ADD = b_BB` removes all bias. -/
theorem excessBB_eq_excessADD_of_eq (r b_BB b_ADD : ℝ) (h : b_ADD = b_BB) :
    excessBB r b_BB = excessADD r b_ADD := by
  simp only [excessBB, excessADD, h]

/-- Linearity of `weightedSum` for the benchmark-mismatch decomposition. -/
theorem weightedSum_mismatch_decomposition {ι : Type*} (s : Finset ι)
    (w r b_BB b_ADD : ι → ℝ) :
    weightedSum s w (fun i => r i - b_BB i) =
      weightedSum s w (fun i => r i - b_ADD i) +
      weightedSum s w (fun i => b_ADD i - b_BB i) := by
  simp only [weightedSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Exact benchmark-mismatch decomposition for a simplex-normalized weighted expectation
(`∑ i ∈ s, w i = 1`). -/
theorem weightedExp_simplex_mismatch_decomposition {ι : Type*} (s : Finset ι)
    (w r b_BB b_ADD : ι → ℝ) (hsum : ∑ i ∈ s, w i = 1) :
    weightedExp s w (fun i => r i - b_BB i) =
      weightedExp s w (fun i => r i - b_ADD i) +
      weightedExp s w (fun i => b_ADD i - b_BB i) := by
  simp only [weightedExp, hsum, div_one]
  exact weightedSum_mismatch_decomposition s w r b_BB b_ADD

/-- Exact benchmark-mismatch decomposition for any normalized weighted expectation
with nonzero total weight (`∑ i ∈ s, w i ≠ 0`). -/
theorem weightedExp_mismatch_decomposition {ι : Type*} (s : Finset ι)
    (w r b_BB b_ADD : ι → ℝ) (_hsum : ∑ i ∈ s, w i ≠ 0) :
    weightedExp s w (fun i => r i - b_BB i) =
      weightedExp s w (fun i => r i - b_ADD i) +
      weightedExp s w (fun i => b_ADD i - b_BB i) := by
  simp only [weightedExp]
  have h := weightedSum_mismatch_decomposition s w r b_BB b_ADD
  simp only [weightedSum] at h
  rw [h, add_div]

/-- Exact benchmark-mismatch decomposition for the uniform finite-sample mean. -/
theorem sampleMean_mismatch_decomposition {ι : Type*} (s : Finset ι)
    (r b_BB b_ADD : ι → ℝ) :
    sampleMean s (fun i => r i - b_BB i) =
      sampleMean s (fun i => r i - b_ADD i) +
      sampleMean s (fun i => b_ADD i - b_BB i) := by
  simp only [sampleMean, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- `weightedExp` of a difference equals the difference of `weightedExp` values. -/
theorem weightedExp_sub {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) :
    weightedExp s w (fun i => x i - y i) =
      weightedExp s w x - weightedExp s w y := by
  simp only [weightedExp, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-! ## Section 2: Fake-Alpha Sign-Reversal Theorem -/

/-- Exact threshold condition for strictly positive apparent alpha vs `b_BB`. -/
theorem apparent_pos_iff (r b_BB b_ADD : ℝ) :
    0 < r - b_BB ↔ b_ADD - b_BB > b_ADD - r := by
  constructor <;> intro h <;> linarith

/-- **Fake-positive sign-reversal theorem**:
when true style-matched alpha is strictly negative (`r - b_ADD < 0`),
apparent excess return vs `b_BB` is strictly positive iff `b_ADD - b_BB > b_ADD - r`. -/
theorem fake_positive_of_negative_alpha_iff (r b_BB b_ADD : ℝ)
    (_hneg : r - b_ADD < 0) :
    0 < r - b_BB ↔ b_ADD - b_BB > b_ADD - r := by
  constructor <;> intro h <;> linarith

/-- Magnitude form of the fake-positive sign-reversal theorem:
when `r - b_ADD < 0`, `0 < r - b_BB ↔ b_ADD - b_BB > |r - b_ADD|`. -/
theorem fake_positive_of_negative_alpha_abs_iff (r b_BB b_ADD : ℝ)
    (hneg : r - b_ADD < 0) :
    0 < r - b_BB ↔ b_ADD - b_BB > |r - b_ADD| := by
  rw [abs_of_neg hneg]
  constructor <;> intro h <;> linarith

/-- Exact threshold condition for strictly negative apparent alpha vs `b_BB`. -/
theorem apparent_neg_iff (r b_BB b_ADD : ℝ) :
    r - b_BB < 0 ↔ b_BB - b_ADD > r - b_ADD := by
  constructor <;> intro h <;> linarith

/-- **Fake-negative sign-reversal theorem (converse)**:
when true style-matched alpha is strictly positive (`0 < r - b_ADD`),
apparent excess return vs `b_BB` is strictly negative iff `b_BB - b_ADD > r - b_ADD`. -/
theorem fake_negative_of_positive_alpha_iff (r b_BB b_ADD : ℝ)
    (_hpos : 0 < r - b_ADD) :
    r - b_BB < 0 ↔ b_BB - b_ADD > r - b_ADD := by
  constructor <;> intro h <;> linarith

/-- Magnitude form of the fake-negative sign-reversal theorem:
when `0 < r - b_ADD`, `r - b_BB < 0 ↔ b_BB - b_ADD > |r - b_ADD|`. -/
theorem fake_negative_of_positive_alpha_abs_iff (r b_BB b_ADD : ℝ)
    (hpos : 0 < r - b_ADD) :
    r - b_BB < 0 ↔ b_BB - b_ADD > |r - b_ADD| := by
  rw [abs_of_pos hpos]
  constructor <;> intro h <;> linarith

/-- Necessary condition for any strict sign reversal:
the magnitude of the benchmark mismatch strictly exceeds the magnitude of true alpha. -/
theorem sign_reversal_implies_mismatch_gt_abs_alpha (r b_BB b_ADD : ℝ)
    (hrev : (r - b_ADD < 0 ∧ 0 < r - b_BB) ∨ (0 < r - b_ADD ∧ r - b_BB < 0)) :
    |b_ADD - b_BB| > |r - b_ADD| := by
  rcases hrev with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
  · rw [abs_of_neg hneg, abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_pos hpos, abs_of_neg (by linarith)]
    linarith

/-- Zero mismatch rules out any strict sign reversal. -/
theorem no_sign_reversal_of_zero_mismatch (r b_BB b_ADD : ℝ)
    (hzero : b_ADD = b_BB) :
    ¬((r - b_ADD < 0 ∧ 0 < r - b_BB) ∨ (0 < r - b_ADD ∧ r - b_BB < 0)) := by
  intro hrev
  subst hzero
  rcases hrev with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-- Finite-sample expectation fake-positive sign-reversal theorem (weighted simplex). -/
theorem weightedExp_fake_positive_iff {ι : Type*} (s : Finset ι)
    (w r b_BB b_ADD : ι → ℝ) (hsum : ∑ i ∈ s, w i = 1)
    (_hneg : weightedExp s w (fun i => r i - b_ADD i) < 0) :
    0 < weightedExp s w (fun i => r i - b_BB i) ↔
      weightedExp s w (fun i => b_ADD i - b_BB i) >
        -weightedExp s w (fun i => r i - b_ADD i) := by
  have hdecomp := weightedExp_simplex_mismatch_decomposition s w r b_BB b_ADD hsum
  rw [hdecomp]
  constructor <;> intro h <;> linarith

/-- Finite-sample expectation fake-negative sign-reversal theorem (weighted simplex). -/
theorem weightedExp_fake_negative_iff {ι : Type*} (s : Finset ι)
    (w r b_BB b_ADD : ι → ℝ) (hsum : ∑ i ∈ s, w i = 1)
    (_hpos : 0 < weightedExp s w (fun i => r i - b_ADD i)) :
    weightedExp s w (fun i => r i - b_BB i) < 0 ↔
      -weightedExp s w (fun i => b_ADD i - b_BB i) >
        weightedExp s w (fun i => r i - b_ADD i) := by
  have hdecomp := weightedExp_simplex_mismatch_decomposition s w r b_BB b_ADD hsum
  rw [hdecomp]
  constructor <;> intro h <;> linarith

/-! ## Section 3: Exact Rational Smoking-Gun Witnesses (Wave 68) -/

/-- Wave 68 Opportunistic Credit Fund return (`3.28%`). -/
def oppCreditRQ : ℚ := 328 / 100

/-- Wave 68 Opportunistic Credit broad-based benchmark return (`0.28%`). -/
def oppCreditBBQ : ℚ := 28 / 100

/-- Wave 68 Opportunistic Credit additional style-matched benchmark return (`4.13%`). -/
def oppCreditADDQ : ℚ := 413 / 100

/-- Exact apparent excess return vs broad-based benchmark: `3.28 - 0.28 = +3.00`. -/
theorem oppCredit_excessBB_Q : oppCreditRQ - oppCreditBBQ = 3 := by
  norm_num [oppCreditRQ, oppCreditBBQ]

/-- Exact true style-matched excess return vs additional benchmark: `3.28 - 4.13 = -0.85`. -/
theorem oppCredit_excessADD_Q : oppCreditRQ - oppCreditADDQ = -85 / 100 := by
  norm_num [oppCreditRQ, oppCreditADDQ]

/-- Exact benchmark mismatch gap: `4.13 - 0.28 = +3.85`. -/
theorem oppCredit_mismatch_Q : oppCreditADDQ - oppCreditBBQ = 385 / 100 := by
  norm_num [oppCreditADDQ, oppCreditBBQ]

/-- Exact rational decomposition identity for Wave 68 Opportunistic Credit:
`3.00 = (-0.85) + 3.85`. -/
theorem oppCredit_decomposition_Q :
    oppCreditRQ - oppCreditBBQ =
      (oppCreditRQ - oppCreditADDQ) + (oppCreditADDQ - oppCreditBBQ) := by
  norm_num [oppCreditRQ, oppCreditBBQ, oppCreditADDQ]

/-- Exact rational smoking-gun fake-positive sign reversal witness (Wave 68):
true alpha is strictly negative (`-0.85 < 0`), apparent alpha is strictly positive (`+3.00 > 0`),
and mismatch (`+3.85`) strictly exceeds the true underperformance magnitude (`0.85`). -/
theorem oppCredit_fake_positive_witness_Q :
    oppCreditRQ - oppCreditADDQ < 0 ∧
    0 < oppCreditRQ - oppCreditBBQ ∧
    oppCreditADDQ - oppCreditBBQ > oppCreditADDQ - oppCreditRQ := by
  norm_num [oppCreditRQ, oppCreditBBQ, oppCreditADDQ]

/-- Lifted `ℝ` witness for Wave 68 Opportunistic Credit instantiating
`fake_positive_of_negative_alpha_iff` and `sign_reversal_implies_mismatch_gt_abs_alpha`. -/
theorem oppCredit_fake_positive_witness_R :
    let r : ℝ := (oppCreditRQ : ℝ)
    let b_BB : ℝ := (oppCreditBBQ : ℝ)
    let b_ADD : ℝ := (oppCreditADDQ : ℝ)
    r - b_ADD = -(85 / 100 : ℝ) ∧
    r - b_BB = (3 : ℝ) ∧
    b_ADD - b_BB = (385 / 100 : ℝ) ∧
    |b_ADD - b_BB| > |r - b_ADD| := by
  dsimp only
  have h1 : (oppCreditRQ : ℝ) - (oppCreditADDQ : ℝ) = -(85 / 100 : ℝ) := by
    norm_num [oppCreditRQ, oppCreditADDQ]
  have h2 : (oppCreditRQ : ℝ) - (oppCreditBBQ : ℝ) = (3 : ℝ) := by
    norm_num [oppCreditRQ, oppCreditBBQ]
  have h3 : (oppCreditADDQ : ℝ) - (oppCreditBBQ : ℝ) = (385 / 100 : ℝ) := by
    norm_num [oppCreditADDQ, oppCreditBBQ]
  refine ⟨h1, h2, h3, ?_⟩
  exact sign_reversal_implies_mismatch_gt_abs_alpha
    (oppCreditRQ : ℝ) (oppCreditBBQ : ℝ) (oppCreditADDQ : ℝ)
    (Or.inl ⟨by linarith, by linarith⟩)

/-- Semantic witness for the converse (fake-negative) sign reversal over `ℚ`:
a fund with `r = 2.50`, `b_ADD = 2.00` (true alpha `+0.50 > 0`) vs `b_BB = 3.10`
(apparent alpha `-0.60 < 0`), mismatch `-1.10`. -/
theorem converse_fake_negative_witness_Q :
    let r : ℚ := 250 / 100
    let b_ADD : ℚ := 200 / 100
    let b_BB : ℚ := 310 / 100
    0 < r - b_ADD ∧
    r - b_BB < 0 ∧
    b_BB - b_ADD > r - b_ADD ∧
    r - b_BB = (r - b_ADD) + (b_ADD - b_BB) := by
  norm_num

/-- Semantic witness in weighted finite-sample expectation over `Fin 2`:
weight `1/2` on Wave 68 Opportunistic Credit (`r=3.28, b_BB=0.28, b_ADD=4.13`) and
weight `1/2` on a neutral fund (`r=1.00, b_BB=1.00, b_ADD=1.00`) yields
weighted mean true alpha `-0.425 < 0`, weighted mean mismatch `+1.925`, and
weighted mean apparent alpha `+1.50 > 0`. -/
theorem weighted_two_fund_sign_reversal_witness_R :
    let w : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
    let r : Fin 2 → ℝ := ![((328 : ℝ) / 100), (1 : ℝ)]
    let b_BB : Fin 2 → ℝ := ![((28 : ℝ) / 100), (1 : ℝ)]
    let b_ADD : Fin 2 → ℝ := ![((413 : ℝ) / 100), (1 : ℝ)]
    (∑ i ∈ Finset.univ, w i = 1) ∧
    weightedExp Finset.univ w (fun i => r i - b_ADD i) = -(85 / 200 : ℝ) ∧
    weightedExp Finset.univ w (fun i => b_ADD i - b_BB i) = (385 / 200 : ℝ) ∧
    weightedExp Finset.univ w (fun i => r i - b_BB i) = (3 / 2 : ℝ) ∧
    0 < weightedExp Finset.univ w (fun i => r i - b_BB i) := by
  dsimp only
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (1 / 2 : ℝ) = 1 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨hsum, ?_, ?_, ?_, ?_⟩
  · simp only [weightedExp, hsum, div_one, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · simp only [weightedExp, hsum, div_one, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · simp only [weightedExp, hsum, div_one, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · simp only [weightedExp, hsum, div_one, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

/-! ## Section 4: Fallback-Contamination Bound -/

/-- Exact mixture-model contamination identity:
when `E_dirty = (1 - p_dirty) * E_clean + p_dirty * E_fallback`,
the contamination error is `p_dirty * (E_fallback - E_clean)`. -/
theorem fallback_contamination_diff (E_clean E_fallback p_dirty : ℝ) :
    ((1 - p_dirty) * E_clean + p_dirty * E_fallback) - E_clean =
      p_dirty * (E_fallback - E_clean) := by
  ring

/-- Exact magnitude identity under `0 ≤ p_dirty`. -/
theorem fallback_contamination_abs_eq (E_clean E_fallback p_dirty : ℝ)
    (hp : 0 ≤ p_dirty) :
    |((1 - p_dirty) * E_clean + p_dirty * E_fallback) - E_clean| =
      p_dirty * |E_fallback - E_clean| := by
  rw [fallback_contamination_diff, abs_mul, abs_of_nonneg hp]

/-- **Fallback-contamination bound (mixture form)**:
`|E_dirty - E_clean| ≤ p_dirty * M` whenever `0 ≤ p_dirty` and
`|E_fallback - E_clean| ≤ M`. -/
theorem fallback_contamination_bound (E_clean E_fallback p_dirty M : ℝ)
    (hp : 0 ≤ p_dirty)
    (hM : |E_fallback - E_clean| ≤ M) :
    |((1 - p_dirty) * E_clean + p_dirty * E_fallback) - E_clean| ≤ p_dirty * M := by
  rw [fallback_contamination_abs_eq E_clean E_fallback p_dirty hp]
  exact mul_le_mul_of_nonneg_left hM hp

/-- Zero-contamination corollary: `p_dirty = 0` implies `E_dirty = E_clean`. -/
theorem fallback_contamination_zero (E_clean E_fallback : ℝ) :
    (1 - (0 : ℝ)) * E_clean + (0 : ℝ) * E_fallback = E_clean := by
  ring

/-- Sharpness witness for the fallback-contamination bound:
equality `|E_dirty - E_clean| = p_dirty * M` is achieved when `E_fallback = E_clean + M`
and `0 ≤ p_dirty`, `0 ≤ M`. -/
theorem fallback_contamination_bound_sharp (E_clean p_dirty M : ℝ)
    (hp : 0 ≤ p_dirty) (hM : 0 ≤ M) :
    |((1 - p_dirty) * E_clean + p_dirty * (E_clean + M)) - E_clean| = p_dirty * M := by
  rw [fallback_contamination_abs_eq E_clean (E_clean + M) p_dirty hp]
  have hsub : E_clean + M - E_clean = M := by ring
  rw [hsub, abs_of_nonneg hM]

/-- **Fallback-contamination bound (weighted finite-sample subset form)**:
Given simplex weights `w` on `s` (`0 ≤ w i`, `∑ i ∈ s, w i = 1`),
a dirty subset `D ⊆ s` with contamination weight `p_dirty = ∑ i ∈ D, w i`,
if clean rows satisfy `x_dirty i = x_clean i` for all `i ∈ s \ D` and
dirty rows satisfy `|x_dirty i - x_clean i| ≤ M` for all `i ∈ D`, then
`|weightedExp s w x_dirty - weightedExp s w x_clean| ≤ p_dirty * M`. -/
theorem fallback_contamination_bound_finset {ι : Type*} [DecidableEq ι]
    (s D : Finset ι) (w x_dirty x_clean : ι → ℝ) (M : ℝ)
    (hsub : D ⊆ s)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1)
    (hclean : ∀ i ∈ s \ D, x_dirty i = x_clean i)
    (hdirty : ∀ i ∈ D, |x_dirty i - x_clean i| ≤ M) :
    |weightedExp s w x_dirty - weightedExp s w x_clean| ≤ (∑ i ∈ D, w i) * M := by
  rw [← weightedExp_sub]
  simp only [weightedExp, hw_sum, div_one]
  calc
    |∑ i ∈ s, w i * (x_dirty i - x_clean i)|
        ≤ ∑ i ∈ s, |w i * (x_dirty i - x_clean i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ D, |w i * (x_dirty i - x_clean i)| +
        ∑ i ∈ s \ D, |w i * (x_dirty i - x_clean i)| := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    _ = ∑ i ∈ D, |w i * (x_dirty i - x_clean i)| := by
          have hz : ∑ i ∈ s \ D, |w i * (x_dirty i - x_clean i)| = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i hi
            rw [hclean i hi]
            simp
          rw [hz, add_zero]
    _ = ∑ i ∈ D, w i * |x_dirty i - x_clean i| := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [abs_mul, abs_of_nonneg (hw_nonneg i (hsub hi))]
    _ ≤ ∑ i ∈ D, w i * M := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul_of_nonneg_left (hdirty i hi) (hw_nonneg i (hsub hi))
    _ = (∑ i ∈ D, w i) * M := by
          rw [Finset.sum_mul]

/-- Exact rational witness for the fallback-contamination bound:
with `10%` fallback rate (`p_dirty = 1/10`) and worst-case Wave 68 mismatch magnitude
`M = 3.85`, the contamination bias is strictly bounded by `0.385`. -/
theorem fallback_contamination_witness_Q :
    let E_clean : ℚ := -85 / 100
    let E_fallback : ℚ := 3
    let p_dirty : ℚ := 1 / 10
    let M : ℚ := 385 / 100
    |E_fallback - E_clean| ≤ M ∧
    |((1 - p_dirty) * E_clean + p_dirty * E_fallback) - E_clean| = 385 / 1000 ∧
    |((1 - p_dirty) * E_clean + p_dirty * E_fallback) - E_clean| ≤ p_dirty * M := by
  norm_num

/-! ## Section 5: Axiom Audit -/

#print axioms benchmark_mismatch_decomposition
#print axioms weightedExp_simplex_mismatch_decomposition
#print axioms weightedExp_mismatch_decomposition
#print axioms sampleMean_mismatch_decomposition
#print axioms fake_positive_of_negative_alpha_iff
#print axioms fake_positive_of_negative_alpha_abs_iff
#print axioms fake_negative_of_positive_alpha_iff
#print axioms fake_negative_of_positive_alpha_abs_iff
#print axioms sign_reversal_implies_mismatch_gt_abs_alpha
#print axioms no_sign_reversal_of_zero_mismatch
#print axioms weightedExp_fake_positive_iff
#print axioms weightedExp_fake_negative_iff
#print axioms oppCredit_decomposition_Q
#print axioms oppCredit_fake_positive_witness_Q
#print axioms oppCredit_fake_positive_witness_R
#print axioms converse_fake_negative_witness_Q
#print axioms weighted_two_fund_sign_reversal_witness_R
#print axioms fallback_contamination_bound
#print axioms fallback_contamination_bound_sharp
#print axioms fallback_contamination_bound_finset
#print axioms fallback_contamination_witness_Q

end Fama.BenchmarkMismatchBias
