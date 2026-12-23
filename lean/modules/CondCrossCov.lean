import Mathlib

set_option autoImplicit false

/-!
# Wave 65 — `CondCrossCov.lean` (31st Standalone Lean 4 Module)

Formalizes the exact algebraic catch of `wave62-vperp5-exact/W62_VPERP5_EXACT.md`:
unconditional orthogonality `E[B3 * B5] = 0` does **not** imply pointwise
conditional orthogonality `E[B3 * B5 | X] = 0`, so retaining the cross-covariance
term `2 * g3 * g5 * c35` inside the square root is **mandatory** for rigorous
Jensen-safe upper bounds on `(A + g3 * S_perp^(3) + g5 * S_perp^(5))_+`.

## Sections
1. Finite discrete probability helpers (expectation, variance, covariance,
   Cauchy–Schwarz, Law of Total Covariance).
2. Exact discrete counterexample over both `ℚ` and `ℝ`: `E[B3 * B5] = 0`
   unconditionally while `E[B3 * B5 | X = false] = 1` and
   `E[B3 * B5 | X = true] = -1` (with `E[B3 | X] = E[B5 | X] = 0` pointwise).
3. Conditional variance positivity:
   `g3^2 * v3 + g5^2 * v5 + 2 * g3 * g5 * c35 ≥ 0` whenever
   `v3 ≥ 0`, `v5 ≥ 0`, and `c35^2 ≤ v3 * v5` (plus strict positivity,
   `sqrt`-form corollary, and chaos-order summation corollary).
4. Sharp joint `(H_3, H_5)` Jensen-safe hinge bound for any finite-support
   discrete conditional law, exact two-point sharpness, and fiber-averaged
   Law-of-Total-Expectation version.
5. Strict error witnesses showing that dropping `2 * g3 * g5 * c35` when
   `g3 * g5 * c35 > 0` strictly understates the sharp bound and violates the
   true upper bound on an explicit discrete law (including a Wave 62 sign
   witness at `g3 = 2.11, g5 = -1.14`).
-/

namespace Fama.Wave65.CondCrossCov

open scoped BigOperators

/-! ## Section 1: Finite Discrete Expectation, Covariance, and Cauchy–Schwarz -/

/-- Expectation under a finite discrete weight function `w : Ω → ℝ`. -/
def discE {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω

/-- Discrete second moment / variance for a zero-mean variable. -/
def discVar0 {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  discE w (fun ω => f ω ^ 2)

/-- Discrete product expectation / covariance for zero-mean variables. -/
def discCov0 {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  discE w (fun ω => f ω * g ω)

/-- Conditional expectation on the fiber `{ω | X ω = x}` using normalized weights. -/
noncomputable def condE {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (w : Ω → ℝ) (X : Ω → ι) (f : Ω → ℝ) (x : ι) : ℝ :=
  (∑ ω : Ω, if X ω = x then w ω * f ω else 0) /
    (∑ ω : Ω, if X ω = x then w ω else 0)

/-- Conditional covariance on the fiber `{ω | X ω = x}` when conditional means vanish. -/
noncomputable def condCov0 {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (w : Ω → ℝ) (X : Ω → ι) (f g : Ω → ℝ) (x : ι) : ℝ :=
  condE w X (fun ω => f ω * g ω) x

/-- Conditional probability mass `P(X = x)`. -/
def fiberProb {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (w : Ω → ℝ) (X : Ω → ι) (x : ι) : ℝ :=
  ∑ ω : Ω, if X ω = x then w ω else 0

lemma discE_const {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw1 : ∑ ω, w ω = 1) (c : ℝ) :
    discE w (fun _ => c) = c := by
  unfold discE
  rw [← Finset.sum_mul, hw1, one_mul]

lemma discE_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    discE w (fun ω => f ω + g ω) = discE w f + discE w g := by
  unfold discE
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma discE_smul {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    discE w (fun ω => c * f ω) = c * discE w f := by
  unfold discE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma discE_nonneg {Ω : Type*} [Fintype Ω] {w f : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ discE w f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (hf ω)

lemma discVar0_nonneg {Ω : Type*} [Fintype Ω] {w f : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) : 0 ≤ discVar0 w f :=
  discE_nonneg hw fun ω => sq_nonneg (f ω)

/-- Weighted discrete Cauchy–Schwarz for `discCov0`. -/
theorem discCov0_sq_le_mul_var {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (f g : Ω → ℝ) :
    discCov0 w f g ^ 2 ≤ discVar0 w f * discVar0 w g := by
  unfold discCov0 discVar0 discE
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω => Real.sqrt (w ω) * f ω)
    (fun ω => Real.sqrt (w ω) * g ω)
  have hL : ∑ ω : Ω, (Real.sqrt (w ω) * f ω) * (Real.sqrt (w ω) * g ω) =
      ∑ ω : Ω, w ω * (f ω * g ω) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hsq : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω := Real.mul_self_sqrt (hw ω)
    calc
      (Real.sqrt (w ω) * f ω) * (Real.sqrt (w ω) * g ω)
          = (Real.sqrt (w ω) * Real.sqrt (w ω)) * (f ω * g ω) := by ring
      _ = w ω * (f ω * g ω) := by rw [hsq]
  have hR1 : ∑ ω : Ω, (Real.sqrt (w ω) * f ω) ^ 2 = ∑ ω : Ω, w ω * f ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  have hR2 : ∑ ω : Ω, (Real.sqrt (w ω) * g ω) ^ 2 = ∑ ω : Ω, w ω * g ω ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  simpa only [hL, hR1, hR2] using hcs

/-- Discrete Jensen inequality for `x ↦ x^2`: `(E[f])^2 ≤ E[f^2]`. -/
theorem sq_discE_le_discE_sq {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (f : Ω → ℝ) :
    discE w f ^ 2 ≤ discE w (fun ω => f ω ^ 2) := by
  have h := discCov0_sq_le_mul_var hw (fun _ => (1 : ℝ)) f
  have h1 : discCov0 w (fun _ => (1 : ℝ)) f = discE w f := by
    unfold discCov0 discE
    refine Finset.sum_congr rfl fun ω _ => by ring
  have h2 : discVar0 w (fun _ => (1 : ℝ)) = 1 := by
    unfold discVar0
    simpa only [one_pow] using discE_const hw1 1
  rw [h1, h2, one_mul] at h
  exact h

/-- Discrete Law of Total Expectation / Total Product Covariance (zero-mean fiber form):
    `∑ x, P(X = x) * E[f * g | X = x] = E[f * g]`. -/
theorem law_of_total_cov0 {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (w : Ω → ℝ) (X : Ω → ι) (f g : Ω → ℝ)
    (hpos : ∀ x, fiberProb w X x ≠ 0) :
    ∑ x : ι, fiberProb w X x * condCov0 w X f g x = discCov0 w f g := by
  have hterm : ∀ x : ι, fiberProb w X x * condCov0 w X f g x =
      ∑ ω : Ω, if X ω = x then w ω * (f ω * g ω) else 0 := by
    intro x
    unfold condCov0 condE fiberProb
    exact mul_div_cancel₀ _ (hpos x)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  unfold discCov0 discE
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

/-! ## Section 2: Exact Discrete Counterexample (`E[B3 * B5] = 0` ⇏ `E[B3 * B5 | X] = 0`)

On `Ω = Fin 4` with uniform weights `1/4`:
- `X(0) = X(1) = false`, `X(2) = X(3) = true`
- `B3 = (1, -1, 1, -1)`
- `B5 = (1, -1, -1, 1)`

Unconditionally: `E[B3] = 0`, `E[B5] = 0`, and `E[B3 * B5] = 0`.
Conditionally on `X`:
- On `X = false`: `E[B3 | X=false] = 0`, `E[B5 | X=false] = 0`, `E[B3 * B5 | X=false] = +1`.
- On `X = true`:  `E[B3 | X=true]  = 0`, `E[B5 | X=true]  = 0`, `E[B3 * B5 | X=true]  = -1`.
-/

/-- Uniform weight `1/4` over `Fin 4` in `ℝ`. -/
noncomputable def cexW : Fin 4 → ℝ := fun _ => (1 : ℝ) / 4

/-- Conditioning variable `X : Fin 4 → Bool`. -/
def cexX : Fin 4 → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true

/-- `H_3`-like residual `B3` over `ℝ`. -/
def cexB3 : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

/-- `H_5`-like residual `B5` over `ℝ`. -/
def cexB5 : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

/-- Rational version of the uniform weight `1/4` over `Fin 4`. -/
def cexWQ : Fin 4 → ℚ := fun _ => (1 : ℚ) / 4

/-- Rational version of `B3`. -/
def cexB3Q : Fin 4 → ℚ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

/-- Rational version of `B5`. -/
def cexB5Q : Fin 4 → ℚ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

lemma cexW_nonneg : ∀ ω : Fin 4, 0 ≤ cexW ω := by
  intro ω; norm_num [cexW]

lemma cexW_sum_one : ∑ ω : Fin 4, cexW ω = 1 := by
  norm_num [Fin.sum_univ_four, cexW]

lemma cex_uncond_mean_B3 : discE cexW cexB3 = 0 := by
  norm_num [discE, Fin.sum_univ_four, cexW, cexB3]

lemma cex_uncond_mean_B5 : discE cexW cexB5 = 0 := by
  norm_num [discE, Fin.sum_univ_four, cexW, cexB5]

lemma cex_uncond_cov_zero : discCov0 cexW cexB3 cexB5 = 0 := by
  norm_num [discCov0, discE, Fin.sum_univ_four, cexW, cexB3, cexB5]

lemma cex_cond_mean_B3 (x : Bool) : condE cexW cexX cexB3 x = 0 := by
  cases x <;> norm_num [condE, Fin.sum_univ_four, cexW, cexX, cexB3]

lemma cex_cond_mean_B5 (x : Bool) : condE cexW cexX cexB5 x = 0 := by
  cases x <;> norm_num [condE, Fin.sum_univ_four, cexW, cexX, cexB5]

lemma cex_cond_cov_false : condCov0 cexW cexX cexB3 cexB5 false = 1 := by
  norm_num [condCov0, condE, Fin.sum_univ_four, cexW, cexX, cexB3, cexB5]

lemma cex_cond_cov_true : condCov0 cexW cexX cexB3 cexB5 true = -1 := by
  norm_num [condCov0, condE, Fin.sum_univ_four, cexW, cexX, cexB3, cexB5]

lemma cex_cond_var_B3 (x : Bool) :
    condE cexW cexX (fun ω => cexB3 ω ^ 2) x = 1 := by
  cases x <;> norm_num [condE, Fin.sum_univ_four, cexW, cexX, cexB3]

lemma cex_cond_var_B5 (x : Bool) :
    condE cexW cexX (fun ω => cexB5 ω ^ 2) x = 1 := by
  cases x <;> norm_num [condE, Fin.sum_univ_four, cexW, cexX, cexB5]

/-- Exact rational counterexample: unconditional `E_Q[B3 * B5] = 0`, yet both
    conditional fibers have nonzero rational product expectation (`+1` and `-1`). -/
theorem cex_rat_uncond_zero_cond_nonzero :
    (∑ ω : Fin 4, cexWQ ω * (cexB3Q ω * cexB5Q ω) = 0) ∧
    ((∑ ω : Fin 4, if cexX ω = false then cexWQ ω * (cexB3Q ω * cexB5Q ω) else 0) /
      (∑ ω : Fin 4, if cexX ω = false then cexWQ ω else 0) = 1) ∧
    ((∑ ω : Fin 4, if cexX ω = true then cexWQ ω * (cexB3Q ω * cexB5Q ω) else 0) /
      (∑ ω : Fin 4, if cexX ω = true then cexWQ ω else 0) = -1) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_four, cexWQ, cexX, cexB3Q, cexB5Q]

/-- Core impossibility theorem over `ℝ`: unconditional orthogonality
    `E[B3 * B5] = 0` (even with zero conditional means) does **not** imply
    pointwise conditional orthogonality `E[B3 * B5 | X = x] = 0`. -/
theorem uncond_zero_not_implies_cond_zero :
    ∃ (w : Fin 4 → ℝ) (X : Fin 4 → Bool) (B3 B5 : Fin 4 → ℝ),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω = 1) ∧
      (∀ x, 0 < fiberProb w X x) ∧
      (∀ x, condE w X B3 x = 0) ∧
      (∀ x, condE w X B5 x = 0) ∧
      discCov0 w B3 B5 = 0 ∧
      ∃ x, condCov0 w X B3 B5 x ≠ 0 := by
  refine ⟨cexW, cexX, cexB3, cexB5, cexW_nonneg, cexW_sum_one, ?_,
    cex_cond_mean_B3, cex_cond_mean_B5, cex_uncond_cov_zero, false, ?_⟩
  · intro x; cases x <;> norm_num [fiberProb, Fin.sum_univ_four, cexW, cexX]
  · rw [cex_cond_cov_false]; norm_num

/-- Law of Total Covariance check on the counterexample:
    `(1/2) * 1 + (1/2) * (-1) = 0`. -/
theorem cex_law_of_total_cov_zero :
    ∑ x : Bool, fiberProb cexW cexX x * condCov0 cexW cexX cexB3 cexB5 x = 0 := by
  rw [law_of_total_cov0 cexW cexX cexB3 cexB5]
  · exact cex_uncond_cov_zero
  · intro x; cases x <;> norm_num [fiberProb, Fin.sum_univ_four, cexW, cexX]

/-! ## Section 3: Conditional Variance Positivity -/

/-- Quadratic form for the conditional variance of `g3 * S_perp^(3) + g5 * S_perp^(5)`. -/
def condQuadVar (g3 g5 v3 v5 c35 : ℝ) : ℝ :=
  g3 ^ 2 * v3 + g5 ^ 2 * v5 + 2 * g3 * g5 * c35

/-- **Conditional variance positivity**: whenever `v3 ≥ 0`, `v5 ≥ 0`, and
    Cauchy–Schwarz `c35^2 ≤ v3 * v5` holds,
    `g3^2 * v3 + g5^2 * v5 + 2 * g3 * g5 * c35 ≥ 0` for all `g3, g5 ∈ ℝ`. -/
theorem condQuadVar_nonneg {g3 g5 v3 v5 c35 : ℝ}
    (hv3 : 0 ≤ v3) (hv5 : 0 ≤ v5) (hcs : c35 ^ 2 ≤ v3 * v5) :
    0 ≤ condQuadVar g3 g5 v3 v5 c35 := by
  unfold condQuadVar
  rcases eq_or_lt_of_le hv3 with rfl | hv3_pos
  · have hc0 : c35 = 0 := by nlinarith [sq_nonneg c35]
    subst hc0
    nlinarith [sq_nonneg g5]
  · have hscaled : 0 ≤ v3 * (g3 ^ 2 * v3 + g5 ^ 2 * v5 + 2 * g3 * g5 * c35) := by
      have hid : v3 * (g3 ^ 2 * v3 + g5 ^ 2 * v5 + 2 * g3 * g5 * c35) =
          (g3 * v3 + g5 * c35) ^ 2 + g5 ^ 2 * (v3 * v5 - c35 ^ 2) := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs))
    exact nonneg_of_mul_nonneg_right hscaled hv3_pos

/-- Equivalent `sqrt`-Cauchy–Schwarz formulation: `|c35| ≤ √(v3 * v5)` implies
    `condQuadVar g3 g5 v3 v5 c35 ≥ 0`. -/
theorem condQuadVar_nonneg_of_abs_le_sqrt {g3 g5 v3 v5 c35 : ℝ}
    (hv3 : 0 ≤ v3) (hv5 : 0 ≤ v5) (hcs : |c35| ≤ Real.sqrt (v3 * v5)) :
    0 ≤ condQuadVar g3 g5 v3 v5 c35 := by
  apply condQuadVar_nonneg hv3 hv5
  have hsq : |c35| ^ 2 ≤ Real.sqrt (v3 * v5) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg c35) hcs 2
  rw [sq_abs, Real.sq_sqrt (mul_nonneg hv3 hv5)] at hsq
  exact hsq

/-- Strict conditional variance positivity under strict Cauchy–Schwarz
    `c35^2 < v3 * v5` and a nonzero coefficient `(g3 ≠ 0 ∨ g5 ≠ 0)`. -/
theorem condQuadVar_pos_of_strict_cs {g3 g5 v3 v5 c35 : ℝ}
    (hv3 : 0 ≤ v3) (hcs : c35 ^ 2 < v3 * v5) (hg : g3 ≠ 0 ∨ g5 ≠ 0) :
    0 < condQuadVar g3 g5 v3 v5 c35 := by
  have hv3_pos : 0 < v3 := by
    by_contra h
    push Not at h
    have hv30 : v3 = 0 := le_antisymm h hv3
    subst hv30
    nlinarith [sq_nonneg c35]
  unfold condQuadVar
  have hid : v3 * (g3 ^ 2 * v3 + g5 ^ 2 * v5 + 2 * g3 * g5 * c35) =
      (g3 * v3 + g5 * c35) ^ 2 + g5 ^ 2 * (v3 * v5 - c35 ^ 2) := by ring
  have hscaled : 0 < v3 * (g3 ^ 2 * v3 + g5 ^ 2 * v5 + 2 * g3 * g5 * c35) := by
    rw [hid]
    by_cases hg5 : g5 = 0
    · subst hg5
      have hg3 : g3 ≠ 0 := hg.resolve_right (by simp)
      simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · have h2 : 0 < g5 ^ 2 * (v3 * v5 - c35 ^ 2) :=
        mul_pos (sq_pos_of_ne_zero hg5) (sub_pos.mpr hcs)
      linarith [sq_nonneg (g3 * v3 + g5 * c35)]
  exact pos_of_mul_pos_right hscaled (le_of_lt hv3_pos)

/-- Chaos-order summation corollary (mirrors W62 `∑_{q=1}^3 q! w_q^T G_q w_q`):
    if each chaos order `q` has nonneg variances and satisfies Cauchy–Schwarz,
    then the weighted sum over `q` is nonneg. -/
theorem condQuadVar_sum_nonneg {ι : Type*} [Fintype ι]
    (g3 g5 : ℝ) (alpha v3 v5 c35 : ι → ℝ)
    (halpha : ∀ q, 0 ≤ alpha q)
    (hv3 : ∀ q, 0 ≤ v3 q) (hv5 : ∀ q, 0 ≤ v5 q)
    (hcs : ∀ q, c35 q ^ 2 ≤ v3 q * v5 q) :
    0 ≤ condQuadVar g3 g5
      (∑ q, alpha q * v3 q) (∑ q, alpha q * v5 q) (∑ q, alpha q * c35 q) := by
  have hlin : condQuadVar g3 g5
      (∑ q, alpha q * v3 q) (∑ q, alpha q * v5 q) (∑ q, alpha q * c35 q) =
      ∑ q, alpha q * condQuadVar g3 g5 (v3 q) (v5 q) (c35 q) := by
    unfold condQuadVar
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun q _ => by ring
      · refine Finset.sum_congr rfl fun q _ => by ring
    · refine Finset.sum_congr rfl fun q _ => by ring
  rw [hlin]
  exact Finset.sum_nonneg fun q _ =>
    mul_nonneg (halpha q) (condQuadVar_nonneg (hv3 q) (hv5 q) (hcs q))

/-- Discrete variance of the joint perturbation `g3 * S3 + g5 * S5` equals
    `condQuadVar g3 g5 v3 v5 c35`. -/
theorem discVar0_linear_comb {Ω : Type*} [Fintype Ω] (w S3 S5 : Ω → ℝ) (g3 g5 : ℝ) :
    discVar0 w (fun ω => g3 * S3 ω + g5 * S5 ω) =
      condQuadVar g3 g5 (discVar0 w S3) (discVar0 w S5) (discCov0 w S3 S5) := by
  unfold discVar0 discCov0 condQuadVar discE
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Positivity of `condQuadVar` for any actual discrete conditional law follows
    immediately from `discCov0_sq_le_mul_var`. -/
theorem disc_condQuadVar_nonneg {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (S3 S5 : Ω → ℝ) (g3 g5 : ℝ) :
    0 ≤ condQuadVar g3 g5 (discVar0 w S3) (discVar0 w S5) (discCov0 w S3 S5) :=
  condQuadVar_nonneg (discVar0_nonneg hw) (discVar0_nonneg hw)
    (discCov0_sq_le_mul_var hw S3 S5)

/-! ## Section 4: Sharp Joint `(H_3, H_5)` Jensen-Safe Hinge Bound -/

/-- The sharp Jensen-safe upper bound function `(A + √(A^2 + V)) / 2`. -/
noncomputable def hingeBound (A V : ℝ) : ℝ :=
  (A + Real.sqrt (A ^ 2 + V)) / 2

/-- Helper identity: `max x 0 = (x + |x|) / 2`. -/
lemma max_zero_eq_half_add_abs (x : ℝ) : max x 0 = (x + |x|) / 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · push Not at hx
    rw [max_eq_right (le_of_lt hx), abs_of_neg hx]; ring

/-- Universal sharp hinge-sqrt bound for any zero-mean finite-support discrete law:
    `E[(A + Z)_+] ≤ (A + √(A^2 + Var(Z))) / 2`. -/
theorem disc_hinge_bound {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (A : ℝ) (Z : Ω → ℝ)
    (hZ0 : discE w Z = 0) :
    discE w (fun ω => max (A + Z ω) 0) ≤ hingeBound A (discVar0 w Z) := by
  have hrew : discE w (fun ω => max (A + Z ω) 0) =
      (A + discE w (fun ω => |A + Z ω|)) / 2 := by
    have h1 : discE w (fun ω => max (A + Z ω) 0) =
        discE w (fun ω => (1 / 2 : ℝ) * ((A + Z ω) + |A + Z ω|)) := by
      unfold discE
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only
      rw [max_zero_eq_half_add_abs]; ring
    rw [h1, discE_smul, discE_add, discE_add, discE_const hw1 A, hZ0, add_zero]
    ring
  have hsq : discE w (fun ω => |A + Z ω|) ^ 2 ≤ A ^ 2 + discVar0 w Z := by
    have hj := sq_discE_le_discE_sq hw hw1 (fun ω => |A + Z ω|)
    have h2 : discE w (fun ω => |A + Z ω| ^ 2) = A ^ 2 + discVar0 w Z := by
      have hexp : discE w (fun ω => |A + Z ω| ^ 2) =
          discE w (fun ω => A ^ 2 + (2 * A * Z ω + Z ω ^ 2)) := by
        unfold discE
        refine Finset.sum_congr rfl fun ω _ => by
          dsimp only
          rw [sq_abs]; ring
      rw [hexp, discE_add, discE_add, discE_const hw1 (A ^ 2), discE_smul, hZ0,
        mul_zero, zero_add]
      rfl
    simpa only [h2] using hj
  have habs_le : discE w (fun ω => |A + Z ω|) ≤ Real.sqrt (A ^ 2 + discVar0 w Z) :=
    Real.le_sqrt_of_sq_le hsq
  rw [hrew]
  unfold hingeBound
  linarith

/-- **Joint `(H_3, H_5)` sharp Jensen-safe hinge bound** (with full cross-covariance
    `2 * g3 * g5 * c35` retained inside the square root) for any zero-mean
    discrete finite-support conditional law. -/
theorem joint_H3_H5_jensen_safe_bound {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (A g3 g5 : ℝ) (S3 S5 : Ω → ℝ)
    (hS3 : discE w S3 = 0) (hS5 : discE w S5 = 0) :
    discE w (fun ω => max (A + g3 * S3 ω + g5 * S5 ω) 0) ≤
      hingeBound A (condQuadVar g3 g5 (discVar0 w S3) (discVar0 w S5) (discCov0 w S3 S5)) := by
  have hZ0 : discE w (fun ω => g3 * S3 ω + g5 * S5 ω) = 0 := by
    rw [discE_add, discE_smul, discE_smul, hS3, hS5]; ring
  have h := disc_hinge_bound hw hw1 A (fun ω => g3 * S3 ω + g5 * S5 ω) hZ0
  have hadd : (fun ω => max (A + g3 * S3 ω + g5 * S5 ω) 0) =
      (fun ω => max (A + (g3 * S3 ω + g5 * S5 ω)) 0) := by
    ext ω; ring_nf
  rw [hadd, ← discVar0_linear_comb]
  exact h

/-- Fiber-averaged version (Law of Total Expectation over `X ∈ ι`):
    mirrors W62 §2 conditional expectation given `(X_1^*, X_2)`. -/
theorem joint_H3_H5_jensen_safe_averaged {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : ι → ℝ) (hp : ∀ x, 0 ≤ p x)
    (w : ι → Ω → ℝ) (hw : ∀ x ω, 0 ≤ w x ω) (hw1 : ∀ x, ∑ ω, w x ω = 1)
    (A : ι → ℝ) (g3 g5 : ℝ) (S3 S5 : ι → Ω → ℝ)
    (hS3 : ∀ x, discE (w x) (S3 x) = 0) (hS5 : ∀ x, discE (w x) (S5 x) = 0) :
    ∑ x : ι, p x * discE (w x) (fun ω => max (A x + g3 * S3 x ω + g5 * S5 x ω) 0) ≤
      ∑ x : ι, p x * hingeBound (A x)
        (condQuadVar g3 g5 (discVar0 (w x) (S3 x))
          (discVar0 (w x) (S5 x)) (discCov0 (w x) (S3 x) (S5 x))) :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left
      (joint_H3_H5_jensen_safe_bound (hw x) (hw1 x) (A x) g3 g5 (S3 x) (S5 x)
        (hS3 x) (hS5 x))
      (hp x)

/-- **Exact sharpness** of `hingeBound`: for every `A : ℝ` and `V ≥ 0` with
    `0 < A^2 + V`, there exists a zero-mean two-point discrete law over `Fin 2`
    with variance `V` that achieves equality in `disc_hinge_bound`. -/
theorem hinge_bound_sharp_two_point (A V : ℝ) (hV : 0 ≤ V) (hR2 : 0 < A ^ 2 + V) :
    ∃ (w Z : Fin 2 → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      discE w Z = 0 ∧ discVar0 w Z = V ∧
      discE w (fun i => max (A + Z i) 0) = hingeBound A V := by
  let R : ℝ := Real.sqrt (A ^ 2 + V)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hR_sq : R ^ 2 = A ^ 2 + V := Real.sq_sqrt (le_of_lt hR2)
  have hA_abs : |A| ≤ R := by
    have : A ^ 2 ≤ R ^ 2 := by linarith
    have := Real.sqrt_le_sqrt this
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hR_pos)] using this
  have hA_le_R : A ≤ R := le_trans (le_abs_self A) hA_abs
  have hnegA_le_R : -A ≤ R := le_trans (neg_le_abs A) hA_abs
  let w : Fin 2 → ℝ
    | 0 => (R + A) / (2 * R)
    | 1 => (R - A) / (2 * R)
  let Z : Fin 2 → ℝ
    | 0 => R - A
    | 1 => -R - A
  refine ⟨w, Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact div_nonneg (by linarith) (by positivity)
    · exact div_nonneg (by linarith) (by positivity)
  · simp only [Fin.sum_univ_two, w]
    field_simp [hR_ne]; ring
  · simp only [discE, Fin.sum_univ_two, w, Z]
    field_simp [hR_ne]; ring
  · simp only [discVar0, discE, Fin.sum_univ_two, w, Z]
    field_simp [hR_ne]
    nlinarith [hR_sq]
  · simp only [discE, Fin.sum_univ_two, w, Z, hingeBound]
    have h0 : A + (R - A) = R := by ring
    have h1 : A + (-R - A) = -R := by ring
    rw [h0, h1, max_eq_left (le_of_lt hR_pos), max_eq_right (by linarith)]
    field_simp [hR_ne]; ring

/-! ## Section 5: Strict Error Witnesses (Dropping `2 * g3 * g5 * c35` Fails!) -/

/-- General strict monotonicity: whenever `g3 * g5 * c35 > 0` and
    `v3 ≥ 0, v5 ≥ 0`, dropping `2 * g3 * g5 * c35` strictly understates
    the true sharp hinge bound for **every** shift `A : ℝ`. -/
theorem dropped_cross_strictly_lt_exact {A g3 g5 v3 v5 c35 : ℝ}
    (hv3 : 0 ≤ v3) (hv5 : 0 ≤ v5) (hcross : 0 < g3 * g5 * c35) :
    hingeBound A (g3 ^ 2 * v3 + g5 ^ 2 * v5) <
      hingeBound A (condQuadVar g3 g5 v3 v5 c35) := by
  unfold hingeBound condQuadVar
  have hbase_nn : 0 ≤ A ^ 2 + (g3 ^ 2 * v3 + g5 ^ 2 * v5) := by positivity
  have hlt : A ^ 2 + (g3 ^ 2 * v3 + g5 ^ 2 * v5) <
      A ^ 2 + (g3 ^ 2 * v3 + g5 ^ 2 * v5 + 2 * g3 * g5 * c35) := by linarith
  have hsqrt : Real.sqrt (A ^ 2 + (g3 ^ 2 * v3 + g5 ^ 2 * v5)) <
      Real.sqrt (A ^ 2 + (g3 ^ 2 * v3 + g5 ^ 2 * v5 + 2 * g3 * g5 * c35)) :=
    Real.sqrt_lt_sqrt hbase_nn hlt
  linarith

/-- Concrete discrete error witness over `Fin 2` (`w = (1/2, 1/2)`, `A = 0`,
    `g3 = 1`, `g5 = 1`, `S3 = S5 = (1, -1)`):
    - `E[S3] = E[S5] = 0`, `v3 = 1`, `v5 = 1`, `c35 = 1`, `g3 * g5 * c35 = 1 > 0`.
    - True LHS `E[(A + g3 * S3 + g5 * S5)_+] = 1`.
    - Exact bound with cross-covariance `= (0 + √4) / 2 = 1` (tight!).
    - Dropped-cross bound `= (0 + √2) / 2 < 1` (**strictly violated!**). -/
theorem witness_dropped_cross_violates_upper_bound :
    let w : Fin 2 → ℝ := fun _ => (1 : ℝ) / 2
    let S3 : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let S5 : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let A : ℝ := 0
    let g3 : ℝ := 1
    let g5 : ℝ := 1
    discE w S3 = 0 ∧
    discE w S5 = 0 ∧
    0 < g3 * g5 * discCov0 w S3 S5 ∧
    hingeBound A (g3 ^ 2 * discVar0 w S3 + g5 ^ 2 * discVar0 w S5) <
      discE w (fun i => max (A + g3 * S3 i + g5 * S5 i) 0) ∧
    discE w (fun i => max (A + g3 * S3 i + g5 * S5 i) 0) =
      hingeBound A (condQuadVar g3 g5 (discVar0 w S3) (discVar0 w S5) (discCov0 w S3 S5)) := by
  dsimp only
  have hS3 : discE (fun _ : Fin 2 => (1 : ℝ) / 2) (fun i => if i = 0 then 1 else -1) = 0 := by
    norm_num [discE, Fin.sum_univ_two]
  have hV : discVar0 (fun _ : Fin 2 => (1 : ℝ) / 2) (fun i => if i = 0 then 1 else -1) = 1 := by
    norm_num [discVar0, discE, Fin.sum_univ_two]
  have hC : discCov0 (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun i => if i = 0 then 1 else -1) (fun i => if i = 0 then 1 else -1) = 1 := by
    norm_num [discCov0, discE, Fin.sum_univ_two]
  have hLHS : discE (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun i => max (0 + 1 * (if i = 0 then (1 : ℝ) else -1) +
        1 * (if i = 0 then (1 : ℝ) else -1)) 0) = 1 := by
    norm_num [discE, Fin.sum_univ_two]
  refine ⟨hS3, hS3, ?_, ?_, ?_⟩
  · rw [hC]; norm_num
  · rw [hV, hLHS]
    unfold hingeBound
    have hsqrt2 : Real.sqrt ((0 : ℝ) ^ 2 + (1 ^ 2 * 1 + 1 ^ 2 * 1)) < 2 := by
      rw [show (0 : ℝ) ^ 2 + (1 ^ 2 * 1 + 1 ^ 2 * 1) = 2 by norm_num]
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  · rw [hV, hC, hLHS]
    unfold hingeBound condQuadVar
    norm_num

/-- Wave 62 sign-combination witness: on the `X = true` fiber of the exact
    unconditional-zero counterexample (`c35 = -1`, `v3 = v5 = 1`), the W62
    optimal signs `(g3 = 211/100, g5 = -114/100)` yield `g3 * g5 * c35 > 0`,
    so omitting the cross-covariance term strictly violates the true upper bound
    at `A = 0`. -/
theorem witness_w62_signs_dropped_cross_violates :
    let g3 : ℝ := 211 / 100
    let g5 : ℝ := -114 / 100
    let v3 : ℝ := 1
    let v5 : ℝ := 1
    let c35 : ℝ := condCov0 cexW cexX cexB3 cexB5 true
    0 < g3 * g5 * c35 ∧
    hingeBound 0 (g3 ^ 2 * v3 + g5 ^ 2 * v5) <
      hingeBound 0 (condQuadVar g3 g5 v3 v5 c35) ∧
    hingeBound 0 (g3 ^ 2 * v3 + g5 ^ 2 * v5) <
      condE cexW cexX (fun ω => max (0 + g3 * cexB3 ω + g5 * cexB5 ω) 0) true := by
  dsimp only
  have hc : condCov0 cexW cexX cexB3 cexB5 true = -1 := cex_cond_cov_true
  rw [hc]
  have hcross : (0 : ℝ) < (211 / 100 : ℝ) * (-114 / 100) * (-1) := by norm_num
  refine ⟨hcross, dropped_cross_strictly_lt_exact (by norm_num) (by norm_num) hcross, ?_⟩
  have hLHS : condE cexW cexX
      (fun ω => max (0 + (211 / 100 : ℝ) * cexB3 ω + (-114 / 100 : ℝ) * cexB5 ω) 0) true =
      325 / 200 := by
    norm_num [condE, Fin.sum_univ_four, cexW, cexX, cexB3, cexB5]
  rw [hLHS]
  unfold hingeBound
  have hlt : Real.sqrt (0 ^ 2 + ((211 / 100 : ℝ) ^ 2 * 1 + (-114 / 100 : ℝ) ^ 2 * 1)) <
      325 / 100 := by
    have hnum : (0 : ℝ) ^ 2 + ((211 / 100 : ℝ) ^ 2 * 1 + (-114 / 100 : ℝ) ^ 2 * 1) <
        (325 / 100 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num) hnum
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 325 / 100)] using this
  linarith

end Fama.Wave65.CondCrossCov
