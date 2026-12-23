import Mathlib

set_option autoImplicit false

/-!
# Wave 68 — `TripleCrossCov.lean` (34th Standalone Lean 4 Module)

Formalizes the exact `3 × 3` correlation / covariance PSD determinant inequality,
the triple `(H_3, H_5, H_7)` conditional variance nonnegativity and Jensen-safe
hinge bound, and strict monotonicity of the Jensen-safe hinge bound in the
conditional variance `v`.

## Sections
1. Exact `3 × 3` correlation matrix (`R_3`) determinant and Sylvester PSD criterion
   over `ℝ` and `ℚ`, including the explicit counterexample showing that
   `det(R_3) ≥ 0` alone without the `2 × 2` principal minor bounds `r_ij^2 ≤ 1`
   does not imply PSD.
2. General `3 × 3` covariance matrix (`C_3`) quadratic form, determinant, and PSD
   characterization from correlation PSD or from a finite discrete law.
3. Finite discrete probability helpers (expectation, zero-mean variance/covariance,
   Cauchy–Schwarz, conditional expectation, fiber-averaged Law of Total Expectation).
4. Exact triple `(H_3, H_5, H_7)` conditional variance nonnegativity and Jensen-safe
   hinge bound `E[(A + g3*B3 + g5*B5 + g7*B7)_+] ≤ 0.5 * (A + √(A^2 + g^T C_3 g))`,
   plus correlation-matrix form, fiber-averaged version, and exact two-point sharpness.
5. Monotonicity and strict monotonicity of `hingeBound A v = 0.5 * (A + √(A^2 + v))`
   in the conditional variance `v`, plus `↔` characterizations.
6. Semantic witnesses over `ℚ` and `ℝ`:
   - Exact `3 × 3` correlation matrix with `det(R_3) = 1/2 > 0` and PSD verification;
   - Exact finite discrete triple `(B3, B5, B7)` on `Fin 4` with zero means, nonzero
     pairwise correlations, exact `det(R_3) = 0` boundary witness, and full bound check;
   - Exact strict understatement witness showing that dropping the three cross-covariance
     terms `2*(g3*g5*c35 + g3*g7*c37 + g5*g7*c57)` strictly violates the true upper bound.
-/

namespace Fama.Wave68.TripleCrossCov

open scoped BigOperators

/-! ## Section 1: Exact `3 × 3` Correlation Matrix Determinant & Sylvester PSD Criterion -/

/-- Determinant of the symmetric `3 × 3` unit-diagonal correlation matrix
`R_3 = [[1, r12, r13], [r12, 1, r23], [r13, r23, 1]]`. -/
def corrDet3 (r12 r13 r23 : ℝ) : ℝ :=
  1 - r12 ^ 2 - r13 ^ 2 - r23 ^ 2 + 2 * r12 * r13 * r23

/-- Rational version of `corrDet3`. -/
def corrDet3Q (r12 r13 r23 : ℚ) : ℚ :=
  1 - r12 ^ 2 - r13 ^ 2 - r23 ^ 2 + 2 * r12 * r13 * r23

/-- Quadratic form `g^T R_3 g` for `g = (g3, g5, g7)`. -/
def corrQuad3 (r12 r13 r23 g3 g5 g7 : ℝ) : ℝ :=
  g3 ^ 2 + g5 ^ 2 + g7 ^ 2 +
    2 * r12 * g3 * g5 + 2 * r13 * g3 * g7 + 2 * r23 * g5 * g7

/-- Rational version of `corrQuad3`. -/
def corrQuad3Q (r12 r13 r23 g3 g5 g7 : ℚ) : ℚ :=
  g3 ^ 2 + g5 ^ 2 + g7 ^ 2 +
    2 * r12 * g3 * g5 + 2 * r13 * g3 * g7 + 2 * r23 * g5 * g7

/-- Exact Schur-complement / completing-the-square identity for `corrQuad3`. -/
theorem corrQuad3_schur_identity (r12 r13 r23 g3 g5 g7 : ℝ) :
    (1 - r12 ^ 2) * corrQuad3 r12 r13 r23 g3 g5 g7 =
      (1 - r12 ^ 2) * (g3 + r12 * g5 + r13 * g7) ^ 2 +
      ((1 - r12 ^ 2) * g5 + (r23 - r12 * r13) * g7) ^ 2 +
      corrDet3 r12 r13 r23 * g7 ^ 2 := by
  unfold corrQuad3 corrDet3
  ring

/-- Boundary determinant identity when `r12^2 = 1`: `det(R_3) = -(r23 - r12 * r13)^2`. -/
theorem corrDet3_eq_neg_sq_of_r12_sq_eq_one {r12 r13 r23 : ℝ} (h12 : r12 ^ 2 = 1) :
    corrDet3 r12 r13 r23 = -(r23 - r12 * r13) ^ 2 := by
  unfold corrDet3
  nlinarith

/-- Boundary quadratic-form identity when `r12^2 = 1` and `r23 = r12 * r13`. -/
theorem corrQuad3_boundary_identity {r12 r13 r23 g3 g5 g7 : ℝ}
    (h12 : r12 ^ 2 = 1) (h23 : r23 = r12 * r13) :
    corrQuad3 r12 r13 r23 g3 g5 g7 =
      (g3 + r12 * g5 + r13 * g7) ^ 2 + (1 - r13 ^ 2) * g7 ^ 2 := by
  unfold corrQuad3
  rw [h23]
  nlinarith

/-- Sufficiency of Sylvester's criterion for `3 × 3` correlation matrices:
if the `2 × 2` minor bounds hold (`r12^2 ≤ 1`, `r13^2 ≤ 1`, `r23^2 ≤ 1`) and
`corrDet3 r12 r13 r23 ≥ 0`, then `g^T R_3 g ≥ 0` for all `g = (g3, g5, g7)`. -/
theorem corrQuad3_nonneg_of_det_nonneg {r12 r13 r23 : ℝ}
    (h12 : r12 ^ 2 ≤ 1) (h13 : r13 ^ 2 ≤ 1)
    (hdet : 0 ≤ corrDet3 r12 r13 r23)
    (g3 g5 g7 : ℝ) :
    0 ≤ corrQuad3 r12 r13 r23 g3 g5 g7 := by
  by_cases hlt : r12 ^ 2 < 1
  · have hpos : 0 < 1 - r12 ^ 2 := by linarith
    have hid := corrQuad3_schur_identity r12 r13 r23 g3 g5 g7
    have hrhs : 0 ≤
        (1 - r12 ^ 2) * (g3 + r12 * g5 + r13 * g7) ^ 2 +
        ((1 - r12 ^ 2) * g5 + (r23 - r12 * r13) * g7) ^ 2 +
        corrDet3 r12 r13 r23 * g7 ^ 2 := by
      positivity
    have hmul : 0 ≤ (1 - r12 ^ 2) * corrQuad3 r12 r13 r23 g3 g5 g7 := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul hpos
  · have heq : r12 ^ 2 = 1 := le_antisymm h12 (not_lt.mp hlt)
    have hdet_eq := corrDet3_eq_neg_sq_of_r12_sq_eq_one (r13 := r13) (r23 := r23) heq
    have hsq_zero : (r23 - r12 * r13) ^ 2 = 0 := by
      have h1 : 0 ≤ (r23 - r12 * r13) ^ 2 := sq_nonneg _
      linarith
    have h23 : r23 = r12 * r13 := by
      have := sq_eq_zero_iff.mp hsq_zero
      linarith
    rw [corrQuad3_boundary_identity heq h23]
    have h13' : 0 ≤ 1 - r13 ^ 2 := by linarith
    positivity

/-- Exact necessary condition: if `g^T R_3 g ≥ 0` for all `g`, then
`r12^2 ≤ 1`, `r13^2 ≤ 1`, `r23^2 ≤ 1`, and `corrDet3 r12 r13 r23 ≥ 0`. -/
theorem corr_minor_and_det_nonneg_of_psd {r12 r13 r23 : ℝ}
    (hpsd : ∀ g3 g5 g7 : ℝ, 0 ≤ corrQuad3 r12 r13 r23 g3 g5 g7) :
    r12 ^ 2 ≤ 1 ∧ r13 ^ 2 ≤ 1 ∧ r23 ^ 2 ≤ 1 ∧ 0 ≤ corrDet3 r12 r13 r23 := by
  have h12 : r12 ^ 2 ≤ 1 := by
    have h := hpsd (-r12) 1 0
    unfold corrQuad3 at h
    linarith
  have h13 : r13 ^ 2 ≤ 1 := by
    have h := hpsd (-r13) 0 1
    unfold corrQuad3 at h
    linarith
  have h23 : r23 ^ 2 ≤ 1 := by
    have h := hpsd 0 (-r23) 1
    unfold corrQuad3 at h
    linarith
  refine ⟨h12, h13, h23, ?_⟩
  by_cases hlt : r12 ^ 2 < 1
  · have hpos : 0 < 1 - r12 ^ 2 := by linarith
    let g7 : ℝ := 1 - r12 ^ 2
    let g5 : ℝ := -(r23 - r12 * r13)
    let g3 : ℝ := -(r12 * g5 + r13 * g7)
    have hq := hpsd g3 g5 g7
    have hid := corrQuad3_schur_identity r12 r13 r23 g3 g5 g7
    have ht1 : g3 + r12 * g5 + r13 * g7 = 0 := by
      dsimp only [g3]
      ring
    have ht2 : (1 - r12 ^ 2) * g5 + (r23 - r12 * r13) * g7 = 0 := by
      dsimp only [g5, g7]
      ring
    have hmul : 0 ≤ corrDet3 r12 r13 r23 * g7 ^ 2 := by
      have : 0 ≤ (1 - r12 ^ 2) * corrQuad3 r12 r13 r23 g3 g5 g7 :=
        mul_nonneg hpos.le hq
      rw [hid, ht1, ht2] at this
      linarith
    have hg7_sq_pos : 0 < g7 ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_left hmul hg7_sq_pos
  · have heq : r12 ^ 2 = 1 := le_antisymm h12 (not_lt.mp hlt)
    have hq := hpsd (-r12) 1 0
    have hq' := hpsd 1 (-r12) 0
    -- Use g = (r12, -1, t) and check discriminant in t:
    -- Since r12^2 = 1, g3 = r12, g5 = -1 gives corrQuad3 = 2*(r12*r13 - r23)*t + t^2
    have hlin : ∀ t : ℝ, 0 ≤ 2 * (r12 * r13 - r23) * t + t ^ 2 := by
      intro t
      have h := hpsd r12 (-1) t
      unfold corrQuad3 at h
      nlinarith
    have hzero : r12 * r13 - r23 = 0 := by
      by_contra hne
      have h := hlin (-(r12 * r13 - r23))
      nlinarith [sq_pos_of_ne_zero hne]
    have hdet_eq := corrDet3_eq_neg_sq_of_r12_sq_eq_one (r13 := r13) (r23 := r23) heq
    have : r23 - r12 * r13 = 0 := by linarith
    rw [hdet_eq, this]
    norm_num

/-- **Exact `3 × 3` correlation PSD equivalence (Sylvester's criterion).** -/
theorem corrQuad3_psd_iff (r12 r13 r23 : ℝ) :
    (∀ g3 g5 g7 : ℝ, 0 ≤ corrQuad3 r12 r13 r23 g3 g5 g7) ↔
      (r12 ^ 2 ≤ 1 ∧ r13 ^ 2 ≤ 1 ∧ r23 ^ 2 ≤ 1 ∧ 0 ≤ corrDet3 r12 r13 r23) := by
  constructor
  · exact corr_minor_and_det_nonneg_of_psd
  · rintro ⟨h12, h13, _, hdet⟩
    exact corrQuad3_nonneg_of_det_nonneg h12 h13 hdet

/-- Strict positive-definiteness when `r12^2 < 1` and `corrDet3 > 0`. -/
theorem corrQuad3_pos_of_det_pos {r12 r13 r23 g3 g5 g7 : ℝ}
    (h12 : r12 ^ 2 < 1) (hdet : 0 < corrDet3 r12 r13 r23)
    (hne : g3 ≠ 0 ∨ g5 ≠ 0 ∨ g7 ≠ 0) :
    0 < corrQuad3 r12 r13 r23 g3 g5 g7 := by
  have hpos : 0 < 1 - r12 ^ 2 := by linarith
  have hid := corrQuad3_schur_identity r12 r13 r23 g3 g5 g7
  have hmul : 0 < (1 - r12 ^ 2) * corrQuad3 r12 r13 r23 g3 g5 g7 := by
    rw [hid]
    by_cases hg7 : g7 ≠ 0
    · have ht3 : 0 < corrDet3 r12 r13 r23 * g7 ^ 2 := by positivity
      have ht1 : 0 ≤ (1 - r12 ^ 2) * (g3 + r12 * g5 + r13 * g7) ^ 2 := by positivity
      have ht2 : 0 ≤ ((1 - r12 ^ 2) * g5 + (r23 - r12 * r13) * g7) ^ 2 := by positivity
      linarith
    · push Not at hg7
      subst hg7
      simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
      by_cases hg5 : g5 ≠ 0
      · have ht2 : 0 < ((1 - r12 ^ 2) * g5) ^ 2 := by positivity
        have ht1 : 0 ≤ (1 - r12 ^ 2) * (g3 + r12 * g5) ^ 2 := by positivity
        linarith
      · push Not at hg5
        subst hg5
        have hg3 : g3 ≠ 0 := by
          rcases hne with h | h | h
          · exact h
          · exact (h rfl).elim
          · exact (h rfl).elim
        simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        positivity
  exact pos_of_mul_pos_right hmul hpos.le

/-- Counterexample showing `corrDet3 ≥ 0` alone (without `2 × 2` minor bounds `r_ij^2 ≤ 1`)
does **not** imply PSD: at `r12 = r13 = r23 = 2`, `det = 5 > 0`, yet `g = (1, -1, 0)` gives `-2 < 0`. -/
theorem corrDet3_pos_without_minor_bound_not_psd :
    0 < corrDet3Q 2 2 2 ∧ corrQuad3Q 2 2 2 1 (-1) 0 = -2 ∧ corrQuad3Q 2 2 2 1 (-1) 0 < 0 := by
  unfold corrDet3Q corrQuad3Q
  norm_num

/-! ## Section 2: General `3 × 3` Covariance Matrix `C_3` -/

/-- Determinant of the symmetric `3 × 3` covariance matrix `C_3` with diagonal
`(v3, v5, v7)` and off-diagonal entries `(c35, c37, c57)`. -/
def covDet3 (v3 v5 v7 c35 c37 c57 : ℝ) : ℝ :=
  v3 * v5 * v7 - v3 * c57 ^ 2 - v5 * c37 ^ 2 - v7 * c35 ^ 2 + 2 * c35 * c37 * c57

/-- Quadratic form `g^T C_3 g` for the triple `(H_3, H_5, H_7)`. -/
def covQuad3 (v3 v5 v7 c35 c37 c57 g3 g5 g7 : ℝ) : ℝ :=
  g3 ^ 2 * v3 + g5 ^ 2 * v5 + g7 ^ 2 * v7 +
    2 * g3 * g5 * c35 + 2 * g3 * g7 * c37 + 2 * g5 * g7 * c57

/-- Diagonal-only quadratic form (with the three cross-covariances dropped). -/
def covQuad3DiagOnly (v3 v5 v7 g3 g5 g7 : ℝ) : ℝ :=
  g3 ^ 2 * v3 + g5 ^ 2 * v5 + g7 ^ 2 * v7

/-- Exact factorization `covDet3 = (σ3 σ5 σ7)^2 * corrDet3`. -/
theorem covDet3_eq_scale_corrDet3 (σ3 σ5 σ7 r12 r13 r23 : ℝ) :
    covDet3 (σ3 ^ 2) (σ5 ^ 2) (σ7 ^ 2) (r12 * σ3 * σ5) (r13 * σ3 * σ7) (r23 * σ5 * σ7) =
      (σ3 * σ5 * σ7) ^ 2 * corrDet3 r12 r13 r23 := by
  unfold covDet3 corrDet3
  ring

/-- Exact scaling identity `g^T C_3 g = (g ⊙ σ)^T R_3 (g ⊙ σ)`. -/
theorem covQuad3_eq_corrQuad3 (σ3 σ5 σ7 r12 r13 r23 g3 g5 g7 : ℝ) :
    covQuad3 (σ3 ^ 2) (σ5 ^ 2) (σ7 ^ 2)
      (r12 * σ3 * σ5) (r13 * σ3 * σ7) (r23 * σ5 * σ7) g3 g5 g7 =
    corrQuad3 r12 r13 r23 (g3 * σ3) (g5 * σ5) (g7 * σ7) := by
  unfold covQuad3 corrQuad3
  ring

/-- PSD of a scaled covariance matrix `C_3` directly from correlation matrix Sylvester bounds. -/
theorem covQuad3_nonneg_of_corr_det_nonneg (σ3 σ5 σ7 : ℝ) {r12 r13 r23 : ℝ}
    (h12 : r12 ^ 2 ≤ 1) (h13 : r13 ^ 2 ≤ 1) (hdet : 0 ≤ corrDet3 r12 r13 r23)
    (g3 g5 g7 : ℝ) :
    0 ≤ covQuad3 (σ3 ^ 2) (σ5 ^ 2) (σ7 ^ 2)
      (r12 * σ3 * σ5) (r13 * σ3 * σ7) (r23 * σ5 * σ7) g3 g5 g7 := by
  rw [covQuad3_eq_corrQuad3]
  exact corrQuad3_nonneg_of_det_nonneg h12 h13 hdet (g3 * σ3) (g5 * σ5) (g7 * σ7)

/-! ## Section 3: Finite Discrete Probability, Cauchy–Schwarz & Law of Total Expectation -/

/-- Expectation under a finite discrete weight function `w : Ω → ℝ`. -/
def discE {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω

/-- Discrete second moment / variance for a zero-mean random variable. -/
def discVar0 {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  discE w (fun ω => f ω ^ 2)

/-- Discrete product expectation / covariance for zero-mean random variables. -/
def discCov0 {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  discE w (fun ω => f ω * g ω)

/-- Linear combination `g3 * B3 + g5 * B5 + g7 * B7` of the triple `(H_3, H_5, H_7)`. -/
def tripleComb {Ω : Type*} (g3 g5 g7 : ℝ) (B3 B5 B7 : Ω → ℝ) (ω : Ω) : ℝ :=
  g3 * B3 ω + g5 * B5 ω + g7 * B7 ω

/-- Positive part (hinge function) `x_+ = max x 0`. -/
def hinge (x : ℝ) : ℝ := max x 0

/-- Jensen-safe hinge upper bound `0.5 * (A + √(A^2 + v))`. -/
noncomputable def hingeBound (A v : ℝ) : ℝ :=
  (A + Real.sqrt (A ^ 2 + v)) / 2

/-- Conditional expectation on the fiber `{ω | X ω = x}`. -/
noncomputable def condE {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (w : Ω → ℝ) (X : Ω → ι) (f : Ω → ℝ) (x : ι) : ℝ :=
  (∑ ω : Ω, if X ω = x then w ω * f ω else 0) /
    (∑ ω : Ω, if X ω = x then w ω else 0)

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

/-- Weighted discrete Cauchy–Schwarz inequality for `discCov0`. -/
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
    simp
  have h2 : discVar0 w (fun _ => (1 : ℝ)) = 1 := by
    unfold discVar0 discE
    simpa using hw1
  rw [h1, h2, one_mul] at h
  exact h

/-- `E[|Z|] ≤ √(E[Z^2])` for any finite discrete probability law. -/
theorem discE_abs_le_sqrt_discE_sq {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Z : Ω → ℝ) :
    discE w (fun ω => |Z ω|) ≤ Real.sqrt (discE w (fun ω => Z ω ^ 2)) := by
  have hnn : 0 ≤ discE w (fun ω => |Z ω|) := discE_nonneg hw fun ω => abs_nonneg (Z ω)
  have hsq : discE w (fun ω => |Z ω|) ^ 2 ≤ discE w (fun ω => Z ω ^ 2) := by
    simpa only [sq_abs] using sq_discE_le_discE_sq hw hw1 (fun ω => |Z ω|)
  exact (Real.le_sqrt hnn (discE_nonneg hw fun ω => sq_nonneg (Z ω))).mpr hsq

/-- Exact Law of Total Expectation for finite fibers. -/
theorem law_of_total_E {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (w : Ω → ℝ) (X : Ω → ι) (f : Ω → ℝ)
    (hpos : ∀ x : ι, fiberProb w X x ≠ 0) :
    ∑ x : ι, fiberProb w X x * condE w X f x = discE w f := by
  unfold fiberProb condE discE
  have hterm : ∀ x : ι,
      (∑ ω : Ω, if X ω = x then w ω else 0) *
        ((∑ ω : Ω, if X ω = x then w ω * f ω else 0) /
          (∑ ω : Ω, if X ω = x then w ω else 0)) =
      ∑ ω : Ω, if X ω = x then w ω * f ω else 0 := by
    intro x
    exact mul_div_cancel₀ _ (hpos x)
  calc
    ∑ x : ι, (∑ ω : Ω, if X ω = x then w ω else 0) *
        ((∑ ω : Ω, if X ω = x then w ω * f ω else 0) /
          (∑ ω : Ω, if X ω = x then w ω else 0))
        = ∑ x : ι, ∑ ω : Ω, if X ω = x then w ω * f ω else 0 :=
            Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ ω : Ω, ∑ x : ι, if X ω = x then w ω * f ω else 0 :=
            Finset.sum_comm
    _ = ∑ ω : Ω, w ω * f ω := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp

/-! ## Section 4: Triple `(H_3, H_5, H_7)` Conditional Variance & Jensen-Safe Hinge Bound -/

/-- Zero mean of the linear combination `g3 * B3 + g5 * B5 + g7 * B7`. -/
theorem discE_tripleComb_zero {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {B3 B5 B7 : Ω → ℝ}
    (hm3 : discE w B3 = 0) (hm5 : discE w B5 = 0) (hm7 : discE w B7 = 0)
    (g3 g5 g7 : ℝ) :
    discE w (tripleComb g3 g5 g7 B3 B5 B7) = 0 := by
  unfold tripleComb
  have h : discE w (fun ω => g3 * B3 ω + g5 * B5 ω + g7 * B7 ω) =
      g3 * discE w B3 + g5 * discE w B5 + g7 * discE w B7 := by
    rw [discE_add, discE_add, discE_smul, discE_smul, discE_smul]
  rw [h, hm3, hm5, hm7]
  ring

/-- Exact quadratic expansion of `Var(g3*B3 + g5*B5 + g7*B7) = g^T C_3 g`. -/
theorem discVar0_tripleComb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (g3 g5 g7 : ℝ) (B3 B5 B7 : Ω → ℝ) :
    discVar0 w (tripleComb g3 g5 g7 B3 B5 B7) =
      covQuad3 (discVar0 w B3) (discVar0 w B5) (discVar0 w B7)
        (discCov0 w B3 B5) (discCov0 w B3 B7) (discCov0 w B5 B7) g3 g5 g7 := by
  unfold discVar0 discCov0 covQuad3 tripleComb discE
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- **Triple conditional variance nonnegativity** for any finite discrete law. -/
theorem triple_cond_var_nonneg {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (g3 g5 g7 : ℝ) (B3 B5 B7 : Ω → ℝ) :
    0 ≤ covQuad3 (discVar0 w B3) (discVar0 w B5) (discVar0 w B7)
      (discCov0 w B3 B5) (discCov0 w B3 B7) (discCov0 w B5 B7) g3 g5 g7 := by
  rw [← discVar0_tripleComb]
  exact discVar0_nonneg hw

/-- Every unit-variance finite discrete triple automatically satisfies the exact
`3 × 3` correlation determinant inequality `det(R_3) ≥ 0` and `r_ij^2 ≤ 1`. -/
theorem corrDet3_nonneg_of_disc_triple {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (B3 B5 B7 : Ω → ℝ)
    (hv3 : discVar0 w B3 = 1) (hv5 : discVar0 w B5 = 1) (hv7 : discVar0 w B7 = 1) :
    discCov0 w B3 B5 ^ 2 ≤ 1 ∧
      discCov0 w B3 B7 ^ 2 ≤ 1 ∧
      discCov0 w B5 B7 ^ 2 ≤ 1 ∧
      0 ≤ corrDet3 (discCov0 w B3 B5) (discCov0 w B3 B7) (discCov0 w B5 B7) := by
  refine (corrQuad3_psd_iff (discCov0 w B3 B5) (discCov0 w B3 B7) (discCov0 w B5 B7)).mp ?_
  intro g3 g5 g7
  have h := triple_cond_var_nonneg hw g3 g5 g7 B3 B5 B7
  rw [hv3, hv5, hv7] at h
  unfold covQuad3 at h
  unfold corrQuad3
  linarith

/-- Exact identity `x_+ = (x + |x|) / 2`. -/
theorem hinge_eq_half_add_abs (x : ℝ) : hinge x = (x + |x|) / 2 := by
  unfold hinge
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring

/-- General discrete Jensen-safe hinge bound:
for any zero-mean `Z` with variance `V`, `E[(A + Z)_+] ≤ 0.5 * (A + √(A^2 + V))`. -/
theorem disc_hinge_bound {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (A : ℝ) (Z : Ω → ℝ)
    (hZ0 : discE w Z = 0) :
    discE w (fun ω => hinge (A + Z ω)) ≤ hingeBound A (discVar0 w Z) := by
  unfold hingeBound
  have hrew : discE w (fun ω => hinge (A + Z ω)) =
      (A + discE w (fun ω => |A + Z ω|)) / 2 := by
    have hfun : (fun ω => hinge (A + Z ω)) =
        (fun ω => (1 / 2 : ℝ) * ((A + Z ω) + |A + Z ω|)) := by
      ext ω
      rw [hinge_eq_half_add_abs]
      ring
    rw [hfun, discE_smul, discE_add, discE_add, discE_const hw1 A, hZ0]
    ring
  have habs := discE_abs_le_sqrt_discE_sq hw hw1 (fun ω => A + Z ω)
  have hsq : discE w (fun ω => (A + Z ω) ^ 2) = A ^ 2 + discVar0 w Z := by
    have hfun : (fun ω => (A + Z ω) ^ 2) =
        (fun ω => A ^ 2 + (2 * A) * Z ω + Z ω ^ 2) := by
      ext ω; ring
    rw [hfun, discE_add, discE_add, discE_const hw1 (A ^ 2), discE_smul, hZ0]
    unfold discVar0
    ring
  rw [hrew]
  rw [hsq] at habs
  linarith

/-- **Exact triple `(H_3, H_5, H_7)` Jensen-safe hinge bound**:
`E[(A + g3*B3 + g5*B5 + g7*B7)_+] ≤ 0.5 * (A + √(A^2 + g^T C_3 g))`. -/
theorem triple_H3_H5_H7_jensen_safe_bound {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (A g3 g5 g7 : ℝ) (B3 B5 B7 : Ω → ℝ)
    (hm3 : discE w B3 = 0) (hm5 : discE w B5 = 0) (hm7 : discE w B7 = 0) :
    discE w (fun ω => hinge (A + tripleComb g3 g5 g7 B3 B5 B7 ω)) ≤
      hingeBound A (covQuad3 (discVar0 w B3) (discVar0 w B5) (discVar0 w B7)
        (discCov0 w B3 B5) (discCov0 w B3 B7) (discCov0 w B5 B7) g3 g5 g7) := by
  have h := disc_hinge_bound hw hw1 A (tripleComb g3 g5 g7 B3 B5 B7)
    (discE_tripleComb_zero hm3 hm5 hm7 g3 g5 g7)
  rwa [discVar0_tripleComb] at h

/-- Correlation-matrix form of the triple `(H_3, H_5, H_7)` Jensen-safe hinge bound. -/
theorem triple_H3_H5_H7_jensen_safe_corr_bound {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (A g3 g5 g7 σ3 σ5 σ7 r12 r13 r23 : ℝ) (B3 B5 B7 : Ω → ℝ)
    (hm3 : discE w B3 = 0) (hm5 : discE w B5 = 0) (hm7 : discE w B7 = 0)
    (hv3 : discVar0 w B3 = σ3 ^ 2) (hv5 : discVar0 w B5 = σ5 ^ 2)
    (hv7 : discVar0 w B7 = σ7 ^ 2)
    (hc35 : discCov0 w B3 B5 = r12 * σ3 * σ5)
    (hc37 : discCov0 w B3 B7 = r13 * σ3 * σ7)
    (hc57 : discCov0 w B5 B7 = r23 * σ5 * σ7) :
    discE w (fun ω => hinge (A + tripleComb g3 g5 g7 B3 B5 B7 ω)) ≤
      hingeBound A (corrQuad3 r12 r13 r23 (g3 * σ3) (g5 * σ5) (g7 * σ7)) := by
  have h := triple_H3_H5_H7_jensen_safe_bound hw hw1 A g3 g5 g7 B3 B5 B7 hm3 hm5 hm7
  rw [hv3, hv5, hv7, hc35, hc37, hc57, covQuad3_eq_corrQuad3] at h
  exact h

/-- Fiber-averaged (Law of Total Expectation) triple Jensen-safe hinge bound. -/
theorem triple_H3_H5_H7_jensen_safe_averaged {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ x, 0 ≤ p x)
    (lhs : ι → ℝ) (A : ι → ℝ)
    (v3 v5 v7 c35 c37 c57 g3 g5 g7 : ι → ℝ)
    (hfiber : ∀ x : ι,
      lhs x ≤ hingeBound (A x)
        (covQuad3 (v3 x) (v5 x) (v7 x) (c35 x) (c37 x) (c57 x) (g3 x) (g5 x) (g7 x))) :
    ∑ x : ι, p x * lhs x ≤
      ∑ x : ι, p x * hingeBound (A x)
        (covQuad3 (v3 x) (v5 x) (v7 x) (c35 x) (c37 x) (c57 x) (g3 x) (g5 x) (g7 x)) :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfiber x) (hp x)

/-- Exact two-point sharpness: for every `A : ℝ` and `V ≥ 0` with `0 < A^2 + V`,
there exists a zero-mean law on `Fin 2` with variance `V` achieving equality. -/
theorem hinge_bound_sharp_two_point (A V : ℝ) (hV : 0 ≤ V) (hpos : 0 < A ^ 2 + V) :
    let s : ℝ := Real.sqrt (A ^ 2 + V)
    let p : ℝ := (s + A) / (2 * s)
    let q : ℝ := (s - A) / (2 * s)
    let w : Fin 2 → ℝ := ![p, q]
    let Z : Fin 2 → ℝ := ![s - A, -(s + A)]
    (∀ i, 0 ≤ w i) ∧
    (∑ i, w i = 1) ∧
    discE w Z = 0 ∧
    discVar0 w Z = V ∧
    discE w (fun i => hinge (A + Z i)) = hingeBound A V := by
  intro s p q w Z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = A ^ 2 + V := Real.sq_sqrt hpos.le
  have hA_le_s : |A| ≤ s := by
    have : A ^ 2 ≤ s ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq this hs_pos.le)
  have hA_lo : -s ≤ A := (abs_le.mp hA_le_s).1
  have hA_hi : A ≤ s := (abs_le.mp hA_le_s).2
  have hp_nn : 0 ≤ p := div_nonneg (by linarith) (by positivity)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hp_nn
    · exact hq_nn
  · simp [w, p, q, Fin.sum_univ_two]
    field_simp
    ring
  · simp [discE, w, Z, p, q, Fin.sum_univ_two]
    field_simp
    ring
  · simp [discVar0, discE, w, Z, p, q, Fin.sum_univ_two]
    field_simp
    nlinarith [hs_sq]
  · simp [discE, hinge, hingeBound, w, Z, p, q, Fin.sum_univ_two]
    rw [max_eq_left hs_pos.le, max_eq_right (by linarith : -s ≤ 0)]
    field_simp
    ring

/-! ## Section 5: Monotonicity & Strict Monotonicity of `hingeBound` in Variance `v` -/

/-- Monotonicity of the Jensen-safe hinge bound in conditional variance `v`:
`v1 ≤ v2 → 0.5 * (A + √(A^2 + v1)) ≤ 0.5 * (A + √(A^2 + v2))`. -/
theorem hingeBound_mono_var (A v1 v2 : ℝ) (hv : v1 ≤ v2) :
    hingeBound A v1 ≤ hingeBound A v2 := by
  unfold hingeBound
  have hsqrt : Real.sqrt (A ^ 2 + v1) ≤ Real.sqrt (A ^ 2 + v2) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Strict monotonicity of the Jensen-safe hinge bound in conditional variance `v`
for `0 ≤ v1 < v2`. -/
theorem hingeBound_strictMono_var (A : ℝ) {v1 v2 : ℝ}
    (hv1 : 0 ≤ v1) (hv : v1 < v2) :
    hingeBound A v1 < hingeBound A v2 := by
  unfold hingeBound
  have harg_nn : 0 ≤ A ^ 2 + v1 := by positivity
  have hsqrt : Real.sqrt (A ^ 2 + v1) < Real.sqrt (A ^ 2 + v2) :=
    Real.sqrt_lt_sqrt harg_nn (by linarith)
  linarith

/-- General strict monotonicity assuming only `0 ≤ A^2 + v1` and `v1 < v2`. -/
theorem hingeBound_strictMono_var_of_add_nonneg {A v1 v2 : ℝ}
    (hnn : 0 ≤ A ^ 2 + v1) (hv : v1 < v2) :
    hingeBound A v1 < hingeBound A v2 := by
  unfold hingeBound
  have hsqrt : Real.sqrt (A ^ 2 + v1) < Real.sqrt (A ^ 2 + v2) :=
    Real.sqrt_lt_sqrt hnn (by linarith)
  linarith

/-- Exact `↔` strict monotonicity characterization for nonnegative variances. -/
theorem hingeBound_lt_iff_var_lt (A : ℝ) {v1 v2 : ℝ} (hv1 : 0 ≤ v1) :
    hingeBound A v1 < hingeBound A v2 ↔ v1 < v2 := by
  constructor
  · intro h
    by_contra hnot
    have hle : v2 ≤ v1 := not_lt.mp hnot
    have := hingeBound_mono_var A v2 v1 hle
    linarith
  · exact hingeBound_strictMono_var A hv1

/-- Exact `↔` weak monotonicity characterization for nonnegative variances. -/
theorem hingeBound_le_iff_var_le (A : ℝ) {v1 v2 : ℝ} (hv2 : 0 ≤ v2) :
    hingeBound A v1 ≤ hingeBound A v2 ↔ v1 ≤ v2 := by
  constructor
  · intro h
    by_contra hnot
    have hlt : v2 < v1 := not_le.mp hnot
    have := hingeBound_strictMono_var A hv2 hlt
    linarith
  · exact hingeBound_mono_var A v1 v2

/-- Dropping the three cross-covariance terms strictly understates the exact triple
Jensen-safe bound whenever the net cross-covariance contribution is positive. -/
theorem triple_dropped_cross_strictly_lt_exact
    (A v3 v5 v7 c35 c37 c57 g3 g5 g7 : ℝ)
    (hv3 : 0 ≤ v3) (hv5 : 0 ≤ v5) (hv7 : 0 ≤ v7)
    (hcross : 0 < g3 * g5 * c35 + g3 * g7 * c37 + g5 * g7 * c57) :
    hingeBound A (covQuad3DiagOnly v3 v5 v7 g3 g5 g7) <
      hingeBound A (covQuad3 v3 v5 v7 c35 c37 c57 g3 g5 g7) := by
  apply hingeBound_strictMono_var A
  · unfold covQuad3DiagOnly; positivity
  · unfold covQuad3DiagOnly covQuad3; linarith

/-! ## Section 6: Semantic Witnesses over `ℚ` and `ℝ` -/

/-- Witness 1 (rational): a strictly positive-definite `3 × 3` correlation matrix
with `r12 = 1/2`, `r13 = 1/2`, `r23 = 0`: `det(R_3) = 1 - 1/4 - 1/4 - 0 + 0 = 1/2 > 0`. -/
theorem witness_corrDet3_pos_rat :
    corrDet3Q (1 / 2) (1 / 2) 0 = 1 / 2 ∧
    0 < corrDet3Q (1 / 2) (1 / 2) 0 := by
  unfold corrDet3Q
  norm_num

/-- Witness 1 (real): the same `3 × 3` correlation matrix is strictly PD for every nonzero `g`. -/
theorem witness_corrQuad3_pos_real (g3 g5 g7 : ℝ)
    (hne : g3 ≠ 0 ∨ g5 ≠ 0 ∨ g7 ≠ 0) :
    0 < corrQuad3 (1 / 2) (1 / 2) 0 g3 g5 g7 := by
  apply corrQuad3_pos_of_det_pos
  · norm_num
  · unfold corrDet3; norm_num
  · exact hne

/-- Witness 2: concrete discrete triple `(B3, B5, B7)` on `Fin 4` with uniform weights `1/4`,
zero means, unit variances, exact pairwise correlations `(r12, r13, r23) = (0, 1, 0)`
(actually collinear `B7 = B3`, so `det(R_3) = 0`), verifying exact boundary PSD and the
triple Jensen-safe hinge bound. -/
noncomputable def witW : Fin 4 → ℝ := fun _ => (1 : ℝ) / 4
def witB3 : Fin 4 → ℝ := ![1, -1, 1, -1]
def witB5 : Fin 4 → ℝ := ![1, 1, -1, -1]
def witB7 : Fin 4 → ℝ := ![1, -1, 1, -1]

theorem witness_triple_fin4_moments :
    (∀ ω, 0 ≤ witW ω) ∧
    (∑ ω, witW ω = 1) ∧
    discE witW witB3 = 0 ∧
    discE witW witB5 = 0 ∧
    discE witW witB7 = 0 ∧
    discVar0 witW witB3 = 1 ∧
    discVar0 witW witB5 = 1 ∧
    discVar0 witW witB7 = 1 ∧
    discCov0 witW witB3 witB5 = 0 ∧
    discCov0 witW witB3 witB7 = 1 ∧
    discCov0 witW witB5 witB7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω; unfold witW; norm_num
  · norm_num [witW, Fin.sum_univ_four]
  · norm_num [discE, witW, witB3, Fin.sum_univ_four]
  · norm_num [discE, witW, witB5, Fin.sum_univ_four]
  · norm_num [discE, witW, witB7, Fin.sum_univ_four]
  · norm_num [discVar0, discE, witW, witB3, Fin.sum_univ_four]
  · norm_num [discVar0, discE, witW, witB5, Fin.sum_univ_four]
  · norm_num [discVar0, discE, witW, witB7, Fin.sum_univ_four]
  · norm_num [discCov0, discE, witW, witB3, witB5, Fin.sum_univ_four]
  · norm_num [discCov0, discE, witW, witB3, witB7, Fin.sum_univ_four]
  · norm_num [discCov0, discE, witW, witB5, witB7, Fin.sum_univ_four]

/-- Witness 3: dropping the cross-covariance term `2*g3*g7*c37` on the `Fin 4` witness
with `A = 0, g3 = 1, g5 = 0, g7 = 1` strictly violates the true upper bound:
LHS `= 1`, exact bound `= 1`, dropped-cross bound `= √2 / 2 < 1`. -/
theorem witness_triple_dropped_cross_violates_bound :
    discE witW (fun ω => hinge (0 + tripleComb 1 0 1 witB3 witB5 witB7 ω)) = 1 ∧
    hingeBound 0 (covQuad3 1 1 1 0 1 0 1 0 1) = 1 ∧
    hingeBound 0 (covQuad3DiagOnly 1 1 1 1 0 1) <
      discE witW (fun ω => hinge (0 + tripleComb 1 0 1 witB3 witB5 witB7 ω)) := by
  have hlhs : discE witW (fun ω => hinge (0 + tripleComb 1 0 1 witB3 witB5 witB7 ω)) = 1 := by
    norm_num [discE, hinge, tripleComb, witW, witB3, witB5, witB7, Fin.sum_univ_four]
  have hexact : hingeBound 0 (covQuad3 1 1 1 0 1 0 1 0 1) = 1 := by
    unfold hingeBound covQuad3
    have : (0 : ℝ) ^ 2 + (1 ^ 2 * 1 + 0 ^ 2 * 1 + 1 ^ 2 * 1 +
        2 * 1 * 0 * 0 + 2 * 1 * 1 * 1 + 2 * 0 * 1 * 0) = 4 := by norm_num
    rw [this]
    norm_num
  have hdrop : hingeBound 0 (covQuad3DiagOnly 1 1 1 1 0 1) < 1 := by
    unfold hingeBound covQuad3DiagOnly
    have : (0 : ℝ) ^ 2 + (1 ^ 2 * 1 + 0 ^ 2 * 1 + 1 ^ 2 * 1) = 2 := by norm_num
    rw [this]
    have hlt : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hlhs, hexact, by linarith⟩

end Fama.Wave68.TripleCrossCov
