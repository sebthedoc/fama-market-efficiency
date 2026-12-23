import Mathlib

set_option autoImplicit false

/-!
# G25 / F13 Affine Density Identity and Nonlinear Bayesian Ceiling

Formalization of Deliverable (4) of Wave 30 Lean 4, based on
`wave29-jf-g23-g28/g25_f13_affine_char.md` (G25 / F13) and the universal Bayesian
profit ceiling referenced in `ASTRA_V13_REFEREE_REPORT.md` (§2 F13) and
`wave28-f15-jf-fixes/f12_patch.md`.

Contents:
1. **Finite weighted-sum core**: linearity, nonnegativity, zero-variance
   support lemma, and weighted Cauchy-Schwarz inequality.
2. **G25 / F13 weak density identity (algebraic core)**:
   - Affine pricing orthogonality & exact complex Fourier identity
     `i * c * σ_z^2 * ξ * E[exp(iξX)] = E[(v - d - cX) * exp(iξX)]` (G25 Eq. 1.2),
   - First-moment weak density identity `E[(v - d - cX) * X] = c * σ_z^2`
     (G25 Eq. 1.3 tested at `ψ(x) = x`),
   - Slope-zero reduction (`c = 0 → d = E[v]` and orthogonality),
   - Gaussian-convolution converse cancellation (G25 Theorem 2.1),
   - Covariance sign positivity (`Cov(v, X) > 0 → c > 0`),
   - Exact F13 affine equilibrium parameters (G25 Theorem 3.2: `K ≥ 1` and `K = 2`).
3. **Nonlinear Bayesian ceiling `E[(v - P) * X] ≤ S / 2`**:
   - Noise-flow transfer identity `E[(v - P) * X] = E[P * Z] = E[(P - v/2) * Z]`,
   - Exact Pythagorean identity `E[(P - v/2)^2] = σ_v^2 / 4`,
   - Exact deficit identity (completion of the square) and tight upper bound
     `E[(v - P) * X] ≤ S / 2` and `|E[(v - P) * X]| ≤ S / 2` where `S = σ_v * σ_z`,
   - Necessary and sufficient equality characterization `P = v/2 + (σ_v/(2σ_z)) * Z`,
   - Normalized G24 projection-deficit identity `E[(P - (v + Z)/2)^2] = 1/2 - E[P * Z]`,
   - Equilibrium bound `c * σ_z^2 ≤ S / 2` with equality iff `K = 1` and strict
     inequality for F13 duopoly (`K = 2`).
4. **Concrete semantic witnesses**:
   - Sharpness witness attaining `E[(v - P) * X] = S / 2` (exact Bayesian pricing),
   - Affine pricing benchmark witness verifying G25 first-moment identity & ceiling,
   - Non-affine strictly suboptimal witness (`E[(v - P) * X] = 0 < S / 2`),
   - Negative / failure witness dropping `E[(v - P) * Y] = 0` (`E[(v - P) * X] = 1 > S / 2`).

Fidelity note: G25's analytic theorems use `L^1`/`L^2`/`W^{1,1}` measures, Plancherel's
theorem, and Schwartz test functions on `ℝ`. Here we formalize the exact algebraic
cores over arbitrary finite probability spaces (`Fintype Ω`, nonnegative weights summing
to 1) and verify the Gaussian score/characteristic identities explicitly as hypotheses.
No `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, or `native_decide`
are used.
-/

open scoped BigOperators

namespace G25AffineDensity

/-! ## Section 1: Finite Weighted-Sum Core -/

/-- Weighted expectation operator over a finite sample space. -/
def wsum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, w ω * f ω

/-- Weighted expectation of a constant function is the constant times total weight. -/
theorem wsum_const {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (a : ℝ) :
    wsum w (fun _ => a) = (∑ ω : Ω, w ω) * a := by
  simp [wsum, Finset.sum_mul]

/-- Weighted expectation of zero is zero. -/
theorem wsum_zero {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) :
    wsum w (fun _ => (0 : ℝ)) = 0 := by
  simp [wsum]

/-- Additivity of weighted expectation. -/
theorem wsum_add {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    wsum w (fun ω => f ω + g ω) = wsum w f + wsum w g := by
  simp [wsum, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of weighted expectation. -/
theorem wsum_sub {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    wsum w (fun ω => f ω - g ω) = wsum w f - wsum w g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

/-- Scalar multiplication pulls out of weighted expectation. -/
theorem wsum_const_mul {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) (a : ℝ) :
    wsum w (fun ω => a * f ω) = a * wsum w f := by
  simp only [wsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

/-- Right scalar multiplication pulls out of weighted expectation. -/
theorem wsum_mul_const {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) (a : ℝ) :
    wsum w (fun ω => f ω * a) = wsum w f * a := by
  simp only [wsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

/-- Weighted expectation of a nonnegative function under nonnegative weights is nonnegative. -/
theorem wsum_nonneg {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ wsum w f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (hf ω)

/-- Weighted second moment is nonnegative under nonnegative weights. -/
theorem wsum_sq_nonneg {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) :
    0 ≤ wsum w (fun ω => (f ω) ^ 2) :=
  wsum_nonneg w _ hw fun ω => sq_nonneg (f ω)

/-- A weighted second moment vanishes iff `f` vanishes on every strictly positive-weight state. -/
theorem wsum_sq_eq_zero_iff {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) :
    wsum w (fun ω => (f ω) ^ 2) = 0 ↔ ∀ ω, 0 < w ω → f ω = 0 := by
  constructor
  · intro h ω hω
    have hterm :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => mul_nonneg (hw ω') (sq_nonneg (f ω')))).mp
        h ω (Finset.mem_univ ω)
    have hsq : (f ω) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hω)
    exact eq_zero_of_pow_eq_zero hsq
  · intro h
    refine Finset.sum_eq_zero fun ω _ => ?_
    rcases eq_or_lt_of_le (hw ω) with h0 | hpos
    · simp [← h0]
    · simp [h ω hpos]

/-- Weighted Cauchy-Schwarz inequality. -/
theorem wsum_cauchy_schwarz {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) :
    (wsum w (fun ω => f ω * g ω)) ^ 2 ≤
      wsum w (fun ω => (f ω) ^ 2) * wsum w (fun ω => (g ω) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun ω => Real.sqrt (w ω) * f ω)
    (g := fun ω => Real.sqrt (w ω) * g ω)
  have hlhs :
      ∑ ω : Ω, Real.sqrt (w ω) * f ω * (Real.sqrt (w ω) * g ω) =
        wsum w (fun ω => f ω * g ω) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hs : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω := Real.mul_self_sqrt (hw ω)
    calc
      Real.sqrt (w ω) * f ω * (Real.sqrt (w ω) * g ω)
          = (Real.sqrt (w ω) * Real.sqrt (w ω)) * (f ω * g ω) := by ring
      _ = w ω * (f ω * g ω) := by rw [hs]
  have hrhs1 : ∑ ω : Ω, (Real.sqrt (w ω) * f ω) ^ 2 = wsum w (fun ω => (f ω) ^ 2) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  have hrhs2 : ∑ ω : Ω, (Real.sqrt (w ω) * g ω) ^ 2 = wsum w (fun ω => (g ω) ^ 2) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  simpa [hlhs, hrhs1, hrhs2] using h

/-! ## Section 2: G25 / F13 Weak Density Identity (Algebraic Core) -/

/-- Affine pricing orthogonality against any test function `g`:
if `E[(v - (d + c * (X + Z))) * g] = 0`, then `E[(v - d - c * X) * g] = c * E[Z * g]`. -/
theorem affine_pricing_orthogonality {Ω : Type*} [Fintype Ω]
    (w v X Z g : Ω → ℝ) (d c : ℝ)
    (horth : wsum w (fun ω => (v ω - (d + c * (X ω + Z ω))) * g ω) = 0) :
    wsum w (fun ω => (v ω - d - c * X ω) * g ω) =
      c * wsum w (fun ω => Z ω * g ω) := by
  have hsplit :
      wsum w (fun ω => (v ω - (d + c * (X ω + Z ω))) * g ω) =
        wsum w (fun ω => (v ω - d - c * X ω) * g ω) -
          c * wsum w (fun ω => Z ω * g ω) := by
    rw [← wsum_const_mul, ← wsum_sub]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  linarith

/-- Finite product-space analogue of G25 Eq. (1.2), the exact Fourier identity:
given `E[(v - d - c*(X + Z)) * exp(iξ(X + Z))] = 0` under product law `w × p`,
`E[exp(iξZ)] ≠ 0`, and the Gaussian characteristic derivative relation
`E[Z * exp(iξZ)] = i * σ_z^2 * ξ * E[exp(iξZ)]`, we obtain
`i * c * σ_z^2 * ξ * E[exp(iξX)] = E[(v - d - cX) * exp(iξX)]`. -/
theorem g25_fourier_identity_complex {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (w : Ω₁ → ℝ) (p : Ω₂ → ℝ) (v X : Ω₁ → ℝ) (Z : Ω₂ → ℝ)
    (d c σz ξ : ℝ)
    (haff :
      ∑ ω : Ω₁, ∑ ζ : Ω₂,
        ((w ω * p ζ : ℝ) : ℂ) *
          (((v ω - d - c * (X ω + Z ζ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ξ * ((X ω + Z ζ : ℝ) : ℂ))) = 0)
    (hchar_ne :
      ∑ ζ : Ω₂, ((p ζ : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (Z ζ : ℂ)) ≠ 0)
    (hstein :
      ∑ ζ : Ω₂, ((p ζ : ℝ) : ℂ) * ((Z ζ : ℂ) * Complex.exp (Complex.I * ξ * (Z ζ : ℂ))) =
        (Complex.I * (σz ^ 2 : ℝ) * ξ) *
          ∑ ζ : Ω₂, ((p ζ : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (Z ζ : ℂ))) :
    (Complex.I * c * (σz ^ 2 : ℝ) * ξ) *
        ∑ ω : Ω₁, ((w ω : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (X ω : ℂ)) =
      ∑ ω : Ω₁, ((w ω : ℝ) : ℂ) *
        (((v ω - d - c * X ω : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (X ω : ℂ))) := by
  set φZ : ℂ := ∑ ζ : Ω₂, ((p ζ : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (Z ζ : ℂ))
  set φX : ℂ := ∑ ω : Ω₁, ((w ω : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (X ω : ℂ))
  set A : ℂ := ∑ ω : Ω₁, ((w ω : ℝ) : ℂ) *
    (((v ω - d - c * X ω : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (X ω : ℂ)))
  set B : ℂ := ∑ ζ : Ω₂, ((p ζ : ℝ) : ℂ) * ((Z ζ : ℂ) * Complex.exp (Complex.I * ξ * (Z ζ : ℂ)))
  have hfactor :
      (∑ ω : Ω₁, ∑ ζ : Ω₂,
        ((w ω * p ζ : ℝ) : ℂ) *
          (((v ω - d - c * (X ω + Z ζ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ξ * ((X ω + Z ζ : ℝ) : ℂ)))) =
        A * φZ - (c : ℂ) * φX * B := by
    have h1 : ∀ ω : Ω₁,
        (∑ ζ : Ω₂,
          ((w ω * p ζ : ℝ) : ℂ) *
            (((v ω - d - c * (X ω + Z ζ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ξ * ((X ω + Z ζ : ℝ) : ℂ)))) =
          ((w ω : ℝ) : ℂ) *
            (((v ω - d - c * X ω : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (X ω : ℂ))) * φZ -
          (c : ℂ) * (((w ω : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * (X ω : ℂ))) * B := by
      intro ω
      have hexp : ∀ ζ : Ω₂,
          Complex.exp (Complex.I * ξ * ((X ω + Z ζ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ξ * (X ω : ℂ)) *
              Complex.exp (Complex.I * ξ * (Z ζ : ℂ)) := by
        intro ζ
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [φZ, B, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ζ _ => ?_
      rw [hexp ζ]
      push_cast
      ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, A, φX]
  have heq : A * φZ = (c : ℂ) * φX * B := sub_eq_zero.mp (hfactor ▸ haff)
  rw [hstein] at heq
  have heq' : (Complex.I * (c : ℂ) * (σz ^ 2 : ℝ) * ξ * φX) * φZ = A * φZ := by
    calc
      (Complex.I * (c : ℂ) * (σz ^ 2 : ℝ) * ξ * φX) * φZ
          = (c : ℂ) * φX * (Complex.I * (σz ^ 2 : ℝ) * ξ * φZ) := by ring
      _ = A * φZ := heq.symm
  exact mul_right_cancel₀ hchar_ne heq'

/-- G25 Eq. (1.3) tested at `ψ(x) = x` (first-moment weak density identity):
`E[(v - d - c * X) * X] = c * σ_z^2`. -/
theorem g25_weak_density_first_moment {Ω : Type*} [Fintype Ω]
    (w v X Z : Ω → ℝ) (d c σz : ℝ)
    (horth : wsum w (fun ω => (v ω - (d + c * (X ω + Z ω))) * (X ω + Z ω)) = 0)
    (hvZ : wsum w (fun ω => v ω * Z ω) = 0)
    (hXZ : wsum w (fun ω => X ω * Z ω) = 0)
    (hZ0 : wsum w Z = 0)
    (hZ2 : wsum w (fun ω => (Z ω) ^ 2) = σz ^ 2) :
    wsum w (fun ω => (v ω - d - c * X ω) * X ω) = c * σz ^ 2 := by
  have hsplit :
      wsum w (fun ω => (v ω - (d + c * (X ω + Z ω))) * (X ω + Z ω)) =
        wsum w (fun ω => (v ω - d - c * X ω) * X ω) +
          wsum w (fun ω => v ω * Z ω) -
          d * wsum w Z -
          2 * c * wsum w (fun ω => X ω * Z ω) -
          c * wsum w (fun ω => (Z ω) ^ 2) := by
    simp only [wsum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hvZ, hZ0, hXZ, hZ2] at hsplit
  linarith

/-- G25 Theorem 1.1(3) (case `c = 0`): mean pinning `d = E[v]`. -/
theorem g25_slope_zero_mean {Ω : Type*} [Fintype Ω]
    (w v : Ω → ℝ) (d : ℝ)
    (hprob : ∑ ω : Ω, w ω = 1)
    (horth : wsum w (fun ω => v ω - d) = 0) :
    d = wsum w v := by
  rw [wsum_sub, wsum_const, hprob, one_mul] at horth
  linarith

/-- G25 Theorem 1.1(3) (case `c = 0`): orthogonality `E[v * g] = d * E[g]`. -/
theorem g25_slope_zero_orthogonality {Ω : Type*} [Fintype Ω]
    (w v g : Ω → ℝ) (d : ℝ)
    (horth : wsum w (fun ω => (v ω - d) * g ω) = 0) :
    wsum w (fun ω => v ω * g ω) = d * wsum w g := by
  have hsplit :
      wsum w (fun ω => (v ω - d) * g ω) =
        wsum w (fun ω => v ω * g ω) - d * wsum w g := by
    rw [← wsum_const_mul, ← wsum_sub]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  linarith

/-- G25 Theorem 2.1 (Gaussian-convolution converse, exact cancellation core):
if `ψ` satisfies the Gaussian score identity `dψ(x) = ((y - x) / σ_z^2) * ψ(x)` and the
weak density ODE `E[(m - d - c * x) * ψ] = c * σ_z^2 * E[dψ]`, then the pricing residual
`E[(m - (d + c * y)) * ψ]` vanishes identically. -/
theorem g25_converse_cancellation {Ω : Type*} [Fintype Ω]
    (w m x ψ dψ : Ω → ℝ) (d c σz y : ℝ)
    (hσz : σz ≠ 0)
    (hscore : ∀ ω, dψ ω = ((y - x ω) / σz ^ 2) * ψ ω)
    (hode :
      wsum w (fun ω => (m ω - d - c * x ω) * ψ ω) = c * σz ^ 2 * wsum w dψ) :
    wsum w (fun ω => (m ω - (d + c * y)) * ψ ω) = 0 := by
  have hsplit :
      wsum w (fun ω => (m ω - (d + c * y)) * ψ ω) =
        wsum w (fun ω => (m ω - d - c * x ω) * ψ ω) -
          c * wsum w (fun ω => (y - x ω) * ψ ω) := by
    rw [← wsum_const_mul, ← wsum_sub]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have hcancel : c * σz ^ 2 * wsum w dψ = c * wsum w (fun ω => (y - x ω) * ψ ω) := by
    rw [← wsum_const_mul]
    have hcongr :
        wsum w (fun ω => c * σz ^ 2 * dψ ω) =
          wsum w (fun ω => c * ((y - x ω) * ψ ω)) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only
      rw [hscore ω]
      have hsq : σz ^ 2 ≠ 0 := pow_ne_zero 2 hσz
      field_simp [hsq]
    rw [hcongr, wsum_const_mul]
  linarith

/-- G25 Theorem 2.1 ratio form: when `E[ψ] > 0`, the conditional price `E[m * ψ] / E[ψ]`
equals `d + c * y`. -/
theorem g25_converse_price_eq_affine {Ω : Type*} [Fintype Ω]
    (w m x ψ dψ : Ω → ℝ) (d c σz y : ℝ)
    (hσz : σz ≠ 0)
    (hψ_pos : 0 < wsum w ψ)
    (hscore : ∀ ω, dψ ω = ((y - x ω) / σz ^ 2) * ψ ω)
    (hode :
      wsum w (fun ω => (m ω - d - c * x ω) * ψ ω) = c * σz ^ 2 * wsum w dψ) :
    wsum w (fun ω => m ω * ψ ω) / wsum w ψ = d + c * y := by
  have hcan := g25_converse_cancellation w m x ψ dψ d c σz y hσz hscore hode
  have hsplit :
      wsum w (fun ω => (m ω - (d + c * y)) * ψ ω) =
        wsum w (fun ω => m ω * ψ ω) - (d + c * y) * wsum w ψ := by
    rw [← wsum_const_mul, ← wsum_sub]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have hnum : wsum w (fun ω => m ω * ψ ω) = (d + c * y) * wsum w ψ := by linarith
  exact (div_eq_iff (ne_of_gt hψ_pos)).mpr hnum

/-- G25 Theorem 3.1(2a) covariance relation: when `E[X] = 0`, the first-moment weak
density identity rearranges to `E[v * X] = c * (E[X^2] + σ_z^2)`. -/
theorem g25_cov_slope_relation {Ω : Type*} [Fintype Ω]
    (w v X : Ω → ℝ) (d c σz : ℝ)
    (hX0 : wsum w X = 0)
    (hfirst : wsum w (fun ω => (v ω - d - c * X ω) * X ω) = c * σz ^ 2) :
    wsum w (fun ω => v ω * X ω) = c * (wsum w (fun ω => (X ω) ^ 2) + σz ^ 2) := by
  have hsplit :
      wsum w (fun ω => (v ω - d - c * X ω) * X ω) =
        wsum w (fun ω => v ω * X ω) - d * wsum w X - c * wsum w (fun ω => (X ω) ^ 2) := by
    simp only [wsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hX0] at hsplit
  linarith

/-- G25 Theorem 3.1(2a): positive comonotone covariance implies strictly positive slope `c > 0`. -/
theorem g25_slope_pos_of_cov_pos {Ω : Type*} [Fintype Ω]
    (w v X : Ω → ℝ) (d c σz : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hσz : 0 < σz)
    (hX0 : wsum w X = 0)
    (hcov : 0 < wsum w (fun ω => v ω * X ω))
    (hfirst : wsum w (fun ω => (v ω - d - c * X ω) * X ω) = c * σz ^ 2) :
    0 < c := by
  have hrel := g25_cov_slope_relation w v X d c σz hX0 hfirst
  have hden : 0 < wsum w (fun ω => (X ω) ^ 2) + σz ^ 2 :=
    add_pos_of_nonneg_of_pos (wsum_sq_nonneg w X hw) (sq_pos_of_pos hσz)
  by_contra hc
  have hle : c ≤ 0 := le_of_not_gt hc
  have hprod : c * (wsum w (fun ω => (X ω) ^ 2) + σz ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hden)
  linarith

/-- G25 Theorem 3.2 (frictionless affine equilibrium for general `K ≥ 1`):
with `c = (√K / (K + 1)) * (σ_v / σ_z)` and `β = (1 / √K) * (σ_z / σ_v)`,
both the symmetric IC condition and the Gaussian Bayesian slope equation (3.3) hold. -/
theorem f13_equilibrium_general (K σv σz : ℝ)
    (hK : 0 < K) (hσv : 0 < σv) (hσz : 0 < σz) :
    let c := (Real.sqrt K / (K + 1)) * (σv / σz)
    let β := (1 / Real.sqrt K) * (σz / σv)
    0 < c ∧ 0 < β ∧
      β = 1 / (c * (K + 1)) ∧
      c = (K * β * σv ^ 2) / (K ^ 2 * β ^ 2 * σv ^ 2 + σz ^ 2) := by
  intro c β
  have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hK1 : 0 < K + 1 := by linarith
  have hc_pos : 0 < c := mul_pos (div_pos hsqK hK1) (div_pos hσv hσz)
  have hβ_pos : 0 < β := mul_pos (div_pos one_pos hsqK) (div_pos hσz hσv)
  have hIC : β = 1 / (c * (K + 1)) := by
    dsimp [c, β]
    field_simp [ne_of_gt hsqK, ne_of_gt hK1, ne_of_gt hσv, ne_of_gt hσz]
  have hslope : c = (K * β * σv ^ 2) / (K ^ 2 * β ^ 2 * σv ^ 2 + σz ^ 2) := by
    have hKsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
    have hKβ : K * β = Real.sqrt K * (σz / σv) := by
      dsimp [β]
      field_simp [ne_of_gt hsqK, ne_of_gt hσv]
      rw [hKsq]
    have hden_eq : K ^ 2 * β ^ 2 * σv ^ 2 + σz ^ 2 = (K + 1) * σz ^ 2 := by
      have : K ^ 2 * β ^ 2 * σv ^ 2 = (K * β) ^ 2 * σv ^ 2 := by ring
      rw [this, hKβ]
      have hσv_ne : σv ≠ 0 := ne_of_gt hσv
      field_simp [hσv_ne]
      rw [hKsq]
    rw [hden_eq, hKβ]
    dsimp [c]
    field_simp [ne_of_gt hK1, ne_of_gt hσv, ne_of_gt hσz]
  exact ⟨hc_pos, hβ_pos, hIC, hslope⟩

/-- G25 Theorem 3.2 intercept uniqueness: if `d = c * K * β * d` and `c * K * β < 1`,
then `d = 0`. -/
theorem f13_intercept_zero (d c K β : ℝ)
    (hmatch : d = c * K * β * d) (hcontr : c * K * β < 1) :
    d = 0 := by
  have h : (1 - c * K * β) * d = 0 := by linarith
  have hne : 1 - c * K * β ≠ 0 := by linarith
  exact (mul_eq_zero.mp h).resolve_left hne

/-! ## Section 3: Nonlinear Bayesian Ceiling `E[(v - P) * X] ≤ S / 2` -/

/-- Noise-flow transfer identity: if `E[(v - P) * (X + Z)] = 0` and `E[v * Z] = 0`,
then `E[(v - P) * X] = E[P * Z] = E[(P - v / 2) * Z]`. -/
theorem bayesian_noise_transfer {Ω : Type*} [Fintype Ω]
    (w v X Z P : Ω → ℝ)
    (horthY : wsum w (fun ω => (v ω - P ω) * (X ω + Z ω)) = 0)
    (hvZ : wsum w (fun ω => v ω * Z ω) = 0) :
    wsum w (fun ω => (v ω - P ω) * X ω) = wsum w (fun ω => P ω * Z ω) ∧
      wsum w (fun ω => (v ω - P ω) * X ω) = wsum w (fun ω => (P ω - v ω / 2) * Z ω) := by
  have h1 :
      wsum w (fun ω => (v ω - P ω) * (X ω + Z ω)) =
        wsum w (fun ω => (v ω - P ω) * X ω) +
          wsum w (fun ω => v ω * Z ω) -
          wsum w (fun ω => P ω * Z ω) := by
    simp only [wsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  have h2 :
      wsum w (fun ω => (P ω - v ω / 2) * Z ω) =
        wsum w (fun ω => P ω * Z ω) - (1 / 2) * wsum w (fun ω => v ω * Z ω) := by
    rw [← wsum_const_mul, ← wsum_sub]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hvZ] at h1 h2
  constructor <;> linarith

/-- Exact Pythagorean identity: if `E[(v - P) * P] = 0` and `E[v^2] = σ_v^2`,
then `E[(P - v / 2)^2] = σ_v^2 / 4`. -/
theorem bayesian_pythagorean_half {Ω : Type*} [Fintype Ω]
    (w v P : Ω → ℝ) (σv : ℝ)
    (horthP : wsum w (fun ω => (v ω - P ω) * P ω) = 0)
    (hv2 : wsum w (fun ω => (v ω) ^ 2) = σv ^ 2) :
    wsum w (fun ω => (P ω - v ω / 2) ^ 2) = σv ^ 2 / 4 := by
  have hsplit :
      wsum w (fun ω => (P ω - v ω / 2) ^ 2) =
        wsum w (fun ω => (v ω) ^ 2) / 4 - wsum w (fun ω => (v ω - P ω) * P ω) := by
    simp only [wsum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hv2, horthP] at hsplit
  linarith

/-- Exact completion-of-the-square deficit identity for the nonlinear Bayesian ceiling,
where `S = σ_v * σ_z`:
`S / 2 - E[(v - P) * X] = (σ_z / σ_v) * E[(P - v / 2 - (σ_v / (2 * σ_z)) * Z)^2]`. -/
theorem bayesian_ceiling_deficit_identity {Ω : Type*} [Fintype Ω]
    (w v X Z P : Ω → ℝ) (σv σz : ℝ)
    (hσv : σv ≠ 0) (hσz : σz ≠ 0)
    (horthY : wsum w (fun ω => (v ω - P ω) * (X ω + Z ω)) = 0)
    (horthP : wsum w (fun ω => (v ω - P ω) * P ω) = 0)
    (hvZ : wsum w (fun ω => v ω * Z ω) = 0)
    (hv2 : wsum w (fun ω => (v ω) ^ 2) = σv ^ 2)
    (hZ2 : wsum w (fun ω => (Z ω) ^ 2) = σz ^ 2) :
    (σv * σz) / 2 - wsum w (fun ω => (v ω - P ω) * X ω) =
      (σz / σv) * wsum w (fun ω => (P ω - v ω / 2 - (σv / (2 * σz)) * Z ω) ^ 2) := by
  have htr := (bayesian_noise_transfer w v X Z P horthY hvZ).2
  have hpy := bayesian_pythagorean_half w v P σv horthP hv2
  have hexp :
      wsum w (fun ω => (P ω - v ω / 2 - (σv / (2 * σz)) * Z ω) ^ 2) =
        wsum w (fun ω => (P ω - v ω / 2) ^ 2) -
          (σv / σz) * wsum w (fun ω => (P ω - v ω / 2) * Z ω) +
          (σv / (2 * σz)) ^ 2 * wsum w (fun ω => (Z ω) ^ 2) := by
    simp only [wsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hexp, hpy, ← htr, hZ2]
  field_simp [hσv, hσz]
  ring

/-- **Nonlinear Bayesian Ceiling** (`E[(v - P) * X] ≤ S / 2`, where `S = σ_v * σ_z`):
proved via weighted Cauchy-Schwarz from the noise-transfer and Pythagorean identities. -/
theorem bayesian_ceiling_abs_le {Ω : Type*} [Fintype Ω]
    (w v X Z P : Ω → ℝ) (σv σz : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hσv : 0 ≤ σv) (hσz : 0 ≤ σz)
    (horthY : wsum w (fun ω => (v ω - P ω) * (X ω + Z ω)) = 0)
    (horthP : wsum w (fun ω => (v ω - P ω) * P ω) = 0)
    (hvZ : wsum w (fun ω => v ω * Z ω) = 0)
    (hv2 : wsum w (fun ω => (v ω) ^ 2) = σv ^ 2)
    (hZ2 : wsum w (fun ω => (Z ω) ^ 2) = σz ^ 2) :
    |wsum w (fun ω => (v ω - P ω) * X ω)| ≤ (σv * σz) / 2 := by
  have htr := (bayesian_noise_transfer w v X Z P horthY hvZ).2
  have hpy := bayesian_pythagorean_half w v P σv horthP hv2
  have hcs := wsum_cauchy_schwarz w (fun ω => P ω - v ω / 2) Z hw
  rw [← htr, hpy, hZ2] at hcs
  have hsq : (wsum w (fun ω => (v ω - P ω) * X ω)) ^ 2 ≤ ((σv * σz) / 2) ^ 2 := by
    calc
      (wsum w (fun ω => (v ω - P ω) * X ω)) ^ 2 ≤ σv ^ 2 / 4 * σz ^ 2 := hcs
      _ = ((σv * σz) / 2) ^ 2 := by ring
  have hnn : 0 ≤ (σv * σz) / 2 := div_nonneg (mul_nonneg hσv hσz) (by norm_num)
  exact abs_le_of_sq_le_sq hsq hnn

/-- One-sided form of the nonlinear Bayesian ceiling: `E[(v - P) * X] ≤ S / 2`. -/
theorem bayesian_ceiling_le {Ω : Type*} [Fintype Ω]
    (w v X Z P : Ω → ℝ) (σv σz : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hσv : 0 ≤ σv) (hσz : 0 ≤ σz)
    (horthY : wsum w (fun ω => (v ω - P ω) * (X ω + Z ω)) = 0)
    (horthP : wsum w (fun ω => (v ω - P ω) * P ω) = 0)
    (hvZ : wsum w (fun ω => v ω * Z ω) = 0)
    (hv2 : wsum w (fun ω => (v ω) ^ 2) = σv ^ 2)
    (hZ2 : wsum w (fun ω => (Z ω) ^ 2) = σz ^ 2) :
    wsum w (fun ω => (v ω - P ω) * X ω) ≤ (σv * σz) / 2 :=
  (abs_le.mp (bayesian_ceiling_abs_le w v X Z P σv σz hw hσv hσz horthY horthP hvZ hv2 hZ2)).2

/-- Tightness / equality characterization for the nonlinear Bayesian ceiling:
for `σ_v > 0, σ_z > 0`, `E[(v - P) * X] = S / 2` iff
`P ω = v ω / 2 + (σ_v / (2 * σ_z)) * Z ω` on every state with `w ω > 0`. -/
theorem bayesian_ceiling_eq_iff {Ω : Type*} [Fintype Ω]
    (w v X Z P : Ω → ℝ) (σv σz : ℝ)
    (hw : ∀ ω, 0 ≤ w ω)
    (hσv : 0 < σv) (hσz : 0 < σz)
    (horthY : wsum w (fun ω => (v ω - P ω) * (X ω + Z ω)) = 0)
    (horthP : wsum w (fun ω => (v ω - P ω) * P ω) = 0)
    (hvZ : wsum w (fun ω => v ω * Z ω) = 0)
    (hv2 : wsum w (fun ω => (v ω) ^ 2) = σv ^ 2)
    (hZ2 : wsum w (fun ω => (Z ω) ^ 2) = σz ^ 2) :
    wsum w (fun ω => (v ω - P ω) * X ω) = (σv * σz) / 2 ↔
      ∀ ω, 0 < w ω → P ω = v ω / 2 + (σv / (2 * σz)) * Z ω := by
  have hdef := bayesian_ceiling_deficit_identity w v X Z P σv σz
    (ne_of_gt hσv) (ne_of_gt hσz) horthY horthP hvZ hv2 hZ2
  have hratio_ne : σz / σv ≠ 0 := ne_of_gt (div_pos hσz hσv)
  constructor
  · intro heq
    have hzero :
        (σz / σv) * wsum w (fun ω => (P ω - v ω / 2 - (σv / (2 * σz)) * Z ω) ^ 2) = 0 := by
      linarith
    have hsq0 : wsum w (fun ω => (P ω - v ω / 2 - (σv / (2 * σz)) * Z ω) ^ 2) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hratio_ne
    intro ω hω
    have hpt := (wsum_sq_eq_zero_iff w _ hw).mp hsq0 ω hω
    linarith
  · intro hpt
    have hsq0 : wsum w (fun ω => (P ω - v ω / 2 - (σv / (2 * σz)) * Z ω) ^ 2) = 0 :=
      (wsum_sq_eq_zero_iff w _ hw).mpr fun ω hω => by linarith [hpt ω hω]
    rw [hsq0, mul_zero] at hdef
    linarith

/-- G24 Eq. (2) normalized projection-deficit identity (`σ_v = σ_z = 1`):
`E[(P - (v + Z) / 2)^2] = 1 / 2 - E[P * Z]`. -/
theorem g24_projection_deficit_identity {Ω : Type*} [Fintype Ω]
    (w v Z P : Ω → ℝ)
    (horthP : wsum w (fun ω => (v ω - P ω) * P ω) = 0)
    (hvZ : wsum w (fun ω => v ω * Z ω) = 0)
    (hv2 : wsum w (fun ω => (v ω) ^ 2) = 1)
    (hZ2 : wsum w (fun ω => (Z ω) ^ 2) = 1) :
    wsum w (fun ω => (P ω - (v ω + Z ω) / 2) ^ 2) =
      1 / 2 - wsum w (fun ω => P ω * Z ω) := by
  have hsplit :
      wsum w (fun ω => (P ω - (v ω + Z ω) / 2) ^ 2) =
        (wsum w (fun ω => (v ω) ^ 2) + wsum w (fun ω => (Z ω) ^ 2)) / 4 +
          wsum w (fun ω => v ω * Z ω) / 2 -
          wsum w (fun ω => (v ω - P ω) * P ω) -
          wsum w (fun ω => P ω * Z ω) := by
    simp only [wsum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hv2, hZ2, hvZ, horthP] at hsplit
  linarith

/-- For any frictionless `K`-trader affine equilibrium (`K ≥ 1`), the gross profit
`c * σ_z^2 = (√K / (K + 1)) * S` satisfies the Bayesian ceiling `≤ S / 2`,
with equality iff `K = 1`. -/
theorem linear_equilibrium_profit_le_half_S (K σv σz : ℝ)
    (hK : 0 < K) (hσv : 0 < σv) (hσz : 0 < σz) :
    let c := (Real.sqrt K / (K + 1)) * (σv / σz)
    let S := σv * σz
    c * σz ^ 2 ≤ S / 2 ∧ (c * σz ^ 2 = S / 2 ↔ K = 1) := by
  intro c S
  have hK1 : 0 < K + 1 := by linarith
  have hS : 0 < S := mul_pos hσv hσz
  have hprof : c * σz ^ 2 = (Real.sqrt K / (K + 1)) * S := by
    dsimp [c, S]
    field_simp [ne_of_gt hσz]
  rw [hprof]
  have ham : 2 * Real.sqrt K ≤ K + 1 := by
    have hsq : 0 ≤ (Real.sqrt K - 1) ^ 2 := sq_nonneg (Real.sqrt K - 1)
    have hKsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
    nlinarith
  have hle : Real.sqrt K / (K + 1) ≤ 1 / 2 := (div_le_div_iff₀ hK1 (by norm_num)).mpr (by linarith)
  constructor
  · calc
      (Real.sqrt K / (K + 1)) * S ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hle (le_of_lt hS)
      _ = S / 2 := by ring
  · constructor
    · intro heq
      have hfrac : Real.sqrt K / (K + 1) = 1 / 2 := by
        have : (Real.sqrt K / (K + 1)) * S = (1 / 2) * S := by linarith
        exact mul_right_cancel₀ (ne_of_gt hS) this
      have h2 : 2 * Real.sqrt K = K + 1 := by
        have := (div_eq_div_iff (ne_of_gt hK1) (by norm_num : (2 : ℝ) ≠ 0)).mp hfrac
        linarith
      have hKsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
      have hsq0 : (Real.sqrt K - 1) ^ 2 = 0 := by nlinarith
      have h1 : Real.sqrt K = 1 := by linarith [eq_zero_of_pow_eq_zero hsq0]
      nlinarith
    · intro hK_eq
      rw [hK_eq]
      simp [Real.sqrt_one]
      ring

/-- F13 duopoly (`K = 2`) frictionless affine equilibrium strictly respects the Bayesian
ceiling: `(√2 / 3) * S < S / 2`. -/
theorem f13_duopoly_strictly_below_ceiling (σv σz : ℝ) (hσv : 0 < σv) (hσz : 0 < σz) :
    let c := (Real.sqrt 2 / 3) * (σv / σz)
    let S := σv * σz
    c * σz ^ 2 < S / 2 := by
  intro c S
  have h := linear_equilibrium_profit_le_half_S 2 σv σz (by norm_num) hσv hσz
  have h21 : (2 : ℝ) + 1 = 3 := by norm_num
  have hle : c * σz ^ 2 ≤ S / 2 := by simpa [c, S, h21] using h.1
  have hne : c * σz ^ 2 ≠ S / 2 := by
    intro heq
    have : (2 : ℝ) = 1 := h.2.mp (by simpa [c, S, h21] using heq)
    norm_num at this
  exact lt_of_le_of_ne hle hne

/-! ## Section 4: Concrete Semantic Witnesses -/

/-- Uniform probability weights on a 4-state product space `(v, Z) ∈ {+1, -1} × {+1, -1}`. -/
noncomputable def w4 (_ : Fin 4) : ℝ := 1 / 4

/-- Fundamental `v ∈ {+1, +1, -1, -1}`. -/
def v4 : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1

/-- Noise trade `Z ∈ {+1, -1, +1, -1}`, independent of `v`. -/
def Z4 : Fin 4 → ℝ
  | 0 => 1
  | 1 => -1
  | 2 => 1
  | 3 => -1

/-- **Witness 1 (Sharpness witness attaining `S / 2`)**:
with `X = v`, `Y = v + Z`, and the exact Bayesian price `P = E[v | Y] = Y / 2`,
all standing hypotheses hold with `σ_v = σ_z = S = 1`, and `E[(v - P) * X] = 1/2 = S/2`. -/
theorem sharpness_witness_attains_ceiling :
    let X := v4
    let P := fun ω => (X ω + Z4 ω) / 2
    (∀ ω, 0 ≤ w4 ω) ∧
    (∑ ω : Fin 4, w4 ω = 1) ∧
    wsum w4 (fun ω => (v4 ω) ^ 2) = 1 ∧
    wsum w4 (fun ω => (Z4 ω) ^ 2) = 1 ∧
    wsum w4 (fun ω => v4 ω * Z4 ω) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * (X ω + Z4 ω)) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * P ω) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * X ω) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω; norm_num [w4]
  · simp [w4]
  · simp [wsum, Fin.sum_univ_four, w4, v4]; norm_num
  · simp [wsum, Fin.sum_univ_four, w4, Z4]; norm_num
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]; norm_num

/-- **Witness 2 (Affine pricing benchmark)**:
`d = 0, c = 1/2` satisfies the G25 first-moment weak density identity
`E[(v - d - c * X) * X] = c * σ_z^2` and achieves the Bayesian ceiling `1 / 2`. -/
theorem affine_witness_satisfies_identities :
    let X := v4
    let d : ℝ := 0
    let c : ℝ := 1 / 2
    let σz : ℝ := 1
    wsum w4 (fun ω => (v4 ω - (d + c * (X ω + Z4 ω))) * (X ω + Z4 ω)) = 0 ∧
    wsum w4 (fun ω => (v4 ω - d - c * X ω) * X ω) = c * σz ^ 2 := by
  refine ⟨?_, ?_⟩
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]; norm_num
  · have horth : wsum w4 (fun ω => (v4 ω - (0 + (1 / 2) * (v4 ω + Z4 ω))) * (v4 ω + Z4 ω)) = 0 := by
      simp [wsum, Fin.sum_univ_four, w4, v4, Z4]; norm_num
    have hvZ : wsum w4 (fun ω => v4 ω * Z4 ω) = 0 := by
      simp [wsum, Fin.sum_univ_four, w4, v4, Z4]
    have hXZ : wsum w4 (fun ω => v4 ω * Z4 ω) = 0 := hvZ
    have hZ0 : wsum w4 Z4 = 0 := by
      simp [wsum, Fin.sum_univ_four, w4, Z4]
    have hZ2 : wsum w4 (fun ω => (Z4 ω) ^ 2) = 1 ^ 2 := by
      simp [wsum, Fin.sum_univ_four, w4, Z4]; norm_num
    exact g25_weak_density_first_moment w4 v4 v4 Z4 0 (1 / 2) 1 horth hvZ hXZ hZ0 hZ2

/-- **Witness 3 (Non-affine / strictly suboptimal witness)**:
with `X = 2 * v`, observed flow `Y = 2 * v + Z ∈ {-3, -1, +1, +3}` fully reveals `v`,
so the exact Bayesian price is the nonlinear step function `P(ω) = v(ω) = sign(Y(ω))`.
All standing hypotheses hold, yet `E[(v - P) * X] = 0 < 1/2 = S/2`. -/
theorem suboptimal_witness_strictly_below_ceiling :
    let X := fun ω => 2 * v4 ω
    let P := v4
    wsum w4 (fun ω => (v4 ω) ^ 2) = 1 ∧
    wsum w4 (fun ω => (Z4 ω) ^ 2) = 1 ∧
    wsum w4 (fun ω => v4 ω * Z4 ω) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * (X ω + Z4 ω)) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * P ω) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * X ω) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * X ω) < 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wsum, Fin.sum_univ_four, w4, v4]; norm_num
  · simp [wsum, Fin.sum_univ_four, w4, Z4]; norm_num
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]
  · simp [wsum, w4, v4]
  · simp [wsum, w4, v4]
  · simp [wsum, w4, v4]
  · simp [wsum, w4, v4]

/-- **Witness 4 (Failure witness when dropping Bayesian pricing `E[(v - P) * Y] = 0`)**:
keeping `w = 1/4`, `σ_v = σ_z = 1`, `v ⊥ Z`, and even `E[(v - P) * P] = 0`, setting
the non-Bayesian price `P ≡ 0` yields `E[(v - P) * Y] = 1 ≠ 0` and violates the
ceiling: `E[(v - P) * X] = 1 > 1/2 = S/2`. -/
theorem failure_witness_without_bayesian_pricing :
    let X := v4
    let P : Fin 4 → ℝ := fun _ => 0
    wsum w4 (fun ω => (v4 ω) ^ 2) = 1 ∧
    wsum w4 (fun ω => (Z4 ω) ^ 2) = 1 ∧
    wsum w4 (fun ω => v4 ω * Z4 ω) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * P ω) = 0 ∧
    wsum w4 (fun ω => (v4 ω - P ω) * (X ω + Z4 ω)) = 1 ∧
    1 / 2 < wsum w4 (fun ω => (v4 ω - P ω) * X ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wsum, Fin.sum_univ_four, w4, v4]; norm_num
  · simp [wsum, Fin.sum_univ_four, w4, Z4]; norm_num
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]
  · simp [wsum, w4, v4]
  · simp [wsum, Fin.sum_univ_four, w4, v4, Z4]; norm_num
  · simp [wsum, Fin.sum_univ_four, w4, v4]; norm_num

end G25AffineDensity
