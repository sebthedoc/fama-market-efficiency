import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# BiExpContract.lean — Module #30 (Wave 64)

Standalone Lean 4 formalization of the bi-exponential contract algebra and
first-order tangency structure from Carbon v26 §2.2.2 and
`wave60-biexp-global-h2/verify_biexp_global_h2.py`.

## Contents

1. **Exact `‖k_x‖²` variance cancellation identity** over any real
   `InnerProductSpace ℝ E`:
   - Derivation of `s_x² = s_v² - 2 ⟨k_x - k_v, k_v⟩ - ‖k_x - k_v‖²`
     from `s_x² = τ² + Sig_th - ‖k_x‖²` and `s_v² = τ² + Sig_th - ‖k_v‖²`.
   - Exact cancellation `s_x² + ρ_x² = s_v² - 2 ⟨k_x - k_v, k_v⟩`,
     eliminating `‖k_x‖²` and `‖k_x - k_v‖²` identically.
   - Independence of `‖k_x‖²`: invariance under arbitrary perturbations
     preserving `⟨k_x, k_v⟩`, and invariance under adding any `w ⟂ k_v`
     (even when `‖k_x + w‖² ≠ ‖k_x‖²`).
   - Euclidean `ℝ²` semantic witness (`EuclideanSpace ℝ (Fin 2)`).

2. **Universal first-order tangency identity**:
   - Exact `HasDerivAt` chain rule for `z_star = N / D(α_star)` satisfying
     the first-order condition `D'(α_star) = 0`.
   - Affine inner-product profile `φ(ψ) = φ_0 + slope * (α(ψ) - α_star)`
     and reduced denominator `D_red α = den α (phiAff α)`.
   - Exact vanishing of the first-order directional derivative
     `D'(0⁺; ψ) = 0` identically for **all** perturbations `ψ` whenever
     the saddle FOC `∂_α den + slope * ∂_φ den = 0` holds at `(α_star, φ_0)`.
   - Bi-exponential reproducing-kernel form and a non-trivial semantic
     witness with both partial derivatives nonzero.

3. **2-parameter sufficiency algebra for `Var_x(Z_2)` and `Cov_x(X_1^*, Z_2)`**:
   - Exact reduction of `Var_x(Z_2) = s_x² + ρ_x²` to
     `s_v² - (l_v / a) * ΔL_0 - 2 * l_v * ΔI_v`, cancelling both
     `‖k_x^+‖² = L_0² / (2a)` and `‖k_x^-‖²`.
   - Exact reduction of `Cov_x(X_1^*, Z_2)` to
     `(c_p * ΔL_0 / (2a) + c_m * ΔI_v) / β`, including derivation from
     a Hilbert-space inner product with a bi-exponential kernel.
   - Joint 2-parameter sufficiency theorem, linear shift identities, and
     the exact 2-state Schur quadratic lower bound on `E[x²]`.
   - Exact rational semantic witness over `ℚ`.

Strictly zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`.
-/

set_option autoImplicit false

namespace BiExpContract

/-!
## Part 1: Exact `‖k_x‖²` Variance Cancellation Identity
-/

section VarianceCancellation

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hilbert-space polarization identity for `‖k_x‖²` around `k_v`:
`‖k_x‖² = ‖k_v‖² + 2 ⟨k_x - k_v, k_v⟩ + ‖k_x - k_v‖²`. -/
lemma norm_sq_expand_around (k_x k_v : E) :
    ‖k_x‖ ^ 2 = ‖k_v‖ ^ 2 + 2 * inner ℝ (k_x - k_v) k_v + ‖k_x - k_v‖ ^ 2 := by
  have h : k_x = (k_x - k_v) + k_v := by abel
  conv_lhs => rw [h]
  rw [norm_add_sq_real]
  ring

/-- Derivation of the residual variance formula
`s_x² = s_v² - 2 ⟨k_x - k_v, k_v⟩ - ‖k_x - k_v‖²`
from `s_x² = τ² + Sig_th - ‖k_x‖²` and `s_v² = τ² + Sig_th - ‖k_v‖²`. -/
theorem residual_var_shift_identity (τ2 Sig_th : ℝ) (k_x k_v : E) :
    let s_v2 := τ2 + Sig_th - ‖k_v‖ ^ 2
    let s_x2 := τ2 + Sig_th - ‖k_x‖ ^ 2
    s_x2 = s_v2 - 2 * inner ℝ (k_x - k_v) k_v - ‖k_x - k_v‖ ^ 2 := by
  dsimp only
  rw [norm_sq_expand_around k_x k_v]
  ring

/-- **Exact `‖k_x‖²` variance cancellation identity** (Carbon v26 §2.2.2):
If `s_x² = s_v² - 2 ⟨k_x - k_v, k_v⟩ - ‖k_x - k_v‖²` and `ρ_x² = ‖k_x - k_v‖²`,
then `s_x² + ρ_x² = s_v² - 2 ⟨k_x - k_v, k_v⟩`, completely independent of `‖k_x‖²`. -/
theorem exact_norm_kx_sq_cancellation
    (s_v2 s_x2 ρ_x2 : ℝ) (k_x k_v : E)
    (hsx : s_x2 = s_v2 - 2 * inner ℝ (k_x - k_v) k_v - ‖k_x - k_v‖ ^ 2)
    (hrho : ρ_x2 = ‖k_x - k_v‖ ^ 2) :
    s_x2 + ρ_x2 = s_v2 - 2 * inner ℝ (k_x - k_v) k_v := by
  rw [hsx, hrho]
  ring

/-- End-to-end version directly from `s_x² = τ² + Sig_th - ‖k_x‖²`,
`s_v² = τ² + Sig_th - ‖k_v‖²`, and `ρ_x² = ‖k_x - k_v‖²`. -/
theorem exact_total_var_from_norms (τ2 Sig_th : ℝ) (k_x k_v : E) :
    let s_v2 := τ2 + Sig_th - ‖k_v‖ ^ 2
    let s_x2 := τ2 + Sig_th - ‖k_x‖ ^ 2
    let ρ_x2 := ‖k_x - k_v‖ ^ 2
    s_x2 + ρ_x2 = s_v2 - 2 * inner ℝ (k_x - k_v) k_v := by
  dsimp only
  exact exact_norm_kx_sq_cancellation
    (τ2 + Sig_th - ‖k_v‖ ^ 2)
    (τ2 + Sig_th - ‖k_x‖ ^ 2)
    (‖k_x - k_v‖ ^ 2)
    k_x k_v
    (residual_var_shift_identity τ2 Sig_th k_x k_v)
    rfl

/-- Equivalent linear form in terms of `⟨k_x, k_v⟩` and `‖k_v‖²`:
`s_x² + ρ_x² = s_v² + 2 ‖k_v‖² - 2 ⟨k_x, k_v⟩`. -/
theorem total_var_linear_in_kx (s_v2 : ℝ) (k_x k_v : E) :
    (s_v2 - 2 * inner ℝ (k_x - k_v) k_v - ‖k_x - k_v‖ ^ 2) + ‖k_x - k_v‖ ^ 2 =
      s_v2 + 2 * ‖k_v‖ ^ 2 - 2 * inner ℝ k_x k_v := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  ring

/-- Independence of `‖k_x‖²`: any two vectors `k_x1, k_x2` with the same inner
product against `k_v` yield the exact same total variance `s_x² + ρ_x²`. -/
theorem total_var_indep_of_norm_kx
    (s_v2 s_x1 ρ_x1 s_x2 ρ_x2 : ℝ) (k_x1 k_x2 k_v : E)
    (hs1 : s_x1 = s_v2 - 2 * inner ℝ (k_x1 - k_v) k_v - ‖k_x1 - k_v‖ ^ 2)
    (hr1 : ρ_x1 = ‖k_x1 - k_v‖ ^ 2)
    (hs2 : s_x2 = s_v2 - 2 * inner ℝ (k_x2 - k_v) k_v - ‖k_x2 - k_v‖ ^ 2)
    (hr2 : ρ_x2 = ‖k_x2 - k_v‖ ^ 2)
    (hinner : inner ℝ k_x1 k_v = inner ℝ k_x2 k_v) :
    s_x1 + ρ_x1 = s_x2 + ρ_x2 := by
  rw [exact_norm_kx_sq_cancellation s_v2 s_x1 ρ_x1 k_x1 k_v hs1 hr1,
      exact_norm_kx_sq_cancellation s_v2 s_x2 ρ_x2 k_x2 k_v hs2 hr2]
  simp only [inner_sub_left, hinner]

/-- Adding any perturbation `w` orthogonal to `k_v` leaves `s_x² + ρ_x²`
identically unchanged. -/
theorem total_var_orthogonal_invariance
    (τ2 Sig_th : ℝ) (k_x k_v w : E) (horth : inner ℝ w k_v = 0) :
    let s_x2 := τ2 + Sig_th - ‖k_x‖ ^ 2
    let ρ_x2 := ‖k_x - k_v‖ ^ 2
    let s_xw2 := τ2 + Sig_th - ‖k_x + w‖ ^ 2
    let ρ_xw2 := ‖k_x + w - k_v‖ ^ 2
    s_xw2 + ρ_xw2 = s_x2 + ρ_x2 := by
  dsimp only
  rw [exact_total_var_from_norms τ2 Sig_th (k_x + w) k_v,
      exact_total_var_from_norms τ2 Sig_th k_x k_v]
  have h : k_x + w - k_v = (k_x - k_v) + w := by abel
  rw [h, inner_add_left, horth, add_zero]

/-- Semantic witness in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
`k_v = (1, 0)`, `k_x1 = (3/2, 0)`, `k_x2 = (3/2, 5)`.
Their norms differ dramatically (`‖k_x1‖² = 9/4` vs `‖k_x2‖² = 109/4`),
yet their total variances `s_x² + ρ_x²` are identically equal to `s_v² - 1`. -/
theorem witness_variance_cancellation_R2 :
    let k_v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let k_x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
    let k_x2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 5]
    let τ2 : ℝ := 10
    let Sig_th : ℝ := 20
    ‖k_x1‖ ^ 2 ≠ ‖k_x2‖ ^ 2 ∧
    (τ2 + Sig_th - ‖k_x1‖ ^ 2) + ‖k_x1 - k_v‖ ^ 2 = (τ2 + Sig_th - ‖k_v‖ ^ 2) - 1 ∧
    (τ2 + Sig_th - ‖k_x2‖ ^ 2) + ‖k_x2 - k_v‖ ^ 2 = (τ2 + Sig_th - ‖k_v‖ ^ 2) - 1 := by
  dsimp only
  have hinner1 : inner ℝ (WithLp.toLp 2 ![3 / 2, 0] : EuclideanSpace ℝ (Fin 2))
                         (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) = 3 / 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hinner2 : inner ℝ (WithLp.toLp 2 ![3 / 2, 5] : EuclideanSpace ℝ (Fin 2))
                         (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) = 3 / 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hnorm_v : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  have hnorm_1 : ‖(WithLp.toLp 2 ![3 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 9 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hnorm_2 : ‖(WithLp.toLp 2 ![3 / 2, 5] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 109 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hnorm_1, hnorm_2]; norm_num
  · rw [exact_total_var_from_norms 10 20, inner_sub_left, real_inner_self_eq_norm_sq,
        hinner1, hnorm_v]
    ring
  · rw [exact_total_var_from_norms 10 20, inner_sub_left, real_inner_self_eq_norm_sq,
        hinner2, hnorm_v]
    ring

end VarianceCancellation

/-!
## Part 2: Universal First-Order Tangency Identity
-/

section UniversalTangency

/-- Affine inner-product profile from Carbon v26 §2.2.2:
`φ(α) = φ_0 + slope * (α - α_star)`. -/
def phiAff (φ_0 slope α_star α : ℝ) : ℝ :=
  φ_0 + slope * (α - α_star)

@[simp]
lemma phiAff_at_star (φ_0 slope α_star : ℝ) :
    phiAff φ_0 slope α_star α_star = φ_0 := by
  simp [phiAff]

/-- Derivative of `phiAff φ_0 slope α_star` at any point is `slope`. -/
lemma hasDerivAt_phiAff (φ_0 slope α_star α : ℝ) :
    HasDerivAt (phiAff φ_0 slope α_star) slope α := by
  unfold phiAff
  have h1 : HasDerivAt (fun x : ℝ => x - α_star) 1 α := (hasDerivAt_id α).sub_const α_star
  have h2 : HasDerivAt (fun x : ℝ => slope * (x - α_star)) (slope * 1) α := h1.const_mul slope
  simpa using h2.const_add φ_0

/-- **Universal first-order tangency identity (1D denominator form)**:
If `z_star = N / D(α_star)` with `D(α_star) ≠ 0`, and `D` satisfies the FOC
`HasDerivAt D 0 α_star`, then for **every** perturbation path `α_path`
with `α_path 0 = α_star` and `HasDerivAt α_path α' 0`:
1. The deterrence gap `Δ(ε) = N - z_star * D(α_path ε)` satisfies `Δ(0) = 0`.
2. Its first-order directional derivative vanishes identically: `HasDerivAt Δ 0 0`.
3. The ratio `ε ↦ N / D(α_path ε)` also has zero derivative at `ε = 0`. -/
theorem universal_first_order_tangency_1d
    (N z_star α_star α' : ℝ) (D α_path : ℝ → ℝ)
    (hD_ne : D α_star ≠ 0)
    (hz : z_star = N / D α_star)
    (hFOC : HasDerivAt D 0 α_star)
    (hα0 : α_path 0 = α_star)
    (hαd : HasDerivAt α_path α' 0) :
    let gap := fun ε : ℝ => N - z_star * D (α_path ε)
    gap 0 = 0 ∧
    HasDerivAt gap 0 0 ∧
    HasDerivAt (fun ε : ℝ => N / D (α_path ε)) 0 0 := by
  dsimp only
  have hgap0 : N - z_star * D (α_path 0) = 0 := by
    rw [hα0, hz, div_mul_cancel₀ N hD_ne, sub_self]
  have hcomp : HasDerivAt (fun ε : ℝ => D (α_path ε)) (0 * α') 0 := by
    have hFOC' : HasDerivAt D 0 (α_path 0) := by rwa [hα0]
    exact hFOC'.comp 0 hαd
  have hcomp0 : HasDerivAt (fun ε : ℝ => D (α_path ε)) 0 0 := by simpa using hcomp
  have hgap_d : HasDerivAt (fun ε : ℝ => N - z_star * D (α_path ε)) 0 0 := by
    have hmul : HasDerivAt (fun ε : ℝ => z_star * D (α_path ε)) (z_star * 0) 0 :=
      hcomp0.const_mul z_star
    have hsub := hmul.const_sub N
    simpa only [mul_zero, neg_zero] using hsub
  have hratio_d : HasDerivAt (fun ε : ℝ => N / D (α_path ε)) 0 0 := by
    have hinv : HasDerivAt (fun ε : ℝ => (D (α_path ε))⁻¹) (-(0 : ℝ) / (D (α_path 0)) ^ 2) 0 := by
      apply hcomp0.inv
      rwa [hα0]
    have hinv0 : HasDerivAt (fun ε : ℝ => (D (α_path ε))⁻¹) 0 0 := by simpa using hinv
    have hmul := hinv0.const_mul N
    have hfun : (fun ε : ℝ => N * (D (α_path ε))⁻¹) = (fun ε : ℝ => N / D (α_path ε)) := by
      funext ε; rw [div_eq_mul_inv]
    rw [hfun] at hmul
    simpa using hmul
  exact ⟨hgap0, hgap_d, hratio_d⟩

/-- **Universal first-order tangency identity (Carbon v26 §2.2.2 affine-`φ` form)**:
Given `D(α) = den α (φ_0 + slope * (α - α_star))`, if `z_star = N / D(α_star)`
with `D(α_star) ≠ 0` and the saddle FOC `HasDerivAt D 0 α_star` holds,
then for **every** perturbation `ψ` whose `(α(ε), φ(ε))` path satisfies
`φ(ε) = φ_0 + slope * (α(ε) - α_star)` and `α(0) = α_star`, `HasDerivAt α α' 0`,
we have `D'(0⁺; ψ) = 0` identically. -/
theorem universal_first_order_tangency_affine_phi
    (N z_star α_star φ_0 slope α' : ℝ)
    (den : ℝ → ℝ → ℝ) (α_path φ_path : ℝ → ℝ)
    (hD_ne : den α_star φ_0 ≠ 0)
    (hz : z_star = N / den α_star φ_0)
    (hFOC : HasDerivAt (fun α : ℝ => den α (phiAff φ_0 slope α_star α)) 0 α_star)
    (hα0 : α_path 0 = α_star)
    (hαd : HasDerivAt α_path α' 0)
    (hφ_aff : ∀ ε : ℝ, φ_path ε = phiAff φ_0 slope α_star (α_path ε)) :
    let gap := fun ε : ℝ => N - z_star * den (α_path ε) (φ_path ε)
    gap 0 = 0 ∧ HasDerivAt gap 0 0 := by
  dsimp only
  have hD_star_ne : (fun α : ℝ => den α (phiAff φ_0 slope α_star α)) α_star ≠ 0 := by
    simpa [phiAff] using hD_ne
  have hz' : z_star = N / (fun α : ℝ => den α (phiAff φ_0 slope α_star α)) α_star := by
    simpa [phiAff] using hz
  have hres := universal_first_order_tangency_1d
    N z_star α_star α'
    (fun α : ℝ => den α (phiAff φ_0 slope α_star α))
    α_path
    hD_star_ne hz' hFOC hα0 hαd
  dsimp only at hres
  refine ⟨?_, ?_⟩
  · rw [hφ_aff 0]
    exact hres.1
  · have heq : (fun ε : ℝ => N - z_star * den (α_path ε) (φ_path ε)) =
        (fun ε : ℝ => N - z_star * den (α_path ε) (phiAff φ_0 slope α_star (α_path ε))) := by
      funext ε; rw [hφ_aff ε]
    rw [heq]
    exact hres.2.1

/-- Algebraic first-order directional derivative vanishing from partial derivatives:
If `dD_dα + slope * dD_dφ = 0` and `Δφ = slope * Δα`, then
`dD_dα * Δα + dD_dφ * Δφ = 0` identically for every `Δα : ℝ`. -/
theorem directional_deriv_vanishes_of_affine_phi
    (dD_dα dD_dφ slope Δα Δφ : ℝ)
    (hFOC : dD_dα + slope * dD_dφ = 0)
    (hφ : Δφ = slope * Δα) :
    dD_dα * Δα + dD_dφ * Δφ = 0 := by
  rw [hφ]
  have h : dD_dα * Δα + dD_dφ * (slope * Δα) = (dD_dα + slope * dD_dφ) * Δα := by ring
  rw [h, hFOC, zero_mul]

/-- Bi-exponential reproducing-kernel form of the tangency identity:
When `⟨k_star, k_ψ⟩ / β_B = β_B + slope * (α_ψ - α_star)`,
the first-order directional derivative vanishes identically whenever
`dD_dα + slope * dD_dφ = 0`. -/
theorem biexp_kernel_tangency {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k_star k_ψ : E) (β_B α_star α_ψ slope dD_dα dD_dφ : ℝ)
    (hFOC : dD_dα + slope * dD_dφ = 0)
    (hproj : inner ℝ k_star k_ψ / β_B = β_B + slope * (α_ψ - α_star)) :
    dD_dα * (α_ψ - α_star) + dD_dφ * (inner ℝ k_star k_ψ / β_B - β_B) = 0 := by
  apply directional_deriv_vanishes_of_affine_phi dD_dα dD_dφ slope (α_ψ - α_star)
    (inner ℝ k_star k_ψ / β_B - β_B) hFOC
  linarith

/-- Non-trivial semantic witness for universal first-order tangency:
`den(α, φ) = α² + φ²` at `(α_star, φ_0) = (1, 1)` with `slope = -1`, `N = 4`, `z_star = 2`.
Both partial derivatives are nonzero (`∂_α den = 2 ≠ 0`, `∂_φ den = 2 ≠ 0`),
yet `D'(0⁺; ψ) = 0` identically for **every** `α' : ℝ`. -/
theorem witness_universal_tangency_nontrivial (α' : ℝ) :
    let den : ℝ → ℝ → ℝ := fun α φ => α ^ 2 + φ ^ 2
    let α_path : ℝ → ℝ := fun ε => 1 + α' * ε
    let φ_path : ℝ → ℝ := fun ε => phiAff 1 (-1) 1 (α_path ε)
    let gap : ℝ → ℝ := fun ε => 4 - 2 * den (α_path ε) (φ_path ε)
    gap 0 = 0 ∧ HasDerivAt gap 0 0 := by
  dsimp only
  have hFOC : HasDerivAt (fun α : ℝ => α ^ 2 + (phiAff 1 (-1) 1 α) ^ 2) 0 1 := by
    have h1 : HasDerivAt (fun α : ℝ => α ^ 2) (2 * (1 : ℝ) ^ (2 - 1)) 1 :=
      hasDerivAt_pow 2 (1 : ℝ)
    have hφ : HasDerivAt (phiAff 1 (-1) 1) (-1) 1 := hasDerivAt_phiAff 1 (-1) 1 1
    have h2 : HasDerivAt (fun α : ℝ => (phiAff 1 (-1) 1 α) ^ 2)
        (2 * (phiAff 1 (-1) 1 1) ^ (2 - 1) * (-1)) 1 := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * (phiAff 1 (-1) 1 1) ^ (2 - 1))
          (phiAff 1 (-1) 1 1) := hasDerivAt_pow 2 (phiAff 1 (-1) 1 1)
      exact hsq.comp 1 hφ
    have hsum : HasDerivAt (fun α : ℝ => α ^ 2 + (phiAff 1 (-1) 1 α) ^ 2)
        (2 * (1 : ℝ) ^ (2 - 1) + 2 * (phiAff 1 (-1) 1 1) ^ (2 - 1) * (-1)) 1 := h1.add h2
    have hval : 2 * (1 : ℝ) ^ (2 - 1) + 2 * (phiAff 1 (-1) 1 1) ^ (2 - 1) * (-1) = 0 := by
      simp [phiAff]
    rwa [hval] at hsum
  have hαd : HasDerivAt (fun ε : ℝ => 1 + α' * ε) α' 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).const_mul α'
    simpa using h1.const_add (1 : ℝ)
  exact universal_first_order_tangency_affine_phi
    4 2 1 1 (-1) α'
    (fun α φ => α ^ 2 + φ ^ 2)
    (fun ε => 1 + α' * ε)
    (fun ε => phiAff 1 (-1) 1 (1 + α' * ε))
    (by norm_num)
    (by norm_num)
    hFOC
    (by ring)
    hαd
    (fun _ => rfl)

end UniversalTangency

/-!
## Part 3: 2-Parameter Sufficiency Algebra for `Var_x(Z_2)` and `Cov_x(X_1^*, Z_2)`
-/

section TwoParamSufficiency

/-- Exact 2-parameter reduction of `Var_x(Z_2) = s_x² + ρ_x²`
(matching `wave60-biexp-global-h2/verify_biexp_global_h2.py` lines 589–602):
Both `‖k_x^+‖² = L_0² / (2a)` and `‖k_x^-‖² = norm_minus2` cancel identically,
leaving a linear function of `(ΔL_0, ΔI_v) = (L_0 - l_v, I_v - I_v0)` alone. -/
theorem var_x_Z2_two_param
    (a d_v l_v τ2 Sig_th L_0 I_v norm_minus2 : ℝ)
    (ha : a ≠ 0) (hd : d_v ≠ 0) :
    let s_v2 := τ2 + Sig_th - l_v ^ 2 / (2 * a) - l_v ^ 2 / (2 * d_v)
    let I_v0 := l_v / (2 * d_v)
    let norm_plus2 := L_0 ^ 2 / (2 * a)
    let diff_plus2 := (L_0 - l_v) ^ 2 / (2 * a)
    let s_x2 := τ2 + Sig_th - (norm_plus2 + norm_minus2)
    let ρ_x2 := diff_plus2 + norm_minus2 + l_v ^ 2 / (2 * d_v) - 2 * l_v * I_v
    let ΔL_0 := L_0 - l_v
    let ΔI_v := I_v - I_v0
    s_x2 + ρ_x2 = s_v2 - (l_v / a) * ΔL_0 - 2 * l_v * ΔI_v := by
  dsimp only
  field_simp [ha, hd]
  ring

/-- `Var_x(Z_2)` is identically independent of `‖k_x^-‖² = norm_minus2`. -/
theorem var_x_Z2_indep_of_norm_minus2
    (a d_v l_v τ2 Sig_th L_0 I_v n1 n2 : ℝ)
    (ha : a ≠ 0) (hd : d_v ≠ 0) :
    let varExact (nm : ℝ) :=
      (τ2 + Sig_th - (L_0 ^ 2 / (2 * a) + nm)) +
      ((L_0 - l_v) ^ 2 / (2 * a) + nm + l_v ^ 2 / (2 * d_v) - 2 * l_v * I_v)
    varExact n1 = varExact n2 := by
  dsimp only
  rw [var_x_Z2_two_param a d_v l_v τ2 Sig_th L_0 I_v n1 ha hd,
      var_x_Z2_two_param a d_v l_v τ2 Sig_th L_0 I_v n2 ha hd]

/-- Exact 2-parameter formula for `Cov_x(X_1^*, Z_2)` from the bi-exponential
reproducing-kernel inner product:
`Cov_x(X_1^*, Z_2) = (1/β) * ⟨k_diff_plus + k_diff_minus, c_p * e_plus + c_m * e_minus⟩`
where `e_plus ⟂ k_diff_minus`, `e_minus ⟂ k_diff_plus`,
`⟨k_diff_plus, e_plus⟩ = ΔL_0 / (2a)`, and `⟨k_diff_minus, e_minus⟩ = ΔI_v`. -/
theorem cov_x_X1_Z2_from_inner_product
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k_dp k_dm e_p e_m : E)
    (a c_p c_m β ΔL_0 ΔI_v : ℝ)
    (h_orth_pm : inner ℝ k_dp e_m = 0)
    (h_orth_mp : inner ℝ k_dm e_p = 0)
    (h_ip_p : inner ℝ k_dp e_p = ΔL_0 / (2 * a))
    (h_ip_m : inner ℝ k_dm e_m = ΔI_v) :
    (1 / β) * inner ℝ (k_dp + k_dm) (c_p • e_p + c_m • e_m) =
      (c_p * ΔL_0 / (2 * a) + c_m * ΔI_v) / β := by
  rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right,
      h_orth_pm, h_orth_mp, h_ip_p, h_ip_m]
  ring

/-- Direct algebraic 2-parameter formula for `Cov_x(X_1^*, Z_2)`:
matches `verify_biexp_global_h2.py` lines 600–605. -/
theorem cov_x_X1_Z2_two_param
    (a d_v l_v c_p c_m β L_0 I_v : ℝ) :
    let I_v0 := l_v / (2 * d_v)
    let ΔL_0 := L_0 - l_v
    let ΔI_v := I_v - I_v0
    (c_p * (L_0 - l_v) / (2 * a) + c_m * (I_v - I_v0)) / β =
      (c_p * ΔL_0 / (2 * a) + c_m * ΔI_v) / β := by
  rfl

/-- **Joint 2-parameter sufficiency theorem**:
Any two controls with the same baseline `s_v²` and the same linear functional
values `(ΔL_0, ΔI_v)` produce identical `(Var_x(Z_2), Cov_x(X_1^*, Z_2))`,
regardless of their `‖k_x^-‖²` norms or baseline variance decompositions. -/
theorem joint_sufficiency_2param
    (a d_v l_v c_p c_m β : ℝ) (ha : a ≠ 0) (hd : d_v ≠ 0)
    (τ1 Sig1 L1 I1 nm1 : ℝ)
    (τ2 Sig2 L2 I2 nm2 : ℝ)
    (hbase : τ1 + Sig1 = τ2 + Sig2)
    (hL : L1 - l_v = L2 - l_v)
    (hI : I1 - l_v / (2 * d_v) = I2 - l_v / (2 * d_v)) :
    let varEx (τ Sig L I nm : ℝ) :=
      (τ + Sig - (L ^ 2 / (2 * a) + nm)) +
      ((L - l_v) ^ 2 / (2 * a) + nm + l_v ^ 2 / (2 * d_v) - 2 * l_v * I)
    let covEx (L I : ℝ) :=
      (c_p * (L - l_v) / (2 * a) + c_m * (I - l_v / (2 * d_v))) / β
    varEx τ1 Sig1 L1 I1 nm1 = varEx τ2 Sig2 L2 I2 nm2 ∧
    covEx L1 I1 = covEx L2 I2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [var_x_Z2_two_param a d_v l_v τ1 Sig1 L1 I1 nm1 ha hd,
        var_x_Z2_two_param a d_v l_v τ2 Sig2 L2 I2 nm2 ha hd]
    rw [hbase, hL, hI]
  · rw [hL, hI]

/-- Exact linear sensitivity of `(Var_x(Z_2), Cov_x(X_1^*, Z_2))` to shifts
`(δL, δI)` in `(ΔL_0, ΔI_v)`. -/
theorem two_param_linear_shift
    (a l_v c_p c_m β s_v2 ΔL_0 ΔI_v δL δI : ℝ) :
    let V (dL dI : ℝ) := s_v2 - (l_v / a) * dL - 2 * l_v * dI
    let C (dL dI : ℝ) := (c_p * dL / (2 * a) + c_m * dI) / β
    V (ΔL_0 + δL) (ΔI_v + δI) - V ΔL_0 ΔI_v = -(l_v / a) * δL - 2 * l_v * δI ∧
    C (ΔL_0 + δL) (ΔI_v + δI) - C ΔL_0 ΔI_v = (c_p * δL / (2 * a) + c_m * δI) / β := by
  dsimp only
  refine ⟨by ring, by ring⟩

/-- Exact 2-state Schur complement identity for the quadratic lower bound on
`E[x²]` (`verify_biexp_global_h2.py` lines 610–617):
If `detP = P11 * P22 - P12² > 0` and the 3×3 Gram determinant is nonnegative,
then `Ex2_lb ≤ Ex2`. -/
theorem schur_ex2_lower_bound
    (P11 P12 P22 L_0 I_v Ex2 : ℝ)
    (hdetP : 0 < P11 * P22 - P12 ^ 2)
    (hdet3 : 0 ≤ Ex2 * (P11 * P22 - P12 ^ 2) -
                 (P22 * L_0 ^ 2 - 2 * P12 * L_0 * I_v + P11 * I_v ^ 2)) :
    (P22 * L_0 ^ 2 - 2 * P12 * L_0 * I_v + P11 * I_v ^ 2) / (P11 * P22 - P12 ^ 2) ≤ Ex2 := by
  rw [div_le_iff₀ hdetP]
  linarith

/-- Non-negativity of the 2-state Schur quadratic form `Ex2_lb ≥ 0`
when `P11 > 0` and `detP = P11 * P22 - P12² > 0`. -/
theorem schur_ex2_lb_nonneg
    (P11 P12 P22 L_0 I_v : ℝ)
    (hP11 : 0 < P11)
    (hdetP : 0 < P11 * P22 - P12 ^ 2) :
    0 ≤ (P22 * L_0 ^ 2 - 2 * P12 * L_0 * I_v + P11 * I_v ^ 2) / (P11 * P22 - P12 ^ 2) := by
  apply div_nonneg _ hdetP.le
  have hsq : P11 * (P22 * L_0 ^ 2 - 2 * P12 * L_0 * I_v + P11 * I_v ^ 2) =
      (P11 * I_v - P12 * L_0) ^ 2 + (P11 * P22 - P12 ^ 2) * L_0 ^ 2 := by ring
  have hrhs : 0 ≤ (P11 * I_v - P12 * L_0) ^ 2 + (P11 * P22 - P12 ^ 2) * L_0 ^ 2 := by
    positivity
  nlinarith

/-- Exact rational semantic witness over `ℚ` (zero approximations):
`a = 1/2, d_v = 3/10, l_v = 1, τ² = 2, Sig_th = 3, L_0 = 6/5, I_v = 7/4`,
comparing `norm_minus2 = 99` vs `norm_minus2 = 1/7`.
Exact `s_v² = 7/3` (since `v = Sig_th - l_v²/(2a) = 2` and `s_v² = τ² + v - l_v²/(2d_v) = 7/3`),
`I_v0 = 5/3`, `ΔL_0 = 1/5`, `ΔI_v = 1/12`,
`Var_x(Z_2) = 7/3 - 2*(1/5) - 2*(1/12) = 53/30`,
and with `c_p = -1/4, c_m = 3, β = 1`:
`Cov_x(X_1^*, Z_2) = (-1/4)*(1/5)/1 + 3*(1/12) = 1/5`. -/
theorem witness_two_param_sufficiency_Q :
    let a : ℚ := 1 / 2
    let d_v : ℚ := 3 / 10
    let l_v : ℚ := 1
    let τ2 : ℚ := 2
    let Sig_th : ℚ := 3
    let s_v2 : ℚ := τ2 + Sig_th - l_v ^ 2 / (2 * a) - l_v ^ 2 / (2 * d_v)
    let I_v0 : ℚ := l_v / (2 * d_v)
    let L_0 : ℚ := 6 / 5
    let I_v : ℚ := 7 / 4
    let ΔL_0 : ℚ := L_0 - l_v
    let ΔI_v : ℚ := I_v - I_v0
    let varEx (nm : ℚ) : ℚ :=
      (τ2 + Sig_th - (L_0 ^ 2 / (2 * a) + nm)) +
      ((L_0 - l_v) ^ 2 / (2 * a) + nm + l_v ^ 2 / (2 * d_v) - 2 * l_v * I_v)
    let c_p : ℚ := -1 / 4
    let c_m : ℚ := 3
    let β : ℚ := 1
    s_v2 = 7 / 3 ∧
    varEx 99 = 53 / 30 ∧
    varEx (1 / 7) = 53 / 30 ∧
    s_v2 - (l_v / a) * ΔL_0 - 2 * l_v * ΔI_v = 53 / 30 ∧
    (c_p * ΔL_0 / (2 * a) + c_m * ΔI_v) / β = 1 / 5 := by
  norm_num

end TwoParamSufficiency

end BiExpContract

/-!
## Axiom Audit (`#print axioms`)
All audited declarations must depend only on `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms BiExpContract.norm_sq_expand_around
#print axioms BiExpContract.residual_var_shift_identity
#print axioms BiExpContract.exact_norm_kx_sq_cancellation
#print axioms BiExpContract.exact_total_var_from_norms
#print axioms BiExpContract.total_var_linear_in_kx
#print axioms BiExpContract.total_var_indep_of_norm_kx
#print axioms BiExpContract.total_var_orthogonal_invariance
#print axioms BiExpContract.witness_variance_cancellation_R2
#print axioms BiExpContract.phiAff_at_star
#print axioms BiExpContract.hasDerivAt_phiAff
#print axioms BiExpContract.universal_first_order_tangency_1d
#print axioms BiExpContract.universal_first_order_tangency_affine_phi
#print axioms BiExpContract.directional_deriv_vanishes_of_affine_phi
#print axioms BiExpContract.biexp_kernel_tangency
#print axioms BiExpContract.witness_universal_tangency_nontrivial
#print axioms BiExpContract.var_x_Z2_two_param
#print axioms BiExpContract.var_x_Z2_indep_of_norm_minus2
#print axioms BiExpContract.cov_x_X1_Z2_from_inner_product
#print axioms BiExpContract.cov_x_X1_Z2_two_param
#print axioms BiExpContract.joint_sufficiency_2param
#print axioms BiExpContract.two_param_linear_shift
#print axioms BiExpContract.schur_ex2_lower_bound
#print axioms BiExpContract.schur_ex2_lb_nonneg
#print axioms BiExpContract.witness_two_param_sufficiency_Q
