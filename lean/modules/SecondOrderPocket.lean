import Mathlib

set_option autoImplicit false

/-!
# Wave 92 — Bounded-IC Second-Order Pocket & Budget-Normalized Curvature (Lean Module #42)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the exact algebraic and analytic
core of `wave90-t4p-bounded-ic/` (`W90_BOUNDED_IC.md`, `verify_bounded_ic.py`,
`verify_bounded_ic.out`):

1. **Canonical Exponential-Tilt Second-Order Curvature Identity**:
   On any finite probability space `(Ω, p)` (`p ω ≥ 0`, `∑ ω, p ω = 1`), for any contract
   `F : Ω → ℝ` with budget `E[F] = B` and any centered score `S : Ω → ℝ` with `E[S] = 0`:
   - `Z(ε) = E[exp (ε * S)]` satisfies `Z(0) = 1`, `Z'(0) = E[S] = 0`, `Z''(0) = E[S²] = Var(S)`.
   - `L_ε(ω) = exp (ε * S ω) / Z(ε)` satisfies `E[L_ε] = 1` and exact KL divergence
     `KL(L_ε) = ε * (Z'(ε) / Z(ε)) - log (Z ε)`.
   - Deviation margin `ΔU(ε) = E[F * (L_ε - 1)] - B * KL(L_ε)` satisfies:
     - `ΔU(0) = 0`,
     - `ΔU'(0) = E[F * S]` (first-order odd-chaos leakage),
     - `ΔU''(0) = Cov(F, S²) - B * Var(S) = E[F * S²] - 2 * B * Var(S)`.
   - Both the abstract algebraic covariance identity AND the genuine `HasDerivAt` analytic
     second-derivative proof for `ΔU` are proved.

2. **Exact Strict-Positivity Equivalence (`R_{S²} > 2`)**:
   - General budget-normalized ratio `s2Ratio(F, S) = (E[F * S²] / E[F]) / Var(S)`.
   - Exact factorization `ΔU''(0) = B * Var(S) * (s2Ratio(F, S) - 2)`.
   - Strict positivity iff: `0 < ΔU''(0) ↔ 2 < s2Ratio(F, S)` (and `≤`, `=` counterparts).
   - Step contract specialization `F = z • 1_{W > κ}`:
     `s2Ratio(F, S) = E[S² | W > κ] / Var(S)`.
   - Exact finite-amplitude corollary: if `ΔU'(0) = 0` and `2 < s2Ratio(F, S)`, then `ΔU''(0) > 0`.

3. **Exact Budget-Normalized Ratio Equivalence for Step, Sigmoid, and Clipped-Exp Contracts**:
   - Definitions of `gStep κ`, `gSigmoid γ κ`, and `gClippedExp γ κ`, with proved bounds
     `0 ≤ g ≤ 1` (hence `0 ≤ z * g ≤ z` for `z ≥ 0`).
   - Exact scale invariance: for any `z > 0`, `s2Ratio(z • g, S) = s2Ratio(g, S)` and
     `E[(z • g) * S] = 0 ↔ E[g * S] = 0`.
   - Budget-calibrated equivalence (`z = B / E[g ∘ W]`): `0 < ΔU''(0) ↔ 2 < s2Ratio(g ∘ W, S)`
     uniformly for step, sigmoid (`γ > 0`), and clipped-exp (`γ > 0`) contracts.

4. **Exact Witness 5 Rational Witnesses & Semantic Finite-Space Witnesses**:
   - Exact rational lower/upper envelope witnesses `825 / 100 > 2` and `7726 / 100 > 2`
     (and universal positivity on the entire Witness 5 interval `[825 / 100, 7726 / 100]`).
   - Concrete 3-point probability distributions with `E[S] = 0`, `E[F] = B`, and exact
     first-order cancellation `E[F * S] = 0`, realizing:
     - `s2Ratio = 825 / 100 > 2` with `ΔU''(0) > 0` (exact Witness 5 minimum pocket),
     - `s2Ratio = 7726 / 100 > 2` with `ΔU''(0) > 0` (exact Witness 5 maximum pocket),
     - `s2Ratio = 2` with `ΔU''(0) = 0` (exact sharp threshold boundary),
     - `s2Ratio = 3 / 2 < 2` with `ΔU''(0) < 0` (strictly negative curvature below threshold).
   - Exact Witness 5 budget constants: `1 / B_W5 > 14.351966` and all four `K = 4` contracts
     (`z_step = 9.68809511`, `z_laplace = 9.63751526`, `z_sigmoid = 10.12827588`,
     `z_clipped_exp = 10.58823697`) strictly below `1 / B_W5`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.SecondOrderPocket

open Real Finset

/-! ## Section 1: Finite Probability Space & Canonical Exponential-Tilt Curvature Identity -/

/-- A finite probability distribution over `Ω`. -/
structure ProbDist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  sum_p : ∑ ω : Ω, p ω = 1

namespace ProbDist

variable {Ω : Type*} [Fintype Ω] (μ : ProbDist Ω)

/-- Expectation functional `E_μ[f] = ∑_ω p(ω) f(ω)`. -/
def E (f : Ω → ℝ) : ℝ := ∑ ω : Ω, μ.p ω * f ω

/-- Variance `Var_μ(f) = E_μ[(f - E_μ[f])²]`. -/
def Var (f : Ω → ℝ) : ℝ := μ.E (fun ω => (f ω - μ.E f) ^ 2)

/-- Covariance `Cov_μ(f, g) = E_μ[f g] - E_μ[f] E_μ[g]`. -/
def Cov (f g : Ω → ℝ) : ℝ := μ.E (fun ω => f ω * g ω) - μ.E f * μ.E g

theorem E_const (c : ℝ) : μ.E (fun _ => c) = c := by
  unfold E
  rw [← Finset.sum_mul, μ.sum_p, one_mul]

theorem E_add (f g : Ω → ℝ) : μ.E (fun ω => f ω + g ω) = μ.E f + μ.E g := by
  unfold E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem E_sub (f g : Ω → ℝ) : μ.E (fun ω => f ω - g ω) = μ.E f - μ.E g := by
  unfold E
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem E_smul (c : ℝ) (f : Ω → ℝ) : μ.E (fun ω => c * f ω) = c * μ.E f := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem E_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ μ.E f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.p_nonneg ω) (hf ω)

theorem E_pos_of_nonneg_of_exists_pos {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {ω₀ : Ω} (hp : 0 < μ.p ω₀) (hf₀ : 0 < f ω₀) : 0 < μ.E f := by
  unfold E
  refine Finset.sum_pos' (fun ω _ => mul_nonneg (μ.p_nonneg ω) (hf ω)) ?_
  exact ⟨ω₀, Finset.mem_univ ω₀, mul_pos hp hf₀⟩

theorem Var_eq_E_sq_of_centered {S : Ω → ℝ} (hS : μ.E S = 0) :
    μ.Var S = μ.E (fun ω => (S ω) ^ 2) := by
  unfold Var
  simp [hS]

theorem Var_nonneg (f : Ω → ℝ) : 0 ≤ μ.Var f :=
  μ.E_nonneg fun _ => sq_nonneg _

/-! ### Abstract Algebraic Curvature Identity -/

/-- Exact covariance identity: for `E[F] = B` and `E[S] = 0`,
`Cov(F, S²) - B * Var(S) = E[F * S²] - 2 * B * Var(S)`. -/
theorem deltaU2_cov_eq_efs2_sub {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hS : μ.E S = 0) :
    μ.Cov F (fun ω => (S ω) ^ 2) - B * μ.Var S =
      μ.E (fun ω => F ω * (S ω) ^ 2) - 2 * B * μ.Var S := by
  unfold Cov
  rw [hB, μ.Var_eq_E_sq_of_centered hS]
  ring

/-- Abstract algebraic form of the curvature identity (independent of probability space). -/
theorem deltaU2_algebraic_identity (EFS2 ES2 B : ℝ) :
    (EFS2 - B * ES2) - B * ES2 = EFS2 - 2 * B * ES2 := by
  ring

/-! ### Analytic Canonical Exponential-Tilt Curvature Theorem (`HasDerivAt`) -/

/-- Partition function `Z(ε) = E_μ[exp(ε S)]`. -/
noncomputable def Z (S : Ω → ℝ) (ε : ℝ) : ℝ :=
  μ.E (fun ω => Real.exp (ε * S ω))

/-- First derivative candidate `Z1(ε) = E_μ[S * exp(ε S)]`. -/
noncomputable def Z1 (S : Ω → ℝ) (ε : ℝ) : ℝ :=
  μ.E (fun ω => S ω * Real.exp (ε * S ω))

/-- Second derivative candidate `Z2(ε) = E_μ[S² * exp(ε S)]`. -/
noncomputable def Z2 (S : Ω → ℝ) (ε : ℝ) : ℝ :=
  μ.E (fun ω => (S ω) ^ 2 * Real.exp (ε * S ω))

/-- Weighted partition function `N_F(ε) = E_μ[F * exp(ε S)]`. -/
noncomputable def NF (F S : Ω → ℝ) (ε : ℝ) : ℝ :=
  μ.E (fun ω => F ω * Real.exp (ε * S ω))

/-- First derivative candidate `N_F1(ε) = E_μ[F * S * exp(ε S)]`. -/
noncomputable def NF1 (F S : Ω → ℝ) (ε : ℝ) : ℝ :=
  μ.E (fun ω => F ω * S ω * Real.exp (ε * S ω))

/-- Second derivative candidate `N_F2(ε) = E_μ[F * S² * exp(ε S)]`. -/
noncomputable def NF2 (F S : Ω → ℝ) (ε : ℝ) : ℝ :=
  μ.E (fun ω => F ω * (S ω) ^ 2 * Real.exp (ε * S ω))

/-- Canonical exponential-tilt likelihood ratio `L_ε(ω) = exp(ε S(ω)) / Z(ε)`. -/
noncomputable def tiltLR (S : Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  Real.exp (ε * S ω) / μ.Z S ε

/-- Exact KL divergence `KL(L_ε || μ) = ε * (Z1(ε) / Z(ε)) - log(Z(ε))`. -/
noncomputable def tiltKL (S : Ω → ℝ) (ε : ℝ) : ℝ :=
  ε * (μ.Z1 S ε / μ.Z S ε) - Real.log (μ.Z S ε)

/-- Exact finite-amplitude profit-deviation margin
`ΔU(ε) = E_μ[F * (L_ε - 1)] - B * KL(L_ε || μ)`. -/
noncomputable def deltaU (F S : Ω → ℝ) (B ε : ℝ) : ℝ :=
  μ.E (fun ω => F ω * (μ.tiltLR S ε ω - 1)) - B * μ.tiltKL S ε

theorem Z_pos (S : Ω → ℝ) (ε : ℝ) : 0 < μ.Z S ε := by
  unfold Z E
  have hne : (Finset.univ : Finset Ω).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := μ.sum_p
    rw [hempty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hpos_p : ∃ ω₀ : Ω, 0 < μ.p ω₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ ω : Ω, μ.p ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hall ω) (μ.p_nonneg ω)
    linarith [μ.sum_p]
  rcases hpos_p with ⟨ω₀, hp₀⟩
  refine Finset.sum_pos' (fun ω _ => mul_nonneg (μ.p_nonneg ω) (Real.exp_pos _).le) ?_
  exact ⟨ω₀, Finset.mem_univ ω₀, mul_pos hp₀ (Real.exp_pos _)⟩

theorem Z_zero (S : Ω → ℝ) : μ.Z S 0 = 1 := by
  unfold Z
  simp [μ.E_const]

theorem Z1_zero (S : Ω → ℝ) : μ.Z1 S 0 = μ.E S := by
  unfold Z1
  simp

theorem Z2_zero (S : Ω → ℝ) : μ.Z2 S 0 = μ.E (fun ω => (S ω) ^ 2) := by
  unfold Z2
  simp

theorem NF_zero (F S : Ω → ℝ) : μ.NF F S 0 = μ.E F := by
  unfold NF
  simp

theorem NF1_zero (F S : Ω → ℝ) : μ.NF1 F S 0 = μ.E (fun ω => F ω * S ω) := by
  unfold NF1
  simp

theorem NF2_zero (F S : Ω → ℝ) : μ.NF2 F S 0 = μ.E (fun ω => F ω * (S ω) ^ 2) := by
  unfold NF2
  simp

theorem E_tiltLR (S : Ω → ℝ) (ε : ℝ) : μ.E (μ.tiltLR S ε) = 1 := by
  unfold tiltLR E
  have hZne : μ.Z S ε ≠ 0 := (μ.Z_pos S ε).ne'
  calc
    ∑ ω : Ω, μ.p ω * (Real.exp (ε * S ω) / μ.Z S ε)
        = (∑ ω : Ω, μ.p ω * Real.exp (ε * S ω)) / μ.Z S ε := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ => by ring
    _ = μ.Z S ε / μ.Z S ε := rfl
    _ = 1 := div_self hZne

theorem tiltKL_zero (S : Ω → ℝ) : μ.tiltKL S 0 = 0 := by
  unfold tiltKL
  rw [μ.Z_zero]
  simp

theorem deltaU_eq_quot (F S : Ω → ℝ) (B ε : ℝ) :
    μ.deltaU F S B ε = (μ.NF F S ε / μ.Z S ε - μ.E F) - B * μ.tiltKL S ε := by
  unfold deltaU tiltLR NF E
  congr 1
  calc
    ∑ ω : Ω, μ.p ω * (F ω * (Real.exp (ε * S ω) / μ.Z S ε - 1))
        = ∑ ω : Ω, (μ.p ω * (F ω * Real.exp (ε * S ω)) / μ.Z S ε - μ.p ω * F ω) := by
            refine Finset.sum_congr rfl fun ω _ => by ring
    _ = (∑ ω : Ω, μ.p ω * (F ω * Real.exp (ε * S ω))) / μ.Z S ε - ∑ ω : Ω, μ.p ω * F ω := by
            rw [Finset.sum_sub_distrib, Finset.sum_div]

theorem deltaU_zero (F S : Ω → ℝ) (B : ℝ) : μ.deltaU F S B 0 = 0 := by
  rw [μ.deltaU_eq_quot, μ.NF_zero, μ.Z_zero, μ.tiltKL_zero]
  ring

private theorem hasDerivAt_weighted_exp (w S : Ω → ℝ) (ε : ℝ) :
    HasDerivAt (fun t => μ.E (fun ω => w ω * Real.exp (t * S ω)))
      (μ.E (fun ω => w ω * S ω * Real.exp (ε * S ω))) ε := by
  unfold E
  have hsum : HasDerivAt (fun t => ∑ ω : Ω, μ.p ω * (w ω * Real.exp (t * S ω)))
      (∑ ω : Ω, μ.p ω * (w ω * (Real.exp (ε * S ω) * S ω))) ε := by
    refine HasDerivAt.fun_sum fun ω _ => ?_
    have hmul : HasDerivAt (fun t => t * S ω) (S ω) ε := by
      simpa using (hasDerivAt_id ε).mul_const (S ω)
    have hexp : HasDerivAt (fun t => Real.exp (t * S ω)) (Real.exp (ε * S ω) * S ω) ε :=
      hmul.exp
    exact (hexp.const_mul (w ω)).const_mul (μ.p ω)
  refine hsum.congr_deriv ?_
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem hasDerivAt_Z (S : Ω → ℝ) (ε : ℝ) : HasDerivAt (μ.Z S) (μ.Z1 S ε) ε := by
  have h := μ.hasDerivAt_weighted_exp (fun _ => 1) S ε
  have hfun : (fun t => μ.E (fun ω => (1 : ℝ) * Real.exp (t * S ω))) = μ.Z S := by
    funext t; unfold Z; simp
  rw [hfun] at h
  exact h.congr_deriv (by unfold Z1; simp)

theorem hasDerivAt_Z1 (S : Ω → ℝ) (ε : ℝ) : HasDerivAt (μ.Z1 S) (μ.Z2 S ε) ε := by
  have h := μ.hasDerivAt_weighted_exp S S ε
  refine h.congr_deriv ?_
  unfold Z2 E
  refine Finset.sum_congr rfl fun ω _ => by ring

theorem hasDerivAt_NF (F S : Ω → ℝ) (ε : ℝ) : HasDerivAt (μ.NF F S) (μ.NF1 F S ε) ε :=
  μ.hasDerivAt_weighted_exp F S ε

theorem hasDerivAt_NF1 (F S : Ω → ℝ) (ε : ℝ) : HasDerivAt (μ.NF1 F S) (μ.NF2 F S ε) ε := by
  have h := μ.hasDerivAt_weighted_exp (fun ω => F ω * S ω) S ε
  refine h.congr_deriv ?_
  unfold NF2 E
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- First derivative of `tiltKL`: `KL'(ε) = ε * ((Z2(ε)*Z(ε) - Z1(ε)²) / Z(ε)²)`. -/
theorem hasDerivAt_tiltKL (S : Ω → ℝ) (ε : ℝ) :
    HasDerivAt (μ.tiltKL S) (ε * ((μ.Z2 S ε * μ.Z S ε - (μ.Z1 S ε) ^ 2) / (μ.Z S ε) ^ 2)) ε := by
  unfold tiltKL
  have hZne : μ.Z S ε ≠ 0 := (μ.Z_pos S ε).ne'
  have hq : HasDerivAt (fun t => μ.Z1 S t / μ.Z S t)
      ((μ.Z2 S ε * μ.Z S ε - μ.Z1 S ε * μ.Z1 S ε) / (μ.Z S ε) ^ 2) ε :=
    (μ.hasDerivAt_Z1 S ε).div (μ.hasDerivAt_Z S ε) hZne
  have hprod : HasDerivAt (fun t => t * (μ.Z1 S t / μ.Z S t))
      (1 * (μ.Z1 S ε / μ.Z S ε) +
        ε * ((μ.Z2 S ε * μ.Z S ε - μ.Z1 S ε * μ.Z1 S ε) / (μ.Z S ε) ^ 2)) ε :=
    (hasDerivAt_id ε).mul hq
  have hlog : HasDerivAt (fun t => Real.log (μ.Z S t)) (μ.Z1 S ε / μ.Z S ε) ε :=
    (μ.hasDerivAt_Z S ε).log hZne
  refine (hprod.sub hlog).congr_deriv ?_
  ring

/-- First derivative of `ΔU(ε)` for all `ε ∈ ℝ`. -/
theorem hasDerivAt_deltaU (F S : Ω → ℝ) (B ε : ℝ) :
    HasDerivAt (μ.deltaU F S B)
      ((μ.NF1 F S ε * μ.Z S ε - μ.NF F S ε * μ.Z1 S ε) / (μ.Z S ε) ^ 2 -
        B * (ε * ((μ.Z2 S ε * μ.Z S ε - (μ.Z1 S ε) ^ 2) / (μ.Z S ε) ^ 2))) ε := by
  have heq : μ.deltaU F S B = fun t => (μ.NF F S t / μ.Z S t - μ.E F) - B * μ.tiltKL S t := by
    funext t
    exact μ.deltaU_eq_quot F S B t
  rw [heq]
  have hZne : μ.Z S ε ≠ 0 := (μ.Z_pos S ε).ne'
  have hq : HasDerivAt (fun t => μ.NF F S t / μ.Z S t)
      ((μ.NF1 F S ε * μ.Z S ε - μ.NF F S ε * μ.Z1 S ε) / (μ.Z S ε) ^ 2) ε :=
    (μ.hasDerivAt_NF F S ε).div (μ.hasDerivAt_Z S ε) hZne
  have hsub : HasDerivAt (fun t => μ.NF F S t / μ.Z S t - μ.E F)
      ((μ.NF1 F S ε * μ.Z S ε - μ.NF F S ε * μ.Z1 S ε) / (μ.Z S ε) ^ 2) ε := by
    simpa using hq.sub_const (μ.E F)
  exact hsub.sub ((μ.hasDerivAt_tiltKL S ε).const_mul B)

/-- Exact first-order theorem: `ΔU'(0) = E[F * S]` when `E[S] = 0`. -/
theorem hasDerivAt_deltaU_zero {F S : Ω → ℝ} {B : ℝ} (hS : μ.E S = 0) :
    HasDerivAt (μ.deltaU F S B) (μ.E (fun ω => F ω * S ω)) 0 := by
  refine (μ.hasDerivAt_deltaU F S B 0).congr_deriv ?_
  rw [μ.Z_zero, μ.Z1_zero, μ.NF1_zero, hS]
  ring

/-- Closed-form derivative function `ΔU'(ε)`. -/
noncomputable def deltaU1 (F S : Ω → ℝ) (B ε : ℝ) : ℝ :=
  (μ.NF1 F S ε * μ.Z S ε - μ.NF F S ε * μ.Z1 S ε) / (μ.Z S ε) ^ 2 -
    B * (ε * ((μ.Z2 S ε * μ.Z S ε - (μ.Z1 S ε) ^ 2) / (μ.Z S ε) ^ 2))

theorem hasDerivAt_deltaU_eq_deltaU1 (F S : Ω → ℝ) (B ε : ℝ) :
    HasDerivAt (μ.deltaU F S B) (μ.deltaU1 F S B ε) ε :=
  μ.hasDerivAt_deltaU F S B ε

/-- Exact second-order curvature theorem (analytic `HasDerivAt` of `ΔU'` at `ε = 0`):
For any contract `F` with `E[F] = B` and any centered score `S` with `E[S] = 0`,
`ΔU''(0) = E[F * S²] - 2 * B * Var(S)`. -/
theorem hasDerivAt_deltaU1_zero {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hS : μ.E S = 0) :
    HasDerivAt (μ.deltaU1 F S B)
      (μ.E (fun ω => F ω * (S ω) ^ 2) - 2 * B * μ.Var S) 0 := by
  unfold deltaU1
  have hZ0 : μ.Z S 0 = 1 := μ.Z_zero S
  have hZ10 : μ.Z1 S 0 = 0 := by rw [μ.Z1_zero, hS]
  have hZ20 : μ.Z2 S 0 = μ.Var S := by rw [μ.Z2_zero, μ.Var_eq_E_sq_of_centered hS]
  have hNF0 : μ.NF F S 0 = B := by rw [μ.NF_zero, hB]
  have hNF20 : μ.NF2 F S 0 = μ.E (fun ω => F ω * (S ω) ^ 2) := μ.NF2_zero F S
  have hZne : μ.Z S 0 ≠ 0 := by rw [hZ0]; norm_num
  have hZsq_ne : (μ.Z S 0) ^ 2 ≠ 0 := pow_ne_zero 2 hZne
  have hnum : HasDerivAt (fun t => μ.NF1 F S t * μ.Z S t - μ.NF F S t * μ.Z1 S t)
      ((μ.NF2 F S 0 * μ.Z S 0 + μ.NF1 F S 0 * μ.Z1 S 0) -
        (μ.NF1 F S 0 * μ.Z1 S 0 + μ.NF F S 0 * μ.Z2 S 0)) 0 :=
    ((μ.hasDerivAt_NF1 F S 0).mul (μ.hasDerivAt_Z S 0)).sub
      ((μ.hasDerivAt_NF F S 0).mul (μ.hasDerivAt_Z1 S 0))
  have hden : HasDerivAt (fun t => (μ.Z S t) ^ 2) (2 * μ.Z S 0 * μ.Z1 S 0) 0 := by
    have hp := (μ.hasDerivAt_Z S 0).mul (μ.hasDerivAt_Z S 0)
    have hfun : μ.Z S * μ.Z S = (fun t => (μ.Z S t) ^ 2) := by
      funext t; simp [sq]
    rw [hfun] at hp
    exact hp.congr_deriv (by ring)
  have hterm1 : HasDerivAt
      (fun t => (μ.NF1 F S t * μ.Z S t - μ.NF F S t * μ.Z1 S t) / (μ.Z S t) ^ 2)
      ((((μ.NF2 F S 0 * μ.Z S 0 + μ.NF1 F S 0 * μ.Z1 S 0) -
          (μ.NF1 F S 0 * μ.Z1 S 0 + μ.NF F S 0 * μ.Z2 S 0)) * (μ.Z S 0) ^ 2 -
        (μ.NF1 F S 0 * μ.Z S 0 - μ.NF F S 0 * μ.Z1 S 0) * (2 * μ.Z S 0 * μ.Z1 S 0)) /
        ((μ.Z S 0) ^ 2) ^ 2) 0 :=
    hnum.div hden hZsq_ne
  -- Differentiate `g(t) = (Z2(t)*Z(t) - Z1(t)²) / Z(t)²` at `t = 0` directly via product rule.
  have hdZ2 : HasDerivAt (μ.Z2 S)
      (μ.E (fun ω => (S ω) ^ 2 * S ω * Real.exp (0 * S ω))) 0 :=
    μ.hasDerivAt_weighted_exp (fun ω => (S ω) ^ 2) S 0
  have hdZ1sq : HasDerivAt (fun t => (μ.Z1 S t) ^ 2) (2 * μ.Z1 S 0 * μ.Z2 S 0) 0 := by
    have hp := (μ.hasDerivAt_Z1 S 0).mul (μ.hasDerivAt_Z1 S 0)
    have hfun : μ.Z1 S * μ.Z1 S = (fun t => (μ.Z1 S t) ^ 2) := by
      funext t; simp [sq]
    rw [hfun] at hp
    exact hp.congr_deriv (by ring)
  have hg_deriv :=
    (((hdZ2.mul (μ.hasDerivAt_Z S 0)).sub hdZ1sq).div hden hZsq_ne)
  have hmul0 : HasDerivAt
      (fun t => t * ((μ.Z2 S t * μ.Z S t - (μ.Z1 S t) ^ 2) / (μ.Z S t) ^ 2))
      ((μ.Z2 S 0 * μ.Z S 0 - (μ.Z1 S 0) ^ 2) / (μ.Z S 0) ^ 2) 0 := by
    have hp := (hasDerivAt_id (0 : ℝ)).mul hg_deriv
    refine hp.congr_deriv ?_
    change 1 * ((μ.Z2 S 0 * μ.Z S 0 - (μ.Z1 S 0) ^ 2) / (μ.Z S 0) ^ 2) + 0 * _ = _
    ring
  have hterm2 := hmul0.const_mul B
  refine (hterm1.sub hterm2).congr_deriv ?_
  rw [hZ0, hZ10, hZ20, hNF0, hNF20]
  ring

/-- Convenience alias for the exact second-order curvature value `ΔU''(0)`. -/
noncomputable def deltaU2 (F S : Ω → ℝ) (B : ℝ) : ℝ :=
  μ.E (fun ω => F ω * (S ω) ^ 2) - 2 * B * μ.Var S

theorem deltaU2_eq_deriv2 {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hS : μ.E S = 0) :
    deriv (deriv (μ.deltaU F S B)) 0 = μ.deltaU2 F S B := by
  have h1 : deriv (μ.deltaU F S B) = μ.deltaU1 F S B := by
    funext ε
    exact (μ.hasDerivAt_deltaU_eq_deltaU1 F S B ε).deriv
  rw [h1]
  exact (μ.hasDerivAt_deltaU1_zero hB hS).deriv

/-! ## Section 2: Exact Strict-Positivity Equivalence (`s2Ratio > 2`) -/

/-- General budget-normalized weighted conditional second-moment ratio
`R_{S²}(F, S) = (E[F * S²] / E[F]) / Var(S)`. -/
noncomputable def s2Ratio (F S : Ω → ℝ) : ℝ :=
  (μ.E (fun ω => F ω * (S ω) ^ 2) / μ.E F) / μ.Var S

/-- Exact factorization `ΔU''(0) = B * Var(S) * (R_{S²}(F, S) - 2)`. -/
theorem deltaU2_eq_mul_s2Ratio_sub_two {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hB_pos : 0 < B) (hVar_pos : 0 < μ.Var S) :
    μ.deltaU2 F S B = B * μ.Var S * (μ.s2Ratio F S - 2) := by
  unfold deltaU2 s2Ratio
  rw [hB]
  have hBne : B ≠ 0 := hB_pos.ne'
  have hVne : μ.Var S ≠ 0 := hVar_pos.ne'
  field_simp [hBne, hVne]

/-- **Main Strict-Positivity Equivalence**: `ΔU''(0) > 0 ↔ R_{S²}(F, S) > 2`. -/
theorem deltaU2_pos_iff_s2Ratio_gt_two {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hB_pos : 0 < B) (hVar_pos : 0 < μ.Var S) :
    0 < μ.deltaU2 F S B ↔ 2 < μ.s2Ratio F S := by
  rw [μ.deltaU2_eq_mul_s2Ratio_sub_two hB hB_pos hVar_pos]
  have hBV : 0 < B * μ.Var S := mul_pos hB_pos hVar_pos
  constructor
  · intro h
    have : 0 < μ.s2Ratio F S - 2 := (mul_pos_iff_of_pos_left hBV).mp h
    linarith
  · intro h
    exact mul_pos hBV (by linarith)

/-- Nonnegativity equivalence: `ΔU''(0) ≥ 0 ↔ R_{S²}(F, S) ≥ 2`. -/
theorem deltaU2_nonneg_iff_s2Ratio_ge_two {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hB_pos : 0 < B) (hVar_pos : 0 < μ.Var S) :
    0 ≤ μ.deltaU2 F S B ↔ 2 ≤ μ.s2Ratio F S := by
  rw [μ.deltaU2_eq_mul_s2Ratio_sub_two hB hB_pos hVar_pos]
  have hBV : 0 < B * μ.Var S := mul_pos hB_pos hVar_pos
  constructor
  · intro h
    have : 0 ≤ μ.s2Ratio F S - 2 := by nlinarith
    linarith
  · intro h
    exact mul_nonneg hBV.le (by linarith)

/-- Negative-curvature equivalence: `ΔU''(0) < 0 ↔ R_{S²}(F, S) < 2`. -/
theorem deltaU2_neg_iff_s2Ratio_lt_two {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hB_pos : 0 < B) (hVar_pos : 0 < μ.Var S) :
    μ.deltaU2 F S B < 0 ↔ μ.s2Ratio F S < 2 := by
  rw [μ.deltaU2_eq_mul_s2Ratio_sub_two hB hB_pos hVar_pos]
  have hBV : 0 < B * μ.Var S := mul_pos hB_pos hVar_pos
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_neg_of_pos_of_neg hBV (by linarith)

/-- Boundary equivalence: `ΔU''(0) = 0 ↔ R_{S²}(F, S) = 2`. -/
theorem deltaU2_eq_zero_iff_s2Ratio_eq_two {F S : Ω → ℝ} {B : ℝ}
    (hB : μ.E F = B) (hB_pos : 0 < B) (hVar_pos : 0 < μ.Var S) :
    μ.deltaU2 F S B = 0 ↔ μ.s2Ratio F S = 2 := by
  rw [μ.deltaU2_eq_mul_s2Ratio_sub_two hB hB_pos hVar_pos]
  have hBV : B * μ.Var S ≠ 0 := (mul_pos hB_pos hVar_pos).ne'
  constructor
  · intro h
    have hsub : μ.s2Ratio F S - 2 = 0 := (mul_eq_zero.mp h).resolve_left hBV
    linarith
  · intro h
    rw [h]
    ring

/-! ## Section 3: Exact Budget-Normalized Ratio Equivalence (Step / Sigmoid / Clipped-Exp) -/

/-- Step contract shape `g_step(w) = 1_{w > κ}`. -/
noncomputable def gStep (κ w : ℝ) : ℝ :=
  if κ < w then 1 else 0

/-- Sigmoid contract shape `g_sigmoid(w) = 1 / (1 + exp(-γ(w - κ)))`. -/
noncomputable def gSigmoid (γ κ w : ℝ) : ℝ :=
  1 / (1 + Real.exp (-γ * (w - κ)))

/-- Clipped-exponential contract shape `g_clipped(w) = min(1, exp(γ(w - κ)))`. -/
noncomputable def gClippedExp (γ κ w : ℝ) : ℝ :=
  min 1 (Real.exp (γ * (w - κ)))

theorem gStep_nonneg (κ w : ℝ) : 0 ≤ gStep κ w := by
  unfold gStep
  split_ifs <;> norm_num

theorem gStep_le_one (κ w : ℝ) : gStep κ w ≤ 1 := by
  unfold gStep
  split_ifs <;> norm_num

theorem gSigmoid_pos (γ κ w : ℝ) : 0 < gSigmoid γ κ w := by
  unfold gSigmoid
  positivity

theorem gSigmoid_lt_one (γ κ w : ℝ) : gSigmoid γ κ w < 1 := by
  unfold gSigmoid
  have hpos : 0 < Real.exp (-γ * (w - κ)) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

theorem gClippedExp_pos (γ κ w : ℝ) : 0 < gClippedExp γ κ w := by
  unfold gClippedExp
  exact lt_min (by norm_num) (Real.exp_pos _)

theorem gClippedExp_le_one (γ κ w : ℝ) : gClippedExp γ κ w ≤ 1 :=
  min_le_left _ _

omit [Fintype Ω] in
/-- Any scaled contract `F = z • (g ∘ W)` with `0 ≤ g ≤ 1` and `z ≥ 0` satisfies `0 ≤ F ≤ z`. -/
theorem scaled_contract_bounds {g : ℝ → ℝ} {W : Ω → ℝ} {z : ℝ}
    (hz : 0 ≤ z) (hg0 : ∀ w, 0 ≤ g w) (hg1 : ∀ w, g w ≤ 1) (ω : Ω) :
    0 ≤ z * g (W ω) ∧ z * g (W ω) ≤ z :=
  ⟨mul_nonneg hz (hg0 (W ω)), mul_le_of_le_one_right hz (hg1 (W ω))⟩

/-- Exact scale invariance of the budget-normalized ratio under multiplying `g` by any `z > 0`. -/
theorem s2Ratio_smul {G S : Ω → ℝ} {z : ℝ} (hz : 0 < z) :
    μ.s2Ratio (fun ω => z * G ω) S = μ.s2Ratio G S := by
  unfold s2Ratio
  have hnum : μ.E (fun ω => (z * G ω) * (S ω) ^ 2) = z * μ.E (fun ω => G ω * (S ω) ^ 2) := by
    have : (fun ω => (z * G ω) * (S ω) ^ 2) = (fun ω => z * (G ω * (S ω) ^ 2)) := by
      funext ω; ring
    rw [this, μ.E_smul]
  have hden : μ.E (fun ω => z * G ω) = z * μ.E G := μ.E_smul z G
  rw [hnum, hden, mul_div_mul_left _ _ hz.ne']

/-- Exact scale invariance of first-order orthogonality `E[F * S] = 0 ↔ E[G * S] = 0`. -/
theorem firstOrder_zero_smul_iff {G S : Ω → ℝ} {z : ℝ} (hz : 0 < z) :
    μ.E (fun ω => (z * G ω) * S ω) = 0 ↔ μ.E (fun ω => G ω * S ω) = 0 := by
  have : (fun ω => (z * G ω) * S ω) = (fun ω => z * (G ω * S ω)) := by
    funext ω; ring
  rw [this, μ.E_smul, mul_eq_zero]
  simp [hz.ne']

/-- Budget calibration identity for `z = B / E[G]`. -/
theorem E_budget_calibrated {G : Ω → ℝ} {B : ℝ} (hG : 0 < μ.E G) :
    μ.E (fun ω => (B / μ.E G) * G ω) = B := by
  rw [μ.E_smul]
  field_simp [hG.ne']

/-- **General Budget-Normalized Equivalence**: for ANY contract shape `G` with `E[G] > 0`
calibrated to budget `B > 0` by `z = B / E[G]`,
`ΔU''(0) > 0 ↔ s2Ratio(G, S) > 2` (completely independent of the multiplier `z`). -/
theorem budget_normalized_pos_iff {G S : Ω → ℝ} {B : ℝ}
    (hB_pos : 0 < B) (hG_pos : 0 < μ.E G) (hVar_pos : 0 < μ.Var S) :
    0 < μ.deltaU2 (fun ω => (B / μ.E G) * G ω) S B ↔ 2 < μ.s2Ratio G S := by
  have hcal : μ.E (fun ω => (B / μ.E G) * G ω) = B := μ.E_budget_calibrated hG_pos
  have hz : 0 < B / μ.E G := div_pos hB_pos hG_pos
  rw [μ.deltaU2_pos_iff_s2Ratio_gt_two hcal hB_pos hVar_pos, μ.s2Ratio_smul hz]

/-- Conditional second moment given the step event `{W > κ}`:
`E[S² | W > κ] = E[1_{W > κ} * S²] / P(W > κ)`. -/
noncomputable def condS2Step (W S : Ω → ℝ) (κ : ℝ) : ℝ :=
  μ.E (fun ω => gStep κ (W ω) * (S ω) ^ 2) / μ.E (fun ω => gStep κ (W ω))

/-- Step contract specialization: `s2Ratio(z • 1_{W > κ}, S) = E[S² | W > κ] / Var(S)`. -/
theorem step_s2Ratio_eq_condS2 {W S : Ω → ℝ} {κ z : ℝ} (hz : 0 < z) :
    μ.s2Ratio (fun ω => z * gStep κ (W ω)) S = μ.condS2Step W S κ / μ.Var S := by
  rw [μ.s2Ratio_smul hz]
  rfl

/-- Exact step-contract equivalence: `ΔU''(0) > 0 ↔ E[S² | W > κ] / Var(S) > 2`. -/
theorem step_deltaU2_pos_iff {W S : Ω → ℝ} {κ B : ℝ}
    (hB_pos : 0 < B) (hp0 : 0 < μ.E (fun ω => gStep κ (W ω))) (hVar_pos : 0 < μ.Var S) :
    0 < μ.deltaU2 (fun ω => (B / μ.E (fun ω => gStep κ (W ω))) * gStep κ (W ω)) S B ↔
      2 < μ.condS2Step W S κ / μ.Var S :=
  μ.budget_normalized_pos_iff hB_pos hp0 hVar_pos

/-- Exact sigmoid-contract equivalence (`γ > 0`): `ΔU''(0) > 0 ↔ s2Ratio(gSigmoid γ κ ∘ W, S) > 2`. -/
theorem sigmoid_deltaU2_pos_iff {W S : Ω → ℝ} {γ κ B : ℝ}
    (hB_pos : 0 < B) (hVar_pos : 0 < μ.Var S) :
    0 < μ.deltaU2 (fun ω => (B / μ.E (fun ω => gSigmoid γ κ (W ω))) * gSigmoid γ κ (W ω)) S B ↔
      2 < μ.s2Ratio (fun ω => gSigmoid γ κ (W ω)) S := by
  have hpos_p : ∃ ω₀ : Ω, 0 < μ.p ω₀ := by
    by_contra hall
    push Not at hall
    have hz : ∑ ω : Ω, μ.p ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hall ω) (μ.p_nonneg ω)
    linarith [μ.sum_p]
  rcases hpos_p with ⟨ω₀, hp₀⟩
  exact μ.budget_normalized_pos_iff hB_pos
    (μ.E_pos_of_nonneg_of_exists_pos (fun ω => (gSigmoid_pos γ κ (W ω)).le) hp₀
      (gSigmoid_pos γ κ (W ω₀)))
    hVar_pos

/-- Exact clipped-exp contract equivalence (`γ > 0`): `ΔU''(0) > 0 ↔ s2Ratio(gClippedExp γ κ ∘ W, S) > 2`. -/
theorem clippedExp_deltaU2_pos_iff {W S : Ω → ℝ} {γ κ B : ℝ}
    (hB_pos : 0 < B) (hVar_pos : 0 < μ.Var S) :
    0 < μ.deltaU2 (fun ω => (B / μ.E (fun ω => gClippedExp γ κ (W ω))) * gClippedExp γ κ (W ω)) S B ↔
      2 < μ.s2Ratio (fun ω => gClippedExp γ κ (W ω)) S := by
  have hpos_p : ∃ ω₀ : Ω, 0 < μ.p ω₀ := by
    by_contra hall
    push Not at hall
    have hz : ∑ ω : Ω, μ.p ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hall ω) (μ.p_nonneg ω)
    linarith [μ.sum_p]
  rcases hpos_p with ⟨ω₀, hp₀⟩
  exact μ.budget_normalized_pos_iff hB_pos
    (μ.E_pos_of_nonneg_of_exists_pos (fun ω => (gClippedExp_pos γ κ (W ω)).le) hp₀
      (gClippedExp_pos γ κ (W ω₀)))
    hVar_pos

end ProbDist

/-! ## Section 4: Exact Witness 5 Rational Witnesses & Semantic Finite-Space Witnesses -/

/-- Exact rational lower endpoint of the Wave 90 Witness 5 `S2_ratio` envelope: `825 / 100 = 8.25`. -/
def w5RatioMin : ℚ := 825 / 100

/-- Exact rational upper endpoint of the Wave 90 Witness 5 `S2_ratio` envelope: `7726 / 100 = 77.26`. -/
def w5RatioMax : ℚ := 7726 / 100

theorem w5RatioMin_gt_two : (2 : ℚ) < w5RatioMin := by
  unfold w5RatioMin
  norm_num

theorem w5RatioMax_gt_two : (2 : ℚ) < w5RatioMax := by
  unfold w5RatioMax
  norm_num

theorem w5RatioMin_margin : w5RatioMin - 2 = 625 / 100 := by
  unfold w5RatioMin
  norm_num

theorem w5RatioMax_margin : w5RatioMax - 2 = 7526 / 100 := by
  unfold w5RatioMax
  norm_num

theorem w5Ratio_interval_gt_two {R : ℝ} (hlo : (825 / 100 : ℝ) ≤ R) : 2 < R := by
  linarith

theorem w5Ratio_interval_deltaU2_pos {B VarS R : ℝ}
    (hB : 0 < B) (hV : 0 < VarS) (hlo : (825 / 100 : ℝ) ≤ R) :
    0 < B * VarS * (R - 2) :=
  mul_pos (mul_pos hB hV) (by linarith)

/-- Exact Witness 5 budget rational upper bound `B_W5_hi = 0.069676863`. -/
def bW5Hi : ℚ := 69676863 / 1000000000

/-- All four Wave 90 `K = 4` contracts (`z_4*`) are strictly below `1 / B_W5`. -/
theorem w5_k4_step_lt_invB : (968809511 / 100000000 : ℚ) < 1 / bW5Hi := by
  unfold bW5Hi
  norm_num

theorem w5_k4_laplace_lt_invB : (963751526 / 100000000 : ℚ) < 1 / bW5Hi := by
  unfold bW5Hi
  norm_num

theorem w5_k4_sigmoid_lt_invB : (1012827588 / 100000000 : ℚ) < 1 / bW5Hi := by
  unfold bW5Hi
  norm_num

theorem w5_k4_clippedExp_lt_invB : (1058823697 / 100000000 : ℚ) < 1 / bW5Hi := by
  unfold bW5Hi
  norm_num

/-! ### Semantic 3-Point Probability Space Witnesses (Realizing Exact `R_{S²}` Values) -/

/-- Symmetric 3-point probability distribution parameterized by tail mass `p0 ∈ [0, 1]`:
`p = (p0 / 2, 1 - p0, p0 / 2)` on `Fin 3`. -/
noncomputable def sym3Dist (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) : ProbDist (Fin 3) where
  p := ![p0 / 2, 1 - p0, p0 / 2]
  p_nonneg := by
    intro ω
    fin_cases ω <;> simp <;> linarith
  sum_p := by
    rw [Fin.sum_univ_three]
    simp
    ring

/-- Centered odd score `S = (1, 0, -1)` on `Fin 3`. -/
def sym3Score : Fin 3 → ℝ := ![1, 0, -1]

/-- Step signal `W = (1, 0, 1)` so `{W > 1/2} = {0, 2}` has probability `p0`. -/
def sym3W : Fin 3 → ℝ := ![1, 0, 1]

theorem sym3_E_score (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    (sym3Dist p0 h0 h1).E sym3Score = 0 := by
  unfold ProbDist.E sym3Dist sym3Score
  rw [Fin.sum_univ_three]
  simp

theorem sym3_Var_score (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    (sym3Dist p0 h0 h1).Var sym3Score = p0 := by
  rw [(sym3Dist p0 h0 h1).Var_eq_E_sq_of_centered (sym3_E_score p0 h0 h1)]
  unfold ProbDist.E sym3Dist sym3Score
  rw [Fin.sum_univ_three]
  simp

theorem sym3_p0_step (p0 : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    (sym3Dist p0 h0 h1).E (fun ω => ProbDist.gStep (1 / 2) (sym3W ω)) = p0 := by
  unfold ProbDist.E sym3Dist sym3W ProbDist.gStep
  rw [Fin.sum_univ_three]
  norm_num

theorem sym3_firstOrder_zero (p0 z : ℝ) (h0 : 0 ≤ p0) (h1 : p0 ≤ 1) :
    (sym3Dist p0 h0 h1).E (fun ω => (z * ProbDist.gStep (1 / 2) (sym3W ω)) * sym3Score ω) = 0 := by
  unfold ProbDist.E sym3Dist sym3W sym3Score ProbDist.gStep
  rw [Fin.sum_univ_three]
  norm_num

theorem sym3_s2Ratio_eq_inv_p0 {p0 : ℝ} (h0 : 0 < p0) (h1 : p0 ≤ 1) :
    (sym3Dist p0 h0.le h1).condS2Step sym3W sym3Score (1 / 2) /
      (sym3Dist p0 h0.le h1).Var sym3Score = 1 / p0 := by
  unfold ProbDist.condS2Step
  rw [sym3_p0_step p0 h0.le h1, sym3_Var_score p0 h0.le h1]
  have hnum : (sym3Dist p0 h0.le h1).E
      (fun ω => ProbDist.gStep (1 / 2) (sym3W ω) * (sym3Score ω) ^ 2) = p0 := by
    unfold ProbDist.E sym3Dist sym3W sym3Score ProbDist.gStep
    rw [Fin.sum_univ_three]
    norm_num
  rw [hnum, div_self h0.ne']

/-- **Semantic Witness A (Witness 5 minimum pocket)**:
Realizes `E[S] = 0`, exact first-order cancellation `ΔU'(0) = 0`, exact `R_{S²} = 825 / 100 > 2`,
and strictly positive second-order curvature `ΔU''(0) > 0`. -/
theorem witness_s2Ratio_825_100 {B : ℝ} (hB : 0 < B) :
    let p0 : ℝ := 100 / 825
    let μ := sym3Dist p0 (by norm_num) (by norm_num)
    let F : Fin 3 → ℝ := fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)
    μ.E sym3Score = 0 ∧
      μ.E (fun ω => F ω * sym3Score ω) = 0 ∧
      μ.s2Ratio F sym3Score = 825 / 100 ∧
      2 < μ.s2Ratio F sym3Score ∧
      0 < μ.deltaU2 F sym3Score B := by
  intro p0 μ F
  have hp0_pos : 0 < p0 := by norm_num [p0]
  have hp0_le1 : p0 ≤ 1 := by norm_num [p0]
  have hE_S : μ.E sym3Score = 0 := sym3_E_score p0 hp0_pos.le hp0_le1
  have hE_1 : μ.E (fun ω => F ω * sym3Score ω) = 0 :=
    sym3_firstOrder_zero p0 (B / p0) hp0_pos.le hp0_le1
  have hrat : μ.s2Ratio F sym3Score = 825 / 100 := by
    rw [μ.step_s2Ratio_eq_condS2 (div_pos hB hp0_pos), sym3_s2Ratio_eq_inv_p0 hp0_pos hp0_le1]
    norm_num [p0]
  have hgt : 2 < μ.s2Ratio F sym3Score := by rw [hrat]; norm_num
  have hstep_pos : 0 < μ.E (fun ω => ProbDist.gStep (1 / 2) (sym3W ω)) := by
    rw [sym3_p0_step p0 hp0_pos.le hp0_le1]; exact hp0_pos
  have hcal : μ.E F = B := by
    change μ.E (fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)) = B
    rw [μ.E_smul, sym3_p0_step p0 hp0_pos.le hp0_le1]
    field_simp [hp0_pos.ne']
  have hVar_pos : 0 < μ.Var sym3Score := by
    rw [sym3_Var_score p0 hp0_pos.le hp0_le1]; exact hp0_pos
  have hU2 : 0 < μ.deltaU2 F sym3Score B :=
    (μ.deltaU2_pos_iff_s2Ratio_gt_two hcal hB hVar_pos).mpr hgt
  exact ⟨hE_S, hE_1, hrat, hgt, hU2⟩

/-- **Semantic Witness B (Witness 5 maximum pocket)**:
Realizes `E[S] = 0`, exact first-order cancellation `ΔU'(0) = 0`, exact `R_{S²} = 7726 / 100 > 2`,
and strictly positive second-order curvature `ΔU''(0) > 0`. -/
theorem witness_s2Ratio_7726_100 {B : ℝ} (hB : 0 < B) :
    let p0 : ℝ := 100 / 7726
    let μ := sym3Dist p0 (by norm_num) (by norm_num)
    let F : Fin 3 → ℝ := fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)
    μ.E sym3Score = 0 ∧
      μ.E (fun ω => F ω * sym3Score ω) = 0 ∧
      μ.s2Ratio F sym3Score = 7726 / 100 ∧
      2 < μ.s2Ratio F sym3Score ∧
      0 < μ.deltaU2 F sym3Score B := by
  intro p0 μ F
  have hp0_pos : 0 < p0 := by norm_num [p0]
  have hp0_le1 : p0 ≤ 1 := by norm_num [p0]
  have hE_S : μ.E sym3Score = 0 := sym3_E_score p0 hp0_pos.le hp0_le1
  have hE_1 : μ.E (fun ω => F ω * sym3Score ω) = 0 :=
    sym3_firstOrder_zero p0 (B / p0) hp0_pos.le hp0_le1
  have hrat : μ.s2Ratio F sym3Score = 7726 / 100 := by
    rw [μ.step_s2Ratio_eq_condS2 (div_pos hB hp0_pos), sym3_s2Ratio_eq_inv_p0 hp0_pos hp0_le1]
    norm_num [p0]
  have hgt : 2 < μ.s2Ratio F sym3Score := by rw [hrat]; norm_num
  have hcal : μ.E F = B := by
    change μ.E (fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)) = B
    rw [μ.E_smul, sym3_p0_step p0 hp0_pos.le hp0_le1]
    field_simp [hp0_pos.ne']
  have hVar_pos : 0 < μ.Var sym3Score := by
    rw [sym3_Var_score p0 hp0_pos.le hp0_le1]; exact hp0_pos
  have hU2 : 0 < μ.deltaU2 F sym3Score B :=
    (μ.deltaU2_pos_iff_s2Ratio_gt_two hcal hB hVar_pos).mpr hgt
  exact ⟨hE_S, hE_1, hrat, hgt, hU2⟩

/-- **Semantic Witness C (Exact threshold boundary)**:
Realizes `R_{S²} = 2` and `ΔU''(0) = 0` identically. -/
theorem witness_s2Ratio_boundary_two {B : ℝ} (hB : 0 < B) :
    let p0 : ℝ := 1 / 2
    let μ := sym3Dist p0 (by norm_num) (by norm_num)
    let F : Fin 3 → ℝ := fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)
    μ.s2Ratio F sym3Score = 2 ∧ μ.deltaU2 F sym3Score B = 0 := by
  intro p0 μ F
  have hp0_pos : 0 < p0 := by norm_num [p0]
  have hp0_le1 : p0 ≤ 1 := by norm_num [p0]
  have hrat : μ.s2Ratio F sym3Score = 2 := by
    rw [μ.step_s2Ratio_eq_condS2 (div_pos hB hp0_pos), sym3_s2Ratio_eq_inv_p0 hp0_pos hp0_le1]
    norm_num [p0]
  have hcal : μ.E F = B := by
    change μ.E (fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)) = B
    rw [μ.E_smul, sym3_p0_step p0 hp0_pos.le hp0_le1]
    field_simp [hp0_pos.ne']
  have hVar_pos : 0 < μ.Var sym3Score := by
    rw [sym3_Var_score p0 hp0_pos.le hp0_le1]; exact hp0_pos
  have hU2 : μ.deltaU2 F sym3Score B = 0 :=
    (μ.deltaU2_eq_zero_iff_s2Ratio_eq_two hcal hB hVar_pos).mpr hrat
  exact ⟨hrat, hU2⟩

/-- **Semantic Witness D (Strictly negative curvature below threshold)**:
Realizes `R_{S²} = 3 / 2 < 2` and `ΔU''(0) < 0` strictly (proving threshold `2` is sharp). -/
theorem witness_s2Ratio_below_two {B : ℝ} (hB : 0 < B) :
    let p0 : ℝ := 2 / 3
    let μ := sym3Dist p0 (by norm_num) (by norm_num)
    let F : Fin 3 → ℝ := fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)
    μ.s2Ratio F sym3Score = 3 / 2 ∧ μ.deltaU2 F sym3Score B < 0 := by
  intro p0 μ F
  have hp0_pos : 0 < p0 := by norm_num [p0]
  have hp0_le1 : p0 ≤ 1 := by norm_num [p0]
  have hrat : μ.s2Ratio F sym3Score = 3 / 2 := by
    rw [μ.step_s2Ratio_eq_condS2 (div_pos hB hp0_pos), sym3_s2Ratio_eq_inv_p0 hp0_pos hp0_le1]
    norm_num [p0]
  have hlt : μ.s2Ratio F sym3Score < 2 := by rw [hrat]; norm_num
  have hcal : μ.E F = B := by
    change μ.E (fun ω => (B / p0) * ProbDist.gStep (1 / 2) (sym3W ω)) = B
    rw [μ.E_smul, sym3_p0_step p0 hp0_pos.le hp0_le1]
    field_simp [hp0_pos.ne']
  have hVar_pos : 0 < μ.Var sym3Score := by
    rw [sym3_Var_score p0 hp0_pos.le hp0_le1]; exact hp0_pos
  have hU2 : μ.deltaU2 F sym3Score B < 0 :=
    (μ.deltaU2_neg_iff_s2Ratio_lt_two hcal hB hVar_pos).mpr hlt
  exact ⟨hrat, hU2⟩

/-! ## Section 5: Complete `#print axioms` Audit for Every Theorem and Lemma -/

#print axioms ProbDist.E_const
#print axioms ProbDist.E_add
#print axioms ProbDist.E_sub
#print axioms ProbDist.E_smul
#print axioms ProbDist.E_nonneg
#print axioms ProbDist.E_pos_of_nonneg_of_exists_pos
#print axioms ProbDist.Var_eq_E_sq_of_centered
#print axioms ProbDist.Var_nonneg
#print axioms ProbDist.deltaU2_cov_eq_efs2_sub
#print axioms ProbDist.deltaU2_algebraic_identity
#print axioms ProbDist.Z_pos
#print axioms ProbDist.Z_zero
#print axioms ProbDist.Z1_zero
#print axioms ProbDist.Z2_zero
#print axioms ProbDist.NF_zero
#print axioms ProbDist.NF1_zero
#print axioms ProbDist.NF2_zero
#print axioms ProbDist.E_tiltLR
#print axioms ProbDist.tiltKL_zero
#print axioms ProbDist.deltaU_eq_quot
#print axioms ProbDist.deltaU_zero
#print axioms ProbDist.hasDerivAt_Z
#print axioms ProbDist.hasDerivAt_Z1
#print axioms ProbDist.hasDerivAt_NF
#print axioms ProbDist.hasDerivAt_NF1
#print axioms ProbDist.hasDerivAt_tiltKL
#print axioms ProbDist.hasDerivAt_deltaU
#print axioms ProbDist.hasDerivAt_deltaU_zero
#print axioms ProbDist.hasDerivAt_deltaU_eq_deltaU1
#print axioms ProbDist.hasDerivAt_deltaU1_zero
#print axioms ProbDist.deltaU2_eq_deriv2
#print axioms ProbDist.deltaU2_eq_mul_s2Ratio_sub_two
#print axioms ProbDist.deltaU2_pos_iff_s2Ratio_gt_two
#print axioms ProbDist.deltaU2_nonneg_iff_s2Ratio_ge_two
#print axioms ProbDist.deltaU2_neg_iff_s2Ratio_lt_two
#print axioms ProbDist.deltaU2_eq_zero_iff_s2Ratio_eq_two
#print axioms ProbDist.gStep_nonneg
#print axioms ProbDist.gStep_le_one
#print axioms ProbDist.gSigmoid_pos
#print axioms ProbDist.gSigmoid_lt_one
#print axioms ProbDist.gClippedExp_pos
#print axioms ProbDist.gClippedExp_le_one
#print axioms ProbDist.scaled_contract_bounds
#print axioms ProbDist.s2Ratio_smul
#print axioms ProbDist.firstOrder_zero_smul_iff
#print axioms ProbDist.E_budget_calibrated
#print axioms ProbDist.budget_normalized_pos_iff
#print axioms ProbDist.step_s2Ratio_eq_condS2
#print axioms ProbDist.step_deltaU2_pos_iff
#print axioms ProbDist.sigmoid_deltaU2_pos_iff
#print axioms ProbDist.clippedExp_deltaU2_pos_iff
#print axioms w5RatioMin_gt_two
#print axioms w5RatioMax_gt_two
#print axioms w5RatioMin_margin
#print axioms w5RatioMax_margin
#print axioms w5Ratio_interval_gt_two
#print axioms w5Ratio_interval_deltaU2_pos
#print axioms w5_k4_step_lt_invB
#print axioms w5_k4_laplace_lt_invB
#print axioms w5_k4_sigmoid_lt_invB
#print axioms w5_k4_clippedExp_lt_invB
#print axioms sym3_E_score
#print axioms sym3_Var_score
#print axioms sym3_p0_step
#print axioms sym3_firstOrder_zero
#print axioms sym3_s2Ratio_eq_inv_p0
#print axioms witness_s2Ratio_825_100
#print axioms witness_s2Ratio_7726_100
#print axioms witness_s2Ratio_boundary_two
#print axioms witness_s2Ratio_below_two

end Fama.SecondOrderPocket
