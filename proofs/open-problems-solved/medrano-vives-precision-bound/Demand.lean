import Mathlib

/-!
# Medrano and Vives (2001): Uniform Upper Bound & Existence (stated in Proposition A1, proof on request) for Demand Schedules (`0 < μ ≤ 1`)

Lean 4 formalization of the **demand-schedules** preopening model:
- L. A. Medrano & X. Vives, "Strategic Behavior and Price Discovery",
  *RAND Journal of Economics* 32(2), 2001, pp. 221–248, Prop. A1 (pp. 246–247),
  p. 243 ("Robustness").
- X. Vives, *Information and Learning in Markets*, Ch. 9 draft (Dec 2009),
  Exercise 9.8 (pp. 50–51) and p. 34.

**Note on the square in `h_{t-1}`:** In the December 2009 draft of Vives Ch. 9 (p. 51),
the equation is printed as `h_t = (1 - λ_{t+1} A_{t+1})² γ_{t+1} α_{t+1} + (1 - γ_{t+1}) h_{t+1}`
without brackets. In the published *RAND* article (Medrano & Vives 2001, Prop. A1, p. 247),
the equation is printed clearly as
`H_n = (1 - λ_{n+1} A_{n+1})² [γ_{n+1} α_{n+1} + (1 - γ_{n+1}) H_{n+1}]`
with the square multiplying the whole bracket, which matches the dynamic-programming derivation
from `E[π_{t+1} | θ, p_t] = μ h_t (θ - p_t)² + μ δ_t`. We use the bracketed equation from
MV2001 p. 247.

*(Market orders: Prop. 9.3 / Prop. 1: are formalized separately in `Main.lean`.)*

## What is proved in this file (no `sorry`, standard axioms only)
1. `DemandEquilibrium`: exact raw equations of MV2001 Prop. A1 (p. 247) / Vives Ex. 9.8 (pp. 50–51):
   constant `a = τε / ρ`, `τ`, `A`, `lam`, `α`, `h`, boundary conditions `τ 0 = τθ`, `h T = 0`,
   `2 μ α T lam T = 1`, and second-order condition `lam t > 0`.
2. `DemandEquilibrium.mu_h_cancel` and `DemandEquilibrium.g_exact_recursion`:
   exact elimination of `h_{t-1}` giving `μ h_{t-1} = γ_t (1 - x_t)² / (2 lam t)` and
   `g_{t-1} * ((1 - x_{t-1})^(3/2) / (1 - 2 x_{t-1} + 2 c_{t-1})) = (γ / (1 - γ_{t-1})) * g_t`,
   where `g_t = √(x_t) / (1 - x_t)^(3/2)`.
3. `demand_precision_uniform_bound`: for every `τθ, τu, τε, ρ > 0` and `γ ∈ (0, 1)`, there exists
   a finite constant `C > 0` (independent of both `T ≥ 1` and `μ ∈ (0, 1]`) such that every
   `DemandEquilibrium` satisfies `E.τ T / τθ ≤ C`.
4. `demand_equilibrium_exists`: existence (stated in Proposition A1, proof on request) of a `DemandEquilibrium` for every `T ≥ 1`, `μ ∈ (0, 1]`,
   `γ ∈ (0, 1)`, and `τθ, τu, τε, ρ > 0`, proved via clamped backward shooting and IVT.
   *(The bound with demand schedules is stated by the authors without proof and proved here;
   existence there is not presented as new.)*
5. `demand_exists_and_bounded`: combines (3) and (4).
6. `concreteDemand2`: exact rational two-round witness (`T = 2`, `μ = 1/2`,
   `τθ = τu = τε = 1`, `ρ = 48/35`, `γ = 9/44`, `A₁ = 3/4`, `A₂ = 5/3`,
   `lam₁ = 12/25`, `lam₂ = 48/125`, `α₁ = 37/48`, `α₂ = 125/48`, `h₁ = 27/80`, `h₂ = 0`).
-/

namespace MedranoVivesDemand

open Real Finset

/-- Opening probability at round `t` with horizon `T` and parameter `γ`:
    `γ_t = γ^(T - t)`, so `γ_T = 1` and `γ_{t-1} = γ * γ_t`. -/
noncomputable def gam (γ : ℝ) (T t : ℕ) : ℝ := γ ^ (T - t)

/-- Exact raw characterization of a linear equilibrium with **demand schedules**
    (Medrano & Vives 2001, Proposition A1, pp. 246–247; Vives 2009, Ch. 9, Ex. 9.8, pp. 50–51
    with the bracketed `h` equation from MV2001 p. 247).
    Rounds are indexed `t = 1, ..., T`, with `τ 0 = τθ`. -/
structure DemandEquilibrium (τθ τu τε ρ μ γ : ℝ) (T : ℕ) where
  /-- Price precision `τ_t` (with `τ_0 = τθ`). -/
  τ : ℕ → ℝ
  /-- Aggregate responsiveness `A_t = μ α_t + (1 - μ) a`. -/
  A : ℕ → ℝ
  /-- Kyle price-impact parameter `λ_t = τ_u A_t / τ_t`. -/
  lam : ℕ → ℝ
  /-- Insider responsiveness `α_t`. -/
  α : ℕ → ℝ
  /-- Continuation-value coefficient `h_t` (with `h_T = 0`). -/
  h : ℕ → ℝ
  hτ0 : τ 0 = τθ
  hτ_eq : ∀ {t : ℕ}, 1 ≤ t → t ≤ T → τ t = τ (t - 1) + τu * (A t) ^ 2
  hA_eq : ∀ {t : ℕ}, 1 ≤ t → t ≤ T → A t = μ * α t + (1 - μ) * (τε / ρ)
  hlameq : ∀ {t : ℕ}, 1 ≤ t → t ≤ T → lam t = τu * A t / τ t
  hα_eq : ∀ {t : ℕ}, 1 ≤ t → t < T →
    α t = (gam γ T t - 2 * (1 - gam γ T t) * μ * lam t * h t) /
          (2 * gam γ T t * μ * lam t)
  hh_eq : ∀ {t : ℕ}, 2 ≤ t → t ≤ T →
    h (t - 1) = (1 - lam t * A t) ^ 2 *
                (gam γ T t * α t + (1 - gam γ T t) * h t)
  hh_T : h T = 0
  hα_T : 2 * μ * α T * lam T = 1
  hSOC : ∀ {t : ℕ}, 1 ≤ t → t ≤ T → 0 < lam t

section EquilibriumAlgebra

variable {τθ τu τε ρ μ γ : ℝ} {T : ℕ}
variable (hτθ : 0 < τθ) (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
variable (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 1 ≤ T)
variable (E : DemandEquilibrium τθ τu τε ρ μ γ T)

/-- Precision fraction `x_t = λ_t A_t = 1 - τ_{t-1} / τ_t`. -/
noncomputable def DemandEquilibrium.x (t : ℕ) : ℝ := E.lam t * E.A t

/-- Growth variable `y_t = √(x_t / (1 - x_t))`, satisfying `τ_t / τ_{t-1} = 1 + y_t²`. -/
noncomputable def DemandEquilibrium.y (t : ℕ) : ℝ := Real.sqrt (E.x t / (1 - E.x t))

/-- Demand-schedule recursion variable `g_t = √(x_t) / (1 - x_t)^(3/2)`. -/
noncomputable def DemandEquilibrium.g (t : ℕ) : ℝ :=
  Real.sqrt (E.x t) / (1 - E.x t) ^ ((3 : ℝ) / 2)

/-- Competitive share `c_t = (1 - μ) λ_t a`, where `a = τε / ρ`. -/
noncomputable def DemandEquilibrium.c (t : ℕ) : ℝ := (1 - μ) * E.lam t * (τε / ρ)

/-- Scaled continuation value `q_t = μ λ_t h_t`. -/
noncomputable def DemandEquilibrium.q (t : ℕ) : ℝ := μ * E.lam t * E.h t

lemma DemandEquilibrium.τ_pos (hτθ : 0 < τθ) (hτu : 0 < τu) :
    ∀ {t : ℕ}, t ≤ T → 0 < E.τ t := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [E.hτ0]
    exact hτθ
  | succ n ih =>
    intro hn
    have hprev : 0 < E.τ n := ih (Nat.le_of_succ_le hn)
    have hstep := E.hτ_eq (Nat.succ_pos n) hn
    rw [show n + 1 - 1 = n by omega] at hstep
    rw [hstep]
    have hsq : 0 ≤ τu * (E.A (n + 1)) ^ 2 := mul_nonneg (le_of_lt hτu) (sq_nonneg _)
    linarith

lemma DemandEquilibrium.A_pos (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) : 0 < E.A t := by
  have hlam : 0 < E.lam t := E.hSOC ht1 htT
  have hτ : 0 < E.τ t := E.τ_pos hτθ hτu htT
  rw [E.hlameq ht1 htT, div_pos_iff_of_pos_right hτ] at hlam
  exact (mul_pos_iff_of_pos_left hτu).mp hlam

lemma DemandEquilibrium.x_pos (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) : 0 < E.x t :=
  mul_pos (E.hSOC ht1 htT) (E.A_pos hτθ hτu ht1 htT)

lemma DemandEquilibrium.x_eq_one_sub_ratio (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.x t = 1 - E.τ (t - 1) / E.τ t := by
  unfold DemandEquilibrium.x
  rw [E.hlameq ht1 htT]
  have hτ : E.τ t ≠ 0 := ne_of_gt (E.τ_pos hτθ hτu htT)
  have hstep := E.hτ_eq ht1 htT
  field_simp [hτ]
  linarith

lemma DemandEquilibrium.one_sub_x_pos (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) : 0 < 1 - E.x t := by
  rw [E.x_eq_one_sub_ratio hτθ hτu ht1 htT]
  have hτ : 0 < E.τ t := E.τ_pos hτθ hτu htT
  have hτprev : 0 < E.τ (t - 1) := E.τ_pos hτθ hτu (le_trans (Nat.sub_le t 1) htT)
  have : 1 - (1 - E.τ (t - 1) / E.τ t) = E.τ (t - 1) / E.τ t := by ring
  rw [this]
  exact div_pos hτprev hτ

lemma DemandEquilibrium.x_lt_one (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) : E.x t < 1 := by
  linarith [E.one_sub_x_pos hτθ hτu ht1 htT]

lemma DemandEquilibrium.τ_mono (hτθ : 0 < τθ) (hτu : 0 < τu)
    {i j : ℕ} (hij : i ≤ j) (hjT : j ≤ T) : E.τ i ≤ E.τ j := by
  induction j with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hij
    rw [this]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hle : i ≤ n := Nat.le_of_lt_succ hlt
      have h1 : E.τ i ≤ E.τ n := ih hle (Nat.le_of_succ_le hjT)
      have hstep := E.hτ_eq (Nat.succ_pos n) hjT
      rw [show n + 1 - 1 = n by omega] at hstep
      have hsq : 0 ≤ τu * (E.A (n + 1)) ^ 2 := mul_nonneg (le_of_lt hτu) (sq_nonneg _)
      linarith

lemma DemandEquilibrium.τ_ratio_eq_one_add_y_sq (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.τ t / E.τ (t - 1) = 1 + (E.y t) ^ 2 := by
  unfold DemandEquilibrium.y
  have hx0 : 0 < E.x t := E.x_pos hτθ hτu ht1 htT
  have h1mx : 0 < 1 - E.x t := E.one_sub_x_pos hτθ hτu ht1 htT
  rw [Real.sq_sqrt (div_nonneg (le_of_lt hx0) (le_of_lt h1mx))]
  have hrat : E.τ (t - 1) / E.τ t = 1 - E.x t := by
    linarith [E.x_eq_one_sub_ratio hτθ hτu ht1 htT]
  have hτ : E.τ t ≠ 0 := ne_of_gt (E.τ_pos hτθ hτu htT)
  have hτprev : E.τ (t - 1) ≠ 0 := ne_of_gt (E.τ_pos hτθ hτu (le_trans (Nat.sub_le t 1) htT))
  have hinv : E.τ t / E.τ (t - 1) = 1 / (1 - E.x t) := by
    rw [← hrat]
    field_simp [hτ, hτprev]
  rw [hinv]
  field_simp [ne_of_gt h1mx]
  ring

lemma DemandEquilibrium.y_le_g (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.y t ≤ E.g t := by
  unfold DemandEquilibrium.y DemandEquilibrium.g
  have hx0 : 0 < E.x t := E.x_pos hτθ hτu ht1 htT
  have h1mx : 0 < 1 - E.x t := E.one_sub_x_pos hτθ hτu ht1 htT
  have h1mx_lt : 1 - E.x t < 1 := by linarith
  rw [Real.sqrt_div (le_of_lt hx0)]
  have hle_pow : (1 - E.x t) ^ ((3 : ℝ) / 2) ≤ Real.sqrt (1 - E.x t) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge h1mx (le_of_lt h1mx_lt) (by norm_num)
  have hpos_pow : 0 < (1 - E.x t) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos h1mx _
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hpos_pow hle_pow

lemma DemandEquilibrium.lam_eq_sqrt (hτθ : 0 < τθ) (hτu : 0 < τu)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.lam t = Real.sqrt (τu * E.x t / E.τ t) := by
  have hlam_pos : 0 < E.lam t := E.hSOC ht1 htT
  have hsq : (E.lam t) ^ 2 = τu * E.x t / E.τ t := by
    unfold DemandEquilibrium.x
    have hlam_eq := E.hlameq ht1 htT
    have hτ : E.τ t ≠ 0 := ne_of_gt (E.τ_pos hτθ hτu htT)
    calc (E.lam t) ^ 2 = E.lam t * (τu * E.A t / E.τ t) := by rw [sq, ← hlam_eq]
      _ = τu * (E.lam t * E.A t) / E.τ t := by ring
  rw [← hsq, Real.sqrt_sq (le_of_lt hlam_pos)]

lemma DemandEquilibrium.c_nonneg (hτθ : 0 < τθ) (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
    (hμ1 : μ ≤ 1) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) : 0 ≤ E.c t := by
  unfold DemandEquilibrium.c
  have h1 : 0 ≤ 1 - μ := by linarith
  have h2 : 0 ≤ E.lam t := le_of_lt (E.hSOC ht1 htT)
  have h3 : 0 ≤ τε / ρ := le_of_lt (div_pos hτε hρ)
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma DemandEquilibrium.c_le_bound (hτθ : 0 < τθ) (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.c t ≤ (τε / ρ) * Real.sqrt (τu / τθ) * Real.sqrt (τθ / E.τ t) * Real.sqrt (E.x t) := by
  unfold DemandEquilibrium.c
  rw [E.lam_eq_sqrt hτθ hτu ht1 htT]
  have ha : 0 < τε / ρ := div_pos hτε hρ
  have hτ : 0 < E.τ t := E.τ_pos hτθ hτu htT
  have hx : 0 < E.x t := E.x_pos hτθ hτu ht1 htT
  have h1 : (1 - μ) * Real.sqrt (τu * E.x t / E.τ t) * (τε / ρ) ≤
            (τε / ρ) * Real.sqrt (τu * E.x t / E.τ t) := by
    have hprod_nn : 0 ≤ (τε / ρ) * Real.sqrt (τu * E.x t / E.τ t) :=
      mul_nonneg (le_of_lt ha) (Real.sqrt_nonneg _)
    calc (1 - μ) * Real.sqrt (τu * E.x t / E.τ t) * (τε / ρ)
        = (1 - μ) * ((τε / ρ) * Real.sqrt (τu * E.x t / E.τ t)) := by ring
      _ ≤ 1 * ((τε / ρ) * Real.sqrt (τu * E.x t / E.τ t)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
      _ = (τε / ρ) * Real.sqrt (τu * E.x t / E.τ t) := one_mul _
  calc (1 - μ) * Real.sqrt (τu * E.x t / E.τ t) * (τε / ρ)
      ≤ (τε / ρ) * Real.sqrt (τu * E.x t / E.τ t) := h1
    _ = (τε / ρ) * (Real.sqrt (τu / τθ) * Real.sqrt (τθ / E.τ t) * Real.sqrt (E.x t)) := by
        congr 1
        rw [← Real.sqrt_mul (div_nonneg (le_of_lt hτu) (le_of_lt hτθ)),
            ← Real.sqrt_mul (mul_nonneg (div_nonneg (le_of_lt hτu) (le_of_lt hτθ))
                                         (div_nonneg (le_of_lt hτθ) (le_of_lt hτ)))]
        congr 1
        field_simp [ne_of_gt hτθ, ne_of_gt hτ]
    _ = (τε / ρ) * Real.sqrt (τu / τθ) * Real.sqrt (τθ / E.τ t) * Real.sqrt (E.x t) := by ring

lemma DemandEquilibrium.x_T_eq (hT : 1 ≤ T) :
    E.x T = 1 / 2 + E.c T := by
  have hA := E.hA_eq hT le_rfl
  unfold DemandEquilibrium.x DemandEquilibrium.c
  rw [hA]
  linarith [E.hα_T]

lemma DemandEquilibrium.q_rel (hμ0 : 0 < μ) (hγ0 : 0 < γ)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    (1 - gam γ T t) * E.q t = gam γ T t * (1 - 2 * E.x t + 2 * E.c t) / 2 := by
  have hgam : 0 < gam γ T t := pow_pos hγ0 _
  have hlam : 0 < E.lam t := E.hSOC ht1 (le_of_lt htT)
  have hα := E.hα_eq ht1 htT
  have hA := E.hA_eq ht1 (le_of_lt htT)
  have hx_sub : E.x t - E.c t = μ * E.lam t * E.α t := by
    unfold DemandEquilibrium.x DemandEquilibrium.c
    rw [hA]
    ring
  have hmul : μ * E.lam t * E.α t =
      (gam γ T t - 2 * (1 - gam γ T t) * E.q t) / (2 * gam γ T t) := by
    rw [hα]
    unfold DemandEquilibrium.q
    field_simp [ne_of_gt hgam, ne_of_gt hμ0, ne_of_gt hlam]
  have hmul' : E.x t - E.c t =
      (gam γ T t - 2 * (1 - gam γ T t) * E.q t) / (2 * gam γ T t) := by
    rw [hx_sub, hmul]
  field_simp [ne_of_gt hgam] at hmul' ⊢
  linarith

/-- Exact cancellation of `h_{t-1}` for demand schedules:
    `μ h_{t-1} = γ_t (1 - x_t)² / (2 λ_t)` for all `2 ≤ t ≤ T`. -/
lemma DemandEquilibrium.mu_h_cancel (hμ0 : 0 < μ) (hγ0 : 0 < γ)
    {t : ℕ} (ht2 : 2 ≤ t) (htT : t ≤ T) :
    μ * E.h (t - 1) = gam γ T t * (1 - E.x t) ^ 2 / (2 * E.lam t) := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht2
  have hlam : E.lam t ≠ 0 := ne_of_gt (E.hSOC ht1 htT)
  have hA := E.hA_eq ht1 htT
  have hh := E.hh_eq ht2 htT
  have hx_sub : E.x t - E.c t = μ * E.lam t * E.α t := by
    unfold DemandEquilibrium.x DemandEquilibrium.c
    rw [hA]
    ring
  have hbracket : gam γ T t * (E.x t - E.c t) + (1 - gam γ T t) * E.q t = gam γ T t / 2 := by
    rcases Nat.eq_or_lt_of_le htT with rfl | hlt
    · simp only [gam, Nat.sub_self, pow_zero, sub_self, zero_mul, add_zero, one_mul]
      linarith [E.x_T_eq ht1]
    · have hq := E.q_rel hμ0 hγ0 ht1 hlt
      linarith
  have hmh : μ * E.h (t - 1) =
      (1 - E.x t) ^ 2 * (gam γ T t * (E.x t - E.c t) + (1 - gam γ T t) * E.q t) / E.lam t := by
    rw [hh, hx_sub]
    unfold DemandEquilibrium.x DemandEquilibrium.q
    field_simp [hlam]
  rw [hmh, hbracket]
  ring

lemma DemandEquilibrium.q_pos (hτθ : 0 < τθ) (hτu : 0 < τu) (hγ0 : 0 < γ) (hμ0 : 0 < μ)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) : 0 < E.q t := by
  unfold DemandEquilibrium.q
  have ht1_2 : 2 ≤ t + 1 := Nat.succ_le_succ ht1
  have ht1_T : t + 1 ≤ T := Nat.succ_le_of_lt htT
  have hcancel := E.mu_h_cancel hμ0 hγ0 ht1_2 ht1_T
  simp only [Nat.add_sub_cancel] at hcancel
  have hmh_pos : 0 < μ * E.h t := by
    rw [hcancel]
    have hgam : 0 < gam γ T (t + 1) := pow_pos hγ0 _
    have h1mx : 0 < 1 - E.x (t + 1) := E.one_sub_x_pos hτθ hτu (Nat.succ_pos t) ht1_T
    have hlam : 0 < E.lam (t + 1) := E.hSOC (Nat.succ_pos t) ht1_T
    positivity
  have hlam_t : 0 < E.lam t := E.hSOC ht1 (le_of_lt htT)
  calc 0 < E.lam t * (μ * E.h t) := mul_pos hlam_t hmh_pos
    _ = μ * E.lam t * E.h t := by ring

lemma DemandEquilibrium.denom_pos (hτθ : 0 < τθ) (hτu : 0 < τu) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    0 < 1 - 2 * E.x t + 2 * E.c t := by
  have hq := E.q_rel hμ0 hγ0 ht1 htT
  have hq_pos : 0 < E.q t := E.q_pos hτθ hτu hγ0 hμ0 ht1 htT
  have hgam_pos : 0 < gam γ T t := pow_pos hγ0 _
  have hgam_lt : gam γ T t < 1 := pow_lt_one₀ (le_of_lt hγ0) hγ1 (Nat.sub_ne_zero_of_lt htT)
  have hlhs : 0 < (1 - gam γ T t) * E.q t := mul_pos (by linarith) hq_pos
  rw [hq] at hlhs
  nlinarith

/-- Exact one-step recursion for `g_t = √(x_t) / (1 - x_t)^(3/2)`:
    `g_{t-1} * ((1 - x_{t-1})^(3/2) / (1 - 2 x_{t-1} + 2 c_{t-1})) = (γ / (1 - γ_{t-1})) * g_t`. -/
lemma DemandEquilibrium.g_exact_recursion (hτθ : 0 < τθ) (hτu : 0 < τu)
    (hμ0 : 0 < μ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {t : ℕ} (ht2 : 2 ≤ t) (htT : t ≤ T) :
    E.g (t - 1) * ((1 - E.x (t - 1)) ^ ((3 : ℝ) / 2) /
      (1 - 2 * E.x (t - 1) + 2 * E.c (t - 1))) =
    (γ / (1 - gam γ T (t - 1))) * E.g t := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht2
  have htm1_1 : 1 ≤ t - 1 := Nat.le_sub_of_add_le ht2
  have htm1_lt : t - 1 < T := by omega
  have hden_pos : 0 < 1 - 2 * E.x (t - 1) + 2 * E.c (t - 1) :=
    E.denom_pos hτθ hτu hγ0 hγ1 hμ0 htm1_1 htm1_lt
  have hgam_prev : gam γ T (t - 1) = γ * gam γ T t := by
    unfold gam
    have heq : T - (t - 1) = (T - t) + 1 := by omega
    rw [heq, pow_succ']
  have h1mg_pos : 0 < 1 - gam γ T (t - 1) := by
    have : gam γ T (t - 1) < 1 := pow_lt_one₀ (le_of_lt hγ0) hγ1 (Nat.sub_ne_zero_of_lt htm1_lt)
    linarith
  have hq_lhs := E.q_rel hμ0 hγ0 htm1_1 htm1_lt
  have hmh := E.mu_h_cancel hμ0 hγ0 ht2 htT
  have hq_rhs : E.q (t - 1) = E.lam (t - 1) * (gam γ T t * (1 - E.x t) ^ 2 / (2 * E.lam t)) := by
    unfold DemandEquilibrium.q
    calc μ * E.lam (t - 1) * E.h (t - 1) = E.lam (t - 1) * (μ * E.h (t - 1)) := by ring
      _ = _ := by rw [hmh]
  have hlam_ratio : E.lam (t - 1) / E.lam t =
      Real.sqrt (E.x (t - 1)) / (Real.sqrt (E.x t) * Real.sqrt (1 - E.x t)) := by
    rw [E.lam_eq_sqrt hτθ hτu htm1_1 (le_of_lt htm1_lt), E.lam_eq_sqrt hτθ hτu ht1 htT]
    have hx_p : 0 < E.x t := E.x_pos hτθ hτu ht1 htT
    have hx_pm : 0 < E.x (t - 1) := E.x_pos hτθ hτu htm1_1 (le_of_lt htm1_lt)
    have h1mx : 0 < 1 - E.x t := E.one_sub_x_pos hτθ hτu ht1 htT
    have hτ : 0 < E.τ t := E.τ_pos hτθ hτu htT
    have hτm : 0 < E.τ (t - 1) := E.τ_pos hτθ hτu (le_of_lt htm1_lt)
    have hrat : E.τ t / E.τ (t - 1) = 1 / (1 - E.x t) := by
      have : E.τ (t - 1) / E.τ t = 1 - E.x t := by
        linarith [E.x_eq_one_sub_ratio hτθ hτu ht1 htT]
      rw [← this]
      field_simp [ne_of_gt hτ, ne_of_gt hτm]
    rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul (le_of_lt hx_p),
        ← Real.sqrt_div (le_of_lt hx_pm)]
    congr 1
    calc τu * E.x (t - 1) / E.τ (t - 1) / (τu * E.x t / E.τ t)
        = (E.x (t - 1) / E.x t) * (E.τ t / E.τ (t - 1)) := by
            field_simp [ne_of_gt hτu, ne_of_gt hτ, ne_of_gt hτm, ne_of_gt hx_p]
      _ = (E.x (t - 1) / E.x t) * (1 / (1 - E.x t)) := by rw [hrat]
      _ = E.x (t - 1) / (E.x t * (1 - E.x t)) := by
            field_simp [ne_of_gt hx_p, ne_of_gt h1mx]
  have h1mx_t : 0 < 1 - E.x t := E.one_sub_x_pos hτθ hτu ht1 htT
  have hx_t : 0 < E.x t := E.x_pos hτθ hτu ht1 htT
  have h1mx_tm : 0 < 1 - E.x (t - 1) := E.one_sub_x_pos hτθ hτu htm1_1 (le_of_lt htm1_lt)
  have hsqrt_eq : (1 - E.x t) ^ 2 / (Real.sqrt (E.x t) * Real.sqrt (1 - E.x t)) =
      (1 - E.x t) ^ ((3 : ℝ) / 2) / Real.sqrt (E.x t) := by
    have hs : Real.sqrt (1 - E.x t) = (1 - E.x t) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hpow : (1 - E.x t) ^ 2 = (1 - E.x t) ^ ((3 : ℝ) / 2) * (1 - E.x t) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add h1mx_t]
      norm_num
    rw [hs, hpow]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos h1mx_t ((1 : ℝ) / 2)),
                ne_of_gt (Real.sqrt_pos.mpr hx_t)]
  have hgam_t_pos : 0 < gam γ T t := pow_pos hγ0 _
  have hkey : (1 - gam γ T (t - 1)) * E.q (t - 1) =
      (1 - gam γ T (t - 1)) * (gam γ T t / 2) *
      (Real.sqrt (E.x (t - 1)) * (1 - E.x t) ^ ((3 : ℝ) / 2) / Real.sqrt (E.x t)) := by
    rw [hq_rhs]
    have : E.lam (t - 1) * (gam γ T t * (1 - E.x t) ^ 2 / (2 * E.lam t)) =
        (gam γ T t / 2) * ((E.lam (t - 1) / E.lam t) * (1 - E.x t) ^ 2) := by ring
    rw [this, hlam_ratio]
    have : Real.sqrt (E.x (t - 1)) / (Real.sqrt (E.x t) * Real.sqrt (1 - E.x t)) * (1 - E.x t) ^ 2 =
        Real.sqrt (E.x (t - 1)) * ((1 - E.x t) ^ 2 / (Real.sqrt (E.x t) * Real.sqrt (1 - E.x t))) := by
      ring
    rw [this, hsqrt_eq]
    ring
  rw [hq_lhs, hgam_prev] at hkey
  have hsimp : γ * (1 - 2 * E.x (t - 1) + 2 * E.c (t - 1)) =
      (1 - γ * gam γ T t) *
      (Real.sqrt (E.x (t - 1)) * (1 - E.x t) ^ ((3 : ℝ) / 2) / Real.sqrt (E.x t)) := by
    have hpos : gam γ T t ≠ 0 := ne_of_gt hgam_t_pos
    field_simp [hpos] at hkey ⊢
    nlinarith [hkey]
  unfold DemandEquilibrium.g
  rw [hgam_prev]
  have h1 : Real.sqrt (E.x (t - 1)) / (1 - E.x (t - 1)) ^ ((3 : ℝ) / 2) *
      ((1 - E.x (t - 1)) ^ ((3 : ℝ) / 2) / (1 - 2 * E.x (t - 1) + 2 * E.c (t - 1))) =
      Real.sqrt (E.x (t - 1)) / (1 - 2 * E.x (t - 1) + 2 * E.c (t - 1)) := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos h1mx_tm ((3 : ℝ) / 2)), ne_of_gt hden_pos]
  rw [h1]
  have h1mg_p : 1 - γ * gam γ T t ≠ 0 := by
    rw [← hgam_prev]; exact ne_of_gt h1mg_pos
  have hrt : (1 - E.x t) ^ ((3 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1mx_t _)
  have hsx : Real.sqrt (E.x t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx_t)
  field_simp [ne_of_gt hden_pos, h1mg_p, hrt, hsx] at hsimp ⊢
  linarith [hsimp]

end EquilibriumAlgebra

/-! ### Elementary Lower Bound on `Ψ_D(x, c) = (1 - x)^(3/2) / (1 - 2x + 2c)` -/

lemma one_sub_rpow_three_halves_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - 3 / 2 * x ≤ (1 - x) ^ ((3 : ℝ) / 2) := by
  by_cases h : x ≥ 2 / 3
  · have hlhs : 1 - 3 / 2 * x ≤ 0 := by linarith
    exact le_trans hlhs (Real.rpow_nonneg (by linarith) _)
  · push_neg at h
    have hlhs : 0 ≤ 1 - 3 / 2 * x := by linarith
    have hrhs : 0 ≤ (1 - x) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have hsq : (1 - 3 / 2 * x) ^ 2 ≤ ((1 - x) ^ ((3 : ℝ) / 2)) ^ 2 := by
      have hp : ((1 - x) ^ ((3 : ℝ) / 2)) ^ 2 = (1 - x) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [hp]
      have hdiff : (1 - x) ^ 3 - (1 - 3 / 2 * x) ^ 2 = x ^ 2 * (3 / 4 - x) := by ring
      nlinarith [sq_nonneg x]
    nlinarith

lemma lemma2_psi_lower_bound {ε x c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hc0 : 0 ≤ c) (hc : c ≤ ε * Real.sqrt x)
    (hden : 0 < 1 - 2 * x + 2 * c) :
    (1 - 32 * ε ^ 2) / (1 + 8 * ε ^ 2) ≤ (1 - x) ^ ((3 : ℝ) / 2) / (1 - 2 * x + 2 * c) := by
  have hnum_pos : 0 < 1 - 32 * ε ^ 2 := by nlinarith
  have hden_b_pos : 0 < 1 + 8 * ε ^ 2 := by positivity
  by_cases hcase : c ≤ x / 4
  · have h1 : 1 - 2 * x + 2 * c ≤ (1 - x) ^ ((3 : ℝ) / 2) :=
      calc 1 - 2 * x + 2 * c ≤ 1 - 3 / 2 * x := by linarith
        _ ≤ (1 - x) ^ ((3 : ℝ) / 2) := one_sub_rpow_three_halves_ge (le_of_lt hx0) (le_of_lt hx1)
    have hge1 : 1 ≤ (1 - x) ^ ((3 : ℝ) / 2) / (1 - 2 * x + 2 * c) := (one_le_div hden).mpr h1
    have hle1 : (1 - 32 * ε ^ 2) / (1 + 8 * ε ^ 2) ≤ 1 := (div_le_one hden_b_pos).mpr (by nlinarith)
    exact le_trans hle1 hge1
  · push_neg at hcase
    have hsqrt_lt : Real.sqrt x < 4 * ε := by
      have h1 : x / 4 < ε * Real.sqrt x := lt_of_lt_of_le hcase hc
      have h2 : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt (le_of_lt hx0)).symm
      nlinarith [Real.sqrt_pos.mpr hx0]
    have hx_lt : x < 16 * ε ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg x) hsqrt_lt
      rw [Real.mul_self_sqrt (le_of_lt hx0)] at this
      nlinarith
    have hc_lt : 2 * c < 8 * ε ^ 2 := by nlinarith
    have hnum_ge : 1 - 32 * ε ^ 2 ≤ (1 - x) ^ ((3 : ℝ) / 2) := by
      have h1 : (1 - x) ^ 2 ≤ (1 - x) ^ ((3 : ℝ) / 2) := by
        have h2 : (1 - x) ^ 2 = (1 - x) ^ (2 : ℝ) := by norm_cast
        rw [h2]
        exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by norm_num)
      have h2 : 1 - 2 * x ≤ (1 - x) ^ 2 := by nlinarith [sq_nonneg x]
      linarith
    have hden_le : 1 - 2 * x + 2 * c ≤ 1 + 8 * ε ^ 2 := by linarith
    exact div_le_div₀ (by nlinarith) hnum_ge hden hden_le

/-! ### Uniform Product Bound `∏_{j=1}^k (1 - γ^j)⁻¹ ≤ exp(γ / (1 - γ)²)` -/

lemma prod_inv_one_sub_pow_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ ≤ Real.exp (γ / (1 - γ) ^ 2) := by
  have h1mg : 0 < 1 - γ := by linarith
  have hfactor : ∀ j ∈ Finset.Icc 1 k,
      (1 - γ ^ j)⁻¹ ≤ Real.exp (γ ^ j / (1 - γ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow_pos : 0 < γ ^ j := pow_pos hγ0 j
    have hpow_le : γ ^ j ≤ γ := by
      calc γ ^ j ≤ γ ^ 1 := pow_le_pow_of_le_one (le_of_lt hγ0) (le_of_lt hγ1) hj1
        _ = γ := pow_one γ
    have h1mp : 0 < 1 - γ ^ j := by linarith
    have h1 : (1 - γ ^ j)⁻¹ = 1 + γ ^ j / (1 - γ ^ j) := by
      field_simp [ne_of_gt h1mp]; ring
    rw [h1]
    have h2 : γ ^ j / (1 - γ ^ j) ≤ γ ^ j / (1 - γ) :=
      div_le_div_of_nonneg_left (le_of_lt hpow_pos) h1mg (by linarith)
    linarith [Real.add_one_le_exp (γ ^ j / (1 - γ))]
  have hprod : ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ ≤
      ∏ j ∈ Finset.Icc 1 k, Real.exp (γ ^ j / (1 - γ)) := by
    induction k with
    | zero => simp
    | succ n ih =>
      have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp [Finset.mem_Icc]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hsub, Finset.prod_insert hnot, Finset.prod_insert hnot]
      apply mul_le_mul
      · exact hfactor (n + 1) (by simp)
      · exact ih (fun j hj => hfactor j (by simp [Finset.mem_Icc] at hj ⊢; omega))
      · exact Finset.prod_nonneg (fun j hj => by
          have := (Finset.mem_Icc.mp hj).1
          have : γ ^ j < 1 := pow_lt_one₀ (le_of_lt hγ0) hγ1 (by omega)
          exact inv_nonneg.mpr (by linarith))
      · exact le_of_lt (Real.exp_pos _)
  rw [← Real.exp_sum] at hprod
  refine le_trans hprod (Real.exp_le_exp.mpr ?_)
  have hsum : ∑ j ∈ Finset.Icc 1 k, γ ^ j / (1 - γ) =
      (∑ j ∈ Finset.Icc 1 k, γ ^ j) / (1 - γ) := by
    rw [Finset.sum_div]
  rw [hsum]
  have hgeom : ∑ j ∈ Finset.Icc 1 k, γ ^ j ≤ γ / (1 - γ) := by
    have hshift : ∑ j ∈ Finset.Icc 1 k, γ ^ j = γ * ∑ i ∈ Finset.range k, γ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp [Finset.mem_Icc] at hj; simp [Finset.mem_range]; omega
      · intro a ha b hb hab; simp [Finset.mem_Icc] at ha hb; omega
      · intro b hb; simp [Finset.mem_range] at hb; exact ⟨b + 1, by simp [Finset.mem_Icc]; omega, by omega⟩
      · intro j hj; simp [Finset.mem_Icc] at hj; rw [← pow_succ']; congr 1; omega
    rw [hshift, geom_sum_eq (ne_of_lt hγ1)]
    have h1 : (γ ^ k - 1) / (γ - 1) = (1 - γ ^ k) / (1 - γ) := by
      field_simp [ne_of_gt h1mg, sub_ne_zero.mpr (ne_of_lt hγ1)]; ring
    rw [h1]
    have h2 : (1 - γ ^ k) / (1 - γ) ≤ 1 / (1 - γ) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hγ0) k]) (le_of_lt h1mg)
    calc γ * ((1 - γ ^ k) / (1 - γ)) ≤ γ * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hγ0)
      _ = γ / (1 - γ) := by ring
  calc (∑ j ∈ Finset.Icc 1 k, γ ^ j) / (1 - γ)
      ≤ (γ / (1 - γ)) / (1 - γ) := div_le_div_of_nonneg_right hgeom (le_of_lt h1mg)
    _ = γ / (1 - γ) ^ 2 := by rw [div_div, sq]

lemma exists_good_eps {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ γ * (1 + 8 * ε ^ 2) / (1 - 32 * ε ^ 2) < 1 := by
  have h1mg : 0 < 1 - γ := by linarith
  let ε : ℝ := min (1 / 8) ((1 - γ) / 64)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  have hε_small : ε ≤ (1 - γ) / 64 := min_le_right _ _
  refine ⟨ε, hε_pos, hε_le, ?_⟩
  have hden : 0 < 1 - 32 * ε ^ 2 := by nlinarith
  rw [div_lt_one hden]
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  nlinarith

/-! ### Main Theorem: Uniform Upper Bound on Price Precision (Demand Schedules) -/

/-- **Main Theorem (Demand Schedules).**
    For any fixed `τθ, τu, τε, ρ > 0` and `γ ∈ (0, 1)`, there exists a finite constant `C > 0`
   : **independent of both the horizon `T ≥ 1` and the insider size `μ ∈ (0, 1]`**,
    such that for every `T ≥ 1`, every `μ ∈ (0, 1]`, and every linear equilibrium with
    demand schedules (MV2001 Prop. A1, p. 247; Vives 2009 Ex. 9.8, pp. 50–51),
    `τ_T / τ_θ ≤ C`. -/
theorem demand_precision_uniform_bound
    (τθ τu τε ρ γ : ℝ)
    (hτθ : 0 < τθ) (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ) (μ : ℝ), 1 ≤ T → 0 < μ → μ ≤ 1 →
      ∀ (E : DemandEquilibrium τθ τu τε ρ μ γ T),
        E.τ T / τθ ≤ C := by
  obtain ⟨ε, hε0, hε1, hγtilde_lt⟩ := exists_good_eps hγ0 hγ1
  set γt : ℝ := γ * (1 + 8 * ε ^ 2) / (1 - 32 * ε ^ 2)
  have hden_ε : 0 < 1 - 32 * ε ^ 2 := by nlinarith
  have hγt_pos : 0 < γt := by positivity
  set M : ℝ := (τε / ρ) * Real.sqrt (τu / τθ)
  have hM_pos : 0 < M := mul_pos (div_pos hτε hρ) (Real.sqrt_pos.mpr (div_pos hτu hτθ))
  set B0 : ℝ := max 1 (M ^ 2 / ε ^ 2)
  have hB0_pos : 0 < B0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hB0_ge_one : 1 ≤ B0 := le_max_left _ _
  have hB0_ge_M : M ^ 2 / ε ^ 2 ≤ B0 := le_max_right _ _
  set Cγ : ℝ := 5 * Real.exp (γ / (1 - γ) ^ 2)
  have hCγ_pos : 0 < Cγ := by positivity
  set C : ℝ := B0 * (1 + Cγ ^ 2) * Real.exp (Cγ ^ 2 / (1 - γt ^ 2))
  have hC_ge_B0 : B0 ≤ C := by
    have h1 : 1 ≤ 1 + Cγ ^ 2 := by nlinarith
    have h2 : 1 ≤ Real.exp (Cγ ^ 2 / (1 - γt ^ 2)) :=
      Real.one_le_exp (div_nonneg (sq_nonneg Cγ) (by nlinarith))
    have hprod1 : 1 ≤ (1 + Cγ ^ 2) * Real.exp (Cγ ^ 2 / (1 - γt ^ 2)) := by nlinarith
    calc B0 = B0 * 1 := (mul_one B0).symm
      _ ≤ B0 * ((1 + Cγ ^ 2) * Real.exp (Cγ ^ 2 / (1 - γt ^ 2))) :=
          mul_le_mul_of_nonneg_left hprod1 (le_of_lt hB0_pos)
      _ = C := by ring
  refine ⟨C, lt_of_lt_of_le hB0_pos hC_ge_B0, ?_⟩
  intro T μ hT hμ0 hμ1 E
  by_cases hsmall : E.τ T / τθ < B0
  · exact le_trans (le_of_lt hsmall) hC_ge_B0
  · push_neg at hsmall
    -- Find least t0 ∈ {1, ..., T} with E.τ t0 / τθ ≥ B0
    have hex : ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ B0 ≤ E.τ t / τθ := ⟨T, hT, le_rfl, hsmall⟩
    classical
    let t0 : ℕ := Nat.find hex
    have ht0_spec := Nat.find_spec hex
    have ht0_1 : 1 ≤ t0 := ht0_spec.1
    have ht0_T : t0 ≤ T := ht0_spec.2.1
    have ht0_ge : B0 ≤ E.τ t0 / τθ := ht0_spec.2.2
    have ht0_prev_le : E.τ (t0 - 1) / τθ ≤ B0 := by
      by_cases h1 : t0 = 1
      · rw [h1]; simp only [Nat.sub_self, E.hτ0, div_self (ne_of_gt hτθ)]
        exact hB0_ge_one
      · have h2 : 2 ≤ t0 := by omega
        have hnot := Nat.find_min hex (show t0 - 1 < t0 by omega)
        push_neg at hnot
        exact le_of_lt (hnot (by omega) (by omega))
    -- For all t ∈ {t0, ..., T}, c_t ≤ ε * √(x_t)
    have hc_bound : ∀ {t : ℕ}, t0 ≤ t → t ≤ T → E.c t ≤ ε * Real.sqrt (E.x t) := by
      intro t ht0t htT
      have ht1 : 1 ≤ t := le_trans ht0_1 ht0t
      have hτ_t : M ^ 2 / ε ^ 2 ≤ E.τ t / τθ :=
        le_trans hB0_ge_M
          (le_trans ht0_ge (div_le_div_of_nonneg_right (E.τ_mono hτθ hτu ht0t htT) (le_of_lt hτθ)))
      have hrat : τθ / E.τ t ≤ ε ^ 2 / M ^ 2 := by
        have hτt_pos : 0 < E.τ t := E.τ_pos hτθ hτu htT
        rw [div_le_div_iff₀ hτt_pos (by positivity)]
        rw [div_le_div_iff₀ (by positivity) hτθ] at hτ_t
        nlinarith
      have hsqrt_rat : Real.sqrt (τθ / E.τ t) ≤ ε / M := by
        rw [← Real.sqrt_sq (div_nonneg (le_of_lt hε0) (le_of_lt hM_pos))]
        apply Real.sqrt_le_sqrt
        rw [div_pow]
        exact hrat
      calc E.c t ≤ M * Real.sqrt (τθ / E.τ t) * Real.sqrt (E.x t) :=
              E.c_le_bound hτθ hτu hτε hρ hμ0 hμ1 ht1 htT
        _ ≤ M * (ε / M) * Real.sqrt (E.x t) := by
              have : M * Real.sqrt (τθ / E.τ t) ≤ M * (ε / M) :=
                mul_le_mul_of_nonneg_left hsqrt_rat (le_of_lt hM_pos)
              exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        _ = ε * Real.sqrt (E.x t) := by field_simp [ne_of_gt hM_pos]
    -- Terminal bound on g T
    have hgT_le : E.g T ≤ 5 := by
      have hcT : E.c T ≤ ε := by
        have h1 := hc_bound ht0_T le_rfl
        have h2 : Real.sqrt (E.x T) ≤ 1 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (le_of_lt (E.x_lt_one hτθ hτu hT le_rfl))
        nlinarith
      have hxT : E.x T ≤ 5 / 8 := by
        rw [E.x_T_eq hT]
        linarith
      have h1mxT : (3 : ℝ) / 8 ≤ 1 - E.x T := by linarith
      unfold DemandEquilibrium.g
      have hsxT : Real.sqrt (E.x T) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hpow_ge : (3 / 8 : ℝ) ^ ((3 : ℝ) / 2) ≤ (1 - E.x T) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by norm_num) h1mxT (by norm_num)
      have h38_ge : (1 : ℝ) / 5 ≤ (3 / 8 : ℝ) ^ ((3 : ℝ) / 2) := by
        have hsq : ((1 : ℝ) / 5) ^ 2 ≤ ((3 / 8 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
          have hp : ((3 / 8 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (3 / 8 : ℝ) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast ((3 / 8 : ℝ) ^ ((3 : ℝ) / 2)) 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 8)]
            norm_num
          rw [hp]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) ((3 : ℝ) / 2)]
      calc Real.sqrt (E.x T) / (1 - E.x T) ^ ((3 : ℝ) / 2)
          ≤ 1 / (1 / 5) := div_le_div₀ (by norm_num) hsxT (by norm_num) (le_trans h38_ge hpow_ge)
        _ = 5 := by norm_num
    -- One-step backward contraction for g
    have hg_step : ∀ {t : ℕ}, t0 + 1 ≤ t → t ≤ T →
        E.g (t - 1) ≤ (γt / (1 - gam γ T (t - 1))) * E.g t := by
      intro t ht_lo ht_hi
      have ht2 : 2 ≤ t := by omega
      have htm1_t0 : t0 ≤ t - 1 := by omega
      have htm1_1 : 1 ≤ t - 1 := by omega
      have htm1_lt : t - 1 < T := by omega
      have hrec := E.g_exact_recursion hτθ hτu hμ0 hγ0 hγ1 ht2 ht_hi
      have hpsi : (1 - 32 * ε ^ 2) / (1 + 8 * ε ^ 2) ≤
          (1 - E.x (t - 1)) ^ ((3 : ℝ) / 2) / (1 - 2 * E.x (t - 1) + 2 * E.c (t - 1)) :=
        lemma2_psi_lower_bound hε0 hε1
          (E.x_pos hτθ hτu htm1_1 (le_of_lt htm1_lt))
          (E.x_lt_one hτθ hτu htm1_1 (le_of_lt htm1_lt))
          (E.c_nonneg hτθ hτu hτε hρ hμ1 htm1_1 (le_of_lt htm1_lt))
          (hc_bound htm1_t0 (le_of_lt htm1_lt))
          (E.denom_pos hτθ hτu hγ0 hγ1 hμ0 htm1_1 htm1_lt)
      have hg_nn : 0 ≤ E.g (t - 1) := by
        unfold DemandEquilibrium.g
        exact div_nonneg (Real.sqrt_nonneg _)
          (Real.rpow_nonneg (le_of_lt (E.one_sub_x_pos hτθ hτu htm1_1 (le_of_lt htm1_lt))) _)
      have hmul : E.g (t - 1) * ((1 - 32 * ε ^ 2) / (1 + 8 * ε ^ 2)) ≤
          (γ / (1 - gam γ T (t - 1))) * E.g t := by
        rw [← hrec]
        exact mul_le_mul_of_nonneg_left hpsi hg_nn
      have hfac_pos : 0 < (1 - 32 * ε ^ 2) / (1 + 8 * ε ^ 2) := by positivity
      calc E.g (t - 1)
          ≤ (γ / (1 - gam γ T (t - 1))) * E.g t / ((1 - 32 * ε ^ 2) / (1 + 8 * ε ^ 2)) :=
              (le_div_iff₀ hfac_pos).mpr hmul
        _ = (γt / (1 - gam γ T (t - 1))) * E.g t := by
              change _ = (γ * (1 + 8 * ε ^ 2) / (1 - 32 * ε ^ 2) / (1 - gam γ T (t - 1))) * E.g t
              have h1e : (1 - 32 * ε ^ 2) ≠ 0 := ne_of_gt hden_ε
              have h2e : (1 + 8 * ε ^ 2) ≠ 0 := by positivity
              have h1mg : 1 - gam γ T (t - 1) ≠ 0 := by
                have : gam γ T (t - 1) < 1 := pow_lt_one₀ (le_of_lt hγ0) hγ1 (Nat.sub_ne_zero_of_lt htm1_lt)
                linarith
              field_simp [h1e, h2e, h1mg]
    -- Backward induction on k = 0, ..., T - t0
    have hg_ind : ∀ k : ℕ, k ≤ T - t0 →
        E.g (T - k) ≤ 5 * γt ^ k * ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ := by
      intro k
      induction k with
      | zero =>
        intro _; simpa using hgT_le
      | succ k ih =>
        intro hk
        have hstep := hg_step (show t0 + 1 ≤ T - k by omega) (Nat.sub_le T k)
        have hsub : T - k - 1 = T - (k + 1) := by omega
        rw [hsub] at hstep
        have hgam_eq : gam γ T (T - (k + 1)) = γ ^ (k + 1) := by
          unfold gam; congr 1; omega
        rw [hgam_eq] at hstep
        have h1mg : 0 < 1 - γ ^ (k + 1) := by
          have : γ ^ (k + 1) < 1 := pow_lt_one₀ (le_of_lt hγ0) hγ1 (Nat.succ_ne_zero k)
          linarith
        have hprev := ih (by omega)
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp [Finset.mem_Icc]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
        calc E.g (T - (k + 1))
            ≤ (γt / (1 - γ ^ (k + 1))) * E.g (T - k) := hstep
          _ ≤ (γt / (1 - γ ^ (k + 1))) * (5 * γt ^ k * ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹) :=
              mul_le_mul_of_nonneg_left hprev (div_nonneg (le_of_lt hγt_pos) (le_of_lt h1mg))
          _ = 5 * γt ^ (k + 1) * ((1 - γ ^ (k + 1))⁻¹ * ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹) := by
              rw [pow_succ]; ring
          _ = 5 * γt ^ (k + 1) * ∏ j ∈ Finset.Icc 1 (k + 1), (1 - γ ^ j)⁻¹ := by
              rw [hIcc, Finset.prod_insert hnot]
    have hy_bound : ∀ k : ℕ, k ≤ T - t0 → E.y (T - k) ≤ Cγ * γt ^ k := by
      intro k hk
      have h1 : 1 ≤ T - k := by omega
      have hT_le : T - k ≤ T := Nat.sub_le T k
      calc E.y (T - k) ≤ E.g (T - k) := E.y_le_g hτθ hτu h1 hT_le
        _ ≤ 5 * γt ^ k * ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ := hg_ind k hk
        _ ≤ 5 * γt ^ k * Real.exp (γ / (1 - γ) ^ 2) :=
            mul_le_mul_of_nonneg_left (prod_inv_one_sub_pow_bound hγ0 hγ1 k) (by positivity)
        _ = Cγ * γt ^ k := by ring
    -- Bound τ_T / τ_{t0}
    have hprod_bound : ∀ n : ℕ, n ≤ T - t0 →
        E.τ T / E.τ (T - n) ≤ Real.exp (∑ k ∈ Finset.range n, (Cγ * γt ^ k) ^ 2) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, Real.exp_zero]
        rw [div_self (ne_of_gt (E.τ_pos hτθ hτu le_rfl))]
      | succ n ih =>
        intro hn
        have hstep_pos : 1 ≤ T - n := by omega
        have hsub : T - n - 1 = T - (n + 1) := by omega
        have hrat : E.τ (T - n) / E.τ (T - (n + 1)) = 1 + (E.y (T - n)) ^ 2 := by
          rw [← hsub]
          exact E.τ_ratio_eq_one_add_y_sq hτθ hτu hstep_pos (Nat.sub_le T n)
        have hyn : E.y (T - n) ≤ Cγ * γt ^ n := hy_bound n (by omega)
        have hyn_nn : 0 ≤ E.y (T - n) := Real.sqrt_nonneg _
        have h1step : 1 + (E.y (T - n)) ^ 2 ≤ Real.exp ((Cγ * γt ^ n) ^ 2) := by
          calc 1 + (E.y (T - n)) ^ 2
              ≤ 1 + (Cγ * γt ^ n) ^ 2 := by nlinarith
            _ ≤ Real.exp ((Cγ * γt ^ n) ^ 2) := by linarith [Real.add_one_le_exp ((Cγ * γt ^ n) ^ 2)]
        have hsplit : E.τ T / E.τ (T - (n + 1)) =
            (E.τ T / E.τ (T - n)) * (E.τ (T - n) / E.τ (T - (n + 1))) := by
          field_simp [ne_of_gt (E.τ_pos hτθ hτu (Nat.sub_le T n)),
                      ne_of_gt (E.τ_pos hτθ hτu (Nat.sub_le T (n + 1)))]
        rw [hsplit, hrat, Finset.sum_range_succ, Real.exp_add]
        exact mul_le_mul (ih (by omega)) h1step (by positivity) (le_of_lt (Real.exp_pos _))
    have hsum_le : ∑ k ∈ Finset.range (T - t0), (Cγ * γt ^ k) ^ 2 ≤ Cγ ^ 2 / (1 - γt ^ 2) := by
      have hrew : ∑ k ∈ Finset.range (T - t0), (Cγ * γt ^ k) ^ 2 =
          Cγ ^ 2 * ∑ k ∈ Finset.range (T - t0), (γt ^ 2) ^ k := by
        rw [Finset.mul_sum]
        congr 1; ext k; ring
      rw [hrew]
      have hγt2_lt : γt ^ 2 < 1 := by nlinarith
      rw [geom_sum_eq (ne_of_lt hγt2_lt)]
      have h1mg2 : 0 < 1 - γt ^ 2 := by linarith
      have h1 : ((γt ^ 2) ^ (T - t0) - 1) / (γt ^ 2 - 1) = (1 - (γt ^ 2) ^ (T - t0)) / (1 - γt ^ 2) := by
        field_simp [ne_of_gt h1mg2, sub_ne_zero.mpr (ne_of_lt hγt2_lt)]; ring
      rw [h1]
      have h2 : (1 - (γt ^ 2) ^ (T - t0)) / (1 - γt ^ 2) ≤ 1 / (1 - γt ^ 2) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg γt) (T - t0)]) (le_of_lt h1mg2)
      calc Cγ ^ 2 * ((1 - (γt ^ 2) ^ (T - t0)) / (1 - γt ^ 2))
          ≤ Cγ ^ 2 * (1 / (1 - γt ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg Cγ)
        _ = Cγ ^ 2 / (1 - γt ^ 2) := by ring
    have htail : E.τ T / E.τ t0 ≤ Real.exp (Cγ ^ 2 / (1 - γt ^ 2)) := by
      have hsub : T - (T - t0) = t0 := by omega
      have h := hprod_bound (T - t0) le_rfl
      rw [hsub] at h
      exact le_trans h (Real.exp_le_exp.mpr hsum_le)
    have hjump : E.τ t0 / E.τ (t0 - 1) ≤ 1 + Cγ ^ 2 := by
      rw [E.τ_ratio_eq_one_add_y_sq hτθ hτu ht0_1 ht0_T]
      have hy0 : E.y t0 ≤ Cγ := by
        have h := hy_bound (T - t0) le_rfl
        have hsub : T - (T - t0) = t0 := by omega
        rw [hsub] at h
        have hpow : γt ^ (T - t0) ≤ 1 := pow_le_one₀ (le_of_lt hγt_pos) (le_of_lt hγtilde_lt)
        exact le_trans h (by nlinarith [hCγ_pos])
      have hy0_sq : (E.y t0) ^ 2 ≤ Cγ ^ 2 := by
        have hnn : 0 ≤ E.y t0 := Real.sqrt_nonneg _
        exact pow_le_pow_left₀ hnn hy0 2
      linarith
    have hτt0_pos : 0 < E.τ t0 := E.τ_pos hτθ hτu ht0_T
    have hτt0m_pos : 0 < E.τ (t0 - 1) := E.τ_pos hτθ hτu (le_trans (Nat.sub_le t0 1) ht0_T)
    have hsplit : E.τ T / τθ =
        (E.τ (t0 - 1) / τθ) * (E.τ t0 / E.τ (t0 - 1)) * (E.τ T / E.τ t0) := by
      field_simp [ne_of_gt hτθ, ne_of_gt hτt0_pos, ne_of_gt hτt0m_pos]
    rw [hsplit]
    calc (E.τ (t0 - 1) / τθ) * (E.τ t0 / E.τ (t0 - 1)) * (E.τ T / E.τ t0)
        ≤ B0 * (1 + Cγ ^ 2) * Real.exp (Cγ ^ 2 / (1 - γt ^ 2)) := by
          apply mul_le_mul
          · exact mul_le_mul ht0_prev_le hjump (by positivity) (le_of_lt hB0_pos)
          · exact htail
          · exact div_nonneg (le_of_lt (E.τ_pos hτθ hτu le_rfl)) (le_of_lt hτt0_pos)
          · positivity

/-! ### Existence of a Demand-Schedule Equilibrium for Every `T ≥ 1` and `μ ∈ (0, 1]` -/

/-- The positive root `s(B)` of `s² + B s - 1/2 = 0`. -/
noncomputable def quadRoot (B : ℝ) : ℝ := (-B + Real.sqrt (B ^ 2 + 2)) / 2

lemma quadRoot_pos (B : ℝ) : 0 < quadRoot B := by
  unfold quadRoot
  have h1 : B ^ 2 < B ^ 2 + 2 := by linarith
  have h2 : |B| < Real.sqrt (B ^ 2 + 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) h1
  have h3 : B ≤ |B| := le_abs_self B
  linarith

lemma quadRoot_eq (B : ℝ) : (quadRoot B) ^ 2 + B * quadRoot B = 1 / 2 := by
  unfold quadRoot
  have hsq : Real.sqrt (B ^ 2 + 2) ^ 2 = B ^ 2 + 2 := Real.sq_sqrt (by positivity)
  nlinarith [hsq]

lemma quadRoot_continuous : Continuous quadRoot := by
  unfold quadRoot
  fun_prop

lemma quadRoot_lt_one_iff (B : ℝ) : quadRoot B < 1 ↔ -1 / 2 < B := by
  unfold quadRoot
  constructor
  · intro h
    have h1 : Real.sqrt (B ^ 2 + 2) < 2 + B := by linarith
    have h2 : 0 < 2 + B := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
    have hsq : B ^ 2 + 2 < (2 + B) ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by positivity)] at this
      nlinarith
    linarith
  · intro h
    have h2 : 0 < 2 + B := by linarith
    have hsq : B ^ 2 + 2 < (2 + B) ^ 2 := by nlinarith
    have h1 : Real.sqrt (B ^ 2 + 2) < 2 + B := by
      have := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (le_of_lt h2)] at this
    linarith

lemma quadRoot_le_half_add {B : ℝ} (hB : 0 ≤ B) : quadRoot B ≤ Real.sqrt (1 / 2) := by
  have heq := quadRoot_eq B
  have hpos := quadRoot_pos B
  have hsq : (quadRoot B) ^ 2 ≤ 1 / 2 := by nlinarith
  rw [← Real.sqrt_sq (le_of_lt hpos)]
  exact Real.sqrt_le_sqrt hsq

/-- Linear coefficient in the backward quadratic for demand schedules. -/
noncomputable def shootCoef (τε ρ μ γ : ℝ) (T t : ℕ) (m : ℝ) : ℝ :=
  if t = T then -((1 - μ) * (τε / ρ))
  else ((1 - gam γ T t) / gam γ T t) * m - (1 - μ) * (τε / ρ)

lemma shootCoef_continuous (τε ρ μ γ : ℝ) (T t : ℕ) :
    Continuous (shootCoef τε ρ μ γ T t) := by
  unfold shootCoef
  split_ifs <;> fun_prop

/-- One backward step of the clamped demand-schedule shooting state `(τ, m)` where
    `m = μ * h` is the scaled continuation value. When `τ ≤ 0`, it returns `(0, 0)`. -/
noncomputable def shootStep (τu τε ρ μ γ : ℝ) (T t : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 ≤ 0 then (0, 0)
  else
    let k := Real.sqrt (τu / p.1)
    let s := quadRoot (shootCoef τε ρ μ γ T t p.2 * k)
    let keep := max 0 (1 - s ^ 2)
    (p.1 * keep, if 1 ≤ t then gam γ T t * keep ^ 2 / (2 * (k * s)) else 0)

lemma shootStep_fst_eq_pos (τu τε ρ μ γ : ℝ) (T t : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    (shootStep τu τε ρ μ γ T t p).1 =
      p.1 * max 0 (1 - (quadRoot (shootCoef τε ρ μ γ T t p.2 * Real.sqrt (τu / p.1))) ^ 2) := by
  unfold shootStep
  rw [if_neg (not_le.mpr hp)]

lemma shootStep_snd_eq_pos (τu τε ρ μ γ : ℝ) (T t : ℕ) {p : ℝ × ℝ} (hp : 0 < p.1) (ht : 1 ≤ t) :
    (shootStep τu τε ρ μ γ T t p).2 =
      let k := Real.sqrt (τu / p.1)
      let s := quadRoot (shootCoef τε ρ μ γ T t p.2 * k)
      gam γ T t * (max 0 (1 - s ^ 2)) ^ 2 / (2 * (k * s)) := by
  unfold shootStep
  rw [if_neg (not_le.mpr hp)]
  dsimp only
  rw [if_pos ht]

lemma shootStep_fst_nonneg (τu τε ρ μ γ : ℝ) (T t : ℕ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    0 ≤ (shootStep τu τε ρ μ γ T t p).1 := by
  by_cases h : p.1 ≤ 0
  · unfold shootStep; rw [if_pos h]
  · rw [shootStep_fst_eq_pos τu τε ρ μ γ T t (not_le.mp h)]
    exact mul_nonneg hp (le_max_left _ _)

lemma shootStep_fst_le (τu τε ρ μ γ : ℝ) (T t : ℕ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    (shootStep τu τε ρ μ γ T t p).1 ≤ p.1 := by
  by_cases h : p.1 ≤ 0
  · unfold shootStep; rw [if_pos h]; exact hp
  · rw [shootStep_fst_eq_pos τu τε ρ μ γ T t (not_le.mp h)]
    have hkeep : max 0 (1 - (quadRoot (shootCoef τε ρ μ γ T t p.2 * Real.sqrt (τu / p.1))) ^ 2) ≤ 1 :=
      max_le (by norm_num) (by linarith [sq_nonneg (quadRoot (shootCoef τε ρ μ γ T t p.2 * Real.sqrt (τu / p.1)))])
    exact mul_le_of_le_one_right hp hkeep

lemma shootStep_fst_continuousAt (τu τε ρ μ γ : ℝ) (T t : ℕ) (hτu : 0 < τu)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => (shootStep τu τε ρ μ γ T t q).1) p := by
  have hnhd : {q : ℝ × ℝ | 0 < q.1} ∈ nhds p :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hp
  have hk : ContinuousAt (fun q : ℝ × ℝ => Real.sqrt (τu / q.1)) p :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.div continuousAt_fst (ne_of_gt hp))
  have hc : ContinuousAt (fun q : ℝ × ℝ => shootCoef τε ρ μ γ T t q.2) p :=
    (shootCoef_continuous τε ρ μ γ T t).continuousAt.comp continuousAt_snd
  have hs : ContinuousAt (fun q : ℝ × ℝ =>
      quadRoot (shootCoef τε ρ μ γ T t q.2 * Real.sqrt (τu / q.1))) p :=
    quadRoot_continuous.continuousAt.comp (hc.mul hk)
  have hmax : ContinuousAt (fun q : ℝ × ℝ =>
      max (0 : ℝ) (1 - (quadRoot (shootCoef τε ρ μ γ T t q.2 * Real.sqrt (τu / q.1))) ^ 2)) p :=
    ContinuousAt.sup continuousAt_const (continuousAt_const.sub (hs.pow 2))
  have hcont : ContinuousAt (fun q : ℝ × ℝ =>
      q.1 * max (0 : ℝ) (1 - (quadRoot (shootCoef τε ρ μ γ T t q.2 * Real.sqrt (τu / q.1))) ^ 2)) p :=
    continuousAt_fst.mul hmax
  refine hcont.congr ?_
  filter_upwards [hnhd] with q hq
  exact (shootStep_fst_eq_pos τu τε ρ μ γ T t hq).symm

lemma shootStep_snd_continuousAt (τu τε ρ μ γ : ℝ) (T t : ℕ) (hτu : 0 < τu)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => (shootStep τu τε ρ μ γ T t q).2) p := by
  by_cases ht : 1 ≤ t
  · have hnhd : {q : ℝ × ℝ | 0 < q.1} ∈ nhds p :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hp
    have hk : ContinuousAt (fun q : ℝ × ℝ => Real.sqrt (τu / q.1)) p :=
      Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.div continuousAt_fst (ne_of_gt hp))
    have hc : ContinuousAt (fun q : ℝ × ℝ => shootCoef τε ρ μ γ T t q.2) p :=
      (shootCoef_continuous τε ρ μ γ T t).continuousAt.comp continuousAt_snd
    have hs : ContinuousAt (fun q : ℝ × ℝ =>
        quadRoot (shootCoef τε ρ μ γ T t q.2 * Real.sqrt (τu / q.1))) p :=
      quadRoot_continuous.continuousAt.comp (hc.mul hk)
    have hden_ne : 2 * (Real.sqrt (τu / p.1) *
        quadRoot (shootCoef τε ρ μ γ T t p.2 * Real.sqrt (τu / p.1))) ≠ 0 := by
      have hk_p : 0 < Real.sqrt (τu / p.1) := Real.sqrt_pos.mpr (div_pos hτu hp)
      have hs_p : 0 < quadRoot (shootCoef τε ρ μ γ T t p.2 * Real.sqrt (τu / p.1)) := quadRoot_pos _
      positivity
    have hcont : ContinuousAt (fun q : ℝ × ℝ =>
        gam γ T t *
          (max 0 (1 - (quadRoot (shootCoef τε ρ μ γ T t q.2 * Real.sqrt (τu / q.1))) ^ 2)) ^ 2 /
          (2 * (Real.sqrt (τu / q.1) *
            quadRoot (shootCoef τε ρ μ γ T t q.2 * Real.sqrt (τu / q.1))))) p :=
      (continuousAt_const.mul ((continuousAt_const.max (continuousAt_const.sub (hs.pow 2))).pow 2)).div
        (continuousAt_const.mul (hk.mul hs)) hden_ne
    refine hcont.congr ?_
    filter_upwards [hnhd] with q hq
    exact (shootStep_snd_eq_pos τu τε ρ μ γ T t hq ht).symm
  · have hnhd : {q : ℝ × ℝ | 0 < q.1} ∈ nhds p :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hp
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hnhd] with q hq
    unfold shootStep
    rw [if_neg (not_le.mpr hq)]
    dsimp only
    rw [if_neg ht]

/-- Iterated clamped backward shooting state after `k` steps starting from `(τT, 0)` at round `T`. -/
noncomputable def shootIter (τu τε ρ μ γ : ℝ) (T : ℕ) : ℕ → ℝ → ℝ × ℝ
  | 0, τT => (τT, 0)
  | k + 1, τT => shootStep τu τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k τT)

lemma shootIter_fst_nonneg (τu τε ρ μ γ : ℝ) (T : ℕ) :
    ∀ k τT, 0 ≤ τT → 0 ≤ (shootIter τu τε ρ μ γ T k τT).1 := by
  intro k
  induction k with
  | zero => intro τT h; exact h
  | succ k ih =>
    intro τT h
    exact shootStep_fst_nonneg τu τε ρ μ γ T (T - k) (ih τT h)

lemma shootIter_snd_nonneg (τu τε ρ μ γ : ℝ) (T : ℕ) (hτu : 0 < τu) (hγ0 : 0 < γ) :
    ∀ k τT, 0 ≤ τT → 0 ≤ (shootIter τu τε ρ μ γ T k τT).2 := by
  intro k
  induction k with
  | zero => intro τT _; exact le_rfl
  | succ k _ =>
    intro τT _
    unfold shootIter shootStep
    split_ifs with hle
    · exact le_rfl
    · have hpos : 0 < (shootIter τu τε ρ μ γ T k τT).1 := not_le.mp hle
      have hg : 0 < gam γ T (T - k) := pow_pos hγ0 _
      have hk : 0 < Real.sqrt (τu / (shootIter τu τε ρ μ γ T k τT).1) :=
        Real.sqrt_pos.mpr (div_pos hτu hpos)
      have hs : 0 < quadRoot (shootCoef τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k τT).2 *
          Real.sqrt (τu / (shootIter τu τε ρ μ γ T k τT).1)) := quadRoot_pos _
      positivity
    · exact le_rfl

lemma shootIter_continuous (τu τε ρ μ γ : ℝ) (T : ℕ) (hτu : 0 < τu) :
    ∀ k : ℕ, Continuous (fun τT : ℝ => (shootIter τu τε ρ μ γ T k τT).1) ∧
      (∀ τT : ℝ, 0 < (shootIter τu τε ρ μ γ T k τT).1 →
        ContinuousAt (fun x : ℝ => (shootIter τu τε ρ μ γ T k x).2) τT) := by
  intro k
  induction k with
  | zero =>
    exact ⟨continuous_id, fun _ _ => continuousAt_const⟩
  | succ k ih =>
    constructor
    · rw [continuous_iff_continuousAt]
      intro τT
      change ContinuousAt (fun x => (shootStep τu τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k x)).1) τT
      by_cases hpos : 0 < (shootIter τu τε ρ μ γ T k τT).1
      · have hpair : ContinuousAt (fun x => shootIter τu τε ρ μ γ T k x) τT :=
          ih.1.continuousAt.prodMk (ih.2 τT hpos)
        exact (shootStep_fst_continuousAt τu τε ρ μ γ T (T - k) hτu hpos).comp hpair
      · push_neg at hpos
        rw [Metric.continuousAt_iff]
        intro ε hε
        rcases Metric.continuousAt_iff.mp ih.1.continuousAt ε hε with ⟨δ, hδ, hball⟩
        refine ⟨δ, hδ, ?_⟩
        intro x hx
        have hval0 : (shootStep τu τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k τT)).1 = 0 := by
          unfold shootStep; simp only [hpos, ↓reduceIte]
        rw [hval0, Real.dist_eq, sub_zero]
        by_cases hxle : (shootIter τu τε ρ μ γ T k x).1 ≤ 0
        · have hx0 : (shootStep τu τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k x)).1 = 0 := by
            unfold shootStep; simp only [hxle, ↓reduceIte]
          rw [hx0, abs_zero]; exact hε
        · have hxpos : 0 ≤ (shootIter τu τε ρ μ γ T k x).1 := le_of_lt (not_le.mp hxle)
          have h1 : 0 ≤ (shootStep τu τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k x)).1 :=
            shootStep_fst_nonneg τu τε ρ μ γ T (T - k) hxpos
          have h2 : (shootStep τu τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k x)).1 ≤
              (shootIter τu τε ρ μ γ T k x).1 :=
            shootStep_fst_le τu τε ρ μ γ T (T - k) hxpos
          rw [abs_of_nonneg h1]
          have hdist := hball hx
          rw [Real.dist_eq] at hdist
          have hlt : (shootIter τu τε ρ μ γ T k x).1 < ε := by linarith [abs_lt.mp hdist]
          exact lt_of_le_of_lt h2 hlt
    · intro τT hpos
      have hprev_pos : 0 < (shootIter τu τε ρ μ γ T k τT).1 := by
        by_contra h
        push_neg at h
        have : (shootIter τu τε ρ μ γ T (k + 1) τT).1 = 0 := by
          unfold shootIter shootStep; simp only [h, ↓reduceIte]
        linarith
      have hpair : ContinuousAt (fun x => shootIter τu τε ρ μ γ T k x) τT :=
        ih.1.continuousAt.prodMk (ih.2 τT hprev_pos)
      exact (shootStep_snd_continuousAt τu τε ρ μ γ T (T - k) hτu hprev_pos).comp hpair

lemma shootIter_fst_anti_step (τu τε ρ μ γ : ℝ) (T : ℕ)
    (k : ℕ) {τT : ℝ} (hτT : 0 ≤ τT) :
    (shootIter τu τε ρ μ γ T (k + 1) τT).1 ≤ (shootIter τu τε ρ μ γ T k τT).1 :=
  shootStep_fst_le τu τε ρ μ γ T (T - k) (shootIter_fst_nonneg τu τε ρ μ γ T k τT hτT)

lemma shootIter_fst_ge_quarter_pow (τu τε ρ μ γ : ℝ) (T : ℕ)
    (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ k : ℕ, ∀ {τT : ℝ},
      (4 : ℝ) ^ k * (16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu) < τT →
      τT / (4 : ℝ) ^ k ≤ (shootIter τu τε ρ μ γ T k τT).1 := by
  intro k
  induction k with
  | zero =>
    intro τT _
    simp [shootIter]
  | succ k ih =>
    intro τT hbig
    have hb_nn : 0 ≤ (1 - μ) * (τε / ρ) := mul_nonneg (by linarith) (le_of_lt (div_pos hτε hρ))
    have hτT_nn : 0 ≤ τT := le_trans (by positivity) (le_of_lt hbig)
    have hprev_big : (4 : ℝ) ^ k * (16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu) < τT := by
      have hpow : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k]
      have hnonneg : 0 ≤ 16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu := by positivity
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hnonneg) hbig
    have hprev_ge : τT / (4 : ℝ) ^ k ≤ (shootIter τu τε ρ μ γ T k τT).1 := ih hprev_big
    have hprev_gt : 16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu < (shootIter τu τε ρ μ γ T k τT).1 := by
      have hdiv : 16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu < τT / (4 : ℝ) ^ k := by
        rw [lt_div_iff₀ (pow_pos (by norm_num) k)]
        linarith
      exact lt_of_lt_of_le hdiv hprev_ge
    have hprev_pos : 0 < (shootIter τu τε ρ μ γ T k τT).1 :=
      lt_of_le_of_lt (by positivity) hprev_gt
    -- Show b * k < 1/4
    have hbk_lt : ((1 - μ) * (τε / ρ)) * Real.sqrt (τu / (shootIter τu τε ρ μ γ T k τT).1) ≤ 1 / 4 := by
      have hsq : (((1 - μ) * (τε / ρ)) * Real.sqrt (τu / (shootIter τu τε ρ μ γ T k τT).1)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hτu hprev_pos))]
        rw [← mul_div_assoc, div_le_iff₀ hprev_pos]
        linarith
      nlinarith [mul_nonneg hb_nn (Real.sqrt_nonneg (τu / (shootIter τu τε ρ μ γ T k τT).1))]
    -- Since m ≥ 0 and 0 < g ≤ 1, B ≥ -b * k ≥ -1/4
    have hm_nn : 0 ≤ (shootIter τu τε ρ μ γ T k τT).2 :=
      shootIter_snd_nonneg τu τε ρ μ γ T hτu hγ0 k τT hτT_nn
    set B : ℝ := shootCoef τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k τT).2 *
        Real.sqrt (τu / (shootIter τu τε ρ μ γ T k τT).1)
    have hB_ge : -1 / 4 ≤ B := by
      have hfirst : -((1 - μ) * (τε / ρ)) ≤
          shootCoef τε ρ μ γ T (T - k) (shootIter τu τε ρ μ γ T k τT).2 := by
        unfold shootCoef
        split_ifs
        · exact le_rfl
        · have hg_pos : 0 < gam γ T (T - k) := pow_pos hγ0 _
          have hg_le1 : gam γ T (T - k) ≤ 1 := pow_le_one₀ (le_of_lt hγ0) (le_of_lt hγ1)
          have hterm : 0 ≤ ((1 - gam γ T (T - k)) / gam γ T (T - k)) *
              (shootIter τu τε ρ μ γ T k τT).2 :=
            mul_nonneg (div_nonneg (by linarith) (le_of_lt hg_pos)) hm_nn
          linarith
      have hk_nn : 0 ≤ Real.sqrt (τu / (shootIter τu τε ρ μ γ T k τT).1) := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_right hfirst hk_nn
      linarith
    have hs_sq_le : (quadRoot B) ^ 2 ≤ 3 / 4 := by
      have heq := quadRoot_eq B
      have hpos := quadRoot_pos B
      have hs_le : quadRoot B ≤ 1 := le_of_lt ((quadRoot_lt_one_iff B).mpr (by linarith))
      have h1 : (quadRoot B) ^ 2 - (1 / 4) * quadRoot B ≤ 1 / 2 := by nlinarith
      linarith
    have hstep_eq : (shootIter τu τε ρ μ γ T (k + 1) τT).1 =
        (shootIter τu τε ρ μ γ T k τT).1 * max 0 (1 - (quadRoot B) ^ 2) := by
      change (if (shootIter τu τε ρ μ γ T k τT).1 ≤ 0 then ((0 : ℝ), (0 : ℝ))
        else ((shootIter τu τε ρ μ γ T k τT).1 * max 0 (1 - (quadRoot B) ^ 2), _)).1 = _
      rw [if_neg (not_le.mpr hprev_pos)]
    rw [hstep_eq]
    have h1mx : (1 : ℝ) / 4 ≤ max 0 (1 - (quadRoot B) ^ 2) :=
      le_trans (by linarith) (le_max_right _ _)
    calc τT / (4 : ℝ) ^ (k + 1)
        = (τT / (4 : ℝ) ^ k) * (1 / 4) := by rw [pow_succ]; ring
      _ ≤ (shootIter τu τε ρ μ γ T k τT).1 * max 0 (1 - (quadRoot B) ^ 2) :=
          mul_le_mul hprev_ge h1mx (by norm_num) (le_of_lt hprev_pos)

/-- **Existence Theorem (Demand Schedules).**
    For every `τθ, τu, τε, ρ > 0`, `γ ∈ (0, 1)`, `μ ∈ (0, 1]`, and `T ≥ 1`, there exists a
    `DemandEquilibrium` satisfying all raw equations of MV2001 Prop. A1 (p. 247) /
    Vives 2009 Ex. 9.8 (pp. 50–51). -/
theorem demand_equilibrium_exists
    (τθ τu τε ρ μ γ : ℝ) (T : ℕ)
    (hτθ : 0 < τθ) (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hT : 1 ≤ T) :
    Nonempty (DemandEquilibrium τθ τu τε ρ μ γ T) := by
  let f : ℝ → ℝ := fun τT => (shootIter τu τε ρ μ γ T T τT).1
  have hf_cont : Continuous f := (shootIter_continuous τu τε ρ μ γ T hτu T).1
  have hf0 : f 0 = 0 := by
    have : ∀ k, (shootIter τu τε ρ μ γ T k 0).1 = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => unfold shootIter shootStep; simp [ih]
    exact this T
  let τ_hi : ℝ := max (4 ^ T * (16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu) + 1) (4 ^ T * τθ)
  have hτhi_pos : 0 < τ_hi := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hf_hi : τθ ≤ f τ_hi := by
    have hbig : (4 : ℝ) ^ T * (16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu) < τ_hi :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hge := shootIter_fst_ge_quarter_pow τu τε ρ μ γ T hτu hτε hρ hμ0 hμ1 hγ0 hγ1 T hbig
    have hle : τθ ≤ τ_hi / (4 : ℝ) ^ T := by
      rw [le_div_iff₀ (pow_pos (by norm_num) T)]
      linarith [le_max_right (4 ^ T * (16 * ((1 - μ) * (τε / ρ)) ^ 2 * τu) + 1) (4 ^ T * τθ)]
    exact le_trans hle hge
  have hmem : τθ ∈ Set.Icc (f 0) (f τ_hi) := ⟨by linarith, hf_hi⟩
  obtain ⟨τT, hτT_mem, hτT_eq⟩ := intermediate_value_Icc (le_of_lt hτhi_pos) hf_cont.continuousOn hmem
  have hτT_nn : 0 ≤ τT := hτT_mem.1
  have hpos_all : ∀ k : ℕ, k ≤ T → 0 < (shootIter τu τε ρ μ γ T k τT).1 := by
    intro k hk
    have hmono : ∀ j : ℕ, k ≤ j → (shootIter τu τε ρ μ γ T j τT).1 ≤ (shootIter τu τε ρ μ γ T k τT).1 := by
      intro j hkj
      induction j with
      | zero =>
        have : k = 0 := Nat.eq_zero_of_le_zero hkj
        rw [this]
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
        · exact le_rfl
        · exact le_trans (shootIter_fst_anti_step τu τε ρ μ γ T j hτT_nn) (ih (Nat.le_of_lt_succ hlt))
    have hT_pos : 0 < (shootIter τu τε ρ μ γ T T τT).1 := by
      change 0 < f τT; rw [hτT_eq]; exact hτθ
    exact lt_of_lt_of_le hT_pos (hmono T hk)
  let τfn : ℕ → ℝ := fun t => (shootIter τu τε ρ μ γ T (T - t) τT).1
  let mfn : ℕ → ℝ := fun t => (shootIter τu τε ρ μ γ T (T - t) τT).2
  let kfn : ℕ → ℝ := fun t => Real.sqrt (τu / τfn t)
  let Bfn : ℕ → ℝ := fun t => shootCoef τε ρ μ γ T t (mfn t) * kfn t
  let sfn : ℕ → ℝ := fun t => quadRoot (Bfn t)
  let lamfn : ℕ → ℝ := fun t => kfn t * sfn t
  let Afn : ℕ → ℝ := fun t => (sfn t) ^ 2 / lamfn t
  let αfn : ℕ → ℝ := fun t => (Afn t - (1 - μ) * (τε / ρ)) / μ
  let hfn : ℕ → ℝ := fun t => mfn t / μ
  have hτfn_pos : ∀ {t : ℕ}, t ≤ T → 0 < τfn t := fun {t} ht => hpos_all (T - t) (Nat.sub_le T t)
  have hprod_eq : ∀ {t : ℕ}, t ≤ T → lamfn t * Afn t = (sfn t) ^ 2 := by
    intro t htT
    have hpos_t : 0 < τfn t := hτfn_pos htT
    have hlam_pos : 0 < lamfn t := mul_pos (Real.sqrt_pos.mpr (div_pos hτu hpos_t)) (quadRoot_pos _)
    exact mul_div_cancel₀ _ (ne_of_gt hlam_pos)
  have hsub_eq : ∀ {t : ℕ}, t ≤ T →
      (sfn t) ^ 2 = μ * αfn t * lamfn t + (1 - μ) * (τε / ρ) * lamfn t := by
    intro t htT
    rw [← hprod_eq htT]
    change lamfn t * Afn t = μ * ((Afn t - (1 - μ) * (τε / ρ)) / μ) * lamfn t + (1 - μ) * (τε / ρ) * lamfn t
    field_simp [ne_of_gt hμ0]
    ring
  have hstep_eq : ∀ {t : ℕ}, 1 ≤ t → t ≤ T →
      τfn (t - 1) = τfn t * (1 - (sfn t) ^ 2) ∧
      mfn (t - 1) = gam γ T t * (1 - (sfn t) ^ 2) ^ 2 / (2 * lamfn t) := by
    intro t ht1 htT
    have hsub : T - (t - 1) = (T - t) + 1 := by omega
    have hsub2 : T - (T - t) = t := by omega
    have hpos_t : 0 < τfn t := hτfn_pos htT
    have hpos_tm : 0 < τfn (t - 1) := hτfn_pos (le_trans (Nat.sub_le t 1) htT)
    have h1 : τfn (t - 1) = τfn t * max 0 (1 - (sfn t) ^ 2) := by
      change (shootIter τu τε ρ μ γ T (T - (t - 1)) τT).1 = _
      rw [hsub]
      change (shootStep τu τε ρ μ γ T (T - (T - t)) (τfn t, mfn t)).1 = _
      rw [hsub2]
      unfold shootStep
      rw [if_neg (not_le.mpr hpos_t)]
    have hlt1 : (sfn t) ^ 2 < 1 := by
      by_contra h
      push_neg at h
      rw [max_eq_left (by linarith), mul_zero] at h1
      linarith
    have hmax_eq : max 0 (1 - (sfn t) ^ 2) = 1 - (sfn t) ^ 2 := max_eq_right (by linarith)
    have h2 : mfn (t - 1) = gam γ T t * (1 - (sfn t) ^ 2) ^ 2 / (2 * lamfn t) := by
      change (shootIter τu τε ρ μ γ T (T - (t - 1)) τT).2 = _
      rw [hsub]
      change (shootStep τu τε ρ μ γ T (T - (T - t)) (τfn t, mfn t)).2 = _
      rw [hsub2, shootStep_snd_eq_pos τu τε ρ μ γ T t hpos_t ht1]
      dsimp only
      change gam γ T t * (max 0 (1 - (sfn t) ^ 2)) ^ 2 / (2 * lamfn t) = _
      rw [hmax_eq]
    rw [hmax_eq] at h1
    exact ⟨h1, h2⟩
  refine ⟨{
    τ := τfn
    A := Afn
    lam := lamfn
    α := αfn
    h := hfn
    hτ0 := by show (shootIter τu τε ρ μ γ T (T - 0) τT).1 = τθ; rw [Nat.sub_zero]; exact hτT_eq
    hτ_eq := by
      intro t ht1 htT
      obtain ⟨hprev, _⟩ := hstep_eq ht1 htT
      have hpos_t : 0 < τfn t := hτfn_pos htT
      have hs_pos : 0 < sfn t := quadRoot_pos _
      have hk_pos : 0 < kfn t := Real.sqrt_pos.mpr (div_pos hτu hpos_t)
      have hA_sq : τu * (Afn t) ^ 2 = τfn t * (sfn t) ^ 2 := by
        show τu * ((sfn t) ^ 2 / (kfn t * sfn t)) ^ 2 = _
        have hksq : (kfn t) ^ 2 = τu / τfn t := Real.sq_sqrt (le_of_lt (div_pos hτu hpos_t))
        field_simp [ne_of_gt hs_pos, ne_of_gt hk_pos]
        rw [hksq]
        field_simp [ne_of_gt hpos_t]
      linarith
    hA_eq := by
      intro t _ _
      show Afn t = μ * ((Afn t - (1 - μ) * (τε / ρ)) / μ) + (1 - μ) * (τε / ρ)
      field_simp [ne_of_gt hμ0]
      ring
    hlameq := by
      intro t ht1 htT
      have hpos_t : 0 < τfn t := hτfn_pos htT
      have hs_pos : 0 < sfn t := quadRoot_pos _
      have hk_pos : 0 < kfn t := Real.sqrt_pos.mpr (div_pos hτu hpos_t)
      have hksq : (kfn t) ^ 2 = τu / τfn t := Real.sq_sqrt (le_of_lt (div_pos hτu hpos_t))
      show kfn t * sfn t = τu * ((sfn t) ^ 2 / (kfn t * sfn t)) / τfn t
      field_simp [ne_of_gt hk_pos, ne_of_gt hs_pos, ne_of_gt hpos_t]
      rw [hksq]
      field_simp [ne_of_gt hpos_t]
    hα_eq := by
      intro t ht1 htT
      have hpos_t : 0 < τfn t := hτfn_pos (le_of_lt htT)
      have hlam_pos : 0 < lamfn t := mul_pos (Real.sqrt_pos.mpr (div_pos hτu hpos_t)) (quadRoot_pos _)
      have hg_pos : 0 < gam γ T t := pow_pos hγ0 _
      have hqeq : (sfn t) ^ 2 + Bfn t * sfn t = 1 / 2 := quadRoot_eq (Bfn t)
      have hBs : Bfn t * sfn t = (((1 - gam γ T t) / gam γ T t) * mfn t - (1 - μ) * (τε / ρ)) * lamfn t := by
        show shootCoef τε ρ μ γ T t (mfn t) * kfn t * sfn t = _
        unfold shootCoef
        simp only [Nat.ne_of_lt htT, ↓reduceIte]
        ring
      have hsub := hsub_eq (le_of_lt htT)
      have hmu_h : μ * hfn t = mfn t := by
        show μ * (mfn t / μ) = mfn t; field_simp [ne_of_gt hμ0]
      show αfn t = (gam γ T t - 2 * (1 - gam γ T t) * μ * lamfn t * hfn t) / (2 * gam γ T t * μ * lamfn t)
      rw [show 2 * (1 - gam γ T t) * μ * lamfn t * hfn t = 2 * (1 - gam γ T t) * lamfn t * (μ * hfn t) by ring,
          hmu_h]
      rw [hBs, hsub] at hqeq
      have hqeq2 : μ * αfn t * lamfn t + ((1 - gam γ T t) / gam γ T t) * mfn t * lamfn t = 1 / 2 := by
        linarith
      have hmul_g : 2 * gam γ T t * μ * lamfn t * αfn t =
          gam γ T t - 2 * (1 - gam γ T t) * lamfn t * mfn t := by
        field_simp [ne_of_gt hg_pos] at hqeq2
        linarith
      have hden_ne : 2 * gam γ T t * μ * lamfn t ≠ 0 := by positivity
      exact eq_div_of_mul_eq hden_ne (by linarith)
    hh_eq := by
      intro t ht2 htT
      have ht1 : 1 ≤ t := le_trans (by norm_num) ht2
      obtain ⟨_, hm_eq⟩ := hstep_eq ht1 htT
      have hpos_t : 0 < τfn t := hτfn_pos htT
      have hlam_pos : 0 < lamfn t := mul_pos (Real.sqrt_pos.mpr (div_pos hτu hpos_t)) (quadRoot_pos _)
      have hprod := hprod_eq htT
      have hsub := hsub_eq htT
      have hqeq : (sfn t) ^ 2 + Bfn t * sfn t = 1 / 2 := quadRoot_eq (Bfn t)
      have hbracket : gam γ T t * (μ * αfn t) + (1 - gam γ T t) * mfn t = gam γ T t / (2 * lamfn t) := by
        rcases Nat.eq_or_lt_of_le htT with rfl | hlt
        · have hBs : Bfn t * sfn t = -((1 - μ) * (τε / ρ)) * lamfn t := by
            show shootCoef τε ρ μ γ t t (mfn t) * kfn t * sfn t = _
            unfold shootCoef; simp; ring
          rw [hBs, hsub] at hqeq
          simp only [gam, Nat.sub_self, pow_zero, sub_self, zero_mul, add_zero, one_mul]
          field_simp [ne_of_gt hlam_pos]
          linarith
        · have hg_pos : 0 < gam γ T t := pow_pos hγ0 _
          have hBs : Bfn t * sfn t = (((1 - gam γ T t) / gam γ T t) * mfn t - (1 - μ) * (τε / ρ)) * lamfn t := by
            show shootCoef τε ρ μ γ T t (mfn t) * kfn t * sfn t = _
            unfold shootCoef; simp only [Nat.ne_of_lt hlt, ↓reduceIte]; ring
          rw [hBs, hsub] at hqeq
          have hqeq2 : μ * αfn t * lamfn t + ((1 - gam γ T t) / gam γ T t) * mfn t * lamfn t = 1 / 2 := by
            linarith
          have hmul_g : 2 * lamfn t * (gam γ T t * (μ * αfn t) + (1 - gam γ T t) * mfn t) = gam γ T t := by
            field_simp [ne_of_gt hg_pos] at hqeq2
            linarith
          exact eq_div_of_mul_eq (by positivity) (by linarith)
      show mfn (t - 1) / μ = (1 - lamfn t * Afn t) ^ 2 * (gam γ T t * αfn t + (1 - gam γ T t) * (mfn t / μ))
      rw [hprod, hm_eq]
      have hmul : gam γ T t * αfn t + (1 - gam γ T t) * (mfn t / μ) =
          (gam γ T t * (μ * αfn t) + (1 - gam γ T t) * mfn t) / μ := by
        field_simp [ne_of_gt hμ0]
      rw [hmul, hbracket]
      field_simp [ne_of_gt hμ0, ne_of_gt hlam_pos]
    hh_T := by
      show (shootIter τu τε ρ μ γ T (T - T) τT).2 / μ = 0
      simp [shootIter]
    hα_T := by
      have hsub := hsub_eq le_rfl
      have hqeq : (sfn T) ^ 2 + Bfn T * sfn T = 1 / 2 := quadRoot_eq (Bfn T)
      have hBs : Bfn T * sfn T = -((1 - μ) * (τε / ρ)) * lamfn T := by
        show shootCoef τε ρ μ γ T T (mfn T) * kfn T * sfn T = _
        unfold shootCoef; simp; ring
      rw [hBs, hsub] at hqeq
      linarith
    hSOC := by
      intro t ht1 htT
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hτu (hτfn_pos htT))) (quadRoot_pos _)
  }⟩

/-- Combined theorem: for fixed parameters, there exists a finite `C > 0` independent of `T ≥ 1`
    and `μ ∈ (0, 1]` such that a demand-schedule equilibrium exists for every `T ≥ 1` and
    `μ ∈ (0, 1]`, and every such equilibrium satisfies `E.τ T / τθ ≤ C`. -/
theorem demand_exists_and_bounded
    (τθ τu τε ρ γ : ℝ)
    (hτθ : 0 < τθ) (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ) (μ : ℝ), 1 ≤ T → 0 < μ → μ ≤ 1 →
        (∃ E : DemandEquilibrium τθ τu τε ρ μ γ T, E.τ T / τθ ≤ C) ∧
        (∀ E : DemandEquilibrium τθ τu τε ρ μ γ T, E.τ T / τθ ≤ C) := by
  obtain ⟨C, hC_pos, hbound⟩ := demand_precision_uniform_bound τθ τu τε ρ γ hτθ hτu hτε hρ hγ0 hγ1
  refine ⟨C, hC_pos, ?_⟩
  intro T μ hT hμ0 hμ1
  obtain ⟨E⟩ := demand_equilibrium_exists τθ τu τε ρ μ γ T hτθ hτu hτε hρ hμ0 hμ1 hγ0 hγ1 hT
  exact ⟨⟨E, hbound T μ hT hμ0 hμ1 E⟩, hbound T μ hT hμ0 hμ1⟩

/-! ### Exact Rational Two-Round Witness (`T = 2`, `μ = 1/2`) -/

/-- Exact rational two-round witness satisfying all raw MV2001 Prop. A1 / Vives Ex. 9.8
    equations simultaneously:
    `T = 2`, `τθ = τu = τε = 1`, `μ = 1/2`, `ρ = 48/35`, `γ = 9/44`, `a = 35/48`,
    `τ₀ = 1`, `τ₁ = 25/16`, `τ₂ = 625/144`,
    `A₁ = 3/4`, `A₂ = 5/3`, `λ₁ = 12/25`, `λ₂ = 48/125`,
    `α₁ = 37/48`, `α₂ = 125/48`, `h₁ = 27/80`, `h₂ = 0`. -/
noncomputable def concreteDemand2 : DemandEquilibrium 1 1 1 (48 / 35) (1 / 2) (9 / 44) 2 where
  τ := fun t => match t with | 0 => 1 | 1 => 25 / 16 | _ => 625 / 144
  A := fun t => match t with | 1 => 3 / 4 | _ => 5 / 3
  lam := fun t => match t with | 1 => 12 / 25 | _ => 48 / 125
  α := fun t => match t with | 1 => 37 / 48 | _ => 125 / 48
  h := fun t => match t with | 1 => 27 / 80 | _ => 0
  hτ0 := rfl
  hτ_eq := by intro t ht1 ht2; interval_cases t <;> norm_num
  hA_eq := by intro t ht1 ht2; interval_cases t <;> norm_num
  hlameq := by intro t ht1 ht2; interval_cases t <;> norm_num
  hα_eq := by intro t ht1 ht2; interval_cases t; unfold gam; norm_num
  hh_eq := by intro t ht1 ht2; interval_cases t; unfold gam; norm_num
  hh_T := rfl
  hα_T := by norm_num
  hSOC := by intro t ht1 ht2; interval_cases t <;> norm_num

#print axioms MedranoVivesDemand.DemandEquilibrium.mu_h_cancel
#print axioms MedranoVivesDemand.DemandEquilibrium.g_exact_recursion
#print axioms MedranoVivesDemand.lemma2_psi_lower_bound
#print axioms MedranoVivesDemand.prod_inv_one_sub_pow_bound
#print axioms MedranoVivesDemand.demand_precision_uniform_bound
#print axioms MedranoVivesDemand.demand_equilibrium_exists
#print axioms MedranoVivesDemand.demand_exists_and_bounded
#print axioms MedranoVivesDemand.concreteDemand2

end MedranoVivesDemand
