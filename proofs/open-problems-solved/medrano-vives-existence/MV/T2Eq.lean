import Mathlib

/-!
Market orders, two rounds (T2.md). The structure is word for word that of `Main.lean`.
-/

namespace MVT2

/-- Exact raw equilibrium system of Medrano & Vives (2001, Prop. 1, p. 228) and
Vives (2009, Ch. 9, Prop. 9.3, p. 29) for **market orders**.
Indexed by `t : ℕ` with active rounds `1 ≤ t ≤ T` and initial precision `τ 0 = τθ`.
None of the Corollary (p. 30) inequalities are assumed; all are proved below from `hSOC`. -/
structure LinearEquilibrium (T : ℕ) (τθ τu τε ρ μ γ : ℝ) where
  hT : 1 ≤ T
  hτθ : 0 < τθ
  hτu : 0 < τu
  hτε : 0 < τε
  hρ : 0 < ρ
  hμ_pos : 0 < μ
  hμ_le : μ ≤ 1
  hγ_pos : 0 < γ
  hγ_lt : γ < 1
  τ : ℕ → ℝ
  lam : ℕ → ℝ
  a : ℕ → ℝ
  α : ℕ → ℝ
  A : ℕ → ℝ
  h : ℕ → ℝ
  hτ0 : τ 0 = τθ
  hA_eq : ∀ t, 1 ≤ t → t ≤ T → A t = μ * α t + (1 - μ) * a t
  hτ_rec : ∀ t, 1 ≤ t → t ≤ T → τ t = τ (t - 1) + τu * (A t) ^ 2
  hlameq : ∀ t, 1 ≤ t → t ≤ T → lam t = τu * A t / τ t
  ha_eq : ∀ t, 1 ≤ t → t ≤ T → a t = (ρ * (τε⁻¹ + (τ (t - 1))⁻¹ - (τ t)⁻¹))⁻¹
  hα_T : 2 * μ * α T * lam T = 1 - (1 - μ) * lam T * a T
  hα_lt : ∀ t, 1 ≤ t → t < T →
    α t = (1 - (1 - μ) * lam t * a t) / (2 * μ * lam t) *
      ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * lam t * h t) /
       (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * lam t * h t))
  hh_T : h T = 0
  hh_rec : ∀ t, 2 ≤ t → t ≤ T →
    h (t - 1) = (1 - lam t * A t) *
      (γ ^ (T - t) * α t + (1 - γ ^ (T - t)) * h t * (1 - lam t * A t))
  hSOC : ∀ t, 1 ≤ t → t ≤ T →
    0 < lam t * μ * (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * lam t * h t)

/-- Two equilibria are the same: the values at the dates of the model agree. -/
def LinearEquilibrium.Same {T : ℕ} {τθ τu τε ρ μ γ : ℝ}
    (E F : LinearEquilibrium T τθ τu τε ρ μ γ) : Prop :=
  (∀ t ≤ T, E.τ t = F.τ t) ∧ ∀ t, 1 ≤ t → t ≤ T →
    E.lam t = F.lam t ∧ E.a t = F.a t ∧ E.α t = F.α t ∧ E.A t = F.A t ∧ E.h t = F.h t

end MVT2
