import Mathlib

/-!
# Medrano and Vives (2001): Uniform Upper Bound on Price Precision (`0 < μ ≤ 1`, Market Orders)

Lean 4 formalization of `PROOF.md` for the **market-orders** preopening model:
- L. A. Medrano & X. Vives, "Strategic Behavior and Price Discovery",
  *RAND Journal of Economics* 32(2), 2001, pp. 221–248, Prop. 1 (p. 228), Cor. 1 (p. 228),
  p. 243 (conjecture for `μ > 0`).
- X. Vives, *Information and Learning in Markets*, Ch. 9 draft (Dec 2009),
  Prop. 9.3 (p. 29), Corollary (p. 30), conjecture (p. 34).

*(This file covers **market orders only**. Demand schedules: Exercise 9.8, pp. 50–51, and
Prop. A1, p. 247: have a different boundary condition `2 μ α_T λ_T = 1` and are not covered here.)*

## What is proved in this file (no `sorry`, standard axioms only)
1. `LinearEquilibrium`: exact **raw** definition from Proposition 9.3 (p. 29): ONLY the
   equations for `τ`, `A`, `lam`, `a`, `α`, `h`, boundary conditions `τ 0 = τθ`, `h T = 0`,
   `2 μ α T lam T = 1 - (1 - μ) lam T a T`, and the second-order condition
   `lam t * μ * (γ_t - (1 - γ_t) * μ * lam t * h t) > 0`. None of the Corollary inequalities are assumed.
2. `LinearEquilibrium.corollary_step`: **proves** the print's Corollary (p. 30) from the raw
   hypotheses alone by backward induction from `h T = 0`:
   `0 ≤ h t`, `0 < lam t`, `0 < A t`, `0 < a t ≤ τε / ρ`, `0 < lam t * A t < 1`,
   `(1 - μ) * lam t * a t < 1`, and for `t < T`, `0 < μ * lam t * h t < γ_t / (1 - γ_t)`.
3. `mu_h_cancel` and `y_exact_recursion`: exact elimination of `h_{t-1}` giving
   `y_{t-1} * ((1 - x_{t-1})^(3/2) / (1 - 2 x_{t-1} + c_{t-1})) = (γ / ((1 - γ_{t-1})(1 - c_t))) * y_t`.
4. `lemma2_phi_lower_bound` and `prod_inv_one_sub_pow_bound`: elementary bounds.
5. `precision_uniform_bound`: **Main Theorem**: there exists a finite constant `C = C(γ, M)`
   (independent of both `T ≥ 1` and `μ ∈ (0, 1]`) such that for every `T ≥ 1`, every `μ ∈ (0, 1]`,
   and every `LinearEquilibrium` (market orders), `τ T / τθ ≤ C`.
6. `concreteEquilibrium2`: exact rational **two-round** witness (`T = 2`, `μ = 1/2`,
   `τθ = τu = τε = 1`, `ρ = 3000/6167`, `γ = 88128/361303`, `y₁ = 3/4`, `y₂ = 4/3`,
   `α₁ = -47/4080 < 0`, `α₂ = 15/8`, `h₁ = 27/40`, `h₂ = 0`) satisfying all raw Prop. 9.3
   hypotheses together non-vacuously.

Note: Existence of the linear equilibrium for general `T ≥ 2` and `0 < μ < 1` under market
orders is not proved in the literature (MV2001 Prop. 1; Vives 2009 Prop. 9.3) or here.
-/

open Finset Real Filter Topology

noncomputable section

namespace MedranoVives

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

variable {T : ℕ} {τθ τu τε ρ μ γ : ℝ}

/-- Dimensionless precision jump fraction `x_t = lamt A_t`. -/
def xOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ := E.lam t * E.A t

/-- Dimensionless competitive share `c_t = (1 - μ) lamt a_t`. -/
def cOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ := (1 - μ) * E.lam t * E.a t

/-- Dimensionless continuation term `q_t = μ lamt h_t`. -/
def qOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ := μ * E.lam t * E.h t

/-- Transformed jump variable `y_t = √(x_t / (1 - x_t))`. -/
def yOf (E : LinearEquilibrium T τθ τu τε ρ μ γ) (t : ℕ) : ℝ :=
  Real.sqrt (xOf E t / (1 - xOf E t))

namespace LinearEquilibrium

lemma τ_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    ∀ t ≤ T, 0 < E.τ t := by
  intro t ht
  induction t with
  | zero => rw [E.hτ0]; exact E.hτθ
  | succ k ih =>
    have h1 := E.hτ_rec (k + 1) (Nat.succ_pos k) ht
    have h2 : 0 < E.τ k := ih (Nat.le_of_succ_le ht)
    have h3 : 0 ≤ τu * (E.A (k + 1)) ^ 2 := mul_nonneg E.hτu.le (sq_nonneg _)
    simp only [Nat.add_sub_cancel] at h1
    linarith

lemma τ_mono (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    ∀ {s t}, s ≤ t → t ≤ T → E.τ s ≤ E.τ t := by
  intro s t hst ht
  induction t with
  | zero =>
    have : s = 0 := Nat.eq_zero_of_le_zero hst
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hk : E.τ s ≤ E.τ k := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le ht)
      have hrec := E.hτ_rec (k + 1) (Nat.succ_pos k) ht
      have hnn : 0 ≤ τu * (E.A (k + 1)) ^ 2 := mul_nonneg E.hτu.le (sq_nonneg _)
      simp only [Nat.add_sub_cancel] at hrec
      linarith

/-- Corollary (p. 30), part 1: `0 < a_t ≤ τε / ρ` directly from `ha_eq` and `τ_mono`. -/
lemma ha_pos_le (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.a t ∧ E.a t ≤ τε / ρ := by
  have hτt : 0 < E.τ t := E.τ_pos t htT
  have hτp : 0 < E.τ (t - 1) := E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)
  have hdiff_nn : 0 ≤ (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹ := by
    have hle : E.τ (t - 1) ≤ E.τ t := E.τ_mono (Nat.sub_le t 1) htT
    exact sub_nonneg.mpr (inv_anti₀ hτp hle)
  have hbase_pos : 0 < τε⁻¹ := inv_pos.mpr E.hτε
  have hinner_ge : τε⁻¹ ≤ τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹ := by linarith
  have hinner_pos : 0 < τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹ := lt_of_lt_of_le hbase_pos hinner_ge
  rw [E.ha_eq t ht1 htT]
  constructor
  · exact inv_pos.mpr (mul_pos E.hρ hinner_pos)
  · have hρ_le : ρ * τε⁻¹ ≤ ρ * (τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹) :=
      mul_le_mul_of_nonneg_left hinner_ge E.hρ.le
    calc (ρ * (τε⁻¹ + (E.τ (t - 1))⁻¹ - (E.τ t)⁻¹))⁻¹
        ≤ (ρ * τε⁻¹)⁻¹ := inv_anti₀ (mul_pos E.hρ hbase_pos) hρ_le
      _ = τε / ρ := by field_simp [E.hρ.ne', E.hτε.ne']

/-- **Corollary (Vives 2009, Ch. 9, p. 30; MV2001 Cor. 1, p. 228):**
All equilibrium inequalities proved from the raw Proposition 9.3 equations and `hSOC` alone,
by backward induction on `h_t ≥ 0` starting from `h_T = 0`. -/
lemma corollary_step (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    ∀ k : ℕ, k ≤ T - 1 →
      let t := T - k
      0 ≤ E.h t ∧ 0 < E.lam t ∧ 0 < E.A t ∧
      0 < xOf E t ∧ xOf E t < 1 ∧ cOf E t < 1 ∧
      (t < T → 0 < qOf E t ∧ qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t))) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have ht1 : 1 ≤ T := E.hT
    have hT0 : E.h T = 0 := E.hh_T
    have hsocT := E.hSOC T ht1 le_rfl
    simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, sub_zero, mul_one] at hsocT
    have hlamT : 0 < E.lam T := by nlinarith [E.hμ_pos]
    have hτT : 0 < E.τ T := E.τ_pos T le_rfl
    have hτp : 0 < E.τ (T - 1) := E.τ_pos (T - 1) (Nat.sub_le T 1)
    have hAT : 0 < E.A T := by
      have h := E.hlameq T ht1 le_rfl
      rw [h] at hlamT
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hτT).mp hlamT) E.hτu.le
    have hxT_lt : xOf E T < 1 := by
      have hrec := E.hτ_rec T ht1 le_rfl
      have hx : xOf E T = τu * (E.A T) ^ 2 / E.τ T := by
        unfold xOf; rw [E.hlameq T ht1 le_rfl]; ring
      rw [hx, div_lt_one hτT]; linarith
    have hxT_pos : 0 < xOf E T := mul_pos hlamT hAT
    have hcT_lt : cOf E T < 1 := by
      have hxT_eq : xOf E T = (1 + cOf E T) / 2 := by
        unfold xOf cOf; rw [E.hA_eq T ht1 le_rfl]; linarith [E.hα_T]
      linarith
    exact ⟨by linarith, hlamT, hAT, hxT_pos, hxT_lt, hcT_lt, fun h => (lt_irrefl T h).elim⟩
  | succ k ih =>
    intro hk_le
    have hprev := ih (by omega)
    set s := T - k with hs_def
    set t := T - (k + 1) with ht_def
    have ht_eq_sm1 : t = s - 1 := by omega
    have hs2 : 2 ≤ s := by omega
    have hs1 : 1 ≤ s := by omega
    have hsT : s ≤ T := by omega
    have ht1 : 1 ≤ t := by omega
    have ht_lt_T : t < T := by omega
    have htT : t ≤ T := le_of_lt ht_lt_T
    obtain ⟨hhs_nn, hlams, hAs, hxs_pos, hxs_lt, hcs_lt, hqs_opt⟩ := hprev
    have hht_pos : 0 < E.h t := by
      have h1xs : 0 < 1 - xOf E s := sub_pos.mpr hxs_lt
      have h1cs : 0 < 1 - cOf E s := sub_pos.mpr hcs_lt
      have hgs_pos : 0 < γ ^ (T - s) := pow_pos E.hγ_pos (T - s)
      have hbrack : γ ^ (T - s) * (xOf E s - cOf E s) +
          (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s =
          γ ^ (T - s) * (1 - cOf E s) / 2 := by
        rcases Nat.eq_or_lt_of_le hsT with hseq | hslt
        · have hsub : T - s = 0 := by omega
          rw [hsub, pow_zero, sub_self, zero_mul, zero_mul, add_zero, one_mul, one_mul]
          have hA := E.hA_eq s hs1 hsT
          have hαT : 2 * μ * E.α s * E.lam s = 1 - (1 - μ) * E.lam s * E.a s := by
            rw [hseq]; exact E.hα_T
          have : xOf E s = (1 + cOf E s) / 2 := by unfold xOf cOf; rw [hA]; linarith
          linarith
        · obtain ⟨hqs_pos, hqs_lt⟩ := hqs_opt hslt
          have h1gs : 0 < 1 - γ ^ (T - s) :=
            sub_pos.mpr (pow_lt_one₀ E.hγ_pos.le E.hγ_lt (Nat.sub_ne_zero_of_lt hslt))
          have hDs : 0 < γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s := by
            have := (lt_div_iff₀ h1gs).mp hqs_lt; linarith
          have hxc : xOf E s - cOf E s =
              (1 - cOf E s) / 2 * ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * qOf E s) /
                (γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s)) := by
            have hα := E.hα_lt s hs1 hslt
            have hA := E.hA_eq s hs1 hsT
            have hsub : xOf E s - cOf E s = μ * E.lam s * E.α s := by
              unfold xOf cOf; rw [hA]; ring
            rw [hsub, hα]; unfold cOf qOf
            have h1 : μ * E.lam s / (2 * μ * E.lam s) = 1 / 2 := by
              field_simp [E.hμ_pos.ne', hlams.ne']
            calc μ * E.lam s *
                ((1 - (1 - μ) * E.lam s * E.a s) / (2 * μ * E.lam s) *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * μ * E.lam s * E.h s) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * μ * E.lam s * E.h s)))
                = (μ * E.lam s / (2 * μ * E.lam s)) * (1 - (1 - μ) * E.lam s * E.a s) *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * μ * E.lam s * E.h s) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * μ * E.lam s * E.h s)) := by ring
              _ = (1 - (1 - μ) * E.lam s * E.a s) / 2 *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * μ * E.lam s * E.h s) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * μ * E.lam s * E.h s)) := by rw [h1]; ring
              _ = (1 - (1 - μ) * E.lam s * E.a s) / 2 *
                  ((γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * (μ * E.lam s * E.h s)) /
                   (γ ^ (T - s) - (1 - γ ^ (T - s)) * (μ * E.lam s * E.h s))) := by ring
          have hq_eq : (1 - γ ^ (T - s)) * qOf E s =
              γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / (2 * (1 - xOf E s)) := by
            have h1 : (xOf E s - cOf E s) * (2 * (γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s)) =
                (1 - cOf E s) * (γ ^ (T - s) - 2 * (1 - γ ^ (T - s)) * qOf E s) := by
              have := congrArg (fun u => u * (2 * (γ ^ (T - s) - (1 - γ ^ (T - s)) * qOf E s))) hxc
              field_simp [hDs.ne'] at this; linarith
            field_simp [h1xs.ne']; linarith
          have hmul : (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s =
              γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / 2 := by
            calc (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s
                = (1 - xOf E s) * ((1 - γ ^ (T - s)) * qOf E s) := by ring
              _ = (1 - xOf E s) * (γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / (2 * (1 - xOf E s))) := by
                  rw [hq_eq]
              _ = γ ^ (T - s) * (1 - 2 * xOf E s + cOf E s) / 2 := by field_simp [h1xs.ne']
          rw [hmul]; ring
      have hμh : μ * E.h t = γ ^ (T - s) / (2 * E.lam s) * (1 - xOf E s) * (1 - cOf E s) := by
        rw [ht_eq_sm1, E.hh_rec s hs2 hsT]
        have hfac : μ * ((1 - E.lam s * E.A s) *
            (γ ^ (T - s) * E.α s + (1 - γ ^ (T - s)) * E.h s * (1 - E.lam s * E.A s))) =
            (1 - xOf E s) / E.lam s *
              (γ ^ (T - s) * (xOf E s - cOf E s) + (1 - γ ^ (T - s)) * (1 - xOf E s) * qOf E s) := by
          unfold xOf cOf qOf; rw [E.hA_eq s hs1 hsT]; field_simp [hlams.ne']; ring
        rw [hfac, hbrack]; field_simp [hlams.ne']
      have hrhs_pos : 0 < γ ^ (T - s) / (2 * E.lam s) * (1 - xOf E s) * (1 - cOf E s) := by positivity
      rw [← hμh] at hrhs_pos
      exact pos_of_mul_pos_right hrhs_pos E.hμ_pos.le
    have hgt_pos : 0 < γ ^ (T - t) := pow_pos E.hγ_pos (T - t)
    have h1gt_pos : 0 < 1 - γ ^ (T - t) :=
      sub_pos.mpr (pow_lt_one₀ E.hγ_pos.le E.hγ_lt (Nat.sub_ne_zero_of_lt ht_lt_T))
    have hsoct := E.hSOC t ht1 htT
    have hlamt : 0 < E.lam t := by
      by_contra hle
      push Not at hle
      have hq_np : μ * E.lam t * E.h t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos E.hμ_pos.le hle) hht_pos.le
      have hDt_pos : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t) := by
        have := mul_nonpos_of_nonneg_of_nonpos h1gt_pos.le hq_np; linarith
      have : E.lam t * μ * (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) ≤ 0 := by
        have h1 : E.lam t * μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle E.hμ_pos.le
        have h2 : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t := by
          convert hDt_pos using 1; ring
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2.le
      linarith
    have hDt_pos : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t := by
      have h1 : 0 < E.lam t * μ := mul_pos hlamt E.hμ_pos
      have : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t :=
        pos_of_mul_pos_right hsoct h1.le
      unfold qOf; convert this using 1; ring
    have hqt_pos : 0 < qOf E t := mul_pos (mul_pos E.hμ_pos hlamt) hht_pos
    have hqt_lt : qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t)) := by
      rw [lt_div_iff₀ h1gt_pos]; linarith
    have hτt : 0 < E.τ t := E.τ_pos t htT
    have hτp : 0 < E.τ (t - 1) := E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)
    have hAt : 0 < E.A t := by
      have h := E.hlameq t ht1 htT
      rw [h] at hlamt
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hτt).mp hlamt) E.hτu.le
    have hxt_pos : 0 < xOf E t := mul_pos hlamt hAt
    have hxt_lt : xOf E t < 1 := by
      have hrec := E.hτ_rec t ht1 htT
      have hx : xOf E t = τu * (E.A t) ^ 2 / E.τ t := by
        unfold xOf; rw [E.hlameq t ht1 htT]; ring
      rw [hx, div_lt_one hτt]; linarith
    have hct_lt : cOf E t < 1 := by
      have h1xt : 0 < 1 - xOf E t := sub_pos.mpr hxt_lt
      have hxc : xOf E t - cOf E t =
          (1 - cOf E t) / 2 * ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * qOf E t) /
            (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t)) := by
        have hα := E.hα_lt t ht1 ht_lt_T
        have hA := E.hA_eq t ht1 htT
        have hsub : xOf E t - cOf E t = μ * E.lam t * E.α t := by
          unfold xOf cOf; rw [hA]; ring
        rw [hsub, hα]; unfold cOf qOf
        have h1 : μ * E.lam t / (2 * μ * E.lam t) = 1 / 2 := by
          field_simp [E.hμ_pos.ne', hlamt.ne']
        calc μ * E.lam t *
            ((1 - (1 - μ) * E.lam t * E.a t) / (2 * μ * E.lam t) *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)))
            = (μ * E.lam t / (2 * μ * E.lam t)) * (1 - (1 - μ) * E.lam t * E.a t) *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by ring
          _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by rw [h1]; ring
          _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
              ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t)) /
               (γ ^ (T - t) - (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t))) := by ring
      have hrel : 2 * (1 - xOf E t) * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t) =
          (1 - cOf E t) * γ ^ (T - t) := by
        have := congrArg (fun u => u * (2 * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t))) hxc
        field_simp [hDt_pos.ne'] at this; linarith
      have hlhs : 0 < 2 * (1 - xOf E t) * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t) := by
        positivity
      rw [hrel] at hlhs
      linarith [pos_of_mul_pos_left hlhs hgt_pos.le]
    exact ⟨hht_pos.le, hlamt, hAt, hxt_pos, hxt_lt, hct_lt, fun _ => ⟨hqt_pos, hqt_lt⟩⟩

lemma hA_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.A t := by
  have := E.corollary_step (T - t) (by omega)
  simpa [show T - (T - t) = t by omega] using this.2.2.1

lemma ha_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.a t := (E.ha_pos_le ht1 htT).1

lemma ha_le (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.a t ≤ τε / ρ := (E.ha_pos_le ht1 htT).2

lemma hSOC_q_pos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    0 < qOf E t := by
  have := E.corollary_step (T - t) (by omega)
  rw [show T - (T - t) = t by omega] at this
  exact (this.2.2.2.2.2.2 htT).1

lemma hSOC_q_lt (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t)) := by
  have := E.corollary_step (T - t) (by omega)
  rw [show T - (T - t) = t by omega] at this
  exact (this.2.2.2.2.2.2 htT).2

lemma hSOC_c_lt (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    cOf E t < 1 := by
  have := E.corollary_step (T - t) (by omega)
  simpa [show T - (T - t) = t by omega] using this.2.2.2.2.2.1

lemma lampos (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < E.lam t := by
  rw [E.hlameq t ht1 htT]
  exact div_pos (mul_pos E.hτu (E.hA_pos ht1 htT)) (E.τ_pos t htT)

lemma x_mem_Ioo (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < xOf E t ∧ xOf E t < 1 := by
  have hτt : 0 < E.τ t := E.τ_pos t htT
  have hτp : 0 < E.τ (t - 1) := E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)
  have hrec := E.hτ_rec t ht1 htT
  have hx : xOf E t = τu * (E.A t) ^ 2 / E.τ t := by
    unfold xOf; rw [E.hlameq t ht1 htT]; ring
  rw [hx]
  constructor
  · exact div_pos (mul_pos E.hτu (sq_pos_of_pos (E.hA_pos ht1 htT))) hτt
  · rw [div_lt_one hτt]; linarith

lemma τ_ratio_eq (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.τ t / E.τ (t - 1) = 1 / (1 - xOf E t) := by
  have hτt : 0 < E.τ t := E.τ_pos t htT
  have hτp : 0 < E.τ (t - 1) := E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) htT)
  have h1x : 1 - xOf E t = E.τ (t - 1) / E.τ t := by
    have hrec := E.hτ_rec t ht1 htT
    have hx : xOf E t = τu * (E.A t) ^ 2 / E.τ t := by
      unfold xOf; rw [E.hlameq t ht1 htT]; ring
    rw [hx]; field_simp [hτt.ne']; linarith
  rw [h1x]; field_simp [hτt.ne', hτp.ne']

lemma τ_ratio_eq_one_add_y_sq (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.τ t / E.τ (t - 1) = 1 + (yOf E t) ^ 2 := by
  have hx := E.x_mem_Ioo ht1 htT
  rw [E.τ_ratio_eq ht1 htT]
  unfold yOf
  rw [Real.sq_sqrt (div_nonneg hx.1.le (sub_pos.mpr hx.2).le)]
  field_simp [(sub_pos.mpr hx.2).ne']
  ring

lemma lameq_sqrt (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    E.lam t = Real.sqrt (τu * xOf E t / E.τ t) := by
  have hlamp := E.lampos ht1 htT
  have hτt := E.τ_pos t htT
  have hsq : (E.lam t) ^ 2 = τu * xOf E t / E.τ t := by
    unfold xOf
    rw [E.hlameq t ht1 htT]
    field_simp [hτt.ne']
  rw [← hsq, Real.sqrt_sq hlamp.le]

lemma c_nonneg (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 ≤ cOf E t := by
  unfold cOf
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr E.hμ_le) (E.lampos ht1 htT).le) (E.ha_pos ht1 htT).le

/-- Key bound (1): `c_t ≤ (τε / ρ) √(τu / τθ) · √(τθ / τ_t) · √x_t`. -/
lemma c_upper_bound (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    cOf E t ≤ (τε / ρ * Real.sqrt (τu / τθ)) * Real.sqrt (τθ / E.τ t) * Real.sqrt (xOf E t) := by
  have hτt := E.τ_pos t htT
  have hx := E.x_mem_Ioo ht1 htT
  have h1μ : 1 - μ ≤ 1 := by linarith [E.hμ_pos]
  have hlam := E.lameq_sqrt ht1 htT
  have hsq_split : Real.sqrt (τu * xOf E t / E.τ t) =
      Real.sqrt (τu / τθ) * Real.sqrt (τθ / E.τ t) * Real.sqrt (xOf E t) := by
    rw [← Real.sqrt_mul (div_nonneg E.hτu.le E.hτθ.le),
        ← Real.sqrt_mul (mul_nonneg (div_nonneg E.hτu.le E.hτθ.le) (div_nonneg E.hτθ.le hτt.le))]
    congr 1
    field_simp [E.hτθ.ne', hτt.ne']
  unfold cOf
  calc (1 - μ) * E.lam t * E.a t
      ≤ 1 * E.lam t * (τε / ρ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right h1μ (E.lampos ht1 htT).le
        · exact E.ha_le ht1 htT
        · exact (E.ha_pos ht1 htT).le
        · exact mul_nonneg zero_le_one (E.lampos ht1 htT).le
    _ = (τε / ρ) * E.lam t := by ring
    _ = (τε / ρ * Real.sqrt (τu / τθ)) * Real.sqrt (τθ / E.τ t) * Real.sqrt (xOf E t) := by
        rw [hlam, hsq_split]; ring

/-! ## Part 1: Exact Elimination of `h_t` (Lemma 1) -/

/-- Lemma 1(1a): at `t = T`, `x_T = (1 + c_T) / 2`. -/
lemma x_T_eq (E : LinearEquilibrium T τθ τu τε ρ μ γ) :
    xOf E T = (1 + cOf E T) / 2 := by
  have hT1 : 1 ≤ T := E.hT
  have hA := E.hA_eq T hT1 le_rfl
  have hα := E.hα_T
  unfold xOf cOf
  rw [hA]
  linarith

/-- Lemma 1(1b): for `1 ≤ t < T`, `(1 - γ_t) q_t = γ_t (1 - 2 x_t + c_t) / (2 (1 - x_t))`
and `1 - 2 x_t + c_t > 0`. -/
lemma q_eq_of_lt (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    (1 - γ ^ (T - t)) * qOf E t =
      γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / (2 * (1 - xOf E t)) ∧
    0 < 1 - 2 * xOf E t + cOf E t := by
  have htle : t ≤ T := le_of_lt htT
  have hgp : 0 < γ ^ (T - t) := pow_pos E.hγ_pos (T - t)
  have hglt : γ ^ (T - t) < 1 := pow_lt_one₀ E.hγ_pos.le E.hγ_lt (Nat.sub_ne_zero_of_lt htT)
  have h1g : 0 < 1 - γ ^ (T - t) := sub_pos.mpr hglt
  have hqp : 0 < qOf E t := E.hSOC_q_pos ht1 htT
  have hqlt : qOf E t < γ ^ (T - t) / (1 - γ ^ (T - t)) := E.hSOC_q_lt ht1 htT
  have hD : 0 < γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t := by
    have := (lt_div_iff₀ h1g).mp hqlt
    linarith
  have hlamp := E.lampos ht1 htle
  have h1x : 0 < 1 - xOf E t := sub_pos.mpr (E.x_mem_Ioo ht1 htle).2
  have hxc : xOf E t - cOf E t =
      (1 - cOf E t) / 2 * ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * qOf E t) /
        (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t)) := by
    have hα := E.hα_lt t ht1 htT
    have hA := E.hA_eq t ht1 htle
    have hμlam : 2 * μ * E.lam t ≠ 0 := by have := E.hμ_pos; positivity
    have hsub : xOf E t - cOf E t = μ * E.lam t * E.α t := by
      unfold xOf cOf; rw [hA]; ring
    rw [hsub, hα]
    unfold cOf qOf
    have hμ : μ ≠ 0 := E.hμ_pos.ne'
    have h1 : μ * E.lam t / (2 * μ * E.lam t) = 1 / 2 := by field_simp [hμ, hlamp.ne']
    calc μ * E.lam t *
        ((1 - (1 - μ) * E.lam t * E.a t) / (2 * μ * E.lam t) *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)))
        = (μ * E.lam t / (2 * μ * E.lam t)) * (1 - (1 - μ) * E.lam t * E.a t) *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by ring
      _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * E.lam t * E.h t) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * E.lam t * E.h t)) := by rw [h1]; ring
      _ = (1 - (1 - μ) * E.lam t * E.a t) / 2 *
          ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t)) /
           (γ ^ (T - t) - (1 - γ ^ (T - t)) * (μ * E.lam t * E.h t))) := by ring
  have hq_eq : (1 - γ ^ (T - t)) * qOf E t =
      γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / (2 * (1 - xOf E t)) := by
    have h1 : (xOf E t - cOf E t) * (2 * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t)) =
        (1 - cOf E t) * (γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * qOf E t) := by
      have := congrArg (fun u => u * (2 * (γ ^ (T - t) - (1 - γ ^ (T - t)) * qOf E t))) hxc
      field_simp [hD.ne'] at this
      linarith
    have h2 : (1 - γ ^ (T - t)) * qOf E t * (2 * (1 - xOf E t)) =
        γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) := by linarith
    field_simp [h1x.ne']
    linarith
  have hpos_num : 0 < 1 - 2 * xOf E t + cOf E t := by
    have hlhs : 0 < (1 - γ ^ (T - t)) * qOf E t := mul_pos h1g hqp
    rw [hq_eq, div_pos_iff_of_pos_right (by linarith : 0 < 2 * (1 - xOf E t))] at hlhs
    exact pos_of_mul_pos_right hlhs hgp.le
  exact ⟨hq_eq, hpos_num⟩

/-- Lemma 1(2): exact cancellation of `x_t` in `μ h_{t-1} = (γ_t / (2 lamt)) (1 - x_t) (1 - c_t)`. -/
lemma mu_h_cancel (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht2 : 2 ≤ t) (htT : t ≤ T) :
    μ * E.h (t - 1) =
      γ ^ (T - t) / (2 * E.lam t) * (1 - xOf E t) * (1 - cOf E t) := by
  have ht1 : 1 ≤ t := by omega
  have hlamp := E.lampos ht1 htT
  have hrec := E.hh_rec t ht2 htT
  have hA := E.hA_eq t ht1 htT
  have hbracket : γ ^ (T - t) * (xOf E t - cOf E t) +
      (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t =
      γ ^ (T - t) * (1 - cOf E t) / 2 := by
    rcases Nat.eq_or_lt_of_le htT with rfl | hlt
    · simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, add_zero, one_mul]
      have hxT := E.x_T_eq
      linarith
    · have hq := (E.q_eq_of_lt ht1 hlt).1
      have h1x : 1 - xOf E t ≠ 0 := (sub_pos.mpr (E.x_mem_Ioo ht1 htT).2).ne'
      have hmul : (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t =
          γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / 2 := by
        calc (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t
            = (1 - xOf E t) * ((1 - γ ^ (T - t)) * qOf E t) := by ring
          _ = (1 - xOf E t) * (γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / (2 * (1 - xOf E t))) := by
              rw [hq]
          _ = γ ^ (T - t) * (1 - 2 * xOf E t + cOf E t) / 2 := by field_simp [h1x]
      rw [hmul]; ring
  rw [hrec]
  have hfactor : μ * ((1 - E.lam t * E.A t) *
      (γ ^ (T - t) * E.α t + (1 - γ ^ (T - t)) * E.h t * (1 - E.lam t * E.A t))) =
      (1 - xOf E t) / E.lam t *
        (γ ^ (T - t) * (xOf E t - cOf E t) + (1 - γ ^ (T - t)) * (1 - xOf E t) * qOf E t) := by
    unfold xOf cOf qOf
    rw [hA]
    field_simp [hlamp.ne']
    ring
  rw [hfactor, hbracket]
  field_simp [hlamp.ne']

/-- Lemma 1(3): exact one-step recursion for `y_t = √(x_t / (1 - x_t))`. -/
lemma y_exact_recursion (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht2 : 2 ≤ t) (htT : t ≤ T) :
    yOf E (t - 1) * ((1 - xOf E (t - 1)) * Real.sqrt (1 - xOf E (t - 1)) /
      (1 - 2 * xOf E (t - 1) + cOf E (t - 1))) =
    γ / ((1 - γ ^ (T - (t - 1))) * (1 - cOf E t)) * yOf E t := by
  have ht1 : 1 ≤ t := by omega
  have hp1 : 1 ≤ t - 1 := by omega
  have hpT : t - 1 < T := by omega
  have hp_le : t - 1 ≤ T := le_of_lt hpT
  have hx := E.x_mem_Ioo ht1 htT
  have hxp := E.x_mem_Ioo hp1 hp_le
  have h1x : 0 < 1 - xOf E t := sub_pos.mpr hx.2
  have h1xp : 0 < 1 - xOf E (t - 1) := sub_pos.mpr hxp.2
  have h1c : 0 < 1 - cOf E t := sub_pos.mpr (E.hSOC_c_lt ht1 htT)
  have hgp : 0 < γ ^ (T - t) := pow_pos E.hγ_pos (T - t)
  have h1gp : 0 < 1 - γ ^ (T - (t - 1)) := by
    have : γ ^ (T - (t - 1)) < 1 :=
      pow_lt_one₀ E.hγ_pos.le E.hγ_lt (Nat.sub_ne_zero_of_lt hpT)
    exact sub_pos.mpr this
  have hpow : γ ^ (T - (t - 1)) = γ * γ ^ (T - t) := by
    have heq : T - (t - 1) = (T - t) + 1 := by omega
    rw [heq, pow_succ, mul_comm]
  have hq_left : qOf E (t - 1) =
      γ ^ (T - t) * (1 - cOf E t) / 2 * (Real.sqrt (xOf E (t - 1)) / yOf E t) := by
    have hh := E.mu_h_cancel ht2 htT
    have hlamt := E.lameq_sqrt ht1 htT
    have hlamp := E.lameq_sqrt hp1 hp_le
    have hrat_τ := E.τ_ratio_eq ht1 htT
    have hlamratio : E.lam (t - 1) / E.lam t =
        Real.sqrt (xOf E (t - 1) / (xOf E t * (1 - xOf E t))) := by
      have hτt := E.τ_pos t htT
      have hτp := E.τ_pos (t - 1) hp_le
      rw [hlamp, hlamt, ← Real.sqrt_div (div_nonneg (mul_nonneg E.hτu.le hxp.1.le) hτp.le)]
      congr 1
      have hmul : τu * xOf E (t - 1) / E.τ (t - 1) / (τu * xOf E t / E.τ t) =
          xOf E (t - 1) / xOf E t * (E.τ t / E.τ (t - 1)) := by
        field_simp [E.hτu.ne', hτt.ne', hτp.ne', hx.1.ne']
      rw [hmul, hrat_τ]; field_simp [hx.1.ne', h1x.ne']
    have hq_def : qOf E (t - 1) = E.lam (t - 1) * (μ * E.h (t - 1)) := by unfold qOf; ring
    rw [hq_def, hh]
    have hsimp : E.lam (t - 1) * (γ ^ (T - t) / (2 * E.lam t) * (1 - xOf E t) * (1 - cOf E t)) =
        γ ^ (T - t) * (1 - cOf E t) / 2 * ((E.lam (t - 1) / E.lam t) * (1 - xOf E t)) := by
      field_simp [(E.lampos ht1 htT).ne']
    rw [hsimp, hlamratio]
    congr 1
    unfold yOf
    rw [show Real.sqrt (xOf E (t - 1) / (xOf E t * (1 - xOf E t))) * (1 - xOf E t) =
        Real.sqrt (xOf E (t - 1) / (xOf E t * (1 - xOf E t))) *
          Real.sqrt ((1 - xOf E t) ^ 2) by rw [Real.sqrt_sq h1x.le]]
    rw [← Real.sqrt_mul (div_nonneg hxp.1.le (mul_pos hx.1 h1x).le)]
    rw [← Real.sqrt_div hxp.1.le]
    congr 1
    field_simp [hx.1.ne', h1x.ne']
  have hq_right := (E.q_eq_of_lt hp1 hpT).1
  have hden_pos : 0 < 1 - 2 * xOf E (t - 1) + cOf E (t - 1) := (E.q_eq_of_lt hp1 hpT).2
  have heq_q : (1 - γ ^ (T - (t - 1))) *
      (γ ^ (T - t) * (1 - cOf E t) / 2 * (Real.sqrt (xOf E (t - 1)) / yOf E t)) =
      γ * γ ^ (T - t) * (1 - 2 * xOf E (t - 1) + cOf E (t - 1)) / (2 * (1 - xOf E (t - 1))) := by
    rw [← hq_left, hq_right, hpow]
  have hy_pos : 0 < yOf E t := by
    unfold yOf; exact Real.sqrt_pos.mpr (div_pos hx.1 h1x)
  have hsqrt_x : Real.sqrt (xOf E (t - 1)) = yOf E (t - 1) * Real.sqrt (1 - xOf E (t - 1)) := by
    unfold yOf
    rw [← Real.sqrt_mul (div_nonneg hxp.1.le h1xp.le)]
    congr 1; field_simp [h1xp.ne']
  rw [hsqrt_x] at heq_q
  have hcancel : (1 - γ ^ (T - (t - 1))) * (1 - cOf E t) *
      (yOf E (t - 1) * Real.sqrt (1 - xOf E (t - 1))) / yOf E t =
      γ * (1 - 2 * xOf E (t - 1) + cOf E (t - 1)) / (1 - xOf E (t - 1)) := by
    have hmul := congrArg (fun u => u * (2 / γ ^ (T - t))) heq_q
    field_simp [hgp.ne', hy_pos.ne', h1xp.ne'] at hmul ⊢
    linarith
  field_simp [h1gp.ne', h1c.ne', hden_pos.ne', h1xp.ne', hy_pos.ne'] at hcancel ⊢
  rw [div_eq_iff (by linarith : (1 - xOf E (t - 1) * 2 + cOf E (t - 1)) ≠ 0)]
  exact hcancel

end LinearEquilibrium

/-! ## Part 2: Elementary Lower Bound on `Φ(x, c)` (Lemma 2) -/

lemma lemma2_phi_lower_bound {ε x c : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hc0 : 0 ≤ c) (hc : c ≤ ε * Real.sqrt x)
    (hden : 0 < 1 - 2 * x + c) :
    (1 - 8 * ε ^ 2) / (1 + 2 * ε ^ 2) ≤ (1 - x) * Real.sqrt (1 - x) / (1 - 2 * x + c) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hbound_lt_one : (1 - 8 * ε ^ 2) / (1 + 2 * ε ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ε]
  have hpow32 : 1 - (3 / 2 : ℝ) * x ≤ (1 - x) * Real.sqrt (1 - x) := by
    by_cases h : x ≤ 2 / 3
    · have hl : 0 ≤ 1 - (3 / 2 : ℝ) * x := by linarith
      have hr : 0 ≤ (1 - x) * Real.sqrt (1 - x) := by positivity
      have hsq : (1 - (3 / 2 : ℝ) * x) ^ 2 ≤ ((1 - x) * Real.sqrt (1 - x)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1x.le]
        have : (1 - x) ^ 3 - (1 - (3 / 2 : ℝ) * x) ^ 2 = x ^ 2 * (3 / 4 - x) := by ring
        nlinarith [sq_nonneg x]
      nlinarith [Real.sqrt_nonneg (1 - x)]
    · push Not at h
      have hl : 1 - (3 / 2 : ℝ) * x ≤ 0 := by linarith
      exact le_trans hl (by positivity)
  by_cases hcase : c ≤ (1 / 2 : ℝ) * x
  · have h1 : 1 ≤ (1 - x) * Real.sqrt (1 - x) / (1 - 2 * x + c) := by
      rw [le_div_iff₀ hden]; linarith
    exact le_trans hbound_lt_one h1
  · push Not at hcase
    have hsqrtx : Real.sqrt x < 2 * ε := by
      have : (1 / 2 : ℝ) * (Real.sqrt x * Real.sqrt x) < ε * Real.sqrt x := by
        simpa [Real.mul_self_sqrt hx0.le] using lt_of_lt_of_le hcase hc
      have hsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      nlinarith
    have hx_small : x < 4 * ε ^ 2 := by
      have := pow_lt_pow_left₀ hsqrtx (Real.sqrt_nonneg x) (by norm_num : 2 ≠ 0)
      rw [Real.sq_sqrt hx0.le] at this
      linarith
    have hc_small : c < 2 * ε ^ 2 := by
      calc c ≤ ε * Real.sqrt x := hc
        _ < ε * (2 * ε) := mul_lt_mul_of_pos_left hsqrtx hε0
        _ = 2 * ε ^ 2 := by ring
    have hnum_ge : 1 - 8 * ε ^ 2 ≤ (1 - x) * Real.sqrt (1 - x) := by
      have h1 : 1 - x ≤ Real.sqrt (1 - x) := by
        calc 1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq h1x.le).symm
          _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by nlinarith)
      have h2 : (1 - x) ^ 2 ≤ (1 - x) * Real.sqrt (1 - x) := by
        calc (1 - x) ^ 2 = (1 - x) * (1 - x) := by ring
          _ ≤ (1 - x) * Real.sqrt (1 - x) := mul_le_mul_of_nonneg_left h1 h1x.le
      nlinarith [sq_nonneg x]
    have hden_le : 1 - 2 * x + c ≤ 1 + 2 * ε ^ 2 := by linarith
    have hnum_pos : 0 < 1 - 8 * ε ^ 2 := by nlinarith
    calc (1 - 8 * ε ^ 2) / (1 + 2 * ε ^ 2)
        ≤ (1 - 8 * ε ^ 2) / (1 - 2 * x + c) :=
          div_le_div_of_nonneg_left hnum_pos.le hden hden_le
      _ ≤ (1 - x) * Real.sqrt (1 - x) / (1 - 2 * x + c) :=
          div_le_div_of_nonneg_right hnum_ge hden.le

/-! ## Part 3: Uniform Finite Bound on `∏_{j=1}^k (1 - γ^j)⁻¹` -/

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf_a := hf a (Finset.mem_insert_self a t)
    have hfg_a := hfg a (Finset.mem_insert_self a t)
    have hf_t := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfg_t := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hf_t
    exact mul_le_mul hfg_a (ih hf_t hfg_t) hprod_nn (le_trans hf_a hfg_a)

private lemma finset_one_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have := finset_prod_le_prod_real s (fun _ => (1 : ℝ)) f (fun _ _ => zero_le_one) hf
  simpa using this

private lemma finset_prod_le_subset_real {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union hdisj]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hf i (hst hi)))
  have hdiff_ge : 1 ≤ ∏ i ∈ t \ s, f i :=
    finset_one_le_prod_real (t \ s) f (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
  nlinarith

lemma prod_inv_one_sub_pow_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ k : ℕ, ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ ≤ P := by
  have hpow0 : Tendsto (fun n : ℕ => γ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let P_head : ℝ := ∏ j ∈ Finset.Icc 1 N, (1 - γ ^ j)⁻¹
  have hP_head_ge : 1 ≤ P_head := by
    refine finset_one_le_prod_real _ _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hlt : γ ^ j < 1 := pow_lt_one₀ hγ0.le hγ1 (by omega)
    rw [one_le_inv₀ (sub_pos.mpr hlt)]; linarith [pow_pos hγ0 j]
  refine ⟨P_head * Real.exp (2 / (1 - γ)), ?_, ?_⟩
  · have : 1 ≤ Real.exp (2 / (1 - γ)) := Real.one_le_exp (by have := sub_pos.mpr hγ1; positivity)
    nlinarith
  · intro k
    by_cases hk : k ≤ N
    · have hsub : ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ ≤ P_head := by
        refine finset_prod_le_subset_real (Finset.Icc_subset_Icc_right hk) _ fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hlt : γ ^ j < 1 := pow_lt_one₀ hγ0.le hγ1 (by omega)
        rw [one_le_inv₀ (sub_pos.mpr hlt)]; linarith [pow_pos hγ0 j]
      have hexp : 1 ≤ Real.exp (2 / (1 - γ)) := Real.one_le_exp (by have := sub_pos.mpr hγ1; positivity)
      nlinarith
    · push Not at hk
      have hsplit : Finset.Icc 1 k = Finset.Icc 1 N ∪ Finset.Icc (N + 1) k := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) k) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.prod_union hdisj]
      have htail : ∏ j ∈ Finset.Icc (N + 1) k, (1 - γ ^ j)⁻¹ ≤ Real.exp (2 / (1 - γ)) := by
        have hstep : ∀ j ∈ Finset.Icc (N + 1) k, (1 - γ ^ j)⁻¹ ≤ Real.exp (2 * γ ^ j) := by
          intro j hj
          have hjN : N ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          have hγj : γ ^ j ≤ 1 / 2 := hN j hjN
          have h1 : (1 - γ ^ j)⁻¹ ≤ 1 + 2 * γ ^ j := by
            rw [inv_le_comm₀ (sub_pos.mpr (by linarith)) (by positivity)]
            have : (1 - γ ^ j) * (1 + 2 * γ ^ j) = 1 + γ ^ j * (1 - 2 * γ ^ j) := by ring
            have hnn : 0 ≤ γ ^ j * (1 - 2 * γ ^ j) := mul_nonneg (pow_pos hγ0 j).le (by linarith)
            have : 1 ≤ (1 - γ ^ j) * (1 + 2 * γ ^ j) := by linarith
            calc (1 + 2 * γ ^ j)⁻¹ = (1 + 2 * γ ^ j)⁻¹ * 1 := by ring
              _ ≤ (1 + 2 * γ ^ j)⁻¹ * ((1 - γ ^ j) * (1 + 2 * γ ^ j)) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = 1 - γ ^ j := by field_simp [show (1 : ℝ) + 2 * γ ^ j ≠ 0 by positivity]
          have h2 : 1 + 2 * γ ^ j ≤ Real.exp (2 * γ ^ j) := by
            linarith [Real.add_one_le_exp (2 * γ ^ j)]
          exact le_trans h1 h2
        have hprod_le : ∏ j ∈ Finset.Icc (N + 1) k, (1 - γ ^ j)⁻¹ ≤
            ∏ j ∈ Finset.Icc (N + 1) k, Real.exp (2 * γ ^ j) := by
          apply finset_prod_le_prod_real
          · intro j hj
            have hj1 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
            exact inv_nonneg.mpr (sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 hj1)).le
          · exact hstep
        calc ∏ j ∈ Finset.Icc (N + 1) k, (1 - γ ^ j)⁻¹
            ≤ ∏ j ∈ Finset.Icc (N + 1) k, Real.exp (2 * γ ^ j) := hprod_le
          _ = Real.exp (∑ j ∈ Finset.Icc (N + 1) k, 2 * γ ^ j) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (2 / (1 - γ)) := by
              apply Real.exp_le_exp.mpr
              rw [← Finset.mul_sum]
              have hsum : ∑ j ∈ Finset.Icc (N + 1) k, γ ^ j ≤ ∑ j ∈ Finset.range (k + 1), γ ^ j := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro j hj
                  simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
                · intro j _ _; exact (pow_pos hγ0 j).le
              have hgeom : ∑ j ∈ Finset.range (k + 1), γ ^ j ≤ 1 / (1 - γ) := by
                rw [geom_sum_eq hγ1.ne]
                have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
                rw [show (γ ^ (k + 1) - 1) / (γ - 1) = (1 - γ ^ (k + 1)) / (1 - γ) by
                  field_simp [h1.ne', sub_ne_zero.mpr hγ1.ne]; ring]
                exact div_le_div_of_nonneg_right (by linarith [pow_pos hγ0 (k + 1)]) h1.le
              calc 2 * ∑ j ∈ Finset.Icc (N + 1) k, γ ^ j
                  ≤ 2 * (1 / (1 - γ)) := by linarith
                _ = 2 / (1 - γ) := by ring
      exact mul_le_mul_of_nonneg_left htail (le_trans zero_le_one hP_head_ge)

/-! ## Part 4: Main Theorem: Uniform Bound Independent of `T` and `μ` -/

/-- **Main Theorem (Medrano & Vives 2001, p. 243; Vives 2009, Ch. 9, p. 34):**
For any `τθ, τu, τε, ρ > 0` and any `γ ∈ (0, 1)`, there exists an explicit finite constant `C`
(independent of both `T ≥ 1` and `μ ∈ (0, 1]`) such that for every `T ≥ 1`, every `μ ∈ (0, 1]`,
and every market-orders linear equilibrium `E`, `E.τ T / τθ ≤ C`. -/
theorem precision_uniform_bound
    (τθ τu τε ρ γ : ℝ)
    (hτθ : 0 < τθ) (hτu : 0 < τu) (hτε : 0 < τε) (hρ : 0 < ρ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ) (μ : ℝ) (E : LinearEquilibrium T τθ τu τε ρ μ γ),
        E.τ T / τθ ≤ C := by
  let M : ℝ := τε / ρ * Real.sqrt (τu / τθ)
  -- Choose ε* ∈ (0, 1/4] such that γ * (1 + 2 ε*²) / ((1 - ε*)(1 - 8 ε*²)) ≤ (1 + γ) / 2 < 1
  let γtilde : ℝ := (1 + γ) / 2
  have hγt_pos : 0 < γtilde := by dsimp [γtilde]; linarith
  have hγt_lt : γtilde < 1 := by dsimp [γtilde]; linarith
  have hratio_cont : Tendsto (fun ε : ℝ => γ * (1 + 2 * ε ^ 2) / ((1 - ε) * (1 - 8 * ε ^ 2)))
      (𝓝 0) (𝓝 γ) := by
    have hnum : Tendsto (fun ε : ℝ => γ * (1 + 2 * ε ^ 2)) (𝓝 0) (𝓝 (γ * (1 + 2 * 0 ^ 2))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_id.pow 2)))
    have hden : Tendsto (fun ε : ℝ => (1 - ε) * (1 - 8 * ε ^ 2)) (𝓝 0)
        (𝓝 ((1 - 0) * (1 - 8 * 0 ^ 2))) :=
      (tendsto_const_nhds.sub tendsto_id).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.pow 2)))
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  have hev : ∀ᶠ ε : ℝ in 𝓝 0,
      γ * (1 + 2 * ε ^ 2) / ((1 - ε) * (1 - 8 * ε ^ 2)) < γtilde :=
    hratio_cont.eventually (gt_mem_nhds (by dsimp [γtilde]; linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀, hball⟩ := hev
  let εstar : ℝ := min (r₀ / 2) (1 / 4)
  have hε0 : 0 < εstar := lt_min (by linarith) (by norm_num)
  have hε_le : εstar ≤ 1 / 4 := min_le_right _ _
  have hε_ball : dist εstar 0 < r₀ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hγ_eff : γ * (1 + 2 * εstar ^ 2) / ((1 - εstar) * (1 - 8 * εstar ^ 2)) ≤ γtilde :=
    (hball hε_ball).le
  -- Define explicit uniform constants B₀ ≥ 1, Pγ, Cγ, C
  let B₀ : ℝ := max 1 (M ^ 2 / εstar ^ 2)
  have hB₀_ge_one : 1 ≤ B₀ := le_max_left _ _
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge_one
  obtain ⟨Pγ, hPγ_ge, hPγ⟩ := prod_inv_one_sub_pow_bound hγ0 hγ1
  let Cγ : ℝ := Real.sqrt ((1 + εstar) / (1 - εstar)) * Pγ
  have hCγ_pos : 0 < Cγ := by
    dsimp [Cγ]
    have h1 : 0 < 1 - εstar := by linarith
    positivity
  let C : ℝ := max B₀ (B₀ * (1 + Cγ ^ 2) * Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)))
  refine ⟨C, lt_of_lt_of_le hB₀_pos (le_max_left _ _), ?_⟩
  intro T μ E
  by_cases hsmall : E.τ T / τθ < B₀
  · exact le_trans hsmall.le (le_max_left _ _)
  · push Not at hsmall
    -- Let t₀ be the least index ≤ T with τ t₀ / τθ ≥ B₀
    have hex : ∃ t, t ≤ T ∧ B₀ ≤ E.τ t / τθ := ⟨T, le_rfl, hsmall⟩
    classical
    let t₀ : ℕ := Nat.find hex
    have ht₀_spec : t₀ ≤ T ∧ B₀ ≤ E.τ t₀ / τθ := Nat.find_spec hex
    have ht₀_le : t₀ ≤ T := ht₀_spec.1
    have ht₀_ge_B₀ : B₀ ≤ E.τ t₀ / τθ := ht₀_spec.2
    -- Note: if B₀ ≤ 1, then τ 0 / τθ = 1 ≥ B₀, so t₀ = 0; handle both t₀ = 0 and t₀ ≥ 1 cleanly!
    have hc_small : ∀ t, t₀ ≤ t → t ≤ T → 1 ≤ t → cOf E t ≤ εstar * Real.sqrt (xOf E t) := by
      intro t ht_ge ht_le ht1
      have hτ_ge : B₀ ≤ E.τ t / τθ :=
        le_trans ht₀_ge_B₀ (div_le_div_of_nonneg_right (E.τ_mono ht_ge ht_le) hτθ.le)
      have hτ_ratio : τθ / E.τ t ≤ εstar ^ 2 / M ^ 2 := by
        have hM_pos : 0 < M := by dsimp [M]; positivity
        have hτt := E.τ_pos t ht_le
        have hge : M ^ 2 / εstar ^ 2 ≤ E.τ t / τθ := le_trans (le_max_right _ _) hτ_ge
        rw [div_le_div_iff₀ (by positivity) hτθ] at hge
        rw [div_le_div_iff₀ hτt (by positivity)]
        linarith
      have hsqrt_le : Real.sqrt (τθ / E.τ t) ≤ εstar / M := by
        have hM_pos : 0 < M := by dsimp [M]; positivity
        calc Real.sqrt (τθ / E.τ t) ≤ Real.sqrt (εstar ^ 2 / M ^ 2) := Real.sqrt_le_sqrt hτ_ratio
          _ = Real.sqrt ((εstar / M) ^ 2) := by ring_nf
          _ = εstar / M := Real.sqrt_sq (by positivity)
      have hM_pos : 0 < M := by dsimp [M]; positivity
      have hcb := E.c_upper_bound ht1 ht_le
      calc cOf E t ≤ M * Real.sqrt (τθ / E.τ t) * Real.sqrt (xOf E t) := hcb
        _ ≤ M * (εstar / M) * Real.sqrt (xOf E t) := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hsqrt_le hM_pos.le
            · exact Real.sqrt_nonneg _
        _ = εstar * Real.sqrt (xOf E t) := by field_simp [hM_pos.ne']
    have hc_le_ε : ∀ t, t₀ ≤ t → t ≤ T → 1 ≤ t → cOf E t ≤ εstar := by
      intro t ht_ge ht_le ht1
      calc cOf E t ≤ εstar * Real.sqrt (xOf E t) := hc_small t ht_ge ht_le ht1
        _ ≤ εstar * 1 := mul_le_mul_of_nonneg_left
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (E.x_mem_Ioo ht1 ht_le).2.le) hε0.le
        _ = εstar := mul_one _
    -- Backward induction bound: for all k with t₀ ≤ T - k and 1 ≤ T - k:
    -- yOf E (T - k) ≤ √((1 + ε*) / (1 - ε*)) * γtilde^k * ∏ j ∈ Icc 1 k, (1 - γ^j)⁻¹
    have hy_ind : ∀ k : ℕ, t₀ ≤ T - k → 1 ≤ T - k →
        yOf E (T - k) ≤ Real.sqrt ((1 + εstar) / (1 - εstar)) * γtilde ^ k *
          ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ := by
      intro k
      induction k with
      | zero =>
        intro hk_ge hk1
        simp only [Nat.sub_zero, pow_zero, mul_one, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
          Finset.prod_empty]
        have hxT := E.x_T_eq
        have hcT : cOf E T ≤ εstar := hc_le_ε T (by omega) le_rfl E.hT
        have h1ε : 0 < 1 - εstar := by linarith
        unfold yOf
        apply Real.sqrt_le_sqrt
        rw [hxT]
        have hden : 1 - (1 + cOf E T) / 2 = (1 - cOf E T) / 2 := by ring
        rw [hden]
        have : (1 + cOf E T) / 2 / ((1 - cOf E T) / 2) = (1 + cOf E T) / (1 - cOf E T) := by
          field_simp [show (1 : ℝ) - cOf E T ≠ 0 by linarith]
        rw [this]
        have h1c : 0 < 1 - cOf E T := by linarith
        rw [div_le_div_iff₀ h1c h1ε]
        nlinarith [E.c_nonneg E.hT le_rfl]
      | succ k ih =>
        intro hk_ge hk1
        have htk : T - k ≤ T := Nat.sub_le T k
        have htk_ge2 : 2 ≤ T - k := by omega
        have htk_ge_t0 : t₀ ≤ T - k := by omega
        have htk_prev : T - k - 1 = T - (k + 1) := by omega
        have hrec := E.y_exact_recursion htk_ge2 htk
        rw [htk_prev] at hrec
        have hx_p := E.x_mem_Ioo hk1 (by omega)
        have hc_p := hc_small (T - (k + 1)) hk_ge (by omega) hk1
        have hc_p0 := E.c_nonneg hk1 (by omega)
        have hden_p := (E.q_eq_of_lt hk1 (by omega)).2
        have hphi := lemma2_phi_lower_bound hε0 hε_le hx_p.1 hx_p.2 hc_p0 hc_p hden_p
        have hc_t := hc_le_ε (T - k) htk_ge_t0 htk (by omega)
        have h1c_t : 1 - εstar ≤ 1 - cOf E (T - k) := by linarith
        have h1ε : 0 < 1 - εstar := by linarith
        have h1g : 0 < 1 - γ ^ (k + 1) :=
          sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (Nat.succ_ne_zero k))
        have hsub_eq : T - (T - (k + 1)) = k + 1 := by omega
        rw [hsub_eq] at hrec
        have hy_p_nn : 0 ≤ yOf E (T - (k + 1)) := Real.sqrt_nonneg _
        have hy_t_nn : 0 ≤ yOf E (T - k) := Real.sqrt_nonneg _
        have hstep1 : yOf E (T - (k + 1)) * ((1 - 8 * εstar ^ 2) / (1 + 2 * εstar ^ 2)) ≤
            γ / ((1 - γ ^ (k + 1)) * (1 - εstar)) * yOf E (T - k) := by
          calc yOf E (T - (k + 1)) * ((1 - 8 * εstar ^ 2) / (1 + 2 * εstar ^ 2))
              ≤ yOf E (T - (k + 1)) * ((1 - xOf E (T - (k + 1))) * Real.sqrt (1 - xOf E (T - (k + 1))) /
                  (1 - 2 * xOf E (T - (k + 1)) + cOf E (T - (k + 1)))) :=
                mul_le_mul_of_nonneg_left hphi hy_p_nn
            _ = γ / ((1 - γ ^ (k + 1)) * (1 - cOf E (T - k))) * yOf E (T - k) := hrec
            _ ≤ γ / ((1 - γ ^ (k + 1)) * (1 - εstar)) * yOf E (T - k) := by
                apply mul_le_mul_of_nonneg_right _ hy_t_nn
                apply div_le_div_of_nonneg_left hγ0.le (mul_pos h1g h1ε)
                exact mul_le_mul_of_nonneg_left h1c_t h1g.le
        have hphi_pos : 0 < (1 - 8 * εstar ^ 2) / (1 + 2 * εstar ^ 2) := by
          have : 0 < 1 - 8 * εstar ^ 2 := by nlinarith
          positivity
        have hstep2 : yOf E (T - (k + 1)) ≤ γtilde / (1 - γ ^ (k + 1)) * yOf E (T - k) := by
          rw [← le_div_iff₀ hphi_pos] at hstep1
          refine le_trans hstep1 ?_
          rw [show γ / ((1 - γ ^ (k + 1)) * (1 - εstar)) * yOf E (T - k) /
              ((1 - 8 * εstar ^ 2) / (1 + 2 * εstar ^ 2)) =
              (γ * (1 + 2 * εstar ^ 2) / ((1 - εstar) * (1 - 8 * εstar ^ 2))) /
                (1 - γ ^ (k + 1)) * yOf E (T - k) by
            field_simp [h1g.ne', h1ε.ne', (show (1 : ℝ) - 8 * εstar ^ 2 ≠ 0 by nlinarith),
              (show (1 : ℝ) + 2 * εstar ^ 2 ≠ 0 by positivity)]]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγ_eff h1g.le) hy_t_nn
        have hih := ih htk_ge_t0 (by omega)
        have hprod_succ : ∏ j ∈ Finset.Icc 1 (k + 1), (1 - γ ^ j)⁻¹ =
            (1 - γ ^ (k + 1))⁻¹ * ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹ := by
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), mul_comm]
        calc yOf E (T - (k + 1))
            ≤ γtilde / (1 - γ ^ (k + 1)) * yOf E (T - k) := hstep2
          _ ≤ γtilde / (1 - γ ^ (k + 1)) *
                (Real.sqrt ((1 + εstar) / (1 - εstar)) * γtilde ^ k *
                  ∏ j ∈ Finset.Icc 1 k, (1 - γ ^ j)⁻¹) :=
              mul_le_mul_of_nonneg_left hih (div_nonneg hγt_pos.le h1g.le)
          _ = Real.sqrt ((1 + εstar) / (1 - εstar)) * γtilde ^ (k + 1) *
                ∏ j ∈ Finset.Icc 1 (k + 1), (1 - γ ^ j)⁻¹ := by
              rw [hprod_succ, pow_succ]; ring
    -- Simplify: for all t with max t₀ 1 ≤ t ≤ T, yOf E t ≤ Cγ * γtilde^(T - t)
    have hy_bound : ∀ t, max t₀ 1 ≤ t → t ≤ T → yOf E t ≤ Cγ * γtilde ^ (T - t) := by
      intro t ht_ge ht_le
      have h1 := hy_ind (T - t) (by omega) (by omega)
      rw [show T - (T - t) = t by omega] at h1
      calc yOf E t
          ≤ Real.sqrt ((1 + εstar) / (1 - εstar)) * γtilde ^ (T - t) *
              ∏ j ∈ Finset.Icc 1 (T - t), (1 - γ ^ j)⁻¹ := h1
        _ ≤ Real.sqrt ((1 + εstar) / (1 - εstar)) * γtilde ^ (T - t) * Pγ := by
            apply mul_le_mul_of_nonneg_left (hPγ (T - t))
            have : 0 < 1 - εstar := by linarith
            positivity
        _ = Cγ * γtilde ^ (T - t) := by dsimp [Cγ]; ring
    -- Product telescoping: τ T / τ (t₁) ≤ exp(Cγ² / (1 - γtilde²)) for t₁ = max t₀ 0
    have ht_prod : ∀ s, t₀ ≤ s → s ≤ T →
        E.τ T / E.τ s ≤ Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)) := by
      intro s hs_ge hs_le
      have htel : E.τ T / E.τ s = ∏ t ∈ Finset.Icc (s + 1) T, (E.τ t / E.τ (t - 1)) := by
        have : ∀ n, s ≤ n → n ≤ T →
            E.τ n / E.τ s = ∏ t ∈ Finset.Icc (s + 1) n, (E.τ t / E.τ (t - 1)) := by
          intro n hsn hnT
          induction n with
          | zero =>
            have : s = 0 := Nat.eq_zero_of_le_zero hsn
            subst this; simp [E.hτ0, hτθ.ne']
          | succ m ih =>
            rcases Nat.eq_or_lt_of_le hsn with rfl | hlt
            · simp [(E.τ_pos (m + 1) hnT).ne']
            · rw [Finset.prod_Icc_succ_top (by omega : s + 1 ≤ m + 1),
                ← ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hnT)]
              have hm : E.τ m ≠ 0 := (E.τ_pos m (Nat.le_of_succ_le hnT)).ne'
              have hs0 : E.τ s ≠ 0 := (E.τ_pos s (le_trans (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hnT))).ne'
              simp only [Nat.add_sub_cancel]
              field_simp [hm, hs0]
        exact this T hs_le le_rfl
      rw [htel]
      have hfactor_le : ∀ t ∈ Finset.Icc (s + 1) T,
          E.τ t / E.τ (t - 1) ≤ Real.exp (Cγ ^ 2 * (γtilde ^ 2) ^ (T - t)) := by
        intro t ht
        have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
        have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
        have htm : max t₀ 1 ≤ t := max_le (by have := (Finset.mem_Icc.mp ht).1; omega) ht1
        rw [E.τ_ratio_eq_one_add_y_sq ht1 htT]
        have hy := hy_bound t htm htT
        have hysq : (yOf E t) ^ 2 ≤ Cγ ^ 2 * (γtilde ^ 2) ^ (T - t) := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
          rw [mul_pow, ← pow_mul, mul_comm (T - t) 2, pow_mul] at this
          exact this
        calc 1 + (yOf E t) ^ 2
            ≤ 1 + Cγ ^ 2 * (γtilde ^ 2) ^ (T - t) := by linarith
          _ ≤ Real.exp (Cγ ^ 2 * (γtilde ^ 2) ^ (T - t)) := by
              linarith [Real.add_one_le_exp (Cγ ^ 2 * (γtilde ^ 2) ^ (T - t))]
      have hprod_le : ∏ t ∈ Finset.Icc (s + 1) T, (E.τ t / E.τ (t - 1)) ≤
          ∏ t ∈ Finset.Icc (s + 1) T, Real.exp (Cγ ^ 2 * (γtilde ^ 2) ^ (T - t)) := by
        apply finset_prod_le_prod_real
        · intro t ht
          exact div_nonneg (E.τ_pos t (Finset.mem_Icc.mp ht).2).le
            (E.τ_pos (t - 1) (Nat.le_trans (Nat.sub_le t 1) (Finset.mem_Icc.mp ht).2)).le
        · exact hfactor_le
      calc ∏ t ∈ Finset.Icc (s + 1) T, (E.τ t / E.τ (t - 1))
          ≤ ∏ t ∈ Finset.Icc (s + 1) T, Real.exp (Cγ ^ 2 * (γtilde ^ 2) ^ (T - t)) := hprod_le
        _ = Real.exp (∑ t ∈ Finset.Icc (s + 1) T, Cγ ^ 2 * (γtilde ^ 2) ^ (T - t)) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)) := by
            apply Real.exp_le_exp.mpr
            rw [← Finset.mul_sum]
            have hsum_le : ∑ t ∈ Finset.Icc (s + 1) T, (γtilde ^ 2) ^ (T - t) ≤
                ∑ j ∈ Finset.range (T + 1), (γtilde ^ 2) ^ j := by
              let f : ℕ → ℕ := fun t => T - t
              have hinj : Set.InjOn f (Finset.Icc (s + 1) T) := by
                intro a ha b hb hab
                simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
                dsimp [f] at hab; omega
              have hmap : Finset.image f (Finset.Icc (s + 1) T) ⊆ Finset.range (T + 1) := by
                intro j hj
                rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
                simp only [Finset.mem_Icc] at ht
                simp only [Finset.mem_range, f]; omega
              calc ∑ t ∈ Finset.Icc (s + 1) T, (γtilde ^ 2) ^ (T - t)
                  = ∑ j ∈ Finset.image f (Finset.Icc (s + 1) T), (γtilde ^ 2) ^ j :=
                    (Finset.sum_image hinj).symm
                _ ≤ ∑ j ∈ Finset.range (T + 1), (γtilde ^ 2) ^ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg hmap (fun j _ _ => by positivity)
            have hγt2_lt : γtilde ^ 2 < 1 := by nlinarith
            have hgeom : ∑ j ∈ Finset.range (T + 1), (γtilde ^ 2) ^ j ≤ 1 / (1 - γtilde ^ 2) := by
              rw [geom_sum_eq hγt2_lt.ne]
              have h1 : 0 < 1 - γtilde ^ 2 := sub_pos.mpr hγt2_lt
              rw [show ((γtilde ^ 2) ^ (T + 1) - 1) / (γtilde ^ 2 - 1) =
                  (1 - (γtilde ^ 2) ^ (T + 1)) / (1 - γtilde ^ 2) by
                field_simp [h1.ne', sub_ne_zero.mpr hγt2_lt.ne]; ring]
              exact div_le_div_of_nonneg_right (by linarith [pow_pos (sq_pos_of_pos hγt_pos) (T + 1)]) h1.le
            calc Cγ ^ 2 * ∑ t ∈ Finset.Icc (s + 1) T, (γtilde ^ 2) ^ (T - t)
                ≤ Cγ ^ 2 * (1 / (1 - γtilde ^ 2)) :=
                  mul_le_mul_of_nonneg_left (le_trans hsum_le hgeom) (sq_nonneg _)
              _ = Cγ ^ 2 / (1 - γtilde ^ 2) := by ring
    -- Combine: handle t₀ = 0 vs t₀ ≥ 1
    have hfinal : E.τ T / τθ ≤ B₀ * (1 + Cγ ^ 2) * Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)) := by
      rcases Nat.eq_zero_or_pos t₀ with ht₀_zero | ht₀_pos
      · have hprod := ht_prod 0 (by omega) (Nat.zero_le T)
        rw [E.hτ0] at hprod
        have h1C : 1 ≤ 1 + Cγ ^ 2 := by nlinarith [sq_nonneg Cγ]
        have hexp_nn : 0 ≤ Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)) := (Real.exp_pos _).le
        have hBC : 1 ≤ B₀ * (1 + Cγ ^ 2) := by nlinarith [hB₀_ge_one]
        calc E.τ T / τθ ≤ Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)) := hprod
          _ = 1 * Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)) := by ring
          _ ≤ B₀ * (1 + Cγ ^ 2) * Real.exp (Cγ ^ 2 / (1 - γtilde ^ 2)) :=
              mul_le_mul_of_nonneg_right hBC hexp_nn
      · have hlt_B₀ : E.τ (t₀ - 1) / τθ < B₀ := by
          by_contra h
          push Not at h
          have hmin := Nat.find_min' hex ⟨by omega, h⟩
          omega
        have hjump : E.τ t₀ / E.τ (t₀ - 1) ≤ 1 + Cγ ^ 2 := by
          rw [E.τ_ratio_eq_one_add_y_sq ht₀_pos ht₀_le]
          have hy := hy_bound t₀ (max_le le_rfl ht₀_pos) ht₀_le
          have hγp : γtilde ^ (T - t₀) ≤ 1 := pow_le_one₀ hγt_pos.le hγt_lt.le
          have hy' : yOf E t₀ ≤ Cγ := le_trans hy (by nlinarith)
          have hsq : (yOf E t₀) ^ 2 ≤ Cγ ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy' 2
            exact this
          linarith
        have hprod := ht_prod t₀ le_rfl ht₀_le
        have hsplit : E.τ T / τθ =
            (E.τ (t₀ - 1) / τθ) * (E.τ t₀ / E.τ (t₀ - 1)) * (E.τ T / E.τ t₀) := by
          have h1 : E.τ (t₀ - 1) ≠ 0 := (E.τ_pos (t₀ - 1) (by omega)).ne'
          have h2 : E.τ t₀ ≠ 0 := (E.τ_pos t₀ ht₀_le).ne'
          field_simp [hτθ.ne', h1, h2]
        rw [hsplit]
        have hτ_nn : 0 ≤ E.τ (t₀ - 1) / τθ := div_nonneg (E.τ_pos (t₀ - 1) (by omega)).le hτθ.le
        have hj_nn : 0 ≤ E.τ t₀ / E.τ (t₀ - 1) :=
          div_nonneg (E.τ_pos t₀ ht₀_le).le (E.τ_pos (t₀ - 1) (by omega)).le
        have hp_nn : 0 ≤ E.τ T / E.τ t₀ :=
          div_nonneg (E.τ_pos T le_rfl).le (E.τ_pos t₀ ht₀_le).le
        exact mul_le_mul (mul_le_mul hlt_B₀.le hjump hj_nn hB₀_pos.le) hprod hp_nn
          (mul_nonneg hB₀_pos.le (by positivity))
    exact le_trans hfinal (le_max_right _ _)

/-! ## Part 5: Exact Rational Two-Round Witness (`T = 2`, `μ = 1/2`, Market Orders) -/

/-- Exact rational **two-round** market-orders linear equilibrium satisfying all raw
Proposition 9.3 equations and second-order conditions together non-vacuously:
- `T = 2`, `τθ = τu = τε = 1`, `μ = 1/2`, `ρ = 3000/6167`, `γ = 88128/361303`
- `τ 0 = 1`, `τ 1 = 25/16`, `τ 2 = 625/144`
- `A 1 = 3/4`, `A 2 = 5/3`, `lam 1 = 12/25`, `lam 2 = 48/125`
- `a 1 = 6167/4080`, `a 2 = 35/24`
- `α 1 = -47/4080 < 0` (contrarian manipulation in round 1!), `α 2 = 15/8`
- `h 1 = 27/40`, `h 2 = 0`. -/
def concreteEquilibrium2 :
    LinearEquilibrium 2 1 1 1 (3000 / 6167) (1 / 2) (88128 / 361303) where
  hT := by norm_num
  hτθ := by norm_num
  hτu := by norm_num
  hτε := by norm_num
  hρ := by norm_num
  hμ_pos := by norm_num
  hμ_le := by norm_num
  hγ_pos := by norm_num
  hγ_lt := by norm_num
  τ := fun t => if t = 0 then 1 else if t = 1 then 25 / 16 else 625 / 144
  lam := fun t => if t = 1 then 12 / 25 else 48 / 125
  a := fun t => if t = 1 then 6167 / 4080 else 35 / 24
  α := fun t => if t = 1 then -(47 / 4080) else 15 / 8
  A := fun t => if t = 1 then 3 / 4 else 5 / 3
  h := fun t => if t = 1 then 27 / 40 else 0
  hτ0 := by simp
  hA_eq := by
    intro t ht1 htT
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl <;> norm_num
  hτ_rec := by
    intro t ht1 htT
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl <;> norm_num
  hlameq := by
    intro t ht1 htT
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl <;> norm_num
  ha_eq := by
    intro t ht1 htT
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl <;> norm_num
  hα_T := by norm_num
  hα_lt := by
    intro t ht1 htT
    have : t = 1 := by omega
    subst this; norm_num
  hh_T := by norm_num
  hh_rec := by
    intro t ht2 htT
    have : t = 2 := by omega
    subst this; norm_num
  hSOC := by
    intro t ht1 htT
    have : t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl <;> norm_num

end MedranoVives

#print axioms MedranoVives.LinearEquilibrium.corollary_step
#print axioms MedranoVives.LinearEquilibrium.mu_h_cancel
#print axioms MedranoVives.LinearEquilibrium.y_exact_recursion
#print axioms MedranoVives.lemma2_phi_lower_bound
#print axioms MedranoVives.prod_inv_one_sub_pow_bound
#print axioms MedranoVives.precision_uniform_bound
#print axioms MedranoVives.concreteEquilibrium2
