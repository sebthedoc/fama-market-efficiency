import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Negative answer to full-domain implementation of Example 6.1
# (`cvitanic-prelec-radas-sikic-end-characterization`, Part 2)

Source: Jakša Cvitanić, Dražen Prelec, Sonja Radas, and Hrvoje Šikić,
"Smooth Truth Serum Mechanisms: Two-Player Characterization, Equilibrium
Non-Domination, and Information Sensitivity", arXiv:2611.38434v1 (28 Nov 2026),
Section 7, p. 19 (and Remark 6.2, p. 18):
> "It is also unknown whether the information-gain interim payoffs of Example 6.1
> can be implemented on the full D_+ domain without restricting beliefs and reports
> away from the boundary."

We prove IN FULL that NO real-valued IC mechanism `(f11, f10, f01, f00)` on the
full domain `D_+ = {(x, y) ∈ (0, 1)^2 : y < x}` (with no continuity, smoothness,
or boundedness assumptions) can implement the information-gain interim payoffs
of Example 6.1:
  `V1 x y = x * log (x / y) + log (1 - x + y)`
  `V0 x y = (1 - y) * log ((1 - y) / (1 - x)) + log (1 - x + y)`.

(Note: the first sentence of Section 7, p. 19, about combining prescribed payments
with END remains open and is NOT claimed here.)
-/

namespace CvitaniPrelecRadasSikic

/-- A two-player binary-type mechanism `(f11, f10, f01, f00)` (no regularity assumed). -/
structure Mech where
  f11 : ℝ → ℝ → ℝ
  f10 : ℝ → ℝ → ℝ
  f01 : ℝ → ℝ → ℝ
  f00 : ℝ → ℝ → ℝ

/-- The mechanism is IC on `D_+` and implements honest interim payoffs `(V1, V0)`
(we record the exact honest type-1 equation and type-0 deviation inequality against `(1, x)`
used in Proposition 6.5). -/
def ImplementsIC (M : Mech) (V1 V0 : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < y → y < x → x < 1 →
    V1 x y = x * M.f11 x x + (1 - x) * M.f10 x y ∧
    y * M.f11 x x + (1 - y) * M.f10 x y ≤ V0 x y

/-- Information-gain interim payoff of type 1 (Example 6.1, p. 17). -/
noncomputable def V1InfoGain (x y : ℝ) : ℝ :=
  x * Real.log (x / y) + Real.log (1 - x + y)

/-- Information-gain interim payoff of type 0 (Example 6.1, p. 17). -/
noncomputable def V0InfoGain (x y : ℝ) : ℝ :=
  (1 - y) * Real.log ((1 - y) / (1 - x)) + Real.log (1 - x + y)

/-- Full-domain version of Proposition 6.5's necessary inequality for `α(x)`:
for any IC mechanism implementing `(V1, V0)` on `D_+` and any `(x, y) ∈ D_+`,
`(1 - y) * V1 x y - (1 - x) * V0 x y ≤ (x - y) * f11 x x`. -/
theorem prop_6_5_alpha_bound (M : Mech) (V1 V0 : ℝ → ℝ → ℝ)
    (hIC : ImplementsIC M V1 V0)
    (x y : ℝ) (hy0 : 0 < y) (hyx : y < x) (hx1 : x < 1) :
    (1 - y) * V1 x y - (1 - x) * V0 x y ≤ (x - y) * M.f11 x x := by
  obtain ⟨hV1, hdev0⟩ := hIC x y hy0 hyx hx1
  have h1x : 0 ≤ 1 - x := by linarith
  have hmul : (1 - x) * (y * M.f11 x x + (1 - y) * M.f10 x y) ≤ (1 - x) * V0 x y :=
    mul_le_mul_of_nonneg_left hdev0 h1x
  rw [hV1]
  linarith

/-- Auxiliary bound: `Real.log 2 < 1` (since `2 < exp 1`). -/
theorem log_two_lt_one : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2e
  rwa [Real.log_exp] at this

/-- Explicit blow-up at `x = 1/2` as `y → 0+`: for every real `A`, there exists
`y ∈ (0, 1/2)` such that `(1/2 - y) * A < (1 - y) * V1InfoGain (1/2) y - (1/2) * V0InfoGain (1/2) y`. -/
theorem example_6_1_alpha_unbounded_at_half (A : ℝ) :
    ∃ y : ℝ, 0 < y ∧ y < (1 : ℝ) / 2 ∧
      ((1 : ℝ) / 2 - y) * A <
        (1 - y) * V1InfoGain ((1 : ℝ) / 2) y - ((1 : ℝ) / 2) * V0InfoGain ((1 : ℝ) / 2) y := by
  let c : ℝ := 4 * max 0 A + 8
  have hc_ge8 : 8 ≤ c := by
    have : 0 ≤ max (0 : ℝ) A := le_max_left _ _
    linarith
  let y : ℝ := Real.exp (-c) / 2
  have hexp_pos : 0 < Real.exp (-c) := Real.exp_pos (-c)
  have hexp_lt1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy_half : y < (1 : ℝ) / 2 := by dsimp [y]; linarith
  refine ⟨y, hy0, hy_half, ?_⟩
  have hlog2 : Real.log 2 < 1 := log_two_lt_one
  -- Lower bound on V1InfoGain (1/2) y
  have hratio1 : ((1 : ℝ) / 2) / y = Real.exp c := by
    dsimp [y]
    have h1 : Real.exp (-c) ≠ 0 := ne_of_gt hexp_pos
    field_simp [h1]
    rw [← Real.exp_add]
    simp
  have hlog_mid_ge : -1 < Real.log (1 - (1 : ℝ) / 2 + y) := by
    have hle : (1 : ℝ) / 2 ≤ 1 - (1 : ℝ) / 2 + y := by linarith
    have hlog_le : Real.log ((1 : ℝ) / 2) ≤ Real.log (1 - (1 : ℝ) / 2 + y) :=
      Real.log_le_log (by norm_num) hle
    have hlog_half : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hV1_ge : c / 2 - 1 ≤ V1InfoGain ((1 : ℝ) / 2) y := by
    unfold V1InfoGain
    rw [hratio1, Real.log_exp]
    linarith
  have hV1_nonneg : 0 ≤ V1InfoGain ((1 : ℝ) / 2) y := by linarith
  have hterm1 : c / 4 - (1 : ℝ) / 2 ≤ (1 - y) * V1InfoGain ((1 : ℝ) / 2) y := by
    have h1y : (1 : ℝ) / 2 ≤ 1 - y := by linarith
    calc c / 4 - (1 : ℝ) / 2
        = ((1 : ℝ) / 2) * (c / 2 - 1) := by ring
      _ ≤ (1 - y) * V1InfoGain ((1 : ℝ) / 2) y :=
          mul_le_mul h1y hV1_ge (by linarith) (by linarith)
  -- Upper bound on V0InfoGain (1/2) y
  have hratio0_le : (1 - y) / (1 - (1 : ℝ) / 2) ≤ 2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
    linarith
  have hratio0_pos : 0 < (1 - y) / (1 - (1 : ℝ) / 2) := by
    apply div_pos <;> linarith
  have hlog0_le : Real.log ((1 - y) / (1 - (1 : ℝ) / 2)) ≤ Real.log 2 :=
    Real.log_le_log hratio0_pos hratio0_le
  have hlog0_nonneg : 0 ≤ Real.log ((1 - y) / (1 - (1 : ℝ) / 2)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
    linarith
  have hlog_mid_le : Real.log (1 - (1 : ℝ) / 2 + y) ≤ 0 := by
    apply Real.log_nonpos (by linarith) (by linarith)
  have hV0_le : V0InfoGain ((1 : ℝ) / 2) y ≤ 1 := by
    unfold V0InfoGain
    have hmul : (1 - y) * Real.log ((1 - y) / (1 - (1 : ℝ) / 2)) ≤ 1 * Real.log 2 :=
      mul_le_mul (by linarith) hlog0_le hlog0_nonneg (by norm_num)
    linarith
  -- Compare RHS and LHS
  have hA_le_max : A ≤ max 0 A := le_max_right _ _
  have hmax_nonneg : 0 ≤ max (0 : ℝ) A := le_max_left _ _
  have hlhs_le : ((1 : ℝ) / 2 - y) * A ≤ max 0 A / 2 := by
    have hstep1 : ((1 : ℝ) / 2 - y) * A ≤ ((1 : ℝ) / 2 - y) * max 0 A :=
      mul_le_mul_of_nonneg_left hA_le_max (by linarith)
    have hstep2 : ((1 : ℝ) / 2 - y) * max 0 A ≤ ((1 : ℝ) / 2) * max 0 A :=
      mul_le_mul_of_nonneg_right (by linarith) hmax_nonneg
    linarith
  have hc_eq : c / 4 - 1 = max 0 A + 1 := by dsimp [c]; ring
  linarith

/-- Main theorem (negative answer to Example 6.1 full-domain implementation):
NO real-valued IC mechanism on the full domain `D_+` (even without continuity,
smoothness, or boundedness) can implement the information-gain interim payoffs
`V1InfoGain, V0InfoGain`. -/
theorem no_full_domain_implementation_example_6_1 :
    ¬ ∃ M : Mech, ImplementsIC M V1InfoGain V0InfoGain := by
  rintro ⟨M, hIC⟩
  obtain ⟨y, hy0, hy_half, hcontra⟩ :=
    example_6_1_alpha_unbounded_at_half (M.f11 ((1 : ℝ) / 2) ((1 : ℝ) / 2))
  have hbound := prop_6_5_alpha_bound M V1InfoGain V0InfoGain hIC
    ((1 : ℝ) / 2) y hy0 hy_half (by norm_num)
  have hsimp : 1 - ((1 : ℝ) / 2) = (1 : ℝ) / 2 := by norm_num
  rw [hsimp] at hbound
  linarith

#print axioms prop_6_5_alpha_bound
#print axioms example_6_1_alpha_unbounded_at_half
#print axioms no_full_domain_implementation_example_6_1

end CvitaniPrelecRadasSikic
