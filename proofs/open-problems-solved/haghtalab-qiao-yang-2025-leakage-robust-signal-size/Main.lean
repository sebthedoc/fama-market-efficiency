import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Counterexample to `OPT_expected(k-clique) ≤ OPT_expected(k-star)`

Reference: Nika Haghtalab, Mingda Qiao, and Kunhe Yang,
"Leakage-Robust Bayesian Persuasion", ACM EC 2025, arXiv:2411.16624v2,
Section 2 (model) and Section 5 (open problem: "Is k-broadcast always harder than
k-clique, and is k-clique always harder than k-star?").

We prove two counterexamples over ℝ (valid real-valued probability distributions
on arbitrary finite product signal spaces, with strictly interior persuasion
thresholds pᵢ ∈ (0, 1) and monotone supermodular sender utilities V(∅) = 0).
The lower-bound schemes adapt the matching-signs construction of Appendix E.1
of arXiv:2411.16624v2.

1. Primary result: `n = 4`, equal maximum in-degree `k = 2` (`3-clique` vs `2-star`):
   `λ = 1/2`, `θ = (1, 1/20, 1/20, 1/20)`, `V(S) = 1[1 ∈ S] + (1/5)·1[S = {1,2,3,4}]`.
   - Under `3-clique` (max in-degree 2, 6 directed edges), an explicit two-signal
     parity scheme achieves `41/40`.
   - Under `2-star` (max in-degree 2, 2 directed edges), EVERY real-valued signaling
     scheme on EVERY finite product signal space `S₁ × S₂ × S₃ × S₄` achieves at most `1`.

2. Literal parameterisation: `n = 3, k = 2` (`2-clique` vs `2-star`, in-degrees 1 vs 2):
   `λ = 1/2`, `θ = (1, 1/20, 1/20)`, `V(S) = 1[1 ∈ S] + (1/4)·1[S = {1,2,3}]`.
   - Under `2-clique`, an explicit two-signal matching-signs scheme achieves `25/24`.
   - Under `2-star`, EVERY real-valued signaling scheme on EVERY finite product
     signal space `S₁ × S₂ × S₃` achieves at most `1`.
   (Note: as printed, a `k-clique` has in-degree `k - 1` while a `k-star` has in-degree `k`,
   so at `k = 1` a `1-clique` has no edges and beats `1-star`; the `n = 4` example
   matches both families at maximum in-degree `2`.)

This is an exact comparison for one monotone supermodular utility (part of the last
question in Section 5; `k-broadcast ≤ k-clique`, monotonicity in `k`, and the signal-space
questions remain open). Related work: Babichenko, Talgam-Cohen, Xu, and Zabarnyi
(arXiv:2111.09789, Theorem 7); Kerman, Tenev, and Zabarnyi (arXiv:2509.09099).
-/

open scoped BigOperators
open Finset

namespace LeakageCounterexample

noncomputable section
open scoped Classical

/-- A valid signaling scheme on a finite signal space `S`:
two non-negative probability distributions `μ₀` (under state `ω₀`) and `μ₁` (under state `ω₁`). -/
structure Scheme (S : Type*) [Fintype S] where
  μ0 : S → ℝ
  μ1 : S → ℝ
  μ0_nonneg : ∀ s, 0 ≤ μ0 s
  μ1_nonneg : ∀ s, 0 ≤ μ1 s
  μ0_sum : ∑ s : S, μ0 s = 1
  μ1_sum : ∑ s : S, μ1 s = 1

/-- Indicator best response matching Eq. (eq:br-leakage): returns `1` iff `m0 ≤ θ * m1`. -/
def br (θ m0 m1 : ℝ) : ℝ :=
  if m0 ≤ θ * m1 then 1 else 0

lemma br_nonneg (θ m0 m1 : ℝ) : 0 ≤ br θ m0 m1 := by
  unfold br; split_ifs <;> norm_num

lemma br_le_one (θ m0 m1 : ℝ) : br θ m0 m1 ≤ 1 := by
  unfold br; split_ifs <;> norm_num

lemma br_mul_le_self {θ : ℝ} (m0 : ℝ) {m1 : ℝ} (h1 : 0 ≤ m1) (hθ : 0 ≤ θ) :
    br θ m0 m1 * m0 ≤ θ * m1 := by
  unfold br
  split_ifs with h
  · linarith
  · simp; positivity

/-- Pull a constant factor out of a sum over an indicator. -/
private lemma sum_ite_mul_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (c : ℝ) :
    ∑ x : α, f x * (c * if p x then (1 : ℝ) else 0) = c * ∑ x : α, if p x then f x else 0 := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : p x <;> simp [h] <;> ring

/-- Helper for summing a `ℝ`-valued indicator over a filtered `Finset`. -/
lemma sum_if_le_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x : α, (if p x then f x else 0) ≤ ∑ x : α, f x :=
  sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact hf x]

/-! ## Part 1: `n = 3, k = 2` (`2-clique` vs `2-star`) -/

section N3

/-- Persuasion levels for `n = 3`: `θ₁ = 1`, `θ₂ = θ₃ = 1/20`. -/
def ε3 : ℝ := 1 / 20
/-- Bonus utility for unanimity in `n = 3`. -/
def c3 : ℝ := 1 / 4

/-- Sender utility `V(a₁, a₂, a₃) = a₁ + (1/4)·a₁·a₂·a₃` for `aᵢ ∈ {0, 1}`. -/
def V3 (a1 a2 a3 : ℝ) : ℝ := a1 + c3 * (a1 * a2 * a3)

/-- `V3` is bounded above by `a₁ + c₃·a₂·a₃` when `aᵢ ∈ [0, 1]`. -/
lemma V3_le_base_and_23 {a1 a2 a3 : ℝ}
    (ha1' : a1 ≤ 1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) :
    V3 a1 a2 a3 ≤ a1 + c3 * (a2 * a3) := by
  unfold V3 c3
  have : a1 * (a2 * a3) ≤ 1 * (a2 * a3) :=
    mul_le_mul_of_nonneg_right ha1' (mul_nonneg ha2 ha3)
  linarith

/-- Explicit two-signal scheme on `Bool × Bool × Bool` for `n = 3`:
under `ω₁`, `(true, true, true)` and `(true, false, false)` each have probability `1/2`;
under `ω₀`, `(true, true, false)` and `(true, false, true)` each have probability `1/2`. -/
def witness3 : Scheme (Bool × Bool × Bool) where
  μ0 s := match s with
    | (true, true, false) => 1 / 2
    | (true, false, true) => 1 / 2
    | _ => 0
  μ1 s := match s with
    | (true, true, true) => 1 / 2
    | (true, false, false) => 1 / 2
    | _ => 0
  μ0_nonneg s := by rcases s with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> norm_num
  μ1_nonneg s := by rcases s with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> norm_num
  μ0_sum := by simp [Fintype.sum_prod_type]; norm_num
  μ1_sum := by simp [Fintype.sum_prod_type]; norm_num

/-- Expected downstream utility of a scheme on `n = 3` under `2-clique`
(uniform over pairs `{1,2}`, `{1,3}`, `{2,3}`). -/
def util2Clique3 {S1 S2 S3 : Type*} [Fintype S1] [Fintype S2] [Fintype S3]
    [DecidableEq S1] [DecidableEq S2] [DecidableEq S3]
    (μ : Scheme (S1 × S2 × S3)) : ℝ :=
  let m0_1 (s1 : S1) := ∑ s2 : S2, ∑ s3 : S3, μ.μ0 (s1, s2, s3)
  let m1_1 (s1 : S1) := ∑ s2 : S2, ∑ s3 : S3, μ.μ1 (s1, s2, s3)
  let m0_2 (s2 : S2) := ∑ s1 : S1, ∑ s3 : S3, μ.μ0 (s1, s2, s3)
  let m1_2 (s2 : S2) := ∑ s1 : S1, ∑ s3 : S3, μ.μ1 (s1, s2, s3)
  let m0_3 (s3 : S3) := ∑ s1 : S1, ∑ s2 : S2, μ.μ0 (s1, s2, s3)
  let m1_3 (s3 : S3) := ∑ s1 : S1, ∑ s2 : S2, μ.μ1 (s1, s2, s3)
  let m0_12 (s1 : S1) (s2 : S2) := ∑ s3 : S3, μ.μ0 (s1, s2, s3)
  let m1_12 (s1 : S1) (s2 : S2) := ∑ s3 : S3, μ.μ1 (s1, s2, s3)
  let m0_13 (s1 : S1) (s3 : S3) := ∑ s2 : S2, μ.μ0 (s1, s2, s3)
  let m1_13 (s1 : S1) (s3 : S3) := ∑ s2 : S2, μ.μ1 (s1, s2, s3)
  let m0_23 (s2 : S2) (s3 : S3) := ∑ s1 : S1, μ.μ0 (s1, s2, s3)
  let m1_23 (s2 : S2) (s3 : S3) := ∑ s1 : S1, μ.μ1 (s1, s2, s3)
  let u (s : S1 × S2 × S3) : ℝ :=
    (1 / 3) * (
      -- Clique {1,2}: 1 and 2 see (s1, s2); 3 sees s3.
      V3 (br 1 (m0_12 s.1 s.2.1) (m1_12 s.1 s.2.1))
         (br ε3 (m0_12 s.1 s.2.1) (m1_12 s.1 s.2.1))
         (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
      -- Clique {1,3}: 1 and 3 see (s1, s3); 2 sees s2.
      V3 (br 1 (m0_13 s.1 s.2.2) (m1_13 s.1 s.2.2))
         (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε3 (m0_13 s.1 s.2.2) (m1_13 s.1 s.2.2)) +
      -- Clique {2,3}: 2 and 3 see (s2, s3); 1 sees s1.
      V3 (br 1 (m0_1 s.1) (m1_1 s.1))
         (br ε3 (m0_23 s.2.1 s.2.2) (m1_23 s.2.1 s.2.2))
         (br ε3 (m0_23 s.2.1 s.2.2) (m1_23 s.2.1 s.2.2))
    )
  (1 / 2) * ∑ s, μ.μ0 s * u s + (1 / 2) * ∑ s, μ.μ1 s * u s

/-- Expected downstream utility of a scheme on `n = 3` under `2-star`
(uniform over centers `1`, `2`, `3`, each seeing all three signals). -/
def util2Star3 {S1 S2 S3 : Type*} [Fintype S1] [Fintype S2] [Fintype S3]
    [DecidableEq S1] [DecidableEq S2] [DecidableEq S3]
    (μ : Scheme (S1 × S2 × S3)) : ℝ :=
  let m0_2 (s2 : S2) := ∑ s1 : S1, ∑ s3 : S3, μ.μ0 (s1, s2, s3)
  let m1_2 (s2 : S2) := ∑ s1 : S1, ∑ s3 : S3, μ.μ1 (s1, s2, s3)
  let m0_3 (s3 : S3) := ∑ s1 : S1, ∑ s2 : S2, μ.μ0 (s1, s2, s3)
  let m1_3 (s3 : S3) := ∑ s1 : S1, ∑ s2 : S2, μ.μ1 (s1, s2, s3)
  let u (s : S1 × S2 × S3) : ℝ :=
    (1 / 3) * (
      -- Center 1: 1 sees full profile s; 2 sees s2; 3 sees s3.
      V3 (br 1 (μ.μ0 s) (μ.μ1 s))
         (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
      -- Center 2: 2 sees full profile s; 1 sees s1; 3 sees s3.
      V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
         (br ε3 (μ.μ0 s) (μ.μ1 s))
         (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
      -- Center 3: 3 sees full profile s; 1 sees s1; 2 sees s2.
      V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
         (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε3 (μ.μ0 s) (μ.μ1 s))
    )
  (1 / 2) * ∑ s, μ.μ0 s * u s + (1 / 2) * ∑ s, μ.μ1 s * u s

/-- Exact evaluation: `witness3` achieves `25/24` under `2-clique`. -/
theorem witness3_2clique_eq : util2Clique3 witness3 = 25 / 24 := by
  unfold util2Clique3 witness3 V3 br ε3 c3
  simp [Fintype.sum_prod_type]
  norm_num

/-- For EVERY finite product signal space `S₁ × S₂ × S₃` and EVERY valid signaling scheme,
the expected downstream utility under `2-star` is at most `1`. -/
theorem two_star_upper_bound_n3 {S1 S2 S3 : Type*} [Fintype S1] [Fintype S2] [Fintype S3]
    [DecidableEq S1] [DecidableEq S2] [DecidableEq S3]
    (μ : Scheme (S1 × S2 × S3)) :
    util2Star3 μ ≤ 1 := by
  classical
  -- Marginal probabilities of s2 and s3
  let m0_2 (s2 : S2) : ℝ := ∑ s1 : S1, ∑ s3 : S3, μ.μ0 (s1, s2, s3)
  let m1_2 (s2 : S2) : ℝ := ∑ s1 : S1, ∑ s3 : S3, μ.μ1 (s1, s2, s3)
  let m0_3 (s3 : S3) : ℝ := ∑ s1 : S1, ∑ s2 : S2, μ.μ0 (s1, s2, s3)
  let m1_3 (s3 : S3) : ℝ := ∑ s1 : S1, ∑ s2 : S2, μ.μ1 (s1, s2, s3)
  -- Indicators that receiver 2 (resp. 3) adopts when seeing no leaked signal
  let e2 (s2 : S2) : Prop := m0_2 s2 ≤ ε3 * m1_2 s2
  let e3 (s3 : S3) : Prop := m0_3 s3 ≤ ε3 * m1_3 s3
  let E2 (s : S1 × S2 × S3) : Prop := e2 s.2.1
  let E3 (s : S1 × S2 × S3) : Prop := e3 s.2.2
  -- p2, p3, p23 under μ1
  let p2 : ℝ := ∑ s : S1 × S2 × S3, if E2 s then μ.μ1 s else 0
  let p3 : ℝ := ∑ s : S1 × S2 × S3, if E3 s then μ.μ1 s else 0
  let p23 : ℝ := ∑ s : S1 × S2 × S3, if (E2 s ∧ E3 s) then μ.μ1 s else 0
  -- Basic nonnegativity and monotonicity of p2, p3, p23
  have hp23_le_p2 : p23 ≤ p2 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> simp [h2, h3, μ.μ1_nonneg s]
  have hp23_le_p3 : p23 ≤ p3 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> simp [h2, h3, μ.μ1_nonneg s]
  have hp23_nonneg : 0 ≤ p23 := sum_nonneg fun s _ => by
    split_ifs <;> [exact μ.μ1_nonneg s; norm_num]
  -- μ0(E2) ≤ ε3 * p2
  have hμ0_E2 : (∑ s : S1 × S2 × S3, if E2 s then μ.μ0 s else 0) ≤ ε3 * p2 := by
    have hL : (∑ s : S1 × S2 × S3, if E2 s then μ.μ0 s else 0) =
        ∑ s2 : S2, if e2 s2 then m0_2 s2 else 0 := by
      simp only [E2, m0_2, Fintype.sum_prod_type]
      rw [sum_comm]
      refine sum_congr rfl fun s2 _ => ?_
      by_cases h : e2 s2 <;> simp [h]
    have hR : p2 = ∑ s2 : S2, if e2 s2 then m1_2 s2 else 0 := by
      simp only [p2, E2, m1_2, Fintype.sum_prod_type]
      rw [sum_comm]
      refine sum_congr rfl fun s2 _ => ?_
      by_cases h : e2 s2 <;> simp [h]
    rw [hL, hR, mul_sum]
    refine sum_le_sum fun s2 _ => ?_
    by_cases h : e2 s2
    · simp only [h, ite_true]; exact h
    · simp [h]
  -- μ0(E3) ≤ ε3 * p3
  have hμ0_E3 : (∑ s : S1 × S2 × S3, if E3 s then μ.μ0 s else 0) ≤ ε3 * p3 := by
    have hL : (∑ s : S1 × S2 × S3, if E3 s then μ.μ0 s else 0) =
        ∑ s3 : S3, if e3 s3 then m0_3 s3 else 0 := by
      simp only [E3, m0_3, Fintype.sum_prod_type]
      calc ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, (if e3 s3 then μ.μ0 (s1, s2, s3) else 0)
          = ∑ s1 : S1, ∑ s3 : S3, ∑ s2 : S2, (if e3 s3 then μ.μ0 (s1, s2, s3) else 0) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s3 : S3, ∑ s1 : S1, ∑ s2 : S2, (if e3 s3 then μ.μ0 (s1, s2, s3) else 0) :=
            sum_comm
        _ = ∑ s3 : S3, if e3 s3 then ∑ s1 : S1, ∑ s2 : S2, μ.μ0 (s1, s2, s3) else 0 := by
            refine sum_congr rfl fun s3 _ => ?_
            by_cases h : e3 s3 <;> simp [h]
    have hR : p3 = ∑ s3 : S3, if e3 s3 then m1_3 s3 else 0 := by
      simp only [p3, E3, m1_3, Fintype.sum_prod_type]
      calc ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, (if e3 s3 then μ.μ1 (s1, s2, s3) else 0)
          = ∑ s1 : S1, ∑ s3 : S3, ∑ s2 : S2, (if e3 s3 then μ.μ1 (s1, s2, s3) else 0) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s3 : S3, ∑ s1 : S1, ∑ s2 : S2, (if e3 s3 then μ.μ1 (s1, s2, s3) else 0) :=
            sum_comm
        _ = ∑ s3 : S3, if e3 s3 then ∑ s1 : S1, ∑ s2 : S2, μ.μ1 (s1, s2, s3) else 0 := by
            refine sum_congr rfl fun s3 _ => ?_
            by_cases h : e3 s3 <;> simp [h]
    rw [hL, hR, mul_sum]
    refine sum_le_sum fun s3 _ => ?_
    by_cases h : e3 s3
    · simp only [h, ite_true]; exact h
    · simp [h]
  -- Pointwise bound on center 1's base term under μ0:
  -- br 1 (μ0 s) (μ1 s) * μ0 s ≤ (if E2 s then μ0 s else 0) + (if E3 s then μ0 s else 0) + (if ¬(E2 s ∨ E3 s) then μ1 s else 0)
  have hbase1_0 : ∑ s : S1 × S2 × S3, μ.μ0 s * br 1 (μ.μ0 s) (μ.μ1 s) ≤
      ε3 * (p2 + p3) + (1 - (p2 + p3 - p23)) := by
    have hpt : ∀ s : S1 × S2 × S3, μ.μ0 s * br 1 (μ.μ0 s) (μ.μ1 s) ≤
        (if E2 s then μ.μ0 s else 0) + (if E3 s then μ.μ0 s else 0) +
        (if ¬(E2 s ∨ E3 s) then μ.μ1 s else 0) := by
      intro s
      have h0 := μ.μ0_nonneg s
      have h1 := μ.μ1_nonneg s
      by_cases h2 : E2 s
      · have : μ.μ0 s * br 1 (μ.μ0 s) (μ.μ1 s) ≤ μ.μ0 s := by
          have := br_le_one 1 (μ.μ0 s) (μ.μ1 s); nlinarith
        have h3nonneg : 0 ≤ (if E3 s then μ.μ0 s else 0) := by split_ifs <;> linarith
        simp only [h2, ite_true, true_or, not_true_eq_false, ite_false, add_zero]
        linarith
      · by_cases h3 : E3 s
        · have : μ.μ0 s * br 1 (μ.μ0 s) (μ.μ1 s) ≤ μ.μ0 s := by
            have := br_le_one 1 (μ.μ0 s) (μ.μ1 s); nlinarith
          simp only [h2, h3, ite_true, ite_false, or_true, not_true_eq_false, zero_add, add_zero]
          linarith
        · simp only [h2, h3, ite_false, or_self, not_false_eq_true, ite_true, zero_add]
          have := br_mul_le_self (μ.μ0 s) h1 (by norm_num : (0 : ℝ) ≤ 1)
          linarith
    have hcomp : (∑ s : S1 × S2 × S3, if ¬(E2 s ∨ E3 s) then μ.μ1 s else 0) =
        1 - (p2 + p3 - p23) := by
      have hid : ∀ s : S1 × S2 × S3,
          (if ¬(E2 s ∨ E3 s) then μ.μ1 s else 0) +
          (if E2 s then μ.μ1 s else 0) +
          (if E3 s then μ.μ1 s else 0) -
          (if (E2 s ∧ E3 s) then μ.μ1 s else 0) = μ.μ1 s := by
        intro s
        by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> simp [h2, h3]
      have hsum : (∑ s : S1 × S2 × S3, if ¬(E2 s ∨ E3 s) then μ.μ1 s else 0) + p2 + p3 - p23 =
          ∑ s, μ.μ1 s := by
        calc _ = ∑ s : S1 × S2 × S3,
              ((if ¬(E2 s ∨ E3 s) then μ.μ1 s else 0) +
               (if E2 s then μ.μ1 s else 0) +
               (if E3 s then μ.μ1 s else 0) -
               (if (E2 s ∧ E3 s) then μ.μ1 s else 0)) := by
              simp only [p2, p3, p23, sum_add_distrib, sum_sub_distrib]
          _ = ∑ s, μ.μ1 s := sum_congr rfl fun s _ => hid s
      rw [μ.μ1_sum] at hsum
      linarith
    calc ∑ s, μ.μ0 s * br 1 (μ.μ0 s) (μ.μ1 s)
        ≤ ∑ s, ((if E2 s then μ.μ0 s else 0) + (if E3 s then μ.μ0 s else 0) +
            (if ¬(E2 s ∨ E3 s) then μ.μ1 s else 0)) := sum_le_sum fun s _ => hpt s
      _ = (∑ s, if E2 s then μ.μ0 s else 0) + (∑ s, if E3 s then μ.μ0 s else 0) +
          (∑ s, if ¬(E2 s ∨ E3 s) then μ.μ1 s else 0) := by
          simp only [sum_add_distrib]
      _ ≤ ε3 * p2 + ε3 * p3 + (1 - (p2 + p3 - p23)) := by linarith
      _ = ε3 * (p2 + p3) + (1 - (p2 + p3 - p23)) := by ring
  -- Pointwise upper bound on util2Star3 under μ0
  have hω0 : ∑ s : S1 × S2 × S3, μ.μ0 s *
      ((1 / 3) * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
      )) ≤ (1 / 3) * (2 + (ε3 * (p2 + p3) + (1 - (p2 + p3 - p23))) +
          c3 * ((3 / 2) * ε3 * (p2 + p3))) := by
    have hpt : ∀ s : S1 × S2 × S3,
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
        ≤ br 1 (μ.μ0 s) (μ.μ1 s) + 2 +
          c3 * ((3 / 2) * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0))) := by
      intro s
      have h1 := V3_le_base_and_23
        (br_le_one 1 (μ.μ0 s) (μ.μ1 s))
        (br_nonneg ε3 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε3 (m0_3 s.2.2) (m1_3 s.2.2))
      have h2 := V3_le_base_and_23
        (br_le_one 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
        (br_nonneg ε3 (μ.μ0 s) (μ.μ1 s)) (br_nonneg ε3 (m0_3 s.2.2) (m1_3 s.2.2))
      have h3 := V3_le_base_and_23
        (br_le_one 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
        (br_nonneg ε3 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε3 (μ.μ0 s) (μ.μ1 s))
      have hb2 : br ε3 (m0_2 s.2.1) (m1_2 s.2.1) = if E2 s then 1 else 0 := rfl
      have hb3 : br ε3 (m0_3 s.2.2) (m1_3 s.2.2) = if E3 s then 1 else 0 := rfl
      have hprod1 : br ε3 (m0_2 s.2.1) (m1_2 s.2.1) * br ε3 (m0_3 s.2.2) (m1_3 s.2.2) ≤
          (1 / 2) * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0)) := by
        rw [hb2, hb3]; by_cases hx : E2 s <;> by_cases hy : E3 s <;> simp [hx, hy] <;> norm_num
      have hprod2 : br ε3 (μ.μ0 s) (μ.μ1 s) * br ε3 (m0_3 s.2.2) (m1_3 s.2.2) ≤
          if E3 s then 1 else 0 := by
        rw [hb3]; have := br_le_one ε3 (μ.μ0 s) (μ.μ1 s)
        by_cases hy : E3 s <;> simp [hy] <;> linarith
      have hprod3 : br ε3 (m0_2 s.2.1) (m1_2 s.2.1) * br ε3 (μ.μ0 s) (μ.μ1 s) ≤
          if E2 s then 1 else 0 := by
        rw [hb2]; have := br_le_one ε3 (μ.μ0 s) (μ.μ1 s)
        by_cases hx : E2 s <;> simp [hx] <;> linarith
      have ha1b := br_le_one 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3))
      unfold c3 at h1 h2 h3 ⊢
      linarith
    have hsum_le : ∑ s : S1 × S2 × S3, μ.μ0 s *
        (V3 (br 1 (μ.μ0 s) (μ.μ1 s))
            (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
            (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
         V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
            (br ε3 (μ.μ0 s) (μ.μ1 s))
            (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
         V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
            (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
            (br ε3 (μ.μ0 s) (μ.μ1 s)))
        ≤ ∑ s, μ.μ0 s * (br 1 (μ.μ0 s) (μ.μ1 s) + 2 +
            c3 * ((3 / 2) * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0)))) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (μ.μ0_nonneg s)
    have hrewrite :
        ∑ s : S1 × S2 × S3, μ.μ0 s * (br 1 (μ.μ0 s) (μ.μ1 s) + 2 +
            c3 * ((3 / 2) * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0))))
        = (∑ s, μ.μ0 s * br 1 (μ.μ0 s) (μ.μ1 s)) + 2 * (∑ s, μ.μ0 s) +
          c3 * ((3 / 2) * ((∑ s, if E2 s then μ.μ0 s else 0) +
                           (∑ s, if E3 s then μ.μ0 s else 0))) := by
      have hterm2 : ∑ s : S1 × S2 × S3, μ.μ0 s * 2 = 2 * ∑ s, μ.μ0 s := by
        rw [← sum_mul]; ring
      have htermE2 : ∑ s : S1 × S2 × S3, μ.μ0 s * (c3 * ((3 / 2) * if E2 s then (1 : ℝ) else 0)) =
          c3 * (3 / 2) * ∑ s, if E2 s then μ.μ0 s else 0 := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => by by_cases h : E2 s <;> simp [h] <;> ring
      have htermE3 : ∑ s : S1 × S2 × S3, μ.μ0 s * (c3 * ((3 / 2) * if E3 s then (1 : ℝ) else 0)) =
          c3 * (3 / 2) * ∑ s, if E3 s then μ.μ0 s else 0 := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => by by_cases h : E3 s <;> simp [h] <;> ring
      calc ∑ s : S1 × S2 × S3, μ.μ0 s * (br 1 (μ.μ0 s) (μ.μ1 s) + 2 +
              c3 * ((3 / 2) * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0))))
          = (∑ s, μ.μ0 s * br 1 (μ.μ0 s) (μ.μ1 s)) +
            (∑ s, μ.μ0 s * 2) +
            (∑ s, μ.μ0 s * (c3 * ((3 / 2) * if E2 s then (1 : ℝ) else 0))) +
            (∑ s, μ.μ0 s * (c3 * ((3 / 2) * if E3 s then (1 : ℝ) else 0))) := by
            simp only [mul_add, sum_add_distrib]; ring
        _ = _ := by rw [hterm2, htermE2, htermE3]; ring
    have hscale : ∑ s : S1 × S2 × S3, μ.μ0 s * ((1 / 3) * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))))
        = (1 / 3) * ∑ s, μ.μ0 s * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => by ring
    rw [hscale]
    have hc3pos : (0 : ℝ) ≤ c3 := by unfold c3; norm_num
    rw [hrewrite, μ.μ0_sum] at hsum_le
    nlinarith
  -- Pointwise upper bound on util2Star3 under μ1
  have hω1 : ∑ s : S1 × S2 × S3, μ.μ1 s *
      ((1 / 3) * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
      )) ≤ (1 / 3) * (3 + c3 * (p23 + p3 + p2)) := by
    have hpt : ∀ s : S1 × S2 × S3,
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
        ≤ 3 + c3 * ((if (E2 s ∧ E3 s) then 1 else 0) +
                    (if E3 s then 1 else 0) + (if E2 s then 1 else 0)) := by
      intro s
      have h1 := V3_le_base_and_23
        (br_le_one 1 (μ.μ0 s) (μ.μ1 s))
        (br_nonneg ε3 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε3 (m0_3 s.2.2) (m1_3 s.2.2))
      have h2 := V3_le_base_and_23
        (br_le_one 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
        (br_nonneg ε3 (μ.μ0 s) (μ.μ1 s)) (br_nonneg ε3 (m0_3 s.2.2) (m1_3 s.2.2))
      have h3 := V3_le_base_and_23
        (br_le_one 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
        (br_nonneg ε3 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε3 (μ.μ0 s) (μ.μ1 s))
      have hb2 : br ε3 (m0_2 s.2.1) (m1_2 s.2.1) = if E2 s then 1 else 0 := rfl
      have hb3 : br ε3 (m0_3 s.2.2) (m1_3 s.2.2) = if E3 s then 1 else 0 := rfl
      have hprod1 : br ε3 (m0_2 s.2.1) (m1_2 s.2.1) * br ε3 (m0_3 s.2.2) (m1_3 s.2.2) =
          if (E2 s ∧ E3 s) then 1 else 0 := by
        rw [hb2, hb3]; by_cases hx : E2 s <;> by_cases hy : E3 s <;> simp [hx, hy]
      have hprod2 : br ε3 (μ.μ0 s) (μ.μ1 s) * br ε3 (m0_3 s.2.2) (m1_3 s.2.2) ≤
          if E3 s then 1 else 0 := by
        rw [hb3]; have := br_le_one ε3 (μ.μ0 s) (μ.μ1 s)
        by_cases hy : E3 s <;> simp [hy] <;> linarith
      have hprod3 : br ε3 (m0_2 s.2.1) (m1_2 s.2.1) * br ε3 (μ.μ0 s) (μ.μ1 s) ≤
          if E2 s then 1 else 0 := by
        rw [hb2]; have := br_le_one ε3 (μ.μ0 s) (μ.μ1 s)
        by_cases hx : E2 s <;> simp [hx] <;> linarith
      have ha1a := br_le_one 1 (μ.μ0 s) (μ.μ1 s)
      have ha1b := br_le_one 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3))
      unfold c3 at h1 h2 h3 ⊢
      linarith
    have hscale : ∑ s : S1 × S2 × S3, μ.μ1 s * ((1 / 3) * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))))
        = (1 / 3) * ∑ s, μ.μ1 s * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s))) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => by ring
    rw [hscale]
    have hsum_le := sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left (hpt s) (μ.μ1_nonneg s)
    have hrewrite :
        ∑ s : S1 × S2 × S3, μ.μ1 s * (3 + c3 * ((if (E2 s ∧ E3 s) then 1 else 0) +
            (if E3 s then 1 else 0) + (if E2 s then 1 else 0)))
        = 3 * (∑ s, μ.μ1 s) + c3 * (p23 + p3 + p2) := by
      have h1 : ∑ s : S1 × S2 × S3, μ.μ1 s * (3 : ℝ) = 3 * ∑ s, μ.μ1 s := by rw [← sum_mul]; ring
      have h2 := sum_ite_mul_const (fun s => E2 s ∧ E3 s) μ.μ1 c3
      have h3 := sum_ite_mul_const E3 μ.μ1 c3
      have h4 := sum_ite_mul_const E2 μ.μ1 c3
      calc ∑ s : S1 × S2 × S3, μ.μ1 s * (3 + c3 * ((if (E2 s ∧ E3 s) then 1 else 0) +
              (if E3 s then 1 else 0) + (if E2 s then 1 else 0)))
          = (∑ s, μ.μ1 s * (3 : ℝ)) +
            (∑ s, μ.μ1 s * (c3 * if (E2 s ∧ E3 s) then (1 : ℝ) else 0)) +
            (∑ s, μ.μ1 s * (c3 * if E3 s then (1 : ℝ) else 0)) +
            (∑ s, μ.μ1 s * (c3 * if E2 s then (1 : ℝ) else 0)) := by
            simp only [mul_add, sum_add_distrib]; ring
        _ = 3 * (∑ s, μ.μ1 s) + c3 * (p23 + p3 + p2) := by
            rw [h1, h2, h3, h4]; simp only [p23, p3, p2]; ring
    rw [hrewrite, μ.μ1_sum] at hsum_le
    unfold c3 at hsum_le ⊢
    linarith
  -- Combine ω₀ and ω₁ bounds with ε3 = 1/20, c3 = 1/4
  unfold util2Star3
  have hsum : (1 / 2) * ∑ s, μ.μ0 s * ((1 / 3) * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s)))) +
      (1 / 2) * ∑ s, μ.μ1 s * ((1 / 3) * (
        V3 (br 1 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (μ.μ0 s) (μ.μ1 s))
           (br ε3 (m0_3 s.2.2) (m1_3 s.2.2)) +
        V3 (br 1 (∑ s2, ∑ s3, μ.μ0 (s.1, s2, s3)) (∑ s2, ∑ s3, μ.μ1 (s.1, s2, s3)))
           (br ε3 (m0_2 s.2.1) (m1_2 s.2.1))
           (br ε3 (μ.μ0 s) (μ.μ1 s)))) ≤
      1 + ((c3 + (3 / 2) * c3 * ε3 - (1 - ε3)) * (p2 + p3) + (c3 + 1) * p23) / 6 := by
    linarith
  have hneg : (c3 + (3 / 2) * c3 * ε3 - (1 - ε3)) * (p2 + p3) + (c3 + 1) * p23 ≤ 0 := by
    unfold c3 ε3
    linarith
  linarith

/-- Main theorem (Part 1, `n = 3, k = 2`): `OPT_expected(2-clique) ≥ 25/24 > 1 ≥ OPT_expected(2-star)`
over all finite product signal spaces. -/
theorem clique_not_harder_than_star_n3 :
    util2Clique3 witness3 = 25 / 24 ∧
    (∀ (S1 S2 S3 : Type) [Fintype S1] [Fintype S2] [Fintype S3]
       [DecidableEq S1] [DecidableEq S2] [DecidableEq S3]
       (μ : Scheme (S1 × S2 × S3)), util2Star3 μ ≤ 1) ∧
    (1 : ℝ) < 25 / 24 :=
  ⟨witness3_2clique_eq, fun _ _ _ _ _ _ _ _ _ μ => two_star_upper_bound_n3 μ, by norm_num⟩

end N3

/-! ## Part 2: `n = 4`, equal max in-degree `k = 2` (`3-clique` vs `2-star`) -/

section N4

/-- Persuasion levels for `n = 4`: `θ₁ = 1`, `θ₂ = θ₃ = θ₄ = 1/20`. -/
def ε4 : ℝ := 1 / 20
/-- Bonus utility for unanimity in `n = 4`. -/
def c4 : ℝ := 1 / 5

/-- Sender utility `V(a₁, a₂, a₃, a₄) = a₁ + (1/5)·a₁·a₂·a₃·a₄` for `aᵢ ∈ {0, 1}`. -/
def V4 (a1 a2 a3 a4 : ℝ) : ℝ := a1 + c4 * (a1 * a2 * a3 * a4)

lemma V4_le_base_and_234 {a1 a2 a3 a4 : ℝ}
    (ha1' : a1 ≤ 1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) :
    V4 a1 a2 a3 a4 ≤ a1 + c4 * (a2 * a3 * a4) := by
  unfold V4 c4
  have hprod : 0 ≤ a2 * a3 * a4 := mul_nonneg (mul_nonneg ha2 ha3) ha4
  have : a1 * (a2 * a3 * a4) ≤ 1 * (a2 * a3 * a4) := mul_le_mul_of_nonneg_right ha1' hprod
  linarith

/-- Explicit two-signal scheme on `Bool^4`:
`s₁ = true` always; under `ω₁`, `(s₂, s₃, s₄)` is uniform over even-parity triples;
under `ω₀`, `(s₂, s₃, s₄)` is uniform over odd-parity triples. -/
def witness4 : Scheme (Bool × Bool × Bool × Bool) where
  μ0 s := match s with
    | (true, true, true, false) => 1 / 4
    | (true, true, false, true) => 1 / 4
    | (true, false, true, true) => 1 / 4
    | (true, false, false, false) => 1 / 4
    | _ => 0
  μ1 s := match s with
    | (true, true, true, true) => 1 / 4
    | (true, true, false, false) => 1 / 4
    | (true, false, true, false) => 1 / 4
    | (true, false, false, true) => 1 / 4
    | _ => 0
  μ0_nonneg s := by
    rcases s with ⟨b1, b2, b3, b4⟩
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> norm_num
  μ1_nonneg s := by
    rcases s with ⟨b1, b2, b3, b4⟩
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> norm_num
  μ0_sum := by simp [Fintype.sum_prod_type]; norm_num
  μ1_sum := by simp [Fintype.sum_prod_type]; norm_num

/-- Expected downstream utility on `n = 4` under `3-clique` (max in-degree `2`). -/
def util3Clique4 {S1 S2 S3 S4 : Type*} [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [DecidableEq S1] [DecidableEq S2] [DecidableEq S3] [DecidableEq S4]
    (μ : Scheme (S1 × S2 × S3 × S4)) : ℝ :=
  let m0_1 s1 := ∑ s2 : S2, ∑ s3 : S3, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_1 s1 := ∑ s2 : S2, ∑ s3 : S3, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_2 s2 := ∑ s1 : S1, ∑ s3 : S3, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_2 s2 := ∑ s1 : S1, ∑ s3 : S3, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_3 s3 := ∑ s1 : S1, ∑ s2 : S2, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_3 s3 := ∑ s1 : S1, ∑ s2 : S2, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_4 s4 := ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, μ.μ0 (s1, s2, s3, s4)
  let m1_4 s4 := ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, μ.μ1 (s1, s2, s3, s4)
  let m0_123 s1 s2 s3 := ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_123 s1 s2 s3 := ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_124 s1 s2 s4 := ∑ s3 : S3, μ.μ0 (s1, s2, s3, s4)
  let m1_124 s1 s2 s4 := ∑ s3 : S3, μ.μ1 (s1, s2, s3, s4)
  let m0_134 s1 s3 s4 := ∑ s2 : S2, μ.μ0 (s1, s2, s3, s4)
  let m1_134 s1 s3 s4 := ∑ s2 : S2, μ.μ1 (s1, s2, s3, s4)
  let m0_234 s2 s3 s4 := ∑ s1 : S1, μ.μ0 (s1, s2, s3, s4)
  let m1_234 s2 s3 s4 := ∑ s1 : S1, μ.μ1 (s1, s2, s3, s4)
  let u (s : S1 × S2 × S3 × S4) : ℝ :=
    (1 / 4) * (
      V4 (br 1 (m0_123 s.1 s.2.1 s.2.2.1) (m1_123 s.1 s.2.1 s.2.2.1))
         (br ε4 (m0_123 s.1 s.2.1 s.2.2.1) (m1_123 s.1 s.2.1 s.2.2.1))
         (br ε4 (m0_123 s.1 s.2.1 s.2.2.1) (m1_123 s.1 s.2.1 s.2.2.1))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (m0_124 s.1 s.2.1 s.2.2.2) (m1_124 s.1 s.2.1 s.2.2.2))
         (br ε4 (m0_124 s.1 s.2.1 s.2.2.2) (m1_124 s.1 s.2.1 s.2.2.2))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (m0_124 s.1 s.2.1 s.2.2.2) (m1_124 s.1 s.2.1 s.2.2.2)) +
      V4 (br 1 (m0_134 s.1 s.2.2.1 s.2.2.2) (m1_134 s.1 s.2.2.1 s.2.2.2))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (m0_134 s.1 s.2.2.1 s.2.2.2) (m1_134 s.1 s.2.2.1 s.2.2.2))
         (br ε4 (m0_134 s.1 s.2.2.1 s.2.2.2) (m1_134 s.1 s.2.2.1 s.2.2.2)) +
      V4 (br 1 (m0_1 s.1) (m1_1 s.1))
         (br ε4 (m0_234 s.2.1 s.2.2.1 s.2.2.2) (m1_234 s.2.1 s.2.2.1 s.2.2.2))
         (br ε4 (m0_234 s.2.1 s.2.2.1 s.2.2.2) (m1_234 s.2.1 s.2.2.1 s.2.2.2))
         (br ε4 (m0_234 s.2.1 s.2.2.1 s.2.2.2) (m1_234 s.2.1 s.2.2.1 s.2.2.2))
    )
  (1 / 2) * ∑ s, μ.μ0 s * u s + (1 / 2) * ∑ s, μ.μ1 s * u s

/-- Expected downstream utility on `n = 4` under `2-star` (max in-degree `2`,
uniform over the 12 choices of center `i` and 2-element leaf set `{j, l} ⊆ N \ {i}`). -/
def util2Star4 {S1 S2 S3 S4 : Type*} [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [DecidableEq S1] [DecidableEq S2] [DecidableEq S3] [DecidableEq S4]
    (μ : Scheme (S1 × S2 × S3 × S4)) : ℝ :=
  let m0_1 s1 := ∑ s2 : S2, ∑ s3 : S3, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_1 s1 := ∑ s2 : S2, ∑ s3 : S3, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_2 s2 := ∑ s1 : S1, ∑ s3 : S3, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_2 s2 := ∑ s1 : S1, ∑ s3 : S3, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_3 s3 := ∑ s1 : S1, ∑ s2 : S2, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_3 s3 := ∑ s1 : S1, ∑ s2 : S2, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_4 s4 := ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, μ.μ0 (s1, s2, s3, s4)
  let m1_4 s4 := ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, μ.μ1 (s1, s2, s3, s4)
  let m0_123 s1 s2 s3 := ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_123 s1 s2 s3 := ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_124 s1 s2 s4 := ∑ s3 : S3, μ.μ0 (s1, s2, s3, s4)
  let m1_124 s1 s2 s4 := ∑ s3 : S3, μ.μ1 (s1, s2, s3, s4)
  let m0_134 s1 s3 s4 := ∑ s2 : S2, μ.μ0 (s1, s2, s3, s4)
  let m1_134 s1 s3 s4 := ∑ s2 : S2, μ.μ1 (s1, s2, s3, s4)
  let m0_234 s2 s3 s4 := ∑ s1 : S1, μ.μ0 (s1, s2, s3, s4)
  let m1_234 s2 s3 s4 := ∑ s1 : S1, μ.μ1 (s1, s2, s3, s4)
  let u (s : S1 × S2 × S3 × S4) : ℝ :=
    (1 / 12) * (
      -- Center 1 (3 choices of 2 leaves)
      V4 (br 1 (m0_123 s.1 s.2.1 s.2.2.1) (m1_123 s.1 s.2.1 s.2.2.1))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (m0_124 s.1 s.2.1 s.2.2.2) (m1_124 s.1 s.2.1 s.2.2.2))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (m0_134 s.1 s.2.2.1 s.2.2.2) (m1_134 s.1 s.2.2.1 s.2.2.2))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      -- Center 2 (3 choices of 2 leaves)
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_123 s.1 s.2.1 s.2.2.1) (m1_123 s.1 s.2.1 s.2.2.1))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_124 s.1 s.2.1 s.2.2.2) (m1_124 s.1 s.2.1 s.2.2.2))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_234 s.2.1 s.2.2.1 s.2.2.2) (m1_234 s.2.1 s.2.2.1 s.2.2.2))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      -- Center 3 (3 choices of 2 leaves)
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (m0_123 s.1 s.2.1 s.2.2.1) (m1_123 s.1 s.2.1 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (m0_134 s.1 s.2.2.1 s.2.2.2) (m1_134 s.1 s.2.2.1 s.2.2.2)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (m0_234 s.2.1 s.2.2.1 s.2.2.2) (m1_234 s.2.1 s.2.2.1 s.2.2.2)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      -- Center 4 (3 choices of 2 leaves)
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_124 s.1 s.2.1 s.2.2.2) (m1_124 s.1 s.2.1 s.2.2.2)) +
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_134 s.1 s.2.2.1 s.2.2.2) (m1_134 s.1 s.2.2.1 s.2.2.2)) +
      V4 (br 1 (m0_1 s.1) (m1_1 s.1)) (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_234 s.2.1 s.2.2.1 s.2.2.2) (m1_234 s.2.1 s.2.2.1 s.2.2.2))
    )
  (1 / 2) * ∑ s, μ.μ0 s * u s + (1 / 2) * ∑ s, μ.μ1 s * u s

/-- Exact evaluation: `witness4` achieves `41/40` under `3-clique`. -/
theorem witness4_3clique_eq : util3Clique4 witness4 = 41 / 40 := by
  unfold util3Clique4 witness4 V4 br ε4 c4
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

/-- Generic fiber-union bound used for Center 1 in `n = 4`:
for any 3-variable marginal `m0, m1` and single-variable events `E_j, E_l`,
`∑ s, μ0 s * br 1 (m0 s) (m1 s) ≤ μ0(E_j) + μ0(E_l) + (1 - p_j - p_l + p_{jl})`. -/
private lemma fiber_bound_3 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f0 f1 : A × B × C → D → ℝ)
    (hf0 : ∀ x d, 0 ≤ f0 x d) (hf1 : ∀ x d, 0 ≤ f1 x d)
    (hf1_sum : ∑ x : A × B × C, ∑ d : D, f1 x d = 1)
    (p q : A × B × C → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ x : A × B × C, ∑ d : D, f0 x d * br 1 (∑ d', f0 x d') (∑ d', f1 x d')) ≤
      (∑ x, if p x then ∑ d, f0 x d else 0) +
      (∑ x, if q x then ∑ d, f0 x d else 0) +
      (1 - ((∑ x, if p x then ∑ d, f1 x d else 0) +
            (∑ x, if q x then ∑ d, f1 x d else 0) -
            (∑ x, if (p x ∧ q x) then ∑ d, f1 x d else 0))) := by
  have hpt : ∀ x : A × B × C,
      (∑ d, f0 x d) * br 1 (∑ d', f0 x d') (∑ d', f1 x d') ≤
      (if p x then ∑ d, f0 x d else 0) +
      (if q x then ∑ d, f0 x d else 0) +
      (if ¬(p x ∨ q x) then ∑ d, f1 x d else 0) := by
    intro x
    have h0 : 0 ≤ ∑ d, f0 x d := sum_nonneg fun d _ => hf0 x d
    have h1 : 0 ≤ ∑ d, f1 x d := sum_nonneg fun d _ => hf1 x d
    by_cases hp : p x
    · have := br_le_one 1 (∑ d', f0 x d') (∑ d', f1 x d')
      have hqnn : 0 ≤ (if q x then ∑ d, f0 x d else 0) := by split_ifs <;> linarith
      simp only [hp, ite_true, true_or, not_true_eq_false, ite_false, add_zero]; nlinarith
    · by_cases hq : q x
      · have := br_le_one 1 (∑ d', f0 x d') (∑ d', f1 x d')
        simp only [hp, hq, ite_true, ite_false, or_true, not_true_eq_false, zero_add, add_zero]; nlinarith
      · simp only [hp, hq, ite_false, or_self, not_false_eq_true, ite_true, zero_add]
        have := br_mul_le_self (∑ d, f0 x d) h1 (by norm_num : (0 : ℝ) ≤ 1)
        linarith
  have hcomp : (∑ x, if ¬(p x ∨ q x) then ∑ d, f1 x d else 0) =
      1 - ((∑ x, if p x then ∑ d, f1 x d else 0) +
           (∑ x, if q x then ∑ d, f1 x d else 0) -
           (∑ x, if (p x ∧ q x) then ∑ d, f1 x d else 0)) := by
    have hid : ∀ x : A × B × C,
        (if ¬(p x ∨ q x) then ∑ d, f1 x d else 0) +
        (if p x then ∑ d, f1 x d else 0) +
        (if q x then ∑ d, f1 x d else 0) -
        (if (p x ∧ q x) then ∑ d, f1 x d else 0) = ∑ d, f1 x d := by
      intro x; by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]
    have hsum :
        (∑ x, if ¬(p x ∨ q x) then ∑ d, f1 x d else 0) +
        (∑ x, if p x then ∑ d, f1 x d else 0) +
        (∑ x, if q x then ∑ d, f1 x d else 0) -
        (∑ x, if (p x ∧ q x) then ∑ d, f1 x d else 0) = ∑ x, ∑ d, f1 x d := by
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => hid x
    rw [hf1_sum] at hsum; linarith
  calc ∑ x, ∑ d, f0 x d * br 1 (∑ d', f0 x d') (∑ d', f1 x d')
      = ∑ x, (∑ d, f0 x d) * br 1 (∑ d', f0 x d') (∑ d', f1 x d') :=
        sum_congr rfl fun x _ => (sum_mul ..).symm
    _ ≤ ∑ x, ((if p x then ∑ d, f0 x d else 0) +
              (if q x then ∑ d, f0 x d else 0) +
              (if ¬(p x ∨ q x) then ∑ d, f1 x d else 0)) := sum_le_sum fun x _ => hpt x
    _ = _ := by simp only [sum_add_distrib]; linarith

/-- For EVERY finite product signal space `S₁ × S₂ × S₃ × S₄` and EVERY valid signaling scheme,
the expected downstream utility under `2-star` (max in-degree `2`) is at most `1`. -/
theorem two_star_upper_bound_n4 {S1 S2 S3 S4 : Type*}
    [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
    [DecidableEq S1] [DecidableEq S2] [DecidableEq S3] [DecidableEq S4]
    (μ : Scheme (S1 × S2 × S3 × S4)) :
    util2Star4 μ ≤ 1 := by
  classical
  let m0_2 (s2 : S2) : ℝ := ∑ s1 : S1, ∑ s3 : S3, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_2 (s2 : S2) : ℝ := ∑ s1 : S1, ∑ s3 : S3, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_3 (s3 : S3) : ℝ := ∑ s1 : S1, ∑ s2 : S2, ∑ s4 : S4, μ.μ0 (s1, s2, s3, s4)
  let m1_3 (s3 : S3) : ℝ := ∑ s1 : S1, ∑ s2 : S2, ∑ s4 : S4, μ.μ1 (s1, s2, s3, s4)
  let m0_4 (s4 : S4) : ℝ := ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, μ.μ0 (s1, s2, s3, s4)
  let m1_4 (s4 : S4) : ℝ := ∑ s1 : S1, ∑ s2 : S2, ∑ s3 : S3, μ.μ1 (s1, s2, s3, s4)
  let e2 (s2 : S2) : Prop := m0_2 s2 ≤ ε4 * m1_2 s2
  let e3 (s3 : S3) : Prop := m0_3 s3 ≤ ε4 * m1_3 s3
  let e4 (s4 : S4) : Prop := m0_4 s4 ≤ ε4 * m1_4 s4
  let E2 (s : S1 × S2 × S3 × S4) : Prop := e2 s.2.1
  let E3 (s : S1 × S2 × S3 × S4) : Prop := e3 s.2.2.1
  let E4 (s : S1 × S2 × S3 × S4) : Prop := e4 s.2.2.2
  let p2 : ℝ := ∑ s, if E2 s then μ.μ1 s else 0
  let p3 : ℝ := ∑ s, if E3 s then μ.μ1 s else 0
  let p4 : ℝ := ∑ s, if E4 s then μ.μ1 s else 0
  let p23 : ℝ := ∑ s, if (E2 s ∧ E3 s) then μ.μ1 s else 0
  let p24 : ℝ := ∑ s, if (E2 s ∧ E4 s) then μ.μ1 s else 0
  let p34 : ℝ := ∑ s, if (E3 s ∧ E4 s) then μ.μ1 s else 0
  let p234 : ℝ := ∑ s, if (E2 s ∧ E3 s ∧ E4 s) then μ.μ1 s else 0
  -- Elementary inclusion bounds on p's
  have hp234_23 : p234 ≤ p23 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> by_cases h4 : E4 s <;> simp [h2, h3, h4, μ.μ1_nonneg s]
  have hp234_24 : p234 ≤ p24 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> by_cases h4 : E4 s <;> simp [h2, h3, h4, μ.μ1_nonneg s]
  have hp234_34 : p234 ≤ p34 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> by_cases h4 : E4 s <;> simp [h2, h3, h4, μ.μ1_nonneg s]
  have hp23_2 : p23 ≤ p2 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> simp [h2, h3, μ.μ1_nonneg s]
  have hp23_3 : p23 ≤ p3 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h3 : E3 s <;> simp [h2, h3, μ.μ1_nonneg s]
  have hp24_2 : p24 ≤ p2 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h4 : E4 s <;> simp [h2, h4, μ.μ1_nonneg s]
  have hp24_4 : p24 ≤ p4 := sum_le_sum fun s _ => by
    by_cases h2 : E2 s <;> by_cases h4 : E4 s <;> simp [h2, h4, μ.μ1_nonneg s]
  have hp34_3 : p34 ≤ p3 := sum_le_sum fun s _ => by
    by_cases h3 : E3 s <;> by_cases h4 : E4 s <;> simp [h3, h4, μ.μ1_nonneg s]
  have hp34_4 : p34 ≤ p4 := sum_le_sum fun s _ => by
    by_cases h3 : E3 s <;> by_cases h4 : E4 s <;> simp [h3, h4, μ.μ1_nonneg s]
  have hp23_nn : 0 ≤ p23 := sum_nonneg fun s _ => by split_ifs <;> [exact μ.μ1_nonneg s; norm_num]
  have hp24_nn : 0 ≤ p24 := sum_nonneg fun s _ => by split_ifs <;> [exact μ.μ1_nonneg s; norm_num]
  have hp34_nn : 0 ≤ p34 := sum_nonneg fun s _ => by split_ifs <;> [exact μ.μ1_nonneg s; norm_num]
  -- Marginal μ0(E_i) ≤ ε4 * p_i
  have hμ0_E2 : (∑ s, if E2 s then μ.μ0 s else 0) ≤ ε4 * p2 := by
    have hL : (∑ s, if E2 s then μ.μ0 s else 0) = ∑ s2 : S2, if e2 s2 then m0_2 s2 else 0 := by
      simp only [E2, m0_2, Fintype.sum_prod_type]
      rw [sum_comm]; refine sum_congr rfl fun s2 _ => ?_; by_cases h : e2 s2 <;> simp [h]
    have hR : p2 = ∑ s2 : S2, if e2 s2 then m1_2 s2 else 0 := by
      simp only [p2, E2, m1_2, Fintype.sum_prod_type]
      rw [sum_comm]; refine sum_congr rfl fun s2 _ => ?_; by_cases h : e2 s2 <;> simp [h]
    rw [hL, hR, mul_sum]; refine sum_le_sum fun s2 _ => ?_
    by_cases h : e2 s2
    · simp only [h, ite_true]; exact h
    · simp [h]
  have hμ0_E3 : (∑ s, if E3 s then μ.μ0 s else 0) ≤ ε4 * p3 := by
    have hL : (∑ s, if E3 s then μ.μ0 s else 0) = ∑ s3 : S3, if e3 s3 then m0_3 s3 else 0 := by
      simp only [E3, m0_3, Fintype.sum_prod_type]
      calc ∑ s1, ∑ s2, ∑ s3, ∑ s4, (if e3 s3 then μ.μ0 (s1, s2, s3, s4) else 0)
          = ∑ s1, ∑ s3, ∑ s2, ∑ s4, (if e3 s3 then μ.μ0 (s1, s2, s3, s4) else 0) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s3, ∑ s1, ∑ s2, ∑ s4, (if e3 s3 then μ.μ0 (s1, s2, s3, s4) else 0) := sum_comm
        _ = _ := by refine sum_congr rfl fun s3 _ => ?_; by_cases h : e3 s3 <;> simp [h]
    have hR : p3 = ∑ s3 : S3, if e3 s3 then m1_3 s3 else 0 := by
      simp only [p3, E3, m1_3, Fintype.sum_prod_type]
      calc ∑ s1, ∑ s2, ∑ s3, ∑ s4, (if e3 s3 then μ.μ1 (s1, s2, s3, s4) else 0)
          = ∑ s1, ∑ s3, ∑ s2, ∑ s4, (if e3 s3 then μ.μ1 (s1, s2, s3, s4) else 0) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s3, ∑ s1, ∑ s2, ∑ s4, (if e3 s3 then μ.μ1 (s1, s2, s3, s4) else 0) := sum_comm
        _ = _ := by refine sum_congr rfl fun s3 _ => ?_; by_cases h : e3 s3 <;> simp [h]
    rw [hL, hR, mul_sum]; refine sum_le_sum fun s3 _ => ?_
    by_cases h : e3 s3
    · simp only [h, ite_true]; exact h
    · simp [h]
  have hμ0_E4 : (∑ s, if E4 s then μ.μ0 s else 0) ≤ ε4 * p4 := by
    have hL : (∑ s, if E4 s then μ.μ0 s else 0) = ∑ s4 : S4, if e4 s4 then m0_4 s4 else 0 := by
      simp only [E4, m0_4, Fintype.sum_prod_type]
      calc ∑ s1, ∑ s2, ∑ s3, ∑ s4, (if e4 s4 then μ.μ0 (s1, s2, s3, s4) else 0)
          = ∑ s1, ∑ s2, ∑ s4, ∑ s3, (if e4 s4 then μ.μ0 (s1, s2, s3, s4) else 0) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s1, ∑ s4, ∑ s2, ∑ s3, (if e4 s4 then μ.μ0 (s1, s2, s3, s4) else 0) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s4, ∑ s1, ∑ s2, ∑ s3, (if e4 s4 then μ.μ0 (s1, s2, s3, s4) else 0) := sum_comm
        _ = _ := by refine sum_congr rfl fun s4 _ => ?_; by_cases h : e4 s4 <;> simp [h]
    have hR : p4 = ∑ s4 : S4, if e4 s4 then m1_4 s4 else 0 := by
      simp only [p4, E4, m1_4, Fintype.sum_prod_type]
      calc ∑ s1, ∑ s2, ∑ s3, ∑ s4, (if e4 s4 then μ.μ1 (s1, s2, s3, s4) else 0)
          = ∑ s1, ∑ s2, ∑ s4, ∑ s3, (if e4 s4 then μ.μ1 (s1, s2, s3, s4) else 0) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s1, ∑ s4, ∑ s2, ∑ s3, (if e4 s4 then μ.μ1 (s1, s2, s3, s4) else 0) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ s4, ∑ s1, ∑ s2, ∑ s3, (if e4 s4 then μ.μ1 (s1, s2, s3, s4) else 0) := sum_comm
        _ = _ := by refine sum_congr rfl fun s4 _ => ?_; by_cases h : e4 s4 <;> simp [h]
    rw [hL, hR, mul_sum]; refine sum_le_sum fun s4 _ => ?_
    by_cases h : e4 s4
    · simp only [h, ite_true]; exact h
    · simp [h]
  -- Base term bounds for Center 1's 3 leaf pairs: {2,3}, {2,4}, {3,4}
  have hb123 : (∑ s, μ.μ0 s * br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4))
                                   (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) ≤
      ε4 * (p2 + p3) + (1 - (p2 + p3 - p23)) := by
    have hfb := fiber_bound_3
      (fun (x : S1 × S2 × S3) (d : S4) => μ.μ0 (x.1, x.2.1, x.2.2, d))
      (fun (x : S1 × S2 × S3) (d : S4) => μ.μ1 (x.1, x.2.1, x.2.2, d))
      (fun _ _ => μ.μ0_nonneg _) (fun _ _ => μ.μ1_nonneg _)
      (by have := μ.μ1_sum; simp only [Fintype.sum_prod_type] at this ⊢; exact this)
      (fun x => e2 x.2.1) (fun x => e3 x.2.2)
    have hL : (∑ s, μ.μ0 s * br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4))
                                   (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) =
        ∑ x : S1 × S2 × S3, ∑ d : S4, μ.μ0 (x.1, x.2.1, x.2.2, d) *
          br 1 (∑ d', μ.μ0 (x.1, x.2.1, x.2.2, d')) (∑ d', μ.μ1 (x.1, x.2.1, x.2.2, d')) := by
      simp only [Fintype.sum_prod_type]
    have hE2_0 : (∑ x : S1 × S2 × S3, if e2 x.2.1 then ∑ d : S4, μ.μ0 (x.1, x.2.1, x.2.2, d) else 0) =
        ∑ s, if E2 s then μ.μ0 s else 0 := by
      simp only [E2, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_congr rfl fun s3 _ => ?_
      by_cases h : e2 s2 <;> simp [h]
    have hE3_0 : (∑ x : S1 × S2 × S3, if e3 x.2.2 then ∑ d : S4, μ.μ0 (x.1, x.2.1, x.2.2, d) else 0) =
        ∑ s, if E3 s then μ.μ0 s else 0 := by
      simp only [E3, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_congr rfl fun s3 _ => ?_
      by_cases h : e3 s3 <;> simp [h]
    have hE2_1 : (∑ x : S1 × S2 × S3, if e2 x.2.1 then ∑ d : S4, μ.μ1 (x.1, x.2.1, x.2.2, d) else 0) = p2 := by
      simp only [p2, E2, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_congr rfl fun s3 _ => ?_
      by_cases h : e2 s2 <;> simp [h]
    have hE3_1 : (∑ x : S1 × S2 × S3, if e3 x.2.2 then ∑ d : S4, μ.μ1 (x.1, x.2.1, x.2.2, d) else 0) = p3 := by
      simp only [p3, E3, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_congr rfl fun s3 _ => ?_
      by_cases h : e3 s3 <;> simp [h]
    have hE23_1 : (∑ x : S1 × S2 × S3, if (e2 x.2.1 ∧ e3 x.2.2) then ∑ d : S4, μ.μ1 (x.1, x.2.1, x.2.2, d) else 0) = p23 := by
      simp only [p23, E2, E3, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_congr rfl fun s3 _ => ?_
      by_cases h : e2 s2 ∧ e3 s3 <;> simp [h]
    rw [hL]; rw [hE2_0, hE3_0, hE2_1, hE3_1, hE23_1] at hfb; linarith
  have hb124 : (∑ s, μ.μ0 s * br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2))
                                   (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) ≤
      ε4 * (p2 + p4) + (1 - (p2 + p4 - p24)) := by
    have hfb := fiber_bound_3
      (fun (x : S1 × S2 × S4) (d : S3) => μ.μ0 (x.1, x.2.1, d, x.2.2))
      (fun (x : S1 × S2 × S4) (d : S3) => μ.μ1 (x.1, x.2.1, d, x.2.2))
      (fun _ _ => μ.μ0_nonneg _) (fun _ _ => μ.μ1_nonneg _)
      (by have := μ.μ1_sum; simp only [Fintype.sum_prod_type] at this ⊢
          rw [← this]; refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_comm)
      (fun x => e2 x.2.1) (fun x => e4 x.2.2)
    have hL : (∑ s, μ.μ0 s * br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2))
                                   (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) =
        ∑ x : S1 × S2 × S4, ∑ d : S3, μ.μ0 (x.1, x.2.1, d, x.2.2) *
          br 1 (∑ d', μ.μ0 (x.1, x.2.1, d', x.2.2)) (∑ d', μ.μ1 (x.1, x.2.1, d', x.2.2)) := by
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => sum_comm
    have hE2_0 : (∑ x : S1 × S2 × S4, if e2 x.2.1 then ∑ d : S3, μ.μ0 (x.1, x.2.1, d, x.2.2) else 0) =
        ∑ s, if E2 s then μ.μ0 s else 0 := by
      simp only [E2, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => ?_
      by_cases h : e2 s2 <;> simp [h] <;> exact sum_comm
    have hE4_0 : (∑ x : S1 × S2 × S4, if e4 x.2.2 then ∑ d : S3, μ.μ0 (x.1, x.2.1, d, x.2.2) else 0) =
        ∑ s, if E4 s then μ.μ0 s else 0 := by
      simp only [E4, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => ?_
      trans ∑ s4 : S4, ∑ s3 : S3, if e4 s4 then μ.μ0 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s4 _ => ?_; by_cases h : e4 s4 <;> simp [h]
      · exact sum_comm
    have hE2_1 : (∑ x : S1 × S2 × S4, if e2 x.2.1 then ∑ d : S3, μ.μ1 (x.1, x.2.1, d, x.2.2) else 0) = p2 := by
      simp only [p2, E2, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => ?_
      by_cases h : e2 s2 <;> simp [h] <;> exact sum_comm
    have hE4_1 : (∑ x : S1 × S2 × S4, if e4 x.2.2 then ∑ d : S3, μ.μ1 (x.1, x.2.1, d, x.2.2) else 0) = p4 := by
      simp only [p4, E4, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => ?_
      trans ∑ s4 : S4, ∑ s3 : S3, if e4 s4 then μ.μ1 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s4 _ => ?_; by_cases h : e4 s4 <;> simp [h]
      · exact sum_comm
    have hE24_1 : (∑ x : S1 × S2 × S4, if (e2 x.2.1 ∧ e4 x.2.2) then ∑ d : S3, μ.μ1 (x.1, x.2.1, d, x.2.2) else 0) = p24 := by
      simp only [p24, E2, E4, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => sum_congr rfl fun s2 _ => ?_
      trans ∑ s4 : S4, ∑ s3 : S3, if (e2 s2 ∧ e4 s4) then μ.μ1 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s4 _ => ?_; by_cases h : e2 s2 ∧ e4 s4 <;> simp [h]
      · exact sum_comm
    rw [hL]; rw [hE2_0, hE4_0, hE2_1, hE4_1, hE24_1] at hfb; linarith
  have hb134 : (∑ s, μ.μ0 s * br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2))
                                   (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) ≤
      ε4 * (p3 + p4) + (1 - (p3 + p4 - p34)) := by
    have hfb := fiber_bound_3
      (fun (x : S1 × S3 × S4) (d : S2) => μ.μ0 (x.1, d, x.2.1, x.2.2))
      (fun (x : S1 × S3 × S4) (d : S2) => μ.μ1 (x.1, d, x.2.1, x.2.2))
      (fun _ _ => μ.μ0_nonneg _) (fun _ _ => μ.μ1_nonneg _)
      (by have := μ.μ1_sum; simp only [Fintype.sum_prod_type] at this ⊢
          rw [← this]; refine sum_congr rfl fun s1 _ => ?_
          calc ∑ s3, ∑ s4, ∑ s2, μ.μ1 (s1, s2, s3, s4)
              = ∑ s3, ∑ s2, ∑ s4, μ.μ1 (s1, s2, s3, s4) := sum_congr rfl fun _ _ => sum_comm
            _ = ∑ s2, ∑ s3, ∑ s4, μ.μ1 (s1, s2, s3, s4) := sum_comm)
      (fun x => e3 x.2.1) (fun x => e4 x.2.2)
    have hL : (∑ s, μ.μ0 s * br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2))
                                   (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) =
        ∑ x : S1 × S3 × S4, ∑ d : S2, μ.μ0 (x.1, d, x.2.1, x.2.2) *
          br 1 (∑ d', μ.μ0 (x.1, d', x.2.1, x.2.2)) (∑ d', μ.μ1 (x.1, d', x.2.1, x.2.2)) := by
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => ?_
      calc ∑ s2, ∑ s3, ∑ s4, _ = ∑ s3, ∑ s2, ∑ s4, _ := sum_comm
        _ = ∑ s3, ∑ s4, ∑ s2, _ := sum_congr rfl fun _ _ => sum_comm
    have hE3_0 : (∑ x : S1 × S3 × S4, if e3 x.2.1 then ∑ d : S2, μ.μ0 (x.1, d, x.2.1, x.2.2) else 0) =
        ∑ s, if E3 s then μ.μ0 s else 0 := by
      simp only [E3, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => ?_
      trans ∑ s3, ∑ s4, ∑ s2, if e3 s3 then μ.μ0 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s3 _ => sum_congr rfl fun s4 _ => ?_; by_cases h : e3 s3 <;> simp [h]
      · calc ∑ s3, ∑ s4, ∑ s2, (if e3 s3 then μ.μ0 (s1, s2, s3, s4) else 0)
            = ∑ s3, ∑ s2, ∑ s4, (if e3 s3 then μ.μ0 (s1, s2, s3, s4) else 0) :=
              sum_congr rfl fun _ _ => sum_comm
          _ = ∑ s2, ∑ s3, ∑ s4, (if e3 s3 then μ.μ0 (s1, s2, s3, s4) else 0) := sum_comm
    have hE4_0 : (∑ x : S1 × S3 × S4, if e4 x.2.2 then ∑ d : S2, μ.μ0 (x.1, d, x.2.1, x.2.2) else 0) =
        ∑ s, if E4 s then μ.μ0 s else 0 := by
      simp only [E4, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => ?_
      trans ∑ s3, ∑ s4, ∑ s2, if e4 s4 then μ.μ0 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s3 _ => sum_congr rfl fun s4 _ => ?_; by_cases h : e4 s4 <;> simp [h]
      · calc ∑ s3, ∑ s4, ∑ s2, _ = ∑ s3, ∑ s2, ∑ s4, _ := sum_congr rfl fun _ _ => sum_comm
          _ = ∑ s2, ∑ s3, ∑ s4, _ := sum_comm
    have hE3_1 : (∑ x : S1 × S3 × S4, if e3 x.2.1 then ∑ d : S2, μ.μ1 (x.1, d, x.2.1, x.2.2) else 0) = p3 := by
      simp only [p3, E3, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => ?_
      trans ∑ s3, ∑ s4, ∑ s2, if e3 s3 then μ.μ1 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s3 _ => sum_congr rfl fun s4 _ => ?_; by_cases h : e3 s3 <;> simp [h]
      · calc ∑ s3, ∑ s4, ∑ s2, _ = ∑ s3, ∑ s2, ∑ s4, _ := sum_congr rfl fun _ _ => sum_comm
          _ = ∑ s2, ∑ s3, ∑ s4, _ := sum_comm
    have hE4_1 : (∑ x : S1 × S3 × S4, if e4 x.2.2 then ∑ d : S2, μ.μ1 (x.1, d, x.2.1, x.2.2) else 0) = p4 := by
      simp only [p4, E4, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => ?_
      trans ∑ s3, ∑ s4, ∑ s2, if e4 s4 then μ.μ1 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s3 _ => sum_congr rfl fun s4 _ => ?_; by_cases h : e4 s4 <;> simp [h]
      · calc ∑ s3, ∑ s4, ∑ s2, _ = ∑ s3, ∑ s2, ∑ s4, _ := sum_congr rfl fun _ _ => sum_comm
          _ = ∑ s2, ∑ s3, ∑ s4, _ := sum_comm
    have hE34_1 : (∑ x : S1 × S3 × S4, if (e3 x.2.1 ∧ e4 x.2.2) then ∑ d : S2, μ.μ1 (x.1, d, x.2.1, x.2.2) else 0) = p34 := by
      simp only [p34, E3, E4, Fintype.sum_prod_type]
      refine sum_congr rfl fun s1 _ => ?_
      trans ∑ s3, ∑ s4, ∑ s2, if (e3 s3 ∧ e4 s4) then μ.μ1 (s1, s2, s3, s4) else 0
      · refine sum_congr rfl fun s3 _ => sum_congr rfl fun s4 _ => ?_; by_cases h : e3 s3 ∧ e4 s4 <;> simp [h]
      · calc ∑ s3, ∑ s4, ∑ s2, _ = ∑ s3, ∑ s2, ∑ s4, _ := sum_congr rfl fun _ _ => sum_comm
          _ = ∑ s2, ∑ s3, ∑ s4, _ := sum_comm
    rw [hL]; rw [hE3_0, hE4_0, hE3_1, hE4_1, hE34_1] at hfb; linarith
  -- Pointwise bounds on the sum of all 12 star terms under μ0 and μ1
  have h12_0 : ∀ s : S1 × S2 × S3 × S4,
      (V4 (br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
          (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
          (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
          (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
          (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
          (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
          (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
          (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
          (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
          (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))) ≤
      (br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)) +
       br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)) +
       br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)) + 9) +
      c4 * (4 * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0) + (if E4 s then 1 else 0))) := by
    intro s
    have h2 : br ε4 (m0_2 s.2.1) (m1_2 s.2.1) = if E2 s then 1 else 0 := rfl
    have h3 : br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) = if E3 s then 1 else 0 := rfl
    have h4 : br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) = if E4 s then 1 else 0 := rfl
    have hc4 : (0 : ℝ) ≤ c4 := by unfold c4; norm_num
    have h234 : br ε4 (m0_2 s.2.1) (m1_2 s.2.1) * br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) * br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) ≤
        (1 / 3) * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0) + (if E4 s then 1 else 0)) := by
      rw [h2, h3, h4]; by_cases a : E2 s <;> by_cases b : E3 s <;> by_cases c : E4 s <;> simp [a, b, c] <;> norm_num
    have hpair34 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        x * br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) * br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) ≤
        (1 / 2) * ((if E3 s then 1 else 0) + (if E4 s then 1 else 0)) := by
      intro x hx0 hx1; rw [h3, h4]
      by_cases b : E3 s <;> by_cases c : E4 s <;> simp [b, c] <;> linarith
    have hpair24 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        br ε4 (m0_2 s.2.1) (m1_2 s.2.1) * x * br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) ≤
        (1 / 2) * ((if E2 s then 1 else 0) + (if E4 s then 1 else 0)) := by
      intro x hx0 hx1; rw [h2, h4]
      by_cases a : E2 s <;> by_cases c : E4 s <;> simp [a, c] <;> linarith
    have hpair23 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        br ε4 (m0_2 s.2.1) (m1_2 s.2.1) * br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) * x ≤
        (1 / 2) * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0)) := by
      intro x hx0 hx1; rw [h2, h3]
      by_cases a : E2 s <;> by_cases b : E3 s <;> simp [a, b] <;> linarith
    have := V4_le_base_and_234 (br_le_one 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
      (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
      (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1))
      (br_nonneg ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
      (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1))
      (br_nonneg ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1))
      (br_nonneg ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
      (br_nonneg ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
      (br_nonneg ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
      (br_nonneg ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
    have := hpair34 (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair34 (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair34 (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair24 (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair24 (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair24 (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair23 (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair23 (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair23 (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4))
    unfold c4 at *
    linarith
  have h12_1 : ∀ s : S1 × S2 × S3 × S4,
      (V4 (br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
          (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
          (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
          (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
          (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
          (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
          (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
          (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
          (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
          (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
       V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
          (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
          (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))) ≤
      12 + c4 * (3 * (if (E2 s ∧ E3 s ∧ E4 s) then 1 else 0) +
                 3 * (if (E3 s ∧ E4 s) then 1 else 0) +
                 3 * (if (E2 s ∧ E4 s) then 1 else 0) +
                 3 * (if (E2 s ∧ E3 s) then 1 else 0)) := by
    intro s
    have h2 : br ε4 (m0_2 s.2.1) (m1_2 s.2.1) = if E2 s then 1 else 0 := rfl
    have h3 : br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) = if E3 s then 1 else 0 := rfl
    have h4 : br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) = if E4 s then 1 else 0 := rfl
    have hc4 : (0 : ℝ) ≤ c4 := by unfold c4; norm_num
    have h234 : br ε4 (m0_2 s.2.1) (m1_2 s.2.1) * br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) * br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) =
        if (E2 s ∧ E3 s ∧ E4 s) then 1 else 0 := by
      rw [h2, h3, h4]; by_cases a : E2 s <;> by_cases b : E3 s <;> by_cases c : E4 s <;> simp [a, b, c]
    have hpair34 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        x * br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) * br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) ≤
        if (E3 s ∧ E4 s) then 1 else 0 := by
      intro x hx0 hx1; rw [h3, h4]
      by_cases b : E3 s <;> by_cases c : E4 s <;> simp [b, c] <;> linarith
    have hpair24 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        br ε4 (m0_2 s.2.1) (m1_2 s.2.1) * x * br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2) ≤
        if (E2 s ∧ E4 s) then 1 else 0 := by
      intro x hx0 hx1; rw [h2, h4]
      by_cases a : E2 s <;> by_cases c : E4 s <;> simp [a, c] <;> linarith
    have hpair23 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        br ε4 (m0_2 s.2.1) (m1_2 s.2.1) * br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1) * x ≤
        if (E2 s ∧ E3 s) then 1 else 0 := by
      intro x hx0 hx1; rw [h2, h3]
      by_cases a : E2 s <;> by_cases b : E3 s <;> simp [a, b] <;> linarith
    have := V4_le_base_and_234 (br_le_one 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
      (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
      (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1))
      (br_nonneg ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
      (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1))
      (br_nonneg ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1))
      (br_nonneg ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
      (br_nonneg ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
      (br_nonneg ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
      (br_nonneg ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
    have := V4_le_base_and_234 (br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
      (br_nonneg ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br_nonneg ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
      (br_nonneg ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
    have := hpair34 (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair34 (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair34 (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair24 (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair24 (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair24 (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair23 (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair23 (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := hpair23 (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))) (br_nonneg ε4 _ _) (br_le_one ε4 _ _)
    have := br_le_one 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))
    have := br_le_one 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))
    have := br_le_one 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))
    have := br_le_one 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4))
    unfold c4 at *
    linarith
  have hω0 : ∑ s, μ.μ0 s * ((1 / 12) * (
      V4 (br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))))) ≤
      (1 / 12) * (12 - 2 * (1 - ε4) * (p2 + p3 + p4) + (p23 + p24 + p34) + 4 * c4 * ε4 * (p2 + p3 + p4)) := by
    have hscale : ∀ f : S1 × S2 × S3 × S4 → ℝ,
        ∑ s, μ.μ0 s * ((1 / 12) * f s) = (1 / 12) * ∑ s, μ.μ0 s * f s := fun f => by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [hscale]
    have hsum_le := sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left (h12_0 s) (μ.μ0_nonneg s)
    have hrew : ∑ s, μ.μ0 s * ((br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)) +
        br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)) +
        br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)) + 9) +
        c4 * (4 * ((if E2 s then 1 else 0) + (if E3 s then 1 else 0) + (if E4 s then 1 else 0)))) =
        (∑ s, μ.μ0 s * br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) +
        (∑ s, μ.μ0 s * br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
        (∑ s, μ.μ0 s * br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
        9 * (∑ s, μ.μ0 s) +
        4 * c4 * ((∑ s, if E2 s then μ.μ0 s else 0) + (∑ s, if E3 s then μ.μ0 s else 0) + (∑ s, if E4 s then μ.μ0 s else 0)) := by
      have h9 : ∑ s : S1 × S2 × S3 × S4, μ.μ0 s * (9 : ℝ) = 9 * ∑ s, μ.μ0 s := by rw [← sum_mul]; ring
      have hE2 := sum_ite_mul_const E2 μ.μ0 (4 * c4)
      have hE3 := sum_ite_mul_const E3 μ.μ0 (4 * c4)
      have hE4 := sum_ite_mul_const E4 μ.μ0 (4 * c4)
      have hsplit : ∑ s : S1 × S2 × S3 × S4, μ.μ0 s *
          (c4 * (4 * ((if E2 s then (1 : ℝ) else 0) + (if E3 s then 1 else 0) + (if E4 s then 1 else 0)))) =
          (∑ s, μ.μ0 s * ((4 * c4) * if E2 s then (1 : ℝ) else 0)) +
          (∑ s, μ.μ0 s * ((4 * c4) * if E3 s then (1 : ℝ) else 0)) +
          (∑ s, μ.μ0 s * ((4 * c4) * if E4 s then (1 : ℝ) else 0)) := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun s _ => by ring
      trans
          (∑ s, μ.μ0 s * br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4))) +
          (∑ s, μ.μ0 s * br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
          (∑ s, μ.μ0 s * br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
          (∑ s, μ.μ0 s * (9 : ℝ)) +
          (∑ s, μ.μ0 s * (c4 * (4 * ((if E2 s then (1 : ℝ) else 0) + (if E3 s then 1 else 0) + (if E4 s then 1 else 0)))))
      · simp only [mul_add, sum_add_distrib]
      · rw [h9, hsplit, hE2, hE3, hE4]; ring
    rw [hrew, μ.μ0_sum] at hsum_le
    have hc4 : (0 : ℝ) ≤ c4 := by unfold c4; norm_num
    nlinarith
  have hω1 : ∑ s, μ.μ1 s * ((1 / 12) * (
      V4 (br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))))) ≤
      (1 / 12) * (12 + 3 * c4 * (p234 + p23 + p24 + p34)) := by
    have hscale : ∀ f : S1 × S2 × S3 × S4 → ℝ,
        ∑ s, μ.μ1 s * ((1 / 12) * f s) = (1 / 12) * ∑ s, μ.μ1 s * f s := fun f => by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [hscale]
    have hsum_le := sum_le_sum (s := univ) fun s _ => mul_le_mul_of_nonneg_left (h12_1 s) (μ.μ1_nonneg s)
    have hrew : ∑ s, μ.μ1 s * (12 + c4 * (3 * (if (E2 s ∧ E3 s ∧ E4 s) then 1 else 0) +
        3 * (if (E3 s ∧ E4 s) then 1 else 0) + 3 * (if (E2 s ∧ E4 s) then 1 else 0) +
        3 * (if (E2 s ∧ E3 s) then 1 else 0))) =
        12 * (∑ s, μ.μ1 s) + 3 * c4 * (p234 + p34 + p24 + p23) := by
      have h12 : ∑ s : S1 × S2 × S3 × S4, μ.μ1 s * (12 : ℝ) = 12 * ∑ s, μ.μ1 s := by rw [← sum_mul]; ring
      have hA := sum_ite_mul_const (fun s => E2 s ∧ E3 s ∧ E4 s) μ.μ1 (3 * c4)
      have hB := sum_ite_mul_const (fun s => E3 s ∧ E4 s) μ.μ1 (3 * c4)
      have hC := sum_ite_mul_const (fun s => E2 s ∧ E4 s) μ.μ1 (3 * c4)
      have hD := sum_ite_mul_const (fun s => E2 s ∧ E3 s) μ.μ1 (3 * c4)
      have hsplit : ∑ s : S1 × S2 × S3 × S4, μ.μ1 s *
          (c4 * (3 * (if (E2 s ∧ E3 s ∧ E4 s) then (1 : ℝ) else 0) +
                 3 * (if (E3 s ∧ E4 s) then 1 else 0) +
                 3 * (if (E2 s ∧ E4 s) then 1 else 0) +
                 3 * (if (E2 s ∧ E3 s) then 1 else 0))) =
          (∑ s, μ.μ1 s * ((3 * c4) * if (E2 s ∧ E3 s ∧ E4 s) then (1 : ℝ) else 0)) +
          (∑ s, μ.μ1 s * ((3 * c4) * if (E3 s ∧ E4 s) then (1 : ℝ) else 0)) +
          (∑ s, μ.μ1 s * ((3 * c4) * if (E2 s ∧ E4 s) then (1 : ℝ) else 0)) +
          (∑ s, μ.μ1 s * ((3 * c4) * if (E2 s ∧ E3 s) then (1 : ℝ) else 0)) := by
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun s _ => by ring
      trans (∑ s, μ.μ1 s * (12 : ℝ)) +
          (∑ s, μ.μ1 s * (c4 * (3 * (if (E2 s ∧ E3 s ∧ E4 s) then (1 : ℝ) else 0) +
                 3 * (if (E3 s ∧ E4 s) then 1 else 0) +
                 3 * (if (E2 s ∧ E4 s) then 1 else 0) +
                 3 * (if (E2 s ∧ E3 s) then 1 else 0))))
      · simp only [mul_add, sum_add_distrib]
      · rw [h12, hsplit, hA, hB, hC, hD]; simp only [p234, p34, p24, p23]; ring
    rw [hrew, μ.μ1_sum] at hsum_le
    linarith
  unfold util2Star4
  have hcomb : (1 / 2) * ∑ s, μ.μ0 s * ((1 / 12) * (
      V4 (br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))))) +
      (1 / 2) * ∑ s, μ.μ1 s * ((1 / 12) * (
      V4 (br 1 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1)) (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s4, μ.μ0 (s.1, s.2.1, s.2.2.1, s4)) (∑ s4, μ.μ1 (s.1, s.2.1, s.2.2.1, s4)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2)))
         (br ε4 (m0_4 s.2.2.2) (m1_4 s.2.2.2)) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s3, μ.μ0 (s.1, s.2.1, s3, s.2.2.2)) (∑ s3, μ.μ1 (s.1, s.2.1, s3, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s2, μ.μ0 (s.1, s2, s.2.2.1, s.2.2.2)) (∑ s2, μ.μ1 (s.1, s2, s.2.2.1, s.2.2.2))) +
      V4 (br 1 (∑ s2, ∑ s3, ∑ s4, μ.μ0 (s.1, s2, s3, s4)) (∑ s2, ∑ s3, ∑ s4, μ.μ1 (s.1, s2, s3, s4)))
         (br ε4 (m0_2 s.2.1) (m1_2 s.2.1)) (br ε4 (m0_3 s.2.2.1) (m1_3 s.2.2.1))
         (br ε4 (∑ s1, μ.μ0 (s1, s.2.1, s.2.2.1, s.2.2.2)) (∑ s1, μ.μ1 (s1, s.2.1, s.2.2.1, s.2.2.2))))) ≤
      1 + (3 * c4 * p234 + (3 * c4 + 1) * (p23 + p24 + p34) +
           (4 * c4 * ε4 - 2 + 2 * ε4) * (p2 + p3 + p4)) / 24 := by
    linarith
  have hneg : 3 * c4 * p234 + (3 * c4 + 1) * (p23 + p24 + p34) +
      (4 * c4 * ε4 - 2 + 2 * ε4) * (p2 + p3 + p4) ≤ 0 := by
    unfold c4 ε4
    linarith
  linarith

/-- Main theorem (Part 2, `n = 4`, equal max in-degree `k = 2`):
`OPT_expected(3-clique) ≥ 41/40 > 1 ≥ OPT_expected(2-star)` over all finite product signal spaces. -/
theorem clique_not_harder_than_star_n4 :
    util3Clique4 witness4 = 41 / 40 ∧
    (∀ (S1 S2 S3 S4 : Type) [Fintype S1] [Fintype S2] [Fintype S3] [Fintype S4]
       [DecidableEq S1] [DecidableEq S2] [DecidableEq S3] [DecidableEq S4]
       (μ : Scheme (S1 × S2 × S3 × S4)), util2Star4 μ ≤ 1) ∧
    (1 : ℝ) < 41 / 40 :=
  ⟨witness4_3clique_eq, fun _ _ _ _ _ _ _ _ _ _ _ _ μ => two_star_upper_bound_n4 μ, by norm_num⟩

end N4

end

end LeakageCounterexample

#print axioms LeakageCounterexample.clique_not_harder_than_star_n3
#print axioms LeakageCounterexample.clique_not_harder_than_star_n4
