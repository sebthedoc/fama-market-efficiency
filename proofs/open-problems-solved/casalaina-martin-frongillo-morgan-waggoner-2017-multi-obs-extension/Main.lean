/-
Casalaina-Martin, Frongillo, Morgan, and Waggoner (2017),
"Multi-Observation Elicitation", arXiv:1706.01394v1 [cs.LG] (COLT 2017, PMLR v65, pp. 449-464),
Section 3, p. 5:

  "Remark 6. Since P is isomorphic to P^m, a property Γ : P → R is directly elicitable with m
   observations if and only if the induced property Γ^m : P^m → R is directly elicitable with
   1 observation. In particular, a sufficient condition for (d, m)-elicitability of Γ is that
   there exists some (d, 1)-elicitable Γ' : Δ_{Y^m} → R that coincides with Γ^m on P^m."
  "More fundamentally, it is not clear whether such extensions should generally exist.
   (Proving or constructing a counterexample is an interesting open problem.)"

We construct an explicit, smooth counterexample on Y = Fin 3, m = 2, P = Δ_3:
  Γ(p) := p 0 ^ 2 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2).

We prove unconditionally (zero sorry, standard axioms only):
  1. `gamma_directly_elicitable_2`: Γ is directly (1, 2)-elicitable on all of Δ_3 by the
     nonnegative loss l(r, a, b) = if a = b then (r - if a = 0 then 1 else 0)^2 else 0,
     with UNIQUE global minimizer on all of ℝ (and in [0, 1]).
  2. `gamma_identifiable_2`: Γ is 2-identifiable on all of Δ_3 (Definition 4) by
     V_Γ(r, a, b) = (if a = b then r else 0) - (if a = 0 ∧ b = 0 then 1 else 0).
  3. `no_indirect_identifiable_extension`: Full Definition 5 (d = 1) counterexample WITH AN
     ARBITRARY LINK FUNCTION ψ : ℝ → ℝ (and dropping the loss requirement makes this strictly
     stronger!). There are NO Γ̂ : Δ_9 → ℝ, V : ℝ × Y² → ℝ, ψ : ℝ → ℝ such that V identifies Γ̂
     on all of Δ_9 (Definition 4) and ψ(Γ̂(p²)) = Γ(p) for all p ∈ int(Δ_3).
     No continuity, differentiability, monotonicity, or injectivity is assumed on Γ̂, V, or ψ.
  4. `no_identifiable_extension`: The direct case (ψ = id) as a one-line corollary.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Filter Topology

noncomputable section

namespace MultiObsExtension

/-- Outcome set `Y = {0, 1, 2}`. -/
abbrev Y := Fin 3

/-- The simplex `Δ_3` of distributions on `Y`. -/
def inSimplex (p : Y → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i : Y, p i = 1

/-- Strictly positive interior of `Δ_3`. -/
def inOpenSimplex (p : Y → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i : Y, p i = 1

/-- The simplex `Δ_9` of joint distributions on `Y × Y`. -/
def inJointSimplex (q : Y × Y → ℝ) : Prop :=
  (∀ ab, 0 ≤ q ab) ∧ ∑ ab : Y × Y, q ab = 1

/-- Product distribution `p²` on `Y × Y`. -/
def prodDist (p : Y → ℝ) : Y × Y → ℝ :=
  fun ab => p ab.1 * p ab.2

lemma prodDist_inJointSimplex {p : Y → ℝ} (hp : inSimplex p) :
    inJointSimplex (prodDist p) := by
  refine ⟨fun ab => mul_nonneg (hp.1 ab.1) (hp.1 ab.2), ?_⟩
  rw [Fintype.sum_prod_type]
  unfold prodDist
  calc ∑ a : Y, ∑ b : Y, p a * p b
      = ∑ a : Y, p a * ∑ b : Y, p b := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
    _ = (∑ a : Y, p a) * (∑ b : Y, p b) := by rw [← Finset.sum_mul]
    _ = 1 := by rw [hp.2]; norm_num

/-- The counterexample property `Γ(p) = p₀² / (p₀² + p₁² + p₂²)`. -/
def Γ (p : Y → ℝ) : ℝ :=
  p 0 ^ 2 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)

/-- Denominator is strictly positive everywhere on `Δ_3` (at least `1/3`). -/
lemma gamma_denom_pos {p : Y → ℝ} (hp : inSimplex p) :
    0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  have hsum : p 0 + p 1 + p 2 = 1 := by
    have := hp.2; simpa [Fin.sum_univ_three] using this
  have hcs : (p 0 + p 1 + p 2) ^ 2 ≤ 3 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 0 - p 2), sq_nonneg (p 1 - p 2)]
  nlinarith

lemma gamma_mem_Ioo_of_open {p : Y → ℝ} (hp : inOpenSimplex p) :
    0 < Γ p ∧ Γ p < 1 := by
  unfold Γ
  have hden : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    nlinarith [sq_pos_of_pos (hp.1 0), sq_pos_of_pos (hp.1 1), sq_pos_of_pos (hp.1 2)]
  exact ⟨div_pos (sq_pos_of_pos (hp.1 0)) hden,
         (div_lt_one hden).mpr (by nlinarith [sq_pos_of_pos (hp.1 1), sq_pos_of_pos (hp.1 2)])⟩

/-- Explicit 2-observation loss eliciting `Γ` directly on all of `Δ_3`. -/
def lossΓ (r : ℝ) (ab : Y × Y) : ℝ :=
  if ab.1 = ab.2 then (r - if ab.1 = 0 then 1 else 0) ^ 2 else 0

lemma expected_lossΓ {p : Y → ℝ} (r : ℝ) :
    (∑ ab : Y × Y, prodDist p ab * lossΓ r ab) =
    p 0 ^ 2 * (r - 1) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) * r ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, prodDist, lossΓ]
  norm_num; ring

/-- `Γ` is directly `(1, 2)`-elicitable on all of `Δ_3` (Definition 2, p. 3),
    with unique global minimizer on all of `ℝ` (and hence also on `[0, 1]`). -/
theorem gamma_directly_elicitable_2 {p : Y → ℝ} (hp : inSimplex p) (r : ℝ) :
    (∑ ab : Y × Y, prodDist p ab * lossΓ (Γ p) ab) ≤
    (∑ ab : Y × Y, prodDist p ab * lossΓ r ab) ∧
    ((∑ ab : Y × Y, prodDist p ab * lossΓ r ab) =
      (∑ ab : Y × Y, prodDist p ab * lossΓ (Γ p) ab) ↔ r = Γ p) := by
  rw [expected_lossΓ, expected_lossΓ]
  set D := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  have hD : 0 < D := gamma_denom_pos hp
  have hΓ : Γ p = p 0 ^ 2 / D := rfl
  have hid : (p 0 ^ 2 * (r - 1) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) * r ^ 2) -
      (p 0 ^ 2 * (Γ p - 1) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) * (Γ p) ^ 2) =
      D * (r - Γ p) ^ 2 := by
    rw [hΓ]; dsimp [D] at hD ⊢; field_simp; ring
  constructor
  · linarith [mul_nonneg hD.le (sq_nonneg (r - Γ p))]
  · constructor
    · intro heq
      have h0 : D * (r - Γ p) ^ 2 = 0 := by linarith
      have : (r - Γ p) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hD.ne'
      linarith [sq_eq_zero_iff.mp this]
    · intro hr; rw [hr]

/-- Explicit 2-observation identification function for `Γ` (Definition 4, p. 3). -/
def idΓ (r : ℝ) (ab : Y × Y) : ℝ :=
  (if ab.1 = ab.2 then r else 0) - (if ab.1 = 0 ∧ ab.2 = 0 then 1 else 0)

theorem gamma_identifiable_2 {p : Y → ℝ} (hp : inSimplex p) (r : ℝ) :
    (∑ ab : Y × Y, prodDist p ab * idΓ r ab) = 0 ↔ r = Γ p := by
  have hexp : (∑ ab : Y × Y, prodDist p ab * idΓ r ab) =
      r * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - p 0 ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, prodDist, idΓ]
    norm_num; ring
  rw [hexp]
  have hD : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := gamma_denom_pos hp
  unfold Γ
  rw [sub_eq_zero, eq_div_iff hD.ne']

/-! ### Part 2: Full Definition 5 (`d = 1`) Counterexample with Arbitrary Link `ψ` -/

/-- Dot product on `Y × Y → ℝ`. -/
private def dot (q v : Y × Y → ℝ) : ℝ := ∑ ab : Y × Y, q ab * v ab

/-- Quadratic form `f_v(p) = (p²) · v` on `Y → ℝ`. -/
private def qform (v : Y × Y → ℝ) (p : Y → ℝ) : ℝ := dot (prodDist p) v

private lemma qform_expand (v : Y × Y → ℝ) (p : Y → ℝ) :
    qform v p =
    v (0, 0) * p 0 ^ 2 + v (1, 1) * p 1 ^ 2 + v (2, 2) * p 2 ^ 2 +
    (v (0, 1) + v (1, 0)) * (p 0 * p 1) +
    (v (0, 2) + v (2, 0)) * (p 0 * p 2) +
    (v (1, 2) + v (2, 1)) * (p 1 * p 2) := by
  unfold qform dot
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, prodDist]
  ring

private lemma qform_continuous (v : Y × Y → ℝ) : Continuous (qform v) := by
  have hcoord : ∀ i : Y, Continuous (fun p : Y → ℝ => p i) := fun i => continuous_apply i
  unfold qform dot prodDist
  have hterm : ∀ ab : Y × Y, Continuous (fun p : Y → ℝ => p ab.1 * p ab.2 * v ab) :=
    fun ab => ((hcoord ab.1).mul (hcoord ab.2)).mul continuous_const
  induction (Finset.univ : Finset (Y × Y)) using Finset.cons_induction with
  | empty => simpa using (continuous_const : Continuous fun _ : Y → ℝ => (0 : ℝ))
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hterm a).add ih

/-- The conic polynomial `Q_c(p) = (1 - c) p₀² - c(p₁² + p₂²)`. -/
private def Qc (c : ℝ) (p : Y → ℝ) : ℝ := (1 - c) * p 0 ^ 2 - c * (p 1 ^ 2 + p 2 ^ 2)

private lemma Qc_eq_zero_iff {c : ℝ} {p : Y → ℝ} (hp : inOpenSimplex p) :
    Qc c p = 0 ↔ Γ p = c := by
  have hden : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    nlinarith [sq_pos_of_pos (hp.1 0), sq_pos_of_pos (hp.1 1), sq_pos_of_pos (hp.1 2)]
  unfold Qc Γ
  rw [div_eq_iff hden.ne']
  constructor <;> intro h <;> linarith

/-- Normalize any positive triple `(a, b, c)` into `int(Δ_3)`. -/
private def normTriple (a b c : ℝ) : Y → ℝ
  | 0 => a / (a + b + c)
  | 1 => b / (a + b + c)
  | 2 => c / (a + b + c)

private lemma normTriple_inOpen {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    inOpenSimplex (normTriple a b c) := by
  have hs : 0 < a + b + c := by linarith
  refine ⟨fun i => by fin_cases i <;> dsimp [normTriple] <;> positivity, ?_⟩
  simp only [Fin.sum_univ_three, normTriple]
  field_simp

private lemma qform_normTriple_eq_zero_iff (v : Y × Y → ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    qform v (normTriple a b c) = 0 ↔
    v (0, 0) * a ^ 2 + v (1, 1) * b ^ 2 + v (2, 2) * c ^ 2 +
    (v (0, 1) + v (1, 0)) * (a * b) +
    (v (0, 2) + v (2, 0)) * (a * c) +
    (v (1, 2) + v (2, 1)) * (b * c) = 0 := by
  have hs : 0 < a + b + c := by linarith
  have hs2 : (a + b + c) ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
  rw [qform_expand]; dsimp only [normTriple]
  have hid :
      (v (0, 0) * (a / (a + b + c)) ^ 2 + v (1, 1) * (b / (a + b + c)) ^ 2 +
        v (2, 2) * (c / (a + b + c)) ^ 2 +
        (v (0, 1) + v (1, 0)) * (a / (a + b + c) * (b / (a + b + c))) +
        (v (0, 2) + v (2, 0)) * (a / (a + b + c) * (c / (a + b + c))) +
        (v (1, 2) + v (2, 1)) * (b / (a + b + c) * (c / (a + b + c)))) =
      (v (0, 0) * a ^ 2 + v (1, 1) * b ^ 2 + v (2, 2) * c ^ 2 +
        (v (0, 1) + v (1, 0)) * (a * b) +
        (v (0, 2) + v (2, 0)) * (a * c) +
        (v (1, 2) + v (2, 1)) * (b * c)) / (a + b + c) ^ 2 := by
    field_simp
  rw [hid, div_eq_zero_iff]
  simp [hs2]

private lemma qform_sign_neg_of_Qc_pos (v : Y × Y → ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hzero : ∀ p, inOpenSimplex p → qform v p = 0 → Qc c p = 0)
    {p₁ p₂ : Y → ℝ} (hp₁ : inOpenSimplex p₁) (hp₂ : inOpenSimplex p₂)
    (hq₁ : 0 < Qc c p₁) (hq₂ : 0 < Qc c p₂)
    (hf₁ : 0 < qform v p₁) : 0 < qform v p₂ := by
  -- The set U_+ = {p ∈ int(Δ_3) | Qc c p > 0} is convex (since √(p₁² + p₂²) is convex).
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < Qc c (fun i => (1 - t) * p₁ i + t * p₂ i) := by
    intro t ⟨ht0, ht1⟩
    set r := fun i => (1 - t) * p₁ i + t * p₂ i
    have hcs1 : 0 < p₁ 0 := hp₁.1 0
    have hcs2 : 0 < p₂ 0 := hp₂.1 0
    -- Cauchy-Schwarz: (p₁1*p₂1 + p₁2*p₂2)^2 ≤ (p₁1^2+p₁2^2)*(p₂1^2+p₂2^2)
    have hprod_le : (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) ^ 2 ≤
        (p₁ 1 ^ 2 + p₁ 2 ^ 2) * (p₂ 1 ^ 2 + p₂ 2 ^ 2) := by
      nlinarith [sq_nonneg (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1)]
    have hbound1 : c * (p₁ 1 ^ 2 + p₁ 2 ^ 2) < (1 - c) * p₁ 0 ^ 2 := by unfold Qc at hq₁; linarith
    have hbound2 : c * (p₂ 1 ^ 2 + p₂ 2 ^ 2) < (1 - c) * p₂ 0 ^ 2 := by unfold Qc at hq₂; linarith
    have hcross : c * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) < (1 - c) * (p₁ 0 * p₂ 0) := by
      have hlhs_nn : 0 ≤ c * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) :=
        mul_nonneg hc0.le (add_nonneg (mul_nonneg (hp₁.1 1).le (hp₂.1 1).le) (mul_nonneg (hp₁.1 2).le (hp₂.1 2).le))
      have hrhs_pos : 0 < (1 - c) * (p₁ 0 * p₂ 0) :=
        mul_pos (sub_pos.mpr hc1) (mul_pos hcs1 hcs2)
      have hprod_mul : c ^ 2 * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) ^ 2 < ((1 - c) * (p₁ 0 * p₂ 0)) ^ 2 := by
        have h1 : c ^ 2 * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) ^ 2 ≤
            (c * (p₁ 1 ^ 2 + p₁ 2 ^ 2)) * (c * (p₂ 1 ^ 2 + p₂ 2 ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg c)
          linarith
        have h2 : (c * (p₁ 1 ^ 2 + p₁ 2 ^ 2)) * (c * (p₂ 1 ^ 2 + p₂ 2 ^ 2)) <
            ((1 - c) * p₁ 0 ^ 2) * ((1 - c) * p₂ 0 ^ 2) :=
          mul_lt_mul'' hbound1 hbound2 (by positivity) (by positivity)
        linarith
      nlinarith [sq_nonneg (c * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2) - (1 - c) * (p₁ 0 * p₂ 0))]
    unfold Qc
    have hexp : (1 - c) * r 0 ^ 2 - c * (r 1 ^ 2 + r 2 ^ 2) =
        (1 - t) ^ 2 * ((1 - c) * p₁ 0 ^ 2 - c * (p₁ 1 ^ 2 + p₁ 2 ^ 2)) +
        t ^ 2 * ((1 - c) * p₂ 0 ^ 2 - c * (p₂ 1 ^ 2 + p₂ 2 ^ 2)) +
        2 * (1 - t) * t * ((1 - c) * (p₁ 0 * p₂ 0) - c * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2)) := by
      dsimp [r]; ring
    rw [hexp]
    have h1 : 0 ≤ (1 - t) ^ 2 * ((1 - c) * p₁ 0 ^ 2 - c * (p₁ 1 ^ 2 + p₁ 2 ^ 2)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ t ^ 2 * ((1 - c) * p₂ 0 ^ 2 - c * (p₂ 1 ^ 2 + p₂ 2 ^ 2)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ 2 * (1 - t) * t * ((1 - c) * (p₁ 0 * p₂ 0) - c * (p₁ 1 * p₂ 1 + p₁ 2 * p₂ 2)) :=
      mul_nonneg (by nlinarith) (by linarith)
    by_cases ht : t = 0
    · subst ht; simp; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h2p : 0 < t ^ 2 * ((1 - c) * p₂ 0 ^ 2 - c * (p₂ 1 ^ 2 + p₂ 2 ^ 2)) :=
        mul_pos (sq_pos_of_pos htpos) (by linarith)
      linarith
  by_contra hle
  push_neg at hle
  let g : ℝ → ℝ := fun t => qform v (fun i => (1 - t) * p₁ i + t * p₂ i)
  have hg_cont : Continuous g :=
    (qform_continuous v).comp (continuous_pi fun i =>
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const))
  have hg0 : g 0 = qform v p₁ := by dsimp [g]; simp
  have hg1 : g 1 = qform v p₂ := by dsimp [g]; simp
  have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨by rw [hg1]; exact hle, by rw [hg0]; exact hf₁.le⟩
  rcases intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hg_cont.continuousOn hmem with
    ⟨t, ht, hgt⟩
  have hrt_open : inOpenSimplex (fun i => (1 - t) * p₁ i + t * p₂ i) := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hp₁.1 i; have h2 := hp₂.1 i
      by_cases h : t = 0
      · subst h; simpa using h1
      · nlinarith [ht.1, ht.2, lt_of_le_of_ne ht.1 (Ne.symm h)]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp₁.2, hp₂.2]; ring
  have hqc0 : Qc c (fun i => (1 - t) * p₁ i + t * p₂ i) = 0 := hzero _ hrt_open hgt
  linarith [hseg t ht]

private lemma qform_sign_pos_of_Qc_neg (v : Y × Y → ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hzero : ∀ p, inOpenSimplex p → qform v p = 0 → Qc c p = 0)
    {p₁ p₂ : Y → ℝ} (hp₁ : inOpenSimplex p₁) (hp₂ : inOpenSimplex p₂)
    (hq₁ : Qc c p₁ < 0) (hq₂ : Qc c p₂ < 0)
    (hf₁ : 0 < qform v p₁) : 0 < qform v p₂ := by
  -- 3-segment path in U_- = {p ∈ int(Δ_3) | Qc c p < 0}:
  -- p₁ → (ε, p₁1, p₁2)/norm → (ε, p₂1, p₂2)/norm → p₂
  set s := Real.sqrt (c / (1 - c))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hc0 (sub_pos.mpr hc1))
  have hs_sq : s ^ 2 = c / (1 - c) := Real.sq_sqrt (div_nonneg hc0.le (sub_pos.mpr hc1).le)
  -- Helper: if g is continuous and never zero along a segment in U_-, positive sign propagates!
  have hstep : ∀ (a b : Y → ℝ), inOpenSimplex a → inOpenSimplex b →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Qc c (fun i => (1 - t) * a i + t * b i) < 0) →
      0 < qform v a → 0 < qform v b := by
    intro a b ha hb hpath hfa
    by_contra hle; push_neg at hle
    let g : ℝ → ℝ := fun t => qform v (fun i => (1 - t) * a i + t * b i)
    have hg_cont : Continuous g :=
      (qform_continuous v).comp (continuous_pi fun i =>
        ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const))
    rcases intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hg_cont.continuousOn
      ⟨by dsimp [g]; simpa using hle, by dsimp [g]; simpa using hfa.le⟩ with ⟨t, ht, hgt⟩
    have hrt_open : inOpenSimplex (fun i => (1 - t) * a i + t * b i) := by
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := ha.1 i; have h2 := hb.1 i
        by_cases h : t = 0
        · subst h; simpa using h1
        · nlinarith [ht.1, ht.2, lt_of_le_of_ne ht.1 (Ne.symm h)]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ha.2, hb.2]; ring
    linarith [hzero _ hrt_open hgt, hpath t ht]
  -- Pick ε > 0 small enough that ε < min (p₁ 0, p₂ 0) and Qc c (ε, u, v) < 0 whenever u,v > 0, u+v = 1-ε.
  set ε := min (min (p₁ 0 / 2) (p₂ 0 / 2)) (s / 4)
  have hε_pos : 0 < ε := lt_min (lt_min (by linarith [hp₁.1 0]) (by linarith [hp₂.1 0])) (by linarith)
  have hε_lt1 : ε < 1 := by
    have : ε ≤ p₁ 0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hp1_le : p₁ 0 < 1 := by
      have := hp₁.2; simp only [Fin.sum_univ_three] at this; linarith [hp₁.1 1, hp₁.1 2]
    linarith
  have hε_small : (1 - c) * ε ^ 2 < c * ((1 - ε) ^ 2 / 2) := by
    have h1 : ε ≤ s / 4 := min_le_right _ _
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have h2 : ε ≤ 1 / 2 := by
      have : ε ≤ p₁ 0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hp1_le : p₁ 0 < 1 := by
        have := hp₁.2; simp only [Fin.sum_univ_three] at this; linarith [hp₁.1 1, hp₁.1 2]
      linarith
    have hsq : ε ^ 2 ≤ s ^ 2 / 16 := by nlinarith
    rw [hs_sq] at hsq
    have hmul : (1 - c) * ε ^ 2 ≤ c / 16 := by
      have := mul_le_mul_of_nonneg_left hsq h1c.le
      have heq : (1 - c) * (c / (1 - c) / 16) = c / 16 := by field_simp
      linarith
    have hrhs : c / 8 ≤ c * ((1 - ε) ^ 2 / 2) := by
      have hsq1 : (1 : ℝ) / 4 ≤ (1 - ε) ^ 2 := by nlinarith
      nlinarith
    linarith
  -- Helper: project p to the slice {r 0 = ε} while preserving the ratio r 1 : r 2.
  let projEps : (Y → ℝ) → (Y → ℝ) := fun p i =>
    match i with
    | 0 => ε
    | 1 => (1 - ε) * (p 1 / (p 1 + p 2))
    | 2 => (1 - ε) * (p 2 / (p 1 + p 2))
  have hproj_open : ∀ (p : Y → ℝ), inOpenSimplex p → inOpenSimplex (projEps p) := by
    intro p hp
    have hS : 0 < p 1 + p 2 := add_pos (hp.1 1) (hp.1 2)
    have h1ε : 0 < 1 - ε := by linarith
    have hp1p : 0 < p 1 := hp.1 1
    have hp2p : 0 < p 2 := hp.1 2
    refine ⟨fun i => by fin_cases i <;> dsimp [projEps] <;> positivity, ?_⟩
    simp only [Fin.sum_univ_three, projEps]
    field_simp
    ring
  let m₁ := projEps p₁
  let m₂ := projEps p₂
  have hm₁_open : inOpenSimplex m₁ := hproj_open p₁ hp₁
  have hm₂_open : inOpenSimplex m₂ := hproj_open p₂ hp₂
  -- Segment 1: p → projEps p (scaling down coordinate 0 strictly lowers Qc!)
  have hdown : ∀ (p : Y → ℝ) (hp : inOpenSimplex p), Qc c p < 0 → ε < p 0 →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Qc c (fun i => (1 - t) * p i + t * projEps p i) < 0 := by
    intro p hp hqp hεp t ⟨ht0, ht1⟩
    set S := p 1 + p 2
    have hS_pos : 0 < S := add_pos (hp.1 1) (hp.1 2)
    have hS_eq : S = 1 - p 0 := by
      have := hp.2; simp only [Fin.sum_univ_three] at this; dsimp [S]; linarith
    have hratio_gt1 : 1 < (1 - ε) / S := (one_lt_div hS_pos).mpr (by linarith)
    set α := (1 - t) + t * ((1 - ε) / S)
    have hα_pos : 0 < α := by dsimp [α]; nlinarith
    have h0_le : (1 - t) * p 0 + t * ε ≤ α * p 0 := by
      dsimp [α]
      have h1 : ε ≤ ((1 - ε) / S) * p 0 := by
        have hp0_pos : 0 < p 0 := hp.1 0
        nlinarith
      nlinarith
    have h0_nn : 0 ≤ (1 - t) * p 0 + t * ε := by
      have := hp.1 0; positivity
    unfold Qc; dsimp only [projEps]
    have h1_eq : (1 - t) * p 1 + t * ((1 - ε) * (p 1 / S)) = α * p 1 := by dsimp [α]; ring
    have h2_eq : (1 - t) * p 2 + t * ((1 - ε) * (p 2 / S)) = α * p 2 := by dsimp [α]; ring
    rw [h1_eq, h2_eq]
    have hsq_le : ((1 - t) * p 0 + t * ε) ^ 2 ≤ (α * p 0) ^ 2 := by nlinarith
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have hterm : (1 - c) * ((1 - t) * p 0 + t * ε) ^ 2 ≤ (1 - c) * (α * p 0) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le h1c.le
    have hαq : (1 - c) * (α * p 0) ^ 2 - c * ((α * p 1) ^ 2 + (α * p 2) ^ 2) =
        α ^ 2 * Qc c p := by unfold Qc; ring
    linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hα_pos) hqp]
  -- Segment 2: m₁ → m₂ (both have r 0 = ε, so Cauchy-Schwarz keeps Qc < 0!)
  have hmid : ∀ t ∈ Set.Icc (0 : ℝ) 1, Qc c (fun i => (1 - t) * m₁ i + t * m₂ i) < 0 := by
    intro t ⟨ht0, ht1⟩
    set r := fun i => (1 - t) * m₁ i + t * m₂ i
    have hr0 : r 0 = ε := by dsimp [r, m₁, m₂, projEps]; ring
    have hr_sum : r 0 + r 1 + r 2 = 1 := by
      have h1 : m₁ 0 + m₁ 1 + m₁ 2 = 1 := by simpa [Fin.sum_univ_three] using hm₁_open.2
      have h2 : m₂ 0 + m₂ 1 + m₂ 2 = 1 := by simpa [Fin.sum_univ_three] using hm₂_open.2
      dsimp [r]
      rw [show (1 - t) * m₁ 0 + t * m₂ 0 + ((1 - t) * m₁ 1 + t * m₂ 1) + ((1 - t) * m₁ 2 + t * m₂ 2) =
        (1 - t) * (m₁ 0 + m₁ 1 + m₁ 2) + t * (m₂ 0 + m₂ 1 + m₂ 2) by ring, h1, h2]
      ring
    have hr12 : r 1 + r 2 = 1 - ε := by linarith
    have hcs : (1 - ε) ^ 2 / 2 ≤ r 1 ^ 2 + r 2 ^ 2 := by
      nlinarith [sq_nonneg (r 1 - r 2), hr12]
    unfold Qc
    rw [hr0]
    have hcmul : c * ((1 - ε) ^ 2 / 2) ≤ c * (r 1 ^ 2 + r 2 ^ 2) :=
      mul_le_mul_of_nonneg_left hcs hc0.le
    linarith [hε_small]
  exact hstep m₂ p₂ hm₂_open hp₂
    (fun t ht => by
      have hsym := hdown p₂ hp₂ hq₂ (by have : ε ≤ p₂ 0 / 2 := le_trans (min_le_left _ _) (min_le_right _ _); linarith [hp₂.1 0]) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      convert hsym using 2; ext i; ring)
    (hstep m₁ m₂ hm₁_open hm₂_open hmid
      (hstep p₁ m₁ hp₁ hm₁_open
        (hdown p₁ hp₁ hq₁ (by have : ε ≤ p₁ 0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _); linarith [hp₁.1 0]))
        hf₁))

/-- If `f_v` takes both strict signs on `int(Δ_3)` and every zero in `int(Δ_3)` lies on
    `Q_c = 0` (`c ∈ (0, 1)`), then `v(1, 2) + v(2, 1) = 0`. -/
private lemma beta12_zero_of_sign_change (v : Y × Y → ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hzero : ∀ p, inOpenSimplex p → qform v p = 0 → Qc c p = 0)
    (hpos : ∃ p, inOpenSimplex p ∧ 0 < qform v p)
    (hneg : ∃ p, inOpenSimplex p ∧ qform v p < 0) :
    v (1, 2) + v (2, 1) = 0 := by
  -- Step 1: Nudge p_+, p_- off the conic Q_c = 0 if needed.
  have hnudge_pos : ∃ p, inOpenSimplex p ∧ 0 < qform v p ∧ Qc c p ≠ 0 := by
    rcases hpos with ⟨p, hp, hfp⟩
    by_cases hq : Qc c p ≠ 0
    · exact ⟨p, hp, hfp, hq⟩
    · push_neg at hq
      let g : ℝ → ℝ := fun δ => qform v (normTriple (p 0 + δ) (p 1) (p 2))
      have hg0 : g 0 = qform v p := by
        dsimp [g]; congr 1; ext i; fin_cases i <;> dsimp [normTriple] <;>
          simp [show p 0 + p 1 + p 2 = 1 by simpa [Fin.sum_univ_three] using hp.2]
      have hg_cont : ContinuousAt g 0 := by
        have hs : p 0 + 0 + p 1 + p 2 ≠ 0 := by
          have := hp.2; simp only [Fin.sum_univ_three] at this; linarith
        refine (qform_continuous v).continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
        fin_cases i <;> dsimp [normTriple]
        · exact ContinuousAt.div (continuousAt_const.add continuousAt_id)
            (((continuousAt_const.add continuousAt_id).add continuousAt_const).add continuousAt_const) hs
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_const.add continuousAt_id).add continuousAt_const).add continuousAt_const) hs
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_const.add continuousAt_id).add continuousAt_const).add continuousAt_const) hs
      have hev : ∀ᶠ δ in nhds (0 : ℝ), 0 < g δ :=
        (isOpen_lt continuous_const continuous_id).mem_nhds (by rw [hg0]; exact hfp) |> hg_cont.eventually
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ₀, hδ₀, hδ⟩
      set δ := δ₀ / 2
      have hδp : 0 < δ := by dsimp [δ]; linarith
      have hfp' : 0 < g δ := hδ (by simp only [Real.dist_eq, sub_zero, abs_of_pos hδp]; dsimp [δ]; linarith)
      refine ⟨normTriple (p 0 + δ) (p 1) (p 2), normTriple_inOpen (by linarith [hp.1 0]) (hp.1 1) (hp.1 2), hfp', ?_⟩
      intro hq'
      have hqc := (Qc_eq_zero_iff (normTriple_inOpen (by linarith [hp.1 0]) (hp.1 1) (hp.1 2))).mp hq'
      have hqc0 := (Qc_eq_zero_iff hp).mp hq
      unfold Γ at hqc hqc0; dsimp [normTriple] at hqc
      have hden_eq : (p 0 + δ) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ 0 := by
        nlinarith [sq_pos_of_pos (hp.1 1), sq_pos_of_pos (hp.1 2)]
      have hsum : p 0 + δ + p 1 + p 2 ≠ 0 := by
        have := hp.2; simp only [Fin.sum_univ_three] at this; linarith
      have hclear : (p 0 + δ) ^ 2 / ((p 0 + δ) ^ 2 + p 1 ^ 2 + p 2 ^ 2) = c := by
        convert hqc using 1; field_simp
      rw [div_eq_iff hden_eq] at hclear
      rw [div_eq_iff (by nlinarith [sq_pos_of_pos (hp.1 1), sq_pos_of_pos (hp.1 2)])] at hqc0
      have hgt : (1 - c) * p 0 ^ 2 < (1 - c) * (p 0 + δ) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith [hp.1 0]) (sub_pos.mpr hc1)
      linarith
  have hnudge_neg : ∃ p, inOpenSimplex p ∧ qform v p < 0 ∧ Qc c p ≠ 0 := by
    rcases hneg with ⟨p, hp, hfp⟩
    by_cases hq : Qc c p ≠ 0
    · exact ⟨p, hp, hfp, hq⟩
    · push_neg at hq
      let g : ℝ → ℝ := fun δ => qform v (normTriple (p 0 + δ) (p 1) (p 2))
      have hg0 : g 0 = qform v p := by
        dsimp [g]; congr 1; ext i; fin_cases i <;> dsimp [normTriple] <;>
          simp [show p 0 + p 1 + p 2 = 1 by simpa [Fin.sum_univ_three] using hp.2]
      have hg_cont : ContinuousAt g 0 := by
        have hs : p 0 + 0 + p 1 + p 2 ≠ 0 := by
          have := hp.2; simp only [Fin.sum_univ_three] at this; linarith
        refine (qform_continuous v).continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
        fin_cases i <;> dsimp [normTriple]
        · exact ContinuousAt.div (continuousAt_const.add continuousAt_id)
            (((continuousAt_const.add continuousAt_id).add continuousAt_const).add continuousAt_const) hs
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_const.add continuousAt_id).add continuousAt_const).add continuousAt_const) hs
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_const.add continuousAt_id).add continuousAt_const).add continuousAt_const) hs
      have hev : ∀ᶠ δ in nhds (0 : ℝ), g δ < 0 :=
        (isOpen_lt continuous_id continuous_const).mem_nhds (by rw [hg0]; exact hfp) |> hg_cont.eventually
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ₀, hδ₀, hδ⟩
      set δ := δ₀ / 2
      have hδp : 0 < δ := by dsimp [δ]; linarith
      have hfp' : g δ < 0 := hδ (by simp only [Real.dist_eq, sub_zero, abs_of_pos hδp]; dsimp [δ]; linarith)
      refine ⟨normTriple (p 0 + δ) (p 1) (p 2), normTriple_inOpen (by linarith [hp.1 0]) (hp.1 1) (hp.1 2), hfp', ?_⟩
      intro hq'
      have hqc := (Qc_eq_zero_iff (normTriple_inOpen (by linarith [hp.1 0]) (hp.1 1) (hp.1 2))).mp hq'
      have hqc0 := (Qc_eq_zero_iff hp).mp hq
      unfold Γ at hqc hqc0; dsimp [normTriple] at hqc
      have hden_eq : (p 0 + δ) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ 0 := by
        nlinarith [sq_pos_of_pos (hp.1 1), sq_pos_of_pos (hp.1 2)]
      have hsum : p 0 + δ + p 1 + p 2 ≠ 0 := by
        have := hp.2; simp only [Fin.sum_univ_three] at this; linarith
      have hclear : (p 0 + δ) ^ 2 / ((p 0 + δ) ^ 2 + p 1 ^ 2 + p 2 ^ 2) = c := by
        convert hqc using 1; field_simp
      rw [div_eq_iff hden_eq] at hclear
      rw [div_eq_iff (by nlinarith [sq_pos_of_pos (hp.1 1), sq_pos_of_pos (hp.1 2)])] at hqc0
      have hgt : (1 - c) * p 0 ^ 2 < (1 - c) * (p 0 + δ) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith [hp.1 0]) (sub_pos.mpr hc1)
      linarith
  -- Step 2: Every point w(t) = normTriple(s*(1+t^2), 1-t^2, 2t) for t ∈ (0, 1) has f_v(w(t)) = 0.
  set s := Real.sqrt (c / (1 - c))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hc0 (sub_pos.mpr hc1))
  have hs_sq : s ^ 2 = c / (1 - c) := Real.sq_sqrt (div_nonneg hc0.le (sub_pos.mpr hc1).le)
  have hwt_zero : ∀ t : ℝ, 0 < t → t < 1 →
      qform v (normTriple (s * (1 + t ^ 2)) (1 - t ^ 2) (2 * t)) = 0 := by
    intro t ht0 ht1
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have h2t : 0 < 2 * t := by linarith
    have hs1t : 0 < s * (1 + t ^ 2) := by positivity
    -- Perturb s upward (Qc > 0) and downward (Qc < 0)
    have hsign_up : ∀ δ > 0, Qc c (normTriple ((s + δ) * (1 + t ^ 2)) (1 - t ^ 2) (2 * t)) > 0 := by
      intro δ hδ
      have hp' := normTriple_inOpen (show 0 < (s + δ) * (1 + t ^ 2) by positivity) h1t h2t
      unfold Qc; dsimp [normTriple]
      have hsum : 0 < (s + δ) * (1 + t ^ 2) + (1 - t ^ 2) + 2 * t := by positivity
      have : ((1 - c) * ((s + δ) * (1 + t ^ 2)) ^ 2 - c * ((1 - t ^ 2) ^ 2 + (2 * t) ^ 2)) =
          (1 - c) * (1 + t ^ 2) ^ 2 * ((s + δ) ^ 2 - s ^ 2) := by
        rw [hs_sq]; field_simp; ring
      have hpos_num : 0 < (1 - c) * ((s + δ) * (1 + t ^ 2)) ^ 2 - c * ((1 - t ^ 2) ^ 2 + (2 * t) ^ 2) := by
        rw [this]; exact mul_pos (by positivity) (by nlinarith)
      convert div_pos hpos_num (sq_pos_of_pos hsum) using 1; field_simp
    have hsign_dn : ∀ δ, 0 < δ → δ < s → Qc c (normTriple ((s - δ) * (1 + t ^ 2)) (1 - t ^ 2) (2 * t)) < 0 := by
      intro δ hδ hδs
      unfold Qc; dsimp [normTriple]
      have hsum : 0 < (s - δ) * (1 + t ^ 2) + (1 - t ^ 2) + 2 * t := by nlinarith
      have : ((1 - c) * ((s - δ) * (1 + t ^ 2)) ^ 2 - c * ((1 - t ^ 2) ^ 2 + (2 * t) ^ 2)) =
          (1 - c) * (1 + t ^ 2) ^ 2 * ((s - δ) ^ 2 - s ^ 2) := by
        rw [hs_sq]; field_simp; ring
      have hneg_num : (1 - c) * ((s - δ) * (1 + t ^ 2)) ^ 2 - c * ((1 - t ^ 2) ^ 2 + (2 * t) ^ 2) < 0 := by
        rw [this]; exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)
      convert div_neg_of_neg_of_pos hneg_num (sq_pos_of_pos hsum) using 1; field_simp
    rcases hnudge_pos with ⟨pp, hpp, hfpp, hqpp⟩
    rcases hnudge_neg with ⟨pn, hpn, hfpn, hqpn⟩
    -- Determine which side (Qc > 0 or Qc < 0) has f_v > 0 and f_v < 0.
    by_cases hcase : 0 < Qc c pp
    · have hqpn_neg : Qc c pn < 0 := by
        by_contra hge; push_neg at hge
        have hpos_pn := qform_sign_neg_of_Qc_pos v hc0 hc1 hzero hpp hpn hcase (lt_of_le_of_ne hge (Ne.symm hqpn)) hfpp
        linarith
      -- For every δ ∈ (0, s), f_v(s+δ) > 0 and f_v(s-δ) < 0!
      have hf_up : ∀ δ > 0, 0 < qform v (normTriple ((s + δ) * (1 + t ^ 2)) (1 - t ^ 2) (2 * t)) :=
        fun δ hδ => qform_sign_neg_of_Qc_pos v hc0 hc1 hzero hpp
          (normTriple_inOpen (by positivity) h1t h2t) hcase (hsign_up δ hδ) hfpp
      have hf_dn : ∀ δ, 0 < δ → δ < s → qform v (normTriple ((s - δ) * (1 + t ^ 2)) (1 - t ^ 2) (2 * t)) < 0 := by
        intro δ hδ hδs
        have h := qform_sign_pos_of_Qc_neg (fun ab => -v ab) hc0 hc1
          (fun p hp hz => hzero p hp (by unfold qform dot at hz ⊢; simp [mul_neg] at hz; exact hz))
          hpn (normTriple_inOpen (by nlinarith) h1t h2t) hqpn_neg (hsign_dn δ hδ hδs)
          (by unfold qform dot at hfpn ⊢; simp [mul_neg]; linarith)
        unfold qform dot at h ⊢; simp [mul_neg] at h; linarith
      let h : ℝ → ℝ := fun u => qform v (normTriple (u * (1 + t ^ 2)) (1 - t ^ 2) (2 * t))
      have hh_cont : ContinuousAt h s := by
        have hs' : s * (1 + t ^ 2) + (1 - t ^ 2) + 2 * t ≠ 0 := by positivity
        refine (qform_continuous v).continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
        fin_cases i <;> dsimp [normTriple]
        · exact ContinuousAt.div (continuousAt_id.mul continuousAt_const)
            (((continuousAt_id.mul continuousAt_const).add continuousAt_const).add continuousAt_const) hs'
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_id.mul continuousAt_const).add continuousAt_const).add continuousAt_const) hs'
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_id.mul continuousAt_const).add continuousAt_const).add continuousAt_const) hs'
      have hge0 : 0 ≤ h s := by
        by_contra hlt; push_neg at hlt
        have hlt' : h s ∈ Set.Iio (0 : ℝ) := hlt
        rcases Metric.eventually_nhds_iff.mp (hh_cont.eventually (isOpen_Iio.mem_nhds hlt'))
          with ⟨δ₀, hδ₀, hδ⟩
        have hneg_val : h (s + δ₀ / 2) < 0 :=
          hδ (show dist (s + δ₀ / 2) s < δ₀ by rw [Real.dist_eq, show s + δ₀ / 2 - s = δ₀ / 2 by ring, abs_of_pos (by linarith)]; linarith)
        linarith [hf_up (δ₀ / 2) (by linarith)]
      have hle0 : h s ≤ 0 := by
        by_contra hgt; push_neg at hgt
        have hgt' : h s ∈ Set.Ioi (0 : ℝ) := hgt
        rcases Metric.eventually_nhds_iff.mp (hh_cont.eventually (isOpen_Ioi.mem_nhds hgt'))
          with ⟨δ₀, hδ₀, hδ⟩
        set δ := min (δ₀ / 2) (s / 2)
        have hδp : 0 < δ := lt_min (by linarith) (by linarith)
        have hδs : δ < s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hpos_val : 0 < h (s - δ) :=
          hδ (show dist (s - δ) s < δ₀ by rw [Real.dist_eq, show s - δ - s = -δ by ring, abs_neg, abs_of_pos hδp]; linarith [min_le_left (δ₀ / 2) (s / 2)])
        linarith [hf_dn δ hδp hδs]
      linarith
    · have hqpp_neg : Qc c pp < 0 := lt_of_le_of_ne (not_lt.mp hcase) hqpp
      have hqpn_pos : 0 < Qc c pn := by
        by_contra hle; push_neg at hle
        have hpos_pn := qform_sign_pos_of_Qc_neg v hc0 hc1 hzero hpp hpn hqpp_neg (lt_of_le_of_ne hle hqpn) hfpp
        linarith
      have hf_up : ∀ δ > 0, qform v (normTriple ((s + δ) * (1 + t ^ 2)) (1 - t ^ 2) (2 * t)) < 0 := by
        intro δ hδ
        have h := qform_sign_neg_of_Qc_pos (fun ab => -v ab) hc0 hc1
          (fun p hp hz => hzero p hp (by unfold qform dot at hz ⊢; simp [mul_neg] at hz; exact hz))
          hpn (normTriple_inOpen (by positivity) h1t h2t) hqpn_pos (hsign_up δ hδ)
          (by unfold qform dot at hfpn ⊢; simp [mul_neg]; linarith)
        unfold qform dot at h ⊢; simp [mul_neg] at h; linarith
      have hf_dn : ∀ δ, 0 < δ → δ < s → 0 < qform v (normTriple ((s - δ) * (1 + t ^ 2)) (1 - t ^ 2) (2 * t)) :=
        fun δ hδ hδs => qform_sign_pos_of_Qc_neg v hc0 hc1 hzero hpp
          (normTriple_inOpen (by nlinarith) h1t h2t) hqpp_neg (hsign_dn δ hδ hδs) hfpp
      let h : ℝ → ℝ := fun u => qform v (normTriple (u * (1 + t ^ 2)) (1 - t ^ 2) (2 * t))
      have hh_cont : ContinuousAt h s := by
        have hs' : s * (1 + t ^ 2) + (1 - t ^ 2) + 2 * t ≠ 0 := by positivity
        refine (qform_continuous v).continuousAt.comp (continuousAt_pi.mpr fun i => ?_)
        fin_cases i <;> dsimp [normTriple]
        · exact ContinuousAt.div (continuousAt_id.mul continuousAt_const)
            (((continuousAt_id.mul continuousAt_const).add continuousAt_const).add continuousAt_const) hs'
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_id.mul continuousAt_const).add continuousAt_const).add continuousAt_const) hs'
        · exact ContinuousAt.div continuousAt_const
            (((continuousAt_id.mul continuousAt_const).add continuousAt_const).add continuousAt_const) hs'
      have hle0 : h s ≤ 0 := by
        by_contra hgt; push_neg at hgt
        have hgt' : h s ∈ Set.Ioi (0 : ℝ) := hgt
        rcases Metric.eventually_nhds_iff.mp (hh_cont.eventually (isOpen_Ioi.mem_nhds hgt'))
          with ⟨δ₀, hδ₀, hδ⟩
        have hpos_val : 0 < h (s + δ₀ / 2) :=
          hδ (show dist (s + δ₀ / 2) s < δ₀ by rw [Real.dist_eq, show s + δ₀ / 2 - s = δ₀ / 2 by ring, abs_of_pos (by linarith)]; linarith)
        linarith [hf_up (δ₀ / 2) (by linarith)]
      have hge0 : 0 ≤ h s := by
        by_contra hlt; push_neg at hlt
        have hlt' : h s ∈ Set.Iio (0 : ℝ) := hlt
        rcases Metric.eventually_nhds_iff.mp (hh_cont.eventually (isOpen_Iio.mem_nhds hlt'))
          with ⟨δ₀, hδ₀, hδ⟩
        set δ := min (δ₀ / 2) (s / 2)
        have hδp : 0 < δ := lt_min (by linarith) (by linarith)
        have hδs : δ < s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hneg_val : h (s - δ) < 0 :=
          hδ (show dist (s - δ) s < δ₀ by rw [Real.dist_eq, show s - δ - s = -δ by ring, abs_neg, abs_of_pos hδp]; linarith [min_le_left (δ₀ / 2) (s / 2)])
        linarith [hf_dn δ hδp hδs]
      linarith
  -- Step 3: Clear denominator in f_v(w(t)) = 0 and solve for β₁₂ = 0 using 5 points t ∈ {1/5, 2/5, 3/5, 4/5, 1/2}!
  have hpoly : ∀ t : ℝ, 0 < t → t < 1 →
      (v (0, 0) * s ^ 2 + v (1, 1) + (v (0, 1) + v (1, 0)) * s) +
      2 * ((v (0, 2) + v (2, 0)) * s + (v (1, 2) + v (2, 1))) * t +
      (2 * v (0, 0) * s ^ 2 - 2 * v (1, 1) + 4 * v (2, 2)) * t ^ 2 +
      2 * ((v (0, 2) + v (2, 0)) * s - (v (1, 2) + v (2, 1))) * t ^ 3 +
      (v (0, 0) * s ^ 2 + v (1, 1) - (v (0, 1) + v (1, 0)) * s) * t ^ 4 = 0 := by
    intro t ht0 ht1
    have h0 := (qform_normTriple_eq_zero_iff v (by positivity) (by nlinarith) (by linarith)).mp (hwt_zero t ht0 ht1)
    linarith
  have e1 := hpoly (1 / 5) (by norm_num) (by norm_num)
  have e2 := hpoly (2 / 5) (by norm_num) (by norm_num)
  have e3 := hpoly (3 / 5) (by norm_num) (by norm_num)
  have e4 := hpoly (4 / 5) (by norm_num) (by norm_num)
  have e5 := hpoly (1 / 2) (by norm_num) (by norm_num)
  norm_num at e1 e2 e3 e4 e5
  linarith [e1, e2, e3, e4, e5]

/-- Symmetric non-i.i.d. witness distribution `q* = ½ δ_{(1,2)} + ½ δ_{(2,1)} ∈ Δ_9`. -/
def qStar : Y × Y → ℝ
  | (1, 2) => 1 / 2
  | (2, 1) => 1 / 2
  | _ => 0

lemma qStar_inJointSimplex : inJointSimplex qStar := by
  refine ⟨fun ab => by rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> dsimp [qStar] <;> norm_num, ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, qStar]
  norm_num

lemma qStar_expect (V : Y × Y → ℝ) :
    (∑ ab : Y × Y, qStar ab * V ab) = (V (1, 2) + V (2, 1)) / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, qStar]
  ring

/-- **Main Theorem (Full Definition 5, `d = 1`, with arbitrary link function `ψ`):**
    There are NO `Γ̂ : Δ_9 → ℝ`, `V : ℝ → Y × Y → ℝ`, and `ψ : ℝ → ℝ` such that `V` identifies
    `Γ̂` on all of `Δ_9` (Definition 4) and `ψ(Γ̂(p²)) = Γ(p)` for all `p ∈ int(Δ_3)`.
    No continuity, differentiability, monotonicity, or injectivity is assumed on `Γ̂`, `V`, or `ψ`,
    and dropping the loss function makes this impossibility strictly stronger. -/
theorem no_indirect_identifiable_extension :
    ¬ ∃ (Γhat : (Y × Y → ℝ) → ℝ) (V : ℝ → Y × Y → ℝ) (ψ : ℝ → ℝ),
      (∀ p, inOpenSimplex p → ψ (Γhat (prodDist p)) = Γ p) ∧
      (∀ q, inJointSimplex q → ∀ r : ℝ, (∑ ab : Y × Y, q ab * V r ab) = 0 ↔ r = Γhat q) := by
  rintro ⟨Γhat, V, ψ, hext, hV⟩
  -- Step 1: Sequence p_k ∈ int(Δ_3) converging to p_∞ = (1/3, 1/3, 1/3) with pairwise distinct Γ(p_k).
  let pseq : ℕ → Y → ℝ := fun k => normTriple (1 / 3 + 1 / (4 * (k + 2 : ℝ)))
    (1 / 3 - 1 / (8 * (k + 2 : ℝ))) (1 / 3 - 1 / (8 * (k + 2 : ℝ)))
  have hpseq_open : ∀ k, inOpenSimplex (pseq k) := fun k => by
    have hk : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    apply normTriple_inOpen
    · positivity
    · have : 1 / (8 * (k + 2 : ℝ)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · have : 1 / (8 * (k + 2 : ℝ)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  have hpseq_q : ∀ k, inJointSimplex (prodDist (pseq k)) :=
    fun k => prodDist_inJointSimplex ⟨fun i => ((hpseq_open k).1 i).le, (hpseq_open k).2⟩
  let rseq : ℕ → ℝ := fun k => Γhat (prodDist (pseq k))
  have hrseq_inj : Function.Injective rseq := by
    intro i j hij
    have hg : Γ (pseq i) = Γ (pseq j) := by
      rw [← hext _ (hpseq_open i), ← hext _ (hpseq_open j)]
      exact congrArg ψ hij
    -- Γ(pseq k) is strictly decreasing in k!
    have hlt : ∀ a b : ℕ, a < b → Γ (pseq b) < Γ (pseq a) := by
      intro a b hab
      have ha : (0 : ℝ) < (a + 2 : ℝ) := by positivity
      have hb : (0 : ℝ) < (b + 2 : ℝ) := by positivity
      have hab' : (a + 2 : ℝ) < (b + 2 : ℝ) := by exact_mod_cast Nat.add_lt_add_right hab 2
      have hratio : ∀ k : ℕ, Γ (pseq k) =
          (1 / 3 + 1 / (4 * (k + 2 : ℝ))) ^ 2 /
          ((1 / 3 + 1 / (4 * (k + 2 : ℝ))) ^ 2 + 2 * (1 / 3 - 1 / (8 * (k + 2 : ℝ))) ^ 2) := by
        intro k
        unfold Γ; dsimp only [pseq, normTriple]
        have hs : (1 / 3 + 1 / (4 * (k + 2 : ℝ))) + (1 / 3 - 1 / (8 * (k + 2 : ℝ))) +
            (1 / 3 - 1 / (8 * (k + 2 : ℝ))) = 1 := by
          have hk' : (k + 2 : ℝ) ≠ 0 := by positivity
          field_simp; ring
        simp only [hs, div_one]; ring
      rw [hratio a, hratio b]
      set xa := 1 / (8 * (a + 2 : ℝ))
      set xb := 1 / (8 * (b + 2 : ℝ))
      have hxb_pos : 0 < xb := by positivity
      have hxb_lt : xb < xa := one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hxa_lt : xa ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [show 1 / 3 + 1 / (4 * (a + 2 : ℝ)) = 1 / 3 + 2 * xa by dsimp [xa]; field_simp; ring,
          show 1 / 3 + 1 / (4 * (b + 2 : ℝ)) = 1 / 3 + 2 * xb by dsimp [xb]; field_simp; ring,
          show 1 / 3 - 1 / (8 * (a + 2 : ℝ)) = 1 / 3 - xa by rfl,
          show 1 / 3 - 1 / (8 * (b + 2 : ℝ)) = 1 / 3 - xb by rfl]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hfactor : (1 / 3 + 2 * xa) ^ 2 * (1 / 3 - xb) ^ 2 -
          (1 / 3 + 2 * xb) ^ 2 * (1 / 3 - xa) ^ 2 =
          (xa - xb) * (2 / 9 + xa / 3 + xb / 3 - 4 * xa * xb) := by ring
      have hpos1 : 0 < 2 / 9 + xa / 3 + xb / 3 - 4 * xa * xb := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr hxb_lt) hpos1]
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hg (hlt i j h).ne'
    · exact h
    · exact absurd hg (hlt j i h).ne
  -- Step 2: Normalize V(rseq k) in L^∞ norm and extract convergent subsequence by compactness.
  have hv_ne : ∀ k, V (rseq k) ≠ 0 := by
    intro k hv0
    have hz : (∑ ab : Y × Y, prodDist (pseq (k + 1)) ab * V (rseq k) ab) = 0 := by
      simp [hv0]
    have heq : rseq k = rseq (k + 1) := (hV _ (hpseq_q (k + 1)) (rseq k)).mp hz
    have := hrseq_inj heq
    omega
  let nseq : ℕ → Y × Y → ℝ := fun k ab => V (rseq k) ab / ‖V (rseq k)‖
  have hnorm_pos : ∀ k, 0 < ‖V (rseq k)‖ := fun k => norm_pos_iff.mpr (hv_ne k)
  have hnseq_norm : ∀ k, ‖nseq k‖ = 1 := fun k => by
    have : nseq k = (‖V (rseq k)‖)⁻¹ • V (rseq k) := by ext ab; simp [nseq, div_eq_inv_mul]
    rw [this, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hnorm_pos k).ne']
  have hnseq_dot_iff : ∀ k q, inJointSimplex q → (dot q (nseq k) = 0 ↔ rseq k = Γhat q) := by
    intro k q hq
    have : dot q (nseq k) = (∑ ab : Y × Y, q ab * V (rseq k) ab) / ‖V (rseq k)‖ := by
      unfold dot; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro ab _; dsimp [nseq]; ring
    rw [this, div_eq_zero_iff]
    simp only [(hnorm_pos k).ne', or_false]
    exact hV q hq (rseq k)
  have hcomp : IsCompact (Metric.sphere (0 : Y × Y → ℝ) 1) := isCompact_sphere 0 1
  rcases hcomp.tendsto_subseq (fun k => by simpa [Metric.mem_sphere] using hnseq_norm k) with
    ⟨ninf, hninf_mem, φ, hφ_mono, hφ_tend⟩
  have hninf_norm : ‖ninf‖ = 1 := by simpa [Metric.mem_sphere] using hninf_mem
  have hninf_ne : ninf ≠ 0 := by intro h; rw [h, norm_zero] at hninf_norm; norm_num at hninf_norm
  -- pseq (φ k) → (1/3, 1/3, 1/3) so dot p∞² ninf = 0
  let pinf : Y → ℝ := fun _ => 1 / 3
  have hp_tend : Tendsto (fun k => prodDist (pseq (φ k))) atTop (𝓝 (prodDist pinf)) := by
    have h1 : ∀ i : Y, Tendsto (fun k => pseq (φ k) i) atTop (𝓝 (1 / 3 : ℝ)) := by
      intro i
      have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_atTop_mono (fun k => Nat.le_succ (φ k)) hφ_mono.tendsto_atTop)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using hcomp
      have hden1 : ∀ k : ℕ,
          (1 / 3 + 1 / (4 * ((φ k : ℝ) + 2))) +
          (1 / 3 - 1 / (8 * ((φ k : ℝ) + 2))) +
          (1 / 3 - 1 / (8 * ((φ k : ℝ) + 2))) = 1 := fun k => by
        have : (φ k : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      have hmul4 : Tendsto (fun k : ℕ => (1 / 3 : ℝ) + (1 / 4 : ℝ) * (1 / ((φ k : ℝ) + 2))) atTop (𝓝 (1 / 3 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hdiv)
      have hmul8 : Tendsto (fun k : ℕ => (1 / 3 : ℝ) - (1 / 8 : ℝ) * (1 / ((φ k : ℝ) + 2))) atTop (𝓝 (1 / 3 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub ((tendsto_const_nhds (x := (1 / 8 : ℝ))).mul hdiv)
      fin_cases i <;> dsimp [pseq, normTriple]
      · refine hmul4.congr fun k => ?_
        rw [hden1 k, div_one, one_div_mul_one_div]
      · refine hmul8.congr fun k => ?_
        rw [hden1 k, div_one, one_div_mul_one_div]
      · refine hmul8.congr fun k => ?_
        rw [hden1 k, div_one, one_div_mul_one_div]
    exact tendsto_pi_nhds.mpr fun ab => (h1 ab.1).mul (h1 ab.2)
  have hdot_lim : dot (prodDist pinf) ninf = 0 := by
    have hdot_tend : Tendsto (fun k => dot (prodDist (pseq (φ k))) (nseq (φ k))) atTop
        (𝓝 (dot (prodDist pinf) ninf)) := by
      unfold dot
      have hterm : ∀ ab : Y × Y, Tendsto (fun k => prodDist (pseq (φ k)) ab * nseq (φ k) ab) atTop
          (𝓝 (prodDist pinf ab * ninf ab)) :=
        fun ab => (tendsto_pi_nhds.mp hp_tend ab).mul (tendsto_pi_nhds.mp hφ_tend ab)
      induction (Finset.univ : Finset (Y × Y)) using Finset.cons_induction with
      | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact (hterm a).add ih
    have hzero_seq : ∀ k, dot (prodDist (pseq (φ k))) (nseq (φ k)) = 0 :=
      fun k => (hnseq_dot_iff (φ k) _ (hpseq_q (φ k))).mpr rfl
    exact tendsto_nhds_unique hdot_tend (by simp [hzero_seq])
  -- Since ninf ≠ 0 and ∑ ninf = 0, ninf has a strictly positive and a strictly negative entry!
  have hsum_ninf : ∑ ab : Y × Y, ninf ab = 0 := by
    have : dot (prodDist pinf) ninf = (1 / 9 : ℝ) * ∑ ab : Y × Y, ninf ab := by
      unfold dot prodDist pinf; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ab _; ring
    linarith
  have hex_pos : ∃ ab₁ : Y × Y, 0 < ninf ab₁ := by
    by_contra h; push_neg at h
    have hall0 : ∀ ab : Y × Y, ninf ab = 0 := by
      intro ab
      have hge : 0 ≤ ninf ab := by
        have hsum_eq : ninf ab + ∑ x ∈ Finset.univ.erase ab, ninf x = 0 := by
          rwa [Finset.add_sum_erase _ _ (Finset.mem_univ ab)]
        have hrest : ∑ x ∈ Finset.univ.erase ab, ninf x ≤ 0 :=
          Finset.sum_nonpos fun x _ => h x
        linarith
      exact le_antisymm (h ab) hge
    exact hninf_ne (funext hall0)
  have hex_neg : ∃ ab₂ : Y × Y, ninf ab₂ < 0 := by
    by_contra h; push_neg at h
    rcases hex_pos with ⟨ab₁, h1⟩
    have hpos_sum : 0 < ∑ ab : Y × Y, ninf ab :=
      Finset.sum_pos' (fun x _ => h x) ⟨ab₁, Finset.mem_univ ab₁, h1⟩
    linarith
  rcases hex_pos with ⟨ab₁, hab₁⟩
  rcases hex_neg with ⟨ab₂, hab₂⟩
  let va : Y × Y → ℝ := fun ab => if ab = ab₁ then 1 else 0
  let vb : Y × Y → ℝ := fun ab => if ab = ab₂ then 1 else 0
  have hva_q : inJointSimplex va := ⟨fun ab => by dsimp [va]; split_ifs <;> norm_num, by simp [va]⟩
  have hvb_q : inJointSimplex vb := ⟨fun ab => by dsimp [vb]; split_ifs <;> norm_num, by simp [vb]⟩
  -- Step 3: Eventually nseq(φ k) is strictly positive at va and strictly negative at vb.
  have hev_a : ∀ᶠ k in atTop, 0 < nseq (φ k) ab₁ :=
    (tendsto_pi_nhds.mp hφ_tend ab₁).eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hab₁)
  have hev_b : ∀ᶠ k in atTop, nseq (φ k) ab₂ < 0 :=
    (tendsto_pi_nhds.mp hφ_tend ab₂).eventually ((isOpen_lt continuous_id continuous_const).mem_nhds hab₂)
  rcases (Filter.eventually_atTop.mp (hev_a.and hev_b)) with ⟨K, hK⟩
  -- Crossing parameter t(k) ∈ (0, 1) on the segment [vb, va] ⊂ Δ_9.
  let tcross : ℕ → ℝ := fun k => -nseq (φ k) ab₂ / (nseq (φ k) ab₁ - nseq (φ k) ab₂)
  let xcross : ℕ → Y × Y → ℝ := fun k ab => (1 - tcross k) * vb ab + tcross k * va ab
  have ht_Ioo : ∀ k, K ≤ k → 0 < tcross k ∧ tcross k < 1 := by
    intro k hk
    have ⟨ha, hb⟩ := hK k hk
    have hden : 0 < nseq (φ k) ab₁ - nseq (φ k) ab₂ := by linarith
    exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  have hxc_q : ∀ k, K ≤ k → inJointSimplex (xcross k) := by
    intro k hk
    have ⟨ht0, ht1⟩ := ht_Ioo k hk
    refine ⟨fun ab => add_nonneg (mul_nonneg (by linarith) (hvb_q.1 ab)) (mul_nonneg ht0.le (hva_q.1 ab)), ?_⟩
    unfold xcross
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hvb_q.2, hva_q.2]; ring
  have hxc_zero : ∀ k, K ≤ k → dot (xcross k) (nseq (φ k)) = 0 := by
    intro k hk
    have ⟨ha, hb⟩ := hK k hk
    have hden : nseq (φ k) ab₁ - nseq (φ k) ab₂ ≠ 0 := by linarith
    have hda : dot va (nseq (φ k)) = nseq (φ k) ab₁ := by unfold dot va; simp
    have hdb : dot vb (nseq (φ k)) = nseq (φ k) ab₂ := by unfold dot vb; simp
    have hlin : dot (xcross k) (nseq (φ k)) = (1 - tcross k) * dot vb (nseq (φ k)) + tcross k * dot va (nseq (φ k)) := by
      unfold dot xcross; simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin, hda, hdb]; dsimp [tcross]; field_simp; ring
  -- Order separation: for i, j ≥ K with tcross i < tcross j, dot (pseq (φ i))² (nseq (φ j)) < 0!
  have hsep_lt : ∀ i j, K ≤ i → K ≤ j → tcross i < tcross j →
      qform (nseq (φ j)) (pseq (φ i)) < 0 := by
    intro i j hi hj hlt
    have ⟨haj, hbj⟩ := hK j hj
    have hxc_neg : dot (xcross i) (nseq (φ j)) < 0 := by
      have hda : dot va (nseq (φ j)) = nseq (φ j) ab₁ := by unfold dot va; simp
      have hdb : dot vb (nseq (φ j)) = nseq (φ j) ab₂ := by unfold dot vb; simp
      have hlin : dot (xcross i) (nseq (φ j)) =
          (1 - tcross i) * dot vb (nseq (φ j)) + tcross i * dot va (nseq (φ j)) := by
        unfold dot xcross; simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, hda, hdb]
      have hden : 0 < nseq (φ j) ab₁ - nseq (φ j) ab₂ := by linarith
      have hj0 : (1 - tcross j) * nseq (φ j) ab₂ + tcross j * nseq (φ j) ab₁ = 0 := by
        dsimp [tcross]; field_simp; ring
      nlinarith
    -- Segment from xcross i to prodDist (pseq (φ i)) stays in H_{φ i} ∩ Δ_9, disjoint from H_{φ j}!
    by_contra hge; push_neg at hge
    let g : ℝ → ℝ := fun u => dot (fun ab => (1 - u) * xcross i ab + u * prodDist (pseq (φ i)) ab) (nseq (φ j))
    have hg_cont : Continuous g := by
      dsimp only [g]; unfold dot
      have hterm : ∀ ab : Y × Y, Continuous (fun u : ℝ =>
          ((1 - u) * xcross i ab + u * prodDist (pseq (φ i)) ab) * nseq (φ j) ab) := fun ab =>
        (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).mul continuous_const
      induction (Finset.univ : Finset (Y × Y)) using Finset.cons_induction with
      | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
      | cons a s ha ih => simp only [Finset.sum_cons]; exact (hterm a).add ih
    rcases intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hg_cont.continuousOn
      ⟨by dsimp [g]; simpa using hxc_neg.le, by dsimp [g]; simpa [qform] using hge⟩ with ⟨u, hu, hgu⟩
    set qmid := fun ab => (1 - u) * xcross i ab + u * prodDist (pseq (φ i)) ab
    have hqmid_q : inJointSimplex qmid := by
      refine ⟨fun ab => add_nonneg (mul_nonneg (by linarith [hu.2]) ((hxc_q i hi).1 ab))
        (mul_nonneg hu.1 ((hpseq_q (φ i)).1 ab)), ?_⟩
      dsimp [qmid]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (hxc_q i hi).2, (hpseq_q (φ i)).2]; ring
    have hqmid_i : dot qmid (nseq (φ i)) = 0 := by
      have : dot qmid (nseq (φ i)) = (1 - u) * dot (xcross i) (nseq (φ i)) + u * dot (prodDist (pseq (φ i))) (nseq (φ i)) := by
        unfold dot; dsimp [qmid]; simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [this, hxc_zero i hi, (hnseq_dot_iff (φ i) _ (hpseq_q (φ i))).mpr rfl]; ring
    have heq_r : rseq (φ i) = rseq (φ j) :=
      ((hnseq_dot_iff (φ i) qmid hqmid_q).mp hqmid_i).trans
      ((hnseq_dot_iff (φ j) qmid hqmid_q).mp hgu).symm
    have hne_ij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
    exact hne_ij (hφ_mono.injective (hrseq_inj heq_r))
  have hsep_gt : ∀ i j, K ≤ i → K ≤ j → tcross j < tcross i →
      0 < qform (nseq (φ j)) (pseq (φ i)) := by
    intro i j hi hj hlt
    have ⟨haj, hbj⟩ := hK j hj
    have hxc_pos : 0 < dot (xcross i) (nseq (φ j)) := by
      have hda : dot va (nseq (φ j)) = nseq (φ j) ab₁ := by unfold dot va; simp
      have hdb : dot vb (nseq (φ j)) = nseq (φ j) ab₂ := by unfold dot vb; simp
      have hlin : dot (xcross i) (nseq (φ j)) =
          (1 - tcross i) * dot vb (nseq (φ j)) + tcross i * dot va (nseq (φ j)) := by
        unfold dot xcross; simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, hda, hdb]
      have hden : 0 < nseq (φ j) ab₁ - nseq (φ j) ab₂ := by linarith
      have hj0 : (1 - tcross j) * nseq (φ j) ab₂ + tcross j * nseq (φ j) ab₁ = 0 := by
        dsimp [tcross]; field_simp; ring
      nlinarith
    by_contra hle; push_neg at hle
    let g : ℝ → ℝ := fun u => dot (fun ab => (1 - u) * xcross i ab + u * prodDist (pseq (φ i)) ab) (nseq (φ j))
    have hg_cont : Continuous g := by
      dsimp only [g]; unfold dot
      have hterm : ∀ ab : Y × Y, Continuous (fun u : ℝ =>
          ((1 - u) * xcross i ab + u * prodDist (pseq (φ i)) ab) * nseq (φ j) ab) := fun ab =>
        (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).mul continuous_const
      induction (Finset.univ : Finset (Y × Y)) using Finset.cons_induction with
      | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
      | cons a s ha ih => simp only [Finset.sum_cons]; exact (hterm a).add ih
    rcases intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hg_cont.continuousOn
      ⟨by dsimp [g]; simpa [qform] using hle, by dsimp [g]; simpa using hxc_pos.le⟩ with ⟨u, hu, hgu⟩
    set qmid := fun ab => (1 - u) * xcross i ab + u * prodDist (pseq (φ i)) ab
    have hqmid_q : inJointSimplex qmid := by
      refine ⟨fun ab => add_nonneg (mul_nonneg (by linarith [hu.2]) ((hxc_q i hi).1 ab))
        (mul_nonneg hu.1 ((hpseq_q (φ i)).1 ab)), ?_⟩
      dsimp [qmid]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (hxc_q i hi).2, (hpseq_q (φ i)).2]; ring
    have hqmid_i : dot qmid (nseq (φ i)) = 0 := by
      have : dot qmid (nseq (φ i)) = (1 - u) * dot (xcross i) (nseq (φ i)) + u * dot (prodDist (pseq (φ i))) (nseq (φ i)) := by
        unfold dot; dsimp [qmid]; simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [this, hxc_zero i hi, (hnseq_dot_iff (φ i) _ (hpseq_q (φ i))).mpr rfl]; ring
    have heq_r : rseq (φ i) = rseq (φ j) :=
      ((hnseq_dot_iff (φ i) qmid hqmid_q).mp hqmid_i).trans
      ((hnseq_dot_iff (φ j) qmid hqmid_q).mp hgu).symm
    have hne_ij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
    exact hne_ij (hφ_mono.injective (hrseq_inj heq_r))
  -- The 4 crossing parameters tcross(K), ..., tcross(K+3) are pairwise distinct!
  have ht_inj : ∀ i j, K ≤ i → K ≤ j → tcross i = tcross j → i = j := by
    intro i j hi hj heq
    have hx_eq : xcross i = xcross j := by ext ab; simp [xcross, heq]
    have h1 : rseq (φ i) = Γhat (xcross i) := (hnseq_dot_iff (φ i) _ (hxc_q i hi)).mp (hxc_zero i hi)
    have h2 : rseq (φ j) = Γhat (xcross i) := by rw [hx_eq]; exact (hnseq_dot_iff (φ j) _ (hxc_q j hj)).mp (hxc_zero j hj)
    exact hφ_mono.injective (hrseq_inj (h1.trans h2.symm))
  -- Sort the 4 indices K, K+1, K+2, K+3 by tcross using Finset.exists_min_image!
  have h4 : ∃ k₁ k₂ k₃ k₄, K ≤ k₁ ∧ K ≤ k₂ ∧ K ≤ k₃ ∧ K ≤ k₄ ∧
      tcross k₁ < tcross k₂ ∧ tcross k₂ < tcross k₃ ∧ tcross k₃ < tcross k₄ := by
    let s0 : Finset ℕ := {K, K + 1, K + 2, K + 3}
    have hs0_ge : ∀ x ∈ s0, K ≤ x := by intro x hx; simp [s0] at hx; omega
    have hs0_ne : s0.Nonempty := ⟨K, by simp [s0]⟩
    rcases Finset.exists_min_image s0 tcross hs0_ne with ⟨k₁, hk₁s, hk₁min⟩
    let s1 := s0.erase k₁
    have hs1_ne : s1.Nonempty := by
      have hcard : s0.card = 4 := by simp [s0, Finset.card_insert_of_notMem]
      exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk₁s, hcard]; omega)
    rcases Finset.exists_min_image s1 tcross hs1_ne with ⟨k₂, hk₂s, hk₂min⟩
    let s2 := s1.erase k₂
    have hs2_ne : s2.Nonempty := by
      have hcard : s0.card = 4 := by simp [s0, Finset.card_insert_of_notMem]
      exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk₂s, Finset.card_erase_of_mem hk₁s, hcard]; omega)
    rcases Finset.exists_min_image s2 tcross hs2_ne with ⟨k₃, hk₃s, hk₃min⟩
    let s3 := s2.erase k₃
    have hs3_ne : s3.Nonempty := by
      have hcard : s0.card = 4 := by simp [s0, Finset.card_insert_of_notMem]
      exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hk₃s, Finset.card_erase_of_mem hk₂s, Finset.card_erase_of_mem hk₁s, hcard]; omega)
    rcases hs3_ne with ⟨k₄, hk₄s⟩
    have hk₂_0 : k₂ ∈ s0 := Finset.mem_of_mem_erase hk₂s
    have hk₃_1 : k₃ ∈ s1 := Finset.mem_of_mem_erase hk₃s
    have hk₃_0 : k₃ ∈ s0 := Finset.mem_of_mem_erase hk₃_1
    have hk₄_2 : k₄ ∈ s2 := Finset.mem_of_mem_erase hk₄s
    have hk₄_1 : k₄ ∈ s1 := Finset.mem_of_mem_erase hk₄_2
    have hk₄_0 : k₄ ∈ s0 := Finset.mem_of_mem_erase hk₄_1
    refine ⟨k₁, k₂, k₃, k₄, hs0_ge _ hk₁s, hs0_ge _ hk₂_0, hs0_ge _ hk₃_0, hs0_ge _ hk₄_0, ?_, ?_, ?_⟩
    · exact lt_of_le_of_ne (hk₁min k₂ hk₂_0) fun heq =>
        (Finset.ne_of_mem_erase hk₂s).symm (ht_inj _ _ (hs0_ge _ hk₁s) (hs0_ge _ hk₂_0) heq)
    · exact lt_of_le_of_ne (hk₂min k₃ hk₃_1) fun heq =>
        (Finset.ne_of_mem_erase hk₃s).symm (ht_inj _ _ (hs0_ge _ hk₂_0) (hs0_ge _ hk₃_0) heq)
    · exact lt_of_le_of_ne (hk₃min k₄ hk₄_2) fun heq =>
        (Finset.ne_of_mem_erase hk₄s).symm (ht_inj _ _ (hs0_ge _ hk₃_0) (hs0_ge _ hk₄_0) heq)
  rcases h4 with ⟨k₁, k₂, k₃, k₄, hk₁, hk₂, hk₃, hk₄, ht12, ht23, ht34⟩
  -- Step 4: Both nseq(φ k₂) and nseq(φ k₃) change sign on int(Δ_3), so both vanish at qStar!
  have hzero_of_n : ∀ j, ∀ p, inOpenSimplex p → qform (nseq (φ j)) p = 0 →
      Qc (Γ (pseq (φ j))) p = 0 := by
    intro j p hp hz
    have hq := prodDist_inJointSimplex ⟨fun i => (hp.1 i).le, hp.2⟩
    have hr := (hnseq_dot_iff (φ j) _ hq).mp hz
    have hgp : Γ p = Γ (pseq (φ j)) := by
      rw [← hext p hp, ← hext (pseq (φ j)) (hpseq_open (φ j))]
      exact congrArg ψ hr.symm
    exact (Qc_eq_zero_iff hp).mpr hgp
  have hb2 : nseq (φ k₂) (1, 2) + nseq (φ k₂) (2, 1) = 0 :=
    beta12_zero_of_sign_change (nseq (φ k₂))
      (gamma_mem_Ioo_of_open (hpseq_open (φ k₂))).1
      (gamma_mem_Ioo_of_open (hpseq_open (φ k₂))).2
      (hzero_of_n k₂)
      ⟨pseq (φ k₄), hpseq_open (φ k₄), hsep_gt k₄ k₂ hk₄ hk₂ (by linarith)⟩
      ⟨pseq (φ k₁), hpseq_open (φ k₁), hsep_lt k₁ k₂ hk₁ hk₂ ht12⟩
  have hb3 : nseq (φ k₃) (1, 2) + nseq (φ k₃) (2, 1) = 0 :=
    beta12_zero_of_sign_change (nseq (φ k₃))
      (gamma_mem_Ioo_of_open (hpseq_open (φ k₃))).1
      (gamma_mem_Ioo_of_open (hpseq_open (φ k₃))).2
      (hzero_of_n k₃)
      ⟨pseq (φ k₄), hpseq_open (φ k₄), hsep_gt k₄ k₃ hk₄ hk₃ ht34⟩
      ⟨pseq (φ k₁), hpseq_open (φ k₁), hsep_lt k₁ k₃ hk₁ hk₃ (by linarith)⟩
  -- Step 5: Contradiction at qStar!
  have hr2 : rseq (φ k₂) = Γhat qStar :=
    (hnseq_dot_iff (φ k₂) qStar qStar_inJointSimplex).mp (by unfold dot; rw [qStar_expect, hb2]; norm_num)
  have hr3 : rseq (φ k₃) = Γhat qStar :=
    (hnseq_dot_iff (φ k₃) qStar qStar_inJointSimplex).mp (by unfold dot; rw [qStar_expect, hb3]; norm_num)
  have : k₂ = k₃ := hφ_mono.injective (hrseq_inj (hr2.trans hr3.symm))
  subst this
  exact lt_irrefl _ ht23

/-- **Corollary (Direct case, `ψ = id`):** No 1-identifiable extension `Γ' : Δ_9 → ℝ`
    agrees with `Γ` on `int(Δ_3)²`. -/
theorem no_identifiable_extension :
    ¬ ∃ (Γ' : (Y × Y → ℝ) → ℝ) (V : ℝ → Y × Y → ℝ),
      (∀ p, inOpenSimplex p → Γ' (prodDist p) = Γ p) ∧
      (∀ q, inJointSimplex q → ∀ r : ℝ, (∑ ab : Y × Y, q ab * V r ab) = 0 ↔ r = Γ' q) := by
  rintro ⟨Γ', V, hext, hV⟩
  exact no_indirect_identifiable_extension ⟨Γ', V, id, hext, hV⟩

end MultiObsExtension

#print axioms MultiObsExtension.gamma_directly_elicitable_2
#print axioms MultiObsExtension.gamma_identifiable_2
#print axioms MultiObsExtension.no_indirect_identifiable_extension
#print axioms MultiObsExtension.no_identifiable_extension
