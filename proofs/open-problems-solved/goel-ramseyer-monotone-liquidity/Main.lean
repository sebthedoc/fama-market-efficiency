import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A. Goel and G. Ramseyer, "Continuous Credit Networks and Layer 2 Blockchains: Monotonicity and
Sampling" (EC 2020, arXiv 2004.06167v3), Conjecture 5.1: "For any pair of vertices (w, z) in V x V,
increasing c(w, z) in G should not decrease the liquidity of tau with respect to pi."
Here: a network of 8 nodes and a payment for which it does.
-/

open MeasureTheory

namespace PaymentNetwork

section PartA
open Finset

section Definitions
variable {V : Type} [Fintype V] [DecidableEq V]

/-- An escrow configuration: `w u v` is what `u` owns of the edge `uv`. -/
def IsConfig (c w : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ w u v) ∧ ∀ u v, w u v + w v u = c u v

/-- What each node other than `r` owns in all. -/
def holdings (r : V) (w : V → V → ℝ) : {u : V // u ≠ r} → ℝ :=
  fun u => ∑ v, w u v

/-- A flow of `k` units from `x` to `y`, written as net flow on each edge. -/
def IsFlow (x y : V) (k : ℝ) (f : V → V → ℝ) : Prop :=
  (∀ u v, f v u = - f u v) ∧
  ∀ u, ∑ v, f u v = if u = x then k else if u = y then -k else 0

/-- The payment of `k` from `x` to `y` succeeds in `w`. -/
def Succeeds (w : V → V → ℝ) (x y : V) (k : ℝ) : Prop :=
  ∃ f, IsFlow x y k f ∧ ∀ u v, f u v ≤ w u v

def states (c : V → V → ℝ) (r : V) : Set ({u : V // u ≠ r} → ℝ) :=
  {z | ∃ w, IsConfig c w ∧ holdings r w = z}

def successStates (c : V → V → ℝ) (r x y : V) (k : ℝ) : Set ({u : V // u ≠ r} → ℝ) :=
  {z | ∃ w, IsConfig c w ∧ holdings r w = z ∧ Succeeds w x y k}

/-- The liquidity: the share of the states in which the payment succeeds. -/
noncomputable def liquidity (c : V → V → ℝ) (r x y : V) (k : ℝ) : ℝ :=
  (volume (successStates c r x y k)).toReal / (volume (states c r)).toReal

def pay (r x y : V) (k : ℝ) : {u : V // u ≠ r} → ℝ :=
  fun u => if (u : V) = x then k else if (u : V) = y then -k else 0

omit [DecidableEq V] in
lemma antisymm_sum (f : V → V → ℝ) (h : ∀ u v, f v u = - f u v) :
    ∑ u, ∑ v, f u v = 0 := by
  have h1 : ∑ u, ∑ v, f u v = ∑ u, ∑ v, f v u := Finset.sum_comm
  have h2 : ∑ u, ∑ v, f v u = - ∑ u, ∑ v, f u v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => h u v
  linarith

lemma pay_sum {x y : V} (hxy : x ≠ y) (k : ℝ) :
    ∑ u, (if u = x then k else if u = y then -k else 0) = 0 := by
  have : ∀ u : V, (if u = x then k else if u = y then -k else 0)
      = (if u = x then k else 0) + (if u = y then -k else 0) := by
    intro u
    by_cases h1 : u = x
    · subst h1; simp [hxy]
    · simp [h1]
  simp [this, Finset.sum_add_distrib]

/-- Two functions with sum zero that agree off `r` agree at `r`. -/
lemma eq_at_root {r : V} (F G : V → ℝ) (hF : ∑ u, F u = 0) (hG : ∑ u, G u = 0)
    (h : ∀ u, u ≠ r → F u = G u) : ∀ u, F u = G u := by
  intro u
  by_cases hu : u = r
  · subst hu
    have h1 := Finset.add_sum_erase univ F (mem_univ u)
    have h2 := Finset.add_sum_erase univ G (mem_univ u)
    have h3 : ∑ v ∈ univ.erase u, F v = ∑ v ∈ univ.erase u, G v :=
      Finset.sum_congr rfl fun v hv => h v (Finset.ne_of_mem_erase hv)
    linarith
  · exact h u hu

/-- Success depends only on the holdings. -/
theorem success_depends_on_holdings {c w w' : V → V → ℝ} {r x y : V} {k : ℝ}
    (hw : IsConfig c w) (hw' : IsConfig c w') (hh : holdings r w = holdings r w')
    (hs : Succeeds w x y k) : Succeeds w' x y k := by
  obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := hs
  have hanti : ∀ u v, (w' v u - w v u) = -(w' u v - w u v) := by
    intro u v
    have := hw.2 u v
    have := hw'.2 u v
    linarith
  have hz : ∀ u, ∑ v, (w' u v - w u v) = 0 := by
    refine eq_at_root (r := r) (fun u => ∑ v, (w' u v - w u v)) (fun _ => 0)
      (antisymm_sum _ hanti) (by simp) ?_
    intro u hu
    have := congrFun hh ⟨u, hu⟩
    simp only [holdings] at this
    simp only [Finset.sum_sub_distrib]
    linarith
  refine ⟨fun u v => f u v + (w' u v - w u v), ⟨?_, ?_⟩, ?_⟩
  · intro u v
    have := hf1 u v
    have := hanti u v
    linarith
  · intro u
    rw [Finset.sum_add_distrib, hz u, add_zero, hf2 u]
  · intro u v
    have := hf3 u v
    linarith

theorem mem_successStates {c : V → V → ℝ} {r x y : V} (hxy : x ≠ y) {k : ℝ}
    {z : {u : V // u ≠ r} → ℝ} :
    z ∈ successStates c r x y k ↔ z ∈ states c r ∧ z - pay r x y k ∈ states c r := by
  constructor
  · rintro ⟨w, hw, hz, f, ⟨hf1, hf2⟩, hf3⟩
    refine ⟨⟨w, hw, hz⟩, fun u v => w u v - f u v, ⟨?_, ?_⟩, ?_⟩
    · intro u v
      have := hf3 u v
      linarith
    · intro u v
      have := hf1 u v
      have := hw.2 u v
      linarith
    · ext u
      rw [← hz]
      simp only [holdings, Finset.sum_sub_distrib, hf2, Pi.sub_apply, pay]
  · rintro ⟨⟨w, hw, hz⟩, w', hw', hz'⟩
    refine ⟨w, hw, hz, fun u v => w u v - w' u v, ⟨?_, ?_⟩, ?_⟩
    · intro u v
      have := hw.2 u v
      have := hw'.2 u v
      linarith
    · refine eq_at_root (r := r) (fun u => ∑ v, (w u v - w' u v)) _
        (antisymm_sum _ ?_) (pay_sum hxy k) ?_
      · intro u v
        have := hw.2 u v
        have := hw'.2 u v
        linarith
      · intro u hu
        have h1 := congrFun hz ⟨u, hu⟩
        have h2 := congrFun hz' ⟨u, hu⟩
        simp only [holdings, Pi.sub_apply, pay] at h1 h2
        simp only [Finset.sum_sub_distrib]
        linarith
    · intro u v
      have := hw'.1 u v
      linarith

end Definitions

/-! The network: 0 = x, 1 = y, 2 = s1, 3 = s2, 4 = t1, 5 = t2, 6 = a, 7 = b. -/

/-- The capacities; `T` is the capacity of the edge between 6 and 7. -/
def cap (T : ℝ) : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 5, 5],
    ![1, 0, 0, 0, 0, 0, 5, 5],
    ![0, 1, 0, 0, 0, 0, 5, 5],
    ![0, 1, 0, 0, 0, 0, 5, 5],
    ![0, 0, 5, 5, 5, 5, 0, T],
    ![0, 0, 5, 5, 5, 5, T, 0]]

abbrev St := {u : Fin 8 // u ≠ 7} → ℝ

/-- What is left of the difference after the outer edges have done what they can. -/
noncomputable def P (p δ : ℝ) : ℝ := max 0 (|δ| - (1 - |p|))
def C : Set (ℝ × ℝ × ℝ) := {t | |t.1| ≤ 1 ∧ |t.2.1| + P t.1 t.2.2 ≤ 10}
noncomputable def m (t : ℝ × ℝ × ℝ) : ℝ := max |t.2.1| (P t.1 t.2.2)

abbrev E := ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × ℝ

def ZE (T : ℝ) : Set E :=
  {e | (e.1.1 ∈ C ∧ e.1.2 ∈ C) ∧ 2 * |e.2| ≤ 20 + T - (m e.1.1 + m e.1.2)}

lemma pair_forward {p y₁ y₂ γ₁ γ₂ : ℝ} (h1 : |γ₁| ≤ 1/2) (h2 : |γ₂| ≤ 1/2)
    (hp : γ₁ + γ₂ = p) (hr1 : |y₁ + γ₁| ≤ 5) (hr2 : |y₂ + γ₂| ≤ 5) :
    (p, y₁ + y₂ + p, y₁ - y₂) ∈ C ∧
      m (p, y₁ + y₂ + p, y₁ - y₂) ≤ |y₁ + γ₁| + |y₂ + γ₂| := by
  have hP : P p (y₁ - y₂) ≤ |(y₁ + γ₁) - (y₂ + γ₂)| := by
    unfold P
    refine max_le (abs_nonneg _) ?_
    have hg : |γ₁ - γ₂| ≤ 1 - |p| := by
      rw [abs_le] at *
      rcases abs_cases p with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> constructor <;> linarith
    have := abs_sub_abs_le_abs_sub (y₁ - y₂) (-(γ₁ - γ₂))
    rw [abs_neg] at this
    have e : y₁ - y₂ - -(γ₁ - γ₂) = (y₁ + γ₁) - (y₂ + γ₂) := by ring
    rw [e] at this
    linarith
  have hs : y₁ + y₂ + p = (y₁ + γ₁) + (y₂ + γ₂) := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only
    rw [abs_le] at *
    constructor <;> linarith
  · simp only
    rw [hs]
    rcases abs_cases ((y₁ + γ₁) + (y₂ + γ₂)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases ((y₁ + γ₁) - (y₂ + γ₂)) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rw [h'] at hP <;> rw [h] <;> rw [abs_le] at hr1 hr2 <;> linarith
  · unfold m
    simp only
    refine max_le ?_ ?_
    · rw [hs]; exact abs_add_le _ _
    · exact hP.trans (abs_sub _ _)

lemma pair_backward {p y₁ y₂ : ℝ} (h : (p, y₁ + y₂ + p, y₁ - y₂) ∈ C) :
    ∃ γ₁ γ₂ : ℝ, |γ₁| ≤ 1/2 ∧ |γ₂| ≤ 1/2 ∧ γ₁ + γ₂ = p ∧ |y₁ + γ₁| ≤ 5 ∧ |y₂ + γ₂| ≤ 5 ∧
      |y₁ + γ₁| + |y₂ + γ₂| ≤ m (p, y₁ + y₂ + p, y₁ - y₂) := by
  obtain ⟨hp, hs⟩ := h
  simp only at hp hs
  -- the shift of the difference
  obtain ⟨g, hg, hgP⟩ : ∃ g : ℝ, |g| ≤ 1 - |p| ∧ |y₁ - y₂ + g| ≤ P p (y₁ - y₂) := by
    unfold P
    by_cases hd : |y₁ - y₂| ≤ 1 - |p|
    · exact ⟨-(y₁ - y₂), by rwa [abs_neg], by simp⟩
    · push Not at hd
      have h0 : 0 ≤ 1 - |p| := by linarith
      rcases abs_cases (y₁ - y₂) with ⟨h, h'⟩ | ⟨h, h'⟩
      · refine ⟨-(1 - |p|), by rw [abs_neg, abs_of_nonneg h0], le_max_of_le_right ?_⟩
        rw [h] at hd ⊢
        rw [abs_of_nonneg (by linarith)]
        linarith
      · refine ⟨1 - |p|, by rw [abs_of_nonneg h0], le_max_of_le_right ?_⟩
        rw [h] at hd ⊢
        rw [abs_of_nonpos (by linarith)]
        linarith
  have e1 : y₁ + (p + g) / 2 = ((y₁ + y₂ + p) + (y₁ - y₂ + g)) / 2 := by ring
  have e2 : y₂ + (p - g) / 2 = ((y₁ + y₂ + p) - (y₁ - y₂ + g)) / 2 := by ring
  have hm : ∀ A B : ℝ, |(A + B) / 2| + |(A - B) / 2| ≤ max |A| |B| := by
    intro A B
    rcases abs_cases ((A + B) / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases abs_cases ((A - B) / 2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h']
    · exact le_max_of_le_left (by linarith [le_abs_self A])
    · exact le_max_of_le_right (by linarith [le_abs_self B])
    · exact le_max_of_le_right (by linarith [neg_abs_le B])
    · exact le_max_of_le_left (by linarith [neg_abs_le A])
  refine ⟨(p + g) / 2, (p - g) / 2, ?_, ?_, by ring, ?_, ?_, ?_⟩
  · rw [abs_le] at hg ⊢
    constructor <;> linarith [le_abs_self p, neg_abs_le p]
  · rw [abs_le] at hg ⊢
    constructor <;> linarith [le_abs_self p, neg_abs_le p]
  · rw [e1, abs_le]
    have a1 := le_abs_self (y₁ + y₂ + p)
    have a2 := neg_abs_le (y₁ + y₂ + p)
    have a3 := le_abs_self (y₁ - y₂ + g)
    have a4 := neg_abs_le (y₁ - y₂ + g)
    constructor <;> linarith
  · rw [e2, abs_le]
    have a1 := le_abs_self (y₁ + y₂ + p)
    have a2 := neg_abs_le (y₁ + y₂ + p)
    have a3 := le_abs_self (y₁ - y₂ + g)
    have a4 := neg_abs_le (y₁ - y₂ + g)
    constructor <;> linarith
  · rw [e1, e2]
    exact (hm _ _).trans (max_le_max le_rfl hgP)

/-- The coordinates, as a linear equivalence. -/
noncomputable def A : St ≃ₗ[ℝ] E where
  toFun z :=
    (((z ⟨0, by decide⟩, z ⟨2, by decide⟩ + z ⟨3, by decide⟩ + z ⟨0, by decide⟩,
        z ⟨2, by decide⟩ - z ⟨3, by decide⟩),
      (z ⟨1, by decide⟩, z ⟨4, by decide⟩ + z ⟨5, by decide⟩ + z ⟨1, by decide⟩,
        z ⟨4, by decide⟩ - z ⟨5, by decide⟩)),
      z ⟨6, by decide⟩ + (z ⟨2, by decide⟩ + z ⟨3, by decide⟩ + z ⟨0, by decide⟩
        + (z ⟨4, by decide⟩ + z ⟨5, by decide⟩ + z ⟨1, by decide⟩)) / 2)
  invFun e := fun u =>
    (![e.1.1.1, e.1.2.1, (e.1.1.2.1 - e.1.1.1 + e.1.1.2.2) / 2,
       (e.1.1.2.1 - e.1.1.1 - e.1.1.2.2) / 2, (e.1.2.2.1 - e.1.2.1 + e.1.2.2.2) / 2,
       (e.1.2.2.1 - e.1.2.1 - e.1.2.2.2) / 2, e.2 - (e.1.1.2.1 + e.1.2.2.1) / 2, 0]
       : Fin 8 → ℝ) u.1
  map_add' a b := by
    ext <;> simp <;> ring
  map_smul' a b := by
    ext <;> simp <;> ring
  left_inv z := by
    ext ⟨u, hu⟩
    fin_cases u <;> simp at hu ⊢ <;> ring
  right_inv e := by
    ext <;> simp <;> ring

/-- The middle of the states. -/
noncomputable def mid (T : ℝ) : St :=
  fun u => (![1, 1, 11/2, 11/2, 11/2, 11/2, 10 + T/2, 0] : Fin 8 → ℝ) u.1

/-- One middle node: it can send `u` and `v` over its two edges iff ... -/
lemma split_node {r β : ℝ} (hr : |r| ≤ 5) (hβ : |β| ≤ 5 - |r|) :
    |(r + β) / 2| ≤ 5/2 ∧ |(r - β) / 2| ≤ 5/2 := by
  have a1 := le_abs_self r
  have a2 := neg_abs_le r
  rw [abs_le] at hβ
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma split_total {r₁ r₂ r₃ r₄ T α : ℝ} (hT : 0 ≤ T) (h1 : |r₁| ≤ 5) (h2 : |r₂| ≤ 5)
    (h3 : |r₃| ≤ 5) (h4 : |r₄| ≤ 5)
    (hα : 2 * |α| ≤ 20 + T - (|r₁| + |r₂| + (|r₃| + |r₄|))) :
    ∃ β₁ β₂ β₃ β₄ θ : ℝ, |β₁| ≤ 5 - |r₁| ∧ |β₂| ≤ 5 - |r₂| ∧ |β₃| ≤ 5 - |r₃| ∧
      |β₄| ≤ 5 - |r₄| ∧ |θ| ≤ T ∧ β₁ + β₂ + β₃ + β₄ + θ = 2 * α := by
  set S := (5 - |r₁|) + (5 - |r₂|) + (5 - |r₃|) + (5 - |r₄|) + T with hS
  have hS0 : 0 ≤ S := by linarith
  have hαS : |2 * α| ≤ S := by rw [abs_mul, abs_two]; linarith
  rcases hS0.eq_or_lt with h0 | h0
  · have hz : 2 * α = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
    refine ⟨0, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, by linarith⟩ <;> rw [abs_zero] <;> linarith
  · have hl : |2 * α / S| ≤ 1 := by
      rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hαS
    have key : ∀ q : ℝ, 0 ≤ q → |2 * α / S * q| ≤ q := by
      intro q hq
      rw [abs_mul, abs_of_nonneg hq]
      exact mul_le_of_le_one_left hq hl
    refine ⟨_, _, _, _, _, key _ (by linarith), key _ (by linarith), key _ (by linarith),
      key _ (by linarith), key _ hT, ?_⟩
    have : 2 * α / S * (5 - |r₁|) + 2 * α / S * (5 - |r₂|) + 2 * α / S * (5 - |r₃|)
        + 2 * α / S * (5 - |r₄|) + 2 * α / S * T = 2 * α / S * S := by rw [hS]; ring
    rw [this, div_mul_cancel₀ _ h0.ne']

lemma node_abs {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 5) (hv : 0 ≤ v) (hv' : v ≤ 5) :
    |v - u| ≤ 5 - |u + v - 5| := by
  rcases abs_cases (v - u) with ⟨h, _⟩ | ⟨h, _⟩ <;>
  rcases abs_cases (u + v - 5) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith

/-- The configuration built from its parts. -/
noncomputable def W (g1 g2 g3 g4 u1 v1 u2 v2 u3 v3 u4 v4 T θ : ℝ) : Fin 8 → Fin 8 → ℝ :=
  ![![0, 0, 1/2 + g1, 1/2 + g2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1/2 + g3, 1/2 + g4, 0, 0],
    ![1/2 - g1, 0, 0, 0, 0, 0, 5/2 + u1/2, 5/2 + v1/2],
    ![1/2 - g2, 0, 0, 0, 0, 0, 5/2 + u2/2, 5/2 + v2/2],
    ![0, 1/2 - g3, 0, 0, 0, 0, 5/2 + u3/2, 5/2 + v3/2],
    ![0, 1/2 - g4, 0, 0, 0, 0, 5/2 + u4/2, 5/2 + v4/2],
    ![0, 0, 5/2 - u1/2, 5/2 - u2/2, 5/2 - u3/2, 5/2 - u4/2, 0, (T + θ)/2],
    ![0, 0, 5/2 - v1/2, 5/2 - v2/2, 5/2 - v3/2, 5/2 - v4/2, (T - θ)/2, 0]]

set_option maxHeartbeats 4000000 in
lemma W_config {g1 g2 g3 g4 u1 v1 u2 v2 u3 v3 u4 v4 T θ : ℝ}
    (h1 : -(1/2) ≤ g1 ∧ g1 ≤ 1/2) (h2 : -(1/2) ≤ g2 ∧ g2 ≤ 1/2)
    (h3 : -(1/2) ≤ g3 ∧ g3 ≤ 1/2) (h4 : -(1/2) ≤ g4 ∧ g4 ≤ 1/2)
    (a1 : -5 ≤ u1 ∧ u1 ≤ 5) (a2 : -5 ≤ v1 ∧ v1 ≤ 5) (a3 : -5 ≤ u2 ∧ u2 ≤ 5)
    (a4 : -5 ≤ v2 ∧ v2 ≤ 5) (a5 : -5 ≤ u3 ∧ u3 ≤ 5) (a6 : -5 ≤ v3 ∧ v3 ≤ 5)
    (a7 : -5 ≤ u4 ∧ u4 ≤ 5) (a8 : -5 ≤ v4 ∧ v4 ≤ 5) (t : -T ≤ θ ∧ θ ≤ T) :
    IsConfig (cap T) (W g1 g2 g3 g4 u1 v1 u2 v2 u3 v3 u4 v4 T θ) := by
  constructor
  · intro u v
    fin_cases u <;> fin_cases v <;> simp only [W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, le_refl] <;> linarith
  · intro u v
    fin_cases u <;> fin_cases v <;> simp only [W, cap, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> ring

set_option maxHeartbeats 1000000 in
lemma W_holdings (g1 g2 g3 g4 u1 v1 u2 v2 u3 v3 u4 v4 T θ : ℝ) :
    holdings 7 (W g1 g2 g3 g4 u1 v1 u2 v2 u3 v3 u4 v4 T θ) = fun u =>
      (![1 + g1 + g2, 1 + g3 + g4, 11/2 - g1 + (u1 + v1)/2, 11/2 - g2 + (u2 + v2)/2,
        11/2 - g3 + (u3 + v3)/2, 11/2 - g4 + (u4 + v4)/2,
        10 - (u1 + u2 + u3 + u4)/2 + (T + θ)/2, 0] : Fin 8 → ℝ) u.1 := by
  ext ⟨u, hu⟩
  fin_cases u
  case «7» => exact absurd rfl hu
  all_goals
    simp only [holdings, W, Fin.sum_univ_eight, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val]
    ring

set_option maxHeartbeats 2000000 in
theorem mem_states_iff {T : ℝ} (hT : 0 ≤ T) (z : St) :
    z ∈ states (cap T) 7 ↔ A (z - mid T) ∈ ZE T := by
  constructor
  · rintro ⟨w, ⟨hn, hc⟩, rfl⟩
    have b : ∀ u v, cap T u v = 0 → w u v = 0 := by
      intro u v h
      have := hc u v; have := hn u v; have := hn v u
      linarith
    have z0 : ∀ u v, w u v ≤ cap T u v := by
      intro u v
      have := hc u v; have := hn v u
      linarith
    have h02 := hc 0 2; have h03 := hc 0 3; have h14 := hc 1 4; have h15 := hc 1 5
    have h26 := hc 2 6; have h36 := hc 3 6; have h46 := hc 4 6; have h56 := hc 5 6
    have h27 := hc 2 7; have h37 := hc 3 7; have h47 := hc 4 7; have h57 := hc 5 7
    have h67 := hc 6 7
    simp only [cap, Matrix.cons_val] at h02 h03 h14 h15 h26 h36 h46 h56 h27 h37 h47 h57 h67
    have H0 : holdings 7 w ⟨0, by decide⟩ = w 0 2 + w 0 3 := by
      simp only [holdings, Fin.sum_univ_eight]
      rw [b 0 0 (by simp [cap]), b 0 1 (by simp [cap]), b 0 4 (by simp [cap]),
        b 0 5 (by simp [cap]), b 0 6 (by simp [cap]), b 0 7 (by simp [cap])]; ring
    have H1 : holdings 7 w ⟨1, by decide⟩ = w 1 4 + w 1 5 := by
      simp only [holdings, Fin.sum_univ_eight]
      rw [b 1 0 (by simp [cap]), b 1 1 (by simp [cap]), b 1 2 (by simp [cap]),
        b 1 3 (by simp [cap]), b 1 6 (by simp [cap]), b 1 7 (by simp [cap])]; ring
    have H2 : holdings 7 w ⟨2, by decide⟩ = w 2 0 + w 2 6 + w 2 7 := by
      simp only [holdings, Fin.sum_univ_eight]
      rw [b 2 1 (by simp [cap]), b 2 2 (by simp [cap]), b 2 3 (by simp [cap]),
        b 2 4 (by simp [cap]), b 2 5 (by simp [cap])]; ring
    have H3 : holdings 7 w ⟨3, by decide⟩ = w 3 0 + w 3 6 + w 3 7 := by
      simp only [holdings, Fin.sum_univ_eight]
      rw [b 3 1 (by simp [cap]), b 3 2 (by simp [cap]), b 3 3 (by simp [cap]),
        b 3 4 (by simp [cap]), b 3 5 (by simp [cap])]; ring
    have H4 : holdings 7 w ⟨4, by decide⟩ = w 4 1 + w 4 6 + w 4 7 := by
      simp only [holdings, Fin.sum_univ_eight]
      rw [b 4 0 (by simp [cap]), b 4 2 (by simp [cap]), b 4 3 (by simp [cap]),
        b 4 4 (by simp [cap]), b 4 5 (by simp [cap])]; ring
    have H5 : holdings 7 w ⟨5, by decide⟩ = w 5 1 + w 5 6 + w 5 7 := by
      simp only [holdings, Fin.sum_univ_eight]
      rw [b 5 0 (by simp [cap]), b 5 2 (by simp [cap]), b 5 3 (by simp [cap]),
        b 5 4 (by simp [cap]), b 5 5 (by simp [cap])]; ring
    have H6 : holdings 7 w ⟨6, by decide⟩ = w 6 2 + w 6 3 + w 6 4 + w 6 5 + w 6 7 := by
      simp only [holdings, Fin.sum_univ_eight]
      rw [b 6 0 (by simp [cap]), b 6 1 (by simp [cap]), b 6 6 (by simp [cap])]; ring
    have n := hn
    have r2 : (w 2 0 + w 2 6 + w 2 7 - 11/2) + (w 0 2 - 1/2) = w 2 6 + w 2 7 - 5 := by linarith
    have r3 : (w 3 0 + w 3 6 + w 3 7 - 11/2) + (w 0 3 - 1/2) = w 3 6 + w 3 7 - 5 := by linarith
    have r4 : (w 4 1 + w 4 6 + w 4 7 - 11/2) + (w 1 4 - 1/2) = w 4 6 + w 4 7 - 5 := by linarith
    have r5 : (w 5 1 + w 5 6 + w 5 7 - 11/2) + (w 1 5 - 1/2) = w 5 6 + w 5 7 - 5 := by linarith
    have q2 := node_abs (n 2 6) (by linarith [n 6 2]) (n 2 7) (by linarith [n 7 2])
    have q3 := node_abs (n 3 6) (by linarith [n 6 3]) (n 3 7) (by linarith [n 7 3])
    have q4 := node_abs (n 4 6) (by linarith [n 6 4]) (n 4 7) (by linarith [n 7 4])
    have q5 := node_abs (n 5 6) (by linarith [n 6 5]) (n 5 7) (by linarith [n 7 5])
    have half : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 → |u - 1/2| ≤ 1/2 := by
      intro u v h1 h2 h3; rw [abs_le]; constructor <;> linarith
    obtain ⟨c1, m1⟩ := pair_forward (p := w 0 2 + w 0 3 - 1)
      (y₁ := w 2 0 + w 2 6 + w 2 7 - 11/2) (y₂ := w 3 0 + w 3 6 + w 3 7 - 11/2)
      (half _ _ (n 0 2) (n 2 0) h02) (half _ _ (n 0 3) (n 3 0) h03) (by ring)
      (by rw [r2]; linarith [abs_nonneg (w 2 7 - w 2 6)])
      (by rw [r3]; linarith [abs_nonneg (w 3 7 - w 3 6)])
    obtain ⟨c2, m2⟩ := pair_forward (p := w 1 4 + w 1 5 - 1)
      (y₁ := w 4 1 + w 4 6 + w 4 7 - 11/2) (y₂ := w 5 1 + w 5 6 + w 5 7 - 11/2)
      (half _ _ (n 1 4) (n 4 1) h14) (half _ _ (n 1 5) (n 5 1) h15) (by ring)
      (by rw [r4]; linarith [abs_nonneg (w 4 7 - w 4 6)])
      (by rw [r5]; linarith [abs_nonneg (w 5 7 - w 5 6)])
    rw [r2, r3] at m1
    rw [r4, r5] at m2
    have hA : A (holdings 7 w - mid T) =
        (((w 0 2 + w 0 3 - 1, (w 2 0 + w 2 6 + w 2 7 - 11/2) + (w 3 0 + w 3 6 + w 3 7 - 11/2)
            + (w 0 2 + w 0 3 - 1),
            (w 2 0 + w 2 6 + w 2 7 - 11/2) - (w 3 0 + w 3 6 + w 3 7 - 11/2)),
          (w 1 4 + w 1 5 - 1, (w 4 1 + w 4 6 + w 4 7 - 11/2) + (w 5 1 + w 5 6 + w 5 7 - 11/2)
            + (w 1 4 + w 1 5 - 1),
            (w 4 1 + w 4 6 + w 4 7 - 11/2) - (w 5 1 + w 5 6 + w 5 7 - 11/2))),
          ((w 2 7 - w 2 6) + (w 3 7 - w 3 6) + (w 4 7 - w 4 6) + (w 5 7 - w 5 6)
            + (w 6 7 - w 7 6)) / 2) := by
      simp only [A, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        H0, H1, H2, H3, H4, H5, H6, mid, Matrix.cons_val]
      refine Prod.ext rfl ?_
      simp only
      linarith
    rw [hA]
    refine ⟨⟨c1, c2⟩, ?_⟩
    simp only
    have e : ∀ s : ℝ, 2 * |s / 2| = |s| := by
      intro s; rw [abs_div, abs_two]; ring
    rw [e]
    have t : |w 6 7 - w 7 6| ≤ T := by
      rw [abs_le]; constructor <;> linarith [n 6 7, n 7 6]
    have a1 := abs_add_le ((w 2 7 - w 2 6) + (w 3 7 - w 3 6) + (w 4 7 - w 4 6)
      + (w 5 7 - w 5 6)) (w 6 7 - w 7 6)
    have a2 := abs_add_le ((w 2 7 - w 2 6) + (w 3 7 - w 3 6) + (w 4 7 - w 4 6))
      (w 5 7 - w 5 6)
    have a3 := abs_add_le ((w 2 7 - w 2 6) + (w 3 7 - w 3 6)) (w 4 7 - w 4 6)
    have a4 := abs_add_le (w 2 7 - w 2 6) (w 3 7 - w 3 6)
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    simp only [A, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, mid,
      Matrix.cons_val] at h1 h2 h3
    obtain ⟨g1, g2, hg1, hg2, hg, hr1, hr2, hm1⟩ := pair_backward h1
    obtain ⟨g3, g4, hg3, hg4, hg', hr3, hr4, hm2⟩ := pair_backward h2
    obtain ⟨b1, b2, b3, b4, θ, hb1, hb2, hb3, hb4, hθ, hsum⟩ :=
      split_total hT hr1 hr2 hr3 hr4 (h3.trans (by linarith))
    obtain ⟨u1, v1⟩ := split_node hr1 hb1
    obtain ⟨u2, v2⟩ := split_node hr2 hb2
    obtain ⟨u3, v3⟩ := split_node hr3 hb3
    obtain ⟨u4, v4⟩ := split_node hr4 hb4
    set R1 := z ⟨2, by decide⟩ - 11/2 + g1 with hR1
    set R2 := z ⟨3, by decide⟩ - 11/2 + g2 with hR2
    set R3 := z ⟨4, by decide⟩ - 11/2 + g3 with hR3
    set R4 := z ⟨5, by decide⟩ - 11/2 + g4 with hR4
    rw [abs_le] at hg1 hg2 hg3 hg4 hθ u1 v1 u2 v2 u3 v3 u4 v4
    refine ⟨W g1 g2 g3 g4 (R1 - b1) (R1 + b1) (R2 - b2) (R2 + b2) (R3 - b3) (R3 + b3)
      (R4 - b4) (R4 + b4) T θ, W_config hg1 hg2 hg3 hg4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hθ, ?_⟩
    any_goals (constructor <;> linarith)
    rw [W_holdings]
    ext ⟨u, hu⟩
    fin_cases u <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · exact absurd rfl hu

end PartA

open Set

/-! One step: the mean over one outer node. -/
noncomputable def step (a η : ℝ) (φ : ℝ → ℝ → ℝ) (A B : ℝ) : ℝ :=
  ∫ u in (-a)..a, φ (A + |u + η|) (B + |u - η|)

lemma step_cont {a η : ℝ} {φ : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry φ)) :
    Continuous (Function.uncurry (step a η φ)) := by
  unfold step Function.uncurry
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact h.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1 + |q.2 + η|, q.1.2 + |q.2 - η|))
    (by fun_prop)

lemma slice_cont {η : ℝ} {φ : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry φ)) (A B : ℝ) :
    Continuous fun u : ℝ => φ (A + |u + η|) (B + |u - η|) :=
  h.comp (f := fun u : ℝ => (A + |u + η|, B + |u - η|)) (by fun_prop)

lemma max_cont : Continuous (Function.uncurry (max : ℝ → ℝ → ℝ)) := by
  unfold Function.uncurry; fun_prop

lemma pair_bound {A B η u : ℝ} (hη : 0 ≤ η) :
    max (A + |u + η|) (B + |u - η|) + max (A + |-u + η|) (B + |-u - η|)
      ≤ 2 * max |u| η + (max (A + η) (B - η) + max (A - η) (B + η)) := by
  have e1 : |-u + η| = |u - η| := by rw [← abs_neg]; congr 1; ring
  have e2 : |-u - η| = |u + η| := by rw [← abs_neg]; congr 1; ring
  rw [e1, e2]
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;>
  rcases abs_cases (u + η) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (u - η) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h, h1, h2] <;>
  rcases max_cases (A + η) (B - η) with ⟨g1, _⟩ | ⟨g1, _⟩ <;>
  rcases max_cases (A - η) (B + η) with ⟨g2, _⟩ | ⟨g2, _⟩ <;>
  rw [g1, g2] <;>
  first
  | (rcases max_cases (u) η with ⟨g3, _⟩ | ⟨g3, _⟩ <;> rw [g3] <;>
     rcases max_cases (A + (u + η)) (B + (u - η)) with ⟨g4, _⟩ | ⟨g4, _⟩ <;>
     rcases max_cases (A + (u - η)) (B + (u + η)) with ⟨g5, _⟩ | ⟨g5, _⟩ <;>
     rw [g4, g5] <;> linarith)
  | (rcases max_cases (u) η with ⟨g3, _⟩ | ⟨g3, _⟩ <;> rw [g3] <;>
     rcases max_cases (A + (u + η)) (B + -(u - η)) with ⟨g4, _⟩ | ⟨g4, _⟩ <;>
     rcases max_cases (A + -(u - η)) (B + (u + η)) with ⟨g5, _⟩ | ⟨g5, _⟩ <;>
     rw [g4, g5] <;> linarith)
  | (rcases max_cases (-u) η with ⟨g3, _⟩ | ⟨g3, _⟩ <;> rw [g3] <;>
     rcases max_cases (A + (u + η)) (B + -(u - η)) with ⟨g4, _⟩ | ⟨g4, _⟩ <;>
     rcases max_cases (A + -(u - η)) (B + (u + η)) with ⟨g5, _⟩ | ⟨g5, _⟩ <;>
     rw [g4, g5] <;> linarith)
  | (rcases max_cases (-u) η with ⟨g3, _⟩ | ⟨g3, _⟩ <;> rw [g3] <;>
     rcases max_cases (A + -(u + η)) (B + -(u - η)) with ⟨g4, _⟩ | ⟨g4, _⟩ <;>
     rcases max_cases (A + -(u - η)) (B + -(u + η)) with ⟨g5, _⟩ | ⟨g5, _⟩ <;>
     rw [g4, g5] <;> linarith)
  | (exfalso; linarith)

lemma integral_max_abs {a η : ℝ} (hη : 0 ≤ η) (ha : η ≤ a) :
    ∫ u in (-a)..a, max |u| η = a ^ 2 + η ^ 2 := by
  have hc : Continuous fun u : ℝ => max |u| η := by fun_prop
  have h1 : ∫ u in (-a)..(-η), max |u| η = ∫ u in (-a)..(-η), -u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [abs_of_nonpos (by linarith [hu.2]), max_eq_left (by linarith [hu.2])]
  have h2 : ∫ u in (-η)..η, max |u| η = ∫ u in (-η)..η, η := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    exact max_eq_right (abs_le.2 hu)
  have h3 : ∫ u in η..a, max |u| η = ∫ u in η..a, u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ha] at hu
    rw [abs_of_nonneg (by linarith [hu.1]), max_eq_left hu.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -η)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -η) (b := η)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h1, h2, h3,
    intervalIntegral.integral_neg, integral_id, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

lemma step_max {a η : ℝ} (hη : 0 ≤ η) (ha : η ≤ a) (A B : ℝ) :
    step a η max A B ≤ (a ^ 2 + η ^ 2)
      + a * (max (A + η) (B - η) + max (A - η) (B + η)) := by
  have hc := slice_cont (η := η) max_cont A B
  have hc' : Continuous fun u : ℝ => max (A + |-u + η|) (B + |-u - η|) := by fun_prop
  have h1 : ∫ u in (-a)..a, max (A + |-u + η|) (B + |-u - η|) = step a η max A B := by
    have := intervalIntegral.integral_comp_neg (a := -a) (b := a)
      (fun u : ℝ => max (A + |u + η|) (B + |u - η|))
    rw [neg_neg] at this
    exact this
  have h2 : step a η max A B + step a η max A B
      ≤ ∫ u in (-a)..a, (2 * max |u| η + (max (A + η) (B - η) + max (A - η) (B + η))) := by
    nth_rw 2 [← h1]
    unfold step
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (hc'.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((hc.add hc').intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun u _ => pair_bound hη
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_max_abs hη ha, intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

lemma step_mono {a η : ℝ} (ha : 0 ≤ a) {φ ψ : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry φ))
    (h' : Continuous (Function.uncurry ψ)) (hle : ∀ A B, φ A B ≤ ψ A B) (A B : ℝ) :
    step a η φ A B ≤ step a η ψ A B :=
  intervalIntegral.integral_mono_on (by linarith) ((slice_cont h A B).intervalIntegrable _ _)
    ((slice_cont h' A B).intervalIntegrable _ _) fun _ _ => hle _ _

/-- A shifted maximum. -/
noncomputable def sh (s : ℝ) (A B : ℝ) : ℝ := max (A + s) (B - s)

lemma sh_cont (s : ℝ) : Continuous (Function.uncurry (sh s)) := by
  unfold sh Function.uncurry; fun_prop

lemma step_sh {a η : ℝ} (hη : 0 ≤ η) (ha : η ≤ a) (s A B : ℝ) :
    step a η (sh s) A B ≤ (a ^ 2 + η ^ 2) + a * (sh (s + η) A B + sh (s - η) A B) := by
  have := step_max hη ha (A + s) (B - s)
  have e : step a η (sh s) A B = step a η max (A + s) (B - s) := by
    unfold step sh
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1 <;> ring
  rw [e]
  refine this.trans (le_of_eq ?_)
  unfold sh
  congr 3 <;> congr 1 <;> ring

lemma step_const {a η c : ℝ} (A B : ℝ) : step a η (fun _ _ => c) A B = 2 * a * c := by
  unfold step; rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma step_add {a η : ℝ} {φ ψ : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry φ))
    (h' : Continuous (Function.uncurry ψ)) (A B : ℝ) :
    step a η (fun A B => φ A B + ψ A B) A B = step a η φ A B + step a η ψ A B :=
  intervalIntegral.integral_add ((slice_cont h A B).intervalIntegrable _ _)
    ((slice_cont h' A B).intervalIntegrable _ _)

lemma step_mul {a η c : ℝ} {φ : ℝ → ℝ → ℝ} (A B : ℝ) :
    step a η (fun A B => c * φ A B) A B = c * step a η φ A B :=
  intervalIntegral.integral_const_mul _ _

lemma four_steps {a η : ℝ} (hη : 0 ≤ η) (ha : η ≤ a) :
    step a η (step a η (step a η (step a η max))) 0 0
      ≤ 32 * a ^ 3 * (a ^ 2 + η ^ 2) + 24 * a ^ 4 * η := by
  have ha0 : 0 ≤ a := hη.trans ha
  set c := a ^ 2 + η ^ 2 with hc
  have c0 := max_cont
  have c1 : Continuous (Function.uncurry (step a η max)) := step_cont c0
  have c2 := step_cont (a := a) (η := η) c1
  have c3 := step_cont (a := a) (η := η) c2
  have k : ∀ c : ℝ, Continuous (Function.uncurry fun _ _ : ℝ => c) := fun c => by
    unfold Function.uncurry; fun_prop
  have s := sh_cont
  have s' : ∀ t : ℝ, Continuous fun q : ℝ × ℝ => sh t q.1 q.2 := sh_cont
  have b1 : ∀ A B, step a η max A B ≤ c + a * (sh η A B + sh (-η) A B) := by
    intro A B
    refine (step_max hη ha A B).trans (le_of_eq ?_)
    unfold sh; rw [sub_neg_eq_add, ← sub_eq_add_neg]
  have b2 : ∀ A B, step a η (step a η max) A B
      ≤ 4 * a * c + a ^ 2 * (sh (2 * η) A B + 2 * sh 0 A B + sh (-(2 * η)) A B) := by
    intro A B
    refine (step_mono ha0 c1 (ψ := fun A B => c + a * (sh η A B + sh (-η) A B))
      (by unfold Function.uncurry; fun_prop) b1 A B).trans ?_
    rw [step_add (φ := fun _ _ => c) (ψ := fun A B => a * (sh η A B + sh (-η) A B)) (k c)
      (by unfold Function.uncurry; fun_prop), step_const,
      step_mul (φ := fun A B => sh η A B + sh (-η) A B), step_add (s η) (s (-η))]
    have h1 := step_sh hη ha η A B
    have h2 := step_sh hη ha (-η) A B
    rw [show η + η = 2 * η by ring, sub_self] at h1
    rw [neg_add_cancel, show -η - η = -(2 * η) by ring] at h2
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha0
    refine (add_le_add le_rfl this).trans (le_of_eq ?_)
    ring
  have b3 : ∀ A B, step a η (step a η (step a η max)) A B
      ≤ 12 * a ^ 2 * c + a ^ 3 * (sh (3 * η) A B + 3 * sh η A B + 3 * sh (-η) A B
        + sh (-(3 * η)) A B) := by
    intro A B
    refine (step_mono ha0 c2 (ψ := fun A B => 4 * a * c + a ^ 2 *
      (sh (2 * η) A B + 2 * sh 0 A B + sh (-(2 * η)) A B))
      (by unfold Function.uncurry; fun_prop) b2 A B).trans ?_
    rw [step_add (φ := fun _ _ => 4 * a * c) (ψ := fun A B => a ^ 2 *
        (sh (2 * η) A B + 2 * sh 0 A B + sh (-(2 * η)) A B)) (k _)
      (by unfold Function.uncurry; fun_prop), step_const,
      step_mul (φ := fun A B => sh (2 * η) A B + 2 * sh 0 A B + sh (-(2 * η)) A B),
      step_add (φ := fun A B => sh (2 * η) A B + 2 * sh 0 A B)
        (by unfold Function.uncurry; fun_prop) (s _),
      step_add (ψ := fun A B => 2 * sh 0 A B) (s _) (by unfold Function.uncurry; fun_prop),
      step_mul]
    have h1 := step_sh hη ha (2 * η) A B
    have h2 := step_sh hη ha 0 A B
    have h3 := step_sh hη ha (-(2 * η)) A B
    rw [show 2 * η + η = 3 * η by ring, show 2 * η - η = η by ring] at h1
    rw [zero_add, zero_sub] at h2
    rw [show -(2 * η) + η = -η by ring, show -(2 * η) - η = -(3 * η) by ring] at h3
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1
      (mul_le_mul_of_nonneg_left h2 zero_le_two)) h3) (sq_nonneg a)
    refine (add_le_add le_rfl this).trans (le_of_eq ?_)
    ring
  refine (step_mono ha0 c3 (ψ := fun A B => 12 * a ^ 2 * c + a ^ 3 * (sh (3 * η) A B
    + 3 * sh η A B + 3 * sh (-η) A B + sh (-(3 * η)) A B))
    (by unfold Function.uncurry; fun_prop) b3 0 0).trans ?_
  rw [step_add (φ := fun _ _ => 12 * a ^ 2 * c) (ψ := fun A B => a ^ 3 * (sh (3 * η) A B
      + 3 * sh η A B + 3 * sh (-η) A B + sh (-(3 * η)) A B)) (k _)
    (by unfold Function.uncurry; fun_prop), step_const,
    step_mul (φ := fun A B => sh (3 * η) A B + 3 * sh η A B + 3 * sh (-η) A B
      + sh (-(3 * η)) A B),
    step_add (φ := fun A B => sh (3 * η) A B + 3 * sh η A B + 3 * sh (-η) A B)
      (by unfold Function.uncurry; fun_prop) (s _),
    step_add (φ := fun A B => sh (3 * η) A B + 3 * sh η A B) (ψ := fun A B => 3 * sh (-η) A B)
      (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop),
    step_add (ψ := fun A B => 3 * sh η A B) (s _) (by unfold Function.uncurry; fun_prop),
    step_mul, step_mul]
  have h1 := step_sh hη ha (3 * η) 0 0
  have h2 := step_sh hη ha η 0 0
  have h3 := step_sh hη ha (-η) 0 0
  have h4 := step_sh hη ha (-(3 * η)) 0 0
  have v : ∀ t : ℝ, sh t 0 0 = |t| := by
    intro t; unfold sh; rw [zero_add, zero_sub]; rfl
  simp only [v] at h1 h2 h3 h4
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
  rw [abs_of_nonneg (by linarith), sub_self, abs_zero] at h2
  rw [neg_add_cancel, abs_zero, abs_of_nonpos (by linarith)] at h3
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h4
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1
    (mul_le_mul_of_nonneg_left h2 zero_le_three)) (mul_le_mul_of_nonneg_left h3 zero_le_three))
    h4) (pow_nonneg ha0 3)
  refine (add_le_add le_rfl this).trans (le_of_eq ?_)
  ring

/-! The volume of the states: the mean of `m` over `C` is 5. -/

/-- Integral over the third coordinate, for `a = |σ|`. -/
lemma inner_low {a L : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 5) (hL : 0 ≤ L) :
    ∫ δ in (0:ℝ)..(10 - a + L), (max a (max 0 (δ - L)) - 5) = (a + L) * (a - 5) := by
  have hc : Continuous fun δ : ℝ => max a (max 0 (δ - L)) - 5 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + L)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ δ in (0:ℝ)..(a + L), (max a (max 0 (δ - L)) - 5) = ∫ δ in (0:ℝ)..(a + L), (a - 5) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [max_eq_left (max_le ha (by linarith [hu.2]))]
  have h2 : ∫ δ in (a + L)..(10 - a + L), (max a (max 0 (δ - L)) - 5)
      = ∫ δ in (a + L)..(10 - a + L), (δ - (L + 5)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [max_eq_right (a := 0) (by linarith [hu.1]), max_eq_right (by linarith [hu.1])]
    ring
  rw [h1, h2, intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma inner_high {a L : ℝ} (ha : 5 ≤ a) (ha' : a ≤ 10) (hL : 0 ≤ L) :
    ∫ δ in (0:ℝ)..(10 - a + L), (max a (max 0 (δ - L)) - 5) = (10 - a + L) * (a - 5) := by
  have h1 : ∫ δ in (0:ℝ)..(10 - a + L), (max a (max 0 (δ - L)) - 5)
      = ∫ δ in (0:ℝ)..(10 - a + L), (a - 5) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [max_eq_left (max_le (by linarith) (by linarith [hu.2]))]
  rw [h1, intervalIntegral.integral_const, smul_eq_mul]
  ring

noncomputable def H (L a : ℝ) : ℝ := ∫ δ in (0:ℝ)..(10 - a + L), (max a (max 0 (δ - L)) - 5)

lemma outer_zero {L : ℝ} (hL : 0 ≤ L) : ∫ a in (0:ℝ)..10, H L a = 0 := by
  have h1 : ∀ a ∈ uIcc (0:ℝ) 5, H L a = a ^ 2 + (L - 5) * a - 5 * L := by
    intro a h
    rw [uIcc_of_le (by norm_num)] at h
    unfold H; rw [inner_low h.1 h.2 hL]; ring
  have h2 : ∀ a ∈ uIcc (5:ℝ) 10, H L a = (15 + L) * a - a ^ 2 - 5 * (10 + L) := by
    intro a h
    rw [uIcc_of_le (by norm_num)] at h
    unfold H; rw [inner_high h.1 h.2 hL]; ring
  have i1 : IntervalIntegrable (H L) volume 0 5 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _ :
      IntervalIntegrable (fun a : ℝ => a ^ 2 + (L - 5) * a - 5 * L) volume 0 5).congr
      (fun a h => (h1 a (uIoc_subset_uIcc h)).symm)
  have i2 : IntervalIntegrable (H L) volume 5 10 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _ :
      IntervalIntegrable (fun a : ℝ => (15 + L) * a - a ^ 2 - 5 * (10 + L)) volume 5 10).congr
      (fun a h => (h2 a (uIoc_subset_uIcc h)).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]
  have j : ∀ f : ℝ → ℝ, Continuous f → ∀ s t : ℝ, IntervalIntegrable f volume s t :=
    fun f h s t => h.intervalIntegrable s t
  rw [intervalIntegral.integral_sub (j _ (by fun_prop) _ _) (j _ (by fun_prop) _ _),
    intervalIntegral.integral_add (j _ (by fun_prop) _ _) (j _ (by fun_prop) _ _),
    intervalIntegral.integral_sub (j _ (by fun_prop) _ _) (j _ (by fun_prop) _ _),
    intervalIntegral.integral_sub (j _ (by fun_prop) _ _) (j _ (by fun_prop) _ _)]
  have q : ∀ r s t : ℝ, ∫ x in s..t, r * x = r * ((t ^ 2 - s ^ 2) / 2) := by
    intro r s t; rw [intervalIntegral.integral_const_mul, integral_id]
  simp only [q, intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  norm_num
  ring

/-! The shape of the state space in the new coordinates. -/

abbrev E6 := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

instance haar2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
instance haar3 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
instance haar4 : (volume : Measure (ℝ × ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ × ℝ))
instance haar5 : (volume : Measure (ℝ × ℝ × ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ × ℝ × ℝ))
instance haar6 : (volume : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ × ℝ × ℝ × ℝ))
instance haarE6 : (volume : Measure E6).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure (ℝ × ℝ × ℝ))
instance haarE : (volume : Measure E).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure E6) (volume : Measure ℝ)

lemma P_nonneg (p δ : ℝ) : 0 ≤ P p δ := le_max_left _ _

lemma P_le {p : ℝ} (h : |p| ≤ 1) (δ : ℝ) : P p δ ≤ |δ| :=
  max_le (abs_nonneg _) (by linarith)

lemma P_cont : Continuous fun t : ℝ × ℝ × ℝ => P t.1 t.2.2 := by unfold P; fun_prop

lemma m_cont : Continuous m := by
  have := P_cont
  unfold m; fun_prop

lemma m_nonneg (t : ℝ × ℝ × ℝ) : 0 ≤ m t := le_max_of_le_left (abs_nonneg _)

lemma m_le {t : ℝ × ℝ × ℝ} (h : t ∈ C) : m t ≤ 10 :=
  max_le (by linarith [h.2, P_nonneg t.1 t.2.2]) (by linarith [h.2, abs_nonneg t.2.1])

lemma C_closed : IsClosed C := by
  have := P_cont
  have h : C = {t | |t.1| ≤ 1} ∩ {t | |t.2.1| + P t.1 t.2.2 ≤ 10} := rfl
  rw [h]
  exact IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
    (isClosed_le (by fun_prop) (by fun_prop))

lemma C_compact : IsCompact C := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-1, -10, -11) : ℝ × ℝ × ℝ))
    (b := (1, 10, 11))) C_closed ?_
  rintro ⟨p, σ, δ⟩ ⟨h1, h2⟩
  simp only at h1 h2
  have h3 : |δ| ≤ 11 := by
    have : |δ| - (1 - |p|) ≤ P p δ := le_max_right _ _
    linarith [abs_nonneg σ, abs_nonneg p]
  have h4 : |σ| ≤ 10 := by linarith [P_nonneg p δ]
  rw [abs_le] at h1 h3 h4
  exact ⟨⟨h1.1, h4.1, h3.1⟩, ⟨h1.2, h4.2, h3.2⟩⟩

lemma C_nhds : C ∈ nhds (0 : ℝ × ℝ × ℝ) := by
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds _ one_pos) ?_
  rintro ⟨p, σ, δ⟩ h
  rw [mem_closedBall_zero_iff, Prod.norm_mk, Prod.norm_mk, max_le_iff, max_le_iff] at h
  simp only [Real.norm_eq_abs] at h
  exact ⟨h.1, by simp only; linarith [P_le h.1 δ, h.2.1, h.2.2]⟩

lemma H_slice {p : ℝ} (hp : |p| ≤ 1) (σ : ℝ) :
    ∫ δ, C.indicator (fun t => m t - 5) (p, σ, δ)
      = (Iic (10:ℝ)).indicator (fun a => 2 * H (1 - |p|) a) |σ| := by
  have h0 : ∀ δ : ℝ, C.indicator (fun t => m t - 5) (p, σ, δ)
      = (fun s : ℝ => if |σ| + max 0 (s - (1 - |p|)) ≤ 10 then
          max |σ| (max 0 (s - (1 - |p|))) - 5 else 0) |δ| := by
    intro δ
    by_cases h : |σ| + max 0 (|δ| - (1 - |p|)) ≤ 10
    · rw [indicator_of_mem (show (p, σ, δ) ∈ C from ⟨hp, h⟩)]
      simp only [h, ite_true]; rfl
    · rw [indicator_of_notMem (show (p, σ, δ) ∉ C from fun h' => h h'.2)]
      simp only [h, ite_false]
  simp only [h0]
  rw [integral_comp_abs (f := fun s : ℝ => if |σ| + max 0 (s - (1 - |p|)) ≤ 10 then
          max |σ| (max 0 (s - (1 - |p|))) - 5 else 0)]
  by_cases hσ : |σ| ≤ 10
  · rw [indicator_of_mem (show |σ| ∈ Iic (10:ℝ) from hσ)]
    unfold H
    rw [intervalIntegral.integral_of_le (by linarith)]
    congr 1
    have hs : Ioc (0:ℝ) (10 - |σ| + (1 - |p|)) ⊆ Ioi 0 := fun x hx => hx.1
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs ?_).trans ?_
    · intro s hs
      have hs' : 10 - |σ| + (1 - |p|) < s := by
        by_contra h
        exact hs.2 ⟨hs.1, not_lt.1 h⟩
      have : ¬ (|σ| + max 0 (s - (1 - |p|)) ≤ 10) := by
        have := le_max_right 0 (s - (1 - |p|))
        intro h; linarith
      simp only [this, ite_false]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have : |σ| + max 0 (s - (1 - |p|)) ≤ 10 := by
        have : max 0 (s - (1 - |p|)) ≤ 10 - |σ| := max_le (by linarith) (by linarith [hs.2])
        linarith
      simp only [this, ite_true]
  · rw [indicator_of_notMem (show |σ| ∉ Iic (10:ℝ) from hσ)]
    have : ∀ s : ℝ, ¬ (|σ| + max 0 (s - (1 - |p|)) ≤ 10) := by
      intro s h
      have := le_max_left 0 (s - (1 - |p|))
      exact hσ (by linarith)
    simp only [this, ite_false, integral_zero, mul_zero]

/-- The mean of `m` over `C` is 5. -/
theorem mean_C : ∫ t in C, (m t - 5) = 0 := by
  have hi : Integrable (C.indicator fun t => m t - 5) :=
    ((m_cont.sub continuous_const).continuousOn.integrableOn_compact C_compact).integrable_indicator
      C_closed.measurableSet
  rw [← integral_indicator C_closed.measurableSet, Measure.volume_eq_prod, integral_prod _ hi]
  refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
  filter_upwards [hi.prod_right_ae] with p hp
  by_cases h : |p| ≤ 1
  · rw [Measure.volume_eq_prod, integral_prod _ hp]
    simp only [H_slice h]
    rw [integral_comp_abs (f := (Iic (10:ℝ)).indicator (fun a => 2 * H (1 - |p|) a)),
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
      outer_zero (by linarith)]
    simp
  · have : ∀ y : ℝ × ℝ, C.indicator (fun t => m t - 5) (p, y) = 0 := fun y =>
      indicator_of_notMem (fun h' : (p, y) ∈ C => h h'.1) _
    simp only [this, integral_zero]

def D : Set E6 := C ×ˢ C
noncomputable def M (b : E6) : ℝ := m b.1 + m b.2

lemma D_compact : IsCompact D := C_compact.prod C_compact
lemma M_cont : Continuous M := (m_cont.comp continuous_fst).add (m_cont.comp continuous_snd)
lemma M_le {b : E6} (h : b ∈ D) : M b ≤ 20 := by
  have := m_le h.1; have := m_le h.2; unfold M; linarith

lemma D_vol_pos : 0 < volume.real D := by
  refine ENNReal.toReal_pos ?_ D_compact.measure_lt_top.ne
  exact (Measure.measure_pos_of_mem_nhds volume (x := ((0, 0) : E6)) (prod_mem_nhds C_nhds C_nhds)).ne'

theorem mean_D : ∫ b in D, (20 - M b) = 10 * volume.real D := by
  have ic : IntegrableOn (fun t => m t - 5) C :=
    (m_cont.sub continuous_const).continuousOn.integrableOn_compact C_compact
  have h1 : ∫ b in D, (m b.1 - 5) * 1 = 0 := by
    unfold D
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun t => m t - 5) (fun _ => (1:ℝ)), mean_C,
      zero_mul]
  have h2 : ∫ b in D, 1 * (m b.2 - 5) = 0 := by
    unfold D
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun _ => (1:ℝ)) (fun t => m t - 5), mean_C,
      mul_zero]
  have c1 : Continuous fun b : E6 => (m b.1 - 5) * 1 := by have := m_cont; fun_prop
  have c2 : Continuous fun b : E6 => 1 * (m b.2 - 5) := by have := m_cont; fun_prop
  have c12 : Continuous fun b : E6 => (m b.1 - 5) * 1 + 1 * (m b.2 - 5) := c1.add c2
  have e : ∀ b : E6, 20 - M b = 10 - ((m b.1 - 5) * 1 + 1 * (m b.2 - 5)) := by
    intro b; unfold M; ring
  simp only [e]
  rw [integral_sub (continuous_const.continuousOn.integrableOn_compact D_compact)
    (c12.continuousOn.integrableOn_compact D_compact),
    integral_add (c1.continuousOn.integrableOn_compact D_compact)
      (c2.continuousOn.integrableOn_compact D_compact), h1, h2, setIntegral_const, smul_eq_mul]
  ring

lemma body_measurable {S : Set E6} (hS : IsCompact S) {N : E6 → ℝ} (hN : Continuous N) (T : ℝ) :
    MeasurableSet {e : E | e.1 ∈ S ∧ 2 * |e.2| ≤ 20 + T - N e.1} := by
  have h : {e : E | e.1 ∈ S ∧ 2 * |e.2| ≤ 20 + T - N e.1}
      = Prod.fst ⁻¹' S ∩ {e : E | 2 * |e.2| ≤ 20 + T - N e.1} := rfl
  rw [h]
  exact (hS.isClosed.preimage continuous_fst).measurableSet.inter
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

/-- The volume of a body made of intervals over a compact base. -/
theorem fibre_volume {S : Set E6} (hS : IsCompact S) {N : E6 → ℝ} (hN : Continuous N)
    (hle : ∀ b ∈ S, N b ≤ 20) {T : ℝ} (hT : 0 ≤ T) :
    (volume {e : E | e.1 ∈ S ∧ 2 * |e.2| ≤ 20 + T - N e.1}).toReal
      = (∫ b in S, (20 - N b)) + T * volume.real S := by
  have hm := body_measurable hS hN T
  have hc : Continuous fun b => 20 + T - N b := by fun_prop
  have hs : ∀ b : E6, volume (Prod.mk b ⁻¹' {e : E | e.1 ∈ S ∧ 2 * |e.2| ≤ 20 + T - N e.1})
      = S.indicator (fun b => ENNReal.ofReal (20 + T - N b)) b := by
    intro b
    by_cases hb : b ∈ S
    · rw [indicator_of_mem hb]
      have : Prod.mk b ⁻¹' {e : E | e.1 ∈ S ∧ 2 * |e.2| ≤ 20 + T - N e.1}
          = Icc (-((20 + T - N b) / 2)) ((20 + T - N b) / 2) := by
        ext α
        simp only [mem_preimage, mem_ofPred_eq, hb, true_and, mem_Icc, ← abs_le]
        constructor <;> intro h <;> linarith
      rw [this, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hb]
      have : Prod.mk b ⁻¹' {e : E | e.1 ∈ S ∧ 2 * |e.2| ≤ 20 + T - N e.1} = ∅ := by
        ext α
        simp only [mem_preimage, mem_ofPred_eq, hb, false_and, mem_empty_iff_false]
      rw [this, measure_empty]
  have hi : IntegrableOn (fun b => 20 + T - N b) S := hc.continuousOn.integrableOn_compact hS
  have h0 : 0 ≤ᵐ[volume.restrict S] fun b => 20 + T - N b := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with b hb
    have := hle b hb
    simp only [Pi.zero_apply]; linarith
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp only [hs]
  rw [lintegral_indicator hS.measurableSet, ← ofReal_integral_eq_lintegral_ofReal hi h0,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h0)]
  have e : ∀ b, 20 + T - N b = (20 - N b) + T := fun b => by ring
  simp only [e]
  have c20 : Continuous fun b => 20 - N b := by fun_prop
  rw [integral_add (c20.continuousOn.integrableOn_compact hS)
    (continuous_const.continuousOn.integrableOn_compact hS), setIntegral_const, smul_eq_mul]
  ring

/-! The payment, of size 199/100. -/

noncomputable def vpay : E6 := ((199/100, 199/100, 0), (-(199/100), -(199/100), 0))
def S : Set E6 := D ∩ {b | b - vpay ∈ D}
noncomputable def N (b : E6) : ℝ := max (M b) (M (b - vpay))

lemma S_compact : IsCompact S :=
  D_compact.inter_right (D_compact.isClosed.preimage (by fun_prop))
lemma N_cont : Continuous N := by have := M_cont; unfold N; fun_prop
lemma N_le {b : E6} (h : b ∈ S) : N b ≤ 20 := max_le (M_le h.1) (M_le h.2)

abbrev F6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Coordinates in which the base of the success set is close to a box. -/
noncomputable def Lam : F6 ≃ₗ[ℝ] E6 where
  toFun u := ((u.1, u.2.2.1 + u.2.2.2.1, u.2.2.1 - u.2.2.2.1),
    (u.2.1, -(u.2.2.2.2.1 + u.2.2.2.2.2), u.2.2.2.2.1 - u.2.2.2.2.2))
  invFun b := (b.1.1, b.2.1, (b.1.2.1 + b.1.2.2) / 2, (b.1.2.1 - b.1.2.2) / 2,
    (-b.2.2.1 + b.2.2.2) / 2, (-b.2.2.1 - b.2.2.2) / 2)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' a b := by ext <;> simp <;> ring
  left_inv z := by ext <;> simp <;> ring
  right_inv e := by ext <;> simp <;> ring

noncomputable def e0 : E6 := ((199/200, 199/200, 0), (-(199/200), -(199/200), 0))
noncomputable def Phi (u : F6) : E6 := Lam u + e0

lemma Lam_cont : Continuous Lam := Lam.toLinearMap.continuous_of_finiteDimensional
lemma Phi_cont : Continuous Phi := Lam_cont.add continuous_const

def box (d a : ℝ) : Set F6 :=
  Icc (-d) d ×ˢ Icc (-d) d ×ˢ Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (-a) a

lemma box_compact (d a : ℝ) : IsCompact (box d a) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))))

lemma box_vol {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    volume.real (box d a) = (2 * d) ^ 2 * (2 * a) ^ 4 := by
  have h : ∀ {s : ℝ}, 0 ≤ s → volume.real (Icc (-s) s) = 2 * s := by
    intro s hs
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  unfold box
  simp only [Measure.volume_eq_prod, measureReal_prod_prod]
  rw [h hd, h ha]; ring

/-- Both signs at once. -/
noncomputable def NB (u : F6) : ℝ :=
  max (0 + |u.2.2.1 + 199/400| + |u.2.2.2.1 + 199/400| + |u.2.2.2.2.1 + 199/400|
        + |u.2.2.2.2.2 + 199/400|)
      (0 + |u.2.2.1 - 199/400| + |u.2.2.2.1 - 199/400| + |u.2.2.2.2.1 - 199/400|
        + |u.2.2.2.2.2 - 199/400|)

lemma NB_cont : Continuous NB := by unfold NB; fun_prop

lemma two_max (s t : ℝ) : max |s + t| |s - t| = |s| + |t| := by
  refine le_antisymm (max_le (abs_add_le _ _) (abs_sub _ _)) ?_
  rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases t with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rw [h, h']
  · exact le_max_of_le_left (le_abs_self _)
  · exact le_max_of_le_right (by linarith [le_abs_self (s - t)])
  · exact le_max_of_le_right (by linarith [neg_abs_le (s - t)])
  · exact le_max_of_le_left (by linarith [neg_abs_le (s + t)])

lemma add_abs_le {s t c : ℝ} (hs : |s| ≤ c) (ht : |t| ≤ c) : |s + t| + |s - t| ≤ 2 * c := by
  rw [abs_le] at hs ht
  rcases abs_cases (s + t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (s - t) with ⟨h', _⟩ | ⟨h', _⟩ <;>
    rw [h, h'] <;> linarith

/-- One side, seen from the box. -/
lemma side_in {p σ δ s t : ℝ} (hp : |p| ≤ 1) (e1 : |σ| = |s + t|) (e2 : |δ| = |s - t|)
    (hs : |s| ≤ 5) (ht : |t| ≤ 5) : (p, σ, δ) ∈ C ∧ m (p, σ, δ) ≤ |s| + |t| := by
  have h := P_le hp δ
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · have := add_abs_le hs ht
    simp only; linarith
  · rw [← two_max, ← e1, ← e2]
    exact max_le_max le_rfl h

lemma Phi_fst (u : F6) : (Phi u).1 = (u.1 + 199/200, u.2.2.1 + u.2.2.2.1 + 199/200,
    u.2.2.1 - u.2.2.2.1) := by simp [Phi, Lam, e0]
lemma Phi_snd (u : F6) : (Phi u).2 = (u.2.1 - 199/200, -(u.2.2.2.2.1 + u.2.2.2.2.2) - 199/200,
    u.2.2.2.2.1 - u.2.2.2.2.2) := by simp [Phi, Lam, e0]; constructor <;> ring
lemma Phi_fst' (u : F6) : (Phi u - vpay).1 = (u.1 - 199/200, u.2.2.1 + u.2.2.2.1 - 199/200,
    u.2.2.1 - u.2.2.2.1) := by
  rw [Prod.fst_sub, Phi_fst]; ext <;> simp [vpay] <;> ring
lemma Phi_snd' (u : F6) : (Phi u - vpay).2 = (u.2.1 + 199/200,
    -(u.2.2.2.2.1 + u.2.2.2.2.2) + 199/200, u.2.2.2.2.1 - u.2.2.2.2.2) := by
  rw [Prod.snd_sub, Phi_snd]; ext <;> simp [vpay] <;> ring

lemma box_in {u : F6} (h : u ∈ box (1/200) (1801/400)) : Phi u ∈ S ∧ N (Phi u) ≤ NB u := by
  obtain ⟨p, q, a, b, c, d⟩ := u
  obtain ⟨hp, hq, ha, hb, hc, hd⟩ := h
  simp only [mem_Icc] at hp hq ha hb hc hd
  have A1 := side_in (p := p + 199/200) (σ := a + b + 199/200) (δ := a - b)
    (s := a + 199/400) (t := b + 199/400)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by congr 1; ring) (by congr 1; ring)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have A2 := side_in (p := q - 199/200) (σ := -(c + d) - 199/200) (δ := c - d)
    (s := c + 199/400) (t := d + 199/400)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [← abs_neg]; congr 1; ring) (by congr 1; ring)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have B1 := side_in (p := p - 199/200) (σ := a + b - 199/200) (δ := a - b)
    (s := a - 199/400) (t := b - 199/400)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by congr 1; ring) (by congr 1; ring)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have B2 := side_in (p := q + 199/200) (σ := -(c + d) + 199/200) (δ := c - d)
    (s := c - 199/400) (t := d - 199/400)
    (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [← abs_neg]; congr 1; ring) (by congr 1; ring)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rw [Phi_fst]; exact A1.1
  · rw [Phi_snd]; exact A2.1
  · rw [Phi_fst']; exact B1.1
  · rw [Phi_snd']; exact B2.1
  · unfold N M NB
    rw [Phi_fst, Phi_snd, Phi_fst', Phi_snd']
    refine max_le_max ?_ ?_
    · have := A1.2; have := A2.2; simp only at *; linarith
    · have := B1.2; have := B2.2; simp only at *; linarith

/-- What membership says about the two outer nodes of one side. -/
lemma side_out {p σ δ : ℝ} (h : (p, σ, δ) ∈ C) : |p| ≤ 1 ∧ |σ| + |δ| ≤ 11 - |p| := by
  have : |δ| - (1 - |p|) ≤ P p δ := le_max_right _ _
  have h2 := h.2
  simp only at h2
  exact ⟨h.1, by linarith⟩

lemma box_out {u : F6} (h : Phi u ∈ S) : u ∈ box (1/200) (1803/400) := by
  obtain ⟨p, q, a, b, c, d⟩ := u
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  rw [Phi_fst] at h1; rw [Phi_snd] at h2; rw [Phi_fst'] at h3; rw [Phi_snd'] at h4
  obtain ⟨p1, s1⟩ := side_out h1
  obtain ⟨p2, s2⟩ := side_out h2
  obtain ⟨p3, s3⟩ := side_out h3
  obtain ⟨p4, s4⟩ := side_out h4
  simp only at p1 s1 p2 s2 p3 s3 p4 s4
  rw [abs_le] at p1 p2 p3 p4
  have f1 := le_abs_self (p + 199/200)
  have f2 := neg_abs_le (q - 199/200)
  have f3 := neg_abs_le (p - 199/200)
  have f4 := le_abs_self (q + 199/200)
  have g1 := le_abs_self (a - b); have g1' := neg_abs_le (a - b)
  have g2 := le_abs_self (c - d); have g2' := neg_abs_le (c - d)
  have k1 := le_abs_self (a + b + 199/200)
  have k2 := neg_abs_le (-(c + d) - 199/200)
  have k3 := neg_abs_le (a + b - 199/200)
  have k4 := le_abs_self (-(c + d) + 199/200)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith

/-- The integral over the box is an iterated integral. -/
lemma box_integral {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    ∫ u in box d a, NB u = (2 * d) ^ 2 *
      step a (199/400) (step a (199/400) (step a (199/400) (step a (199/400) max))) 0 0 := by
  have I : ∀ {s : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ), ∫ x in Icc (-s) s, f x = ∫ x in (-s)..s, f x := by
    intro s hs f
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have K1 : IsCompact (Icc (-a) a ×ˢ Icc (-a) a) := isCompact_Icc.prod isCompact_Icc
  have K2 := (isCompact_Icc (a := -a) (b := a)).prod K1
  have K3 := (isCompact_Icc (a := -a) (b := a)).prod K2
  have K4 := (isCompact_Icc (a := -d) (b := d)).prod K3
  have hNB := NB_cont
  unfold box
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hNB.continuousOn.integrableOn_compact ((isCompact_Icc).prod K4))]
  have s1 : ∀ x : ℝ, ∫ y in Icc (-d) d ×ˢ Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (-a) a,
      NB (x, y) = 2 * d *
      step a (199/400) (step a (199/400) (step a (199/400) (step a (199/400) max))) 0 0 := by
    intro x
    rw [Measure.volume_eq_prod, setIntegral_prod _
      ((show Continuous fun y => NB (x, y) by fun_prop).continuousOn.integrableOn_compact K4)]
    have s2 : ∀ y : ℝ, ∫ z in Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (-a) a, NB (x, y, z)
        = step a (199/400) (step a (199/400) (step a (199/400) (step a (199/400) max))) 0 0 := by
      intro y
      rw [Measure.volume_eq_prod, setIntegral_prod _
        ((show Continuous fun z => NB (x, y, z) by fun_prop).continuousOn.integrableOn_compact
          K3), I ha]
      unfold step
      refine intervalIntegral.integral_congr fun u1 _ => ?_
      rw [Measure.volume_eq_prod, setIntegral_prod _
        ((show Continuous fun z => NB (x, y, u1, z) by fun_prop).continuousOn.integrableOn_compact
          K2), I ha]
      refine intervalIntegral.integral_congr fun u2 _ => ?_
      rw [Measure.volume_eq_prod, setIntegral_prod _
        ((show Continuous fun z => NB (x, y, u1, u2, z) by fun_prop).continuousOn.integrableOn_compact
          K1), I ha]
      refine intervalIntegral.integral_congr fun u3 _ => ?_
      rw [I ha]
      rfl
    simp only [s2]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  simp only [s1]
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

/-- Haar measures: a linear bijection multiplies all volumes by one factor. -/
lemma volume_factor {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure] (L : X ≃ₗ[ℝ] Y) :
    ∃ κ : NNReal, 0 < κ ∧ μ.map L = κ • ν := by
  have : (μ.map L).IsAddHaarMeasure := L.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map L) ν,
    Measure.isAddLeftInvariant_eq_smul (μ.map L) ν⟩

/-- The key inequality: over the base of the success set the mean of `N` is below 10. -/
theorem mean_S : 10 * volume.real S < ∫ b in S, (20 - N b) := by
  obtain ⟨κ, hκ, hmap⟩ := volume_factor (volume : Measure F6) (volume : Measure E6) Lam
  -- the same for `Phi`
  have hmap' : (volume : Measure F6).map Phi = κ • (volume : Measure E6) := by
    have : Phi = (fun b => b + e0) ∘ Lam := rfl
    rw [this, ← Measure.map_map (measurable_add_const _) Lam_cont.measurable, hmap,
      Measure.map_smul, map_add_right_eq_self]
    exact (measurable_add_const _).aemeasurable
  have hS := S_compact.measurableSet
  have hN := N_cont
  have h1 : (κ:ℝ) * ∫ b in S, (10 - N b) = ∫ u in Phi ⁻¹' S, (10 - N (Phi u)) := by
    have c10 : Continuous fun b => 10 - N b := by fun_prop
    rw [← setIntegral_map (f := fun b => 10 - N b) hS c10.aestronglyMeasurable
      Phi_cont.measurable.aemeasurable, hmap',
      Measure.restrict_smul, integral_smul_nnreal_measure]
    rfl
  have hin : box (1/200) (1801/400) ⊆ Phi ⁻¹' S := fun u h => (box_in h).1
  have hout : Phi ⁻¹' S ⊆ box (1/200) (1803/400) := fun u h => box_out h
  have hmS : MeasurableSet (Phi ⁻¹' S) := Phi_cont.measurable hS
  have hmB := (box_compact (1/200) (1801/400)).measurableSet
  have hc : Continuous fun u => 10 - N (Phi u) := by have := Phi_cont; fun_prop
  have hi : IntegrableOn (fun u => 10 - N (Phi u)) (Phi ⁻¹' S) :=
    (hc.continuousOn.integrableOn_compact (box_compact _ _)).mono_set hout
  have h2 : ∫ u in Phi ⁻¹' S, (10 - N (Phi u))
      = (∫ u in box (1/200) (1801/400), (10 - N (Phi u)))
        + ∫ u in Phi ⁻¹' S \ box (1/200) (1801/400), (10 - N (Phi u)) := by
    have := setIntegral_sdiff hmB hi hin
    linarith
  have hfin : volume (Phi ⁻¹' S) ≠ ⊤ :=
    ((measure_mono hout).trans_lt (box_compact _ _).measure_lt_top).ne
  have hfin' : volume (Phi ⁻¹' S \ box (1/200) (1801/400)) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hfin.lt_top).ne
  have h3 : -10 * (volume.real (box (1/200) (1803/400)) - volume.real (box (1/200) (1801/400)))
      ≤ ∫ u in Phi ⁻¹' S \ box (1/200) (1801/400), (10 - N (Phi u)) := by
    have l1 : ∫ _u in Phi ⁻¹' S \ box (1/200) (1801/400), (-10:ℝ)
        ≤ ∫ u in Phi ⁻¹' S \ box (1/200) (1801/400), (10 - N (Phi u)) := by
      refine setIntegral_mono_on (integrableOn_const hfin') (hi.mono_set sdiff_subset)
        (MeasurableSet.diff hmS hmB) fun u hu => ?_
      have := N_le hu.1
      linarith
    rw [setIntegral_const, smul_eq_mul] at l1
    have l2 : volume.real (Phi ⁻¹' S \ box (1/200) (1801/400))
        = volume.real (Phi ⁻¹' S) - volume.real (box (1/200) (1801/400)) :=
      measureReal_sdiff hin hmB hfin
    have l3 : volume.real (Phi ⁻¹' S) ≤ volume.real (box (1/200) (1803/400)) :=
      measureReal_mono hout (box_compact _ _).measure_lt_top.ne
    rw [l2] at l1
    linarith
  have h4 : 10 * volume.real (box (1/200) (1801/400)) - ∫ u in box (1/200) (1801/400), NB u
      ≤ ∫ u in box (1/200) (1801/400), (10 - N (Phi u)) := by
    have k := box_compact (1/200) (1801/400)
    have : ∫ u in box (1/200) (1801/400), (10 - NB u)
        = 10 * volume.real (box (1/200) (1801/400)) - ∫ u in box (1/200) (1801/400), NB u := by
      rw [integral_sub (continuous_const.continuousOn.integrableOn_compact k)
        (NB_cont.continuousOn.integrableOn_compact k), setIntegral_const, smul_eq_mul]
      ring
    rw [← this]
    refine setIntegral_mono_on ((continuous_const.sub NB_cont).continuousOn.integrableOn_compact k)
      (hc.continuousOn.integrableOn_compact k) hmB fun u hu => ?_
    have := (box_in hu).2
    linarith
  rw [box_integral (by norm_num) (by norm_num), box_vol (by norm_num) (by norm_num)] at h4
  rw [box_vol (by norm_num) (by norm_num), box_vol (by norm_num) (by norm_num)] at h3
  have h5 := four_steps (a := 1801/400) (η := 199/400) (by norm_num) (by norm_num)
  have h6 : 0 < (κ:ℝ) * ∫ b in S, (10 - N b) := by
    rw [h1, h2]
    norm_num at h3 h4 h5 ⊢
    linarith
  have h7 : 0 < ∫ b in S, (10 - N b) := pos_of_mul_pos_right h6 κ.2
  have h8 : ∫ b in S, (20 - N b) = (∫ b in S, (10 - N b)) + 10 * volume.real S := by
    have e : ∀ b, 20 - N b = (10 - N b) + 10 := fun b => by ring
    simp only [e]
    have c10 : Continuous fun b => 10 - N b := by fun_prop
    rw [integral_add (c10.continuousOn.integrableOn_compact S_compact)
      (continuous_const.continuousOn.integrableOn_compact S_compact), setIntegral_const, smul_eq_mul]
    ring
  linarith

/-! Back to the network. -/

lemma A_pay : A (pay 7 0 1 (199/100)) = (vpay, 0) := by
  ext <;> simp [A, pay, vpay]

lemma ZE_eq (T : ℝ) : ZE T = {e : E | e.1 ∈ D ∧ 2 * |e.2| ≤ 20 + T - M e.1} := rfl

theorem states_eq {T : ℝ} (hT : 0 ≤ T) :
    states (cap T) 7 = (fun z => A (z - mid T)) ⁻¹' {e : E | e.1 ∈ D ∧ 2 * |e.2| ≤ 20 + T - M e.1} := by
  ext z; rw [mem_states_iff hT, ZE_eq]; rfl

theorem success_eq {T : ℝ} (hT : 0 ≤ T) :
    successStates (cap T) 7 0 1 (199/100)
      = (fun z => A (z - mid T)) ⁻¹' {e : E | e.1 ∈ S ∧ 2 * |e.2| ≤ 20 + T - N e.1} := by
  ext z
  rw [mem_successStates (by decide), mem_states_iff hT, mem_states_iff hT, sub_right_comm,
    map_sub A (z - mid T), A_pay, ZE_eq]
  simp only [mem_preimage, mem_ofPred_eq, S, mem_inter_iff, N, Prod.fst_sub, Prod.snd_sub, sub_zero]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    refine ⟨⟨a, c⟩, ?_⟩
    rcases max_cases (M (A (z - mid T)).1) (M ((A (z - mid T)).1 - vpay)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> assumption
  · rintro ⟨⟨a, c⟩, h⟩
    exact ⟨⟨a, by linarith [le_max_left (M (A (z - mid T)).1) (M ((A (z - mid T)).1 - vpay))]⟩,
      c, by linarith [le_max_right (M (A (z - mid T)).1) (M ((A (z - mid T)).1 - vpay))]⟩

theorem liquidity_formula {T : ℝ} (hT : 0 ≤ T) :
    liquidity (cap T) 7 0 1 (199/100)
      = ((∫ b in S, (20 - N b)) + T * volume.real S) / ((10 + T) * volume.real D) := by
  obtain ⟨κ, hκ, hmap⟩ := volume_factor (volume : Measure St) (volume : Measure E) A
  have hA : Measurable A := (A.toLinearMap.continuous_of_finiteDimensional).measurable
  have key : ∀ (B : Set E6) (_ : IsCompact B) (n : E6 → ℝ) (_ : Continuous n),
      volume ((fun z => A (z - mid T)) ⁻¹' {e : E | e.1 ∈ B ∧ 2 * |e.2| ≤ 20 + T - n e.1})
        = κ * volume {e : E | e.1 ∈ B ∧ 2 * |e.2| ≤ 20 + T - n e.1} := by
    intro B hB n hn
    have hm := body_measurable hB hn T
    have h1 : (fun z => A (z - mid T)) ⁻¹' {e : E | e.1 ∈ B ∧ 2 * |e.2| ≤ 20 + T - n e.1}
        = (fun z => z - mid T) ⁻¹' (A ⁻¹' {e : E | e.1 ∈ B ∧ 2 * |e.2| ≤ 20 + T - n e.1}) := rfl
    rw [h1]
    simp only [sub_eq_add_neg _ (mid T)]
    rw [measure_preimage_add_right, ← Measure.map_apply hA hm, hmap]
    rfl
  unfold liquidity
  rw [success_eq hT, states_eq hT, key S S_compact N N_cont, key D D_compact M M_cont,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_div_mul_left _ _ (by simpa using hκ.ne'),
    fibre_volume S_compact N_cont (fun b => N_le) hT,
    fibre_volume D_compact M_cont (fun b => M_le) hT, mean_D]
  congr 1; ring

/-- On this network the liquidity of the payment falls strictly, on all of `[0, ∞)`, when the
capacity of the edge between nodes 6 and 7 grows. -/
theorem liquidity_strictAnti :
    StrictAntiOn (fun T => liquidity (cap T) 7 0 1 (199/100)) (Ici 0) := by
  intro T hT T' hT' h
  simp only [mem_Ici] at hT hT'
  simp only
  rw [liquidity_formula hT, liquidity_formula hT']
  have hD := D_vol_pos
  have hJ := mean_S
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : 0 < (T' - T) * ((∫ b in S, (20 - N b)) - 10 * volume.real S) * volume.real D := by
    refine mul_pos (mul_pos (by linarith) (by linarith)) hD
  nlinarith

lemma cap_symm (T : ℝ) : ∀ u v, cap T u v = cap T v u := by
  intro u v; fin_cases u <;> fin_cases v <;> rfl

lemma cap_nonneg {T : ℝ} (hT : 0 ≤ T) : ∀ u v, 0 ≤ cap T u v := by
  intro u v; fin_cases u <;> fin_cases v <;> simp [cap, hT]

lemma cap_split (T : ℝ) : ∀ u v : Fin 8, cap T u v = cap 0 u v +
    if (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6) then T else 0 := by
  intro u v
  fin_cases u <;> fin_cases v <;> simp [cap]

lemma cap_change (T T' : ℝ) (u v : Fin 8) (h1 : ¬ (u = 6 ∧ v = 7)) (h2 : ¬ (u = 7 ∧ v = 6)) :
    cap T' u v = cap T u v := by
  rw [cap_split T', cap_split T]; simp only [h1, h2, or_self, ite_false]

/-- Conjecture 5.1, for states measured by the holdings of all nodes but `r`: if `c'` differs from
`c` only in a higher capacity of one edge `ab`, no payment has a lower liquidity under `c'`. -/
def Conjecture51 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c c' : V → V → ℝ) (r x y a b : V) (k : ℝ),
    (∀ u v, c u v = c v u) → (∀ u v, c' u v = c' v u) → (∀ u v, 0 ≤ c u v) →
    (∀ u, c u u = 0) → (∀ u, c' u u = 0) →
    (∀ u v, Relation.ReflTransGen (fun s t => 0 < c s t) u v) →
    x ≠ y → 0 < k → a ≠ b → c a b ≤ c' a b →
    (∀ u v, ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c' u v = c u v) →
    liquidity c r x y k ≤ liquidity c' r x y k

theorem conjecture51_false : ¬ Conjecture51 := by
  intro h
  have conn : ∀ u v : Fin 8, Relation.ReflTransGen (fun s t => 0 < cap 5 s t) u v := by
    have e : ∀ s t : Fin 8, 0 < cap 5 s t → Relation.ReflTransGen (fun s t => 0 < cap 5 s t) s t :=
      fun s t h => Relation.ReflTransGen.single h
    have to6 : ∀ u : Fin 8, Relation.ReflTransGen (fun s t => 0 < cap 5 s t) u 6 := by
      have h2 := e 2 6 (by simp [cap]); have h4 := e 4 6 (by simp [cap])
      intro u
      fin_cases u
      · exact (e 0 2 (by simp [cap])).trans h2
      · exact (e 1 4 (by simp [cap])).trans h4
      · exact h2
      · exact e 3 6 (by simp [cap])
      · exact h4
      · exact e 5 6 (by simp [cap])
      · exact Relation.ReflTransGen.refl
      · exact e 7 6 (by simp [cap])
    have sym : Std.Symm (fun s t : Fin 8 => 0 < cap 5 s t) :=
      ⟨fun s t h => by rw [cap_symm]; exact h⟩
    intro u v
    exact (to6 u).trans ((Relation.ReflTransGen.stdSymm (r := fun s t : Fin 8 => 0 < cap 5 s t)).symm _ _ (to6 v))
  have := h (Fin 8) (cap 5) (cap 10) 7 0 1 6 7 (199/100) (cap_symm _) (cap_symm _)
    (cap_nonneg (by norm_num)) (fun u => by fin_cases u <;> rfl) (fun u => by fin_cases u <;> rfl)
    conn (by decide) (by norm_num) (by decide) (by simp [cap]; norm_num)
    (cap_change 5 10)
  have h' := liquidity_strictAnti (show (5:ℝ) ∈ Ici 0 by simp) (show (10:ℝ) ∈ Ici 0 by simp)
    (by norm_num)
  simp only at h'
  linarith

#print axioms liquidity_strictAnti
#print axioms conjecture51_false
#print axioms success_depends_on_holdings

end PaymentNetwork
