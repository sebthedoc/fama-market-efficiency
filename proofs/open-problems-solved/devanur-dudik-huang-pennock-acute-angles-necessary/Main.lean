import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Devanur, Dudík, Huang, and Pennock (UAI 2015):
# Necessity of Euclidean Acute Angles for Budget Additivity (Quadratic Cost)

Formalization of a **part** of the conjecture in:
  N. R. Devanur, M. Dudík, Z. Huang, D. M. Pennock,
  "Budget Constraints in Prediction Markets", UAI 2015, arXiv:1510.02045v1,
  Introduction (p. 2) and Section 5 (p. 7).

We prove that for EVERY dimension `n : ℕ`, EVERY finite outcome set
`Ω : Finset (EuclideanSpace ℝ (Fin n))`, and the quadratic cost function
`C(q) = (1/2) * ‖q‖²` (where `p(q) = q`, `M̃ = M = conv(Ω)`, and every
`q₀ ∈ M` is arbitrage-free by Proposition C.5(b)):
  if the market is budget additive on `M` (Definition 3.7),
  then the Euclidean acute angles condition (Definition 3.8) holds
  for every face `X ⊆ Ω`.

(By Proposition G.1 of the paper, this is equivalent to Definition 5.1
for the quadratic cost.)
-/

open scoped BigOperators
open Set Finset

namespace DDHP

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Expected utility of moving from `q` to `q'` under outcome/belief `ω`
for the quadratic cost `C(q) = (1/2) ‖q‖²`. -/
noncomputable def quadUtil (q' ω q : E n) : ℝ :=
  inner ℝ (q' - q) ω - (1 / 2 : ℝ) * ‖q'‖ ^ 2 + (1 / 2 : ℝ) * ‖q‖ ^ 2

lemma quadUtil_eq_inner_sub (q' ω q : E n) :
    quadUtil q' ω q = inner ℝ (q' - q) (ω - q) - (1 / 2 : ℝ) * ‖q' - q‖ ^ 2 := by
  unfold quadUtil
  have h1 : ‖q'‖ ^ 2 - ‖q‖ ^ 2 = 2 * inner ℝ (q' - q) q + ‖q' - q‖ ^ 2 := by
    have : q' = (q' - q) + q := by abel
    conv_lhs => rw [this]
    rw [norm_add_sq_real]
    ring
  have h2 : inner ℝ (q' - q) (ω - q) = inner ℝ (q' - q) ω - inner ℝ (q' - q) q :=
    inner_sub_right _ _ _
  linarith

lemma quadUtil_path_indep (q₂ q₁ q₀ ω : E n) :
    quadUtil q₂ ω q₁ + quadUtil q₁ ω q₀ = quadUtil q₂ ω q₀ := by
  unfold quadUtil
  have h : inner ℝ (q₂ - q₁) ω + inner ℝ (q₁ - q₀) ω = inner ℝ (q₂ - q₀) ω := by
    rw [← inner_add_left]
    congr 1
    abel
  linarith

lemma quadUtil_self (q ω : E n) : quadUtil q ω q = 0 := by
  unfold quadUtil; simp

/-- Budget feasibility for moving from `q₀` to `q` with budget `B`. -/
def Feasible (Ω : Finset (E n)) (q₀ : E n) (B : ℝ) (q : E n) : Prop :=
  ∀ ω ∈ Ω, quadUtil q ω q₀ ≥ -B

/-- Optimality: `q ∈ Q̂(B; q₀)` for belief `μ`. -/
def IsOpt (Ω : Finset (E n)) (μ q₀ : E n) (B : ℝ) (q : E n) : Prop :=
  Feasible Ω q₀ B q ∧ ∀ q' : E n, Feasible Ω q₀ B q' → quadUtil q' μ q₀ ≤ quadUtil q μ q₀

/-- Budget additivity on `M = conv(Ω)` (Definition 3.7) for quadratic cost. -/
def BudgetAdditive (Ω : Finset (E n)) : Prop :=
  ∀ μ ∈ convexHull ℝ (Ω : Set (E n)),
  ∀ q₀ ∈ convexHull ℝ (Ω : Set (E n)),
  ∀ B ≥ 0, ∀ B' ≥ 0,
  ∀ q₁ q₂ : E n,
    IsOpt Ω μ q₀ B q₁ →
    IsOpt Ω μ q₁ B' q₂ →
    q₁ ∈ convexHull ℝ (Ω : Set (E n)) ∧
    q₂ ∈ convexHull ℝ (Ω : Set (E n)) ∧
    IsOpt Ω μ q₀ (B + B') q₂

/-- `X ⊆ Ω` is a face of `M = conv(Ω)` (minimizers of a linear functional). -/
def IsFace (Ω X : Finset (E n)) : Prop :=
  X ⊆ Ω ∧ (X = ∅ ∨ ∃ (v : E n) (c : ℝ),
    (∀ x ∈ X, inner ℝ v x = c) ∧
    (∀ ω ∈ Ω, ω ∉ X → inner ℝ v ω > c))

/-- Euclidean acute angles condition for a face `X` (Definition 3.8). -/
def EuclideanAcuteAngles (Ω X : Finset (E n)) : Prop :=
  ∀ ν ∈ convexHull ℝ (Ω : Set (E n)),
  ∀ νhat ∈ affineSpan ℝ (X : Set (E n)),
    (∀ x ∈ X, inner ℝ (ν - νhat) (x - νhat) = 0) →
    ∀ ω ∈ Ω, inner ℝ (ν - νhat) (ω - νhat) ≥ 0

/-- Relative interior witness for `conv(S)`: strictly positive convex combination. -/
def InRelInt (S : Finset (E n)) (p : E n) : Prop :=
  ∃ w : E n → ℝ, (∀ ω ∈ S, 0 < w ω) ∧ (∑ ω ∈ S, w ω = 1) ∧ (∑ ω ∈ S, w ω • ω = p)

lemma inRelInt_mem_convexHull {S : Finset (E n)} {p : E n} (h : InRelInt S p) :
    p ∈ convexHull ℝ (S : Set (E n)) := by
  rcases h with ⟨w, hw_pos, hw_sum, hw_eq⟩
  rw [← hw_eq]
  have hcm := Finset.centerMass_mem_convexHull S (z := id)
    (fun ω hω => le_of_lt (hw_pos ω hω)) (by linarith) (fun ω hω => hω)
  simpa [Finset.centerMass, hw_sum] using hcm

lemma barycenter_inRelInt {S : Finset (E n)} (hS : S.Nonempty) :
    InRelInt S ((1 / (S.card : ℝ)) • ∑ ω ∈ S, ω) := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  refine ⟨fun _ => 1 / (S.card : ℝ), fun _ _ => by positivity, ?_, ?_⟩
  · simp [hcard.ne']
  · rw [← Finset.smul_sum]

lemma convex_combo_inRelInt {S : Finset (E n)} {p r : E n} {τ : ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (E n))) (hr : InRelInt S r) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    InRelInt S ((1 - τ) • p + τ • r) := by
  rw [_root_.convexHull_eq] at hp
  rcases hr with ⟨wr, hwr_pos, hwr_sum, hwr_eq⟩
  rcases hp with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hp_eq⟩
  classical
  -- Map the finite combination onto `S`
  let wp : E n → ℝ := fun ω => ∑ i ∈ t.filter (fun i => z i = ω), w i
  have hwp_nn : ∀ ω ∈ S, 0 ≤ wp ω := fun ω _ =>
    Finset.sum_nonneg (fun i hi => hw_nn i (Finset.mem_filter.mp hi).1)
  have hwp_sum : ∑ ω ∈ S, wp ω = 1 := by
    calc ∑ ω ∈ S, ∑ i ∈ t.filter (fun i => z i = ω), w i
        = ∑ i ∈ t, w i := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hi, _⟩; exact hi
            · intro hi; exact ⟨z i, hz_mem i hi, hi, rfl⟩
          · intro a _ b _ hab
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro i ha hb
            exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      _ = 1 := hw_sum
  have hwp_eq : ∑ ω ∈ S, wp ω • ω = p := by
    calc ∑ ω ∈ S, (∑ i ∈ t.filter (fun i => z i = ω), w i) • ω
        = ∑ ω ∈ S, ∑ i ∈ t.filter (fun i => z i = ω), w i • z i := by
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ i ∈ t, w i • z i := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hi, _⟩; exact hi
            · intro hi; exact ⟨z i, hz_mem i hi, hi, rfl⟩
          · intro a _ b _ hab
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro i ha hb
            exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      _ = p := by simpa [Finset.centerMass, hw_sum] using hp_eq
  refine ⟨fun ω => (1 - τ) * wp ω + τ * wr ω, ?_, ?_, ?_⟩
  · intro ω hω
    have h1 : 0 ≤ (1 - τ) * wp ω := mul_nonneg (by linarith) (hwp_nn ω hω)
    have h2 : 0 < τ * wr ω := mul_pos hτ0 (hwr_pos ω hω)
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwp_sum, hwr_sum]
    ring
  · calc ∑ ω ∈ S, ((1 - τ) * wp ω + τ * wr ω) • ω
        = ∑ ω ∈ S, ((1 - τ) • (wp ω • ω) + τ • (wr ω • ω)) := by
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [add_smul, mul_smul, mul_smul]
      _ = (1 - τ) • (∑ ω ∈ S, wp ω • ω) + τ • (∑ ω ∈ S, wr ω • ω) := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      _ = (1 - τ) • p + τ • r := by rw [hwp_eq, hwr_eq]

lemma mem_convexHull_finset_iff {S : Finset (E n)} {p : E n} :
    p ∈ convexHull ℝ (S : Set (E n)) ↔
      ∃ w : E n → ℝ, (∀ ω ∈ S, 0 ≤ w ω) ∧ (∑ ω ∈ S, w ω = 1) ∧ (∑ ω ∈ S, w ω • ω = p) := by
  constructor
  · intro hp
    rw [_root_.convexHull_eq] at hp
    rcases hp with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hp_eq⟩
    classical
    let wp : E n → ℝ := fun ω => ∑ i ∈ t.filter (fun i => z i = ω), w i
    refine ⟨wp, fun ω _ => Finset.sum_nonneg (fun i hi => hw_nn i (Finset.mem_filter.mp hi).1), ?_, ?_⟩
    · calc ∑ ω ∈ S, ∑ i ∈ t.filter (fun i => z i = ω), w i
          = ∑ i ∈ t, w i := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext i
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨z i, hz_mem i hi, hi, rfl⟩⟩
            · intro a _ b _ hab
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro i ha hb
              exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
        _ = 1 := hw_sum
    · calc ∑ ω ∈ S, (∑ i ∈ t.filter (fun i => z i = ω), w i) • ω
          = ∑ ω ∈ S, ∑ i ∈ t.filter (fun i => z i = ω), w i • z i := by
            refine Finset.sum_congr rfl (fun ω _ => ?_)
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
        _ = ∑ i ∈ t, w i • z i := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext i
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨z i, hz_mem i hi, hi, rfl⟩⟩
            · intro a _ b _ hab
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro i ha hb
              exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
        _ = p := by simpa [Finset.centerMass, hw_sum] using hp_eq
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩
    rw [← hw_eq]
    simpa [Finset.centerMass, hw_sum] using
      Finset.centerMass_mem_convexHull S hw_nn (by linarith) (fun ω hω => hω)

/-- Relative interior ball lemma: if `p ∈ ri conv(S)`, then moving `p` by any sufficiently small
vector in `vectorSpan ℝ S` stays in `ri conv(S)`. -/
lemma inRelInt_ball {S : Finset (E n)} {p : E n} (hp : InRelInt S p) :
    ∃ r₀ > 0, ∀ v ∈ vectorSpan ℝ (S : Set (E n)), ‖v‖ < r₀ → InRelInt S (p + v) := by
  classical
  rcases hp with ⟨w, hw_pos, hw_sum, hw_eq⟩
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw_sum
  -- Linear map from zero-sum coefficient vectors on S to E n
  let H : Submodule ℝ (S → ℝ) := LinearMap.ker (Fintype.linearCombination ℝ (fun _ : S => (1 : ℝ)))
  let L : H →ₗ[ℝ] E n :=
    { toFun := fun c => ∑ ω : S, c.1 ω • ω.1
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have hV_le : vectorSpan ℝ (S : Set (E n)) ≤ LinearMap.range L := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    let c : S → ℝ := fun ω => (if ω.1 = x then 1 else 0) - (if ω.1 = y then 1 else 0)
    have hsum_ite : ∀ a ∈ S, (∑ ω : S, if ω.1 = a then (1 : ℝ) else 0) = 1 := by
      intro a ha
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ a from fun h => hb (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_ite_smul : ∀ a ∈ S, (∑ ω : S, (if ω.1 = a then (1 : ℝ) else 0) • ω.1) = a := by
      intro a ha
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ a from fun h => hb (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc : c ∈ H := by
      simp only [H, LinearMap.mem_ker, Fintype.linearCombination_apply, c, smul_eq_mul, mul_one,
        Finset.sum_sub_distrib]
      rw [hsum_ite x hx, hsum_ite y hy, sub_self]
    refine ⟨⟨c, hc⟩, ?_⟩
    change ∑ ω : S, c ω • ω.1 = x - y
    simp only [c, sub_smul, Finset.sum_sub_distrib]
    rw [hsum_ite_smul x hx, hsum_ite_smul y hy]
  -- Linear right inverse on vectorSpan ℝ S
  let V := vectorSpan ℝ (S : Set (E n))
  let L' : (Submodule.comap L V) →ₗ[ℝ] V :=
    { toFun := fun c => ⟨L c.1, c.2⟩
      map_add' := fun c d => by ext; simp
      map_smul' := fun r c => by ext; simp }
  have hsurj : Function.Surjective L' := by
    rintro ⟨v, hv⟩
    rcases hV_le hv with ⟨c, hc⟩
    exact ⟨⟨c, show L c ∈ V by rw [hc]; exact hv⟩, Subtype.ext hc⟩
  obtain ⟨T, hT⟩ := LinearMap.exists_rightInverse_of_surjective L' (LinearMap.range_eq_top.mpr hsurj)
  -- Continuity of T gives a bound on coordinates
  let T' : V →ₗ[ℝ] (S → ℝ) := (Submodule.subtype _).comp ((Submodule.subtype _).comp T)
  let T'c : V →L[ℝ] (S → ℝ) := T'.toContinuousLinearMap
  let C : ℝ := ‖T'c‖
  have hC_nn : 0 ≤ C := norm_nonneg T'c
  let wmin : ℝ := S.inf' hS w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff hS).mpr (fun ω hω => hw_pos ω hω)
  refine ⟨wmin / (C + 1), div_pos hwmin_pos (by linarith), ?_⟩
  intro v hv hnorm
  let c : S → ℝ := T' ⟨v, hv⟩
  have hc_sum : ∑ ω : S, c ω = 0 := by
    have hmem : ((T ⟨v, hv⟩ : Submodule.comap L V) : H).1 ∈ H := ((T ⟨v, hv⟩ : Submodule.comap L V) : H).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hmem
    simpa [c, T'] using hmem
  have hc_eq : ∑ ω : S, c ω • ω.1 = v := by
    have := congrArg (fun x : V => (x : E n)) (LinearMap.congr_fun hT ⟨v, hv⟩)
    change ∑ ω : S, c ω • ω.1 = v at this
    exact this
  have hc_norm : ∀ ω : S, |c ω| < w ω := by
    intro ω
    have h1 : ‖c ω‖ ≤ ‖c‖ := norm_le_pi_norm c ω
    have h2 : ‖c‖ ≤ C * ‖(⟨v, hv⟩ : V)‖ := T'c.le_opNorm ⟨v, hv⟩
    have h3 : ‖(⟨v, hv⟩ : V)‖ = ‖v‖ := rfl
    have h4 : C * ‖v‖ < wmin := by
      calc C * ‖v‖ ≤ (C + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
        _ < (C + 1) * (wmin / (C + 1)) := by exact mul_lt_mul_of_pos_left hnorm (by linarith)
        _ = wmin := mul_div_cancel₀ wmin (by linarith)
    have h5 : wmin ≤ w ω.1 := Finset.inf'_le w ω.2
    have h6 : |c ω| = ‖c ω‖ := (Real.norm_eq_abs _).symm
    have h7 : |c ω| ≤ C * ‖v‖ := by rw [h6]; exact h1.trans (h3 ▸ h2)
    linarith
  let w' : E n → ℝ := fun ω => if h : ω ∈ S then w ω + c ⟨ω, h⟩ else 0
  refine ⟨w', ?_, ?_, ?_⟩
  · intro ω hω
    simp only [w', dite_eq_left hω]
    have := (abs_lt.mp (hc_norm ⟨ω, hω⟩)).1
    linarith
  · calc ∑ ω ∈ S, w' ω
        = ∑ ω : S, (w ω.1 + c ω) := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl (fun ω _ => by simp [w', ω.2])
      _ = ∑ ω : S, w ω.1 + ∑ ω : S, c ω := Finset.sum_add_distrib
      _ = ∑ ω ∈ S, w ω + 0 := by rw [Finset.sum_coe_sort S w, hc_sum]
      _ = 1 := by rw [hw_sum, add_zero]
  · calc ∑ ω ∈ S, w' ω • ω
        = ∑ ω : S, (w ω.1 + c ω) • ω.1 := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl (fun ω _ => by simp [w', ω.2])
      _ = ∑ ω : S, w ω.1 • ω.1 + ∑ ω : S, c ω • ω.1 := by
          simp [add_smul, Finset.sum_add_distrib]
      _ = ∑ ω ∈ S, w ω • ω + v := by rw [Finset.sum_coe_sort S (fun ω => w ω • ω), hc_eq]
      _ = p + v := by rw [hw_eq]

/-- Helper Lemma 1: if `q ∉ conv(Y ∪ {μ})`, there is a direction `d'` having strictly positive
inner product with `μ - q` and with `y - q` for every `y ∈ Y`. -/
lemma separating_direction {Y : Finset (E n)} {μ q : E n}
    (hq : q ∉ convexHull ℝ ((insert μ Y : Finset (E n)) : Set (E n))) :
    ∃ d' : E n, 0 < inner ℝ d' (μ - q) ∧ ∀ y ∈ Y, 0 < inner ℝ d' (y - q) := by
  let S : Set (E n) := convexHull ℝ ((insert μ Y : Finset (E n)) : Set (E n))
  have hS_ne : S.Nonempty := ⟨μ, subset_convexHull ℝ _ (by simp)⟩
  have hS_conv : Convex ℝ S := convex_convexHull ℝ _
  have hS_comp : IsCompact S := (insert μ Y).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hS_closed : IsClosed S := hS_comp.isClosed
  obtain ⟨z, hz_mem, hz_min⟩ := hS_comp.exists_isMinOn hS_ne ((continuous_id.sub continuous_const).norm.continuousOn)
  have hdz_ne : z - q ≠ 0 := by
    intro h
    have : z = q := sub_eq_zero.mp h
    exact hq (this ▸ hz_mem)
  have hpos : ∀ w ∈ S, 0 < inner ℝ (z - q) (w - q) := by
    intro w hw
    have hproj : inner ℝ (z - q) (w - z) ≥ 0 := by
      by_contra hlt
      push_neg at hlt
      let a := inner ℝ (z - q) (w - z)
      let b := ‖w - z‖ ^ 2
      have hb_pos : 0 < b := by
        have hwz : w - z ≠ 0 := fun h => by simp [h] at hlt
        exact sq_pos_of_pos (norm_pos_iff.mpr hwz)
      let t := min 1 (-a / b)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hb_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le : t ≤ -a / b := min_le_right _ _
      have hwt : (1 - t) • z + t • w ∈ S := hS_conv hz_mem hw (by linarith) ht_pos.le (by ring)
      have hdist : ‖z - q‖ ≤ ‖(1 - t) • z + t • w - q‖ := hz_min hwt
      have hsq : ‖z - q‖ ^ 2 ≤ ‖(z - q) + t • (w - z)‖ ^ 2 := by
        have heq : (1 - t) • z + t • w - q = (z - q) + t • (w - z) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [← heq]
        exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
      rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_of_nonneg ht_pos.le] at hsq
      have htb : t * b ≤ -a := (le_div_iff₀ hb_pos).mp ht_le
      have hquad : 2 * t * a + t ^ 2 * b < 0 := by
        nlinarith [mul_le_mul_of_nonneg_left htb ht_pos.le]
      nlinarith
    have h1 : inner ℝ (z - q) (w - q) = inner ℝ (z - q) (w - z) + ‖z - q‖ ^ 2 := by
      have : w - q = (w - z) + (z - q) := by abel
      rw [this, inner_add_right, real_inner_self_eq_norm_sq]
    have h2 : 0 < ‖z - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdz_ne)
    linarith
  refine ⟨z - q, hpos μ (subset_convexHull ℝ _ (by simp)), fun y hy => ?_⟩
  exact hpos y (subset_convexHull ℝ _ (by simp [hy]))

/-- Helper Lemma 2: if `q ∈ Q̂(B; q₀)` and `Y` is the set of tight outcomes,
then `q ∈ conv(Y ∪ {μ})`. -/
lemma opt_mem_conv_tight {Ω : Finset (E n)} {μ q₀ q : E n} {B : ℝ}
    (hopt : IsOpt Ω μ q₀ B q) :
    let Y := Ω.filter (fun ω => quadUtil q ω q₀ = -B)
    q ∈ convexHull ℝ ((insert μ Y : Finset (E n)) : Set (E n)) := by
  intro Y
  by_contra hnot
  obtain ⟨d', hdμ, hdY⟩ := separating_direction hnot
  have hdn : 0 < ‖d'‖ ^ 2 := by
    have hne : d' ≠ 0 := fun h => by simp [h] at hdμ
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  -- Choose ε > 0 small enough for objective, tight constraints, and slack constraints
  let slack := Ω.filter (fun ω => quadUtil q ω q₀ > -B)
  have hpos_obj : 0 < inner ℝ d' (μ - q) / ‖d'‖ ^ 2 := div_pos hdμ hdn
  -- Bound for each ω ∈ Ω
  have hε_exist : ∃ ε > 0,
      ε * ‖d'‖ ^ 2 < 2 * inner ℝ d' (μ - q) ∧
      (∀ y ∈ Y, ε * ‖d'‖ ^ 2 < 2 * inner ℝ d' (y - q)) ∧
      (∀ ω ∈ slack, -(1 / 2 : ℝ) * ε ^ 2 * ‖d'‖ ^ 2 + ε * inner ℝ d' (ω - q) + (quadUtil q ω q₀ + B) > 0) := by
    let f : E n → ℝ := fun ω =>
      if ω ∈ Y then inner ℝ d' (ω - q) / ‖d'‖ ^ 2
      else if ω ∈ slack then
        (quadUtil q ω q₀ + B) / (|inner ℝ d' (ω - q)| + ‖d'‖ ^ 2 + 1)
      else 1
    let ε_obj : ℝ := min 1 (inner ℝ d' (μ - q) / ‖d'‖ ^ 2)
    have hε_obj_pos : 0 < ε_obj := lt_min zero_lt_one hpos_obj
    let ε_raw : ℝ := if h : Ω.Nonempty then min ε_obj (Ω.inf' h f) else ε_obj
    have hε_raw_pos : 0 < ε_raw := by
      by_cases h : Ω.Nonempty
      · simp only [ε_raw, dif_pos h]
        refine lt_min hε_obj_pos ((Finset.lt_inf'_iff h).mpr (fun ω _ => ?_))
        by_cases hY : ω ∈ Y
        · simp only [f, ite_eq_left hY]; exact div_pos (hdY ω hY) hdn
        · simp only [f, ite_eq_right hY]
          by_cases hSl : ω ∈ slack
          · simp only [ite_eq_left hSl]
            have h1 : 0 < quadUtil q ω q₀ + B := by linarith [(Finset.mem_filter.mp hSl).2]
            have h2 : 0 < |inner ℝ d' (ω - q)| + ‖d'‖ ^ 2 + 1 := by positivity
            exact div_pos h1 h2
          · simp only [ite_eq_right hSl]; exact zero_lt_one
      · simp only [ε_raw, dif_neg h]; exact hε_obj_pos
    let ε : ℝ := ε_raw / 2
    have hε_pos : 0 < ε := half_pos hε_raw_pos
    have hε_le_raw : ε < ε_raw := half_lt_self hε_raw_pos
    have hε_raw_le_obj : ε_raw ≤ ε_obj := by
      by_cases h : Ω.Nonempty
      · simp only [ε_raw, dif_pos h]; exact min_le_left _ _
      · simp only [ε_raw, dif_neg h]; exact le_rfl
    have hε_le1 : ε ≤ 1 := by linarith [min_le_left (1 : ℝ) (inner ℝ d' (μ - q) / ‖d'‖ ^ 2)]
    have hε_lt_f : ∀ ω ∈ Ω, ε < f ω := by
      intro ω hω
      have hne : Ω.Nonempty := ⟨ω, hω⟩
      have h1 : ε_raw ≤ Ω.inf' hne f := by simp only [ε_raw, dif_pos hne]; exact min_le_right _ _
      have h2 : Ω.inf' hne f ≤ f ω := Finset.inf'_le f hω
      linarith
    refine ⟨ε, hε_pos, ?_, ?_, ?_⟩
    · have h1 : ε < inner ℝ d' (μ - q) / ‖d'‖ ^ 2 := by
        linarith [min_le_right (1 : ℝ) (inner ℝ d' (μ - q) / ‖d'‖ ^ 2)]
      have h2 : ε * ‖d'‖ ^ 2 < inner ℝ d' (μ - q) := (lt_div_iff₀ hdn).mp h1
      linarith
    · intro y hy
      have hyΩ : y ∈ Ω := (Finset.mem_filter.mp hy).1
      have h1 : ε < inner ℝ d' (y - q) / ‖d'‖ ^ 2 := by simpa [f, hy] using hε_lt_f y hyΩ
      have h2 : ε * ‖d'‖ ^ 2 < inner ℝ d' (y - q) := (lt_div_iff₀ hdn).mp h1
      linarith [hdY y hy]
    · intro ω hSl
      have hωΩ : ω ∈ Ω := (Finset.mem_filter.mp hSl).1
      have hnotY : ω ∉ Y := by
        intro hY; linarith [(Finset.mem_filter.mp hY).2, (Finset.mem_filter.mp hSl).2]
      have h1 : ε < (quadUtil q ω q₀ + B) / (|inner ℝ d' (ω - q)| + ‖d'‖ ^ 2 + 1) := by
        simpa [f, hnotY, hSl] using hε_lt_f ω hωΩ
      have hden : 0 < |inner ℝ d' (ω - q)| + ‖d'‖ ^ 2 + 1 := by positivity
      have hmul : ε * (|inner ℝ d' (ω - q)| + ‖d'‖ ^ 2 + 1) < quadUtil q ω q₀ + B :=
        (lt_div_iff₀ hden).mp h1
      have habs : -|inner ℝ d' (ω - q)| ≤ inner ℝ d' (ω - q) := neg_abs_le _
      have hsq_le : ε ^ 2 ≤ ε := by nlinarith
      nlinarith
  obtain ⟨ε, hε_pos, hε_μ, hε_Y, hε_slack⟩ := hε_exist
  let q' := q + ε • d'
  have hfeas : Feasible Ω q₀ B q' := by
    intro ω hω
    have hpi : quadUtil q' ω q₀ = quadUtil q' ω q + quadUtil q ω q₀ :=
      (quadUtil_path_indep q' q q₀ ω).symm
    have hstep : quadUtil q' ω q = ε * inner ℝ d' (ω - q) - (1 / 2 : ℝ) * ε ^ 2 * ‖d'‖ ^ 2 := by
      rw [quadUtil_eq_inner_sub]
      have hsub : q' - q = ε • d' := by simp [q']
      rw [hsub, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
      ring
    have hge : quadUtil q ω q₀ ≥ -B := hopt.1 ω hω
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hY : ω ∈ Y := Finset.mem_filter.mpr ⟨hω, heq.symm⟩
      have := hε_Y ω hY
      have hstep_pos : 0 < quadUtil q' ω q := by
        rw [hstep]; nlinarith
      linarith
    · have hSl : ω ∈ slack := Finset.mem_filter.mpr ⟨hω, hgt⟩
      have h1 := hε_slack ω hSl
      rw [hpi, hstep]
      linarith
  have hbetter : quadUtil q' μ q₀ > quadUtil q μ q₀ := by
    have hpi : quadUtil q' μ q₀ = quadUtil q' μ q + quadUtil q μ q₀ :=
      (quadUtil_path_indep q' q q₀ μ).symm
    have hstep : quadUtil q' μ q = ε * inner ℝ d' (μ - q) - (1 / 2 : ℝ) * ε ^ 2 * ‖d'‖ ^ 2 := by
      rw [quadUtil_eq_inner_sub]
      have hsub : q' - q = ε • d' := by simp [q']
      rw [hsub, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
      ring
    rw [hpi, hstep]
    nlinarith
  linarith [hopt.2 q' hfeas]

set_option maxHeartbeats 800000 in
/-- Main theorem (part of DDHP 2015 conjecture):
For the quadratic cost `C(q) = (1/2) ‖q‖²` on any finite outcome set `Ω ⊆ ℝⁿ`,
budget additivity on `M = conv(Ω)` implies Euclidean acute angles on every face `X`. -/
theorem quadratic_acute_angles_necessary {Ω X : Finset (E n)}
    (hba : BudgetAdditive Ω) (hface : IsFace Ω X) (hX_ne : X.Nonempty) :
    EuclideanAcuteAngles Ω X := by
  by_contra hnot
  unfold EuclideanAcuteAngles at hnot
  push_neg at hnot
  obtain ⟨νbar, hνbar_mem, νhat, hνhat_aff, hν_orth, ωstar, hωstar_mem, hobtuse⟩ := hnot
  -- Extract supporting pair (nX, cX) for face X
  have hX_sub : X ⊆ Ω := hface.1
  rcases hface.2 with hX_emp | ⟨nX_raw, cX_raw, hnX_eq_raw, hnX_gt_raw⟩
  · exact hX_ne.ne_empty hX_emp
  have hΩ_ne : Ω.Nonempty := hX_ne.mono hX_sub
  -- Project nX_raw onto V := vectorSpan ℝ Ω
  let V : Submodule ℝ (E n) := vectorSpan ℝ (Ω : Set (E n))
  let nX : E n := V.starProjection nX_raw
  let x₀ : E n := (1 / (X.card : ℝ)) • ∑ x ∈ X, x
  have hx₀_ri : InRelInt X x₀ := barycenter_inRelInt hX_ne
  have hx₀_mem : x₀ ∈ convexHull ℝ (X : Set (E n)) := inRelInt_mem_convexHull hx₀_ri
  have hx₀_aff : x₀ ∈ affineSpan ℝ (X : Set (E n)) := convexHull_subset_affineSpan _ hx₀_mem
  have hnX_memV : nX ∈ V := V.starProjection_apply_mem nX_raw
  let cX : ℝ := inner ℝ nX x₀
  have hnX_diff : ∀ ω ∈ Ω, ∀ x ∈ X, inner ℝ nX (ω - x) = inner ℝ nX_raw (ω - x) := by
    intro ω hω x hx
    have hmem : ω - x ∈ V := vsub_mem_vectorSpan ℝ hω (hX_sub hx)
    have hsub : nX_raw - nX ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal nX_raw
    have : inner ℝ (nX_raw - nX) (ω - x) = 0 := by
      rw [real_inner_comm]; exact hsub (ω - x) hmem
    rw [inner_sub_left] at this
    linarith
  have hnX_x₀ : ∀ x ∈ X, inner ℝ nX (x - x₀) = 0 := by
    intro x hx
    rcases hx₀_ri with ⟨w, _, hw_sum, hw_eq⟩
    have : x - x₀ = ∑ y ∈ X, w y • (x - y) := by
      rw [Finset.sum_congr rfl (fun y _ => smul_sub _ _ _), Finset.sum_sub_distrib,
          ← Finset.sum_smul, hw_sum, one_smul, hw_eq]
    rw [this, inner_sum]
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [real_inner_smul_right, hnX_diff x (hX_sub hx) y hy, inner_sub_right,
        hnX_eq_raw x hx, hnX_eq_raw y hy, sub_self, mul_zero]
  have hnX_eq : ∀ x ∈ X, inner ℝ nX x = cX := by
    intro x hx
    have := hnX_x₀ x hx
    rw [inner_sub_right] at this
    linarith
  have hnX_gt : ∀ ω ∈ Ω, ω ∉ X → inner ℝ nX ω > cX := by
    intro ω hω hnotX
    obtain ⟨x1, hx1⟩ := hX_ne
    have h1 := hnX_diff ω hω x1 hx1
    have h2 := hnX_gt_raw ω hω hnotX
    have h3 := hnX_eq_raw x1 hx1
    have h4 := hnX_eq x1 hx1
    rw [inner_sub_right, inner_sub_right] at h1
    linarith
  -- Step 1: Perturb νbar into ri conv(Ω)
  let r : E n := (1 / (Ω.card : ℝ)) • ∑ ω ∈ Ω, ω
  have hr_ri : InRelInt Ω r := barycenter_inRelInt hΩ_ne
  let A : AffineSubspace ℝ (E n) := affineSpan ℝ (X : Set (E n))
  have hA_ne : (A : Set (E n)).Nonempty := ⟨x₀, hx₀_aff⟩
  let W : Submodule ℝ (E n) := A.direction
  have hproj_r : ∃ rhat ∈ A, ∀ x ∈ X, inner ℝ (r - rhat) (x - rhat) = 0 := by
    let pW := W.starProjection (r - x₀)
    refine ⟨x₀ + pW, ?_, ?_⟩
    · simpa [pW, add_comm, vadd_eq_add] using
        AffineSubspace.vadd_mem_of_mem_direction (W.starProjection_apply_mem (r - x₀)) hx₀_aff
    · intro x hx
      have h1 : x - (x₀ + pW) ∈ W := by
        have hxa : x - x₀ ∈ W := vsub_mem_vectorSpan ℝ (subset_affineSpan ℝ _ hx) hx₀_aff
        have hpW : pW ∈ W := W.starProjection_apply_mem (r - x₀)
        have : x - (x₀ + pW) = (x - x₀) - pW := by abel
        rw [this]; exact W.sub_mem hxa hpW
      have h2 : r - (x₀ + pW) = (r - x₀) - pW := by abel
      rw [h2, real_inner_comm]
      exact (Submodule.sub_starProjection_mem_orthogonal (r - x₀)) _ h1
  obtain ⟨rhat, hrhat_aff, hr_orth⟩ := hproj_r
  -- Affine combination μ = (1 - τ) νbar + τ r, μhat = (1 - τ) νhat + τ rhat
  have hτ_exists : ∃ τ ∈ Ioo (0 : ℝ) 1,
      let μ := (1 - τ) • νbar + τ • r
      let μhat := (1 - τ) • νhat + τ • rhat
      inner ℝ (μ - μhat) (ωstar - μhat) < 0 := by
    let f : ℝ → ℝ := fun τ =>
      inner ℝ (((1 - τ) • νbar + τ • r) - ((1 - τ) • νhat + τ • rhat))
              (ωstar - ((1 - τ) • νhat + τ • rhat))
    have hf_cont : Continuous f := by fun_prop
    have hf0 : f 0 < 0 := by simpa [f] using hobtuse
    have hnhds : {τ : ℝ | f τ < 0} ∈ nhds 0 :=
      (isOpen_lt hf_cont continuous_const).mem_nhds hf0
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    let τ := min (1 / 2 : ℝ) (δ / 2)
    have hτ_pos : 0 < τ := lt_min (by norm_num) (by linarith)
    have hτ_lt1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hτ_ball : τ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨τ, ⟨hτ_pos, hτ_lt1⟩, hδ hτ_ball⟩
  obtain ⟨τ, ⟨hτ_pos, hτ_lt1⟩, hμ_obtuse⟩ := hτ_exists
  let μ := (1 - τ) • νbar + τ • r
  let μhat := (1 - τ) • νhat + τ • rhat
  let d := μ - μhat
  have hμ_ri : InRelInt Ω μ := convex_combo_inRelInt hνbar_mem hr_ri hτ_pos hτ_lt1.le
  have hμ_mem : μ ∈ convexHull ℝ (Ω : Set (E n)) := inRelInt_mem_convexHull hμ_ri
  have hμhat_aff : μhat ∈ A := by
    have : μhat = AffineMap.lineMap νhat rhat τ := by simp [μhat, AffineMap.lineMap_apply_module]
    rw [this]; exact AffineMap.lineMap_mem τ hνhat_aff hrhat_aff
  have hd_orth_X : ∀ x ∈ X, inner ℝ d (x - μhat) = 0 := by
    intro x hx
    have h1 : d = (1 - τ) • (νbar - νhat) + τ • (r - rhat) := by
      simp only [d, μ, μhat, smul_sub]; abel
    have hxν : inner ℝ (νbar - νhat) (x - μhat) = 0 := by
      have : x - μhat = (x - νhat) - τ • (rhat - νhat) := by
        simp only [μhat, smul_sub, sub_smul, one_smul]; abel
      rw [this, inner_sub_right, hν_orth x hx, real_inner_smul_right]
      have hrh : rhat - νhat ∈ W := vsub_mem_vectorSpan ℝ hrhat_aff hνhat_aff
      have hW_orth : ∀ w ∈ W, inner ℝ (νbar - νhat) w = 0 := by
        intro w hw
        have hW_eq : W = vectorSpan ℝ (X : Set (E n)) := direction_affineSpan ℝ (X : Set (E n))
        rw [hW_eq, vectorSpan_def] at hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          change inner ℝ (νbar - νhat) (a - b) = 0
          rw [show a - b = (a - νhat) - (b - νhat) by abel, inner_sub_right, hν_orth a ha, hν_orth b hb, sub_self]
        · exact inner_zero_right _
        · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
        · intro a u _ hu; rw [real_inner_smul_right, hu, mul_zero]
      rw [hW_orth _ hrh, mul_zero, sub_self]
    have hxr : inner ℝ (r - rhat) (x - μhat) = 0 := by
      have : x - μhat = (x - rhat) + (1 - τ) • (rhat - νhat) := by
        simp only [μhat, smul_sub, sub_smul, one_smul]; abel
      rw [this, inner_add_right, hr_orth x hx, real_inner_smul_right]
      have hrh : rhat - νhat ∈ W := vsub_mem_vectorSpan ℝ hrhat_aff hνhat_aff
      have hW_orth : ∀ w ∈ W, inner ℝ (r - rhat) w = 0 := by
        intro w hw
        have hW_eq : W = vectorSpan ℝ (X : Set (E n)) := direction_affineSpan ℝ (X : Set (E n))
        rw [hW_eq, vectorSpan_def] at hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          change inner ℝ (r - rhat) (a - b) = 0
          rw [show a - b = (a - rhat) - (b - rhat) by abel, inner_sub_right, hr_orth a ha, hr_orth b hb, sub_self]
        · exact inner_zero_right _
        · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
        · intro a u _ hu; rw [real_inner_smul_right, hu, mul_zero]
      rw [hW_orth _ hrh, mul_zero, add_zero]
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hxν, hxr]
    ring
  have hd_orth_W : ∀ w ∈ W, inner ℝ d w = 0 := by
    intro w hw
    have hW_eq : W = vectorSpan ℝ (X : Set (E n)) := direction_affineSpan ℝ (X : Set (E n))
    rw [hW_eq, vectorSpan_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      change inner ℝ d (a - b) = 0
      rw [show a - b = (a - μhat) - (b - μhat) by abel, inner_sub_right, hd_orth_X a ha, hd_orth_X b hb, sub_self]
    · simp
    · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
    · intro a u _ hu; rw [real_inner_smul_right, hu, mul_zero]
  have hd_obtuse_x₀ : inner ℝ d (ωstar - x₀) < 0 := by
    have : ωstar - x₀ = (ωstar - μhat) - (x₀ - μhat) := by abel
    rw [this, inner_sub_right, hd_orth_W (x₀ - μhat) (vsub_mem_vectorSpan ℝ hx₀_aff hμhat_aff), sub_zero]
    exact hμ_obtuse
  have hd_ne : d ≠ 0 := fun h => by simp [h] at hd_obtuse_x₀
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hωstar_notX : ωstar ∉ X := by
    intro hmem
    have h1 : inner ℝ d (ωstar - x₀) = 0 :=
      hd_orth_W (ωstar - x₀) (vsub_mem_vectorSpan ℝ (subset_affineSpan ℝ _ hmem) hx₀_aff)
    linarith
  have hnX_μ_gt : inner ℝ nX μ > cX := by
    rcases hμ_ri with ⟨w, hw_pos, hw_sum, hw_eq⟩
    rw [← hw_eq, inner_sum]
    have hterm_ge : ∀ ω ∈ Ω, w ω * cX ≤ w ω * inner ℝ nX ω := fun ω hω =>
      mul_le_mul_of_nonneg_left (by
        by_cases hX : ω ∈ X
        · exact (hnX_eq ω hX).ge
        · exact (hnX_gt ω hω hX).le) (hw_pos ω hω).le
    have hterm_gt : w ωstar * cX < w ωstar * inner ℝ nX ωstar :=
      mul_lt_mul_of_pos_left (hnX_gt ωstar hωstar_mem hωstar_notX) (hw_pos ωstar hωstar_mem)
    have hsum_gt : ∑ ω ∈ Ω, w ω * cX < ∑ ω ∈ Ω, w ω * inner ℝ nX ω :=
      Finset.sum_lt_sum hterm_ge ⟨ωstar, hωstar_mem, hterm_gt⟩
    have hleft : ∑ ω ∈ Ω, w ω * cX = cX := by rw [← Finset.sum_mul, hw_sum, one_mul]
    have hright : ∑ ω ∈ Ω, w ω * inner ℝ nX ω = ∑ ω ∈ Ω, inner ℝ nX (w ω • ω) :=
      Finset.sum_congr rfl (fun ω _ => (real_inner_smul_right _ _ _).symm)
    linarith
  -- Step 2: q₁ = (1/2) x₀ + (1/2) μ
  let q₁ : E n := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • μ
  have hμ_notX : μ ∉ X := by
    intro hmem
    linarith [hnX_eq μ hmem, hnX_μ_gt]
  have hq₁_ri_Ω : InRelInt Ω q₁ := by
    have hx₀_Ω : x₀ ∈ convexHull ℝ (Ω : Set (E n)) :=
      convexHull_mono (by exact_mod_cast hX_sub) hx₀_mem
    have hcb := convex_combo_inRelInt hx₀_Ω hμ_ri (τ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have heq : (1 - (1 / 2 : ℝ)) • x₀ + (1 / 2 : ℝ) • μ = q₁ := by
      simp only [q₁]; norm_num
    rwa [heq] at hcb
  have hq₁_mem : q₁ ∈ convexHull ℝ (Ω : Set (E n)) := inRelInt_mem_convexHull hq₁_ri_Ω
  have hq₁_ri_Xμ : InRelInt (insert μ X) q₁ := by
    rcases hx₀_ri with ⟨wx, hwx_pos, hwx_sum, hwx_eq⟩
    refine ⟨fun ω => if ω = μ then 1 / 2 else (1 / 2) * wx ω, ?_, ?_, ?_⟩
    · intro ω hω
      by_cases hμ : ω = μ
      · simp [hμ]
      · simp only [if_neg hμ]
        have hX : ω ∈ X := (Finset.mem_insert.mp hω).resolve_left hμ
        exact mul_pos (by norm_num) (hwx_pos ω hX)
    · rw [Finset.sum_insert hμ_notX]
      have h0 : (if μ = μ then (1 / 2 : ℝ) else (1 / 2) * wx μ) = 1 / 2 := if_pos rfl
      rw [h0]
      have : ∑ x ∈ X, (if x = μ then (1 / 2 : ℝ) else (1 / 2) * wx x) = (1 / 2) * ∑ x ∈ X, wx x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [ite_eq_right (fun h : x = μ => hμ_notX (by rw [← h]; exact hx))]
      rw [this, hwx_sum]; norm_num
    · rw [Finset.sum_insert hμ_notX]
      dsimp only
      rw [if_pos rfl]
      have : ∑ x ∈ X, (if x = μ then (1 / 2 : ℝ) else (1 / 2) * wx x) • x = (1 / 2 : ℝ) • ∑ x ∈ X, wx x • x := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [ite_eq_right (fun h : x = μ => hμ_notX (by rw [← h]; exact hx)), mul_smul]
      rw [this, hwx_eq]
      rw [show (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • x₀ = q₁ by simp only [q₁]; abel]
  have hd_μq₁ : inner ℝ d (μ - q₁) = (1 / 2 : ℝ) * ‖d‖ ^ 2 := by
    have h1 : μ - q₁ = (1 / 2 : ℝ) • (μ - x₀) := by simp only [q₁]; module
    have h2 : μ - x₀ = d - (x₀ - μhat) := by simp only [d]; abel
    rw [h1, h2, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        hd_orth_W (x₀ - μhat) (vsub_mem_vectorSpan ℝ hx₀_aff hμhat_aff), sub_zero]
  have hq₁_ne_μ : q₁ ≠ μ := by
    intro h; rw [h, sub_self, inner_zero_right] at hd_μq₁; linarith
  -- Step 3: Get balls around q₁ in ri conv(Ω) and ri conv(insert μ X)
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := inRelInt_ball hq₁_ri_Ω
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := inRelInt_ball hq₁_ri_Xμ
  -- Choose B₂ > 0 small enough
  let Bmax : ℝ := Ω.sup' hΩ_ne (fun ω => -quadUtil μ ω q₁)
  have hBmax_pos : 0 < Bmax := by
    have hq₁_eq : ∃ w : E n → ℝ, (∀ ω ∈ Ω, 0 < w ω) ∧ ∑ ω ∈ Ω, w ω = 1 ∧ ∑ ω ∈ Ω, w ω • ω = q₁ := hq₁_ri_Ω
    by_contra hle; push_neg at hle
    have hfeas_μ : Feasible Ω q₁ 0 μ := fun ω hω => by
      have : -quadUtil μ ω q₁ ≤ Bmax := Finset.le_sup' (fun ω => -quadUtil μ ω q₁) hω
      linarith
    have h1 : 0 ≤ ∑ ω ∈ Ω, hq₁_eq.choose ω * quadUtil μ ω q₁ :=
      Finset.sum_nonneg (fun ω hω => mul_nonneg (hq₁_eq.choose_spec.1 ω hω).le (by linarith [hfeas_μ ω hω]))
    have h2 : ∑ ω ∈ Ω, hq₁_eq.choose ω * quadUtil μ ω q₁ = quadUtil μ q₁ q₁ := by
      calc ∑ ω ∈ Ω, hq₁_eq.choose ω * (inner ℝ (μ - q₁) ω - (1/2) * ‖μ‖^2 + (1/2) * ‖q₁‖^2)
          = inner ℝ (μ - q₁) (∑ ω ∈ Ω, hq₁_eq.choose ω • ω) - (1/2) * ‖μ‖^2 + (1/2) * ‖q₁‖^2 := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, hq₁_eq.choose_spec.2.1, one_mul, inner_sum]
            have heq_s : ∑ ω ∈ Ω, hq₁_eq.choose ω * inner ℝ (μ - q₁) ω =
                ∑ ω ∈ Ω, inner ℝ (μ - q₁) (hq₁_eq.choose ω • ω) :=
              Finset.sum_congr rfl (fun ω _ => (real_inner_smul_right _ _ _).symm)
            rw [heq_s]
        _ = quadUtil μ q₁ q₁ := by rw [hq₁_eq.choose_spec.2.2]; simp only [quadUtil]
    have h3 : quadUtil μ q₁ q₁ = -(1/2 : ℝ) * ‖μ - q₁‖ ^ 2 := by
      rw [quadUtil_eq_inner_sub]; simp
    have h4 : 0 < ‖μ - q₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq₁_ne_μ.symm))
    linarith
  let B₂ : ℝ := min (Bmax / 2) (r₀ * min ε₀ r₀ / 2)
  have hB₂_pos : 0 < B₂ := lt_min (by linarith) (by positivity)
  have hB₂_lt_max : B₂ < Bmax := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hB₂_lt_rad : B₂ / r₀ < min ε₀ r₀ := by
    have : B₂ ≤ r₀ * min ε₀ r₀ / 2 := min_le_right _ _
    have hpos_m : 0 < min ε₀ r₀ := lt_min hε₀_pos hr₀_pos
    rw [div_lt_iff₀ hr₀_pos]
    nlinarith
  -- Existence of q₂ ∈ Q̂(B₂; q₁) with q₂ - q₁ ∈ V
  let Fset : Set (E n) := {q : E n | Feasible Ω q₁ B₂ q ∧ q - q₁ ∈ V}
  have hq₁_Fset : q₁ ∈ Fset := ⟨fun ω _ => by simp [quadUtil_self, hB₂_pos.le], by simp⟩
  have hFset_bound : ∀ q ∈ Fset, ‖q - q₁‖ ≤ B₂ / r₀ := by
    intro q ⟨hq_feas, hq_V⟩
    by_cases heq : q - q₁ = 0
    · simp [heq]; positivity
    · have hnorm_pos : 0 < ‖q - q₁‖ := norm_pos_iff.mpr heq
      -- Test point q₁ - (r₀/2) * (q - q₁)/‖q - q₁‖ ∈ conv(Ω)
      have htest : ∀ s ∈ Ioo (0 : ℝ) r₀, ∃ ω ∈ Ω, inner ℝ (q - q₁) (ω - q₁) ≤ -s * ‖q - q₁‖ := by
        intro s ⟨hs0, hsr⟩
        let v := -(s / ‖q - q₁‖) • (q - q₁)
        have hv_V : v ∈ V := V.smul_mem _ hq_V
        have hv_norm : ‖v‖ < r₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hs0 hnorm_pos)]
          have : s / ‖q - q₁‖ * ‖q - q₁‖ = s := div_mul_cancel₀ s hnorm_pos.ne'
          linarith
        have hmem := inRelInt_mem_convexHull (hr₀_ball v hv_V hv_norm)
        rcases (mem_convexHull_finset_iff.mp hmem) with ⟨w, hw_nn, hw_sum, hw_eq⟩
        by_contra hall; push_neg at hall
        have hsum_gt : ∑ ω ∈ Ω, w ω * inner ℝ (q - q₁) (ω - q₁) > -s * ‖q - q₁‖ := by
          have : -s * ‖q - q₁‖ = ∑ ω ∈ Ω, w ω * (-s * ‖q - q₁‖) := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
          rw [this]
          have hne_w : ∃ ω ∈ Ω, 0 < w ω := by
            by_contra h; push_neg at h
            have : ∑ ω ∈ Ω, w ω = 0 := Finset.sum_eq_zero (fun ω hω => le_antisymm (h ω hω) (hw_nn ω hω))
            linarith
          rcases hne_w with ⟨ω0, hω0, hw0⟩
          exact Finset.sum_lt_sum (fun ω hω => mul_le_mul_of_nonneg_left (hall ω hω).le (hw_nn ω hω))
            ⟨ω0, hω0, mul_lt_mul_of_pos_left (hall ω0 hω0) hw0⟩
        have hsum_eq : ∑ ω ∈ Ω, w ω * inner ℝ (q - q₁) (ω - q₁) = -s * ‖q - q₁‖ := by
          calc ∑ ω ∈ Ω, w ω * inner ℝ (q - q₁) (ω - q₁)
              = inner ℝ (q - q₁) (∑ ω ∈ Ω, w ω • ω - q₁) := by
                rw [inner_sub_right, inner_sum]
                have h1 : inner ℝ (q - q₁) q₁ = ∑ ω ∈ Ω, w ω * inner ℝ (q - q₁) q₁ := by
                  rw [← Finset.sum_mul, hw_sum, one_mul]
                rw [h1, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun ω _ => ?_)
                rw [real_inner_smul_right, inner_sub_right]; ring
            _ = inner ℝ (q - q₁) v := by rw [hw_eq]; congr 1; simp [v]
            _ = -s * ‖q - q₁‖ := by
                simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
                field_simp [hnorm_pos.ne']
        linarith
      by_contra hgt; push_neg at hgt
      have hB₂_lt : B₂ < r₀ * ‖q - q₁‖ := by
        have := (div_lt_iff₀ hr₀_pos).mp hgt
        linarith only [this]
      let s := (r₀ + B₂ / ‖q - q₁‖) / 2
      have hs0 : 0 < s := by positivity
      have hsr : s < r₀ := by
        have h1 : B₂ / ‖q - q₁‖ < r₀ := (div_lt_iff₀ hnorm_pos).mpr (by linarith)
        change (r₀ + B₂ / ‖q - q₁‖) / 2 < r₀
        linarith
      obtain ⟨ω, hω, hle⟩ := htest s ⟨hs0, hsr⟩
      have hf := hq_feas ω hω
      rw [quadUtil_eq_inner_sub] at hf
      have hs_gt : B₂ < s * ‖q - q₁‖ := by
        have hlt : B₂ / ‖q - q₁‖ < s := by
          have : B₂ / ‖q - q₁‖ < r₀ := (div_lt_iff₀ hnorm_pos).mpr (by linarith)
          change B₂ / ‖q - q₁‖ < (r₀ + B₂ / ‖q - q₁‖) / 2
          linarith
        exact (div_lt_iff₀ hnorm_pos).mp hlt
      nlinarith [sq_nonneg ‖q - q₁‖]
  have hFset_comp : IsCompact Fset := by
    have hclosed : IsClosed Fset := by
      show IsClosed ({q : E n | Feasible Ω q₁ B₂ q} ∩ {q : E n | q - q₁ ∈ V})
      refine IsClosed.inter ?_ ?_
      · have : {q : E n | Feasible Ω q₁ B₂ q} = ⋂ ω ∈ Ω, {q : E n | -B₂ ≤ quadUtil q ω q₁} := by
          ext q; simp [Feasible]
        rw [this]
        refine isClosed_biInter (fun ω _ => isClosed_le continuous_const ?_)
        unfold quadUtil; fun_prop
      · exact (Submodule.closed_of_finiteDimensional V).preimage (continuous_id.sub continuous_const)
    have hbounded : Bornology.IsBounded Fset := by
      rw [Metric.isBounded_iff_subset_closedBall q₁]
      refine ⟨B₂ / r₀, fun q hq => ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hFset_bound q hq
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  obtain ⟨q₂, hq₂_Fset, hq₂_max⟩ :=
    hFset_comp.exists_isMaxOn ⟨q₁, hq₁_Fset⟩ (by unfold quadUtil; fun_prop : Continuous (fun q => quadUtil q μ q₁)).continuousOn
  have hq₂_opt : IsOpt Ω μ q₁ B₂ q₂ := by
    refine ⟨hq₂_Fset.1, fun q' hq'_feas => ?_⟩
    -- Project q' - q₁ onto V; this preserves all constraints and cannot decrease objective
    let p : E n := q₁ + V.starProjection (q' - q₁)
    have hp_V : p - q₁ ∈ V := by
      simpa [p] using V.starProjection_apply_mem (q' - q₁)
    have horth : ∀ ω ∈ Ω, inner ℝ (q' - p) (ω - q₁) = 0 := by
      intro ω hω
      have hsub : q' - p = (q' - q₁) - V.starProjection (q' - q₁) := by simp [p]; abel
      rw [hsub, real_inner_comm]
      exact (Submodule.sub_starProjection_mem_orthogonal (q' - q₁)) (ω - q₁)
        (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
          (subset_affineSpan ℝ _ hω)
          (convexHull_subset_affineSpan _ hq₁_mem))
    have hp_ge : ∀ ω ∈ Ω, quadUtil p ω q₁ ≥ quadUtil q' ω q₁ := by
      intro ω hω
      rw [quadUtil_eq_inner_sub, quadUtil_eq_inner_sub]
      have hi : inner ℝ (p - q₁) (ω - q₁) = inner ℝ (q' - q₁) (ω - q₁) := by
        have : p - q₁ = (q' - q₁) - (q' - p) := by abel
        rw [this, inner_sub_left, horth ω hω, sub_zero]
      have hnorm : ‖p - q₁‖ ≤ ‖q' - q₁‖ := by
        simpa [p] using Submodule.norm_starProjection_apply_le V (q' - q₁)
      nlinarith [norm_nonneg (p - q₁), norm_nonneg (q' - q₁)]
    have hp_feas : Feasible Ω q₁ B₂ p := fun ω hω => le_trans (hq'_feas ω hω) (hp_ge ω hω)
    have hp_μ : quadUtil p μ q₁ ≥ quadUtil q' μ q₁ := by
      rcases mem_convexHull_finset_iff.mp hμ_mem with ⟨w, _, hw_sum, hw_eq⟩
      rw [quadUtil_eq_inner_sub, quadUtil_eq_inner_sub]
      have horth_μ : inner ℝ (q' - p) (μ - q₁) = 0 := by
        have : μ - q₁ = ∑ ω ∈ Ω, w ω • (ω - q₁) := by
          rw [Finset.sum_congr rfl (fun ω _ => smul_sub _ _ _), Finset.sum_sub_distrib,
              ← Finset.sum_smul, hw_sum, one_smul, hw_eq]
        rw [this, inner_sum]
        exact Finset.sum_eq_zero (fun ω hω => by rw [real_inner_smul_right, horth ω hω, mul_zero])
      have hi : inner ℝ (p - q₁) (μ - q₁) = inner ℝ (q' - q₁) (μ - q₁) := by
        have : p - q₁ = (q' - q₁) - (q' - p) := by abel
        rw [this, inner_sub_left, horth_μ, sub_zero]
      have hnorm : ‖p - q₁‖ ≤ ‖q' - q₁‖ := by
        simpa [p] using Submodule.norm_starProjection_apply_le V (q' - q₁)
      nlinarith [norm_nonneg (p - q₁), norm_nonneg (q' - q₁)]
    exact le_trans hp_μ (hq₂_max ⟨hp_feas, hp_V⟩)
  have hq₂_norm : ‖q₂ - q₁‖ < min ε₀ r₀ := lt_of_le_of_lt (hFset_bound q₂ hq₂_Fset) hB₂_lt_rad
  have hq₂_ne_q₁ : q₂ ≠ q₁ := by
    intro heq
    have hnot_opt : ¬IsOpt Ω μ q₁ B₂ q₁ := by
      intro hopt₁
      -- Move slightly from q₁ toward μ
      let t := min (1 : ℝ) (B₂ / (1 + ‖μ - q₁‖ ^ 2 + Ω.sup' hΩ_ne (fun ω => |inner ℝ (μ - q₁) (ω - q₁)|)))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hB₂_pos (by
        have : 0 ≤ Ω.sup' hΩ_ne (fun ω => |inner ℝ (μ - q₁) (ω - q₁)|) :=
          le_trans (abs_nonneg _) (Finset.le_sup' (fun ω => |inner ℝ (μ - q₁) (ω - q₁)|) hΩ_ne.choose_spec)
        linarith [sq_nonneg ‖μ - q₁‖]))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      let q' := q₁ + t • (μ - q₁)
      have hfeas : Feasible Ω q₁ B₂ q' := by
        intro ω hω
        rw [quadUtil_eq_inner_sub]
        have hsub : q' - q₁ = t • (μ - q₁) := by simp [q']
        rw [hsub, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hsup : |inner ℝ (μ - q₁) (ω - q₁)| ≤ Ω.sup' hΩ_ne (fun ω => |inner ℝ (μ - q₁) (ω - q₁)|) :=
          Finset.le_sup' (fun ω => |inner ℝ (μ - q₁) (ω - q₁)|) hω
        have habs : -|inner ℝ (μ - q₁) (ω - q₁)| ≤ inner ℝ (μ - q₁) (ω - q₁) := neg_abs_le _
        have hden_pos : 0 < 1 + ‖μ - q₁‖ ^ 2 + Ω.sup' hΩ_ne (fun ω => |inner ℝ (μ - q₁) (ω - q₁)|) := by
          linarith [abs_nonneg (inner ℝ (μ - q₁) (ω - q₁)), sq_nonneg ‖μ - q₁‖]
        have ht_bd : t * (1 + ‖μ - q₁‖ ^ 2 + Ω.sup' hΩ_ne (fun ω => |inner ℝ (μ - q₁) (ω - q₁)|)) ≤ B₂ :=
          (le_div_iff₀ hden_pos).mp (min_le_right _ _)
        have hsq_le : t ^ 2 ≤ t := by nlinarith
        nlinarith [sq_nonneg ‖μ - q₁‖]
      have hbetter : quadUtil q' μ q₁ > quadUtil q₁ μ q₁ := by
        rw [quadUtil_self, quadUtil_eq_inner_sub]
        have hsub : q' - q₁ = t • (μ - q₁) := by simp [q']
        rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hpos : 0 < ‖μ - q₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq₁_ne_μ.symm))
        nlinarith
      linarith [hopt₁.2 q' hfeas]
    exact hnot_opt (heq ▸ hq₂_opt)
  have hq₂_ne_μ : q₂ ≠ μ := by
    intro heq
    obtain ⟨ω, hω, hge⟩ := Finset.exists_mem_eq_sup' hΩ_ne (fun ω => -quadUtil μ ω q₁)
    have hf := hq₂_opt.1 ω hω
    rw [heq] at hf
    linarith
  -- Step 4: Show q₂ ∉ conv(insert μ X)
  have hq₂_not_conv : q₂ ∉ convexHull ℝ ((insert μ X : Finset (E n)) : Set (E n)) := by
    intro hmem
    -- Since ‖q₂ - q₁‖ < ε₀, q₂ ∈ ri conv(insert μ X)
    have hq₂_V_Xμ : q₂ - q₁ ∈ vectorSpan ℝ ((insert μ X : Finset (E n)) : Set (E n)) := by
      exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (convexHull_subset_affineSpan _ hmem)
        (convexHull_subset_affineSpan _ (inRelInt_mem_convexHull hq₁_ri_Xμ))
    have hq₂_ri : InRelInt (insert μ X) q₂ :=
      by
        have := hε₀_ball (q₂ - q₁) hq₂_V_Xμ (lt_of_lt_of_le hq₂_norm (min_le_left _ _))
        simpa [add_sub_cancel] using this
    rcases hq₂_ri with ⟨w₂, hw₂_pos, hw₂_sum, hw₂_eq⟩
    let lam₂ : ℝ := w₂ μ
    have hlam₂_pos : 0 < lam₂ := hw₂_pos μ (Finset.mem_insert_self _ _)
    have hlam₂_lt1 : lam₂ < 1 := by
      have hx_sum : 0 < ∑ x ∈ X, w₂ x :=
        Finset.sum_pos (fun x hx => hw₂_pos x (Finset.mem_insert_of_mem hx)) hX_ne
      rw [Finset.sum_insert hμ_notX] at hw₂_sum
      linarith
    let z₂ : E n := (1 / (1 - lam₂)) • ∑ x ∈ X, w₂ x • x
    have hz₂_ri : InRelInt X z₂ := by
      refine ⟨fun x => w₂ x / (1 - lam₂), fun x hx => div_pos (hw₂_pos x (Finset.mem_insert_of_mem hx)) (by linarith), ?_, ?_⟩
      · rw [← Finset.sum_div]
        have : ∑ x ∈ X, w₂ x = 1 - lam₂ := by rw [Finset.sum_insert hμ_notX] at hw₂_sum; linarith
        rw [this, div_self (by linarith)]
      · show ∑ x ∈ X, (w₂ x / (1 - lam₂)) • x = (1 / (1 - lam₂)) • ∑ x ∈ X, w₂ x • x
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [smul_smul, div_eq_mul_inv, one_div, mul_comm]
    have hq₂_eq_z₂ : q₂ = (1 - lam₂) • z₂ + lam₂ • μ := by
      have : (1 - lam₂) • z₂ = ∑ x ∈ X, w₂ x • x := by
        rw [show z₂ = (1 / (1 - lam₂)) • ∑ x ∈ X, w₂ x • x from rfl, smul_smul,
            mul_one_div_cancel (by linarith : 1 - lam₂ ≠ 0), one_smul]
      rw [this, ← hw₂_eq, Finset.sum_insert hμ_notX]; abel
    -- Tight set X₂ for q₂ from q₁
    let X₂ : Finset (E n) := Ω.filter (fun ω => quadUtil q₂ ω q₁ = -B₂)
    have hq₂_conv_X₂ : q₂ ∈ convexHull ℝ ((insert μ X₂ : Finset (E n)) : Set (E n)) :=
      opt_mem_conv_tight hq₂_opt
    have hX₂_ne : X₂.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hq₂_conv_X₂
      exact hq₂_ne_μ hq₂_conv_X₂
    obtain ⟨x₂0, hx₂0⟩ := hX₂_ne
    let v := q₂ - q₁
    let c := inner ℝ v x₂0
    have hv_eq : ∀ x ∈ X₂, inner ℝ v x = c := by
      intro x hx
      have h1 := (Finset.mem_filter.mp hx).2
      have h2 := (Finset.mem_filter.mp hx₂0).2
      have heq : quadUtil q₂ x q₁ = quadUtil q₂ x₂0 q₁ := h1.trans h2.symm
      unfold quadUtil at heq; linarith
    have hv_ge : ∀ ω ∈ Ω, inner ℝ v ω ≥ c := by
      intro ω hω
      have h1 := hq₂_opt.1 ω hω
      have h2 := (Finset.mem_filter.mp hx₂0).2
      unfold quadUtil at h1 h2; linarith
    -- Show X ⊆ X₂
    have hX_sub_X₂ : X ⊆ X₂ := by
      rcases mem_convexHull_finset_iff.mp hq₂_conv_X₂ with ⟨u, hu_nn, hu_sum, hu_eq⟩
      let α : ℝ := if μ ∈ X₂ then 0 else u μ
      have hα_nn : 0 ≤ α := by
        by_cases h : μ ∈ X₂ <;> simp [α, h, hu_nn]
      have hα_lt1 : α < 1 := by
        by_cases h : μ ∈ X₂
        · simp [α, h]
        · have hle : α ≤ 1 := by
            have := Finset.single_le_sum (fun ω hω => hu_nn ω hω) (Finset.mem_insert_self μ X₂)
            simpa [α, h, hu_sum] using this
          rcases eq_or_lt_of_le hle with h1 | hlt
          · exfalso
            have hzero : ∀ x ∈ X₂, u x = 0 := by
              intro x hx
              have hsum : u μ + ∑ y ∈ X₂, u y = 1 := by rwa [Finset.sum_insert h] at hu_sum
              have : ∑ y ∈ X₂, u y = 0 := by simp [α, h] at h1; linarith
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hu_nn y (Finset.mem_insert_of_mem hy))).mp this x hx
            rw [← hu_eq, Finset.sum_insert h] at hq₂_ne_μ
            have h1μ : u μ = 1 := by simpa [α, h] using h1
            have : ∑ x ∈ X₂, u x • x = 0 := Finset.sum_eq_zero (fun x hx => by simp [hzero x hx])
            exact hq₂_ne_μ (by simp [h1μ, this])
          · exact hlt
      let y₂ : E n := (1 / (1 - α)) • (q₂ - α • μ)
      have hy₂_conv_X₂ : y₂ ∈ convexHull ℝ (X₂ : Set (E n)) := by
        by_cases h : μ ∈ X₂
        · simp only [y₂, α, ite_eq_left h, sub_zero, div_one, one_smul, zero_smul]
          have hmem_ins : q₂ ∈ convexHull ℝ (X₂ : Set (E n)) := by
            have heq : (insert μ X₂ : Finset (E n)) = X₂ := Finset.insert_eq_of_mem h
            rw [heq] at hq₂_conv_X₂
            exact hq₂_conv_X₂
          exact hmem_ins
        · have hsum_X₂ : ∑ x ∈ X₂, u x = 1 - α := by
            rw [Finset.sum_insert h] at hu_sum; simp [α, h]; linarith
          have hq₂_sub : q₂ - α • μ = ∑ x ∈ X₂, u x • x := by
            rw [← hu_eq, Finset.sum_insert h]; simp [α, h]
          refine mem_convexHull_finset_iff.mpr ⟨fun x => u x / (1 - α),
            fun x hx => div_nonneg (hu_nn x (Finset.mem_insert_of_mem hx)) (by linarith),
            ?_, ?_⟩
          · rw [← Finset.sum_div, hsum_X₂, div_self (by linarith)]
          · rw [show y₂ = (1 / (1 - α)) • (q₂ - α • μ) from rfl, hq₂_sub, Finset.smul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [smul_smul, show 1 / (1 - α) * u x = u x / (1 - α) by ring]
      have hy₂_nX : inner ℝ nX y₂ ≥ cX := by
        rcases mem_convexHull_finset_iff.mp hy₂_conv_X₂ with ⟨wy, hwy_nn, hwy_sum, hwy_eq⟩
        rw [← hwy_eq, inner_sum]
        calc cX = ∑ x ∈ X₂, wy x * cX := by rw [← Finset.sum_mul, hwy_sum, one_mul]
          _ ≤ ∑ x ∈ X₂, wy x * inner ℝ nX x := Finset.sum_le_sum (fun x hx =>
              mul_le_mul_of_nonneg_left (by
                have hxΩ := (Finset.mem_filter.mp hx).1
                by_cases hX : x ∈ X
                · exact (hnX_eq x hX).ge
                · exact (hnX_gt x hxΩ hX).le) (hwy_nn x hx))
          _ = ∑ x ∈ X₂, inner ℝ nX (wy x • x) := Finset.sum_congr rfl (fun x _ => (real_inner_smul_right _ _ _).symm)
      have hz₂_nX : inner ℝ nX z₂ = cX := by
        rcases hz₂_ri with ⟨wz, _, hwz_sum, hwz_eq⟩
        rw [← hwz_eq, inner_sum]
        calc ∑ x ∈ X, inner ℝ nX (wz x • x)
            = ∑ x ∈ X, wz x * cX := Finset.sum_congr rfl (fun x hx => by rw [real_inner_smul_right, hnX_eq x hx])
          _ = cX := by rw [← Finset.sum_mul, hwz_sum, one_mul]
      have hα_le_lam₂ : α ≤ lam₂ := by
        have h1 : inner ℝ nX q₂ = cX + lam₂ * (inner ℝ nX μ - cX) := by
          rw [hq₂_eq_z₂, inner_add_right, real_inner_smul_right nX z₂ (1 - lam₂),
              real_inner_smul_right nX μ lam₂, hz₂_nX]
          ring
        have h2 : inner ℝ nX q₂ ≥ cX + α * (inner ℝ nX μ - cX) := by
          have hq₂_y₂ : q₂ = (1 - α) • y₂ + α • μ := by
            have hy₂_smul : (1 - α) • y₂ = q₂ - α • μ := by
              change (1 - α) • ((1 / (1 - α)) • (q₂ - α • μ)) = q₂ - α • μ
              rw [smul_smul, mul_one_div_cancel (by linarith only [hα_lt1] : 1 - α ≠ 0), one_smul]
            rw [hy₂_smul]; abel
          have hi : inner ℝ nX q₂ = (1 - α) * inner ℝ nX y₂ + α * inner ℝ nX μ := by
            rw [hq₂_y₂, inner_add_right]
            exact congrArg₂ (· + ·) (real_inner_smul_right nX y₂ (1 - α)) (real_inner_smul_right nX μ α)
          have hmul : (1 - α) * cX ≤ (1 - α) * inner ℝ nX y₂ :=
            mul_le_mul_of_nonneg_left hy₂_nX (by linarith only [hα_lt1])
          linarith only [hi, hmul]
        nlinarith only [h1, h2, hnX_μ_gt]
      have hy₂_v : inner ℝ v y₂ = c := by
        rcases mem_convexHull_finset_iff.mp hy₂_conv_X₂ with ⟨wy, _, hwy_sum, hwy_eq⟩
        rw [← hwy_eq, inner_sum]
        calc ∑ x ∈ X₂, inner ℝ v (wy x • x)
            = ∑ x ∈ X₂, wy x * c := Finset.sum_congr rfl (fun x hx => by rw [real_inner_smul_right, hv_eq x hx])
          _ = c := by rw [← Finset.sum_mul, hwy_sum, one_mul]
      have hz₂_v_ge : inner ℝ v z₂ ≥ c := by
        rcases hz₂_ri with ⟨wz, hwz_pos, hwz_sum, hwz_eq⟩
        rw [← hwz_eq, inner_sum]
        calc c = ∑ x ∈ X, wz x * c := by rw [← Finset.sum_mul, hwz_sum, one_mul]
          _ ≤ ∑ x ∈ X, wz x * inner ℝ v x := Finset.sum_le_sum (fun x hx =>
              mul_le_mul_of_nonneg_left (hv_ge x (hX_sub hx)) (hwz_pos x hx).le)
          _ = ∑ x ∈ X, inner ℝ v (wz x • x) := Finset.sum_congr rfl (fun x _ => (real_inner_smul_right _ _ _).symm)
      have hμ_v_ge : inner ℝ v μ ≥ c := by
        rcases mem_convexHull_finset_iff.mp hμ_mem with ⟨wμ, hwμ_nn, hwμ_sum, hwμ_eq⟩
        rw [← hwμ_eq, inner_sum]
        calc c = ∑ ω ∈ Ω, wμ ω * c := by rw [← Finset.sum_mul, hwμ_sum, one_mul]
          _ ≤ ∑ ω ∈ Ω, wμ ω * inner ℝ v ω := Finset.sum_le_sum (fun ω hω =>
              mul_le_mul_of_nonneg_left (hv_ge ω hω) (hwμ_nn ω hω))
          _ = ∑ ω ∈ Ω, inner ℝ v (wμ ω • ω) := Finset.sum_congr rfl (fun ω _ => (real_inner_smul_right _ _ _).symm)
      have hy₂_combo : y₂ = ((1 - lam₂) / (1 - α)) • z₂ + ((lam₂ - α) / (1 - α)) • μ := by
        have hsub : q₂ - α • μ = (1 - lam₂) • z₂ + (lam₂ - α) • μ := by
          rw [hq₂_eq_z₂]; module
        change (1 / (1 - α)) • (q₂ - α • μ) = ((1 - lam₂) / (1 - α)) • z₂ + ((lam₂ - α) / (1 - α)) • μ
        rw [hsub, smul_add]
        congr 1
        · rw [smul_smul]; congr 1; ring
        · rw [smul_smul]; congr 1; ring
      have hz₂_v_eq : inner ℝ v z₂ = c := by
        have hy₂_v' : ((1 - lam₂) / (1 - α)) * inner ℝ v z₂ + ((lam₂ - α) / (1 - α)) * inner ℝ v μ = c := by
          rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, ← hy₂_combo]
          exact hy₂_v
        have hpos1 : 0 < (1 - lam₂) / (1 - α) := div_pos (by linarith only [hlam₂_lt1]) (by linarith only [hα_lt1])
        have hnn2 : 0 ≤ (lam₂ - α) / (1 - α) := div_nonneg (by linarith only [hα_le_lam₂]) (by linarith only [hα_lt1])
        have hsum1 : (1 - lam₂) / (1 - α) + (lam₂ - α) / (1 - α) = 1 := by
          rw [← add_div]; have : (1 - lam₂) + (lam₂ - α) = 1 - α := by ring
          rw [this, div_self (by linarith only [hα_lt1])]
        have hc_split : c = ((1 - lam₂) / (1 - α)) * c + ((lam₂ - α) / (1 - α)) * c := by
          have := congrArg (· * c) hsum1.symm; linarith only [this]
        have ht2 : ((lam₂ - α) / (1 - α)) * c ≤ ((lam₂ - α) / (1 - α)) * inner ℝ v μ :=
          mul_le_mul_of_nonneg_left hμ_v_ge hnn2
        have h1_le : ((1 - lam₂) / (1 - α)) * inner ℝ v z₂ ≤ ((1 - lam₂) / (1 - α)) * c := by
          linarith only [hy₂_v', ht2, hc_split]
        have h2_le : inner ℝ v z₂ ≤ c := by
          by_contra hgt; push Not at hgt
          have := mul_lt_mul_of_pos_left hgt hpos1
          linarith only [h1_le, this]
        linarith only [h2_le, hz₂_v_ge]
      -- Since z₂ ∈ ri conv(X), every x ∈ X satisfies inner ℝ v x = c
      intro x hx
      refine Finset.mem_filter.mpr ⟨hX_sub hx, ?_⟩
      have hv_x_eq : inner ℝ v x = c := by
        by_contra hne
        have hgt : inner ℝ v x > c := lt_of_le_of_ne (hv_ge x (hX_sub hx)) (Ne.symm hne)
        rcases hz₂_ri with ⟨wz, hwz_pos, hwz_sum, hwz_eq⟩
        have hsum_gt : ∑ y ∈ X, wz y * c < ∑ y ∈ X, wz y * inner ℝ v y :=
          Finset.sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (hv_ge y (hX_sub hy)) (hwz_pos y hy).le)
            ⟨x, hx, mul_lt_mul_of_pos_left hgt (hwz_pos x hx)⟩
        have hleft : ∑ y ∈ X, wz y * c = c := by rw [← Finset.sum_mul, hwz_sum, one_mul]
        have hright : ∑ y ∈ X, wz y * inner ℝ v y = inner ℝ v z₂ := by
          rw [← hwz_eq, inner_sum]
          exact Finset.sum_congr rfl (fun y _ => (real_inner_smul_right _ _ _).symm)
        linarith
      have h1 := (Finset.mem_filter.mp hx₂0).2
      have h2 := hv_eq x₂0 hx₂0
      unfold quadUtil at h1 ⊢
      linarith
    -- Now v = q₂ - q₁ is in Wᗮ and in W + ℝ • d, so v = λ • d
    have hv_orth_W : ∀ w ∈ W, inner ℝ v w = 0 := by
      intro w hw
      have hW_eq : W = vectorSpan ℝ (X : Set (E n)) := direction_affineSpan ℝ (X : Set (E n))
      rw [hW_eq, vectorSpan_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        change inner ℝ v (a - b) = 0
        rw [inner_sub_right, hv_eq a (hX_sub_X₂ ha), hv_eq b (hX_sub_X₂ hb), sub_self]
      · simp
      · intro u₁ u₂ _ _ h₁ h₂; rw [inner_add_right, h₁, h₂, add_zero]
      · intro a u _ hu; rw [real_inner_smul_right, hu, mul_zero]
    -- Write v = w₀ + λ • d with w₀ ∈ W
    have hv_decomp : ∃ w₀ ∈ W, ∃ lam : ℝ, v = w₀ + lam • d := by
      have hv_span : v ∈ vectorSpan ℝ ((insert μ X : Finset (E n)) : Set (E n)) := hq₂_V_Xμ
      rw [vectorSpan_def] at hv_span
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        have hmem_decomp : ∀ p ∈ (insert μ X : Finset (E n)), ∃ wp ∈ W, ∃ lp : ℝ, p - μhat = wp + lp • d := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hX
          · exact ⟨0, W.zero_mem, 1, by simp [d]⟩
          · exact ⟨p - μhat, vsub_mem_vectorSpan ℝ (subset_affineSpan ℝ _ hX) hμhat_aff, 0, by simp⟩
        obtain ⟨wa, hwa, la, ha_eq⟩ := hmem_decomp a ha
        obtain ⟨wb, hwb, lb, hb_eq⟩ := hmem_decomp b hb
        refine ⟨wa - wb, W.sub_mem hwa hwb, la - lb, ?_⟩
        change a - b = wa - wb + (la - lb) • d
        rw [show a - b = (a - μhat) - (b - μhat) by abel, ha_eq, hb_eq, sub_smul]; abel
      · exact ⟨0, W.zero_mem, 0, by simp⟩
      · rintro _ _ _ _ ⟨w₁, hw₁, l₁, rfl⟩ ⟨w₂, hw₂, l₂, rfl⟩
        exact ⟨w₁ + w₂, W.add_mem hw₁ hw₂, l₁ + l₂, by rw [add_smul]; abel⟩
      · rintro s _ _ ⟨w₁, hw₁, l₁, rfl⟩
        exact ⟨s • w₁, W.smul_mem s hw₁, s * l₁, by rw [smul_add, mul_smul]⟩
    obtain ⟨w₀, hw₀, lam, hv_eq_d⟩ := hv_decomp
    have hw₀_zero : w₀ = 0 := by
      have h1 : inner ℝ v w₀ = 0 := hv_orth_W w₀ hw₀
      rw [hv_eq_d, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
          hd_orth_W w₀ hw₀, mul_zero, add_zero] at h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hv_lam : v = lam • d := by simp [hv_eq_d, hw₀_zero]
    have hlam_pos : 0 < lam := by
      have hge := hq₂_opt.2 q₁ (fun ω _ => by simp [quadUtil_self, hB₂_pos.le])
      rw [quadUtil_self, quadUtil_eq_inner_sub] at hge
      change 0 ≤ inner ℝ v (μ - q₁) - (1/2) * ‖v‖ ^ 2 at hge
      rw [hv_lam, real_inner_smul_left, hd_μq₁, norm_smul] at hge
      have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq₂_ne_q₁))
      have hnorm_v : ‖v‖ ^ 2 = (‖lam‖ * ‖d‖) ^ 2 := by rw [hv_lam, norm_smul, Real.norm_eq_abs]
      have hlam_hd : 0 < lam * ((1 / 2 : ℝ) * ‖d‖ ^ 2) := by nlinarith only [hge, hsq_pos, hnorm_v]
      exact pos_of_mul_pos_left hlam_hd (by linarith only [hd_sq_pos])
    -- Contradiction with acute angle inequality at ωstar
    have hv_x₀ : inner ℝ v x₀ = c := by
      rcases hx₀_ri with ⟨wx, _, hwx_sum, hwx_eq⟩
      rw [← hwx_eq, inner_sum]
      calc ∑ x ∈ X, inner ℝ v (wx x • x)
          = ∑ x ∈ X, wx x * c := Finset.sum_congr rfl (fun x hx => by rw [real_inner_smul_right, hv_eq x (hX_sub_X₂ hx)])
        _ = c := by rw [← Finset.sum_mul, hwx_sum, one_mul]
    have hge_ω : inner ℝ v (ωstar - x₀) ≥ 0 := by
      rw [inner_sub_right, hv_x₀]; linarith [hv_ge ωstar hωstar_mem]
    rw [hv_lam, real_inner_smul_left] at hge_ω
    have hneg_lam : lam * inner ℝ d (ωstar - x₀) < 0 :=
      mul_neg_of_pos_of_neg hlam_pos hd_obtuse_x₀
    linarith only [hge_ω, hneg_lam]
  -- Step 5: Construct q₀ = q₁ - δ • nX ∈ ri conv(Ω) and contradict budget additivity
  obtain ⟨δ, hδ_pos, hq₀_ri⟩ : ∃ δ : ℝ, 0 < δ ∧ InRelInt Ω (q₁ - δ • nX) := by
    have hnX_pos : 0 < ‖nX‖ + 1 := by positivity
    let δ := r₀ / (2 * (‖nX‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hv_V : (-δ) • nX ∈ V := V.smul_mem _ hnX_memV
    have hv_norm : ‖(-δ) • nX‖ < r₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      have : δ * ‖nX‖ ≤ δ * (‖nX‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      have : δ * (‖nX‖ + 1) = r₀ / 2 := by simp [δ]; field_simp [hnX_pos.ne']
      linarith
    exact ⟨δ, hδ_pos, by simpa [sub_eq_add_neg, neg_smul] using hr₀_ball ((-δ) • nX) hv_V hv_norm⟩
  let q₀ : E n := q₁ - δ • nX
  have hq₀_mem : q₀ ∈ convexHull ℝ (Ω : Set (E n)) := inRelInt_mem_convexHull hq₀_ri
  let B₁ : ℝ := -quadUtil q₁ x₀ q₀
  have hB₁_pos : 0 < B₁ := by
    have h1 : B₁ = inner ℝ (q₁ - q₀) (q₀ - x₀) + (1 / 2 : ℝ) * ‖q₁ - q₀‖ ^ 2 := by
      unfold B₁; rw [quadUtil_eq_inner_sub]
      have : inner ℝ (q₁ - q₀) (x₀ - q₀) = -inner ℝ (q₁ - q₀) (q₀ - x₀) := by
        rw [← inner_neg_right]; congr 1; abel
      linarith
    have hsub : q₁ - q₀ = δ • nX := by simp [q₀]
    rw [h1, hsub, real_inner_smul_left]
    have hq₀_nX_gt : inner ℝ nX (q₀ - x₀) > 0 := by
      rcases hq₀_ri with ⟨w, hw_pos, hw_sum, hw_eq⟩
      have hq₀_eq_w : q₀ = ∑ ω ∈ Ω, w ω • ω := hw_eq.symm
      rw [inner_sub_right, hq₀_eq_w, inner_sum]
      have hterm_ge : ∀ ω ∈ Ω, w ω * cX ≤ w ω * inner ℝ nX ω := fun ω hω =>
        mul_le_mul_of_nonneg_left (by
          by_cases hX : ω ∈ X
          · exact (hnX_eq ω hX).ge
          · exact (hnX_gt ω hω hX).le) (hw_pos ω hω).le
      have hterm_gt : w ωstar * cX < w ωstar * inner ℝ nX ωstar :=
        mul_lt_mul_of_pos_left (hnX_gt ωstar hωstar_mem hωstar_notX) (hw_pos ωstar hωstar_mem)
      have hsum_gt := Finset.sum_lt_sum hterm_ge ⟨ωstar, hωstar_mem, hterm_gt⟩
      have hleft : ∑ ω ∈ Ω, w ω * cX = cX := by rw [← Finset.sum_mul, hw_sum, one_mul]
      have hright : ∑ ω ∈ Ω, w ω * inner ℝ nX ω = ∑ ω ∈ Ω, inner ℝ nX (w ω • ω) :=
        Finset.sum_congr rfl (fun ω _ => (real_inner_smul_right _ _ _).symm)
      linarith
    nlinarith [sq_nonneg ‖δ • nX‖]
  have hq₁_tight_X : ∀ x ∈ X, quadUtil q₁ x q₀ = -B₁ := by
    intro x hx
    unfold B₁ quadUtil
    have hsub : q₁ - q₀ = δ • nX := by simp [q₀]
    rw [hsub, real_inner_smul_left, real_inner_smul_left, hnX_eq x hx]
    have hx₀_c : inner ℝ nX x₀ = cX := rfl
    rw [hx₀_c]; ring
  have hq₁_slack_notX : ∀ ω ∈ Ω, ω ∉ X → quadUtil q₁ ω q₀ > -B₁ := by
    intro ω hω hnotX
    unfold B₁ quadUtil
    have hsub : q₁ - q₀ = δ • nX := by simp [q₀]
    rw [hsub, real_inner_smul_left, real_inner_smul_left]
    have hgt := hnX_gt ω hω hnotX
    have hx₀_c : inner ℝ nX x₀ = cX := rfl
    rw [hx₀_c]; nlinarith
  have hq₁_opt : IsOpt Ω μ q₀ B₁ q₁ := by
    refine ⟨fun ω hω => ?_, fun q' hq'_feas => ?_⟩
    · by_cases hX : ω ∈ X
      · exact (hq₁_tight_X ω hX).ge
      · exact (hq₁_slack_notX ω hω hX).le
    · have hpi := (quadUtil_path_indep q' q₁ q₀ μ).symm
      rw [hpi, quadUtil_eq_inner_sub]
      have hμ_sub : μ - q₁ = q₁ - x₀ := by simp only [q₁]; module
      have hle_inner : inner ℝ (q' - q₁) (μ - q₁) ≤ 0 := by
        rw [hμ_sub]
        rcases hx₀_ri with ⟨wx, hwx_pos, hwx_sum, hwx_eq⟩
        have hdecomp : q₁ - x₀ = ∑ x ∈ X, wx x • (q₁ - x) := by
          rw [Finset.sum_congr rfl (fun x _ => smul_sub _ _ _), Finset.sum_sub_distrib,
              ← Finset.sum_smul, hwx_sum, one_smul, hwx_eq]
        rw [hdecomp, inner_sum]
        refine Finset.sum_nonpos (fun x hx => ?_)
        rw [real_inner_smul_right]
        refine mul_nonpos_of_nonneg_of_nonpos (hwx_pos x hx).le ?_
        have hfeas_x : quadUtil q' x q₀ ≥ -B₁ := hq'_feas x (hX_sub hx)
        have htight_x := hq₁_tight_X x hx
        have hpi_x := (quadUtil_path_indep q' q₁ q₀ x).symm
        have hq'x : 0 ≤ quadUtil q' x q₁ := by linarith
        rw [quadUtil_eq_inner_sub] at hq'x
        have : inner ℝ (q' - q₁) (q₁ - x) = -inner ℝ (q' - q₁) (x - q₁) := by
          rw [← inner_neg_right]; congr 1; abel
        nlinarith [sq_nonneg ‖q' - q₁‖]
      nlinarith [sq_nonneg ‖q' - q₁‖]
  -- Apply budget additivity!
  have hq₂_opt_sum : IsOpt Ω μ q₀ (B₁ + B₂) q₂ :=
    (hba μ hμ_mem q₀ hq₀_mem B₁ hB₁_pos.le B₂ hB₂_pos.le q₁ q₂ hq₁_opt hq₂_opt).2.2
  let Y : Finset (E n) := Ω.filter (fun ω => quadUtil q₂ ω q₀ = -(B₁ + B₂))
  have hY_sub_X : Y ⊆ X := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyΩ, hy_tight⟩
    by_contra hnotX
    have h1 := hq₁_slack_notX y hyΩ hnotX
    have h2 := hq₂_opt.1 y hyΩ
    have hpi := quadUtil_path_indep q₂ q₁ q₀ y
    linarith
  have hq₂_conv_Y : q₂ ∈ convexHull ℝ ((insert μ Y : Finset (E n)) : Set (E n)) :=
    opt_mem_conv_tight hq₂_opt_sum
  have hq₂_conv_X : q₂ ∈ convexHull ℝ ((insert μ X : Finset (E n)) : Set (E n)) :=
    convexHull_mono (by intro z hz; simp only [mem_coe, Finset.mem_insert] at hz ⊢; exact hz.imp_right (fun h => hY_sub_X h)) hq₂_conv_Y
  exact hq₂_not_conv hq₂_conv_X

end DDHP

#print axioms DDHP.quadratic_acute_angles_necessary
