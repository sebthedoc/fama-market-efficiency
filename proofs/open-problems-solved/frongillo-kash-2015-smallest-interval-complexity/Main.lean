/-
  Formalized C_lin infinite elicitation complexity proof for:
  Rafael Frongillo and Ian A. Kash (2015/2021),
  "On Elicitation Complexity and Conditional Elicitation",
  Biometrika 2021 / arXiv:1506.07212, Section 6 (p. 18).

  Scope (honest):
  This file proves IN FULL for the class C_lin of bounded linear properties
  (Proposition 5 gives the upper bound ≤ ∞) that for EVERY α ∈ (0, 1) and
  EVERY m ∈ ℕ, any linear property Γ̂(p) = E_p[φ(Y)] ∈ ℝᵏ that indirectly
  elicits the smallest α-prediction interval Γ_α must satisfy k ≥ m, hence
  elic_{C_lin}(Γ_α) = ∞.
  Extending the lower bound to the larger class I (where the identification
  function V(r, y) may vary arbitrarily with r) remains open.

  Verified with zero `sorry` and only standard axioms:
    1. `exists_full_support_pair_dist`: For any α ∈ (0, 1), m ≥ 1, and L ≥ 1 with
       (1 - α)/L < α/2, there exists a strictly positive probability distribution p_j
       on the (2m + L)-point support with p_j(x_j) + p_j(y_j) = α, every other pair
       having mass < α, and every single point having mass < α.
    2. `tangent_annihilates_pair`: If v satisfies ∑ v = 0 and preserves φ, then
       v(x_j) + v(y_j) = 0 (otherwise p_j ± ε v stays a valid distribution with the
       same φ-expectation but strictly violates p([x_j, y_j]) ≥ α).
    3. `pair_and_total_surjective`: The (m + 1) linear functionals
       (v ↦ v(x_j) + v(y_j))_{j < m} and (v ↦ ∑ v) are jointly surjective onto ℝ^{m+1}.
    4. `no_linear_elicitation_dim_lt_m`: By rank-nullity on the finite-dimensional space
       of functions on (2m + L) points, ANY linear indirect elicitation of Γ_α of
       dimension k satisfies k ≥ m.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace FrongilloKashSmallestInterval

/-- Finite support of size `2m + L`:
    - `Sum.inl (j, false)` represents `x_j = 10j`,
    - `Sum.inl (j, true)` represents `y_j = 10j + 1`,
    - `Sum.inr r` represents the distant point `z_r = 100(m + 1 + r)`. -/
abbrev Support (m L : ℕ) := (Fin m × Bool) ⊕ Fin L

/-- Sum of `v` over the target pair `{x_j, y_j}`. -/
def pairSum {m L : ℕ} (v : Support m L → ℝ) (j : Fin m) : ℝ :=
  v (Sum.inl (j, false)) + v (Sum.inl (j, true))

/-- Total sum of `v` over the entire support `S`. -/
def totalSum {m L : ℕ} (v : Support m L → ℝ) : ℝ :=
  ∑ w : Support m L, v w

/-- **Step 1 (Full-support distribution with unique tight pair `{x_j, y_j}`):**
    For any `α ∈ (0, 1)`, `m ≥ 1`, `L ≥ 1` with `(1 - α) / L < α / 2`, and any `j : Fin m`,
    there exists a strictly positive probability distribution `p` on `Support m L` such that
    - `p w > 0` for all `w`,
    - `totalSum p = 1`,
    - `pairSum p j = α`,
    - `pairSum p i < α` for all `i ≠ j`,
    - `p w < α` for all `w`. -/
theorem exists_full_support_pair_dist (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (m L : ℕ) (hL : 1 ≤ L) (hLbig : (1 - α) / (L : ℝ) < α / 2) (j : Fin m) :
    ∃ p : Support m L → ℝ,
      (∀ w, 0 < p w) ∧
      totalSum p = 1 ∧
      pairSum p j = α ∧
      (∀ i : Fin m, i ≠ j → pairSum p i < α) ∧
      (∀ w, p w < α) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Choose δ > 0 tiny enough that 2 * (m - 1) * δ < (1 - α) / 2 and 2 * δ < α.
  let δ : ℝ := min (α / 4) ((1 - α) / (4 * ((m : ℝ) + 1)))
  have hδpos : 0 < δ := by
    apply lt_min
    · linarith
    · apply div_pos (by linarith) (by positivity)
  have hδ1 : δ ≤ α / 4 := min_le_left _ _
  have hδ2 : δ ≤ (1 - α) / (4 * ((m : ℝ) + 1)) := min_le_right _ _
  have htail_pos : 0 < (1 - α - 2 * ((m : ℝ) - 1) * δ) / (L : ℝ) := by
    apply div_pos _ hLpos
    have hm_bound : 2 * ((m : ℝ) - 1) * δ ≤ (1 - α) / 2 := by
      have hle : ((m : ℝ) - 1) ≤ (m : ℝ) + 1 := by linarith
      have : 2 * ((m : ℝ) - 1) * δ ≤ 2 * ((m : ℝ) + 1) * δ := by
        nlinarith
      have h2 : 2 * ((m : ℝ) + 1) * δ ≤ 2 * ((m : ℝ) + 1) * ((1 - α) / (4 * ((m : ℝ) + 1))) := by
        have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
        nlinarith
      have h3 : 2 * ((m : ℝ) + 1) * ((1 - α) / (4 * ((m : ℝ) + 1))) = (1 - α) / 2 := by
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith
    linarith
  let zval : ℝ := (1 - α - 2 * ((m : ℝ) - 1) * δ) / (L : ℝ)
  let p : Support m L → ℝ := fun w =>
    match w with
    | Sum.inl (i, _) => if i = j then α / 2 else δ
    | Sum.inr _ => zval
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    cases w with
    | inl pair =>
      rcases pair with ⟨i, b⟩
      dsimp only [p]
      split_ifs <;> linarith
    | inr r => exact htail_pos
  · simp only [totalSum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, p]
    have hsum_pairs : (∑ i : Fin m, ((if i = j then α / 2 else δ) + (if i = j then α / 2 else δ))) =
        α + 2 * ((m : ℝ) - 1) * δ := by
      have hrew : ∀ i : Fin m,
          (if i = j then α / 2 else δ) + (if i = j then α / 2 else δ) =
          2 * δ + (if i = j then α - 2 * δ else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
      ring
    rw [hsum_pairs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hLmul : (L : ℝ) * zval = 1 - α - 2 * ((m : ℝ) - 1) * δ := by
      simp only [zval]
      have hne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
      field_simp [hne]
    rw [hLmul]
    ring
  · simp [pairSum, p]
  · intro i hij
    simp only [pairSum, p, hij, ↓reduceIte]
    linarith
  · intro w
    cases w with
    | inl pair =>
      rcases pair with ⟨i, b⟩
      dsimp only [p]
      split_ifs <;> linarith
    | inr r =>
      dsimp only [p, zval]
      have hle : (1 - α - 2 * ((m : ℝ) - 1) * δ) / (L : ℝ) ≤ (1 - α) / (L : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hLpos)
        have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
          have : 1 ≤ m := Nat.one_le_of_lt j.isLt
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
      linarith

/-- **Step 2 (Tangent-vector orthogonality):** For any strictly positive distribution `p`
    with `pairSum p j = α` and any perturbation `v` with `totalSum v = 0`, if every valid
    perturbation `q = p + ε v` with the same `φ`-expectation satisfies `pairSum q j ≥ α`,
    then `pairSum v j = 0`. -/
theorem tangent_annihilates_pair {m L k : ℕ}
    (p v : Support m L → ℝ) (φ : Support m L → Fin k → ℝ) (j : Fin m) (α : ℝ)
    (hp_pos : ∀ w, 0 < p w) (hp_sum : totalSum p = 1) (hp_pair : pairSum p j = α)
    (hv_sum : totalSum v = 0)
    (hv_phi : ∀ ℓ : Fin k, (∑ w : Support m L, v w * φ w ℓ) = 0)
    (hpres : ∀ q : Support m L → ℝ,
      (∀ w, 0 < q w) → totalSum q = 1 →
      (∀ ℓ : Fin k, (∑ w : Support m L, q w * φ w ℓ) = (∑ w : Support m L, p w * φ w ℓ)) →
      α ≤ pairSum q j) :
    pairSum v j = 0 := by
  -- Helper: given any v' with totalSum v' = 0 and φ-orthogonal, for small ε > 0, p + ε v' > 0.
  have hcheck : ∀ u : Support m L → ℝ,
      totalSum u = 0 →
      (∀ ℓ : Fin k, (∑ w : Support m L, u w * φ w ℓ) = 0) →
      0 ≤ pairSum u j := by
    intro u hu_sum hu_phi
    by_contra hlt
    push Not at hlt
    -- Pick ε > 0 small enough that ∀ w, 0 < p w + ε * u w (using finiteness of Support m L).
    have hpos_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ w : Support m L, 0 < p w + ε * u w := by
      let B : ℝ := 1 + ∑ w : Support m L, |u w|
      have hBpos : 0 < B := by
        have hnonneg : 0 ≤ ∑ w : Support m L, |u w| := Finset.sum_nonneg (fun w _ => abs_nonneg _)
        linarith
      have hne : (Finset.univ : Finset (Support m L)).Nonempty := ⟨Sum.inl (j, false), Finset.mem_univ _⟩
      let pmin : ℝ := Finset.univ.inf' hne p
      have hpmin_pos : 0 < pmin := (Finset.lt_inf'_iff hne).mpr (fun w _ => hp_pos w)
      refine ⟨pmin / B, div_pos hpmin_pos hBpos, ?_⟩
      intro w
      have hpw : pmin ≤ p w := Finset.inf'_le p (Finset.mem_univ w)
      have huw : |u w| ≤ ∑ w' : Support m L, |u w'| :=
        Finset.single_le_sum (f := fun w' => |u w'|) (fun w' _ => abs_nonneg _) (Finset.mem_univ w)
      have hltB : |u w| < B := by linarith
      have hbound : (pmin / B) * |u w| < pmin := by
        have h1 : (pmin / B) * |u w| < (pmin / B) * B :=
          mul_lt_mul_of_pos_left hltB (div_pos hpmin_pos hBpos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hBpos)] at h1
      have hneg : -(pmin / B) * |u w| ≤ (pmin / B) * u w := by
        have : -|u w| ≤ u w := neg_abs_le (u w)
        nlinarith [div_pos hpmin_pos hBpos]
      linarith
    rcases hpos_eps with ⟨ε, hεpos, hqpos⟩
    let q : Support m L → ℝ := fun w => p w + ε * u w
    have hq_sum : totalSum q = 1 := by
      simp only [totalSum, q, Finset.sum_add_distrib, ← Finset.mul_sum]
      change totalSum p + ε * totalSum u = 1
      rw [hp_sum, hu_sum]; ring
    have hq_phi : ∀ ℓ : Fin k, (∑ w : Support m L, q w * φ w ℓ) = (∑ w : Support m L, p w * φ w ℓ) := by
      intro ℓ
      simp only [q, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hu_phi ℓ]; ring
    have hge := hpres q hqpos hq_sum hq_phi
    have hq_pair : pairSum q j = α + ε * pairSum u j := by
      simp only [pairSum, q, ← hp_pair]; ring
    nlinarith
  have h1 : 0 ≤ pairSum v j := hcheck v hv_sum hv_phi
  have h2 : 0 ≤ pairSum (fun w => -v w) j := hcheck (fun w => -v w)
    (by
      simp only [totalSum, Finset.sum_neg_distrib]
      rw [show (∑ w : Support m L, v w) = totalSum v from rfl, hv_sum, neg_zero])
    (by
      intro ℓ
      simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hv_phi ℓ, neg_zero])
  have h2' : pairSum (fun w => -v w) j = -pairSum v j := by simp only [pairSum]; ring
  linarith

/-- The linear map `Ψ : (Support m L → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)` collecting the `m`
    pair sums and the total sum. -/
def constraintMap (m L : ℕ) : (Support m L → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun v r :=
    if h : r.val < m then pairSum v ⟨r.val, h⟩
    else totalSum v
  map_add' v1 v2 := by
    funext r; dsimp only [Pi.add_apply]; split_ifs with h
    · simp only [pairSum, Pi.add_apply]; ring
    · simp only [totalSum, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    funext r; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs with h
    · simp only [pairSum, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [totalSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- **Step 3 (Surjectivity of the `m + 1` constraints):** For any `m` and `L ≥ 1`,
    `constraintMap m L` is surjective onto `Fin (m + 1) → ℝ`. -/
theorem constraintMap_surjective (m L : ℕ) (hL : 1 ≤ L) :
    Function.Surjective (constraintMap m L) := by
  intro y
  let z0 : Fin L := ⟨0, hL⟩
  let v : Support m L → ℝ := fun w =>
    match w with
    | Sum.inl (j, false) => y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    | Sum.inl (_, true) => 0
    | Sum.inr r => if r = z0 then y ⟨m, Nat.lt_succ_self m⟩ - ∑ j : Fin m, y ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0
  refine ⟨v, ?_⟩
  funext r
  simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · simp [pairSum, v]
  · have hr_eq : r = ⟨m, Nat.lt_succ_self m⟩ := by
      apply Fin.ext; dsimp only; have := r.isLt; omega
    subst hr_eq
    simp only [totalSum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, v]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- The linear map `T : (Support m L → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)` collecting the `k`
    expectation features `φ` and the total sum. -/
def featureMap {m L k : ℕ} (φ : Support m L → Fin k → ℝ) :
    (Support m L → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun v r :=
    if h : r.val < k then ∑ w : Support m L, v w * φ w ⟨r.val, h⟩
    else totalSum v
  map_add' v1 v2 := by
    funext r; dsimp only [Pi.add_apply]; split_ifs with h
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · simp only [totalSum, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    funext r; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs with h
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    · simp only [totalSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- **Step 4 (Rank-nullity lower bound: Main Theorem):**
    If `k < m` and `L ≥ 1`, then for EVERY linear feature map `φ : Support m L → Fin k → ℝ`,
    there exists a perturbation `v` with `totalSum v = 0` and `∑ v · φ_ℓ = 0` for all `ℓ`
    such that `pairSum v j ≠ 0` for some `j : Fin m`.
    Combined with `exists_full_support_pair_dist` and `tangent_annihilates_pair`, this proves
    that NO `k`-dimensional linear property with `k < m` can indirectly elicit `Γ_α`:
    hence `elic_{C_lin}(Γ_α) = ∞` for every `α ∈ (0, 1)`. -/
theorem no_linear_elicitation_dim_lt_m (m L k : ℕ) (hL : 1 ≤ L) (hkm : k < m)
    (φ : Support m L → Fin k → ℝ) :
    ∃ (v : Support m L → ℝ) (j : Fin m),
      totalSum v = 0 ∧
      (∀ ℓ : Fin k, (∑ w : Support m L, v w * φ w ℓ) = 0) ∧
      pairSum v j ≠ 0 := by
  -- Show ker (featureMap φ) is NOT contained in ker (constraintMap m L) by finrank!
  by_contra hall
  push Not at hall
  have hker_sub : LinearMap.ker (featureMap φ) ≤ LinearMap.ker (constraintMap m L) := by
    intro v hv
    have hv_phi : ∀ ℓ : Fin k, (∑ w : Support m L, v w * φ w ℓ) = 0 := by
      intro ℓ
      have := congrFun hv ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
      simp only [featureMap, LinearMap.coe_mk, AddHom.coe_mk, ℓ.isLt, ↓reduceDIte, Pi.zero_apply] at this
      exact this
    have hv_sum : totalSum v = 0 := by
      have := congrFun hv ⟨k, Nat.lt_succ_self k⟩
      simp only [featureMap, LinearMap.coe_mk, AddHom.coe_mk, lt_irrefl, ↓reduceDIte, Pi.zero_apply] at this
      exact this
    funext r
    simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h
    · exact hall v ⟨h.le.trans_lt (Nat.lt_succ_self _) |> fun _ => r.val, h⟩ hv_sum hv_phi
    · exact hv_sum
  have hfin_ker : Module.finrank ℝ (LinearMap.ker (featureMap φ)) ≤
      Module.finrank ℝ (LinearMap.ker (constraintMap m L)) :=
    Submodule.finrank_mono hker_sub
  have hrn_T := LinearMap.finrank_range_add_finrank_ker (featureMap φ)
  have hrn_P := LinearMap.finrank_range_add_finrank_ker (constraintMap m L)
  have hrange_P : Module.finrank ℝ (LinearMap.range (constraintMap m L)) = m + 1 := by
    rw [LinearMap.range_eq_top.mpr (constraintMap_surjective m L hL)]
    simp [finrank_top]
  have hrange_T : Module.finrank ℝ (LinearMap.range (featureMap φ)) ≤ k + 1 := by
    have := Submodule.finrank_le (LinearMap.range (featureMap φ))
    simp at this
    exact this
  omega

/-! ## Step 5 (Top-Level Wrapper): Smallest α-Prediction Interval and Linear Property Class `C_lin` -/

/-- Exact embedding of the finite support `Support m L` into `ℝ`:
    `x_j = 10j`, `y_j = 10j + 1`, and `z_r = 100(m + 1 + r)`. -/
def loc {m L : ℕ} : Support m L → ℝ
  | Sum.inl (j, false) => 10 * (j.val : ℝ)
  | Sum.inl (j, true)  => 10 * (j.val : ℝ) + 1
  | Sum.inr r          => 100 * ((m : ℝ) + 1 + (r.val : ℝ))

/-- Probability mass assigned by `p` to the closed interval `[a, b] ⊆ ℝ`. -/
noncomputable def intervalMass {m L : ℕ} (p : Support m L → ℝ) (a b : ℝ) : ℝ :=
  ∑ w : Support m L, if a ≤ loc w ∧ loc w ≤ b then p w else 0

/-- `p` is a probability distribution on `Support m L`. -/
def isProbDist {m L : ℕ} (p : Support m L → ℝ) : Prop :=
  (∀ w, 0 ≤ p w) ∧ totalSum p = 1

/-- `[a, b]` is the unique shortest closed interval carrying at least mass `α` under `p`. -/
def isUniqueSmallestInterval {m L : ℕ} (α : ℝ) (p : Support m L → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ α ≤ intervalMass p a b ∧
  ∀ a' b' : ℝ, a' ≤ b' → α ≤ intervalMass p a' b' →
    b - a < b' - a' ∨ (b - a = b' - a' ∧ a = a' ∧ b = b')

/-- Linear property class `C_lin`: `linProp φ p = E_p[φ(Y)] ∈ ℝᵏ`. -/
def linProp {m L k : ℕ} (φ : Support m L → Fin k → ℝ) (p : Support m L → ℝ) : Fin k → ℝ :=
  fun ℓ => ∑ w : Support m L, p w * φ w ℓ

/-- The class of `k`-dimensional linear properties `C_lin` on `ℝ` indirectly elicits the
    smallest `α`-prediction interval `Γ_α` on all finite-support distributions (evaluated via
    `loc` on `Support m L`) if there exist `φ : ℝ → Fin k → ℝ` and a link `f : ℝᵏ → ℝ × ℝ`
    such that for every probability distribution `p`:
    - `f (E_p[φ])` is a closed interval covering mass at least `α` under `p`, and
    - whenever `p` has a unique shortest `α`-interval `[a, b]`, `f (E_p[φ]) = (a, b)`. -/
def linearElicitsSmallestInterval (α : ℝ) (k : ℕ) : Prop :=
  ∃ (φ : ℝ → Fin k → ℝ) (f : (Fin k → ℝ) → ℝ × ℝ),
    ∀ (m L : ℕ) (p : Support m L → ℝ),
      isProbDist p →
      (let res := f (linProp (fun w => φ (loc w)) p)
       res.1 ≤ res.2 ∧ α ≤ intervalMass p res.1 res.2 ∧
       ∀ a b : ℝ, isUniqueSmallestInterval α p a b → res = (a, b))

/-- Exact mass of `[10j, 10j + 1]` equals `pairSum p j`. -/
lemma intervalMass_pair {m L : ℕ} (p : Support m L → ℝ) (j : Fin m) :
    intervalMass p (10 * (j.val : ℝ)) (10 * (j.val : ℝ) + 1) = pairSum p j := by
  unfold intervalMass pairSum
  have hcond : ∀ w : Support m L,
      (10 * (j.val : ℝ) ≤ loc w ∧ loc w ≤ 10 * (j.val : ℝ) + 1) ↔
        (w = Sum.inl (j, false) ∨ w = Sum.inl (j, true)) := by
    intro w
    cases w with
    | inl pair =>
      rcases pair with ⟨i, b⟩
      cases b <;> simp only [loc, Sum.inl.injEq, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
        and_false, and_true, or_false, false_or]
      · constructor
        · intro ⟨h1, h2⟩
          have : i.val = j.val := by
            have hi : (j.val : ℝ) ≤ (i.val : ℝ) := by linarith
            have hj : (i.val : ℝ) ≤ (j.val : ℝ) + 1 / 10 := by linarith
            have h1' : j.val ≤ i.val := by exact_mod_cast hi
            have h2' : i.val < j.val + 1 := by
              have : (i.val : ℝ) < (j.val + 1 : ℕ) := by push_cast; linarith
              exact_mod_cast this
            omega
          exact Fin.ext this
        · intro h; subst h; constructor <;> linarith
      · constructor
        · intro ⟨h1, h2⟩
          have : i.val = j.val := by
            have h1' : j.val < i.val + 1 := by
              have : (j.val : ℝ) < (i.val + 1 : ℕ) := by push_cast; linarith
              exact_mod_cast this
            have h2' : i.val ≤ j.val := by
              have : (i.val : ℝ) ≤ (j.val : ℝ) := by linarith
              exact_mod_cast this
            omega
          exact Fin.ext this
        · intro h; subst h; constructor <;> linarith
    | inr r =>
      simp only [loc, reduceCtorEq, or_self, iff_false]
      intro ⟨_, h2⟩
      have hj : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast j.isLt
      have hr : (0 : ℝ) ≤ (r.val : ℝ) := by positivity
      linarith
  have hsum : (∑ w : Support m L, if 10 * (j.val : ℝ) ≤ loc w ∧ loc w ≤ 10 * (j.val : ℝ) + 1 then p w else 0) =
      ∑ w : Support m L, if (w = Sum.inl (j, false) ∨ w = Sum.inl (j, true)) then p w else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [hcond w]
  rw [hsum]
  have hne : (Sum.inl (j, false) : Support m L) ≠ Sum.inl (j, true) := by simp
  have hpair : (Finset.univ.filter (fun w : Support m L => w = Sum.inl (j, false) ∨ w = Sum.inl (j, true))) =
      {Sum.inl (j, false), Sum.inl (j, true)} := by
    ext w; simp
  rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]

/-- Two distinct points in `Support m L` lie at distance at most `1` only if they form a single
    pair `{x_i, y_i}`. -/
private lemma loc_close_imp_same_pair {m L : ℕ} (w₁ w₂ : Support m L)
    (h1 : loc w₁ ≤ loc w₂) (h2 : loc w₂ - loc w₁ ≤ 1) :
    w₁ = w₂ ∨ ∃ i : Fin m, w₁ = Sum.inl (i, false) ∧ w₂ = Sum.inl (i, true) := by
  cases w₁ with
  | inl p₁ =>
    rcases p₁ with ⟨i₁, b₁⟩
    cases w₂ with
    | inl p₂ =>
      rcases p₂ with ⟨i₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp only [loc] at h1 h2
      · left
        have heq : i₁.val = i₂.val := by
          have ha : i₁.val ≤ i₂.val := by exact_mod_cast (show (i₁.val : ℝ) ≤ i₂.val by linarith)
          have hb : i₂.val < i₁.val + 1 := by
            have : (i₂.val : ℝ) < (i₁.val + 1 : ℕ) := by push_cast; linarith
            exact_mod_cast this
          omega
        simp [Fin.ext heq]
      · right
        have heq : i₁.val = i₂.val := by
          have ha : i₁.val ≤ i₂.val := by
            have : (i₁.val : ℝ) < (i₂.val + 1 : ℕ) := by push_cast; linarith
            exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast this)
          have hb : i₂.val ≤ i₁.val := by exact_mod_cast (show (i₂.val : ℝ) ≤ i₁.val by linarith)
          omega
        exact ⟨i₁, rfl, by simp [Fin.ext heq]⟩
      · exfalso
        have ha : i₁.val < i₂.val := by
          have : (i₁.val : ℝ) < (i₂.val : ℝ) := by linarith
          exact_mod_cast this
        have hstep : (i₁.val + 1 : ℕ) ≤ i₂.val := ha
        have hstep' : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast hstep
        linarith
      · left
        have heq : i₁.val = i₂.val := by
          have ha : i₁.val ≤ i₂.val := by exact_mod_cast (show (i₁.val : ℝ) ≤ i₂.val by linarith)
          have hb : i₂.val < i₁.val + 1 := by
            have : (i₂.val : ℝ) < (i₁.val + 1 : ℕ) := by push_cast; linarith
            exact_mod_cast this
          omega
        simp [Fin.ext heq]
    | inr r =>
      exfalso
      simp only [loc] at h2
      have hi : (i₁.val : ℝ) < (m : ℝ) := by exact_mod_cast i₁.isLt
      have hr : (0 : ℝ) ≤ (r.val : ℝ) := by positivity
      cases b₁ <;> simp at h2 <;> linarith
  | inr r₁ =>
    cases w₂ with
    | inl p₂ =>
      exfalso
      rcases p₂ with ⟨i₂, b₂⟩
      have hi : (i₂.val : ℝ) < (m : ℝ) := by exact_mod_cast i₂.isLt
      have hr : (0 : ℝ) ≤ (r₁.val : ℝ) := by positivity
      cases b₂ <;> simp only [loc] at h1 <;> linarith
    | inr r₂ =>
      left
      simp only [loc] at h1 h2
      have heq : r₁.val = r₂.val := by
        have ha : r₁.val ≤ r₂.val := by exact_mod_cast (show (r₁.val : ℝ) ≤ r₂.val by linarith)
        have hb : r₂.val < r₁.val + 1 := by
          have : (r₂.val : ℝ) < (r₁.val + 1 : ℕ) := by push_cast; linarith
          exact_mod_cast this
        omega
      simp [Fin.ext heq]

/-- For the distribution `p` from `exists_full_support_pair_dist`, `[10j, 10j + 1]` is the unique
    shortest closed interval carrying mass at least `α`. -/
lemma pair_is_unique_smallest_interval {m L : ℕ} (α : ℝ) (hα0 : 0 < α)
    (p : Support m L → ℝ) (j : Fin m)
    (hp_pos : ∀ w, 0 < p w)
    (hp_pair : pairSum p j = α)
    (hp_other : ∀ i : Fin m, i ≠ j → pairSum p i < α)
    (hp_single : ∀ w, p w < α) :
    isUniqueSmallestInterval α p (10 * (j.val : ℝ)) (10 * (j.val : ℝ) + 1) := by
  refine ⟨by linarith, by rw [intervalMass_pair, hp_pair], ?_⟩
  intro a' b' hab hmass
  by_cases hgt : 1 < b' - a'
  · left; linarith
  · push Not at hgt
    right
    let S := Finset.univ.filter (fun w : Support m L => a' ≤ loc w ∧ loc w ≤ b')
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : intervalMass p a' b' = 0 := by
        unfold intervalMass
        rw [← Finset.sum_filter, show Finset.univ.filter (fun w : Support m L => a' ≤ loc w ∧ loc w ≤ b') = S from rfl,
            hempty, Finset.sum_empty]
      linarith
    have hS_not_single : ∀ w : Support m L, S ≠ {w} := by
      intro w hSw
      have hm : intervalMass p a' b' = p w := by
        unfold intervalMass
        rw [← Finset.sum_filter, show Finset.univ.filter (fun w : Support m L => a' ≤ loc w ∧ loc w ≤ b') = S from rfl,
            hSw, Finset.sum_singleton]
      linarith [hp_single w]
    have hcard_gt1 : 1 < S.card := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hS_ne
      by_contra hle; push Not at hle
      have hcard1 : S.card = 1 := by omega
      obtain ⟨w, hSw⟩ := Finset.card_eq_one.mp hcard1
      exact hS_not_single w hSw
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hcard_gt1
    have hpair : ∃ i : Fin m, w₁ ∈ ({Sum.inl (i, false), Sum.inl (i, true)} : Finset (Support m L)) ∧
        w₂ ∈ ({Sum.inl (i, false), Sum.inl (i, true)} : Finset (Support m L)) := by
      have hw₁' : a' ≤ loc w₁ ∧ loc w₁ ≤ b' := (Finset.mem_filter.mp hw₁).2
      have hw₂' : a' ≤ loc w₂ ∧ loc w₂ ≤ b' := (Finset.mem_filter.mp hw₂).2
      rcases le_total (loc w₁) (loc w₂) with hle | hle
      · rcases loc_close_imp_same_pair w₁ w₂ hle (by linarith) with rfl | ⟨i, rfl, rfl⟩
        · exact absurd rfl hne
        · exact ⟨i, by simp, by simp⟩
      · rcases loc_close_imp_same_pair w₂ w₁ hle (by linarith) with rfl | ⟨i, rfl, rfl⟩
        · exact absurd rfl hne
        · exact ⟨i, by simp, by simp⟩
    obtain ⟨i, hw₁i, hw₂i⟩ := hpair
    have hS_sub : S ⊆ {Sum.inl (i, false), Sum.inl (i, true)} := by
      intro w hw
      have hw' : a' ≤ loc w ∧ loc w ≤ b' := (Finset.mem_filter.mp hw).2
      have hclose_to : ∀ u ∈ ({Sum.inl (i, false), Sum.inl (i, true)} : Finset (Support m L)),
          u ∈ S → w ∈ ({Sum.inl (i, false), Sum.inl (i, true)} : Finset (Support m L)) := by
        intro u hu huS
        have hu' : a' ≤ loc u ∧ loc u ≤ b' := (Finset.mem_filter.mp huS).2
        rcases le_total (loc u) (loc w) with hle | hle
        · rcases loc_close_imp_same_pair u w hle (by linarith) with rfl | ⟨i', hui', hw_eq⟩
          · exact hu
          · rw [hui'] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
              Bool.false_eq_true, and_false, or_false] at hu
            obtain ⟨rfl, _⟩ := hu
            simp [hw_eq]
        · rcases loc_close_imp_same_pair w u hle (by linarith) with rfl | ⟨i', hw_eq, hui'⟩
          · exact hu
          · rw [hui'] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
              Bool.true_eq_false, and_false, false_or] at hu
            obtain ⟨rfl, _⟩ := hu
            simp [hw_eq]
      exact hclose_to w₁ hw₁i hw₁
    have hij : i = j := by
      by_contra hneq
      have hle_sum : intervalMass p a' b' ≤ pairSum p i := by
        unfold intervalMass pairSum
        rw [← Finset.sum_filter, show Finset.univ.filter (fun w : Support m L => a' ≤ loc w ∧ loc w ≤ b') = S from rfl]
        have hsub_le : ∑ w ∈ S, p w ≤ ∑ w ∈ ({Sum.inl (i, false), Sum.inl (i, true)} : Finset (Support m L)), p w :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun w _ _ => le_of_lt (hp_pos w))
        have hne_pair : (Sum.inl (i, false) : Support m L) ≠ Sum.inl (i, true) := by simp
        rwa [Finset.sum_pair hne_pair] at hsub_le
      linarith [hp_other i hneq]
    subst hij
    have hS_eq : S = {Sum.inl (i, false), Sum.inl (i, true)} := by
      apply Finset.eq_of_subset_of_card_le hS_sub
      have hne_pair : (Sum.inl (i, false) : Support m L) ≠ Sum.inl (i, true) := by simp
      rw [Finset.card_pair hne_pair]
      exact Finset.one_lt_card.mpr ⟨w₁, hw₁, w₂, hw₂, hne⟩
    have hx : (Sum.inl (i, false) : Support m L) ∈ S := by rw [hS_eq]; simp
    have hy : (Sum.inl (i, true) : Support m L) ∈ S := by rw [hS_eq]; simp
    have hx' : a' ≤ 10 * (i.val : ℝ) := (Finset.mem_filter.mp hx).2.1
    have hy' : 10 * (i.val : ℝ) + 1 ≤ b' := (Finset.mem_filter.mp hy).2.2
    refine ⟨by linarith, by linarith, by linarith⟩

/-- **Main Theorem (`elic_{C_lin}(Γ_α) = ∞` for every `α ∈ (0, 1)`):**
    No finite `k : ℕ` admits a linear property `Γ̂(p) = E_p[φ(Y)] ∈ ℝᵏ` and link `f : ℝᵏ → ℝ × ℝ`
    that indirectly elicits the smallest `α`-prediction interval `Γ_α` on all finite-support
    distributions over `ℝ`. -/
theorem smallest_interval_not_finitely_linear_elicitable
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    ¬ linearElicitsSmallestInterval α k := by
  rintro ⟨φ, f, hf⟩
  let m : ℕ := k + 1
  obtain ⟨L, hLarch⟩ := Archimedean.arch (2 * (1 - α)) hα0
  let L' : ℕ := L + 1
  have hL1 : 1 ≤ L' := Nat.succ_le_succ (Nat.zero_le L)
  have hLbig : (1 - α) / (L' : ℝ) < α / 2 := by
    have hL'pos : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL1
    have hLmul : 2 * (1 - α) ≤ (L : ℝ) * α := by
      simpa [nsmul_eq_mul] using hLarch
    rw [div_lt_div_iff₀ hL'pos (by norm_num)]
    have hL'eq : (L' : ℝ) = (L : ℝ) + 1 := by exact_mod_cast rfl
    rw [hL'eq]
    nlinarith
  let φ' : Support m L' → Fin k → ℝ := fun w => φ (loc w)
  obtain ⟨v, j, hv_sum, hv_phi, hv_pair_ne⟩ :=
    no_linear_elicitation_dim_lt_m m L' k hL1 (Nat.lt_succ_self k) φ'
  obtain ⟨p, hp_pos, hp_sum, hp_pair, hp_other, hp_single⟩ :=
    exists_full_support_pair_dist α hα0 hα1 m L' hL1 hLbig j
  have huniq : isUniqueSmallestInterval α p (10 * (j.val : ℝ)) (10 * (j.val : ℝ) + 1) :=
    pair_is_unique_smallest_interval α hα0 p j hp_pos hp_pair hp_other hp_single
  have hfp : f (linProp φ' p) = (10 * (j.val : ℝ), 10 * (j.val : ℝ) + 1) :=
    (hf m L' p ⟨fun w => le_of_lt (hp_pos w), hp_sum⟩).2.2 _ _ huniq
  have hpres : ∀ q : Support m L' → ℝ,
      (∀ w, 0 < q w) → totalSum q = 1 →
      (∀ ℓ : Fin k, (∑ w : Support m L', q w * φ' w ℓ) = (∑ w : Support m L', p w * φ' w ℓ)) →
      α ≤ pairSum q j := by
    intro q hq_pos hq_sum hq_phi
    have heq_lin : linProp φ' q = linProp φ' p := funext hq_phi
    have hcov := (hf m L' q ⟨fun w => le_of_lt (hq_pos w), hq_sum⟩).2.1
    rw [heq_lin, hfp, intervalMass_pair] at hcov
    exact hcov
  exact hv_pair_ne (tangent_annihilates_pair p v φ' j α hp_pos hp_sum hp_pair hv_sum hv_phi hpres)

#print axioms exists_full_support_pair_dist
#print axioms tangent_annihilates_pair
#print axioms constraintMap_surjective
#print axioms no_linear_elicitation_dim_lt_m
#print axioms intervalMass_pair
#print axioms pair_is_unique_smallest_interval
#print axioms smallest_interval_not_finitely_linear_elicitable

end FrongilloKashSmallestInterval
