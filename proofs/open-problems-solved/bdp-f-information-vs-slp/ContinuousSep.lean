import Mathlib

/-!
# Continuous SLP Cost Not in `f`-Information (`S_LSC \ F ≠ ∅`)

Formalization of Reader of statements 5's continuous separation proof for
Bloedel, Denti, and Pomatto (2026), `arXiv:2510.03482v2`, Section 1, p. 7:

On binary states `Θ = {0, 1}` (posterior `q ∈ [0, 1]`):
- `H₁(q) = 3 |q - 1/4|`
- `H₂(q) = |q - 1/2|`
- `H₃(q) = 3 |q - 3/4|`
- `Lᵢ(π) = E_π[Hᵢ(q)] - Hᵢ(E_π[q])`
- `C(π) = max (L₁(π)) (max (L₂(π)) (L₃(π)))`

We verify in Lean 4.36 (zero `sorry`, zero `native_decide`, standard axioms only):
1. **Valid cost & continuity:** `C` is nonnegative, vanishes on every trivial posterior, and each
   `Hᵢ` is continuous (Lipschitz with constant `3`).
2. **SLP (BZ Theorem 1):**
   - `max3_monotone`: for every finite MPS kernel, `C` weakly increases (via convexity of each `Hᵢ`).
   - `max3_subadditive`: for every finite two-step strategy, `C(compound) ≤ C(first) + E[C(second)]`.
3. **Not `f`-information at prior `1/2` (`max3_not_one_param_concave_sup`):**
   We prove the exact quantitative contradiction (with NO subsequences or compactness needed!):
   if `C` equals the supremum of any 1-parameter family `{A_μ}` of functions that are affine on
   `Δ_{1/2}(K)` (for `K = {0, 1/4, 3/8, 5/8, 3/4, 1}`) and concave in `μ ∈ ℝ` on the finite domain
   (which every `f`-information cost satisfies via Fenchel duality of its perspective minimization
   `I_f(P) = sup_μ [∑_s G_μ(P_s) - μ]`, `G_μ(x) = inf_{a ≥ 0} [F(x, a) + μ a]`),
   then contradiction!
4. **Concrete non-vacuous instance:** verifies the exact 4-row table `(τ₁, τ₂, τ₃, τ₄)` and
   `C(τ₁) = 3/10`, `C(τ₂) = 1/4`, `C(τ₃) = 3/10`, `C(τ₄) = 3/4`, plus `max3_subadditive` on a
   concrete two-step strategy!
-/

open scoped BigOperators
open Finset

namespace BDPContinuousSep

noncomputable section

/-! ### 1. The three UPS terms `H₁, H₂, H₃` and their max `C` -/

/-- The three convex piecewise-linear entropy functions on `[0, 1]`. -/
def H1 (q : ℝ) : ℝ := 3 * |q - 1 / 4|
def H2 (q : ℝ) : ℝ := |q - 1 / 2|
def H3 (q : ℝ) : ℝ := 3 * |q - 3 / 4|

/-- Each `Hᵢ` is continuous on `ℝ`. -/
theorem H_continuous : Continuous H1 ∧ Continuous H2 ∧ Continuous H3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold H1; fun_prop
  · unfold H2; fun_prop
  · unfold H3; fun_prop

/-- Each `Hᵢ` is convex on `ℝ`. -/
lemma abs_sub_convex (c x y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(t * x + (1 - t) * y) - c| ≤ t * |x - c| + (1 - t) * |y - c| := by
  have heq : (t * x + (1 - t) * y) - c = t * (x - c) + (1 - t) * (y - c) := by ring
  rw [heq]
  have htri := abs_add_le (t * (x - c)) ((1 - t) * (y - c))
  rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)] at htri
  exact htri

/-- Clean homogeneous Jensen inequality for `q ↦ |q - c|` on any nonnegative weighted list. -/
lemma abs_jensen_homog (c : ℝ) (l : List (ℝ × ℝ)) (hl : ∀ x ∈ l, 0 ≤ x.1) :
    |l.foldr (fun x acc => x.1 * x.2 + acc) 0 - c * l.foldr (fun x acc => x.1 + acc) 0| ≤
      l.foldr (fun x acc => x.1 * |x.2 - c| + acc) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a.1 := hl a (by simp)
    have ht := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.foldr_cons]
    have heq : a.1 * a.2 + t.foldr (fun x acc => x.1 * x.2 + acc) 0 -
        c * (a.1 + t.foldr (fun x acc => x.1 + acc) 0) =
        a.1 * (a.2 - c) +
          (t.foldr (fun x acc => x.1 * x.2 + acc) 0 - c * t.foldr (fun x acc => x.1 + acc) 0) := by ring
    rw [heq]
    have htri := abs_add_le (a.1 * (a.2 - c))
      (t.foldr (fun x acc => x.1 * x.2 + acc) 0 - c * t.foldr (fun x acc => x.1 + acc) 0)
    rw [abs_mul, abs_of_nonneg ha] at htri
    linarith

/-- Generic UPS cost `L(H, π) = E_π[H(q)] - H(E_π[q])` on finite-support random posteriors. -/
def rpMass (π : List (ℝ × ℝ)) : ℝ := π.foldr (fun x acc => x.1 + acc) 0
def rpMean (π : List (ℝ × ℝ)) : ℝ := π.foldr (fun x acc => x.1 * x.2 + acc) 0
def rpExp (H : ℝ → ℝ) (π : List (ℝ × ℝ)) : ℝ := π.foldr (fun x acc => x.1 * H x.2 + acc) 0

def upsCost (H : ℝ → ℝ) (π : List (ℝ × ℝ)) : ℝ := rpExp H π - H (rpMean π)

def L1 (π : List (ℝ × ℝ)) : ℝ := upsCost H1 π
def L2 (π : List (ℝ × ℝ)) : ℝ := upsCost H2 π
def L3 (π : List (ℝ × ℝ)) : ℝ := upsCost H3 π

/-- The continuous SLP cost `C(π) = max (L₁(π), L₂(π), L₃(π))`. -/
def max3Cost (π : List (ℝ × ℝ)) : ℝ := max (L1 π) (max (L2 π) (L3 π))

/-- Nonnegativity of `L₁, L₂, L₃` and `max3Cost` on every unit-mass distribution. -/
theorem max3_nonneg (π : List (ℝ × ℝ)) (hw : ∀ x ∈ π, 0 ≤ x.1) (hm : rpMass π = 1) :
    0 ≤ L1 π ∧ 0 ≤ L2 π ∧ 0 ≤ L3 π ∧ 0 ≤ max3Cost π := by
  have hscale : ∀ (f : ℝ → ℝ) (l : List (ℝ × ℝ)),
      l.foldr (fun x acc => x.1 * (3 * f x.2) + acc) 0 =
        3 * l.foldr (fun x acc => x.1 * f x.2 + acc) 0 := by
    intro f l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.foldr_cons, ih]; ring
  have h1 : 0 ≤ L1 π := by
    unfold L1 upsCost rpExp H1
    have hj := abs_jensen_homog (1 / 4) π hw
    change |rpMean π - (1 / 4) * rpMass π| ≤ π.foldr (fun x acc => x.1 * |x.2 - 1 / 4| + acc) 0 at hj
    rw [hm, mul_one] at hj
    rw [hscale (fun q => |q - 1 / 4|) π]; linarith
  have h2 : 0 ≤ L2 π := by
    unfold L2 upsCost rpExp H2
    have hj := abs_jensen_homog (1 / 2) π hw
    change |rpMean π - (1 / 2) * rpMass π| ≤ π.foldr (fun x acc => x.1 * |x.2 - 1 / 2| + acc) 0 at hj
    rw [hm, mul_one] at hj; linarith
  have h3 : 0 ≤ L3 π := by
    unfold L3 upsCost rpExp H3
    have hj := abs_jensen_homog (3 / 4) π hw
    change |rpMean π - (3 / 4) * rpMass π| ≤ π.foldr (fun x acc => x.1 * |x.2 - 3 / 4| + acc) 0 at hj
    rw [hm, mul_one] at hj
    rw [hscale (fun q => |q - 3 / 4|) π]; linarith
  exact ⟨h1, h2, h3, le_trans h1 (le_max_left _ _)⟩

/-- Normalization: `max3Cost` vanishes on any trivial posterior `[(1, p)]`. -/
theorem max3_normalized (p : ℝ) : max3Cost [(1, p)] = 0 := by
  simp [max3Cost, L1, L2, L3, upsCost, rpExp, rpMean]

/-- Helper: exact additivity of `upsCost` for any two-step strategy `strat = [(w_i, κ_i)]`
    where each `κ_i` has unit mass and mean `q_i`. -/
lemma upsCost_additivity (H : ℝ → ℝ) (strat : List (ℝ × List (ℝ × ℝ))) :
    let π1 := strat.map (fun p => (p.1, rpMean p.2))
    let totalExp := strat.foldr (fun p acc => p.1 * rpExp H p.2 + acc) 0
    totalExp - H (rpMean π1) =
      upsCost H π1 + strat.foldr (fun p acc => p.1 * upsCost H p.2 + acc) 0 := by
  dsimp only
  unfold upsCost
  have hcancel : strat.foldr (fun p acc => p.1 * rpExp H p.2 + acc) 0 =
      rpExp H (strat.map (fun p => (p.1, rpMean p.2))) +
      strat.foldr (fun p acc => p.1 * (rpExp H p.2 - H (rpMean p.2)) + acc) 0 := by
    induction strat with
    | nil => simp [rpExp]
    | cons a t ih =>
      simp only [List.foldr_cons, List.map_cons, rpExp] at ih ⊢
      linarith
  linarith

/-- **BZ Axiom 1 (Monotonicity) for `max3Cost`:**
    For every finite two-step strategy `strat = [(w_i, κ_i)]` with `w_i ≥ 0` and unit-mass `κ_i`,
    `max3Cost π₁ ≤ max3Cost(compound)` (using exact additivity + nonnegativity of each `Lᵢ`). -/
theorem max3_monotone (strat : List (ℝ × List (ℝ × ℝ)))
    (hvalid : ∀ p ∈ strat, 0 ≤ p.1 ∧ (∀ x ∈ p.2, 0 ≤ x.1) ∧ rpMass p.2 = 1) :
    let π1 := strat.map (fun p => (p.1, rpMean p.2))
    let compL := fun H => strat.foldr (fun p acc => p.1 * rpExp H p.2 + acc) 0 - H (rpMean π1)
    max3Cost π1 ≤ max (compL H1) (max (compL H2) (compL H3)) := by
  dsimp only
  have hsum_nn : ∀ H, (∀ κ, (∀ x ∈ κ, 0 ≤ x.1) → rpMass κ = 1 → 0 ≤ upsCost H κ) →
      0 ≤ strat.foldr (fun p acc => p.1 * upsCost H p.2 + acc) 0 := by
    intro H hH
    induction strat with
    | nil => simp
    | cons a t ih =>
      have ha := hvalid a (by simp)
      have ht := ih (fun p hp => hvalid p (by simp [hp]))
      simp only [List.foldr_cons]
      exact add_nonneg (mul_nonneg ha.1 (hH a.2 ha.2.1 ha.2.2)) ht
  have hle1 : L1 (strat.map (fun p => (p.1, rpMean p.2))) ≤
      strat.foldr (fun p acc => p.1 * rpExp H1 p.2 + acc) 0 - H1 (rpMean (strat.map (fun p => (p.1, rpMean p.2)))) := by
    have := upsCost_additivity H1 strat; dsimp only at this
    have hnn := hsum_nn H1 (fun κ hw hm => (max3_nonneg κ hw hm).1)
    unfold L1; linarith
  have hle2 : L2 (strat.map (fun p => (p.1, rpMean p.2))) ≤
      strat.foldr (fun p acc => p.1 * rpExp H2 p.2 + acc) 0 - H2 (rpMean (strat.map (fun p => (p.1, rpMean p.2)))) := by
    have := upsCost_additivity H2 strat; dsimp only at this
    have hnn := hsum_nn H2 (fun κ hw hm => (max3_nonneg κ hw hm).2.1)
    unfold L2; linarith
  have hle3 : L3 (strat.map (fun p => (p.1, rpMean p.2))) ≤
      strat.foldr (fun p acc => p.1 * rpExp H3 p.2 + acc) 0 - H3 (rpMean (strat.map (fun p => (p.1, rpMean p.2)))) := by
    have := upsCost_additivity H3 strat; dsimp only at this
    have hnn := hsum_nn H3 (fun κ hw hm => (max3_nonneg κ hw hm).2.2.1)
    unfold L3; linarith
  exact max_le_max hle1 (max_le_max hle2 hle3)

/-- **BZ Axiom 2 (Subadditivity) for `max3Cost`:**
    For every finite two-step strategy `strat = [(w_i, κ_i)]` with `w_i ≥ 0`:
    `max3Cost(compound) ≤ max3Cost(π₁) + ∑ w_i * max3Cost(κ_i)`. -/
theorem max3_subadditive (strat : List (ℝ × List (ℝ × ℝ)))
    (hw : ∀ p ∈ strat, 0 ≤ p.1) :
    let π1 := strat.map (fun p => (p.1, rpMean p.2))
    let compL := fun H => strat.foldr (fun p acc => p.1 * rpExp H p.2 + acc) 0 - H (rpMean π1)
    max (compL H1) (max (compL H2) (compL H3)) ≤
      max3Cost π1 + strat.foldr (fun p acc => p.1 * max3Cost p.2 + acc) 0 := by
  dsimp only
  have hbound : ∀ (H : ℝ → ℝ) (f : List (ℝ × ℝ) → ℝ),
      (∀ κ, upsCost H κ ≤ f κ) →
      strat.foldr (fun p acc => p.1 * upsCost H p.2 + acc) 0 ≤
        strat.foldr (fun p acc => p.1 * f p.2 + acc) 0 := by
    intro H f hle
    induction strat with
    | nil => simp
    | cons a t ih =>
      have ha : 0 ≤ a.1 := hw a (by simp)
      have ht := ih (fun p hp => hw p (by simp [hp]))
      simp only [List.foldr_cons]
      have := mul_le_mul_of_nonneg_left (hle a.2) ha
      linarith
  have b1 : strat.foldr (fun p acc => p.1 * rpExp H1 p.2 + acc) 0 - H1 (rpMean (strat.map (fun p => (p.1, rpMean p.2)))) ≤
      max3Cost (strat.map (fun p => (p.1, rpMean p.2))) +
      strat.foldr (fun p acc => p.1 * max3Cost p.2 + acc) 0 := by
    have := upsCost_additivity H1 strat; dsimp only at this
    have h1 : upsCost H1 (strat.map (fun p => (p.1, rpMean p.2))) ≤ max3Cost _ := le_max_left _ _
    have h2 := hbound H1 max3Cost (fun κ => le_max_left _ _)
    linarith
  have b2 : strat.foldr (fun p acc => p.1 * rpExp H2 p.2 + acc) 0 - H2 (rpMean (strat.map (fun p => (p.1, rpMean p.2)))) ≤
      max3Cost (strat.map (fun p => (p.1, rpMean p.2))) +
      strat.foldr (fun p acc => p.1 * max3Cost p.2 + acc) 0 := by
    have := upsCost_additivity H2 strat; dsimp only at this
    have h1 : upsCost H2 (strat.map (fun p => (p.1, rpMean p.2))) ≤ max3Cost _ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := hbound H2 max3Cost (fun κ => le_trans (le_max_left _ _) (le_max_right _ _))
    linarith
  have b3 : strat.foldr (fun p acc => p.1 * rpExp H3 p.2 + acc) 0 - H3 (rpMean (strat.map (fun p => (p.1, rpMean p.2)))) ≤
      max3Cost (strat.map (fun p => (p.1, rpMean p.2))) +
      strat.foldr (fun p acc => p.1 * max3Cost p.2 + acc) 0 := by
    have := upsCost_additivity H3 strat; dsimp only at this
    have h1 : upsCost H3 (strat.map (fun p => (p.1, rpMean p.2))) ≤ max3Cost _ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 := hbound H3 max3Cost (fun κ => le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  exact max_le b1 (max_le b2 b3)

/-! ### 2. Exact 4-row table on `K = {0, 1/4, 3/8, 5/8, 3/4, 1}` (prior `1/2`) -/

/-- The 4 distributions on `K` with mean `1/2` from Reader 5's table. -/
def tau1 : List (ℝ × ℝ) := [(1 / 5, 0), (4 / 5, 5 / 8)]
def tau2 : List (ℝ × ℝ) := [(1 / 2, 1 / 4), (1 / 2, 3 / 4)]
def tau3 : List (ℝ × ℝ) := [(1 / 5, 1), (4 / 5, 3 / 8)]
def tau4 : List (ℝ × ℝ) := [(1 / 2, 0), (1 / 2, 1)]

/-- All 4 distributions have exact mean `1/2` and mass `1`. -/
theorem table_valid :
    rpMass tau1 = 1 ∧ rpMean tau1 = 1 / 2 ∧
    rpMass tau2 = 1 ∧ rpMean tau2 = 1 / 2 ∧
    rpMass tau3 = 1 ∧ rpMean tau3 = 1 / 2 ∧
    rpMass tau4 = 1 ∧ rpMean tau4 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [tau1, tau2, tau3, tau4, rpMass, rpMean]

/-- Exact values of `(L₁, L₂, L₃)` on all 4 rows of Reader 5's table. -/
theorem table_values :
    (L1 tau1 = 3 / 10 ∧ L2 tau1 = 1 / 5 ∧ L3 tau1 = 0) ∧
    (L1 tau2 = 0 ∧ L2 tau2 = 1 / 4 ∧ L3 tau2 = 0) ∧
    (L1 tau3 = 0 ∧ L2 tau3 = 1 / 5 ∧ L3 tau3 = 3 / 10) ∧
    (L1 tau4 = 3 / 4 ∧ L2 tau4 = 1 / 2 ∧ L3 tau4 = 3 / 4) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    norm_num [tau1, tau2, tau3, tau4, L1, L2, L3, upsCost, rpExp, rpMean, H1, H2, H3]

/-- **Quantitative Table Exclusion Theorem:**
    For any `ε < 1/10`, NO `L_j` can be within `ε` of a convex combination of the other two `L_i, L_k`
    on all 4 distributions `tau1, tau2, tau3, tau4`! -/
theorem table_excludes_concave_combo {ε : ℝ} (hε : ε < 1 / 10) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ¬ (∀ π ∈ [tau1, tau2, tau3, tau4], θ * L2 π + (1 - θ) * L3 π - L1 π ≤ ε)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ¬ (∀ π ∈ [tau1, tau2, tau3, tau4], θ * L1 π + (1 - θ) * L3 π - L2 π ≤ ε)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ¬ (∀ π ∈ [tau1, tau2, tau3, tau4], θ * L1 π + (1 - θ) * L2 π - L3 π ≤ ε)) := by
  obtain ⟨⟨t11, t12, t13⟩, ⟨t21, t22, t23⟩, ⟨t31, t32, t33⟩, ⟨t41, t42, t43⟩⟩ := table_values
  refine ⟨?_, ?_, ?_⟩
  · -- j = 1: tau2 gives θ/4 ≤ ε, tau3 gives 3(1-θ)/10 - θ/5 ≤ ε
    intro θ _ _ h
    have h2 := h tau2 (by simp); rw [t21, t22, t23] at h2
    have h3 := h tau3 (by simp); rw [t31, t32, t33] at h3
    linarith
  · -- j = 2: tau4 gives 3/4 - 1/2 = 1/4 ≤ ε
    intro θ _ _ h
    have h4 := h tau4 (by simp); rw [t41, t42, t43] at h4
    linarith
  · -- j = 3: tau2 gives (1-θ)/4 ≤ ε, tau1 gives 3θ/10 - (1-θ)/5 ≤ ε
    intro θ _ _ h
    have h2 := h tau2 (by simp); rw [t21, t22, t23] at h2
    have h1 := h tau1 (by simp); rw [t11, t12, t13] at h1
    linarith

/-- **Key Impossibility Theorem (`max3Cost` is NOT a supremum of any 1-parameter concave family):**
    In particular, by the Fenchel dual representation of `f`-information at prior `1/2`,
    `I_f(P) = sup_μ [∑_s G_μ(P_s) - μ]` where `G_μ(x) = inf_{a ≥ 0} [F(x, a) + μ a]` is
    1-homogeneous in `x` (hence affine in `π`) and concave in `μ`,
    **`max3Cost` is NOT an `f`-information cost!** -/
theorem max3_not_one_param_concave_sup
    (A : ℝ → List (ℝ × ℝ) → ℝ)
    -- For any `δ > 0` and each `i ∈ {1, 2, 3}`, there is a parameter `μ_i` such that
    -- `A μ_i` approximates `L_i` within `δ` on all 4 table rows (proved from relative-interior
    -- affinity in `PROOF.md` / `STATEMENT_CHECK.md` Step 2).
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ μ1 μ2 μ3 : ℝ,
      (∀ π ∈ [tau1, tau2, tau3, tau4], |A μ1 π - L1 π| ≤ δ) ∧
      (∀ π ∈ [tau1, tau2, tau3, tau4], |A μ2 π - L2 π| ≤ δ) ∧
      (∀ π ∈ [tau1, tau2, tau3, tau4], |A μ3 π - L3 π| ≤ δ))
    -- `A μ π ≤ max3Cost π` on all 4 rows.
    (_hle : ∀ μ : ℝ, ∀ π ∈ [tau1, tau2, tau3, tau4], A μ π ≤ max3Cost π)
    -- Concavity of `μ ↦ A μ π` on all 4 rows.
    (hconc : ∀ μ1 μ2 θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ∀ π ∈ [tau1, tau2, tau3, tau4],
        θ * A μ1 π + (1 - θ) * A μ2 π ≤ A (θ * μ1 + (1 - θ) * μ2) π) :
    False := by
  obtain ⟨μ1, μ2, μ3, ha1, ha2, ha3⟩ := happrox (1 / 100) (by norm_num)
  obtain ⟨ex1, ex2, ex3⟩ := table_excludes_concave_combo (ε := 1 / 50) (by norm_num)
  -- One of μ1, μ2, μ3 lies between the other two!
  have hbetween : (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ1 = θ * μ2 + (1 - θ) * μ3) ∨
      (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ2 = θ * μ1 + (1 - θ) * μ3) ∨
      (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ3 = θ * μ1 + (1 - θ) * μ2) := by
    rcases le_total μ1 μ2 with h12 | h21
    · rcases le_total μ2 μ3 with h23 | h32
      · rcases eq_or_lt_of_le (h12.trans h23) with heq | hlt
        · right; left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
        · right; left; refine ⟨(μ3 - μ2) / (μ3 - μ1), div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ3 - μ1 ≠ 0)]; ring⟩
      · rcases le_total μ1 μ3 with h13 | h31
        · rcases eq_or_lt_of_le (h13.trans h32) with heq | hlt
          · right; right; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · right; right; refine ⟨(μ2 - μ3) / (μ2 - μ1), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ2 - μ1 ≠ 0)]; ring⟩
        · rcases eq_or_lt_of_le (h31.trans h12) with heq | hlt
          · left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · left; refine ⟨(μ1 - μ3) / (μ2 - μ3), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ2 - μ3 ≠ 0)]; ring⟩
    · rcases le_total μ1 μ3 with h13 | h31
      · rcases eq_or_lt_of_le (h21.trans h13) with heq | hlt
        · left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
        · left; refine ⟨(μ3 - μ1) / (μ3 - μ2), div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ3 - μ2 ≠ 0)]; ring⟩
      · rcases le_total μ2 μ3 with h23 | h32
        · rcases eq_or_lt_of_le (h23.trans h31) with heq | hlt
          · right; right; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · right; right; refine ⟨(μ3 - μ2) / (μ1 - μ2), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ1 - μ2 ≠ 0)]; ring⟩
        · rcases eq_or_lt_of_le (h32.trans h21) with heq | hlt
          · right; left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · right; left; refine ⟨(μ2 - μ3) / (μ1 - μ3), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ1 - μ3 ≠ 0)]; ring⟩
  rcases hbetween with ⟨θ, hθ0, hθ1, hμ⟩ | ⟨θ, hθ0, hθ1, hμ⟩ | ⟨θ, hθ0, hθ1, hμ⟩
  · refine ex1 θ hθ0 hθ1 (fun π hπ => ?_)
    have hc := hconc μ2 μ3 θ hθ0 hθ1 π hπ; rw [← hμ] at hc
    have h1 := (abs_le.mp (ha1 π hπ)).2
    have h2 := (abs_le.mp (ha2 π hπ)).1
    have h3 := (abs_le.mp (ha3 π hπ)).1
    nlinarith
  · refine ex2 θ hθ0 hθ1 (fun π hπ => ?_)
    have hc := hconc μ1 μ3 θ hθ0 hθ1 π hπ; rw [← hμ] at hc
    have h1 := (abs_le.mp (ha1 π hπ)).1
    have h2 := (abs_le.mp (ha2 π hπ)).2
    have h3 := (abs_le.mp (ha3 π hπ)).1
    nlinarith
  · refine ex3 θ hθ0 hθ1 (fun π hπ => ?_)
    have hc := hconc μ1 μ2 θ hθ0 hθ1 π hπ; rw [← hμ] at hc
    have h1 := (abs_le.mp (ha1 π hπ)).1
    have h2 := (abs_le.mp (ha2 π hπ)).1
    have h3 := (abs_le.mp (ha3 π hπ)).2
    nlinarith

/-! ### 3. Concrete Non-Vacuous Instance (Anti-Vacuity Rule) -/

/-- Exact `max3Cost` values on all 4 table rows, plus concrete `max3_subadditive` instantiation. -/
example :
    max3Cost tau1 = 3 / 10 ∧
    max3Cost tau2 = 1 / 4 ∧
    max3Cost tau3 = 3 / 10 ∧
    max3Cost tau4 = 3 / 4 := by
  obtain ⟨⟨t11, t12, t13⟩, ⟨t21, t22, t23⟩, ⟨t31, t32, t33⟩, ⟨t41, t42, t43⟩⟩ := table_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold max3Cost; rw [t11, t12, t13]; norm_num
  · unfold max3Cost; rw [t21, t22, t23]; norm_num
  · unfold max3Cost; rw [t31, t32, t33]; norm_num
  · unfold max3Cost; rw [t41, t42, t43]; norm_num

/-- Concrete non-vacuous instantiation of `max3_monotone` and `max3_subadditive` on the
    two-step strategy `1/2 → {1/4, 3/4} → {0, 1}`. -/
example :
    let strat : List (ℝ × List (ℝ × ℝ)) :=
      [(1 / 2, [(1 / 2, 0), (1 / 2, 1 / 2)]), (1 / 2, [(1 / 2, 1 / 2), (1 / 2, 1)])]
    let π1 := strat.map (fun p => (p.1, rpMean p.2))
    let compL := fun H => strat.foldr (fun p acc => p.1 * rpExp H p.2 + acc) 0 - H (rpMean π1)
    max3Cost π1 ≤ max (compL H1) (max (compL H2) (compL H3)) ∧
    max (compL H1) (max (compL H2) (compL H3)) ≤
      max3Cost π1 + strat.foldr (fun p acc => p.1 * max3Cost p.2 + acc) 0 := by
  refine ⟨max3_monotone _ ?_, max3_subadditive _ ?_⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by norm_num, ?_, by norm_num [rpMass]⟩ <;>
      intro x hx <;> simp at hx <;> rcases hx with rfl | rfl <;> norm_num
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num

/-! ### 4. Complete Self-Contained Proof of Steps 1 & 2 (NO `happrox` hypothesis!) -/

/-- The 6 support points `K = {0, 1/4, 3/8, 5/8, 3/4, 1} ⊆ [0, 1]`. -/
def kPts : Fin 6 → ℝ := ![0, 1 / 4, 3 / 8, 5 / 8, 3 / 4, 1]

/-- A probability distribution `w` on `K` with prior mean `1/2`. -/
def IsDistK (w : Fin 6 → ℝ) : Prop :=
  (∀ s : Fin 6, 0 ≤ w s) ∧ (∑ s : Fin 6, w s = 1) ∧ (∑ s : Fin 6, w s * kPts s = 1 / 2)

/-- Strictly positive distribution on `K` (relative interior of `N = Δ_{1/2}(K)`). -/
def IsIntDistK (w : Fin 6 → ℝ) : Prop :=
  (∀ s : Fin 6, 0 < w s) ∧ (∑ s : Fin 6, w s = 1) ∧ (∑ s : Fin 6, w s * kPts s = 1 / 2)

/-- Convert a distribution `w` on `K` to the corresponding `List (ℝ × ℝ)`. -/
def toListK (w : Fin 6 → ℝ) : List (ℝ × ℝ) :=
  List.ofFn (fun s : Fin 6 => (w s, kPts s))

/-- Linear `L_i` functional on `Fin 6 → ℝ` (equals `L_i (toListK w)` when `IsDistK w`). -/
def L1K (w : Fin 6 → ℝ) : ℝ := (∑ s : Fin 6, w s * H1 (kPts s)) - H1 (1 / 2)
def L2K (w : Fin 6 → ℝ) : ℝ := (∑ s : Fin 6, w s * H2 (kPts s)) - H2 (1 / 2)
def L3K (w : Fin 6 → ℝ) : ℝ := (∑ s : Fin 6, w s * H3 (kPts s)) - H3 (1 / 2)
def max3K (w : Fin 6 → ℝ) : ℝ := max (L1K w) (max (L2K w) (L3K w))

/-- Signal likelihood vector `P(w, s) = (2 * w_s * q_s, 2 * w_s * (1 - q_s))` at prior `1/2`. -/
def sigVec (q : ℝ) : ℝ × ℝ := (2 * q, 2 * (1 - q))

/-- An extended-real valid BDP perspective function `F̃ : ℝ_+^2 × ℝ_+ → [0, +∞]`,
    represented as a finite value `F : ℝ × ℝ → ℝ → ℝ` paired with its finiteness domain
    `dom : ℝ × ℝ → ℝ → Prop` (outside `dom`, the value is `+∞`):
    - nonnegative on `dom`,
    - `dom (1, 1) 1` and `F (1, 1) 1 = 0`,
    - `dom` is a convex cone in `ℝ_+^2 × ℝ_+` and `F` is positively homogeneous of degree 1
      and jointly convex on `dom`,
    - extended-real lower semicontinuous in `a ∈ [0, ∞)` (both on `dom` via `lsc_a`, and
      blowing up to `+∞` near points outside `dom` via `lsc_inf`).
    This covers `[0, +∞]`-valued BDP generators including mutual information (Ex. 1, `+∞` at
    `a = 0` for `x ≠ 0`) and posterior-separable costs (Ex. 2, `+∞` off a hyperplane). -/
structure BDPPerspective where
  F : ℝ × ℝ → ℝ → ℝ
  dom : ℝ × ℝ → ℝ → Prop
  nonneg : ∀ x a, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ a → dom x a → 0 ≤ F x a
  dom_norm : dom (1, 1) 1
  norm : F (1, 1) 1 = 0
  dom_homog : ∀ (t : ℝ) (x : ℝ × ℝ) (a : ℝ), 0 ≤ t → 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ a →
    dom x a → dom (t * x.1, t * x.2) (t * a)
  dom_homog_inv : ∀ (t : ℝ) (x : ℝ × ℝ) (a : ℝ), 0 < t → 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ a →
    dom (t * x.1, t * x.2) (t * a) → dom x a
  homog : ∀ (t : ℝ) (x : ℝ × ℝ) (a : ℝ), 0 ≤ t → 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ a →
    dom x a → F (t * x.1, t * x.2) (t * a) = t * F x a
  dom_convex : ∀ (x y : ℝ × ℝ) (a b t : ℝ),
    0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ y.1 → 0 ≤ y.2 → 0 ≤ a → 0 ≤ b → 0 ≤ t → t ≤ 1 →
    dom x a → dom y b →
    dom (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2) (t * a + (1 - t) * b)
  convex : ∀ (x y : ℝ × ℝ) (a b t : ℝ),
    0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ y.1 → 0 ≤ y.2 → 0 ≤ a → 0 ≤ b → 0 ≤ t → t ≤ 1 →
    dom x a → dom y b →
    F (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2) (t * a + (1 - t) * b) ≤
      t * F x a + (1 - t) * F y b
  lsc_a : ∀ x, 0 ≤ x.1 → 0 ≤ x.2 → ∀ a, 0 ≤ a → dom x a →
    ∀ y, y < F x a → ∃ ε > 0, ∀ a', 0 ≤ a' → |a' - a| < ε → dom x a' → y < F x a'
  lsc_inf : ∀ x, 0 ≤ x.1 → 0 ≤ x.2 → ∀ a, 0 ≤ a → ¬ dom x a →
    ∀ M : ℝ, ∃ ε > 0, ∀ a', 0 ≤ a' → |a' - a| < ε → dom x a' → M < F x a'

/-- Build a `BDPPerspective` from a finite valid BDP generator `f : ℝ × ℝ → ℝ` with
    recession function `f∞ : ℝ × ℝ → ℝ` (`dom := True` everywhere). -/
def ofGenerator (f fInf : ℝ × ℝ → ℝ)
    (hf_nn : ∀ x, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ f x)
    (hfInf_nn : ∀ x, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ fInf x)
    (hf_norm : f (1, 1) = 0)
    (_hf_conv : ∀ x y t, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ y.1 → 0 ≤ y.2 → 0 ≤ t → t ≤ 1 →
      f (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2) ≤ t * f x + (1 - t) * f y)
    (hfInf_homog : ∀ t x, 0 ≤ t → 0 ≤ x.1 → 0 ≤ x.2 → fInf (t * x.1, t * x.2) = t * fInf x)
    (hf_persp_conv : ∀ x y a b t, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ y.1 → 0 ≤ y.2 → 0 ≤ a → 0 ≤ b →
      0 ≤ t → t ≤ 1 →
      (if t * a + (1 - t) * b = 0 then fInf (t * x.1 + (1 - t) * y.1, t * x.2 + (1 - t) * y.2)
       else (t * a + (1 - t) * b) * f ((t * x.1 + (1 - t) * y.1) / (t * a + (1 - t) * b),
                                       (t * x.2 + (1 - t) * y.2) / (t * a + (1 - t) * b))) ≤
      t * (if a = 0 then fInf x else a * f (x.1 / a, x.2 / a)) +
      (1 - t) * (if b = 0 then fInf y else b * f (y.1 / b, y.2 / b)))
    (hf_lsc : ∀ x a, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ a → ∀ y,
      y < (if a = 0 then fInf x else a * f (x.1 / a, x.2 / a)) →
      ∃ ε > 0, ∀ a', 0 ≤ a' → |a' - a| < ε →
        y < (if a' = 0 then fInf x else a' * f (x.1 / a', x.2 / a'))) :
    BDPPerspective where
  F x a := if a = 0 then fInf x else a * f (x.1 / a, x.2 / a)
  dom _ _ := True
  nonneg x a hx0 hx1 ha _ := by
    split_ifs with h0
    · exact hfInf_nn x hx0 hx1
    · exact mul_nonneg ha (hf_nn _ (div_nonneg hx0 ha) (div_nonneg hx1 ha))
  dom_norm := trivial
  norm := by simp [hf_norm]
  dom_homog _ _ _ _ _ _ _ _ := trivial
  dom_homog_inv _ _ _ _ _ _ _ _ := trivial
  homog t x a ht hx0 hx1 ha _ := by
    by_cases ht0 : t = 0
    · subst ht0
      have h00 := hfInf_homog 0 (0, 0) (le_refl 0) le_rfl le_rfl
      simp at h00
      simp [h00]
    · by_cases ha0 : a = 0
      · subst ha0; simp [hfInf_homog t x ht hx0 hx1]
      · have hta : t * a ≠ 0 := mul_ne_zero ht0 ha0
        simp only [hta, ha0, ↓reduceIte]
        have h1 : t * x.1 / (t * a) = x.1 / a := mul_div_mul_left _ _ ht0
        have h2 : t * x.2 / (t * a) = x.2 / a := mul_div_mul_left _ _ ht0
        rw [h1, h2]; ring
  dom_convex _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  convex x y a b t hx0 hx1 hy0 hy1 ha hb ht0 ht1 _ _ :=
    hf_persp_conv x y a b t hx0 hx1 hy0 hy1 ha hb ht0 ht1
  lsc_a x hx0 hx1 a ha _ y hy := by
    obtain ⟨ε, hε, h⟩ := hf_lsc x a hx0 hx1 ha y hy
    exact ⟨ε, hε, fun a' ha' hlt _ => h a' ha' hlt⟩
  lsc_inf _ _ _ _ _ h := absurd trivial h

/-- Total perspective cost for a distribution `w` on `K` and signal weights `a : Fin 6 → ℝ`. -/
def perspSum (B : BDPPerspective) (w a : Fin 6 → ℝ) : ℝ :=
  ∑ s : Fin 6, B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s)

/-- `f`-information at prior `1/2` on `K`, restricting the infimum to finite-cost signal weights
    (`∀ s, B.dom (P(w, s)) (a_s)`):
    `I_f(w) = inf { ∑_s F(P(w, s), a_s) : a_s ≥ 0, ∑_s a_s = 1, ∀ s, dom (P(w, s)) a_s }`. -/
def fInfoK (B : BDPPerspective) (w : Fin 6 → ℝ) : ℝ :=
  sInf { y : ℝ | ∃ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) ∧ (∑ s, a s = 1) ∧
    (∀ s, B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s)) ∧
    y = perspSum B w a }

/-- Auxiliary: `sigVec (kPts s)` lies in `ℝ_+^2` for all `s : Fin 6`. -/
lemma sigVec_kPts_nonneg (s : Fin 6) :
    0 ≤ (sigVec (kPts s)).1 ∧ 0 ≤ (sigVec (kPts s)).2 := by
  fin_cases s <;> norm_num [sigVec, kPts]

/-- **Step 1 (Fenchel duality via 2D Hahn–Banach separation of `(1, I_f(w) - δ)` from `closure E`):**
    For any extended-real `BDPPerspective` `B` (allowing `+∞` outside `B.dom`), any strictly
    positive distribution `w` on `K` with a finite-cost feasible weight vector `a0`, and any
    `δ > 0`, there exists `μ ∈ ℝ` and a finite coefficient vector `g : Fin 6 → ℝ` such that:
    1. `g s = inf_{a ≥ 0, dom (P_s) a} [F(P_s, a) + μ a] - μ`,
    2. `fInfoK B w - δ ≤ ∑ s, w s * g s` (tight lower bound at `w`), and
    3. `∀ v, IsDistK v → ∑ s, v s * g s ≤ fInfoK B v` (valid affine minorant on ALL of `N`). -/
theorem step1_fenchel_minorant (B : BDPPerspective) (w : Fin 6 → ℝ) (hw : IsIntDistK w)
    (hfeas_w : ∃ a0 : Fin 6 → ℝ, (∀ s, 0 ≤ a0 s) ∧ (∑ s, a0 s = 1) ∧
      ∀ s, B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a0 s))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (μ : ℝ) (g : Fin 6 → ℝ),
      (∀ s : Fin 6, g s = sInf { z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
        z = B.F (sigVec (kPts s)) a + μ * a } - μ) ∧
      (∀ s : Fin 6, ∀ a : ℝ, 0 ≤ a → B.dom (sigVec (kPts s)) a →
        g s ≤ B.F (sigVec (kPts s)) a + μ * a - μ) ∧
      fInfoK B w - δ ≤ ∑ s : Fin 6, w s * g s ∧
      (∀ v : Fin 6 → ℝ, IsDistK v →
        (∃ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) ∧ (∑ s, a s = 1) ∧
          ∀ s, B.dom (v s * (sigVec (kPts s)).1, v s * (sigVec (kPts s)).2) (a s)) →
        ∑ s : Fin 6, v s * g s ≤ fInfoK B v) := by
  obtain ⟨a0, ha0_nn, ha0_sum, ha0_dom⟩ := hfeas_w
  -- Epigraph of `W_w(m) = inf_{a ≥ 0, ∑ a = m, ∀ s, dom (P(w, s)) a_s} perspSum B w a` in `ℝ × ℝ`.
  let E : Set (ℝ × ℝ) :=
    { p : ℝ × ℝ | ∃ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) ∧ (∑ s, a s = p.1) ∧
      (∀ s, B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s)) ∧
      perspSum B w a ≤ p.2 }
  have hE_conv : Convex ℝ E := by
    rintro ⟨m1, y1⟩ ⟨a1, ha1, hm1, hd1, hy1⟩ ⟨m2, y2⟩ ⟨a2, ha2, hm2, hd2, hy2⟩ t1 t2 ht1 ht2 ht12
    have ht2_eq : t2 = 1 - t1 := by linarith
    refine ⟨fun s => t1 * a1 s + t2 * a2 s,
      fun s => add_nonneg (mul_nonneg ht1 (ha1 s)) (mul_nonneg ht2 (ha2 s)), ?_, ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hm1, hm2]; rfl
    · intro s
      have hs := sigVec_kPts_nonneg s
      have hws := (hw.1 s).le
      have hdc := B.dom_convex
        (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2)
        (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2)
        (a1 s) (a2 s) t1
        (mul_nonneg hws hs.1) (mul_nonneg hws hs.2)
        (mul_nonneg hws hs.1) (mul_nonneg hws hs.2)
        (ha1 s) (ha2 s) ht1 (by linarith) (hd1 s) (hd2 s)
      rw [← ht2_eq] at hdc
      have hx_eq : t1 * (w s * (sigVec (kPts s)).1) + t2 * (w s * (sigVec (kPts s)).1) =
          w s * (sigVec (kPts s)).1 := by rw [ht2_eq]; ring
      have hy_eq : t1 * (w s * (sigVec (kPts s)).2) + t2 * (w s * (sigVec (kPts s)).2) =
          w s * (sigVec (kPts s)).2 := by rw [ht2_eq]; ring
      rwa [hx_eq, hy_eq] at hdc
    · have hsum_le : perspSum B w (fun s => t1 * a1 s + t2 * a2 s) ≤
          t1 * perspSum B w a1 + t2 * perspSum B w a2 := by
        unfold perspSum
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun s _ => ?_)
        have hs := sigVec_kPts_nonneg s
        have hws := (hw.1 s).le
        have hconv := B.convex
          (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2)
          (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2)
          (a1 s) (a2 s) t1
          (mul_nonneg hws hs.1) (mul_nonneg hws hs.2)
          (mul_nonneg hws hs.1) (mul_nonneg hws hs.2)
          (ha1 s) (ha2 s) ht1 (by linarith) (hd1 s) (hd2 s)
        rw [ht2_eq]
        have hx_eq : t1 * (w s * (sigVec (kPts s)).1) + (1 - t1) * (w s * (sigVec (kPts s)).1) =
            w s * (sigVec (kPts s)).1 := by ring
        have hy_eq : t1 * (w s * (sigVec (kPts s)).2) + (1 - t1) * (w s * (sigVec (kPts s)).2) =
            w s * (sigVec (kPts s)).2 := by ring
        rwa [hx_eq, hy_eq] at hconv
      dsimp; nlinarith
  have h1_mem : (1, fInfoK B w + 1) ∈ E := by
    have hne : { y : ℝ | ∃ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) ∧ (∑ s, a s = 1) ∧
        (∀ s, B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s)) ∧
        y = perspSum B w a }.Nonempty :=
      ⟨perspSum B w a0, a0, ha0_nn, ha0_sum, ha0_dom, rfl⟩
    have hbdd : BddBelow { y : ℝ | ∃ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) ∧ (∑ s, a s = 1) ∧
        (∀ s, B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s)) ∧
        y = perspSum B w a } := by
      refine ⟨0, ?_⟩
      rintro y ⟨a, ha, _, hda, rfl⟩
      exact Finset.sum_nonneg (fun s _ =>
        B.nonneg _ _ (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).1)
          (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).2) (ha s) (hda s))
    obtain ⟨y, ⟨a, ha, hsum, hda, rfl⟩, hylt⟩ := Real.lt_sInf_add_pos hne (by norm_num : (0 : ℝ) < 1)
    exact ⟨a, ha, hsum, hda, hylt.le⟩
  -- Key closure property: any point `(1, y)` in `closure E` satisfies `fInfoK B w ≤ y`!
  have hclos_lb : ∀ y : ℝ, (1, y) ∈ closure E → fInfoK B w ≤ y := by
    intro y hy
    by_contra hlt; push Not at hlt
    have hmem_seq : ∃ seq : ℕ → ℝ × ℝ, (∀ k, seq k ∈ E) ∧ Filter.Tendsto seq Filter.atTop (nhds (1, y)) :=
      mem_closure_iff_seq_limit.mp hy
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hmem_seq
    choose a ha hsum hda hle using hseq_mem
    have hlim1 : Filter.Tendsto (fun k => (seq k).1) Filter.atTop (nhds 1) :=
      (continuous_fst.tendsto (1, y)).comp hseq_lim
    have hlim2 : Filter.Tendsto (fun k => (seq k).2) Filter.atTop (nhds y) :=
      (continuous_snd.tendsto (1, y)).comp hseq_lim
    -- Eventually `∑ a_k ≤ 2`, so `a_k ∈ [0, 2]^6` (compact!).
    have hev : ∀ᶠ k in Filter.atTop, (seq k).1 ≤ 2 :=
      hlim1.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev
    let b : ℕ → Fin 6 → ℝ := fun k => a (k + K0)
    have hb_mem : ∀ k, b k ∈ Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (0 : ℝ) 2) := by
      intro k s _
      refine ⟨ha (k + K0) s, ?_⟩
      have h1 := Finset.single_le_sum (f := a (k + K0)) (fun t _ => ha (k + K0) t) (Finset.mem_univ s)
      have h2 := hsum (k + K0)
      have h3 := hK0 (k + K0) (by omega)
      linarith
    have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (0 : ℝ) 2)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    obtain ⟨aStar, haStar_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hb_mem
    have haStar_nn : ∀ s, 0 ≤ aStar s := fun s => (haStar_mem s (Set.mem_univ s)).1
    have hsum_aStar : ∑ s : Fin 6, aStar s = 1 := by
      have h1 : Filter.Tendsto (fun k => ∑ s : Fin 6, b (φ k) s) Filter.atTop (nhds (∑ s : Fin 6, aStar s)) := by
        simp_rw [Fin.sum_univ_six]
        have hc : ∀ s : Fin 6, Filter.Tendsto (fun k => b (φ k) s) Filter.atTop (nhds (aStar s)) :=
          fun s => ((continuous_apply s).tendsto aStar).comp hφ_lim
        exact (((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)).add (hc 5)
      have h2 : Filter.Tendsto (fun k => ∑ s : Fin 6, b (φ k) s) Filter.atTop (nhds 1) := by
        have hsub : Filter.Tendsto (fun k => (seq (φ k + K0)).1) Filter.atTop (nhds 1) :=
          hlim1.comp ((Filter.tendsto_add_atTop_nat K0).comp hφ_mono.tendsto_atTop)
        simpa [b, hsum] using hsub
      exact tendsto_nhds_unique h1 h2
    -- Every coordinate of the limit `aStar` stays in `B.dom` (otherwise `lsc_inf` blows up!).
    have haStar_dom : ∀ s : Fin 6,
        B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (aStar s) := by
      intro s
      by_contra hnd
      obtain ⟨ε, hε_pos, hε⟩ := B.lsc_inf
        (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2)
        (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).1)
        (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).2)
        (aStar s) (haStar_nn s) hnd (y + 1)
      have hev_s : ∀ᶠ k in Filter.atTop, |b (φ k) s - aStar s| < ε := by
        have hl : Filter.Tendsto (fun k => b (φ k) s) Filter.atTop (nhds (aStar s)) :=
          ((continuous_apply s).tendsto aStar).comp hφ_lim
        exact (Metric.tendsto_atTop.mp hl ε hε_pos).elim (fun N hN =>
          Filter.eventually_atTop.mpr ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩)
      have hev_y : ∀ᶠ k in Filter.atTop, (seq (φ k + K0)).2 < y + 1 := by
        have hsub : Filter.Tendsto (fun k => (seq (φ k + K0)).2) Filter.atTop (nhds y) :=
          hlim2.comp ((Filter.tendsto_add_atTop_nat K0).comp hφ_mono.tendsto_atTop)
        exact hsub.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨k, hk_s, hk_y⟩ := (hev_s.and hev_y).exists
      have hbig : y + 1 < B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (b (φ k) s) :=
        hε (b (φ k) s) (ha (φ k + K0) s) hk_s (hda (φ k + K0) s)
      have hle_sum : B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (b (φ k) s) ≤
          perspSum B w (b (φ k)) :=
        Finset.single_le_sum
          (f := fun t => B.F (w t * (sigVec (kPts t)).1, w t * (sigVec (kPts t)).2) (b (φ k) t))
          (fun t _ => B.nonneg _ _ (mul_nonneg (hw.1 t).le (sigVec_kPts_nonneg t).1)
            (mul_nonneg (hw.1 t).le (sigVec_kPts_nonneg t).2) (ha (φ k + K0) t) (hda (φ k + K0) t))
          (Finset.mem_univ s)
      have hup : perspSum B w (b (φ k)) ≤ (seq (φ k + K0)).2 := hle (φ k + K0)
      linarith
    -- By lower semicontinuity of each `B.F (P(w, s), ·)`, `perspSum B w aStar ≤ y`.
    have hpersp_le : perspSum B w aStar ≤ y := by
      by_contra hgt; push Not at hgt
      set gap := (perspSum B w aStar - y) / 12 with hgap_def
      have hgap_pos : 0 < gap := by linarith
      have hcoord : ∀ s : Fin 6, ∃ ε > 0, ∀ a', 0 ≤ a' → |a' - aStar s| < ε →
          B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) a' →
          B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (aStar s) - gap <
          B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) a' :=
        fun s => B.lsc_a _ (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).1)
          (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).2) (aStar s) (haStar_nn s) (haStar_dom s) _ (by linarith)
      choose ε hε_pos hε using hcoord
      have hev_s : ∀ s : Fin 6, ∀ᶠ k in Filter.atTop, |b (φ k) s - aStar s| < ε s := by
        intro s
        have hl : Filter.Tendsto (fun k => b (φ k) s) Filter.atTop (nhds (aStar s)) :=
          ((continuous_apply s).tendsto aStar).comp hφ_lim
        exact (Metric.tendsto_atTop.mp hl (ε s) (hε_pos s)).elim (fun N hN =>
          Filter.eventually_atTop.mpr ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩)
      have hev_y : ∀ᶠ k in Filter.atTop, (seq (φ k + K0)).2 < y + gap := by
        have hsub : Filter.Tendsto (fun k => (seq (φ k + K0)).2) Filter.atTop (nhds y) :=
          hlim2.comp ((Filter.tendsto_add_atTop_nat K0).comp hφ_mono.tendsto_atTop)
        exact hsub.eventually (Iio_mem_nhds (by linarith))
      have hev_all : ∀ᶠ k in Filter.atTop,
          (∀ s : Fin 6, |b (φ k) s - aStar s| < ε s) ∧ (seq (φ k + K0)).2 < y + gap :=
        (Filter.eventually_all.mpr hev_s).and hev_y
      obtain ⟨k, hk_s, hk_y⟩ := hev_all.exists
      have hlb : ∑ s : Fin 6,
          (B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (aStar s) - gap) <
          perspSum B w (b (φ k)) := by
        unfold perspSum
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ =>
          hε s (b (φ k) s) (ha (φ k + K0) s) (hk_s s) (hda (φ k + K0) s))
      have hsum_gap : ∑ s : Fin 6,
          (B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (aStar s) - gap) =
          perspSum B w aStar - 6 * gap := by
        rw [Finset.sum_sub_distrib]; simp [perspSum]
      have hup : perspSum B w (b (φ k)) ≤ (seq (φ k + K0)).2 := hle (φ k + K0)
      linarith
    have hinf_le : fInfoK B w ≤ perspSum B w aStar := by
      unfold fInfoK
      refine csInf_le ⟨0, ?_⟩ ⟨aStar, haStar_nn, hsum_aStar, haStar_dom, rfl⟩
      rintro z ⟨c, hc, _, hdc, rfl⟩
      exact Finset.sum_nonneg (fun s _ =>
        B.nonneg _ _ (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).1)
          (mul_nonneg (hw.1 s).le (sigVec_kPts_nonneg s).2) (hc s) (hdc s))
    linarith
  have hnot_mem : (1, fInfoK B w - δ) ∉ closure E := fun h => by linarith [hclos_lb _ h]
  -- Apply geometric Hahn–Banach separation to `(1, fInfoK B w - δ)` and `closure E`!
  obtain ⟨L, u, hLu, huE⟩ := geometric_hahn_banach_point_closed hE_conv.closure isClosed_closure hnot_mem
  let α : ℝ := L (1, 0)
  let β : ℝ := L (0, 1)
  have hL_eq : ∀ p : ℝ × ℝ, L p = α * p.1 + β * p.2 := by
    intro ⟨x, y⟩
    have : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]; simp [α, β]; ring
  -- `β ≥ 0` because `(1, y) ∈ E` for arbitrarily large `y`.
  have hβ_nn : 0 ≤ β := by
    by_contra hneg; push Not at hneg
    obtain ⟨a, ha, hsum, hda, hle⟩ := h1_mem
    let Y := max (fInfoK B w + 1) ((u - α) / β + 1)
    have hY_mem : (1, Y) ∈ closure E := subset_closure ⟨a, ha, hsum, hda, hle.trans (le_max_left _ _)⟩
    have h1 := huE (1, Y) hY_mem; rw [hL_eq] at h1; dsimp at h1
    have h2 : β * Y < u - α := by
      have : (u - α) / β < Y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have := mul_lt_mul_of_neg_left this hneg
      have hc : β * ((u - α) / β) = u - α := mul_div_cancel₀ _ hneg.ne
      linarith
    linarith
  -- `β > 0` (the separating line is NOT vertical!) because `W_w(1)` is finite!
  have hβ_pos : 0 < β := by
    rcases eq_or_lt_of_le hβ_nn with hzero | hpos
    · have h1 := huE (1, fInfoK B w + 1) (subset_closure h1_mem)
      rw [hL_eq] at h1 hLu; dsimp at h1 hLu
      rw [← hzero] at h1 hLu
      linarith
    · exact hpos
  let μ : ℝ := α / β
  have hsep : ∀ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) →
      (∀ s, B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s)) →
      fInfoK B w - δ < ∑ s : Fin 6, (B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s) + μ * a s) - μ := by
    intro a ha hda
    have hmem : (∑ s, a s, perspSum B w a) ∈ closure E := subset_closure ⟨a, ha, rfl, hda, le_refl _⟩
    have h1 := huE _ hmem; rw [hL_eq] at h1 hLu; dsimp at h1 hLu
    have h2 : α + β * (fInfoK B w - δ) < α * (∑ s, a s) + β * perspSum B w a := by linarith
    have h3 : μ + (fInfoK B w - δ) < μ * (∑ s, a s) + perspSum B w a := by
      have := div_lt_div_of_pos_right h2 hβ_pos
      have hl : (α + β * (fInfoK B w - δ)) / β = μ + (fInfoK B w - δ) := by
        simp only [μ]; field_simp [hβ_pos.ne']
      have hr : (α * (∑ s, a s) + β * perspSum B w a) / β = μ * (∑ s, a s) + perspSum B w a := by
        simp only [μ]; field_simp [hβ_pos.ne']
      linarith
    have h4 : μ * (∑ s, a s) + perspSum B w a =
        ∑ s : Fin 6, (B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s) + μ * a s) := by
      unfold perspSum; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith
  -- Finite per-coordinate anchor `aStar_s := a0 s / w s` (in `B.dom (sigVec (kPts s))`).
  have ha0_scaled_dom : ∀ s : Fin 6, B.dom (sigVec (kPts s)) (a0 s / w s) := fun s => by
    have hd := ha0_dom s
    refine B.dom_homog_inv (w s) (sigVec (kPts s)) (a0 s / w s) (hw.1 s)
      (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 (div_nonneg (ha0_nn s) (hw.1 s).le) ?_
    rwa [mul_div_cancel₀ _ (hw.1 s).ne']
  -- Define `g s := inf_{a ≥ 0, dom (P_s) a} [B.F (sigVec (kPts s)) a + μ * a] - μ`.
  let g : Fin 6 → ℝ := fun s =>
    sInf { z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
      z = B.F (sigVec (kPts s)) a + μ * a } - μ
  have hbdd_s : ∀ s : Fin 6,
      BddBelow { z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
        z = B.F (sigVec (kPts s)) a + μ * a } := by
    intro s
    -- Keep the finite anchor `a0 t` on all `t ≠ s`!
    let C0 := ∑ t ∈ Finset.univ.erase s,
      (B.F (w t * (sigVec (kPts t)).1, w t * (sigVec (kPts t)).2) (a0 t) + μ * a0 t)
    refine ⟨(fInfoK B w - δ + μ - C0) / w s, ?_⟩
    rintro z ⟨a, ha, hda, rfl⟩
    let atest : Fin 6 → ℝ := fun t => if t = s then w s * a else a0 t
    have hsp := hsep atest
      (fun t => by simp only [atest]; split_ifs; exact mul_nonneg (hw.1 s).le ha; exact ha0_nn t)
      (fun t => by
        simp only [atest]; split_ifs with hts
        · subst hts
          exact B.dom_homog (w t) (sigVec (kPts t)) a (hw.1 t).le
            (sigVec_kPts_nonneg t).1 (sigVec_kPts_nonneg t).2 ha hda
        · exact ha0_dom t)
    have heq_sum : ∑ t : Fin 6, (B.F (w t * (sigVec (kPts t)).1, w t * (sigVec (kPts t)).2) (atest t) + μ * atest t) =
        w s * (B.F (sigVec (kPts s)) a + μ * a) + C0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      congr 1
      · simp only [atest, ↓reduceIte]
        rw [B.homog (w s) (sigVec (kPts s)) a (hw.1 s).le (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 ha hda]
        ring
      · refine Finset.sum_congr rfl (fun t ht => ?_)
        have hts : t ≠ s := Finset.ne_of_mem_erase ht
        simp [atest, hts]
    rw [heq_sum] at hsp
    rw [div_le_iff₀ (hw.1 s)]; linarith
  have hg_le : ∀ s : Fin 6, ∀ a : ℝ, 0 ≤ a → B.dom (sigVec (kPts s)) a →
      g s ≤ B.F (sigVec (kPts s)) a + μ * a - μ := by
    intro s a ha hda
    have := csInf_le (hbdd_s s) ⟨a, ha, hda, rfl⟩
    unfold g; linarith
  refine ⟨μ, g, fun _ => rfl, hg_le, ?_, ?_⟩
  · -- Tight lower bound at `w`: `fInfoK B w - δ ≤ ∑ s, w s * g s`!
    by_contra hlt; push Not at hlt
    set gap := (fInfoK B w - δ - ∑ s : Fin 6, w s * g s) / 12 with hgap_def
    have hgap_pos : 0 < gap := by linarith
    have hpick : ∀ s : Fin 6, ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
        B.F (sigVec (kPts s)) a + μ * a - μ < g s + gap / w s := by
      intro s
      have hne_s : { z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
          z = B.F (sigVec (kPts s)) a + μ * a }.Nonempty :=
        ⟨B.F (sigVec (kPts s)) (a0 s / w s) + μ * (a0 s / w s),
          a0 s / w s, div_nonneg (ha0_nn s) (hw.1 s).le, ha0_scaled_dom s, rfl⟩
      obtain ⟨z, ⟨a, ha, hda, rfl⟩, hzlt⟩ := Real.lt_sInf_add_pos hne_s (div_pos hgap_pos (hw.1 s))
      exact ⟨a, ha, hda, by unfold g; linarith⟩
    choose a ha hda happrox_s using hpick
    let aw : Fin 6 → ℝ := fun s => w s * a s
    have hsp := hsep aw
      (fun s => mul_nonneg (hw.1 s).le (ha s))
      (fun s => B.dom_homog (w s) (sigVec (kPts s)) (a s) (hw.1 s).le
        (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 (ha s) (hda s))
    have hsum_eq : ∑ s : Fin 6, (B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (aw s) + μ * aw s) - μ =
        ∑ s : Fin 6, w s * (B.F (sigVec (kPts s)) (a s) + μ * a s - μ) := by
      have hterm : ∀ s : Fin 6,
          B.F (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (aw s) + μ * aw s =
          w s * (B.F (sigVec (kPts s)) (a s) + μ * a s) := fun s => by
        simp only [aw]
        rw [B.homog (w s) (sigVec (kPts s)) (a s) (hw.1 s).le (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 (ha s) (hda s)]
        ring
      simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul]
    rw [hsum_eq] at hsp
    have hlt_sum : ∑ s : Fin 6, w s * (B.F (sigVec (kPts s)) (a s) + μ * a s - μ) <
        ∑ s : Fin 6, w s * (g s + gap / w s) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ =>
        mul_lt_mul_of_pos_left (happrox_s s) (hw.1 s))
    have hrhs : ∑ s : Fin 6, w s * (g s + gap / w s) = ∑ s : Fin 6, w s * g s + 6 * gap := by
      have : ∀ s : Fin 6, w s * (g s + gap / w s) = w s * g s + gap := fun s => by
        rw [mul_add, mul_div_cancel₀ _ (hw.1 s).ne']
      simp_rw [this, Finset.sum_add_distrib]; simp
    linarith
  · -- Global minorant on ALL `v ∈ N` with a finite feasible `av`: `∑ s, v s * g s ≤ fInfoK B v`!
    intro v hv ⟨av, hav_nn, hav_sum, hav_dom⟩
    unfold fInfoK
    refine le_csInf ⟨perspSum B v av, av, hav_nn, hav_sum, hav_dom, rfl⟩ ?_
    rintro y ⟨a, ha, hsum_a, hda, rfl⟩
    have hterm : ∀ s : Fin 6, v s * g s ≤
        B.F (v s * (sigVec (kPts s)).1, v s * (sigVec (kPts s)).2) (a s) + μ * a s - v s * μ := by
      intro s
      by_cases hvs : v s = 0
      · rw [hvs, zero_mul, zero_mul, zero_mul]; simp only [zero_mul, sub_zero]
        by_contra hneg; push Not at hneg
        -- Start at the finite anchor `aS := a0 s / w s` instead of `0`!
        let aS := a0 s / w s
        have haS_nn : 0 ≤ aS := div_nonneg (ha0_nn s) (hw.1 s).le
        have haS_dom : B.dom (sigVec (kPts s)) aS := ha0_scaled_dom s
        have hda0 : B.dom (0, 0) (a s) := by
          have hd := hda s
          simpa [hvs] using hd
        have hM_bound : ∀ n : ℕ, g s + μ ≤ B.F (sigVec (kPts s)) aS + μ * aS +
            (n : ℝ) * (B.F (0, 0) (a s) + μ * a s) := by
          intro n
          have hscale : ∀ t : ℝ, 0 ≤ t →
              B.dom (sigVec (kPts s)) (aS + t * a s) ∧
              B.F (sigVec (kPts s)) (aS + t * a s) ≤ B.F (sigVec (kPts s)) aS + t * B.F (0, 0) (a s) := by
            intro t ht
            have hd1 : B.dom (2 * (sigVec (kPts s)).1, 2 * (sigVec (kPts s)).2) (2 * aS) :=
              B.dom_homog 2 (sigVec (kPts s)) aS (by norm_num)
                (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 haS_nn haS_dom
            have hd2 : B.dom (0, 0) (2 * (t * a s)) := by
              have h := B.dom_homog (2 * t) (0, 0) (a s) (by positivity) le_rfl le_rfl (ha s) hda0
              have h00 : (2 * t * (0 : ℝ), 2 * t * (0 : ℝ)) = (0, 0) := by ext <;> ring
              rwa [h00, show 2 * t * a s = 2 * (t * a s) by ring] at h
            have hL2 : ((1 / 2 : ℝ) * (2 * (sigVec (kPts s)).1) + (1 - 1 / 2) * 0,
                        (1 / 2 : ℝ) * (2 * (sigVec (kPts s)).2) + (1 - 1 / 2) * 0) = sigVec (kPts s) := by
              ext <;> ring
            have hA2 : (1 / 2 : ℝ) * (2 * aS) + (1 - 1 / 2) * (2 * (t * a s)) = aS + t * a s := by ring
            have hdom_c := B.dom_convex (2 * (sigVec (kPts s)).1, 2 * (sigVec (kPts s)).2) (0, 0)
              (2 * aS) (2 * (t * a s)) (1 / 2)
              (by linarith [(sigVec_kPts_nonneg s).1]) (by linarith [(sigVec_kPts_nonneg s).2])
              le_rfl le_rfl (by positivity) (by nlinarith [ha s]) (by norm_num) (by norm_num) hd1 hd2
            rw [hL2, hA2] at hdom_c
            have hc2 := B.convex (2 * (sigVec (kPts s)).1, 2 * (sigVec (kPts s)).2) (0, 0)
              (2 * aS) (2 * (t * a s)) (1 / 2)
              (by linarith [(sigVec_kPts_nonneg s).1]) (by linarith [(sigVec_kPts_nonneg s).2])
              le_rfl le_rfl (by positivity) (by nlinarith [ha s]) (by norm_num) (by norm_num) hd1 hd2
            rw [hL2, hA2] at hc2
            have hh1 := B.homog 2 (sigVec (kPts s)) aS (by norm_num)
              (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 haS_nn haS_dom
            have hh2 := B.homog (2 * t) (0, 0) (a s) (by positivity) le_rfl le_rfl (ha s) hda0
            have h00 : (2 * t * (0 : ℝ), 2 * t * (0 : ℝ)) = (0, 0) := by ext <;> ring
            rw [h00, show 2 * t * a s = 2 * (t * a s) by ring] at hh2
            rw [hh1, hh2] at hc2
            exact ⟨hdom_c, by linarith⟩
          obtain ⟨hdom_n, hs_n⟩ := hscale (n : ℝ) (Nat.cast_nonneg n)
          have hlo_n := hg_le s (aS + (n : ℝ) * a s)
            (add_nonneg haS_nn (mul_nonneg (Nat.cast_nonneg n) (ha s))) hdom_n
          linarith
        obtain ⟨n, hn⟩ := exists_nat_gt ((B.F (sigVec (kPts s)) aS + μ * aS - g s - μ) / (-(B.F (0, 0) (a s) + μ * a s)))
        have hpos_d : 0 < -(B.F (0, 0) (a s) + μ * a s) := by linarith
        have hcontra := hM_bound n
        have : B.F (sigVec (kPts s)) aS + μ * aS - g s - μ < (n : ℝ) * (-(B.F (0, 0) (a s) + μ * a s)) :=
          (div_lt_iff₀ hpos_d).mp hn
        linarith
      · have hvp : 0 < v s := lt_of_le_of_ne (hv.1 s) (Ne.symm hvs)
        have hda_s : B.dom (sigVec (kPts s)) (a s / v s) := by
          refine B.dom_homog_inv (v s) (sigVec (kPts s)) (a s / v s) hvp
            (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 (div_nonneg (ha s) hvp.le) ?_
          rw [mul_div_cancel₀ _ hvp.ne']; exact hda s
        have hlo := hg_le s (a s / v s) (div_nonneg (ha s) hvp.le) hda_s
        have hhom := B.homog (v s) (sigVec (kPts s)) (a s / v s) hvp.le
          (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 (div_nonneg (ha s) hvp.le) hda_s
        rw [mul_div_cancel₀ _ hvp.ne'] at hhom
        have hmul := mul_le_mul_of_nonneg_left hlo hvp.le
        have hRHS : v s * (B.F (sigVec (kPts s)) (a s / v s) + μ * (a s / v s) - μ) =
            B.F (v s * (sigVec (kPts s)).1, v s * (sigVec (kPts s)).2) (a s) + μ * a s - v s * μ := by
          rw [mul_sub, mul_add, ← hhom]; field_simp [hvp.ne']
        linarith
    have hsum : ∑ s : Fin 6, v s * g s ≤
        ∑ s : Fin 6, (B.F (v s * (sigVec (kPts s)).1, v s * (sigVec (kPts s)).2) (a s) + μ * a s - v s * μ) :=
      Finset.sum_le_sum (fun s _ => hterm s)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
               hsum_a, hv.2.1, one_mul, mul_one] at hsum
    unfold perspSum; linarith

/-! ### 5. Explicit Interior Points & Step 2 ("affine, nonnegative near a point, small at it, so small on N") -/

def wTau1 : Fin 6 → ℝ := ![1 / 5, 0, 0, 4 / 5, 0, 0]
def wTau2 : Fin 6 → ℝ := ![0, 1 / 2, 0, 0, 1 / 2, 0]
def wTau3 : Fin 6 → ℝ := ![0, 0, 4 / 5, 0, 0, 1 / 5]
def wTau4 : Fin 6 → ℝ := ![1 / 2, 0, 0, 0, 0, 1 / 2]
def wUnif : Fin 6 → ℝ := ![1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6, 1 / 6]

/-- Three explicit strictly positive interior points of `N = Δ_{1/2}(K)`, one for each `L_i`. -/
def wInt1 : Fin 6 → ℝ := fun s => (9 / 10) * wTau1 s + (1 / 10) * wUnif s
def wInt2 : Fin 6 → ℝ := fun s => (9 / 10) * wTau2 s + (1 / 10) * wUnif s
def wInt3 : Fin 6 → ℝ := fun s => (9 / 10) * wTau3 s + (1 / 10) * wUnif s

lemma wInt_isInt : IsIntDistK wInt1 ∧ IsIntDistK wInt2 ∧ IsIntDistK wInt3 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro s; fin_cases s <;> norm_num [wInt1, wTau1, wUnif]
  · simp [Fin.sum_univ_six, wInt1, wTau1, wUnif]; norm_num
  · simp [Fin.sum_univ_six, wInt1, wTau1, wUnif, kPts]; norm_num
  · intro s; fin_cases s <;> norm_num [wInt2, wTau2, wUnif]
  · simp [Fin.sum_univ_six, wInt2, wTau2, wUnif]; norm_num
  · simp [Fin.sum_univ_six, wInt2, wTau2, wUnif, kPts]; norm_num
  · intro s; fin_cases s <;> norm_num [wInt3, wTau3, wUnif]
  · simp [Fin.sum_univ_six, wInt3, wTau3, wUnif]; norm_num
  · simp [Fin.sum_univ_six, wInt3, wTau3, wUnif, kPts]; norm_num

lemma wTau_isDist : IsDistK wTau1 ∧ IsDistK wTau2 ∧ IsDistK wTau3 ∧ IsDistK wTau4 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro s; fin_cases s <;> norm_num [wTau1]
  · simp [Fin.sum_univ_six, wTau1]; norm_num
  · simp [Fin.sum_univ_six, wTau1, kPts]; norm_num
  · intro s; fin_cases s <;> norm_num [wTau2]
  · simp [Fin.sum_univ_six, wTau2]; norm_num
  · simp [Fin.sum_univ_six, wTau2, kPts]; norm_num
  · intro s; fin_cases s <;> norm_num [wTau3]
  · simp [Fin.sum_univ_six, wTau3]; norm_num
  · simp [Fin.sum_univ_six, wTau3, kPts]; norm_num
  · intro s; fin_cases s <;> norm_num [wTau4]
  · simp [Fin.sum_univ_six, wTau4]; norm_num
  · simp [Fin.sum_univ_six, wTau4, kPts]

/-- **Step 2 helper ("affine, nonnegative near `w₀`, at most `δ` at `w₀`, hence `|·| ≤ δ/t` at `v`"):** -/
lemma affine_small_of_int {L : (Fin 6 → ℝ) → ℝ} {g : Fin 6 → ℝ} {w0 v : Fin 6 → ℝ}
    {t δ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {L_coeff : Fin 6 → ℝ} {L_const : ℝ}
    (hL_aff : ∀ w, L w = (∑ s, w s * L_coeff s) - L_const)
    (h0_nn : 0 ≤ L w0 - ∑ s, w0 s * g s)
    (h0_le : L w0 - ∑ s, w0 s * g s ≤ δ)
    (hplus_nn : 0 ≤ L (fun s => (w0 s - t * v s) / (1 - t)) -
      ∑ s, ((w0 s - t * v s) / (1 - t)) * g s)
    (hminus_nn : 0 ≤ L (fun s => (1 - t) * w0 s + t * v s) -
      ∑ s, ((1 - t) * w0 s + t * v s) * g s) :
    |L v - ∑ s, v s * g s| ≤ δ / t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hlin_plus : (1 - t) * (L (fun s => (w0 s - t * v s) / (1 - t)) -
      ∑ s, ((w0 s - t * v s) / (1 - t)) * g s) + t * (L v - ∑ s, v s * g s) =
      L w0 - ∑ s, w0 s * g s := by
    rw [hL_aff, hL_aff, hL_aff]
    have h1 : (1 - t) * (∑ s, (w0 s - t * v s) / (1 - t) * L_coeff s) + t * (∑ s, v s * L_coeff s) =
        ∑ s, w0 s * L_coeff s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_); field_simp [h1t.ne']; ring
    have h2 : (1 - t) * (∑ s, (w0 s - t * v s) / (1 - t) * g s) + t * (∑ s, v s * g s) =
        ∑ s, w0 s * g s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_); field_simp [h1t.ne']; ring
    linarith
  have hlin_minus : L (fun s => (1 - t) * w0 s + t * v s) -
      ∑ s, ((1 - t) * w0 s + t * v s) * g s =
      (1 - t) * (L w0 - ∑ s, w0 s * g s) + t * (L v - ∑ s, v s * g s) := by
    rw [hL_aff, hL_aff, hL_aff]
    have h1 : ∑ s, ((1 - t) * w0 s + t * v s) * L_coeff s =
        (1 - t) * (∑ s, w0 s * L_coeff s) + t * (∑ s, v s * L_coeff s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => by ring)
    have h2 : ∑ s, ((1 - t) * w0 s + t * v s) * g s =
        (1 - t) * (∑ s, w0 s * g s) + t * (∑ s, v s * g s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => by ring)
    linarith
  have hup : L v - ∑ s, v s * g s ≤ δ / t := by
    rw [le_div_iff₀ ht0]
    have hterm : 0 ≤ (1 - t) * (L (fun s => (w0 s - t * v s) / (1 - t)) -
        ∑ s, ((w0 s - t * v s) / (1 - t)) * g s) := mul_nonneg h1t.le hplus_nn
    linarith
  have hlo : -(δ / t) ≤ L v - ∑ s, v s * g s := by
    rw [neg_le, le_div_iff₀ ht0]
    have hterm : (1 - t) * (L w0 - ∑ s, w0 s * g s) ≤ δ := by nlinarith
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- **Complete End-to-End Theorem (`max3K` is NOT `f`-information for ANY `BDPPerspective`!):**
    NO valid BDP generator (convex, lower semicontinuous, normalized at `(1, 1)`, nonnegative,
    with BDP's recession convention at `a = 0`) can satisfy `fInfoK B w = max3K w` for all
    distributions `w` on `K = {0, 1/4, 3/8, 5/8, 3/4, 1}` with prior `1/2`! -/
private lemma wInt1_region :
    max3K wInt1 = L1K wInt1 ∧
    (∀ v ∈ [wTau1, wTau2, wTau3, wTau4],
      (∀ s, 0 ≤ (wInt1 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
      max3K (fun s => (wInt1 s - (1 / 100) * v s) / (1 - 1 / 100)) =
        L1K (fun s => (wInt1 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
      max3K (fun s => (1 - 1 / 100) * wInt1 s + (1 / 100) * v s) =
        L1K (fun s => (1 - 1 / 100) * wInt1 s + (1 / 100) * v s)) := by
  refine ⟨by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wUnif, kPts, H1, H2, H3]; norm_num, ?_⟩
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt1, wTau1, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt1, wTau1, wTau2, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wTau2, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wTau2, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt1, wTau1, wTau3, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wTau3, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wTau3, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt1, wTau1, wTau4, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wTau4, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt1, wTau1, wTau4, wUnif, kPts, H1, H2, H3]; norm_num⟩

private lemma wInt2_region :
    max3K wInt2 = L2K wInt2 ∧
    (∀ v ∈ [wTau1, wTau2, wTau3, wTau4],
      (∀ s, 0 ≤ (wInt2 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
      max3K (fun s => (wInt2 s - (1 / 100) * v s) / (1 - 1 / 100)) =
        L2K (fun s => (wInt2 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
      max3K (fun s => (1 - 1 / 100) * wInt2 s + (1 / 100) * v s) =
        L2K (fun s => (1 - 1 / 100) * wInt2 s + (1 / 100) * v s)) := by
  refine ⟨by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wUnif, kPts, H1, H2, H3]; norm_num, ?_⟩
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt2, wTau2, wTau1, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wTau1, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wTau1, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt2, wTau2, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt2, wTau2, wTau3, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wTau3, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wTau3, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt2, wTau2, wTau4, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wTau4, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt2, wTau2, wTau4, wUnif, kPts, H1, H2, H3]; norm_num⟩

private lemma wInt3_region :
    max3K wInt3 = L3K wInt3 ∧
    (∀ v ∈ [wTau1, wTau2, wTau3, wTau4],
      (∀ s, 0 ≤ (wInt3 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
      max3K (fun s => (wInt3 s - (1 / 100) * v s) / (1 - 1 / 100)) =
        L3K (fun s => (wInt3 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
      max3K (fun s => (1 - 1 / 100) * wInt3 s + (1 / 100) * v s) =
        L3K (fun s => (1 - 1 / 100) * wInt3 s + (1 / 100) * v s)) := by
  refine ⟨by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wUnif, kPts, H1, H2, H3]; norm_num, ?_⟩
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt3, wTau3, wTau1, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wTau1, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wTau1, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt3, wTau3, wTau2, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wTau2, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wTau2, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt3, wTau3, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wUnif, kPts, H1, H2, H3]; norm_num⟩
  · refine ⟨fun s => by fin_cases s <;> norm_num [wInt3, wTau3, wTau4, wUnif],
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wTau4, wUnif, kPts, H1, H2, H3]; norm_num,
            by unfold max3K L1K L2K L3K; simp [Fin.sum_univ_six, wInt3, wTau3, wTau4, wUnif, kPts, H1, H2, H3]; norm_num⟩

theorem max3_not_f_info (B : BDPPerspective)
    (hfeas : ∀ w : Fin 6 → ℝ, IsDistK w →
      ∃ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) ∧ (∑ s, a s = 1) ∧
        ∀ s, B.dom (w s * (sigVec (kPts s)).1, w s * (sigVec (kPts s)).2) (a s))
    (heq : ∀ w : Fin 6 → ℝ, IsDistK w → fInfoK B w = max3K w) : False := by
  obtain ⟨hi1, hi2, hi3⟩ := wInt_isInt
  obtain ⟨ht1, ht2, ht3, ht4⟩ := wTau_isDist
  have hfeas1 := hfeas wInt1 ⟨fun s => (hi1.1 s).le, hi1.2.1, hi1.2.2⟩
  have hfeas2 := hfeas wInt2 ⟨fun s => (hi2.1 s).le, hi2.2.1, hi2.2.2⟩
  have hfeas3 := hfeas wInt3 ⟨fun s => (hi3.1 s).le, hi3.2.1, hi3.2.2⟩
  obtain ⟨μ1, g1, hg1_eq, hg1_le, h1_lb, h1_glob⟩ := step1_fenchel_minorant B wInt1 hi1 hfeas1 (1 / 10000) (by norm_num)
  obtain ⟨μ2, g2, hg2_eq, hg2_le, h2_lb, h2_glob⟩ := step1_fenchel_minorant B wInt2 hi2 hfeas2 (1 / 10000) (by norm_num)
  obtain ⟨μ3, g3, hg3_eq, hg3_le, h3_lb, h3_glob⟩ := step1_fenchel_minorant B wInt3 hi3 hfeas3 (1 / 10000) (by norm_num)
  -- Finite per-coordinate witness `aS s` in `B.dom (sigVec (kPts s))` from `hfeas1`.
  have hdom_s : ∀ s : Fin 6, ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a := by
    obtain ⟨a0, ha0_nn, _, ha0_dom⟩ := hfeas1
    intro s
    refine ⟨a0 s / wInt1 s, div_nonneg (ha0_nn s) (hi1.1 s).le, ?_⟩
    refine B.dom_homog_inv (wInt1 s) (sigVec (kPts s)) (a0 s / wInt1 s) (hi1.1 s)
      (sigVec_kPts_nonneg s).1 (sigVec_kPts_nonneg s).2 (div_nonneg (ha0_nn s) (hi1.1 s).le) ?_
    rw [mul_div_cancel₀ _ (hi1.1 s).ne']; exact ha0_dom s
  -- Shared Step 2 helper (zero copy-paste, fast compile!).
  have hstep2_gen : ∀ (L : (Fin 6 → ℝ) → ℝ) (L_coeff : Fin 6 → ℝ) (L_const : ℝ)
      (w0 : Fin 6 → ℝ) (hw0 : IsIntDistK w0) (g : Fin 6 → ℝ),
      (∀ w, L w = (∑ s, w s * L_coeff s) - L_const) →
      fInfoK B w0 - 1 / 10000 ≤ ∑ s, w0 s * g s →
      (∀ v, IsDistK v →
        (∃ a : Fin 6 → ℝ, (∀ s, 0 ≤ a s) ∧ (∑ s, a s = 1) ∧
          ∀ s, B.dom (v s * (sigVec (kPts s)).1, v s * (sigVec (kPts s)).2) (a s)) →
        ∑ s, v s * g s ≤ fInfoK B v) →
      max3K w0 = L w0 →
      (∀ v ∈ [wTau1, wTau2, wTau3, wTau4],
        (∀ s, 0 ≤ (w0 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
        max3K (fun s => (w0 s - (1 / 100) * v s) / (1 - 1 / 100)) =
          L (fun s => (w0 s - (1 / 100) * v s) / (1 - 1 / 100)) ∧
        max3K (fun s => (1 - 1 / 100) * w0 s + (1 / 100) * v s) =
          L (fun s => (1 - 1 / 100) * w0 s + (1 / 100) * v s)) →
      ∀ v ∈ [wTau1, wTau2, wTau3, wTau4], |∑ s, v s * g s - L v| ≤ 1 / 100 := by
    intro L L_coeff L_const w0 hw0 g hL_aff hlb hglob hmax0 hall v hv
    have hv_d : IsDistK v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨hwp_nn, hmax_p, hmax_m⟩ := hall v hv
    have hwp_d : IsDistK (fun s => (w0 s - (1 / 100) * v s) / (1 - 1 / 100)) :=
      ⟨hwp_nn,
       by simp [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hw0.2.1, hv_d.2.1]; norm_num,
       by simp [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, mul_assoc,
                ← Finset.mul_sum, hw0.2.2, hv_d.2.2]; norm_num⟩
    have hwm_d : IsDistK (fun s => (1 - 1 / 100) * w0 s + (1 / 100) * v s) :=
      ⟨fun s => by linarith [(hw0.1 s).le, hv_d.1 s],
       by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw0.2.1, hv_d.2.1],
       by simp [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hw0.2.2, hv_d.2.2]; norm_num⟩
    have hw0_d : IsDistK w0 := ⟨fun s => (hw0.1 s).le, hw0.2.1, hw0.2.2⟩
    have h0_nn : 0 ≤ L w0 - ∑ s, w0 s * g s := by
      rw [← hmax0, ← heq w0 hw0_d]; linarith [hglob w0 hw0_d (hfeas w0 hw0_d)]
    have h0_le : L w0 - ∑ s, w0 s * g s ≤ 1 / 10000 := by
      rw [← hmax0, ← heq w0 hw0_d]; linarith
    have hp : 0 ≤ L (fun s => (w0 s - (1 / 100) * v s) / (1 - 1 / 100)) -
        ∑ s, ((w0 s - (1 / 100) * v s) / (1 - 1 / 100)) * g s := by
      rw [← hmax_p, ← heq _ hwp_d]; linarith [hglob _ hwp_d (hfeas _ hwp_d)]
    have hm : 0 ≤ L (fun s => (1 - 1 / 100) * w0 s + (1 / 100) * v s) -
        ∑ s, ((1 - 1 / 100) * w0 s + (1 / 100) * v s) * g s := by
      rw [← hmax_m, ← heq _ hwm_d]; linarith [hglob _ hwm_d (hfeas _ hwm_d)]
    have hres := affine_small_of_int (L := L) (L_coeff := L_coeff) (L_const := L_const)
      (g := g) (w0 := w0) (v := v) (t := 1 / 100) (δ := 1 / 10000)
      (by norm_num) (by norm_num) hL_aff h0_nn h0_le hp hm
    rw [abs_sub_comm]; norm_num at hres ⊢; exact hres
  have hA1 : ∀ v ∈ [wTau1, wTau2, wTau3, wTau4], |∑ s, v s * g1 s - L1K v| ≤ 1 / 100 :=
    hstep2_gen L1K (fun s => H1 (kPts s)) (H1 (1 / 2)) wInt1 hi1 g1 (fun _ => rfl) h1_lb h1_glob
      wInt1_region.1 wInt1_region.2
  have hA2 : ∀ v ∈ [wTau1, wTau2, wTau3, wTau4], |∑ s, v s * g2 s - L2K v| ≤ 1 / 100 :=
    hstep2_gen L2K (fun s => H2 (kPts s)) (H2 (1 / 2)) wInt2 hi2 g2 (fun _ => rfl) h2_lb h2_glob
      wInt2_region.1 wInt2_region.2
  have hA3 : ∀ v ∈ [wTau1, wTau2, wTau3, wTau4], |∑ s, v s * g3 s - L3K v| ≤ 1 / 100 :=
    hstep2_gen L3K (fun s => H3 (kPts s)) (H3 (1 / 2)) wInt3 hi3 g3 (fun _ => rfl) h3_lb h3_glob
      wInt3_region.1 wInt3_region.2
  -- Step 3: pointwise concavity of `μ ↦ A μ s` gives `θ * g_i s + (1 - θ) * g_k s ≤ g_j s`!
  have hg_conc : ∀ (μa μb μj θ : ℝ) (ga gb gj : Fin 6 → ℝ),
      0 ≤ θ → θ ≤ 1 → μj = θ * μa + (1 - θ) * μb →
      (∀ s a, 0 ≤ a → B.dom (sigVec (kPts s)) a → ga s ≤ B.F (sigVec (kPts s)) a + μa * a - μa) →
      (∀ s a, 0 ≤ a → B.dom (sigVec (kPts s)) a → gb s ≤ B.F (sigVec (kPts s)) a + μb * a - μb) →
      (∀ s, gj s = sInf { z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
        z = B.F (sigVec (kPts s)) a + μj * a } - μj) →
      ∀ s, θ * ga s + (1 - θ) * gb s ≤ gj s := by
    intro μa μb μj θ ga gb gj hθ0 hθ1 hμj hga hgb hgj s
    rw [hgj s, hμj]
    obtain ⟨aS, haS_nn, haS_dom⟩ := hdom_s s
    have hne : ({ z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
        z = B.F (sigVec (kPts s)) a + (θ * μa + (1 - θ) * μb) * a }).Nonempty :=
      ⟨B.F (sigVec (kPts s)) aS + (θ * μa + (1 - θ) * μb) * aS, ⟨aS, haS_nn, haS_dom, rfl⟩⟩
    have hinf : θ * ga s + (1 - θ) * gb s + (θ * μa + (1 - θ) * μb) ≤
        sInf { z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
          z = B.F (sigVec (kPts s)) a + (θ * μa + (1 - θ) * μb) * a } :=
      le_csInf hne (by rintro z ⟨a, ha, hda, rfl⟩; linarith [
        mul_le_mul_of_nonneg_left (hga s a ha hda) hθ0,
        mul_le_mul_of_nonneg_left (hgb s a ha hda) (sub_nonneg.mpr hθ1)])
    linarith
  have hsum_conc : ∀ (μa μb μj θ : ℝ) (ga gb gj : Fin 6 → ℝ),
      0 ≤ θ → θ ≤ 1 → μj = θ * μa + (1 - θ) * μb →
      (∀ s a, 0 ≤ a → B.dom (sigVec (kPts s)) a → ga s ≤ B.F (sigVec (kPts s)) a + μa * a - μa) →
      (∀ s a, 0 ≤ a → B.dom (sigVec (kPts s)) a → gb s ≤ B.F (sigVec (kPts s)) a + μb * a - μb) →
      (∀ s, gj s = sInf { z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ B.dom (sigVec (kPts s)) a ∧
        z = B.F (sigVec (kPts s)) a + μj * a } - μj) →
      ∀ v : Fin 6 → ℝ, (∀ s, 0 ≤ v s) →
        θ * (∑ s, v s * ga s) + (1 - θ) * (∑ s, v s * gb s) ≤ ∑ s, v s * gj s := by
    intro μa μb μj θ ga gb gj hθ0 hθ1 hμj hga hgb hgj v hv
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun s _ => ?_)
    have h := mul_le_mul_of_nonneg_left (hg_conc μa μb μj θ ga gb gj hθ0 hθ1 hμj hga hgb hgj s) (hv s)
    linarith
  have htableK :
      (L1K wTau1 = 3 / 10 ∧ L2K wTau1 = 1 / 5 ∧ L3K wTau1 = 0) ∧
      (L1K wTau2 = 0 ∧ L2K wTau2 = 1 / 4 ∧ L3K wTau2 = 0) ∧
      (L1K wTau3 = 0 ∧ L2K wTau3 = 1 / 5 ∧ L3K wTau3 = 3 / 10) ∧
      (L1K wTau4 = 3 / 4 ∧ L2K wTau4 = 1 / 2 ∧ L3K wTau4 = 3 / 4) := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      (simp only [L1K, L2K, L3K, Fin.sum_univ_six, wTau1, wTau2, wTau3, wTau4, kPts, H1, H2, H3,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  obtain ⟨⟨t11, t12, t13⟩, ⟨t21, t22, t23⟩, ⟨t31, t32, t33⟩, ⟨t41, t42, t43⟩⟩ := htableK
  have hbetween : (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ1 = θ * μ2 + (1 - θ) * μ3) ∨
      (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ2 = θ * μ1 + (1 - θ) * μ3) ∨
      (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ μ3 = θ * μ1 + (1 - θ) * μ2) := by
    rcases le_total μ1 μ2 with h12 | h21
    · rcases le_total μ2 μ3 with h23 | h32
      · rcases eq_or_lt_of_le (h12.trans h23) with heq | hlt
        · right; left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
        · right; left; refine ⟨(μ3 - μ2) / (μ3 - μ1), div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ3 - μ1 ≠ 0)]; ring⟩
      · rcases le_total μ1 μ3 with h13 | h31
        · rcases eq_or_lt_of_le (h13.trans h32) with heq | hlt
          · right; right; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · right; right; refine ⟨(μ2 - μ3) / (μ2 - μ1), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ2 - μ1 ≠ 0)]; ring⟩
        · rcases eq_or_lt_of_le (h31.trans h12) with heq | hlt
          · left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · left; refine ⟨(μ1 - μ3) / (μ2 - μ3), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ2 - μ3 ≠ 0)]; ring⟩
    · rcases le_total μ1 μ3 with h13 | h31
      · rcases eq_or_lt_of_le (h21.trans h13) with heq | hlt
        · left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
        · left; refine ⟨(μ3 - μ1) / (μ3 - μ2), div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ3 - μ2 ≠ 0)]; ring⟩
      · rcases le_total μ2 μ3 with h23 | h32
        · rcases eq_or_lt_of_le (h23.trans h31) with heq | hlt
          · right; right; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · right; right; refine ⟨(μ3 - μ2) / (μ1 - μ2), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ1 - μ2 ≠ 0)]; ring⟩
        · rcases eq_or_lt_of_le (h32.trans h21) with heq | hlt
          · right; left; exact ⟨0, by norm_num, by norm_num, by linarith⟩
          · right; left; refine ⟨(μ2 - μ3) / (μ1 - μ3), div_nonneg (by linarith) (by linarith),
              (div_le_one (by linarith)).mpr (by linarith), by field_simp [(by linarith : μ1 - μ3 ≠ 0)]; ring⟩
  rcases hbetween with ⟨θ, hθ0, hθ1, hμ⟩ | ⟨θ, hθ0, hθ1, hμ⟩ | ⟨θ, hθ0, hθ1, hμ⟩
  · have hc2 := hsum_conc μ2 μ3 μ1 θ g2 g3 g1 hθ0 hθ1 hμ hg2_le hg3_le hg1_eq wTau2 ht2.1
    have hc3 := hsum_conc μ2 μ3 μ1 θ g2 g3 g1 hθ0 hθ1 hμ hg2_le hg3_le hg1_eq wTau3 ht3.1
    have h12 := (abs_le.mp (hA1 wTau2 (by simp))).2; have h22 := (abs_le.mp (hA2 wTau2 (by simp))).1; have h32 := (abs_le.mp (hA3 wTau2 (by simp))).1
    have h13 := (abs_le.mp (hA1 wTau3 (by simp))).2; have h23 := (abs_le.mp (hA2 wTau3 (by simp))).1; have h33 := (abs_le.mp (hA3 wTau3 (by simp))).1
    rw [t21] at h12; rw [t22] at h22; rw [t23] at h32; rw [t31] at h13; rw [t32] at h23; rw [t33] at h33
    have hb2 : θ * (1 / 4) ≤ 1 / 50 := by
      linarith [hc2, h12, mul_le_mul_of_nonneg_left h22 hθ0, mul_le_mul_of_nonneg_left h32 (sub_nonneg.mpr hθ1)]
    have hb3 : θ * (1 / 5) + (1 - θ) * (3 / 10) ≤ 1 / 50 := by
      linarith [hc3, h13, mul_le_mul_of_nonneg_left h23 hθ0, mul_le_mul_of_nonneg_left h33 (sub_nonneg.mpr hθ1)]
    linarith [hb2, hb3, hθ0, hθ1]
  · have hc4 := hsum_conc μ1 μ3 μ2 θ g1 g3 g2 hθ0 hθ1 hμ hg1_le hg3_le hg2_eq wTau4 ht4.1
    have h24 := (abs_le.mp (hA2 wTau4 (by simp))).2; have h14 := (abs_le.mp (hA1 wTau4 (by simp))).1; have h34 := (abs_le.mp (hA3 wTau4 (by simp))).1
    rw [t41] at h14; rw [t42] at h24; rw [t43] at h34
    linarith [hc4, h24, mul_le_mul_of_nonneg_left h14 hθ0, mul_le_mul_of_nonneg_left h34 (sub_nonneg.mpr hθ1)]
  · have hc2 := hsum_conc μ1 μ2 μ3 θ g1 g2 g3 hθ0 hθ1 hμ hg1_le hg2_le hg3_eq wTau2 ht2.1
    have hc1 := hsum_conc μ1 μ2 μ3 θ g1 g2 g3 hθ0 hθ1 hμ hg1_le hg2_le hg3_eq wTau1 ht1.1
    have h32 := (abs_le.mp (hA3 wTau2 (by simp))).2; have h12 := (abs_le.mp (hA1 wTau2 (by simp))).1; have h22 := (abs_le.mp (hA2 wTau2 (by simp))).1
    have h31 := (abs_le.mp (hA3 wTau1 (by simp))).2; have h11 := (abs_le.mp (hA1 wTau1 (by simp))).1; have h21 := (abs_le.mp (hA2 wTau1 (by simp))).1
    rw [t21] at h12; rw [t22] at h22; rw [t23] at h32; rw [t11] at h11; rw [t12] at h21; rw [t13] at h31
    have hb2 : (1 - θ) * (1 / 4) ≤ 1 / 50 := by
      linarith [hc2, h32, mul_le_mul_of_nonneg_left h12 hθ0, mul_le_mul_of_nonneg_left h22 (sub_nonneg.mpr hθ1)]
    have hb1 : θ * (3 / 10) + (1 - θ) * (1 / 5) ≤ 1 / 50 := by
      linarith [hc1, h31, mul_le_mul_of_nonneg_left h11 hθ0, mul_le_mul_of_nonneg_left h21 (sub_nonneg.mpr hθ1)]
    linarith [hb2, hb1, hθ0, hθ1]

/-- **Concrete non-vacuous finite instance of `BDPPerspective`:**
    The Total Variation / MLR generator `F((x₀, x₁), a) = |x₀ - x₁| / 2` satisfies all
    fields of `BDPPerspective` simultaneously (finite everywhere: `dom = True`). -/
def mlrPerspective : BDPPerspective where
  F x _ := |x.1 - x.2| / 2
  dom _ _ := True
  nonneg _ _ _ _ _ _ := by positivity
  dom_norm := trivial
  norm := by norm_num
  dom_homog _ _ _ _ _ _ _ _ := trivial
  dom_homog_inv _ _ _ _ _ _ _ _ := trivial
  homog t x _ ht _ _ _ _ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]; ring
  dom_convex _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  convex x y _ _ t _ _ _ _ _ _ ht0 ht1 _ _ := by
    have heq : (t * x.1 + (1 - t) * y.1) - (t * x.2 + (1 - t) * y.2) =
        t * (x.1 - x.2) + (1 - t) * (y.1 - y.2) := by ring
    rw [heq]
    have htri := abs_add_le (t * (x.1 - x.2)) ((1 - t) * (y.1 - y.2))
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)] at htri
    linarith
  lsc_a x _ _ _ _ _ y hy := ⟨1, by norm_num, fun _ _ _ _ => hy⟩
  lsc_inf _ _ _ _ _ h := absurd trivial h

/-- Applying `max3_not_f_info` to `mlrPerspective`. -/
example : ¬ (∀ w : Fin 6 → ℝ, IsDistK w → fInfoK mlrPerspective w = max3K w) :=
  max3_not_f_info mlrPerspective (fun w hw => ⟨w, hw.1, hw.2.1, fun _ => trivial⟩)

/-- **Concrete non-vacuous extended-real (`[0, +∞]`) instance of `BDPPerspective`:**
    The chi-squared `f`-information generator `f(x₀, x₁) = (x₀ - 1)² + (x₁ - 1)²`, whose
    perspective is `F((x₀, x₁), a) = ((x₀ - a)² + (x₁ - a)²) / a` for `a > 0`, `0` at `(0, 0, 0)`,
    and **`+∞` at `a = 0` for every `x ≠ (0, 0)`** (`dom x a ↔ 0 < a ∨ (x.1 = 0 ∧ x.2 = 0)`).
    This confirms our extended-real `BDPPerspective` covers generators that take value `+∞`! -/
def chi2Perspective : BDPPerspective where
  F x a := if a = 0 then 0 else ((x.1 - a) ^ 2 + (x.2 - a) ^ 2) / a
  dom x a := 0 < a ∨ (x.1 = 0 ∧ x.2 = 0)
  nonneg x a _ _ ha _ := by
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (by positivity) ha
  dom_norm := Or.inl (by norm_num)
  norm := by norm_num
  dom_homog t x a ht _ _ _ hdom := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · right; simp
    · rcases hdom with ha_pos | ⟨hx1, hx2⟩
      · left; exact mul_pos ht_pos ha_pos
      · right; simp [hx1, hx2]
  dom_homog_inv t x a ht_pos _ _ _ hdom := by
    rcases hdom with hta | ⟨hx1, hx2⟩
    · left; exact (mul_pos_iff_of_pos_left ht_pos).mp hta
    · right; exact ⟨(mul_eq_zero.mp hx1).resolve_left ht_pos.ne',
                    (mul_eq_zero.mp hx2).resolve_left ht_pos.ne'⟩
  homog t x a ht _ _ _ _ := by
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases ha0 : a = 0
      · subst ha0; simp
      · have hta : t * a ≠ 0 := mul_ne_zero ht0 ha0
        simp only [hta, ha0, ↓reduceIte]
        field_simp [ht0, ha0]
  dom_convex x y a b t _ _ _ _ ha hb ht0 ht1 hdx hdy := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using hdy
    · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
      · simpa using hdx
      · rcases hdx with ha_pos | ⟨hx1, hx2⟩
        · left; nlinarith
        · rcases hdy with hb_pos | ⟨hy1, hy2⟩
          · left; nlinarith
          · right; simp [hx1, hx2, hy1, hy2]
  convex x y a b t _ _ _ _ ha hb ht0 ht1 hdx hdy := by
    have hpos_den : ∀ (ha_pos : 0 < a) (hb_pos : 0 < b), 0 < t * a + (1 - t) * b := by
      intro ha_pos hb_pos
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · have h1 : 0 < t * a := mul_pos ht_pos ha_pos
        have h2 : 0 ≤ (1 - t) * b := mul_nonneg (sub_nonneg.mpr ht1) hb_pos.le
        linarith
    have quad_conv : ∀ (ha_pos : 0 < a) (hb_pos : 0 < b) (u v : ℝ),
        (t * u + (1 - t) * v) ^ 2 / (t * a + (1 - t) * b) ≤
        t * (u ^ 2 / a) + (1 - t) * (v ^ 2 / b) := by
      intro ha_pos hb_pos u v
      have hden : 0 < t * a + (1 - t) * b := hpos_den ha_pos hb_pos
      rw [div_le_iff₀ hden]
      have hkey : 0 ≤ t * (1 - t) * (b * u - a * v) ^ 2 :=
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
      field_simp [ha_pos.ne', hb_pos.ne']
      linarith
    have pos_case : ∀ (ha_pos : 0 < a) (hb_pos : 0 < b),
        (if t * a + (1 - t) * b = 0 then 0
         else ((t * x.1 + (1 - t) * y.1 - (t * a + (1 - t) * b)) ^ 2 +
               (t * x.2 + (1 - t) * y.2 - (t * a + (1 - t) * b)) ^ 2) / (t * a + (1 - t) * b)) ≤
        t * (if a = 0 then 0 else ((x.1 - a) ^ 2 + (x.2 - a) ^ 2) / a) +
        (1 - t) * (if b = 0 then 0 else ((y.1 - b) ^ 2 + (y.2 - b) ^ 2) / b) := by
      intro ha_pos hb_pos
      have hden : 0 < t * a + (1 - t) * b := hpos_den ha_pos hb_pos
      have h1 := quad_conv ha_pos hb_pos (x.1 - a) (y.1 - b)
      have h2 := quad_conv ha_pos hb_pos (x.2 - a) (y.2 - b)
      simp only [ha_pos.ne', hb_pos.ne', hden.ne', ↓reduceIte]
      have e1 : t * x.1 + (1 - t) * y.1 - (t * a + (1 - t) * b) = t * (x.1 - a) + (1 - t) * (y.1 - b) := by ring
      have e2 : t * x.2 + (1 - t) * y.2 - (t * a + (1 - t) * b) = t * (x.2 - a) + (1 - t) * (y.2 - b) := by ring
      rw [e1, e2, add_div, add_div, add_div]; linarith
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have ha0' : a = 0 := ha0.symm; subst ha0'
      have hx0 : x.1 = 0 ∧ x.2 = 0 := hdx.resolve_left (lt_irrefl 0)
      rcases eq_or_lt_of_le hb with hb0 | hb_pos
      · have hb0' : b = 0 := hb0.symm; subst hb0'
        have hy0 : y.1 = 0 ∧ y.2 = 0 := hdy.resolve_left (lt_irrefl 0)
        simp
      · simp only [hx0.1, hx0.2, mul_zero, zero_add, ↓reduceIte]
        by_cases h1t : 1 - t = 0
        · simp [h1t]
        · have htb : (1 - t) * b ≠ 0 := mul_ne_zero h1t hb_pos.ne'
          simp only [htb, ↓reduceIte, hb_pos.ne']
          field_simp [h1t, hb_pos.ne']; linarith
    · rcases eq_or_lt_of_le hb with hb0 | hb_pos
      · have hb0' : b = 0 := hb0.symm; subst hb0'
        have hy0 : y.1 = 0 ∧ y.2 = 0 := hdy.resolve_left (lt_irrefl 0)
        simp only [hy0.1, hy0.2, mul_zero, add_zero, ↓reduceIte]
        by_cases ht0' : t = 0
        · simp [ht0']
        · have hta : t * a ≠ 0 := mul_ne_zero ht0' ha_pos.ne'
          simp only [hta, ↓reduceIte, ha_pos.ne']
          field_simp [ht0', ha_pos.ne']; linarith
      · exact pos_case ha_pos hb_pos
  lsc_a x _ _ a ha hdom y hy := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases hdom with h0 | ⟨hx1, hx2⟩
      · exact absurd h0 (lt_irrefl 0)
      · refine ⟨1, by norm_num, fun a' ha' _ _ => ?_⟩
        simp only [hx1, hx2, ↓reduceIte] at hy ⊢
        split_ifs with ha'0
        · exact hy
        · have : 0 ≤ ((0 - a') ^ 2 + (0 - a') ^ 2) / a' := div_nonneg (by positivity) ha'
          linarith
    · have hcont : ContinuousAt (fun a' : ℝ => ((x.1 - a') ^ 2 + (x.2 - a') ^ 2) / a') a := by
        fun_prop (disch := positivity)
      have hev : ∀ᶠ a' in nhds a, y < ((x.1 - a') ^ 2 + (x.2 - a') ^ 2) / a' :=
        hcont.tendsto.eventually (Ioi_mem_nhds (by simpa [ha_pos.ne'] using hy))
      obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨min ε a, lt_min hε_pos ha_pos, fun a' _ hlt _ => ?_⟩
      have ha'_pos : 0 < a' := by
        have := (abs_lt.mp (lt_of_lt_of_le hlt (min_le_right ε a))).1; linarith
      have hd : dist a' a < ε := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hlt (min_le_left ε a)
      simpa [ha'_pos.ne'] using hε hd
  lsc_inf x hx1 hx2 a ha hnd M := by
    have ha0 : a = 0 := by
      by_contra hne; exact hnd (Or.inl (lt_of_le_of_ne ha (Ne.symm hne)))
    subst ha0
    let M' : ℝ := max M 1
    let c : ℝ := max x.1 x.2
    have hc_pos : 0 < c := by
      rcases lt_or_eq_of_le hx1 with h1 | h1
      · exact lt_of_lt_of_le h1 (le_max_left _ _)
      · have h2 : 0 < x.2 := by by_contra hle; exact hnd (Or.inr ⟨h1.symm, le_antisymm (not_lt.mp hle) hx2⟩)
        exact lt_of_lt_of_le h2 (le_max_right _ _)
    refine ⟨min (c / 2) ((c / 2) ^ 2 / (M' + 1)), by positivity, fun a' ha' hlt hda' => ?_⟩
    rcases hda' with ha'_pos | ⟨h01, h02⟩
    · have ha'_lt1 : a' < c / 2 := by
        have := (abs_lt.mp (lt_of_lt_of_le hlt (min_le_left _ _))).2; linarith
      have ha'_lt2 : a' < (c / 2) ^ 2 / (M' + 1) := by
        have := (abs_lt.mp (lt_of_lt_of_le hlt (min_le_right _ _))).2; linarith
      have hsq_lb : (c / 2) ^ 2 ≤ (x.1 - a') ^ 2 + (x.2 - a') ^ 2 := by
        rcases max_choice x.1 x.2 with hc1 | hc2
        · have : c / 2 ≤ x.1 - a' := by linarith
          nlinarith [sq_nonneg (x.2 - a')]
        · have : c / 2 ≤ x.2 - a' := by linarith
          nlinarith [sq_nonneg (x.1 - a')]
      have hM'_pos : 0 < M' + 1 := by linarith [le_max_right M 1]
      have hbig : M' + 1 < (c / 2) ^ 2 / a' := by
        rw [lt_div_iff₀ ha'_pos]
        have := mul_lt_mul_of_pos_right ha'_lt2 hM'_pos
        rw [div_mul_cancel₀ _ hM'_pos.ne'] at this
        linarith
      have hle_f : (c / 2) ^ 2 / a' ≤ ((x.1 - a') ^ 2 + (x.2 - a') ^ 2) / a' :=
        div_le_div_of_nonneg_right hsq_lb ha'_pos.le
      simp only [ha'_pos.ne', ↓reduceIte]
      linarith [le_max_left M 1]
    · exact absurd ⟨h01, h02⟩ (fun h => hnd (Or.inr h))

/-- Applying `max3_not_f_info` to the extended-real (`[0, +∞]`) `chi2Perspective`:
    `max3K` is not equal to `fInfoK chi2Perspective` on `N`. -/
example : ¬ (∀ w : Fin 6 → ℝ, IsDistK w → fInfoK chi2Perspective w = max3K w) :=
  max3_not_f_info chi2Perspective (fun w hw => ⟨w, hw.1, hw.2.1, fun s => by
    by_cases h0 : w s = 0
    · right; simp [h0]
    · left; exact lt_of_le_of_ne (hw.1 s) (Ne.symm h0)⟩)

end
end BDPContinuousSep

#print axioms BDPContinuousSep.H_continuous
#print axioms BDPContinuousSep.max3_nonneg
#print axioms BDPContinuousSep.max3_normalized
#print axioms BDPContinuousSep.max3_monotone
#print axioms BDPContinuousSep.max3_subadditive
#print axioms BDPContinuousSep.table_valid
#print axioms BDPContinuousSep.table_values
#print axioms BDPContinuousSep.table_excludes_concave_combo
#print axioms BDPContinuousSep.step1_fenchel_minorant
#print axioms BDPContinuousSep.affine_small_of_int
#print axioms BDPContinuousSep.max3_not_f_info
#print axioms BDPContinuousSep.mlrPerspective
#print axioms BDPContinuousSep.chi2Perspective
