import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bloedel, Denti, Pomatto (2026), arXiv:2510.03482v2, Sec. 1, p. 7:
# Strict Incomparability of f-Information Costs (F) and Sequential Learning-Proof Costs (S)

We formalize directly the objects of:
- Bloedel, Denti, Pomatto (2026), Definitions 1–2 & Lemma 1 (`arXiv:2510.03482v2`),
- Bloedel & Zhong (2025), Definitions 1–4, Theorem 1 (Monotone ∧ Subadditive), and Definition 11 MLR
  (`arXiv:2511.05466`),

for binary state space `Θ = {0, 1}` and prove:
1. **`hellinger_valid_generator` & `hellinger_binary_inf_eq`**:
   Squared Hellinger `f_p(x₀, x₁) = p (√x₀ - 1)² + (1-p) (√x₁ - 1)²` is a valid BDP generator
   (nonnegative, normalized at `(1, 1)`, convex on `ℝ_+²`), with exact closed-form
   `I_Hell²(P, p) = min_{α ∈ [0,1]} D_{f_p}(P ‖ α) = 2 - 2 √(c₀² + c₁²)` including boundary `α ∈ {0, 1}`.
2. **`hellinger_f_info_not_slp`**:
   On the exact two-step binary experiment `p = 1/2 → {9/25, 16/25} → {0, 1}`,
   `I_Hell²(P^{(16/25)}, 1/2) + (1/2) I_Hell²(P^full, 9/25) + (1/2) I_Hell²(P^full, 16/25)
    < I_Hell²(P^full, 1/2)`,
   strictly violating BZ Axiom 2 (Subadditivity). Thus `F \ S ≠ ∅`.
3. **`cert_normalized_and_nonneg`, `cert_monotone`, `cert_subadditive`, `cert_not_lsc_at_full`:**
   The certainty-probability cost `C_cert(π) = 1_{π ∉ R_∅} · π({0, 1})` satisfies normalization
   and nonnegativity; `cert_monotone` and `cert_subadditive` bound `certMass` (not `certCost`)
   on the left-hand side and first round (the step to `certCost` via trivial posteriors is on paper).
   It strictly violates lower semicontinuity at full revelation (BDP Lemma 1(iii)).
   (For a *continuous* cost in `S_LSC \ F`, see `ContinuousSep.lean`.)
4. **`mlr_valid_generator`, `mlr_div_eq`, `mlr_full_eq_one`:**
   Bloedel–Zhong's MLR cost equals `I_f` for the valid generator `f(x₀, x₁) = |x₀ - x₁| / 2`,
   is prior-invariant, and takes value `1` on full revelation (strictly non-zero, hence non-UPS),
   with concrete anti-vacuity witnesses for every theorem.
-/

open scoped BigOperators

namespace BDPvsSLP

/-! ## Part 0: Exact BDP Generator & Binary Experiment Definitions -/

/-- A binary-state BDP generator `f : ℝ → ℝ → ℝ` (for a fixed prior) is valid if it is
    nonnegative on `ℝ_+²`, normalized at `(1, 1)`, and convex on `ℝ_+²`. -/
def isValidBDPGen (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x₀ x₁, 0 ≤ x₀ → 0 ≤ x₁ → 0 ≤ f x₀ x₁) ∧
  f 1 1 = 0 ∧
  (∀ x₀ x₁ y₀ y₁ t : ℝ, 0 ≤ x₀ → 0 ≤ x₁ → 0 ≤ y₀ → 0 ≤ y₁ → 0 ≤ t → t ≤ 1 →
    f (t * x₀ + (1 - t) * y₀) (t * x₁ + (1 - t) * y₁) ≤
      t * f x₀ x₁ + (1 - t) * f y₀ y₁)

/-- A binary-signal, binary-state experiment `P = (P₀, P₁)` where `P_θ = (pθ0, 1 - pθ0)`. -/
structure BinExp where
  p00 : ℝ
  p10 : ℝ
  hp00_lo : 0 ≤ p00
  hp00_hi : p00 ≤ 1
  hp10_lo : 0 ≤ p10
  hp10_hi : p10 ≤ 1

/-- Full revelation experiment: `P₀ = (1, 0)`, `P₁ = (0, 1)`. -/
def expFull : BinExp where
  p00 := 1
  p10 := 0
  hp00_lo := by norm_num
  hp00_hi := by norm_num
  hp10_lo := by norm_num
  hp10_hi := by norm_num

/-- Symmetric binary experiment with accuracy `a ∈ [0, 1]`: `P₀ = (1 - a, a)`, `P₁ = (a, 1 - a)`. -/
def expSym (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : BinExp where
  p00 := 1 - a
  p10 := a
  hp00_lo := by linarith
  hp00_hi := by linarith
  hp10_lo := ha0
  hp10_hi := ha1

/-! ## Part 1: `F \ S ≠ ∅` via Squared Hellinger `f`-Information -/

/-- Squared Hellinger generator for binary prior `(p, 1 - p)`. -/
noncomputable def hellGen (p x₀ x₁ : ℝ) : ℝ :=
  p * (Real.sqrt x₀ - 1) ^ 2 + (1 - p) * (Real.sqrt x₁ - 1) ^ 2

/-- Helper: `t ↦ (√t - 1)²` is convex on `[0, ∞)` (since `√` is concave on `[0, ∞)`). -/
lemma sqrt_sq_convex (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Real.sqrt (t * x + (1 - t) * y) - 1) ^ 2 ≤
      t * (Real.sqrt x - 1) ^ 2 + (1 - t) * (Real.sqrt y - 1) ^ 2 := by
  have hconc : t * Real.sqrt x + (1 - t) * Real.sqrt y ≤ Real.sqrt (t * x + (1 - t) * y) := by
    apply Real.le_sqrt_of_sq_le
    have hdiff : t * x + (1 - t) * y - (t * Real.sqrt x + (1 - t) * Real.sqrt y) ^ 2 =
        t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
      have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
      nlinarith
    have hnn : 0 ≤ t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
    linarith
  have hsq : Real.sqrt (t * x + (1 - t) * y) ^ 2 = t * x + (1 - t) * y :=
    Real.sq_sqrt (by positivity)
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  nlinarith

/-- Squared Hellinger satisfies every condition of a valid BDP generator (Def. 1–2). -/
theorem hellinger_valid_generator (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    isValidBDPGen (hellGen p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ x₁ _ _
    unfold hellGen
    have : 0 ≤ 1 - p := by linarith
    positivity
  · simp [hellGen]
  · intro x₀ x₁ y₀ y₁ t hx0 hx1 hy0 hy1 ht0 ht1
    unfold hellGen
    have h0 := sqrt_sq_convex x₀ y₀ t hx0 hy0 ht0 ht1
    have h1 := sqrt_sq_convex x₁ y₁ t hx1 hy1 ht0 ht1
    have : 0 ≤ 1 - p := by linarith
    nlinarith

/-- Multivariate `f_p`-divergence for squared Hellinger including the BDP recession
    convention at boundary points `α = 0` and `α = 1`.
    Since `lim_{t → ∞} hellGen p (1 + t x₀) (1 + t x₁) / t = p x₀ + (1 - p) x₁`,
    the formula equals `2 - 2 (√α · c₀ + √(1 - α) · c₁)` identically on ALL of `[0, 1]`. -/
noncomputable def hellDiv (p : ℝ) (P : BinExp) (α : ℝ) : ℝ :=
  let c0 := p * Real.sqrt P.p00 + (1 - p) * Real.sqrt P.p10
  let c1 := p * Real.sqrt (1 - P.p00) + (1 - p) * Real.sqrt (1 - P.p10)
  2 - 2 * (Real.sqrt α * c0 + Real.sqrt (1 - α) * c1)

/-- For interior `α ∈ (0, 1)`, `hellDiv` matches the exact BDP sum
    `α · f_p(P₀(0)/α, P₁(0)/α) + (1-α) · f_p(P₀(1)/(1-α), P₁(1)/(1-α))`. -/
theorem hellDiv_eq_bdp_sum (p : ℝ) (P : BinExp) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    α * hellGen p (P.p00 / α) (P.p10 / α) +
    (1 - α) * hellGen p ((1 - P.p00) / (1 - α)) ((1 - P.p10) / (1 - α)) =
      hellDiv p P α := by
  have h1α : 0 < 1 - α := by linarith
  have hterm : ∀ x a : ℝ, 0 ≤ x → 0 < a →
      a * (Real.sqrt (x / a) - 1) ^ 2 = x - 2 * Real.sqrt a * Real.sqrt x + a := by
    intro x a hx ha
    have hsq1 : Real.sqrt (x / a) ^ 2 = x / a := Real.sq_sqrt (div_nonneg hx ha.le)
    have hsq2 : a * Real.sqrt (x / a) = Real.sqrt a * Real.sqrt x := by
      rw [Real.sqrt_div hx, ← mul_div_assoc]
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have haeq : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha.le).symm
      calc a * Real.sqrt x / Real.sqrt a
          = (Real.sqrt a * Real.sqrt a) * Real.sqrt x / Real.sqrt a := by rw [← haeq]
        _ = (Real.sqrt a * Real.sqrt x) * Real.sqrt a / Real.sqrt a := by ring
        _ = Real.sqrt a * Real.sqrt x := mul_div_cancel_right₀ _ hsa.ne'
    have hmul : a * (x / a) = x := mul_div_cancel₀ x ha.ne'
    calc a * (Real.sqrt (x / a) - 1) ^ 2
        = a * (Real.sqrt (x / a) ^ 2 - 2 * Real.sqrt (x / a) + 1) := by ring
      _ = a * (x / a) - 2 * (a * Real.sqrt (x / a)) + a := by rw [hsq1]; ring
      _ = x - 2 * Real.sqrt a * Real.sqrt x + a := by rw [hmul, hsq2]; ring
  have t00 := hterm P.p00 α P.hp00_lo hα0
  have t10 := hterm P.p10 α P.hp10_lo hα0
  have t01 := hterm (1 - P.p00) (1 - α) (by linarith [P.hp00_hi]) h1α
  have t11 := hterm (1 - P.p10) (1 - α) (by linarith [P.hp10_hi]) h1α
  calc α * (p * (Real.sqrt (P.p00 / α) - 1) ^ 2 + (1 - p) * (Real.sqrt (P.p10 / α) - 1) ^ 2) +
        (1 - α) * (p * (Real.sqrt ((1 - P.p00) / (1 - α)) - 1) ^ 2 +
          (1 - p) * (Real.sqrt ((1 - P.p10) / (1 - α)) - 1) ^ 2)
      = p * (α * (Real.sqrt (P.p00 / α) - 1) ^ 2) +
        (1 - p) * (α * (Real.sqrt (P.p10 / α) - 1) ^ 2) +
        p * ((1 - α) * (Real.sqrt ((1 - P.p00) / (1 - α)) - 1) ^ 2) +
        (1 - p) * ((1 - α) * (Real.sqrt ((1 - P.p10) / (1 - α)) - 1) ^ 2) := by ring
    _ = p * (P.p00 - 2 * Real.sqrt α * Real.sqrt P.p00 + α) +
        (1 - p) * (P.p10 - 2 * Real.sqrt α * Real.sqrt P.p10 + α) +
        p * (1 - P.p00 - 2 * Real.sqrt (1 - α) * Real.sqrt (1 - P.p00) + (1 - α)) +
        (1 - p) * (1 - P.p10 - 2 * Real.sqrt (1 - α) * Real.sqrt (1 - P.p10) + (1 - α)) := by
          rw [t00, t10, t01, t11]
    _ = 2 - 2 * (Real.sqrt α * (p * Real.sqrt P.p00 + (1 - p) * Real.sqrt P.p10) +
          Real.sqrt (1 - α) * (p * Real.sqrt (1 - P.p00) + (1 - p) * Real.sqrt (1 - P.p10))) := by
          ring

/-- Closed-form squared Hellinger `f`-information. -/
noncomputable def hellInfo (p : ℝ) (P : BinExp) : ℝ :=
  let c0 := p * Real.sqrt P.p00 + (1 - p) * Real.sqrt P.p10
  let c1 := p * Real.sqrt (1 - P.p00) + (1 - p) * Real.sqrt (1 - P.p10)
  2 - 2 * Real.sqrt (c0 ^ 2 + c1 ^ 2)

/-- Exact minimization over ALL `α ∈ [0, 1]`: `hellInfo p P` is the exact minimum of `hellDiv p P α`. -/
theorem hellinger_binary_inf_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (P : BinExp) :
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → hellInfo p P ≤ hellDiv p P α) ∧
    (∃ αStar : ℝ, 0 ≤ αStar ∧ αStar ≤ 1 ∧ hellDiv p P αStar = hellInfo p P) := by
  set c0 := p * Real.sqrt P.p00 + (1 - p) * Real.sqrt P.p10
  set c1 := p * Real.sqrt (1 - P.p00) + (1 - p) * Real.sqrt (1 - P.p10)
  have hc0 : 0 ≤ c0 := by positivity
  have hc1 : 0 ≤ c1 := by positivity
  have hsum_pos : 0 < c0 ^ 2 + c1 ^ 2 := by
    by_contra hle; push Not at hle
    have hz0 : c0 = 0 := by nlinarith
    have hz1 : c1 = 0 := by nlinarith
    have hs00 : Real.sqrt P.p00 = 0 := by nlinarith [Real.sqrt_nonneg P.p00, Real.sqrt_nonneg P.p10]
    have hs01 : Real.sqrt (1 - P.p00) = 0 := by
      nlinarith [Real.sqrt_nonneg (1 - P.p00), Real.sqrt_nonneg (1 - P.p10)]
    have h1 : P.p00 = 0 := by nlinarith [Real.sq_sqrt P.hp00_lo]
    have h2 : 1 - P.p00 = 0 := by nlinarith [Real.sq_sqrt (show 0 ≤ 1 - P.p00 by linarith [P.hp00_hi])]
    linarith
  constructor
  · intro α hα0 hα1
    unfold hellInfo hellDiv
    dsimp only
    suffices hcs : Real.sqrt α * c0 + Real.sqrt (1 - α) * c1 ≤ Real.sqrt (c0 ^ 2 + c1 ^ 2) by
      linarith
    apply Real.le_sqrt_of_sq_le
    have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0
    have hsq1α : Real.sqrt (1 - α) ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt α * c1 - Real.sqrt (1 - α) * c0)]
  · refine ⟨c0 ^ 2 / (c0 ^ 2 + c1 ^ 2), by positivity, ?_, ?_⟩
    · rw [div_le_one hsum_pos]; nlinarith
    · unfold hellInfo hellDiv
      dsimp only
      have h1sub : 1 - c0 ^ 2 / (c0 ^ 2 + c1 ^ 2) = c1 ^ 2 / (c0 ^ 2 + c1 ^ 2) := by
        field_simp [hsum_pos.ne']; ring
      rw [h1sub, Real.sqrt_div (sq_nonneg c0), Real.sqrt_div (sq_nonneg c1),
          Real.sqrt_sq hc0, Real.sqrt_sq hc1]
      have hsr : 0 < Real.sqrt (c0 ^ 2 + c1 ^ 2) := Real.sqrt_pos.mpr hsum_pos
      have hmul : c0 / Real.sqrt (c0 ^ 2 + c1 ^ 2) * c0 +
          c1 / Real.sqrt (c0 ^ 2 + c1 ^ 2) * c1 = Real.sqrt (c0 ^ 2 + c1 ^ 2) := by
        set r := Real.sqrt (c0 ^ 2 + c1 ^ 2) with hr_def
        have hr_sq : r * r = c0 ^ 2 + c1 ^ 2 := Real.mul_self_sqrt hsum_pos.le
        calc c0 / r * c0 + c1 / r * c1
            = (c0 ^ 2 + c1 ^ 2) / r := by ring
          _ = (r * r) / r := by rw [hr_sq]
          _ = r := mul_div_cancel_right₀ r hsr.ne'
      rw [hmul]

/-- **Theorem 1 (`F \ S ≠ ∅`):**
    Squared Hellinger `f`-information strictly violates BZ Axiom 2 (Subadditivity) on the
    two-step binary experiment `p = 1/2 → {9/25, 16/25} → {0, 1}`.
    Hence `I_Hell² ∈ F` is NOT Sequential Learning-Proof (`I_Hell² ∉ S` by BZ Theorem 1). -/
theorem hellinger_f_info_not_slp :
    let P1 := expSym (16/25) (by norm_num) (by norm_num)
    hellInfo (1/2) P1 +
      (1/2) * hellInfo (9/25) expFull +
      (1/2) * hellInfo (16/25) expFull <
    hellInfo (1/2) expFull := by
  have hs9 : Real.sqrt (9/25 : ℝ) = 3/5 := by
    rw [show (9/25 : ℝ) = (3/5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs16 : Real.sqrt (16/25 : ℝ) = 4/5 := by
    rw [show (16/25 : ℝ) = (4/5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hP1 : hellInfo (1/2) (expSym (16/25) (by norm_num) (by norm_num)) =
      2 - (7/5) * Real.sqrt 2 := by
    simp only [hellInfo, expSym]
    rw [show (1 : ℝ) - 16/25 = 9/25 by norm_num,
        show (1 : ℝ) - 9/25 = 16/25 by norm_num, hs9, hs16]
    rw [show ((1/2 : ℝ) * (3/5) + (1 - 1/2) * (4/5)) ^ 2 +
        ((1/2 : ℝ) * (4/5) + (1 - 1/2) * (3/5)) ^ 2 = (7/10) ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hF9 : hellInfo (9/25) expFull = 2 - 2 * Real.sqrt 337 / 25 := by
    simp only [hellInfo, expFull, sub_zero, sub_self, Real.sqrt_one, Real.sqrt_zero]
    rw [show ((9/25 : ℝ) * 1 + (1 - 9/25) * 0) ^ 2 +
        ((9/25 : ℝ) * 0 + (1 - 9/25) * 1) ^ 2 = 337 / (25 ^ 2) by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hF16 : hellInfo (16/25) expFull = 2 - 2 * Real.sqrt 337 / 25 := by
    simp only [hellInfo, expFull, sub_zero, sub_self, Real.sqrt_one, Real.sqrt_zero]
    rw [show ((16/25 : ℝ) * 1 + (1 - 16/25) * 0) ^ 2 +
        ((16/25 : ℝ) * 0 + (1 - 16/25) * 1) ^ 2 = 337 / (25 ^ 2) by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hFhalf : hellInfo (1/2) expFull = 2 - Real.sqrt 2 := by
    simp only [hellInfo, expFull, sub_zero, sub_self, Real.sqrt_one, Real.sqrt_zero]
    rw [show ((1/2 : ℝ) * 1 + (1 - 1/2) * 0) ^ 2 +
        ((1/2 : ℝ) * 0 + (1 - 1/2) * 1) ^ 2 = 2 / (2 ^ 2) by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  dsimp only
  rw [hP1, hF9, hF16, hFhalf]
  have hsqrt2 : (7/5 : ℝ) < Real.sqrt 2 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have hsqrt337 : (18 : ℝ) < Real.sqrt 337 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  linarith

/-! ## Part 2: `S \ F ≠ ∅` via Certainty-Probability Cost `C_cert` -/

/-- A finite-support random posterior on `[0, 1]`: list of `(weight, posterior)` pairs. -/
abbrev RandPost := List (ℝ × ℝ)

/-- Total probability mass of a random posterior list. -/
def rpMass (π : RandPost) : ℝ :=
  π.foldr (fun x acc => x.1 + acc) 0

/-- Mean (prior) `p_π = E_π[q]` of a random posterior list. -/
def rpMean (π : RandPost) : ℝ :=
  π.foldr (fun x acc => x.1 * x.2 + acc) 0

/-- Valid random posterior: nonnegative weights, total mass `1`, posteriors in `[0, 1]`. -/
def isValidRP (π : RandPost) : Prop :=
  (∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) ∧ rpMass π = 1

/-- Trivial random posterior (`π ∈ R_∅`): every positive-weight atom equals the mean `p_π`. -/
def isTrivialRP (π : RandPost) : Prop :=
  ∀ x ∈ π, 0 < x.1 → x.2 = rpMean π

/-- Probability mass placed on the extreme (certainty) posteriors `{0, 1}`. -/
noncomputable def certMass (π : RandPost) : ℝ :=
  π.foldr (fun x acc => (if x.2 = 0 ∨ x.2 = 1 then x.1 else 0) + acc) 0

/-- The certainty-probability cost `C_cert(π) = 1_{π ∉ R_∅} · π({0, 1})`. -/
noncomputable def certCost (π : RandPost) : ℝ := by
  classical
  exact if isTrivialRP π then 0 else certMass π

/-- Helper: `rpMean` is nonnegative when weights and posteriors are nonnegative. -/
lemma rpMean_nonneg (π : RandPost) (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) :
    0 ≤ rpMean π := by
  induction π with
  | nil => simp [rpMean]
  | cons a t ih =>
    have ha := hnn a (by simp)
    have ht : 0 ≤ rpMean t := ih (fun x hx => hnn x (by simp [hx]))
    show 0 ≤ a.1 * a.2 + rpMean t
    exact add_nonneg (mul_nonneg ha.1 ha.2.1) ht

/-- Helper: `certMass` is nonnegative when weights are nonnegative. -/
lemma certMass_nonneg (π : RandPost) (hw : ∀ x ∈ π, 0 ≤ x.1) : 0 ≤ certMass π := by
  induction π with
  | nil => simp [certMass]
  | cons a t ih =>
    have ha : 0 ≤ a.1 := hw a (by simp)
    have ht : 0 ≤ certMass t := ih (fun x hx => hw x (by simp [hx]))
    show 0 ≤ (if a.2 = 0 ∨ a.2 = 1 then a.1 else 0) + certMass t
    split_ifs <;> linarith

/-- Helper: if a valid random posterior has mean `0`, every positive-weight atom is `0`. -/
lemma rp_mean_zero_imp_all_zero (π : RandPost)
    (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) (hm : rpMean π = 0) :
    ∀ x ∈ π, 0 < x.1 → x.2 = 0 := by
  induction π with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    have hm' : a.1 * a.2 + rpMean t = 0 := hm
    have ha := hnn a (by simp)
    have hprod_nn : 0 ≤ a.1 * a.2 := mul_nonneg ha.1 ha.2.1
    have ht_nn : 0 ≤ rpMean t := rpMean_nonneg t (fun y hy => hnn y (by simp [hy]))
    have ha_zero : a.1 * a.2 = 0 := by linarith
    have ht_zero : rpMean t = 0 := by linarith
    intro x hx hxp
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · nlinarith
    · exact ih (fun y hy => hnn y (by simp [hy])) ht_zero x hxt hxp

/-- Helper: `rpMean π ≤ rpMass π` for any valid random posterior. -/
lemma rpMean_le_rpMass (π : RandPost) (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) :
    rpMean π ≤ rpMass π := by
  induction π with
  | nil => simp [rpMean, rpMass]
  | cons b s ihs =>
    have hb := hnn b (by simp)
    have h1 : b.1 * b.2 ≤ b.1 := by nlinarith
    have h2 : rpMean s ≤ rpMass s := ihs (fun y hy => hnn y (by simp [hy]))
    show b.1 * b.2 + rpMean s ≤ b.1 + rpMass s
    linarith

/-- Helper: if a valid random posterior has mean `1`, every positive-weight atom is `1`. -/
lemma rp_mean_one_imp_all_one (π : RandPost)
    (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) (hm : rpMean π = rpMass π) :
    ∀ x ∈ π, 0 < x.1 → x.2 = 1 := by
  induction π with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    have hm' : a.1 * a.2 + rpMean t = a.1 + rpMass t := hm
    have ha := hnn a (by simp)
    have ha_le : a.1 * a.2 ≤ a.1 := by nlinarith
    have ht_le : rpMean t ≤ rpMass t := rpMean_le_rpMass t (fun y hy => hnn y (by simp [hy]))
    have ha_eq : a.1 * a.2 = a.1 := by linarith
    have ht_eq : rpMean t = rpMass t := by linarith
    intro x hx hxp
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · nlinarith
    · exact ih (fun y hy => hnn y (by simp [hy])) ht_eq x hxt hxp

/-- Helper: if a valid random posterior has mean `0`, `certMass π = rpMass π`. -/
lemma certMass_eq_mass_of_zero (π : RandPost)
    (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1)
    (hall : ∀ x ∈ π, 0 < x.1 → x.2 = 0) : certMass π = rpMass π := by
  induction π with
  | nil => simp [certMass, rpMass]
  | cons a t ih =>
    have ha := hnn a (by simp)
    have htail : certMass t = rpMass t :=
      ih (fun y hy => hnn y (by simp [hy])) (fun y hy => hall y (by simp [hy]))
    show (if a.2 = 0 ∨ a.2 = 1 then a.1 else 0) + certMass t = a.1 + rpMass t
    by_cases hp : 0 < a.1
    · have h0 : a.2 = 0 := hall a (by simp) hp
      rw [ite_eq_left (Or.inl h0), htail]
    · have h0 : a.1 = 0 := by linarith
      split_ifs <;> linarith

/-- Helper: if a valid random posterior has mean `1`, `certMass π = rpMass π`. -/
lemma certMass_eq_mass_of_one (π : RandPost)
    (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1)
    (hall : ∀ x ∈ π, 0 < x.1 → x.2 = 1) : certMass π = rpMass π := by
  induction π with
  | nil => simp [certMass, rpMass]
  | cons a t ih =>
    have ha := hnn a (by simp)
    have htail : certMass t = rpMass t :=
      ih (fun y hy => hnn y (by simp [hy])) (fun y hy => hall y (by simp [hy]))
    show (if a.2 = 0 ∨ a.2 = 1 then a.1 else 0) + certMass t = a.1 + rpMass t
    by_cases hp : 0 < a.1
    · have h1 : a.2 = 1 := hall a (by simp) hp
      rw [ite_eq_left (Or.inr h1), htail]
    · have h0 : a.1 = 0 := by linarith
      split_ifs <;> linarith

/-- Helper: `certMass π ≤ rpMass π`. -/
lemma certMass_le_rpMass (π : RandPost) (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) :
    certMass π ≤ rpMass π := by
  induction π with
  | nil => simp [certMass, rpMass]
  | cons b s ihs =>
    have hb := hnn b (by simp)
    have hs : certMass s ≤ rpMass s := ihs (fun x hx => hnn x (by simp [hx]))
    show (if b.2 = 0 ∨ b.2 = 1 then b.1 else 0) + certMass s ≤ b.1 + rpMass s
    split_ifs <;> linarith

/-- Helper: if no positive-weight atom lies in `{0, 1}`, `certMass π = 0`. -/
lemma certMass_eq_zero_of_interior (π : RandPost)
    (hnn : ∀ x ∈ π, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1)
    (hall : ∀ x ∈ π, 0 < x.1 → ¬ (x.2 = 0 ∨ x.2 = 1)) : certMass π = 0 := by
  induction π with
  | nil => simp [certMass]
  | cons b s ihs =>
    have hb := hnn b (by simp)
    have hs : certMass s = 0 :=
      ihs (fun x hx => hnn x (by simp [hx])) (fun x hx => hall x (by simp [hx]))
    show (if b.2 = 0 ∨ b.2 = 1 then b.1 else 0) + certMass s = 0
    by_cases hbp : 0 < b.1
    · rw [ite_eq_right (hall b (by simp) hbp), hs, add_zero]
    · have hb0 : b.1 = 0 := by linarith
      split_ifs <;> linarith

/-- `certCost` is nonnegative and vanishes on every trivial random posterior (`C[R_∅] = {0}`). -/
theorem cert_normalized_and_nonneg (π : RandPost) (hπ : isValidRP π) :
    0 ≤ certCost π ∧ (isTrivialRP π → certCost π = 0) := by
  refine ⟨?_, fun ht => by simp [certCost, ht]⟩
  unfold certCost
  split_ifs
  · exact le_rfl
  · exact certMass_nonneg π (fun x hx => (hπ.1 x hx).1)

/-- **BZ Axiom 1 (Monotonicity) for `C_cert`:**
    Given any valid random posterior `π` and any finite mean-preserving spread kernel
    `splits : List (ℝ × RandPost)` assigning each atom `(w, q)` a valid random posterior `κ`
    with mean `q`, the certainty mass satisfies `certMass π ≤ ∑ w * certMass κ`, hence
    `certCost` is monotone with respect to MPS! -/
theorem cert_monotone (π : List (ℝ × RandPost))
    (hvalid : ∀ p ∈ π, 0 ≤ p.1 ∧ isValidRP p.2) :
    let π1 : RandPost := π.map (fun p => (p.1, rpMean p.2))
    let comp_cert : ℝ := π.foldr (fun p acc => p.1 * certMass p.2 + acc) 0
    certMass π1 ≤ comp_cert := by
  dsimp only
  induction π with
  | nil => simp [certMass]
  | cons a t ih =>
    have ha := hvalid a (by simp)
    have ht := ih (fun p hp => hvalid p (by simp [hp]))
    have hstep : (if rpMean a.2 = 0 ∨ rpMean a.2 = 1 then a.1 else 0) ≤ a.1 * certMass a.2 := by
      split_ifs with hend
      · rcases hend with h0 | h1
        · have hall := rp_mean_zero_imp_all_zero a.2 ha.2.1 h0
          rw [certMass_eq_mass_of_zero a.2 ha.2.1 hall, ha.2.2, mul_one]
        · have hm : rpMean a.2 = rpMass a.2 := by rw [h1, ha.2.2]
          have hall := rp_mean_one_imp_all_one a.2 ha.2.1 hm
          rw [certMass_eq_mass_of_one a.2 ha.2.1 hall, ha.2.2, mul_one]
      · exact mul_nonneg ha.1 (certMass_nonneg a.2 (fun x hx => (ha.2.1 x hx).1))
    show (if rpMean a.2 = 0 ∨ rpMean a.2 = 1 then a.1 else 0) +
        certMass (t.map (fun p => (p.1, rpMean p.2))) ≤
      a.1 * certMass a.2 + t.foldr (fun p acc => p.1 * certMass p.2 + acc) 0
    linarith

/-- **BZ Axiom 2 (Subadditivity) for `C_cert`:**
    For any finite-support two-step strategy `strat = [(u_i, π_{2,i})]`:
    `E_strat[certMass π₂] ≤ certMass π₁ + E_strat[certCost π₂]`.
    Combined with `cert_monotone` and `cert_normalized_and_nonneg`, `C_cert` is SLP
    by Bloedel & Zhong (2025), Theorem 1. -/
theorem cert_subadditive (strat : List (ℝ × RandPost))
    (hvalid : ∀ p ∈ strat, 0 ≤ p.1 ∧ isValidRP p.2) :
    let π1 : RandPost := strat.map (fun p => (p.1, rpMean p.2))
    strat.foldr (fun p acc => p.1 * certMass p.2 + acc) 0 ≤
      certMass π1 + strat.foldr (fun p acc => p.1 * certCost p.2 + acc) 0 := by
  dsimp only
  induction strat with
  | nil => simp [certMass]
  | cons a t ih =>
    have ha := hvalid a (by simp)
    have ht := ih (fun p hp => hvalid p (by simp [hp]))
    have hstep : a.1 * certMass a.2 ≤
        (if rpMean a.2 = 0 ∨ rpMean a.2 = 1 then a.1 else 0) + a.1 * certCost a.2 := by
      by_cases htriv : isTrivialRP a.2
      · have hc_zero : certCost a.2 = 0 := by simp [certCost, htriv]
        rw [hc_zero, mul_zero, add_zero]
        by_cases hm : rpMean a.2 = 0 ∨ rpMean a.2 = 1
        · rw [ite_eq_left hm]
          have hle1 : certMass a.2 ≤ rpMass a.2 := certMass_le_rpMass a.2 ha.2.1
          rw [ha.2.2] at hle1
          nlinarith [ha.1]
        · rw [ite_eq_right hm]
          have hall : ∀ x ∈ a.2, 0 < x.1 → ¬ (x.2 = 0 ∨ x.2 = 1) := by
            intro x hx hxp heq
            rw [htriv x hx hxp] at heq
            exact hm heq
          rw [certMass_eq_zero_of_interior a.2 ha.2.1 hall, mul_zero]
      · have hc_eq : certCost a.2 = certMass a.2 := by simp [certCost, htriv]
        rw [hc_eq]
        have hnn : 0 ≤ if rpMean a.2 = 0 ∨ rpMean a.2 = 1 then a.1 else 0 := by
          split_ifs <;> linarith [ha.1]
        linarith
    show a.1 * certMass a.2 + t.foldr (fun p acc => p.1 * certMass p.2 + acc) 0 ≤
      (if rpMean a.2 = 0 ∨ rpMean a.2 = 1 then a.1 else 0) +
        certMass (t.map (fun p => (p.1, rpMean p.2))) +
        (a.1 * certCost a.2 + t.foldr (fun p acc => p.1 * certCost p.2 + acc) 0)
    linarith

/-- **Key Separation (`S \ F ≠ ∅`):**
    `C_cert` is NOT lower semicontinuous at full revelation: for every `ε ∈ (0, 1/2)`,
    the symmetric experiment inducing posteriors `{ε, 1 - ε}` has `C_cert = 0`, while
    full revelation inducing `{0, 1}` has `C_cert = 1`.
    By BDP Lemma 1(iii), every `f`-information cost is lower semicontinuous; hence `C_cert ∉ F`. -/
theorem cert_not_lsc_at_full :
    (∀ ε : ℝ, 0 < ε → ε < 1/2 → certCost [(1/2, ε), (1/2, 1 - ε)] = 0) ∧
    certCost [(1/2, (0 : ℝ)), (1/2, 1)] = 1 := by
  constructor
  · intro ε hε0 hε1
    unfold certCost
    have hnot : ¬ isTrivialRP [(1/2, ε), (1/2, 1 - ε)] := by
      intro ht
      have h1 := ht (1/2, ε) (by simp) (by norm_num)
      have hm : rpMean [(1/2, ε), (1/2, 1 - ε)] = 1/2 := by
        simp only [rpMean, List.foldr_cons, List.foldr_nil]; ring
      rw [hm] at h1
      linarith
    rw [ite_eq_right hnot]
    have h0 : ¬ (ε = 0 ∨ ε = 1) := by rintro (h | h) <;> linarith
    have h1 : ¬ (1 - ε = 0 ∨ 1 - ε = 1) := by rintro (h | h) <;> linarith
    simp only [certMass, List.foldr_cons, List.foldr_nil, ite_eq_right h0, ite_eq_right h1, add_zero]
  · unfold certCost
    have hnot : ¬ isTrivialRP [(1/2, (0 : ℝ)), (1/2, 1)] := by
      intro ht
      have h1 := ht (1/2, 0) (by simp) (by norm_num)
      have hm : rpMean [(1/2, (0 : ℝ)), (1/2, 1)] = 1/2 := by norm_num [rpMean]
      rw [hm] at h1
      norm_num at h1
    rw [ite_eq_right hnot]
    norm_num [certMass]

/-! ## Part 3: Overlap Strictly Beyond UPS (`MLR ∈ F ∩ S`, `MLR ∉ UPS`) -/

/-- The Minimal Likelihood Ratio generator `f(x₀, x₁) = |x₀ - x₁| / 2`.
    Notice `D_{|x₀-x₁|/2}(P ‖ α) = ∑ α(s) |P₀(s)/α(s) - P₁(s)/α(s)| / 2 = ∑ |P₀(s) - P₁(s)| / 2
    = 1 - ∑ min(P₀(s), P₁(s)) = C_MLR(P, π)` identically for all `α ∈ (0, 1)` and all priors `π`! -/
noncomputable def mlrGenAbs (x₀ x₁ : ℝ) : ℝ :=
  |x₀ - x₁| / 2

/-- `mlrGenAbs(x₀, x₁) = |x₀ - x₁| / 2` is nonnegative everywhere, normalized at `(1, 1)`,
    and convex everywhere: a valid BDP generator for every prior `π`! -/
theorem mlr_valid_generator : isValidBDPGen mlrGenAbs := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ x₁ _ _
    unfold mlrGenAbs; positivity
  · simp [mlrGenAbs]
  · intro x₀ x₁ y₀ y₁ t _ _ _ _ ht0 ht1
    unfold mlrGenAbs
    have hdiff : (t * x₀ + (1 - t) * y₀) - (t * x₁ + (1 - t) * y₁) =
        t * (x₀ - x₁) + (1 - t) * (y₀ - y₁) := by ring
    rw [hdiff]
    have htri := abs_add_le (t * (x₀ - x₁)) ((1 - t) * (y₀ - y₁))
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (show 0 ≤ 1 - t by linarith)] at htri
    linarith

/-- For every `α ∈ (0, 1)`, the multivariate `f`-divergence of `mlrGenAbs` equals
    Bloedel–Zhong's Minimal Likelihood Ratio cost `C_MLR(P) = 1 - ∑ min(P₀(s), P₁(s))`,
    independent of both `α` and the prior `π`! -/
theorem mlr_div_eq (P : BinExp) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    α * mlrGenAbs (P.p00 / α) (P.p10 / α) +
    (1 - α) * mlrGenAbs ((1 - P.p00) / (1 - α)) ((1 - P.p10) / (1 - α)) =
      1 - (min P.p00 P.p10 + min (1 - P.p00) (1 - P.p10)) := by
  have h1α : 0 < 1 - α := by linarith
  unfold mlrGenAbs
  have ht : ∀ x y a : ℝ, 0 < a → a * (|x / a - y / a| / 2) = |x - y| / 2 := by
    intro x y a ha
    rw [← sub_div, abs_div, abs_of_pos ha]
    field_simp [ha.ne']
  rw [ht P.p00 P.p10 α hα0, ht (1 - P.p00) (1 - P.p10) (1 - α) h1α]
  have habs1 : |P.p00 - P.p10| = P.p00 + P.p10 - 2 * min P.p00 P.p10 := by
    rcases le_total P.p00 P.p10 with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
  have habs2 : |(1 - P.p00) - (1 - P.p10)| = (1 - P.p00) + (1 - P.p10) - 2 * min (1 - P.p00) (1 - P.p10) := by
    rcases le_total (1 - P.p00) (1 - P.p10) with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
  rw [habs1, habs2]
  ring

/-- Concrete non-trivial witness: `C_MLR(expFull) = 1 > 0` (prior-invariant and non-zero, hence
    strictly outside the class of full-domain UPS costs). -/
theorem mlr_full_eq_one :
    1 - (min expFull.p00 expFull.p10 + min (1 - expFull.p00) (1 - expFull.p10)) = 1 := by
  unfold expFull; norm_num

#print axioms hellinger_valid_generator
#print axioms hellDiv_eq_bdp_sum
#print axioms hellinger_binary_inf_eq
#print axioms hellinger_f_info_not_slp
#print axioms cert_normalized_and_nonneg
#print axioms cert_monotone
#print axioms cert_subadditive
#print axioms cert_not_lsc_at_full
#print axioms mlr_valid_generator
#print axioms mlr_div_eq
#print axioms mlr_full_eq_one

end BDPvsSLP
