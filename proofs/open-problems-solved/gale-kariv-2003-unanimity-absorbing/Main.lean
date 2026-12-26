import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Counterexample to Gale & Kariv (2003), Conjecture 2: Unanimity Is Not Absorbing

Source: Douglas Gale and Shachar Kariv, "Bayesian Learning in Social Networks",
*Games and Economic Behavior* 45(2):329–346 (2003), DOI `10.1016/S0899-8256(03)00144-1`;
open preprint `eml.berkeley.edu/~kariv/GK_I.pdf` (15 Mar 2003), Sec. 6, p. 20:

> "A second conjecture is that the result about asymptotic uniformity has a converse:
> if all agents choose the same action, they have reached an absorbing state and will
> continue to choose that action forever. This is true in the special cases we have
> looked at but we believe it must be true in general."

We refute this conjecture with a minimal, completely symmetric finite counterexample
that satisfies Definition 1 (p. 6) of Gale & Kariv (2003) **and** stronger regularity
assumptions:
- **2 agents** (`Fin 2`), complete symmetric strongly connected network (`N₀ = {1}`, `N₁ = {0}`).
- **3 states** `θ ∈ Fin 3`, positive prior `(1/6, 1/3, 1/2)`.
- **3 actions** `a ∈ Fin 3`, common matching-state payoff `U(a, θ) = 1[a = θ]`.
- **Binary private signals** `s₀, s₁ ∈ Bool`, **conditionally i.i.d. given `θ`**,
  with full support on all `3 × 2 × 2 = 12` outcomes:
  - `θ = 0`: `P(false | 0) = 1/2`, `P(true | 0) = 1/2`
  - `θ = 1`: `P(false | 1) = 1/3`, `P(true | 1) = 2/3`
  - `θ = 2`: `P(false | 2) = 1/6`, `P(true | 2) = 5/6`
- **Strict unique best response** at every information cell at every date `t ≥ 0`
  (zero ties anywhere, so this is the unique weak perfect Bayesian equilibrium).
- On the positive-probability event `E = {w | s₀(w) = false ∧ s₁(w) = false}`
  with `P(E) = 5/54 > 0`:
  - At date `t = 0` (paper date 1): **both agents strictly choose action `1`**.
  - At every date `t ≥ 1` (paper date ≥ 2): **both agents strictly switch to action `0`**.

Notes:
- Zero `sorry`, zero `native_decide`, zero new axioms.
- Plain English beside every definition and theorem.
-/

namespace GaleKariv2003

/-- State of the world: `(θ, s₀, s₁)` with true state `θ ∈ {0, 1, 2}` and binary
    private signals `s₀, s₁ ∈ {false, true}` for agents `0` and `1`. -/
abbrev Ω := Fin 3 × Bool × Bool

/-- Prior distribution on the true state `θ`: `(1/6, 1/3, 1/2)`. -/
def prior : Fin 3 → ℚ
  | 0 => 1 / 6
  | 1 => 1 / 3
  | 2 => 1 / 2

/-- Conditional signal distribution `P(s | θ)`, identical for both agents. -/
def sigProb : Fin 3 → Bool → ℚ
  | 0, false => 1 / 2
  | 0, true  => 1 / 2
  | 1, false => 1 / 3
  | 1, true  => 2 / 3
  | 2, false => 1 / 6
  | 2, true  => 5 / 6

/-- Joint probability measure `P(θ, s₀, s₁) = P(θ) P(s₀ | θ) P(s₁ | θ)`.
    Private signals are conditionally i.i.d. given `θ` by construction. -/
def prob (w : Ω) : ℚ :=
  prior w.1 * sigProb w.1 w.2.1 * sigProb w.1 w.2.2

/-- Common matching-state payoff `U(a, w) = 1` if `a = θ(w)` and `0` otherwise. -/
def utility (a : Fin 3) (w : Ω) : ℚ :=
  if a = w.1 then 1 else 0

/-- Private signal observed by agent `i ∈ {0, 1}` at date 1. -/
def sig : Fin 2 → Ω → Bool
  | 0, w => w.2.1
  | 1, w => w.2.2

/-- The unique other agent in the 2-agent complete network (`N₀ = {1}`, `N₁ = {0}`). -/
def other : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

/-- The candidate weak PBE action profile `X t i w`:
    - At `t = 0` (paper date 1): each agent chooses `2` on `true` and `1` on `false`.
    - At `t ≥ 1` (paper date ≥ 2): both agents know `(s₀, s₁)` and choose `0` on
      `(false, false)`, `1` on `(false, true)` or `(true, false)`, and `2` on `(true, true)`. -/
def X : ℕ → Fin 2 → Ω → Fin 3
  | 0,     i, w => if sig i w then 2 else 1
  | _ + 1, _, w =>
      if w.2.1 then
        if w.2.2 then 2 else 1
      else
        if w.2.2 then 1 else 0

/-- Two states `w₁, w₂` belong to the same information cell of agent `i` at date `t`
    under action profile `Y` iff they give the same private signal `sig i` and the same
    sequence of observed actions of the neighbor `other i` at all earlier dates `s < t`. -/
def infoEq (Y : ℕ → Fin 2 → Ω → Fin 3) (i : Fin 2) (t : ℕ) (w₁ w₂ : Ω) : Prop :=
  sig i w₁ = sig i w₂ ∧ ∀ s < t, Y s (other i) w₁ = Y s (other i) w₂

/-- A function `f : Ω → α` is `F_{it}`-measurable under action profile `Y` iff it is
    constant on every information cell of agent `i` at date `t`. (On a finite state
    space, this is exact measurability with respect to the σ-field
    `F(σ_i, {Y_{js} : j ∈ N_i, s < t})`.) -/
def infoMeasurable (Y : ℕ → Fin 2 → Ω → Fin 3) {α : Type*} (f : Ω → α)
    (i : Fin 2) (t : ℕ) : Prop :=
  ∀ w₁ w₂, infoEq Y i t w₁ w₂ → f w₁ = f w₂

/-- Decidable characterization of the information cell of `(i, t, w)` for the
    specific profile `X`:
    - At `t = 0`: `w'` agrees with `w` on `sig i`.
    - At `t ≥ 1`: `w'` agrees with `w` on both `s₀` and `s₁`. -/
def inCell (i : Fin 2) (t : ℕ) (w w' : Ω) : Bool :=
  match t with
  | 0     => decide (sig i w' = sig i w)
  | _ + 1 => decide (w'.2.1 = w.2.1 ∧ w'.2.2 = w.2.2)

/-- For every `i, t, w, w'`, `infoEq X i t w w' ↔ inCell i t w w' = true`. -/
theorem infoEq_iff_inCell (i : Fin 2) (t : ℕ) (w w' : Ω) :
    infoEq X i t w w' ↔ inCell i t w w' = true := by
  cases t with
  | zero =>
    simp [infoEq, inCell, eq_comm]
  | succ k =>
    simp only [infoEq, inCell, decide_eq_true_eq]
    constructor
    · rintro ⟨hs, hobs⟩
      have h0 := hobs 0 (Nat.zero_lt_succ k)
      have ho : sig (other i) w = sig (other i) w' := by
        simp only [X] at h0
        cases h1 : sig (other i) w <;> cases h2 : sig (other i) w' <;> simp_all
      fin_cases i
      · exact ⟨hs.symm, ho.symm⟩
      · exact ⟨ho.symm, hs.symm⟩
    · rintro ⟨h1, h2⟩
      fin_cases i
      · refine ⟨h1.symm, ?_⟩
        intro s _
        cases s with
        | zero => simp [X, sig, other, h2]; rfl
        | succ m => simp [X, h1, h2]
      · refine ⟨h2.symm, ?_⟩
        intro s _
        cases s with
        | zero => simp [X, sig, other, h1]; rfl
        | succ m => simp [X, h1, h2]

/-- The prior sums to `1`. -/
theorem prior_sum_one : ∑ θ : Fin 3, prior θ = 1 := by
  simp [Fin.sum_univ_three, prior]
  norm_num

/-- Each conditional signal distribution sums to `1`. -/
theorem sigProb_sum_one (θ : Fin 3) : sigProb θ false + sigProb θ true = 1 := by
  fin_cases θ <;> simp [sigProb] <;> norm_num

/-- Every outcome in `Ω` has strictly positive probability (full support). -/
theorem prob_pos (w : Ω) : 0 < prob w := by
  rcases w with ⟨θ, s0, s1⟩
  fin_cases θ <;> cases s0 <;> cases s1 <;> simp [prob, prior, sigProb] <;> norm_num

/-- The joint distribution `prob` sums to `1` over all 12 states. -/
theorem prob_sum_one : ∑ w : Ω, prob w = 1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prob, prior, sigProb]
  norm_num

/-- Definition 1(i) & (ii): `X t i` is `F_{it}`-measurable for all `t` and `i`. -/
theorem X_measurable (t : ℕ) (i : Fin 2) : infoMeasurable X (X t i) i t := by
  intro w₁ w₂ h
  have hc := (infoEq_iff_inCell i t w₁ w₂).mp h
  cases t with
  | zero =>
    simp only [inCell, decide_eq_true_eq] at hc
    simp [X, hc]
  | succ k =>
    simp only [inCell, decide_eq_true_eq] at hc
    rcases hc with ⟨h1, h2⟩
    simp [X, h1, h2]

/-- Unnormalized conditional expected utility of action `a` given the information
    cell of `(i, t, w)` under an arbitrary action profile `Y`. -/
noncomputable def cellScoreOf (Y : ℕ → Fin 2 → Ω → Fin 3)
    (i : Fin 2) (t : ℕ) (w : Ω) (a : Fin 3) : ℚ :=
  open Classical in
  ∑ w' : Ω, if infoEq Y i t w w' then prob w' * utility a w' else 0

/-- Unnormalized conditional expected utility of action `a` given the decidable
    cell `inCell i t w` (equal to `cellScoreOf X i t w a`). -/
def cellScore (i : Fin 2) (t : ℕ) (w : Ω) (a : Fin 3) : ℚ :=
  ∑ w' : Ω, if inCell i t w w' then prob w' * utility a w' else 0

/-- For the profile `X`, `cellScoreOf X` agrees with the computable `cellScore`. -/
theorem cellScoreOf_X_eq_cellScore (i : Fin 2) (t : ℕ) (w : Ω) (a : Fin 3) :
    cellScoreOf X i t w a = cellScore i t w a := by
  classical
  unfold cellScoreOf cellScore
  apply Finset.sum_congr rfl
  intro w' _
  have h := infoEq_iff_inCell i t w w'
  by_cases hc : inCell i t w w' = true
  · simp [hc, h.mpr hc]
  · have hn : ¬ infoEq X i t w w' := fun hi => hc (h.mp hi)
    simp [hc, hn]

/-- Helper: expand `cellScore` at `t = 0` explicitly over `θ ∈ Fin 3`. -/
lemma cellScore_zero_eq (i : Fin 2) (w : Ω) (a : Fin 3) :
    cellScore i 0 w a = prior a * sigProb a (sig i w) := by
  rw [cellScore, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, inCell, decide_eq_true_eq,
             prob, utility]
  fin_cases i <;> fin_cases a <;> simp [sig] <;>
    cases hw : w.2.1 <;> cases hw2 : w.2.2 <;>
    simp [sigProb, prior] <;> norm_num

/-- Helper: expand `cellScore` at `t ≥ 1` explicitly. -/
lemma cellScore_succ_eq (i : Fin 2) (k : ℕ) (w : Ω) (a : Fin 3) :
    cellScore i (k + 1) w a = prob (a, w.2.1, w.2.2) := by
  rw [cellScore, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, inCell, decide_eq_true_eq,
             prob, utility]
  fin_cases a <;> cases w.2.1 <;> cases w.2.2 <;> simp [prior, sigProb]

/-- Strict cellwise optimality (zero ties!): at every date `t`, every agent `i`,
    every state `w`, and every alternative action `b ≠ X t i w`, the equilibrium
    action `X t i w` yields **strictly higher** conditional expected utility than `b`. -/
theorem X_strict_optimal (t : ℕ) (i : Fin 2) (w : Ω) (b : Fin 3) (hb : b ≠ X t i w) :
    cellScore i t w b < cellScore i t w (X t i w) := by
  cases t with
  | zero =>
    rw [cellScore_zero_eq, cellScore_zero_eq]
    fin_cases i <;> cases hs : w.2.1 <;> cases hs2 : w.2.2 <;>
      simp only [X, sig, hs, hs2, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;>
      fin_cases b <;> simp_all [prior, sigProb] <;> norm_num
  | succ k =>
    rw [cellScore_succ_eq, cellScore_succ_eq]
    cases hs : w.2.1 <;> cases hs2 : w.2.2 <;>
      simp only [X, hs, hs2, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;>
      fin_cases b <;> simp_all [prob, prior, sigProb] <;> norm_num

/-- Global optimality (Definition 1(iii) verbatim): for every `t`, every `i`, and
    every `F_{it}`-measurable strategy `x : Ω → Fin 3`,
    `E[U(x(ω), ω)] ≤ E[U(X t i ω, ω)]`. -/
theorem X_optimal_global (t : ℕ) (i : Fin 2) (x : Ω → Fin 3)
    (hx : infoMeasurable X x i t) :
    ∑ w : Ω, prob w * utility (x w) w ≤ ∑ w : Ω, prob w * utility (X t i w) w := by
  -- It suffices to prove optimality on every fixed cell, since the cells partition Ω.
  have hcell : ∀ w : Ω, cellScore i t w (x w) ≤ cellScore i t w (X t i w) := by
    intro w
    by_cases h : x w = X t i w
    · rw [h]
    · exact le_of_lt (X_strict_optimal t i w (x w) h)
  -- Express global expectation as a sum over the finite set of cell keys.
  cases t with
  | zero =>
    have hkey : ∀ (f : Ω → Fin 3), infoMeasurable X f i 0 →
        ∑ w : Ω, prob w * utility (f w) w =
          cellScore i 0 (0, false, false) (f (0, false, false)) +
          cellScore i 0 (0, true, true)   (f (0, true, true)) := by
      intro f hf
      rw [cellScore, cellScore, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      fin_cases i <;> cases h1 : w.2.1 <;> cases h2 : w.2.2
      · have : f w = f (0, false, false) :=
          hf w (0, false, false) ⟨by simp [sig, h1], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h1, this]
      · have : f w = f (0, false, false) :=
          hf w (0, false, false) ⟨by simp [sig, h1], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h1, this]
      · have : f w = f (0, true, true) :=
          hf w (0, true, true) ⟨by simp [sig, h1], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h1, this]
      · have : f w = f (0, true, true) :=
          hf w (0, true, true) ⟨by simp [sig, h1], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h1, this]
      · have : f w = f (0, false, false) :=
          hf w (0, false, false) ⟨by simp [sig, h2], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h2, this]
      · have : f w = f (0, true, true) :=
          hf w (0, true, true) ⟨by simp [sig, h2], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h2, this]
      · have : f w = f (0, false, false) :=
          hf w (0, false, false) ⟨by simp [sig, h2], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h2, this]
      · have : f w = f (0, true, true) :=
          hf w (0, true, true) ⟨by simp [sig, h2], fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
        simp [inCell, sig, h2, this]
    rw [hkey x hx, hkey (X 0 i) (X_measurable 0 i)]
    exact add_le_add (hcell (0, false, false)) (hcell (0, true, true))
  | succ k =>
    have hkey : ∀ (f : Ω → Fin 3), infoMeasurable X f i (k + 1) →
        ∑ w : Ω, prob w * utility (f w) w =
          cellScore i (k + 1) (0, false, false) (f (0, false, false)) +
          cellScore i (k + 1) (0, false, true)  (f (0, false, true)) +
          cellScore i (k + 1) (0, true,  false) (f (0, true,  false)) +
          cellScore i (k + 1) (0, true,  true)  (f (0, true,  true)) := by
      intro f hf
      rw [cellScore, cellScore, cellScore, cellScore]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      cases h1 : w.2.1 <;> cases h2 : w.2.2
      · have heq : f w = f (0, false, false) :=
          hf w (0, false, false) ((infoEq_iff_inCell i (k + 1) w (0, false, false)).mpr (by simp [inCell, h1, h2]))
        simp [inCell, h1, h2, heq]
      · have heq : f w = f (0, false, true) :=
          hf w (0, false, true) ((infoEq_iff_inCell i (k + 1) w (0, false, true)).mpr (by simp [inCell, h1, h2]))
        simp [inCell, h1, h2, heq]
      · have heq : f w = f (0, true, false) :=
          hf w (0, true, false) ((infoEq_iff_inCell i (k + 1) w (0, true, false)).mpr (by simp [inCell, h1, h2]))
        simp [inCell, h1, h2, heq]
      · have heq : f w = f (0, true, true) :=
          hf w (0, true, true) ((infoEq_iff_inCell i (k + 1) w (0, true, true)).mpr (by simp [inCell, h1, h2]))
        simp [inCell, h1, h2, heq]
    rw [hkey x hx, hkey (X (k + 1) i) (X_measurable (k + 1) i)]
    linarith [hcell (0, false, false), hcell (0, false, true),
              hcell (0, true, false),  hcell (0, true, true)]

/-- The event `E = {(θ, false, false)}` where both agents receive signal `false`. -/
def eventUnanimous : Finset Ω :=
  Finset.univ.filter (fun w => w.2.1 = false ∧ w.2.2 = false)

/-- The event `E` has strictly positive probability `5/54`. -/
theorem eventUnanimous_prob : ∑ w ∈ eventUnanimous, prob w = 5 / 54 := by
  rw [eventUnanimous, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prob, prior, sigProb]
  norm_num

/-- **Weak Perfect Bayesian Equilibrium** (Gale & Kariv 2003, Definition 1, p. 6),
    strengthened with strict cellwise optimality (unique best response at every cell).
    Information cells and measurability are built from the profile `Y` itself. -/
structure IsStrictWeakPBE (Y : ℕ → Fin 2 → Ω → Fin 3) : Prop where
  measurable : ∀ t i, infoMeasurable Y (Y t i) i t
  strict_opt : ∀ t i w b, b ≠ Y t i w → cellScoreOf Y i t w b < cellScoreOf Y i t w (Y t i w)
  global_opt : ∀ t i x, infoMeasurable Y x i t →
    ∑ w : Ω, prob w * utility (x w) w ≤ ∑ w : Ω, prob w * utility (Y t i w) w

/-- **Main Theorem (Disproof of Gale & Kariv 2003, Conjecture 2, p. 20):**
    There exists a valid strict weak perfect Bayesian equilibrium on the symmetric
    2-agent complete network with full-support conditionally i.i.d. binary signals
    and common matching-state payoff, and a positive-probability event `E` (`P(E) = 5/54 > 0`)
    such that on every `w ∈ E`:
    1. At date `t = 0` (paper date 1), all agents choose action `1` (unanimity);
    2. At date `t = 1` (paper date 2): and every `t ≥ 1`: all agents switch to action `0`. -/
theorem gk2003_unanimity_not_absorbing :
    (∀ w : Ω, 0 < prob w) ∧
    (∑ w : Ω, prob w = 1) ∧
    (∑ w ∈ eventUnanimous, prob w = 5 / 54) ∧
    (∃ Y : ℕ → Fin 2 → Ω → Fin 3,
      IsStrictWeakPBE Y ∧
      ∀ w ∈ eventUnanimous,
        (∀ i : Fin 2, Y 0 i w = 1) ∧
        (∀ t : ℕ, 1 ≤ t → ∀ i : Fin 2, Y t i w = 0)) := by
  refine ⟨prob_pos, prob_sum_one, eventUnanimous_prob, X, ?_, ?_⟩
  · refine ⟨X_measurable, ?_, X_optimal_global⟩
    intro t i w b hb
    rw [cellScoreOf_X_eq_cellScore, cellScoreOf_X_eq_cellScore]
    exact X_strict_optimal t i w b hb
  · intro w hw
    simp only [eventUnanimous, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨h0, h1⟩
    constructor
    · intro i
      fin_cases i <;> simp [X, sig, h0, h1]
    · intro t ht i
      cases t with
      | zero => omega
      | succ k => simp [X, h0, h1]

#print axioms gk2003_unanimity_not_absorbing

end GaleKariv2003
