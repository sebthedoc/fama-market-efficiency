import Mathlib

/-!
# With three states it matters that the payment for elicitation sees only the value

M. Pęski and C. Stewart, *Nondistortionary Belief Elicitation*, arXiv:2506.12167v2
(2 April 2026), Section 9.1, footnote 19 (p. 31): "When there are three states, we do not know
whether this restriction has any bite". The restriction: the overall payoff is a weighted sum
of the payoff from the decision problem and a scoring rule that depends on the report and the
realized value of the question, and not on the state directly.

The answer here is yes. `restriction_has_bite` gives a decision problem with three states and
four actions, and a question profile, which is incentivizable (Definition 1, p. 11) but not by
any method of the restricted form, even if the scoring rule may differ from action to action.
-/

open Finset

namespace ValueOnlyPayment

/-! ## Definitions, for any finite sets of states `Θ` and actions `A` -/

section Definitions

variable {Θ A : Type} [Fintype Θ]

/-- The expected value of `f` under the belief `p`. -/
def expect (p f : Θ → ℝ) : ℝ := ∑ θ, p θ * f θ

/-- `a ∈ A(p)`: action `a` is optimal at the belief `p` in the decision problem `u` (p. 9). -/
def Optimal (u : A → Θ → ℝ) (p : Θ → ℝ) (a : A) : Prop :=
  ∀ b, expect p (u b) ≤ expect p (u a)

/-- The two standing assumptions on a decision problem (p. 9): no two actions have the same
payoff vector, and every action is the only optimal one at some belief. -/
def DecisionProblem (u : A → Θ → ℝ) : Prop :=
  (∀ a b, u a = u b → a = b) ∧
  ∀ a, ∃ p ∈ stdSimplex ℝ Θ, ∀ b, Optimal u p b ↔ b = a

/-- Equation (3) of Definition 1 (p. 11): at every belief `p` the maximisers `(r, a)` of
`E_p V(r, a, ·)` are exactly the pairs `(E_p X(a), a)` with `a ∈ A(p)`. Reports `r` range over
all real numbers. -/
def Incentivizes (V : ℝ → A → Θ → ℝ) (u X : A → Θ → ℝ) : Prop :=
  ∀ p ∈ stdSimplex ℝ Θ,
    {ra : ℝ × A | ∀ sb : ℝ × A, expect p (V sb.1 sb.2) ≤ expect p (V ra.1 ra.2)} =
      {ra : ℝ × A | Optimal u p ra.2 ∧ ra.1 = expect p (X ra.2)}

/-- Definition 1 (p. 11): some method with values in `[0, 1]` incentivizes `X`. -/
def Incentivizable (u X : A → Θ → ℝ) : Prop :=
  ∃ V : ℝ → A → Θ → ℝ, (∀ r a θ, 0 ≤ V r a θ ∧ V r a θ ≤ 1) ∧ Incentivizes V u X

/-- Incentivizable by a method of the restricted form (p. 31): a weighted sum of the payoff
from the decision problem and a scoring rule that sees the report, the action and the realized
value of the question. No bound on the scoring rule is asked for, which makes the class larger. -/
def IncentivizableByValue (u X : A → Θ → ℝ) : Prop :=
  ∃ (α : ℝ) (V₀ : ℝ → A → ℝ → ℝ), 0 < α ∧ α < 1 ∧
    Incentivizes (fun r a θ => α * u a θ + (1 - α) * V₀ r a (X a θ)) u X

/-- The same with one scoring rule for all actions. -/
def IncentivizableByCommonValue (u X : A → Θ → ℝ) : Prop :=
  ∃ (α : ℝ) (V₀ : ℝ → ℝ → ℝ), 0 < α ∧ α < 1 ∧
    Incentivizes (fun r a θ => α * u a θ + (1 - α) * V₀ r (X a θ)) u X

end Definitions

/-! ## The example -/

/-- Payoffs of the actions `a, b, c, d` (rows) in the three states. -/
def u : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![-24, 72, -120], ![-65, 95, -145], ![-15, 65, -175]]

/-- The questions: the probability of state 1 after `a` and `b`, of state 2 after `c`, of
state 3 after `d`. -/
def X : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Weight of the quadratic score after each action. -/
def k : Fin 4 → ℝ := ![256, 256, 2304, 2304]

/-- Payment by action and state: `40 u` plus a correction after `c` and `d`. -/
def L : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![-960, 2880, -4800], ![-1811, 1933, -5075], ![-371, 2509, -7379]]

/-- The payments before they are brought into `[0, 1]`: a quadratic score for reports in
`[0, 1]`, and less than any of these are worth to a truthful subject for other reports. -/
noncomputable def raw (r : ℝ) (a : Fin 4) (θ : Fin 3) : ℝ :=
  open Classical in
  if 0 ≤ r ∧ r ≤ 1 then k a * (2 * r * X a θ - r ^ 2) + L a θ else L a θ - 1

/-- The method. -/
noncomputable def V (r : ℝ) (a : Fin 4) (θ : Fin 3) : ℝ := (raw r a θ + 10000) / 20000

/-- The value of the truthful report after action `a`. -/
def W (p : Fin 3 → ℝ) (a : Fin 4) : ℝ := k a * expect p (X a) ^ 2 + expect p (L a)

lemma X_01 (a : Fin 4) (θ : Fin 3) : X a θ = 0 ∨ X a θ = 1 := by
  fin_cases a <;> fin_cases θ <;> simp [X]

lemma k_bounds (a : Fin 4) : 0 < k a ∧ k a ≤ 2304 := by
  fin_cases a <;> norm_num [k]

lemma L_bounds (a : Fin 4) (θ : Fin 3) : -7379 ≤ L a θ ∧ L a θ ≤ 2880 := by
  fin_cases a <;> fin_cases θ <;> norm_num [L]

lemma V_bounds (r : ℝ) (a : Fin 4) (θ : Fin 3) : 0 ≤ V r a θ ∧ V r a θ ≤ 1 := by
  obtain ⟨k0, k1⟩ := k_bounds a
  obtain ⟨l0, l1⟩ := L_bounds a θ
  have h : -10000 ≤ raw r a θ ∧ raw r a θ ≤ 10000 := by
    unfold raw
    split_ifs with hr
    · obtain ⟨r0, r1⟩ := hr
      have h1 : -1 ≤ 2 * r * X a θ - r ^ 2 ∧ 2 * r * X a θ - r ^ 2 ≤ 1 := by
        rcases X_01 a θ with h | h <;> rw [h] <;> constructor <;> nlinarith
      constructor <;> nlinarith
    · constructor <;> linarith
  unfold V
  constructor
  · apply div_nonneg <;> linarith [h.1]
  · rw [div_le_one (by norm_num)]; linarith [h.2]

section Belief

variable {p : Fin 3 → ℝ}

lemma belief_facts (hp : p ∈ stdSimplex ℝ (Fin 3)) :
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 2 = 1 - p 0 - p 1 := by
  have h := hp.2
  rw [Fin.sum_univ_three] at h
  exact ⟨hp.1 0, hp.1 1, hp.1 2, by linarith⟩

lemma expect_X_mem (hp : p ∈ stdSimplex ℝ (Fin 3)) (a : Fin 4) :
    0 ≤ expect p (X a) ∧ expect p (X a) ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := belief_facts hp
  fin_cases a <;> simp [expect, X, Fin.sum_univ_three] <;> constructor <;> linarith

/-- The expected payment for a report in `[0, 1]`. -/
lemma expect_V_in (hp : p ∈ stdSimplex ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (a : Fin 4) :
    expect p (V r a) = (W p a - k a * (r - expect p (X a)) ^ 2 + 10000) / 20000 := by
  obtain ⟨_, _, _, h3⟩ := belief_facts hp
  simp only [expect, V, raw, if_pos hr, W, Fin.sum_univ_three]
  rw [h3]; ring

/-- The expected payment for another report. -/
lemma expect_V_out (hp : p ∈ stdSimplex ℝ (Fin 3)) {r : ℝ} (hr : ¬ (0 ≤ r ∧ r ≤ 1))
    (a : Fin 4) : expect p (V r a) = (expect p (L a) - 1 + 10000) / 20000 := by
  obtain ⟨_, _, _, h3⟩ := belief_facts hp
  simp only [expect, V, raw, if_neg hr, Fin.sum_univ_three]
  rw [h3]; ring

lemma expect_V_truth (hp : p ∈ stdSimplex ℝ (Fin 3)) (a : Fin 4) :
    expect p (V (expect p (X a)) a) = (W p a + 10000) / 20000 := by
  rw [expect_V_in hp (expect_X_mem hp a)]; ring

/-- Any report other than the truth is worth strictly less. -/
lemma expect_V_lt (hp : p ∈ stdSimplex ℝ (Fin 3)) {r : ℝ} {a : Fin 4}
    (hr : r ≠ expect p (X a)) : expect p (V r a) < (W p a + 10000) / 20000 := by
  have hk := (k_bounds a).1
  by_cases h : 0 ≤ r ∧ r ≤ 1
  · rw [expect_V_in hp h]
    have : 0 < k a * (r - expect p (X a)) ^ 2 :=
      mul_pos hk (by have := sub_ne_zero.mpr hr; positivity)
    linarith
  · rw [expect_V_out hp h]
    have : 0 ≤ k a * expect p (X a) ^ 2 := mul_nonneg hk.le (sq_nonneg _)
    unfold W; linarith

end Belief

/-! ### The truthful values are ordered like the payoffs -/

/-- `x` and `y` are ordered by `W` as by `u` at the belief `p`. -/
def Agree (p : Fin 3 → ℝ) (x y : Fin 4) : Prop :=
  ∃ c : ℝ, 0 < c ∧ W p x - W p y = (expect p (u x) - expect p (u y)) * c

lemma Agree.symm {p : Fin 3 → ℝ} {x y : Fin 4} (h : Agree p x y) : Agree p y x := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, by linarith⟩

lemma Agree.le {p : Fin 3 → ℝ} {x y : Fin 4} (h : Agree p x y)
    (hu : expect p (u y) ≤ expect p (u x)) : W p y ≤ W p x := by
  obtain ⟨c, hc, h⟩ := h
  have := mul_nonneg (sub_nonneg.mpr hu) hc.le
  linarith

lemma Agree.lt {p : Fin 3 → ℝ} {x y : Fin 4} (h : Agree p x y)
    (hu : expect p (u y) < expect p (u x)) : W p y < W p x := by
  obtain ⟨c, hc, h⟩ := h
  have := mul_pos (sub_pos.mpr hu) hc
  linarith

section Order

variable {p : Fin 3 → ℝ}

lemma agree_ba (hp : p ∈ stdSimplex ℝ (Fin 3)) : Agree p 1 0 := by
  refine ⟨40, by norm_num, ?_⟩
  simp [W, expect, u, X, k, L, Fin.sum_univ_three]; ring

lemma agree_ca (hp : p ∈ stdSimplex ℝ (Fin 3)) : Agree p 2 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := belief_facts hp
  refine ⟨40 + (-41 / 5 * p 0 + 23 / 5 * p 1 - 5 * p 2), by linarith, ?_⟩
  simp [W, expect, u, X, k, L, Fin.sum_univ_three]; rw [h3]; ring

lemma agree_cb (hp : p ∈ stdSimplex ℝ (Fin 3)) : Agree p 2 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := belief_facts hp
  refine ⟨40 + (-13 * p 0 + 19 * p 1 - 29 * p 2), by linarith, ?_⟩
  simp [W, expect, u, X, k, L, Fin.sum_univ_three]; rw [h3]; ring

lemma agree_da (hp : p ∈ stdSimplex ℝ (Fin 3)) : Agree p 3 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := belief_facts hp
  refine ⟨40 + (9 / 5 * p 0 - 7 / 5 * p 1 - 11 * p 2), by linarith, ?_⟩
  simp [W, expect, u, X, k, L, Fin.sum_univ_three]; rw [h3]; ring

lemma agree_db (hp : p ∈ stdSimplex ℝ (Fin 3)) : Agree p 3 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := belief_facts hp
  refine ⟨40 + (-3 * p 0 + 13 * p 1 - 35 * p 2), by linarith, ?_⟩
  simp [W, expect, u, X, k, L, Fin.sum_univ_three]; rw [h3]; ring

/-- `c` and `d` are never both at least as good as `b`. -/
lemma not_c_and_d (hp : p ∈ stdSimplex ℝ (Fin 3)) :
    ¬ (expect p (u 1) ≤ expect p (u 2) ∧ expect p (u 1) ≤ expect p (u 3)) := by
  obtain ⟨h0, h1, h2, h3⟩ := belief_facts hp
  rintro ⟨hc, hd⟩
  simp [expect, u, Fin.sum_univ_three] at hc hd
  linarith

/-- All pairs of actions except `c, d`. -/
lemma agree (hp : p ∈ stdSimplex ℝ (Fin 3)) (x y : Fin 4) :
    Agree p x y ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by
  have refl : ∀ z, Agree p z z := fun z => ⟨1, one_pos, by ring⟩
  have h1 := agree_ba hp
  have h2 := agree_ca hp
  have h3 := agree_cb hp
  have h4 := agree_da hp
  have h5 := agree_db hp
  fin_cases x <;> fin_cases y
  · exact Or.inl (refl 0)
  · exact Or.inl h1.symm
  · exact Or.inl h2.symm
  · exact Or.inl h4.symm
  · exact Or.inl h1
  · exact Or.inl (refl 1)
  · exact Or.inl h3.symm
  · exact Or.inl h5.symm
  · exact Or.inl h2
  · exact Or.inl h3
  · exact Or.inl (refl 2)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl h4
  · exact Or.inl h5
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl (refl 3)

/-- The truthful value `W` is largest exactly at the optimal actions. -/
lemma optimal_iff (hp : p ∈ stdSimplex ℝ (Fin 3)) (x : Fin 4) :
    Optimal u p x ↔ ∀ y, W p y ≤ W p x := by
  have hcd := not_c_and_d hp
  constructor
  · intro hx y
    rcases agree hp x y with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.le (hx y)
    · have hb : expect p (u 3) < expect p (u 1) := by
        by_contra h; exact hcd ⟨hx 1, not_lt.mp h⟩
      exact ((agree_db hp).symm.lt hb).le.trans ((agree_cb hp).le (hx 1))
    · have hb : expect p (u 2) < expect p (u 1) := by
        by_contra h; exact hcd ⟨not_lt.mp h, hx 1⟩
      exact ((agree_cb hp).symm.lt hb).le.trans ((agree_db hp).le (hx 1))
  · intro hW y
    by_contra hy
    have hy := not_le.mp hy
    rcases agree hp y x with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hW y) (not_le.mpr (h.lt hy))
    · -- `c` better than `d`: then `b` is better than `d`
      have hb : expect p (u 3) < expect p (u 1) := by
        by_contra h; exact hcd ⟨(not_lt.mp h).trans hy.le, not_lt.mp h⟩
      exact absurd (hW 1) (not_le.mpr ((agree_db hp).symm.lt hb))
    · have hb : expect p (u 2) < expect p (u 1) := by
        by_contra h; exact hcd ⟨not_lt.mp h, (not_lt.mp h).trans hy.le⟩
      exact absurd (hW 1) (not_le.mpr ((agree_cb hp).symm.lt hb))

end Order

/-! ### First half: the profile is incentivizable -/

theorem incentivizable : Incentivizable u X := by
  refine ⟨V, V_bounds, fun p hp => ?_⟩
  have hle : ∀ (r : ℝ) (a : Fin 4), expect p (V r a) ≤ (W p a + 10000) / 20000 := fun r a => by
    by_cases h : r = expect p (X a)
    · rw [h, expect_V_truth hp]
    · exact (expect_V_lt hp h).le
  ext ⟨r, a⟩
  simp only [Set.mem_setOf_eq, Prod.forall]
  constructor
  · intro h
    have hr : r = expect p (X a) := by
      by_contra hne
      have h1 := h (expect p (X a)) a
      rw [expect_V_truth hp] at h1
      exact absurd h1 (not_le.mpr (expect_V_lt hp hne))
    refine ⟨(optimal_iff hp a).mpr fun y => ?_, hr⟩
    have h1 := h (expect p (X y)) y
    rw [hr, expect_V_truth hp, expect_V_truth hp] at h1
    linarith
  · rintro ⟨ha, rfl⟩ s b
    have h1 := (optimal_iff hp a).mp ha b
    rw [expect_V_truth hp]
    linarith [hle s b]

/-! ### Second half: no restricted method -/

lemma mem_simplex {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) :
    ![x, y, z] ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simpa
  · simpa [Fin.sum_univ_three] using h

/-- Two optimal actions at the same belief have the same truthful value. -/
lemma Incentivizes.eq {V : ℝ → Fin 4 → Fin 3 → ℝ} (h : Incentivizes V u X) {p : Fin 3 → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin 3)) {a b : Fin 4} (ha : Optimal u p a) (hb : Optimal u p b) :
    expect p (V (expect p (X a)) a) = expect p (V (expect p (X b)) b) := by
  have key : ∀ x y, Optimal u p x →
      expect p (V (expect p (X y)) y) ≤ expect p (V (expect p (X x)) x) := fun x y hx => by
    have : (expect p (X x), x) ∈ {ra : ℝ × Fin 4 | Optimal u p ra.2 ∧ ra.1 = expect p (X ra.2)} :=
      ⟨hx, rfl⟩
    rw [← h p hp] at this
    exact this (expect p (X y), y)
  exact le_antisymm (key b a hb) (key a b ha)

/-- At an optimal action any other report is strictly worse than the truth. -/
lemma Incentivizes.lt {V : ℝ → Fin 4 → Fin 3 → ℝ} (h : Incentivizes V u X) {p : Fin 3 → ℝ}
    (hp : p ∈ stdSimplex ℝ (Fin 3)) {a : Fin 4} (ha : Optimal u p a) {r : ℝ}
    (hr : r ≠ expect p (X a)) :
    expect p (V r a) < expect p (V (expect p (X a)) a) := by
  have hmax : (expect p (X a), a) ∈
      {ra : ℝ × Fin 4 | Optimal u p ra.2 ∧ ra.1 = expect p (X ra.2)} := ⟨ha, rfl⟩
  rw [← h p hp] at hmax
  refine lt_of_le_of_ne (hmax (r, a)) fun heq => hr ?_
  have : (r, a) ∈ {ra : ℝ × Fin 4 | ∀ sb : ℝ × Fin 4,
      expect p (V sb.1 sb.2) ≤ expect p (V ra.1 ra.2)} := fun sb => by
    show _ ≤ expect p (V r a)
    rw [heq]; exact hmax sb
  rw [h p hp] at this
  exact this.2

/-- Optimality at a concrete belief is a finite check. -/
macro "opt_check" : tactic =>
  `(tactic| (intro b; fin_cases b <;> norm_num [expect, u, Fin.sum_univ_three]))

theorem not_incentivizableByValue : ¬ IncentivizableByValue u X := by
  rintro ⟨α, V₀, _, _, h⟩
  -- six beliefs on the borders: `a, c`; `b, c`; `a, b` twice; `a, d`; `b, d`
  have mac : ![(1 : ℝ) / 16, 7 / 12, 17 / 48] ∈ stdSimplex ℝ (Fin 3) :=
    mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mbc : ![(3 : ℝ) / 16, 7 / 12, 11 / 48] ∈ stdSimplex ℝ (Fin 3) :=
    mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mab : ![(3 : ℝ) / 16, 17 / 32, 9 / 32] ∈ stdSimplex ℝ (Fin 3) :=
    mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mab' : ![(9 : ℝ) / 16, 11 / 32, 3 / 32] ∈ stdSimplex ℝ (Fin 3) :=
    mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mad : ![(11 : ℝ) / 16, 13 / 48, 1 / 24] ∈ stdSimplex ℝ (Fin 3) :=
    mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mbd : ![(9 : ℝ) / 16, 19 / 48, 1 / 24] ∈ stdSimplex ℝ (Fin 3) :=
    mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have oac0 : Optimal u ![(1 : ℝ) / 16, 7 / 12, 17 / 48] 0 := by opt_check
  have oac2 : Optimal u ![(1 : ℝ) / 16, 7 / 12, 17 / 48] 2 := by opt_check
  have obc1 : Optimal u ![(3 : ℝ) / 16, 7 / 12, 11 / 48] 1 := by opt_check
  have obc2 : Optimal u ![(3 : ℝ) / 16, 7 / 12, 11 / 48] 2 := by opt_check
  have oab0 : Optimal u ![(3 : ℝ) / 16, 17 / 32, 9 / 32] 0 := by opt_check
  have oab1 : Optimal u ![(3 : ℝ) / 16, 17 / 32, 9 / 32] 1 := by opt_check
  have oab0' : Optimal u ![(9 : ℝ) / 16, 11 / 32, 3 / 32] 0 := by opt_check
  have oab1' : Optimal u ![(9 : ℝ) / 16, 11 / 32, 3 / 32] 1 := by opt_check
  have oad0 : Optimal u ![(11 : ℝ) / 16, 13 / 48, 1 / 24] 0 := by opt_check
  have oad3 : Optimal u ![(11 : ℝ) / 16, 13 / 48, 1 / 24] 3 := by opt_check
  have obd1 : Optimal u ![(9 : ℝ) / 16, 19 / 48, 1 / 24] 1 := by opt_check
  have obd3 : Optimal u ![(9 : ℝ) / 16, 19 / 48, 1 / 24] 3 := by opt_check
  -- equal truthful values along the borders
  have e1 := h.eq mac oac0 oac2
  have e2 := h.eq mbc obc1 obc2
  have e3 := h.eq mab oab0 oab1
  have e4 := h.eq mad oad0 oad3
  have e5 := h.eq mbd obd1 obd3
  have e6 := h.eq mab' oab0' oab1'
  -- after `a`: reports 3/16 and 9/16 against the truth
  have s1 := h.lt mac oac0 (r := 3 / 16) (by norm_num [expect, X, Fin.sum_univ_three])
  have s2 := h.lt mab' oab0' (r := 3 / 16) (by norm_num [expect, X, Fin.sum_univ_three])
  have s3 := h.lt mad oad0 (r := 9 / 16) (by norm_num [expect, X, Fin.sum_univ_three])
  have s4 := h.lt mab oab0 (r := 9 / 16) (by norm_num [expect, X, Fin.sum_univ_three])
  norm_num [expect, u, X, Fin.sum_univ_three] at e1 e2 e3 e4 e5 e6 s1 s2 s3 s4
  linarith

/-! ## The result -/

theorem decisionProblem : DecisionProblem u := by
  constructor
  · intro a b h
    have h0 := congrFun h 0
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [u] at h0)
  · intro a
    have key : ∀ (p : Fin 3 → ℝ) (a : Fin 4),
        (∀ b, b ≠ a → expect p (u b) < expect p (u a)) → ∀ b, Optimal u p b ↔ b = a := by
      intro p a h b
      constructor
      · intro hb; by_contra hne; exact absurd (hb a) (not_le.mpr (h b hne))
      · rintro rfl c
        by_cases hc : c = b
        · rw [hc]
        · exact (h c hc).le
    fin_cases a
    · exact ⟨![1, 0, 0], mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        key _ _ fun b hb => by
          fin_cases b <;> first | exact absurd rfl hb | norm_num [expect, u, Fin.sum_univ_three]⟩
    · exact ⟨![2 / 5, 1 / 2, 1 / 10],
        mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        key _ _ fun b hb => by
          fin_cases b <;> first | exact absurd rfl hb | norm_num [expect, u, Fin.sum_univ_three]⟩
    · exact ⟨![0, 1, 0], mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        key _ _ fun b hb => by
          fin_cases b <;> first | exact absurd rfl hb | norm_num [expect, u, Fin.sum_univ_three]⟩
    · exact ⟨![7 / 10, 3 / 10, 0],
        mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        key _ _ fun b hb => by
          fin_cases b <;> first | exact absurd rfl hb | norm_num [expect, u, Fin.sum_univ_three]⟩

/-- **The restriction has bite with three states.** There are a decision problem with three
states and four actions, satisfying the paper's standing assumptions, and a question profile
that is incentivizable, but not by any method that is a weighted sum of the payoff from the
decision problem and a payment which sees the state only through the value of the question. -/
theorem restriction_has_bite :
    ∃ u X : Fin 4 → Fin 3 → ℝ,
      DecisionProblem u ∧ Incentivizable u X ∧ ¬ IncentivizableByValue u X :=
  ⟨u, X, decisionProblem, incentivizable, not_incentivizableByValue⟩

/-- The same if one scoring rule has to serve after all actions. -/
theorem restriction_has_bite_common :
    ∃ u X : Fin 4 → Fin 3 → ℝ,
      DecisionProblem u ∧ Incentivizable u X ∧ ¬ IncentivizableByCommonValue u X :=
  ⟨u, X, decisionProblem, incentivizable, fun ⟨α, V₀, h0, h1, h⟩ =>
    not_incentivizableByValue ⟨α, fun r _ x => V₀ r x, h0, h1, h⟩⟩

end ValueOnlyPayment

#print axioms ValueOnlyPayment.restriction_has_bite
#print axioms ValueOnlyPayment.restriction_has_bite_common
