import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Non-existence of Optimal Strategies for Player 1 in an Almost-Fair Piecewise Game

We formalize Sandomirskiy's Example 1.2 (`arXiv:1509.01727v2`, Section 1.1, p. 6;
originally Domansky and Kreps, 1994) with `α = 1/2`:

  `A^0 = [[1, 0], [0, -1/2]]`,  `A^1 = [[-1, 0], [0, 1/2]]`.

We prove directly for the repeated zero-sum game with incomplete information on
Player 2's side:
1. It is **almost-fair**: the non-revealing matrix game `A^p = (1 - p) A^0 + p A^1`
   has value `0` for every prior `p ∈ [0, 1]`.
2. It is a **piecewise game** (Definition 2.1, p. 6): Player 2 has an optimal
   strategy `y^*(p)` in `Γ_1^{NR}(p)` taking only 2 values (`δ_1` for `p ≤ 1/2`,
   `δ_0` for `p > 1/2`).
3. **Upper bound:** For every behavioral strategy `σ` of Player 1 and every prior
   `p ∈ [0, 1]`, there exists a behavioral strategy `τ^*` of Player 2 (independent
   of the horizon `N`) such that for all `N : ℕ`,
   `totalPayoff σ τ^* p N ≤ min p (1 - p)`.
4. **Lower bound:** For every `N ≥ 1` and every prior `p ∈ [0, 1]`, there exists a
   behavioral strategy `σ` of Player 1 such that for every behavioral strategy `τ`
   of Player 2,
   `totalPayoff σ τ p N ≥ min (((2^N - 1) / 2^N) * p) (1 - p)`.
   (Hence `V_∞(p) = lim_{N → ∞} V_N(p) = min p (1 - p)`.)
5. **No optimal strategy for Player 1 in `Γ_∞(p)` for any `p ∈ (0, 1/2]`:**
   For every prior `p ∈ (0, 1/2]` and every behavioral strategy `σ` of Player 1,
   there exist a behavioral strategy `τ` of Player 2, a stage `N₀ : ℕ`, and a
   positive gap `δ > 0` such that for every `N ≥ N₀`,
   `totalPayoff σ τ p N ≤ min p (1 - p) - δ`.

This answers NO to the question "Do players have optimal strategies in `Γ_∞`?"
in Section 5, bullet 2 (p. 18) of Sandomirskiy (`arXiv:1509.01727v2`).
It does NOT exhibit a game where an optimal strategy of Player 1 exists yet
reveals the state only in infinite time, and does NOT refute piecewise-linearity
of `V_∞` (here `V_∞(p) = min p (1 - p)` is piecewise linear).
-/

noncomputable section

open scoped BigOperators

namespace SandomirskiyEx12

/-- Stage payoff matrix `A k i j`: state `k : Fin 2`, Player 1 action `i : Fin 2`,
Player 2 action `j : Fin 2`.
- State 0: `[[1, 0], [0, -1/2]]`
- State 1: `[[-1, 0], [0, 1/2]]`. -/
def A (k i j : Fin 2) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => 1
  | 0, 1, 1 => -(1 / 2 : ℝ)
  | 1, 0, 0 => -1
  | 1, 1, 1 => (1 / 2 : ℝ)
  | _, _, _ => 0

/-- Probability assigned to action `a : Fin 2` when the probability of action `0` is `x`. -/
def actProb (x : ℝ) (a : Fin 2) : ℝ :=
  match a with
  | 0 => x
  | 1 => 1 - x

lemma actProb_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (a : Fin 2) :
    0 ≤ actProb x a := by
  fin_cases a <;> simp [actProb] <;> linarith

lemma sum_actProb (x : ℝ) : ∑ a : Fin 2, actProb x a = 1 := by
  simp [Fin.sum_univ_two, actProb]

/-- Expected payoff matrix `A^p` of the non-revealing one-stage game for prior `p = P(k = 1)`. -/
def Ap (p : ℝ) (i j : Fin 2) : ℝ :=
  (1 - p) * A 0 i j + p * A 1 i j

/-- Almost-fairness: for every prior `p ∈ [0, 1]`, the non-revealing game `A^p` has value `0`
(Player 1 has a mixed action guaranteeing `≥ 0` against every `j`, and Player 2 has a mixed
action guaranteeing `≤ 0` against every `i`). -/
def isAlmostFair (M : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ ∀ j : Fin 2,
      ∑ i : Fin 2, actProb x i * ((1 - p) * M 0 i j + p * M 1 i j) ≥ 0) ∧
    (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ∀ i : Fin 2,
      ∑ j : Fin 2, actProb y j * ((1 - p) * M 0 i j + p * M 1 i j) ≤ 0)

theorem A_isAlmostFair : isAlmostFair A := by
  intro p hp0 hp1
  constructor
  · by_cases h : p ≤ 1 / 2
    · refine ⟨1, by norm_num, by norm_num, fun j => ?_⟩
      fin_cases j <;> simp [Fin.sum_univ_two, actProb, A] <;> linarith
    · refine ⟨0, by norm_num, by norm_num, fun j => ?_⟩
      fin_cases j <;> simp [Fin.sum_univ_two, actProb, A] <;> linarith
  · by_cases h : p ≤ 1 / 2
    · refine ⟨0, by norm_num, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [Fin.sum_univ_two, actProb, A] <;> linarith
    · refine ⟨1, by norm_num, by norm_num, fun i => ?_⟩
      fin_cases i <;> simp [Fin.sum_univ_two, actProb, A] <;> linarith

/-- Piecewise property (Definition 2.1, p. 6): there is a finite set `S` of mixed actions for
Player 2 such that for every prior `p ∈ [0, 1]`, some `y ∈ S` is optimal for Player 2 in the
non-revealing game `A^p` (here value is `0`, so it guarantees `≤ 0` against every `i`). -/
def isPiecewise (M : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∃ S : Finset ℝ,
    (∀ y ∈ S, 0 ≤ y ∧ y ≤ 1) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ∃ y ∈ S, ∀ i : Fin 2,
        ∑ j : Fin 2, actProb y j * ((1 - p) * M 0 i j + p * M 1 i j) ≤ 0

theorem A_isPiecewise : isPiecewise A := by
  refine ⟨{0, 1}, ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  · intro p hp0 hp1
    by_cases h : p ≤ 1 / 2
    · refine ⟨0, by simp, fun i => ?_⟩
      fin_cases i <;> simp [Fin.sum_univ_two, actProb, A] <;> linarith
    · refine ⟨1, by simp, fun i => ?_⟩
      fin_cases i <;> simp [Fin.sum_univ_two, actProb, A] <;> linarith

/-- Public history of length `t`: the sequence of past action pairs `(i_s, j_s)`. -/
abbrev Hist (t : ℕ) := Fin t → Fin 2 × Fin 2

/-- Behavioral strategy for Player 1: for each stage `t`, public history `h`, and true state `k`,
the probability `p ∈ [0, 1]` of playing action `0` (and `1 - p` of playing action `1`). -/
structure Strategy1 where
  prob : (t : ℕ) → Hist t → Fin 2 → ℝ
  nonneg : ∀ t h k, 0 ≤ prob t h k
  le_one : ∀ t h k, prob t h k ≤ 1

/-- Behavioral strategy for Player 2: depends only on stage `t` and public history `h`
(not on the hidden state `k`). -/
structure Strategy2 where
  prob : (t : ℕ) → Hist t → ℝ
  nonneg : ∀ t h, 0 ≤ prob t h
  le_one : ∀ t h, prob t h ≤ 1

/-- Joint probability of reaching public history `h` of length `t` with true state `k`,
under behavioral strategies `σ, τ` and prior `p = P(k = 1)`. -/
def probHist (σ : Strategy1) (τ : Strategy2) (p : ℝ) : (t : ℕ) → Hist t → Fin 2 → ℝ
  | 0, _, k => match k with | 0 => 1 - p | 1 => p
  | t + 1, h, k =>
    probHist σ τ p t (Fin.init h) k *
      actProb (σ.prob t (Fin.init h) k) (h (Fin.last t)).1 *
      actProb (τ.prob t (Fin.init h)) (h (Fin.last t)).2

lemma probHist_nonneg (σ : Strategy1) (τ : Strategy2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ t h k, 0 ≤ probHist σ τ p t h k
  | 0, _, k => by fin_cases k <;> simp [probHist] <;> linarith
  | t + 1, h, k => by
    simp only [probHist]
    exact mul_nonneg
      (mul_nonneg (probHist_nonneg σ τ hp0 hp1 t (Fin.init h) k)
        (actProb_nonneg (σ.nonneg _ _ _) (σ.le_one _ _ _) _))
      (actProb_nonneg (τ.nonneg _ _) (τ.le_one _ _) _)

/-- Expected payoff at stage `t` (0-indexed) for strategy pair `(σ, τ)` and prior `p`. -/
def stagePayoff (σ : Strategy1) (τ : Strategy2) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ h : Hist t, ∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
    probHist σ τ p t h k *
      actProb (σ.prob t h k) i *
      actProb (τ.prob t h) j *
      A k i j

/-- Total non-normalized expected payoff `G_N(σ, τ)` over the first `N` stages. -/
def totalPayoff (σ : Strategy1) (τ : Strategy2) (p : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, stagePayoff σ τ p t

/-! ## Helper: sum over `Hist (t + 1)` splits into `Hist t × (Fin 2 × Fin 2)` -/

lemma sum_hist_succ {t : ℕ} (f : Hist (t + 1) → ℝ) :
    ∑ h : Hist (t + 1), f h =
      ∑ h : Hist t, ∑ a : Fin 2 × Fin 2, f (Fin.snoc h a) := by
  let e : (Fin 2 × Fin 2) × Hist t ≃ Hist (t + 1) :=
    Fin.snocEquiv (fun _ : Fin (t + 1) => Fin 2 × Fin 2)
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  rfl

/-! ## Homogeneous stage-t contribution and upper bound -/

/-- Unnormalized probability of `(k, h, i)` before Player 2 chooses action `j`. -/
def post1 (σ : Strategy1) (τ : Strategy2) (p : ℝ) (t : ℕ) (h : Hist t) (k i : Fin 2) : ℝ :=
  probHist σ τ p t h k * actProb (σ.prob t h k) i

lemma post1_nonneg (σ : Strategy1) (τ : Strategy2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℕ) (h : Hist t) (k i : Fin 2) :
    0 ≤ post1 σ τ p t h k i :=
  mul_nonneg (probHist_nonneg σ τ hp0 hp1 t h k)
    (actProb_nonneg (σ.nonneg _ _ _) (σ.le_one _ _ _) _)

lemma sum_post1 (σ : Strategy1) (τ : Strategy2) (p : ℝ) (t : ℕ) (h : Hist t) (k : Fin 2) :
    post1 σ τ p t h k 0 + post1 σ τ p t h k 1 = probHist σ τ p t h k := by
  simp only [post1, actProb]
  ring

/-- The stage-`t` payoff term at history `h` equals a linear combination of the two
unnormalized posterior drifts. -/
lemma stagePayoff_at_hist (σ : Strategy1) (τ : Strategy2) (p : ℝ) (t : ℕ) (h : Hist t) :
    (∑ k : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      probHist σ τ p t h k * actProb (σ.prob t h k) i * actProb (τ.prob t h) j * A k i j) =
    τ.prob t h * (post1 σ τ p t h 0 0 - post1 σ τ p t h 1 0) +
    (1 - τ.prob t h) * ((1 / 2 : ℝ) * (post1 σ τ p t h 1 1 - post1 σ τ p t h 0 1)) := by
  simp only [Fin.sum_univ_two, post1, actProb, A]
  ring

/-- The homogeneous potential `Φ(t) = ∑_h min(w_0(h), w_1(h))`. -/
def potential (σ : Strategy1) (τ : Strategy2) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ h : Hist t, min (probHist σ τ p t h 0) (probHist σ τ p t h 1)

lemma potential_zero (σ : Strategy1) (τ : Strategy2) (p : ℝ) :
    potential σ τ p 0 = min p (1 - p) := by
  unfold potential
  have : ∀ h : Hist 0, min (probHist σ τ p 0 h 0) (probHist σ τ p 0 h 1) = min p (1 - p) := by
    intro h
    simp [probHist, min_comm]
  simp [this, Fintype.card_unique]

lemma potential_nonneg (σ : Strategy1) (τ : Strategy2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℕ) : 0 ≤ potential σ τ p t :=
  Finset.sum_nonneg fun h _ =>
    le_min (probHist_nonneg σ τ hp0 hp1 t h 0) (probHist_nonneg σ τ hp0 hp1 t h 1)

lemma min_mul_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    min (a * c) (b * c) = min a b * c := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hc)]
  · push_neg at h
    rw [min_eq_right h.le, min_eq_right (mul_le_mul_of_nonneg_right h.le hc)]

lemma potential_succ (σ : Strategy1) (τ : Strategy2) (p : ℝ) (t : ℕ) :
    potential σ τ p (t + 1) =
      ∑ h : Hist t,
        (min (post1 σ τ p t h 0 0) (post1 σ τ p t h 1 0) +
         min (post1 σ τ p t h 0 1) (post1 σ τ p t h 1 1)) := by
  unfold potential
  rw [sum_hist_succ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, probHist, Fin.init_snoc, Fin.snoc_last, post1]
  have hy0 : 0 ≤ τ.prob t h := τ.nonneg t h
  have hy1 : 0 ≤ 1 - τ.prob t h := by linarith [τ.le_one t h]
  simp only [actProb]
  rw [min_mul_nonneg hy0, min_mul_nonneg hy1, min_mul_nonneg hy0, min_mul_nonneg hy1]
  ring

/-- Helper: Player 2's best-response probability at stage `t` and history `h`, given the
joint history probabilities `w0, w1` accumulated up to stage `t`. -/
def brProb (σ : Strategy1) (t : ℕ) (h : Hist t) (w0 w1 : ℝ) : ℝ :=
  let u00 := w0 * actProb (σ.prob t h 0) 0
  let u10 := w1 * actProb (σ.prob t h 1) 0
  let u01 := w0 * actProb (σ.prob t h 0) 1
  let u11 := w1 * actProb (σ.prob t h 1) 1
  if max (u00 - u10) 0 ≥ (1 / 2 : ℝ) * max (u11 - u01) 0 then 0 else 1

lemma brProb_nonneg (σ : Strategy1) (t : ℕ) (h : Hist t) (w0 w1 : ℝ) :
    0 ≤ brProb σ t h w0 w1 := by
  dsimp only [brProb]; split_ifs <;> norm_num

lemma brProb_le_one (σ : Strategy1) (t : ℕ) (h : Hist t) (w0 w1 : ℝ) :
    brProb σ t h w0 w1 ≤ 1 := by
  dsimp only [brProb]; split_ifs <;> norm_num

/-- Auxiliary prefix probability function constructed simultaneously with Player 2's
best-response strategy `brStrat` (strong recursion on `t`). -/
def brHist (σ : Strategy1) (p : ℝ) : (t : ℕ) → Hist t → Fin 2 → ℝ
  | 0, _, k => match k with | 0 => 1 - p | 1 => p
  | t + 1, h, k =>
    let w0 := brHist σ p t (Fin.init h) 0
    let w1 := brHist σ p t (Fin.init h) 1
    let y := brProb σ t (Fin.init h) w0 w1
    brHist σ p t (Fin.init h) k *
      actProb (σ.prob t (Fin.init h) k) (h (Fin.last t)).1 *
      actProb y (h (Fin.last t)).2

/-- Player 2's best-response behavioral strategy `τ*(σ)` against any fixed `σ` and prior `p`.
It does not depend on the horizon `N`. -/
def brStrat (σ : Strategy1) (p : ℝ) : Strategy2 where
  prob t h := brProb σ t h (brHist σ p t h 0) (brHist σ p t h 1)
  nonneg t h := brProb_nonneg σ t h _ _
  le_one t h := brProb_le_one σ t h _ _

lemma probHist_brStrat (σ : Strategy1) (p : ℝ) :
    ∀ t h k, probHist σ (brStrat σ p) p t h k = brHist σ p t h k
  | 0, _, k => by fin_cases k <;> rfl
  | t + 1, h, k => by
    change probHist σ (brStrat σ p) p t (Fin.init h) k *
        actProb (σ.prob t (Fin.init h) k) (h (Fin.last t)).1 *
        actProb ((brStrat σ p).prob t (Fin.init h)) (h (Fin.last t)).2 =
      brHist σ p t (Fin.init h) k *
        actProb (σ.prob t (Fin.init h) k) (h (Fin.last t)).1 *
        actProb (brProb σ t (Fin.init h) (brHist σ p t (Fin.init h) 0) (brHist σ p t (Fin.init h) 1))
          (h (Fin.last t)).2
    rw [probHist_brStrat σ p t (Fin.init h) k]
    rfl

/-- Elementary one-step algebraic inequality for any four reals `a0, a1, b0, b1`:
setting `w0 = a0 + b0`, `w1 = a1 + b1`, `B = max(a1 - a0, 0) + max(b1 - b0, 0)`,
the best-response stage payoff plus next-stage potential is bounded by
`min w0 w1 - (if w1 ≤ w0 then (1/2) * B else 0)`. -/
lemma one_step_ineq (a0 a1 b0 b1 : ℝ) :
    min (max (a0 - a1) 0) ((1 / 2 : ℝ) * max (b1 - b0) 0) +
      (min a0 a1 + min b0 b1) ≤
    min (a0 + b0) (a1 + b1) -
      (if a1 + b1 ≤ a0 + b0 then
        (1 / 2 : ℝ) * (max (a1 - a0) 0 + max (b1 - b0) 0)
      else 0) := by
  split_ifs with h
  · -- Case w1 ≤ w0
    rw [min_eq_right h]
    have ha : min a0 a1 = (a0 + a1 - max (a0 - a1) 0 - max (a1 - a0) 0) / 2 := by
      rcases le_total a0 a1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hb : min b0 b1 = (b0 + b1 - max (b0 - b1) 0 - max (b1 - b0) 0) / 2 := by
      rcases le_total b0 b1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hab : (max (a0 - a1) 0 + max (b0 - b1) 0) -
        (max (a1 - a0) 0 + max (b1 - b0) 0) = (a0 + b0) - (a1 + b1) := by
      have h1 : max (a0 - a1) 0 - max (a1 - a0) 0 = a0 - a1 := by
        rcases le_total a0 a1 with h' | h'
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have h2 : max (b0 - b1) 0 - max (b1 - b0) 0 = b0 - b1 := by
        rcases le_total b0 b1 with h' | h'
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      linarith
    have hmin_le : min (max (a0 - a1) 0) ((1 / 2 : ℝ) * max (b1 - b0) 0) ≤
        (1 / 2 : ℝ) * (max (a1 - a0) 0 + max (b1 - b0) 0) :=
      le_trans (min_le_right _ _) (by linarith [le_max_right (a1 - a0) (0 : ℝ)])
    linarith
  · -- Case w0 < w1
    push_neg at h
    rw [min_eq_left h.le]
    have ha : min a0 a1 = (a0 + a1 - max (a0 - a1) 0 - max (a1 - a0) 0) / 2 := by
      rcases le_total a0 a1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hb : min b0 b1 = (b0 + b1 - max (b0 - b1) 0 - max (b1 - b0) 0) / 2 := by
      rcases le_total b0 b1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right h1, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hab : (max (a0 - a1) 0 + max (b0 - b1) 0) -
        (max (a1 - a0) 0 + max (b1 - b0) 0) = (a0 + b0) - (a1 + b1) := by
      have h1 : max (a0 - a1) 0 - max (a1 - a0) 0 = a0 - a1 := by
        rcases le_total a0 a1 with h' | h'
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have h2 : max (b0 - b1) 0 - max (b1 - b0) 0 = b0 - b1 := by
        rcases le_total b0 b1 with h' | h'
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      linarith
    have hmin_le : min (max (a0 - a1) 0) ((1 / 2 : ℝ) * max (b1 - b0) 0) ≤
        max (a0 - a1) 0 + max (b0 - b1) 0 :=
      le_trans (min_le_left _ _) (by linarith [le_max_right (b0 - b1) (0 : ℝ)])
    linarith

/-- Deficit term at stage `t` under `brStrat σ p`: measures how much posterior mass
jumps above `1/2` from histories currently at or below `1/2`. -/
def deficit (σ : Strategy1) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ h : Hist t,
    if probHist σ (brStrat σ p) p t h 1 ≤ probHist σ (brStrat σ p) p t h 0 then
      max (post1 σ (brStrat σ p) p t h 1 0 - post1 σ (brStrat σ p) p t h 0 0) 0 +
      max (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0
    else 0

lemma deficit_nonneg (σ : Strategy1) (p : ℝ) (t : ℕ) : 0 ≤ deficit σ p t := by
  refine Finset.sum_nonneg fun h _ => ?_
  split_ifs
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · exact le_rfl

lemma stagePayoff_brStrat_le_min (σ : Strategy1) (p : ℝ) (t : ℕ) (h : Hist t) :
    (brStrat σ p).prob t h *
      (post1 σ (brStrat σ p) p t h 0 0 - post1 σ (brStrat σ p) p t h 1 0) +
    (1 - (brStrat σ p).prob t h) *
      ((1 / 2 : ℝ) * (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1)) ≤
    min (max (post1 σ (brStrat σ p) p t h 0 0 - post1 σ (brStrat σ p) p t h 1 0) 0)
        ((1 / 2 : ℝ) * max (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0) := by
  have hy : (brStrat σ p).prob t h =
      if max (post1 σ (brStrat σ p) p t h 0 0 - post1 σ (brStrat σ p) p t h 1 0) 0 ≥
        (1 / 2 : ℝ) * max (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0
      then 0 else 1 := by
    simp only [post1, probHist_brStrat]
    rfl
  rw [hy]
  split_ifs with hcond
  · simp only [zero_mul, sub_zero, one_mul, zero_add]
    rw [min_eq_right hcond]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · push_neg at hcond
    simp only [one_mul, sub_self, zero_mul, add_zero]
    rw [min_eq_left hcond.le]
    exact le_max_left _ _

lemma stage_telescope (σ : Strategy1) (p : ℝ) (t : ℕ) :
    stagePayoff σ (brStrat σ p) p t + potential σ (brStrat σ p) p (t + 1) ≤
      potential σ (brStrat σ p) p t - (1 / 2 : ℝ) * deficit σ p t := by
  unfold stagePayoff
  rw [potential_succ, potential, deficit, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [stagePayoff_at_hist]
  have hbr := stagePayoff_brStrat_le_min σ p t h
  have hone := one_step_ineq
    (post1 σ (brStrat σ p) p t h 0 0) (post1 σ (brStrat σ p) p t h 1 0)
    (post1 σ (brStrat σ p) p t h 0 1) (post1 σ (brStrat σ p) p t h 1 1)
  have hw0 := sum_post1 σ (brStrat σ p) p t h 0
  have hw1 := sum_post1 σ (brStrat σ p) p t h 1
  rw [hw0, hw1] at hone
  split_ifs at hone ⊢ <;> linarith

/-- Key telescoping upper bound: for every `σ`, `p`, and `N`,
`G_N(σ, τ*(σ)) ≤ min(p, 1 - p) - (1/2) ∑_{t=0}^{N-1} D(t)`. -/
theorem totalPayoff_brStrat_le (σ : Strategy1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    totalPayoff σ (brStrat σ p) p N ≤
      min p (1 - p) - (1 / 2 : ℝ) * ∑ t ∈ Finset.range N, deficit σ p t := by
  induction N with
  | zero => simp [totalPayoff]; exact ⟨hp0, by linarith⟩
  | succ N ih =>
    have hpot_bound : ∀ M : ℕ,
        totalPayoff σ (brStrat σ p) p M + potential σ (brStrat σ p) p M ≤
          min p (1 - p) - (1 / 2 : ℝ) * ∑ t ∈ Finset.range M, deficit σ p t := by
      intro M
      induction M with
      | zero => simp [totalPayoff, potential_zero]
      | succ M ihM =>
        rw [totalPayoff, Finset.sum_range_succ, Finset.sum_range_succ]
        have hs := stage_telescope σ p M
        have : totalPayoff σ (brStrat σ p) p M =
            ∑ t ∈ Finset.range M, stagePayoff σ (brStrat σ p) p t := rfl
        linarith
    have h := hpot_bound (N + 1)
    linarith [potential_nonneg σ (brStrat σ p) hp0 hp1 (N + 1)]

/-- Upper bound on the value of the `N`-stage game:
for every `σ` and `p ∈ [0, 1]`, there exists `τ` (independent of `N`) with
`G_N(σ, τ) ≤ min(p, 1 - p)` for all `N : ℕ`. -/
theorem upper_bound (σ : Strategy1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ τ : Strategy2, ∀ N : ℕ, totalPayoff σ τ p N ≤ min p (1 - p) := by
  refine ⟨brStrat σ p, fun N => ?_⟩
  have hsum : 0 ≤ ∑ t ∈ Finset.range N, deficit σ p t :=
    Finset.sum_nonneg fun t _ => deficit_nonneg σ p t
  linarith [totalPayoff_brStrat_le σ hp0 hp1 N]

/-! ## Exact lower bound for finite horizon `N ≥ 1` -/

/-- The critical threshold `q_N = 2^N / (2^{N+1} - 1) ∈ (1/2, 2/3]`. -/
def qThresh (N : ℕ) : ℝ :=
  (2 : ℝ) ^ N / ((2 : ℝ) ^ (N + 1) - 1)

/-- The exact lower-bound function `f_N(p) = min(((2^N - 1)/2^N) * p, 1 - p)`. -/
def lowerBoundFn (N : ℕ) (p : ℝ) : ℝ :=
  min (((2 : ℝ) ^ N - 1) / (2 : ℝ) ^ N * p) (1 - p)

lemma qThresh_pos (N : ℕ) : 0 < qThresh N := by
  unfold qThresh
  have h1 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (N + 1) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (N + 1) := by
      exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    linarith
  exact div_pos h1 h2

lemma qThresh_lt_one {N : ℕ} (hN : 1 ≤ N) : qThresh N < 1 := by
  unfold qThresh
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
  have h2 : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by ring
  rw [div_lt_one (by linarith)]
  linarith

/-- Shift a behavioral strategy `σ` by prepending a fixed first-stage action pair `a₀`. -/
def tailStrategy1 (σ : Strategy1) (a₀ : Fin 2 × Fin 2) : Strategy1 where
  prob t h k := σ.prob (t + 1) (Fin.cons a₀ h) k
  nonneg t h k := σ.nonneg _ _ _
  le_one t h k := σ.le_one _ _ _

/-- Shift a behavioral strategy `τ` by prepending a fixed first-stage action pair `a₀`. -/
def tailStrategy2 (τ : Strategy2) (a₀ : Fin 2 × Fin 2) : Strategy2 where
  prob t h := τ.prob (t + 1) (Fin.cons a₀ h)
  nonneg t h := τ.nonneg _ _
  le_one t h := τ.le_one _ _

/-- Build a behavioral strategy for Player 1 from a stage-0 probability `x0 : Fin 2 → ℝ`
and continuation strategies `cont i : Strategy1` depending on Player 1's own stage-0 action `i`. -/
def consStrategy1 (x0 : Fin 2 → ℝ) (hx0 : ∀ k, 0 ≤ x0 k) (hx1 : ∀ k, x0 k ≤ 1)
    (cont : Fin 2 → Strategy1) : Strategy1 where
  prob
    | 0, _, k => x0 k
    | t + 1, h, k => (cont (h 0).1).prob t (Fin.tail h) k
  nonneg
    | 0, _, k => hx0 k
    | t + 1, h, k => (cont (h 0).1).nonneg _ _ _
  le_one
    | 0, _, k => hx1 k
    | t + 1, h, k => (cont (h 0).1).le_one _ _ _

lemma sum_hist_cons {t : ℕ} (f : Hist (t + 1) → ℝ) :
    ∑ h : Hist (t + 1), f h =
      ∑ a₀ : Fin 2 × Fin 2, ∑ h : Hist t, f (Fin.cons a₀ h) := by
  let e : (Fin 2 × Fin 2) × Hist t ≃ Hist (t + 1) :=
    Fin.consEquiv (fun _ : Fin (t + 1) => Fin 2 × Fin 2)
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rfl

/-- Constant-weight scaling lemma for `probHist` of `consStrategy1`:
after stage 0 yields action pair `(i₀, j₀)`, the joint probability of `(k, Fin.cons (i₀, j₀) h)`
equals the stage-0 factor times the continuation `probHist` for any prior `q`! -/
lemma probHist_cons (x0 : Fin 2 → ℝ) (hx0 : ∀ k, 0 ≤ x0 k) (hx1 : ∀ k, x0 k ≤ 1)
    (cont : Fin 2 → Strategy1) (τ : Strategy2) (p : ℝ) (i₀ j₀ : Fin 2)
    (w : Fin 2 → ℝ) (q : ℝ) (c : ℝ)
    (hw : ∀ k, (match k with | 0 => 1 - p | 1 => p) * actProb (x0 k) i₀ =
      c * (match k with | 0 => 1 - q | 1 => q)) :
    ∀ t (h : Hist t) (k : Fin 2),
      probHist (consStrategy1 x0 hx0 hx1 cont) τ p (t + 1) (Fin.cons (i₀, j₀) h) k =
      c * actProb (τ.prob 0 Fin.elim0) j₀ *
        probHist (cont i₀) (tailStrategy2 τ (i₀, j₀)) q t h k
  | 0, h, k => by
    have hinit : Fin.init (α := fun _ => Fin 2 × Fin 2) (Fin.cons (i₀, j₀) h) = (Fin.elim0 : Hist 0) :=
      Subsingleton.elim _ _
    simp only [probHist, hinit, Fin.last_zero, Fin.cons_zero, consStrategy1]
    have hpk := hw k
    fin_cases k
    · dsimp only at hpk ⊢; rw [hpk]; ring
    · dsimp only at hpk ⊢; rw [hpk]; ring
  | t + 1, h, k => by
    have hinit : Fin.init (α := fun _ => Fin 2 × Fin 2) (Fin.cons (i₀, j₀) h) =
        Fin.cons (i₀, j₀) (Fin.init (α := fun _ => Fin 2 × Fin 2) h) := by
      ext s
      · cases s using Fin.cases with
        | zero => simp [Fin.init]
        | succ s => simp [Fin.init, Fin.castSucc_succ]
      · cases s using Fin.cases with
        | zero => simp [Fin.init]
        | succ s => simp [Fin.init, Fin.castSucc_succ]
    have hlast : Fin.cons (α := fun _ => Fin 2 × Fin 2) (i₀, j₀) h (Fin.last (t + 1)) =
        h (Fin.last t) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have htail : Fin.tail (α := fun _ => Fin 2 × Fin 2)
        (Fin.cons (i₀, j₀) (Fin.init (α := fun _ => Fin 2 × Fin 2) h)) =
        Fin.init (α := fun _ => Fin 2 × Fin 2) h :=
      Fin.tail_cons (α := fun _ => Fin 2 × Fin 2) _ _
    have hzero : (Fin.cons (α := fun _ => Fin 2 × Fin 2) (i₀, j₀)
        (Fin.init (α := fun _ => Fin 2 × Fin 2) h) 0).1 = i₀ := by
      simp
    change
      probHist (consStrategy1 x0 hx0 hx1 cont) τ p (t + 1)
          (Fin.init (α := fun _ => Fin 2 × Fin 2) (Fin.cons (i₀, j₀) h)) k *
        actProb ((consStrategy1 x0 hx0 hx1 cont).prob (t + 1)
          (Fin.init (α := fun _ => Fin 2 × Fin 2) (Fin.cons (i₀, j₀) h)) k)
          (Fin.cons (α := fun _ => Fin 2 × Fin 2) (i₀, j₀) h (Fin.last (t + 1))).1 *
        actProb (τ.prob (t + 1)
          (Fin.init (α := fun _ => Fin 2 × Fin 2) (Fin.cons (i₀, j₀) h)))
          (Fin.cons (α := fun _ => Fin 2 × Fin 2) (i₀, j₀) h (Fin.last (t + 1))).2 =
      c * actProb (τ.prob 0 Fin.elim0) j₀ *
        (probHist (cont i₀) (tailStrategy2 τ (i₀, j₀)) q t
            (Fin.init (α := fun _ => Fin 2 × Fin 2) h) k *
          actProb ((cont i₀).prob t (Fin.init (α := fun _ => Fin 2 × Fin 2) h) k)
            (h (Fin.last t)).1 *
          actProb ((tailStrategy2 τ (i₀, j₀)).prob t (Fin.init (α := fun _ => Fin 2 × Fin 2) h))
            (h (Fin.last t)).2)
    rw [hinit, hlast]
    have h1 := probHist_cons x0 hx0 hx1 cont τ p i₀ j₀ w q c hw t
      (Fin.init (α := fun _ => Fin 2 × Fin 2) h) k
    rw [h1]
    simp only [consStrategy1, hzero, htail, tailStrategy2]
    ring

lemma stagePayoff_cons_succ (x0 : Fin 2 → ℝ) (hx0 : ∀ k, 0 ≤ x0 k) (hx1 : ∀ k, x0 k ≤ 1)
    (cont : Fin 2 → Strategy1) (τ : Strategy2) (p : ℝ)
    (q : Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hw : ∀ i₀ k, (match k with | 0 => 1 - p | 1 => p) * actProb (x0 k) i₀ =
      c i₀ * (match k with | 0 => 1 - q i₀ | 1 => q i₀))
    (t : ℕ) :
    stagePayoff (consStrategy1 x0 hx0 hx1 cont) τ p (t + 1) =
      ∑ i₀ : Fin 2, ∑ j₀ : Fin 2,
        c i₀ * actProb (τ.prob 0 Fin.elim0) j₀ *
          stagePayoff (cont i₀) (tailStrategy2 τ (i₀, j₀)) (q i₀) t := by
  unfold stagePayoff
  rw [sum_hist_cons, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hph := probHist_cons x0 hx0 hx1 cont τ p i₀ j₀ (fun _ => 0) (q i₀) (c i₀) (hw i₀) t h k
  rw [hph]
  simp only [consStrategy1, Fin.cons_zero, Fin.tail_cons, tailStrategy2]
  ring

lemma totalPayoff_cons (x0 : Fin 2 → ℝ) (hx0 : ∀ k, 0 ≤ x0 k) (hx1 : ∀ k, x0 k ≤ 1)
    (cont : Fin 2 → Strategy1) (τ : Strategy2) (p : ℝ)
    (q : Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hw : ∀ i₀ k, (match k with | 0 => 1 - p | 1 => p) * actProb (x0 k) i₀ =
      c i₀ * (match k with | 0 => 1 - q i₀ | 1 => q i₀))
    (N : ℕ) :
    totalPayoff (consStrategy1 x0 hx0 hx1 cont) τ p (N + 1) =
      stagePayoff (consStrategy1 x0 hx0 hx1 cont) τ p 0 +
      ∑ i₀ : Fin 2, ∑ j₀ : Fin 2,
        c i₀ * actProb (τ.prob 0 Fin.elim0) j₀ *
          totalPayoff (cont i₀) (tailStrategy2 τ (i₀, j₀)) (q i₀) N := by
  unfold totalPayoff
  rw [Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  simp_rw [stagePayoff_cons_succ x0 hx0 hx1 cont τ p q c hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  rw [← Finset.mul_sum]

/-- Pure constant strategy playing action `i₀` regardless of history and state. -/
def constStrategy1 (i₀ : Fin 2) : Strategy1 where
  prob _ _ _ := match i₀ with | 0 => 1 | 1 => 0
  nonneg _ _ _ := by fin_cases i₀ <;> norm_num
  le_one _ _ _ := by fin_cases i₀ <;> norm_num

/-- Against prior `p = 0` (state `k = 0` surely), playing action `0` always guarantees `≥ 0`. -/
lemma totalPayoff_const0_zero (τ : Strategy2) (N : ℕ) :
    0 ≤ totalPayoff (constStrategy1 0) τ 0 N := by
  refine Finset.sum_nonneg fun t _ => ?_
  refine Finset.sum_nonneg fun h _ => ?_
  have h1 : ∀ t h, probHist (constStrategy1 0) τ 0 t h 1 = 0 := by
    intro t
    induction t with
    | zero => intro h; rfl
    | succ t ih => intro h; simp [probHist, ih]
  have h0 : 0 ≤ probHist (constStrategy1 0) τ 0 t h 0 :=
    probHist_nonneg (constStrategy1 0) τ (by norm_num) (by norm_num) t h 0
  have h1' : probHist (constStrategy1 0) τ 0 t h 1 = 0 := h1 t h
  simp only [Fin.sum_univ_two, h1', zero_mul, add_zero, actProb, A]
  change 0 ≤ probHist (constStrategy1 0) τ 0 t h 0 * 1 * τ.prob t h * 1 +
    probHist (constStrategy1 0) τ 0 t h 0 * 1 * (1 - τ.prob t h) * 0 +
    (probHist (constStrategy1 0) τ 0 t h 0 * (1 - 1) * τ.prob t h * 0 +
     probHist (constStrategy1 0) τ 0 t h 0 * (1 - 1) * (1 - τ.prob t h) * -(1 / 2))
  nlinarith [h0, τ.nonneg t h]

/-- Lower bound for `N ≥ 1`: Player 1 has a behavioral strategy guaranteeing at least
`f_N(p) = min(((2^N - 1)/2^N) * p, 1 - p)` against every behavioral strategy `τ` of Player 2. -/
theorem lower_bound : ∀ (N : ℕ), 1 ≤ N → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    ∃ σ : Strategy1, ∀ τ : Strategy2, lowerBoundFn N p ≤ totalPayoff σ τ p N := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero =>
      -- Base case: 1-stage game. Reveal k completely: i_0 = k.
      intro p hp0 hp1
      let x0 : Fin 2 → ℝ := fun k => match k with | 0 => 1 | 1 => 0
      have hx0 : ∀ k, 0 ≤ x0 k := fun k => by fin_cases k <;> norm_num
      have hx1 : ∀ k, x0 k ≤ 1 := fun k => by fin_cases k <;> norm_num
      refine ⟨consStrategy1 x0 hx0 hx1 (fun _ => constStrategy1 0), fun τ => ?_⟩
      have huniq : ∀ h : Hist 0, h = Fin.elim0 := fun h => Subsingleton.elim h Fin.elim0
      have hy0 : 0 ≤ τ.prob 0 Fin.elim0 := τ.nonneg 0 Fin.elim0
      have hy1 : τ.prob 0 Fin.elim0 ≤ 1 := τ.le_one 0 Fin.elim0
      have htot : totalPayoff (consStrategy1 x0 hx0 hx1 (fun _ => constStrategy1 0)) τ p (0 + 1) =
          τ.prob 0 Fin.elim0 * (1 - p) + (1 - τ.prob 0 Fin.elim0) * ((1 / 2 : ℝ) * p) := by
        unfold totalPayoff
        rw [Finset.sum_range_one]
        unfold stagePayoff
        simp only [Fin.sum_univ_two, probHist, consStrategy1, x0, actProb, A]
        simp only [huniq, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
        ring
      rw [htot]
      have hfl : lowerBoundFn (0 + 1) p = min ((1 / 2 : ℝ) * p) (1 - p) := by
        unfold lowerBoundFn; norm_num
      rw [hfl]
      have h1 : min ((1 / 2 : ℝ) * p) (1 - p) ≤ 1 - p := min_le_right _ _
      have h2 : min ((1 / 2 : ℝ) * p) (1 - p) ≤ (1 / 2 : ℝ) * p := min_le_left _ _
      nlinarith
    | succ M =>
      -- Inductive step from N = M + 1 to N + 1 = M + 2.
      set K := M + 1
      have hK : 1 ≤ K := by omega
      have ihK := ih hK
      intro p hp0 hp1
      set qK := qThresh K
      have hqK_pos : 0 < qK := qThresh_pos K
      have hqK_lt1 : qK < 1 := qThresh_lt_one hK
      by_cases hp_zero : p = 0
      · -- Case p = 0: f_{K+1}(0) = 0, guaranteed by playing action 0 always.
        subst hp_zero
        refine ⟨constStrategy1 0, fun τ => ?_⟩
        have hfl : lowerBoundFn (K + 1) 0 = 0 := by simp [lowerBoundFn]
        rw [hfl]
        exact totalPayoff_const0_zero τ (K + 1)
      · by_cases hp_ge : qK ≤ p
        · -- Case p ≥ q_K: play a non-revealing optimal action at stage 0 (leaving posterior p
          -- unchanged and securing stage-0 payoff ≥ 0), then follow the K-stage strategy σK.
          obtain ⟨σK, hσK⟩ := ihK p hp0 hp1
          let a_nr : ℝ := if p ≤ 1 / 2 then 1 else 0
          let x0 : Fin 2 → ℝ := fun _ => a_nr
          have hx0 : ∀ k, 0 ≤ x0 k := fun _ => by dsimp [x0, a_nr]; split_ifs <;> norm_num
          have hx1 : ∀ k, x0 k ≤ 1 := fun _ => by dsimp [x0, a_nr]; split_ifs <;> norm_num
          let cont : Fin 2 → Strategy1 := fun _ => σK
          let σ_ext : Strategy1 := consStrategy1 x0 hx0 hx1 cont
          refine ⟨σ_ext, fun τ => ?_⟩
          let q : Fin 2 → ℝ := fun _ => p
          let c : Fin 2 → ℝ := fun i => actProb a_nr i
          have hw : ∀ i₀ k, (match k with | 0 => 1 - p | 1 => p) * actProb (x0 k) i₀ =
              c i₀ * (match k with | 0 => 1 - q i₀ | 1 => q i₀) := by
            intro i₀ k
            dsimp [x0, c, q]
            ring
          rw [totalPayoff_cons x0 hx0 hx1 cont τ p q c hw K]
          have hstage0 : 0 ≤ stagePayoff σ_ext τ p 0 := by
            have huniq : ∀ h : Hist 0, h = Fin.elim0 := fun h => Subsingleton.elim h Fin.elim0
            simp only [stagePayoff, Fin.sum_univ_two, probHist,
              σ_ext, consStrategy1, x0, a_nr, actProb, A]
            simp only [huniq, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
            have hy0 : 0 ≤ τ.prob 0 Fin.elim0 := τ.nonneg 0 Fin.elim0
            have hy1 : τ.prob 0 Fin.elim0 ≤ 1 := τ.le_one 0 Fin.elim0
            split_ifs with hhalf <;> nlinarith
          have hge1 : 1 - p ≤ lowerBoundFn K p := by
            unfold lowerBoundFn
            apply le_min _ le_rfl
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
            have h2eq : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by ring
            have hden : (0 : ℝ) < (2 : ℝ) ^ (K + 1) - 1 := by
              have : (1 : ℝ) < (2 : ℝ) ^ (K + 1) :=
                one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
              linarith
            have hq : qK ≤ p := hp_ge
            unfold qK qThresh at hq
            have hmul : (2 : ℝ) ^ K ≤ p * ((2 : ℝ) ^ (K + 1) - 1) :=
              (div_le_iff₀ hden).mp hq
            have hgoal : (1 - p) * (2 : ℝ) ^ K ≤ ((2 : ℝ) ^ K - 1) * p := by nlinarith
            rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
            linarith
          have hrem : 1 - p ≤
              ∑ i₀ : Fin 2, ∑ j₀ : Fin 2,
                c i₀ * actProb (τ.prob 0 Fin.elim0) j₀ *
                  totalPayoff (cont i₀) (tailStrategy2 τ (i₀, j₀)) (q i₀) K := by
            have hy0 : 0 ≤ τ.prob 0 Fin.elim0 := τ.nonneg 0 Fin.elim0
            have hy1 : τ.prob 0 Fin.elim0 ≤ 1 := τ.le_one 0 Fin.elim0
            have hstep :
                ∑ i₀ : Fin 2, ∑ j₀ : Fin 2,
                  c i₀ * actProb (τ.prob 0 Fin.elim0) j₀ * (1 - p) ≤
                ∑ i₀ : Fin 2, ∑ j₀ : Fin 2,
                  c i₀ * actProb (τ.prob 0 Fin.elim0) j₀ *
                    totalPayoff (cont i₀) (tailStrategy2 τ (i₀, j₀)) (q i₀) K := by
              refine Finset.sum_le_sum fun i₀ _ => ?_
              refine Finset.sum_le_sum fun j₀ _ => ?_
              apply mul_le_mul_of_nonneg_left
              · exact le_trans hge1 (hσK (tailStrategy2 τ (i₀, j₀)))
              · exact mul_nonneg (actProb_nonneg (hx0 0) (hx1 0) i₀)
                  (actProb_nonneg hy0 hy1 j₀)
            have hsum1 :
                ∑ i₀ : Fin 2, ∑ j₀ : Fin 2,
                  c i₀ * actProb (τ.prob 0 Fin.elim0) j₀ * (1 - p) = 1 - p := by
              simp only [Fin.sum_univ_two, c, actProb]
              ring
            linarith
          have hge2 : lowerBoundFn (K + 1) p ≤ 1 - p := min_le_right _ _
          linarith [hstage0, hrem, hge2]
        · -- Case 0 < p < q_K: split to (0, q_K) at stage 0!
          push_neg at hp_ge
          have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
          have hden_pos : 0 < qK * (1 - p) := mul_pos hqK_pos (by linarith)
          let α0 : ℝ := p * (1 - qK) / (qK * (1 - p))
          have hα0_pos : 0 < α0 := div_pos (mul_pos hp_pos (by linarith)) hden_pos
          have hα0_lt1 : α0 < 1 := by
            rw [div_lt_one hden_pos]
            nlinarith
          let x0 : Fin 2 → ℝ := fun k => match k with | 0 => 1 - α0 | 1 => 0
          have hx0 : ∀ k, 0 ≤ x0 k := fun k => by fin_cases k <;> simp [x0] <;> linarith
          have hx1 : ∀ k, x0 k ≤ 1 := fun k => by fin_cases k <;> simp [x0] <;> linarith
          obtain ⟨σq, hσq⟩ := ihK qK hqK_pos.le hqK_lt1.le
          let cont : Fin 2 → Strategy1 := fun i => match i with
            | 0 => constStrategy1 0
            | 1 => σq
          let σ_new : Strategy1 := consStrategy1 x0 hx0 hx1 cont
          refine ⟨σ_new, fun τ => ?_⟩
          let q : Fin 2 → ℝ := fun i => match i with | 0 => 0 | 1 => qK
          let c : Fin 2 → ℝ := fun i => match i with | 0 => 1 - p / qK | 1 => p / qK
          have hw : ∀ i₀ k, (match k with | 0 => 1 - p | 1 => p) * actProb (x0 k) i₀ =
              c i₀ * (match k with | 0 => 1 - q i₀ | 1 => q i₀) := by
            intro i₀ k
            have hne1 : 1 - p ≠ 0 := by linarith
            have hneq : qK ≠ 0 := hqK_pos.ne'
            fin_cases i₀ <;> fin_cases k <;>
              dsimp only [x0, actProb, c, q, α0] <;> field_simp <;> ring
          rw [totalPayoff_cons x0 hx0 hx1 cont τ p q c hw K]
          have hstage0 : stagePayoff σ_new τ p 0 =
              τ.prob 0 Fin.elim0 * (1 - p / qK) +
              (1 - τ.prob 0 Fin.elim0) * (p / (2 * qK) * (2 * qK - 1)) := by
            have hne1 : 1 - p ≠ 0 := by linarith
            have hneq : qK ≠ 0 := hqK_pos.ne'
            have huniq : ∀ h : Hist 0, h = Fin.elim0 := fun h => Subsingleton.elim h Fin.elim0
            simp only [stagePayoff, Fin.sum_univ_two, probHist,
              σ_new, consStrategy1, x0, actProb, A, α0]
            simp only [huniq, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
            field_simp
            ring
          have hrem : p / qK * (1 - qK) ≤
              ∑ i₀ : Fin 2, ∑ j₀ : Fin 2,
                c i₀ * actProb (τ.prob 0 Fin.elim0) j₀ *
                  totalPayoff (cont i₀) (tailStrategy2 τ (i₀, j₀)) (q i₀) K := by
            simp only [Fin.sum_univ_two, c, q, cont]
            have hy0 : 0 ≤ τ.prob 0 Fin.elim0 := τ.nonneg 0 Fin.elim0
            have hy1 : τ.prob 0 Fin.elim0 ≤ 1 := τ.le_one 0 Fin.elim0
            have hc0 : 0 ≤ 1 - p / qK := by
              rw [sub_nonneg, div_le_one hqK_pos]; exact hp_ge.le
            have hc1 : 0 ≤ p / qK := div_nonneg hp_pos.le hqK_pos.le
            have ht00 := totalPayoff_const0_zero (tailStrategy2 τ (0, 0)) K
            have ht01 := totalPayoff_const0_zero (tailStrategy2 τ (0, 1)) K
            have hfq : lowerBoundFn K qK = 1 - qK := by
              unfold lowerBoundFn
              apply min_eq_right
              unfold qK qThresh
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
              have h2gt : (1 : ℝ) < (2 : ℝ) ^ (K + 1) :=
                one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
              have h2eq : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by ring
              have hden : (0 : ℝ) < (2 : ℝ) ^ (K + 1) - 1 := by linarith
              field_simp
              linarith
            have hq0 := hσq (tailStrategy2 τ (1, 0))
            have hq1 := hσq (tailStrategy2 τ (1, 1))
            rw [hfq] at hq0 hq1
            simp only [actProb]
            have t1 : 0 ≤ (1 - p / qK) * τ.prob 0 Fin.elim0 *
                totalPayoff (constStrategy1 0) (tailStrategy2 τ (0, 0)) 0 K :=
              mul_nonneg (mul_nonneg hc0 hy0) ht00
            have t2 : 0 ≤ (1 - p / qK) * (1 - τ.prob 0 Fin.elim0) *
                totalPayoff (constStrategy1 0) (tailStrategy2 τ (0, 1)) 0 K :=
              mul_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hy1)) ht01
            have t3 : p / qK * τ.prob 0 Fin.elim0 * (1 - qK) ≤
                p / qK * τ.prob 0 Fin.elim0 *
                  totalPayoff σq (tailStrategy2 τ (1, 0)) qK K :=
              mul_le_mul_of_nonneg_left hq0 (mul_nonneg hc1 hy0)
            have t4 : p / qK * (1 - τ.prob 0 Fin.elim0) * (1 - qK) ≤
                p / qK * (1 - τ.prob 0 Fin.elim0) *
                  totalPayoff σq (tailStrategy2 τ (1, 1)) qK K :=
              mul_le_mul_of_nonneg_left hq1 (mul_nonneg hc1 (sub_nonneg.mpr hy1))
            linarith
          have hlow_eq : p / (2 * qK) = ((2 : ℝ) ^ (K + 1) - 1) / (2 : ℝ) ^ (K + 1) * p := by
            unfold qK qThresh
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
            have h2eq : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by ring
            have hden : (0 : ℝ) < (2 : ℝ) ^ (K + 1) - 1 := by
              have : (1 : ℝ) < (2 : ℝ) ^ (K + 1) :=
                one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
              linarith
            field_simp
            ring
          have hcomb : lowerBoundFn (K + 1) p ≤
              τ.prob 0 Fin.elim0 * (1 - p / qK) +
              (1 - τ.prob 0 Fin.elim0) * (p / (2 * qK) * (2 * qK - 1)) +
              p / qK * (1 - qK) := by
            unfold lowerBoundFn
            rw [← hlow_eq]
            have hneq : qK ≠ 0 := hqK_pos.ne'
            have h1 : 1 - p / qK + p / qK * (1 - qK) = 1 - p := by field_simp; ring
            have h2 : p / (2 * qK) * (2 * qK - 1) + p / qK * (1 - qK) = p / (2 * qK) := by
              field_simp; ring
            have hy0 : 0 ≤ τ.prob 0 Fin.elim0 := τ.nonneg 0 Fin.elim0
            have hy1 : τ.prob 0 Fin.elim0 ≤ 1 := τ.le_one 0 Fin.elim0
            have hml : min (p / (2 * qK)) (1 - p) ≤ p / (2 * qK) := min_le_left _ _
            have hmr : min (p / (2 * qK)) (1 - p) ≤ 1 - p := min_le_right _ _
            nlinarith
          linarith [hstage0, hrem, hcomb]

/-! ## Non-existence of optimal strategies for Player 1 in `Γ_∞(p)` -/

/-- Exact convergence rate: `0 ≤ min p (1 - p) - lowerBoundFn N p ≤ p / 2^N`,
which together with `upper_bound` and `lower_bound` shows `V_N(p) → V_∞(p) = min p (1 - p)`
uniformly and exponentially fast on `[0, 1]`. -/
theorem gap_to_limit {p : ℝ} (hp0 : 0 ≤ p) (N : ℕ) :
    0 ≤ min p (1 - p) - lowerBoundFn N p ∧
    min p (1 - p) - lowerBoundFn N p ≤ p / (2 : ℝ) ^ N := by
  unfold lowerBoundFn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1 : ((2 : ℝ) ^ N - 1) / (2 : ℝ) ^ N * p = p - p / (2 : ℝ) ^ N := by field_simp
  rw [h1]
  have hp2 : 0 ≤ p / (2 : ℝ) ^ N := div_nonneg hp0 h2pos.le
  constructor
  · have : min (p - p / (2 : ℝ) ^ N) (1 - p) ≤ min p (1 - p) :=
      min_le_min_right (1 - p) (by linarith)
    linarith
  · rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      have : p - p / (2 : ℝ) ^ N ≤ min (p - p / (2 : ℝ) ^ N) (1 - p) →
          min p (1 - p) - min (p - p / (2 : ℝ) ^ N) (1 - p) ≤ p / (2 : ℝ) ^ N := by
        intro _; rw [min_eq_left h]; linarith
      have hle : p - p / (2 : ℝ) ^ N ≤ 1 - p := by linarith
      rw [min_eq_left hle]; linarith
    · rw [min_eq_right h]
      rcases le_total (p - p / (2 : ℝ) ^ N) (1 - p) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith

/-- **Main theorem (non-existence of optimal strategy for Player 1 in `Γ_∞(p)`):**
For every prior `p ∈ (0, 1/2]` and every behavioral strategy `σ` of Player 1,
there exist a behavioral strategy `τ` of Player 2, a stage `N₀ : ℕ`, and a strictly
positive constant `δ > 0` such that for ALL `N ≥ N₀`,
`totalPayoff σ τ p N ≤ min p (1 - p) - δ`.

In particular, `liminf_{N → ∞} G_N(σ, τ) ≤ limsup_{N → ∞} G_N(σ, τ) ≤ V_∞(p) - δ < V_∞(p)`,
so Player 1 has no optimal strategy in `Γ_∞(p)` for any `p ∈ (0, 1/2]`. -/
theorem no_optimal_strategy1_gamma_inf {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (σ : Strategy1) :
    ∃ (τ : Strategy2) (N₀ : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ N : ℕ, N₀ ≤ N → totalPayoff σ τ p N ≤ min p (1 - p) - δ := by
  have hp1 : p ≤ 1 := by linarith
  refine ⟨brStrat σ p, ?_⟩
  by_cases hdef : ∃ t : ℕ, 0 < deficit σ p t
  · -- Case 1: Positive deficit occurs at some stage t.
    obtain ⟨t, ht⟩ := hdef
    refine ⟨t + 1, (1 / 2 : ℝ) * deficit σ p t, by linarith, fun N hN => ?_⟩
    have hsum_ge : deficit σ p t ≤ ∑ s ∈ Finset.range N, deficit σ p s :=
      Finset.single_le_sum (fun s _ => deficit_nonneg σ p s) (Finset.mem_range.mpr (by omega))
    linarith [totalPayoff_brStrat_le σ hp0.le hp1 N]
  · -- Case 2: Zero deficit at every stage t. Then the posterior never crosses above 1/2,
    -- so every stage payoff against brStrat σ p is ≤ 0.
    push_neg at hdef
    have hzero : ∀ t : ℕ, deficit σ p t = 0 := fun t =>
      le_antisymm (hdef t) (deficit_nonneg σ p t)
    have hstay : ∀ t (h : Hist t),
        probHist σ (brStrat σ p) p t h 1 ≤ probHist σ (brStrat σ p) p t h 0 := by
      intro t
      induction t with
      | zero => intro h; simp [probHist]; linarith
      | succ t ih =>
        intro h
        have hprev := ih (Fin.init h)
        have hterm_zero :
            max (post1 σ (brStrat σ p) p t (Fin.init h) 1 0 -
                 post1 σ (brStrat σ p) p t (Fin.init h) 0 0) 0 +
            max (post1 σ (brStrat σ p) p t (Fin.init h) 1 1 -
                 post1 σ (brStrat σ p) p t (Fin.init h) 0 1) 0 = 0 := by
          have hle := Finset.single_le_sum
            (f := fun h' : Hist t =>
              if probHist σ (brStrat σ p) p t h' 1 ≤ probHist σ (brStrat σ p) p t h' 0 then
                max (post1 σ (brStrat σ p) p t h' 1 0 - post1 σ (brStrat σ p) p t h' 0 0) 0 +
                max (post1 σ (brStrat σ p) p t h' 1 1 - post1 σ (brStrat σ p) p t h' 0 1) 0
              else 0)
            (fun h' _ => by
              split_ifs
              · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
              · exact le_rfl)
            (Finset.mem_univ (Fin.init h))
          rw [if_pos hprev] at hle
          have hnn : 0 ≤
              max (post1 σ (brStrat σ p) p t (Fin.init h) 1 0 -
                   post1 σ (brStrat σ p) p t (Fin.init h) 0 0) 0 +
              max (post1 σ (brStrat σ p) p t (Fin.init h) 1 1 -
                   post1 σ (brStrat σ p) p t (Fin.init h) 0 1) 0 :=
            add_nonneg (le_max_right _ _) (le_max_right _ _)
          have hsum0 : deficit σ p t = 0 := hzero t
          unfold deficit at hsum0
          linarith
        have h0 : post1 σ (brStrat σ p) p t (Fin.init h) 1 0 ≤
                  post1 σ (brStrat σ p) p t (Fin.init h) 0 0 := by
          have := le_max_left (post1 σ (brStrat σ p) p t (Fin.init h) 1 0 -
                               post1 σ (brStrat σ p) p t (Fin.init h) 0 0) 0
          have := le_max_right (post1 σ (brStrat σ p) p t (Fin.init h) 1 1 -
                                post1 σ (brStrat σ p) p t (Fin.init h) 0 1) 0
          linarith
        have h1 : post1 σ (brStrat σ p) p t (Fin.init h) 1 1 ≤
                  post1 σ (brStrat σ p) p t (Fin.init h) 0 1 := by
          have := le_max_right (post1 σ (brStrat σ p) p t (Fin.init h) 1 0 -
                                post1 σ (brStrat σ p) p t (Fin.init h) 0 0) 0
          have := le_max_left (post1 σ (brStrat σ p) p t (Fin.init h) 1 1 -
                               post1 σ (brStrat σ p) p t (Fin.init h) 0 1) 0
          linarith
        have hu : post1 σ (brStrat σ p) p t (Fin.init h) 1 (h (Fin.last t)).1 ≤
                  post1 σ (brStrat σ p) p t (Fin.init h) 0 (h (Fin.last t)).1 := by
          cases hi : (h (Fin.last t)).1 using Fin.cases with
          | zero => exact h0
          | succ s => fin_cases s; exact h1
        have hj : 0 ≤ actProb ((brStrat σ p).prob t (Fin.init h)) (h (Fin.last t)).2 :=
          actProb_nonneg ((brStrat σ p).nonneg _ _) ((brStrat σ p).le_one _ _) _
        simp only [probHist]
        exact mul_le_mul_of_nonneg_right hu hj
    refine ⟨0, p, hp0, fun N _ => ?_⟩
    have hstage_le : ∀ t, stagePayoff σ (brStrat σ p) p t ≤ 0 := by
      intro t
      unfold stagePayoff
      refine Finset.sum_nonpos fun h _ => ?_
      rw [stagePayoff_at_hist]
      have hbr := stagePayoff_brStrat_le_min σ p t h
      have hprev := hstay t h
      have hterm_zero :
          max (post1 σ (brStrat σ p) p t h 1 0 - post1 σ (brStrat σ p) p t h 0 0) 0 +
          max (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0 = 0 := by
        have hle := Finset.single_le_sum
          (f := fun h' : Hist t =>
            if probHist σ (brStrat σ p) p t h' 1 ≤ probHist σ (brStrat σ p) p t h' 0 then
              max (post1 σ (brStrat σ p) p t h' 1 0 - post1 σ (brStrat σ p) p t h' 0 0) 0 +
              max (post1 σ (brStrat σ p) p t h' 1 1 - post1 σ (brStrat σ p) p t h' 0 1) 0
            else 0)
          (fun h' _ => by
            split_ifs
            · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
            · exact le_rfl)
          (Finset.mem_univ h)
        rw [if_pos hprev] at hle
        have hnn : 0 ≤
            max (post1 σ (brStrat σ p) p t h 1 0 - post1 σ (brStrat σ p) p t h 0 0) 0 +
            max (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0 :=
          add_nonneg (le_max_right _ _) (le_max_right _ _)
        have hsum0 : deficit σ p t = 0 := hzero t
        unfold deficit at hsum0
        linarith
      have hb1 : max (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0 = 0 := by
        have := le_max_right (post1 σ (brStrat σ p) p t h 1 0 - post1 σ (brStrat σ p) p t h 0 0) 0
        have := le_max_right (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0
        linarith
      have hmin_le : min (max (post1 σ (brStrat σ p) p t h 0 0 - post1 σ (brStrat σ p) p t h 1 0) 0)
          ((1 / 2 : ℝ) * max (post1 σ (brStrat σ p) p t h 1 1 - post1 σ (brStrat σ p) p t h 0 1) 0)
          ≤ 0 :=
        le_trans (min_le_right _ _) (by rw [hb1]; norm_num)
      linarith
    have htot_le : totalPayoff σ (brStrat σ p) p N ≤ 0 :=
      Finset.sum_nonpos fun t _ => hstage_le t
    rw [min_eq_left (by linarith)]
    linarith

/-- Bundled final statement directly about the game `A`:
1. `A` is almost-fair and piecewise (with rational entries, `|I| = |J| = |K| = 2`).
2. `V_N(p)` is sandwiched between `min(((2^N - 1)/2^N) * p, 1 - p)` and `min p (1 - p)`
   for every `N ≥ 1` and `p ∈ [0, 1]`, so `V_∞(p) = min p (1 - p)`.
3. For every `p ∈ (0, 1/2]`, Player 1 has no optimal strategy in `Γ_∞(p)`. -/
theorem sandomirskiy_ex12_no_optimal_strategy1 :
    isAlmostFair A ∧
    isPiecewise A ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (∀ σ : Strategy1, ∃ τ : Strategy2, ∀ N : ℕ, totalPayoff σ τ p N ≤ min p (1 - p)) ∧
      (∀ N : ℕ, 1 ≤ N → ∃ σ : Strategy1, ∀ τ : Strategy2,
        lowerBoundFn N p ≤ totalPayoff σ τ p N) ∧
      (∀ N : ℕ, 0 ≤ min p (1 - p) - lowerBoundFn N p ∧
        min p (1 - p) - lowerBoundFn N p ≤ p / (2 : ℝ) ^ N)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
      ∀ σ : Strategy1, ∃ (τ : Strategy2) (N₀ : ℕ) (δ : ℝ), 0 < δ ∧
        ∀ N : ℕ, N₀ ≤ N → totalPayoff σ τ p N ≤ min p (1 - p) - δ) :=
  ⟨A_isAlmostFair, A_isPiecewise,
   fun _ hp0 hp1 =>
     ⟨fun σ => upper_bound σ hp0 hp1,
      fun N hN => lower_bound N hN _ hp0 hp1,
      fun N => gap_to_limit hp0 N⟩,
   fun _ hp0 hp_half σ => no_optimal_strategy1_gamma_inf hp0 hp_half σ⟩

end SandomirskiyEx12

#print axioms SandomirskiyEx12.sandomirskiy_ex12_no_optimal_strategy1

