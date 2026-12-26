import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Monotone.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# An almost-fair repeated zero-sum game with incomplete information
# whose value grows to infinity strictly slower than √N

Answers the open question in Fedor Sandomirskiy,
*"On repeated zero-sum games with incomplete information and asymptotically bounded values"*,
arXiv:1509.01727v2 (12 Sep 2016) / *Dynamic Games and Applications* 8(1), 180–198 (2018),
Section 5, bullet 3, p. 18:

> "The role of uniqueness assumption in Theorem 2.2 should be clarified. For example,
> are there any almost-fair games with V_N growing to infinity but slower than √N ?"

**Answer: YES.** We construct an explicit finite repeated zero-sum game with one-sided
incomplete information (`|I| = 4`, `|J| = 3`, `|K| = 2`, integer payoffs in `{-2, -1, 0, 1}`):

    A^0 = [[0, -1,  0],     A^1 = [[ 1,  0,  1],
           [0,  1, -1],            [-1,  0, -2],
           [0,  0,  1],            [ 0, -1,  1],
           [0,  0,  0]]            [ 0,  0,  0]]

For every prior `p ∈ (0, 1)`:
- The non-revealing one-stage game `A^p = (1 - p) A^0 + p A^1` has value `0` (**almost-fair**).
- The value `V_N(p)` of the N-stage repeated game with non-normalized sum of stage payoffs
  satisfies:
  - `V_N(p) ≤ 8 * log N + 26` for all `N ≥ 1` and all `p ∈ [0, 1]`,
  - `c(p) * log (N - 1) - 1 ≤ V_N(p)` for all `N ≥ 2` and all `p ∈ (0, 1)` (with explicit `c(p) > 0`),
  - hence `V_N(p) → +∞` and `V_N(p) / √N → 0` as `N → ∞`.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace SandomirskiySubsqrt

/-! ## 1. Game definition (Sandomirskiy 2016, Section 1.1) -/

/-- Player 1 (informed player) has 4 actions `I = {0, 1, 2, 3}`. -/
abbrev Action1 := Fin 4

/-- Player 2 (uninformed player) has 3 actions `J = {0, 1, 2}`. -/
abbrev Action2 := Fin 3

/-- The state space has 2 states `K = {0, 1}`. -/
abbrev State := Fin 2

/-- Stage payoff matrices `A^0` and `A^1` with integer entries in `{-2, -1, 0, 1}`. -/
def A : State → Action1 → Action2 → ℝ
  | 0, 0, 0 => 0  | 0, 0, 1 => -1 | 0, 0, 2 => 0
  | 0, 1, 0 => 0  | 0, 1, 1 => 1  | 0, 1, 2 => -1
  | 0, 2, 0 => 0  | 0, 2, 1 => 0  | 0, 2, 2 => 1
  | 0, 3, 0 => 0  | 0, 3, 1 => 0  | 0, 3, 2 => 0
  | 1, 0, 0 => 1  | 1, 0, 1 => 0  | 1, 0, 2 => 1
  | 1, 1, 0 => -1 | 1, 1, 1 => 0  | 1, 1, 2 => -2
  | 1, 2, 0 => 0  | 1, 2, 1 => -1 | 1, 2, 2 => 1
  | 1, 3, 0 => 0  | 1, 3, 1 => 0  | 1, 3, 2 => 0

/-- A probability distribution over a finite type `α`. -/
structure Prob (α : Type*) [Fintype α] where
  val : α → ℝ
  nonneg : ∀ a, 0 ≤ val a
  sum_eq_one : ∑ a, val a = 1

/-- Non-revealing expected stage payoff matrix `A^p = (1 - p) A^0 + p A^1`. -/
def Ap (p : ℝ) (i : Action1) (j : Action2) : ℝ :=
  (1 - p) * A 0 i j + p * A 1 i j

/-- Explicit evaluation of `(A^p y)_i` for `y = (y_0, y_1, y_2) ∈ Δ(J)`. -/
lemma Ap_dot (p : ℝ) (y : Prob Action2) (i : Action1) :
    ∑ j : Action2, y.val j * Ap p i j =
      match i with
      | 0 => p - y.val 1
      | 1 => y.val 1 - y.val 2 - p
      | 2 => y.val 2 - p * y.val 1
      | 3 => 0 := by
  have hy : y.val 0 + y.val 1 + y.val 2 = 1 := by
    have := y.sum_eq_one
    simpa [Fin.sum_univ_three] using this
  fin_cases i
  · simp only [Fin.sum_univ_three, Ap, A]
    have : y.val 0 * ((1 - p) * 0 + p * 1) + y.val 1 * ((1 - p) * (-1) + p * 0) +
        y.val 2 * ((1 - p) * 0 + p * 1) = p * (y.val 0 + y.val 1 + y.val 2) - y.val 1 := by ring
    rw [this, hy]; ring
  · simp only [Fin.sum_univ_three, Ap, A]
    have : y.val 0 * ((1 - p) * 0 + p * (-1)) + y.val 1 * ((1 - p) * 1 + p * 0) +
        y.val 2 * ((1 - p) * (-1) + p * (-2)) =
        y.val 1 - y.val 2 - p * (y.val 0 + y.val 1 + y.val 2) := by ring
    rw [this, hy]; ring
  · simp only [Fin.sum_univ_three, Ap, A]; ring
  · simp only [Fin.sum_univ_three, Ap, A]; ring

/-- **Almost-fairness:** For every `p ∈ [0, 1]`, the non-revealing one-stage game `Γ_1^{NR}(p)`
has value `0`: Player 1 guarantees at least `0` by playing action `3`, and Player 2 guarantees
at most `0` by playing `(1 - p, p, 0)`. -/
theorem almost_fair (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∃ x : Prob Action1, ∀ j : Action2, 0 ≤ ∑ i : Action1, x.val i * Ap p i j) ∧
    (∃ y : Prob Action2, ∀ i : Action1, ∑ j : Action2, y.val j * Ap p i j ≤ 0) := by
  constructor
  · refine ⟨⟨fun i => if i = 3 then 1 else 0, ?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp
    · simp
    · intro j; fin_cases j <;> simp [Ap, A]
  · refine ⟨⟨fun j => match j with | 0 => 1 - p | 1 => p | 2 => 0, ?_, ?_⟩, ?_⟩
    · intro j; fin_cases j <;> dsimp <;> linarith
    · simp [Fin.sum_univ_three]
    · intro i
      rw [Ap_dot]
      fin_cases i <;> dsimp <;> nlinarith

/-! ## 2. Repeated game `Γ_N(p)` with behavioral strategies -/

/-- Public action history of length `n`. -/
abbrev Hist (n : ℕ) := Fin n → Action1 × Action2

/-- Behavioral strategy of Player 1 (informed): at stage `n`, chooses a distribution on `I`
given the public history `h_n` and the state `k`. -/
abbrev Strat1 (N : ℕ) := (n : Fin N) → Hist n.val → State → Prob Action1

/-- Behavioral strategy of Player 2 (uninformed): at stage `n`, chooses a distribution on `J`
given the public history `h_n` only. -/
abbrev Strat2 (N : ℕ) := (n : Fin N) → Hist n.val → Prob Action2

/-- Continuation strategy for Player 1 after observing stage-0 actions `(i, j)`. -/
def shift1 {N : ℕ} (σ : Strat1 (N + 1)) (i : Action1) (j : Action2) : Strat1 N :=
  fun n h k => σ n.succ (Fin.cons (i, j) h) k

/-- Continuation strategy for Player 2 after observing stage-0 actions `(i, j)`. -/
def shift2 {N : ℕ} (τ : Strat2 (N + 1)) (i : Action1) (j : Action2) : Strat2 N :=
  fun n h => τ n.succ (Fin.cons (i, j) h)

/-- Build an `(N + 1)`-stage strategy for Player 1 from a stage-0 choice and continuations. -/
def cons1 {N : ℕ} (s0 : State → Prob Action1) (cont : Action1 → Action2 → Strat1 N) :
    Strat1 (N + 1) :=
  fun n h k =>
    match n, h with
    | ⟨0, _⟩, _ => s0 k
    | ⟨m + 1, hm⟩, h =>
      cont (h ⟨0, Nat.zero_lt_succ m⟩).1 (h ⟨0, Nat.zero_lt_succ m⟩).2
        ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (Fin.tail h) k

/-- Build an `(N + 1)`-stage strategy for Player 2 from a stage-0 choice and continuations. -/
def cons2 {N : ℕ} (t0 : Prob Action2) (cont : Action1 → Action2 → Strat2 N) :
    Strat2 (N + 1) :=
  fun n h =>
    match n, h with
    | ⟨0, _⟩, _ => t0
    | ⟨m + 1, hm⟩, h =>
      cont (h ⟨0, Nat.zero_lt_succ m⟩).1 (h ⟨0, Nat.zero_lt_succ m⟩).2
        ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (Fin.tail h)

/-- Expected total (non-normalized) payoff `G_N(σ, τ)` in `Γ_N(p)`, computed by
Bayesian backward induction. Identical to `E[∑_{n=1}^N A^k_{i_n, j_n}]`. -/
def G : (N : ℕ) → ℝ → Strat1 N → Strat2 N → ℝ
  | 0, _, _, _ => 0
  | N + 1, p, σ, τ =>
    ∑ i : Action1, ∑ j : Action2,
      let q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
      let q1 := p * (σ 0 Fin.elim0 1).val i
      let prob := q0 + q1
      let post := if prob = 0 then p else q1 / prob
      (τ 0 Fin.elim0).val j *
        ((q0 * A 0 i j + q1 * A 1 i j) + prob * G N post (shift1 σ i j) (shift2 τ i j))

lemma shift1_cons1 {N : ℕ} (s0 : State → Prob Action1) (cont : Action1 → Action2 → Strat1 N)
    (i : Action1) (j : Action2) :
    shift1 (cons1 s0 cont) i j = cont i j := by
  funext ⟨m, hm⟩ h k
  simp [shift1, cons1, Fin.succ, Fin.cons_zero, Fin.tail_cons]

lemma shift2_cons2 {N : ℕ} (t0 : Prob Action2) (cont : Action1 → Action2 → Strat2 N)
    (i : Action1) (j : Action2) :
    shift2 (cons2 t0 cont) i j = cont i j := by
  funext ⟨m, hm⟩ h
  simp [shift2, cons2, Fin.succ, Fin.cons_zero, Fin.tail_cons]

lemma G_succ_eq {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : Strat1 (N + 1)) (τ : Strat2 (N + 1)) :
    G (N + 1) p σ τ =
      ∑ i : Action1,
        let q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
        let q1 := p * (σ 0 Fin.elim0 1).val i
        let prob := q0 + q1
        let post := if prob = 0 then p else q1 / prob
        prob * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap post i j) +
        prob * (∑ j : Action2, (τ 0 Fin.elim0).val j * G N post (shift1 σ i j) (shift2 τ i j)) := by
  simp only [G]
  refine Finset.sum_congr rfl fun i _ => ?_
  set q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
  set q1 := p * (σ 0 Fin.elim0 1).val i
  set prob := q0 + q1
  set post := if prob = 0 then p else q1 / prob
  have hq0_nn : 0 ≤ q0 := mul_nonneg (by linarith) ((σ 0 Fin.elim0 0).nonneg i)
  have hq1_nn : 0 ≤ q1 := mul_nonneg hp0 ((σ 0 Fin.elim0 1).nonneg i)
  have hstage : ∀ j : Action2, q0 * A 0 i j + q1 * A 1 i j = prob * Ap post i j := by
    intro j
    by_cases hp : prob = 0
    · have h0 : q0 = 0 := by linarith
      have h1 : q1 = 0 := by linarith
      simp [hp, h0, h1]
    · simp only [post, hp, ↓reduceIte, Ap]
      field_simp [hp]
      ring
  calc ∑ j : Action2, (τ 0 Fin.elim0).val j *
          ((q0 * A 0 i j + q1 * A 1 i j) + prob * G N post (shift1 σ i j) (shift2 τ i j))
      = ∑ j : Action2, (prob * ((τ 0 Fin.elim0).val j * Ap post i j) +
          prob * ((τ 0 Fin.elim0).val j * G N post (shift1 σ i j) (shift2 τ i j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hstage j]; ring
    _ = prob * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap post i j) +
        prob * (∑ j : Action2, (τ 0 Fin.elim0).val j * G N post (shift1 σ i j) (shift2 τ i j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The maxmin value `V_N(p)` of the N-stage repeated game `Γ_N(p)`.
By von Neumann's minimax theorem / Kuhn's theorem (Sandomirskiy 2016, Section 1.1),
this coincides with the game value `V_N(p)`. -/
def gameValue (N : ℕ) (p : ℝ) : ℝ :=
  sSup { x : ℝ | ∃ σ : Strat1 N, ∀ τ : Strat2 N, x ≤ G N p σ τ }

/-- The constant strategy of Player 1 that always plays action `3` (zero payoff). -/
def zeroStrat1 (N : ℕ) : Strat1 N :=
  fun _ _ _ => ⟨fun i => if i = 3 then 1 else 0,
    fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_four]⟩

lemma G_zeroStrat1 (N : ℕ) (p : ℝ) (τ : Strat2 N) : G N p (zeroStrat1 N) τ = 0 := by
  induction N generalizing p with
  | zero => rfl
  | succ N ih =>
    simp only [G]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hshift : shift1 (zeroStrat1 (N + 1)) i j = zeroStrat1 N := rfl
    rw [hshift, ih]
    fin_cases i <;> fin_cases j <;> simp [zeroStrat1, A]

lemma zero_le_gameValue (N : ℕ) (p : ℝ)
    (hbdd : BddAbove { x : ℝ | ∃ σ : Strat1 N, ∀ τ : Strat2 N, x ≤ G N p σ τ }) :
    0 ≤ gameValue N p :=
  le_csSup hbdd ⟨zeroStrat1 N, fun τ => by rw [G_zeroStrat1]⟩

/-! ## 3. Upper bound: `V_N(p) ≤ 8 * log N + 26` for all `N ≥ 1`, `p ∈ [0, 1]` -/

/-- Concave cutoff-logarithm potential `h_ε(p)`. -/
def hEps (ε p : ℝ) : ℝ :=
  if p ≤ ε then p / ε else 1 + Real.log (p / ε)

/-- Derivative (slope) of `h_ε(p)`. -/
def hEps' (ε p : ℝ) : ℝ :=
  if p ≤ ε then 1 / ε else 1 / p

/-- Entropy potential `w(r) = -r log r` for `r > 0`, `0` for `r ≤ 0`. -/
def w (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else -r * Real.log r

/-- Derivative of `w(r)` for `r > 0` (set to `0` at `r ≤ 0`). -/
def w' (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else -1 - Real.log r

/-- Combined concave potential `H_ε(p) = 8 h_ε(p) + 16 w(1 - p)`. -/
def H (ε p : ℝ) : ℝ := 8 * hEps ε p + 16 * w (1 - p)

/-- Tangent slope of `H_ε` at `p`. -/
def H' (ε p : ℝ) : ℝ := 8 * hEps' ε p - 16 * w' (1 - p)

lemma hEps_nonneg {ε p : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p) : 0 ≤ hEps ε p := by
  unfold hEps
  split_ifs with h
  · positivity
  · push_neg at h
    have : 1 ≤ p / ε := (one_le_div hε).2 (le_of_lt h)
    linarith [Real.log_nonneg this]

lemma hEps_le {ε p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hp1 : p ≤ 1) :
    hEps ε p ≤ 1 + Real.log (1 / ε) := by
  unfold hEps
  split_ifs with h
  · have h1 : p / ε ≤ 1 := (div_le_one hε).2 h
    have h2 : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    linarith [Real.log_nonneg h2]
  · push_neg at h
    have hpos : 0 < p / ε := div_pos (lt_trans hε h) hε
    have hle : p / ε ≤ 1 / ε := div_le_div_of_nonneg_right hp1 (le_of_lt hε)
    linarith [Real.log_le_log hpos hle]

lemma w_nonneg {r : ℝ} (hr1 : r ≤ 1) : 0 ≤ w r := by
  unfold w
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have : Real.log r ≤ 0 := Real.log_nonpos (le_of_lt h) hr1
    nlinarith

lemma w_le_one {r : ℝ} (hr1 : r ≤ 1) : w r ≤ 1 := by
  unfold w
  split_ifs with h
  · norm_num
  · push_neg at h
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h)
    rw [Real.log_inv] at hlog
    have : -r * Real.log r ≤ r * (r⁻¹ - 1) := by nlinarith
    have : r * (r⁻¹ - 1) = 1 - r := by field_simp [ne_of_gt h]
    linarith

lemma H_nonneg {ε p : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ H ε p := by
  unfold H
  have := hEps_nonneg hε hp0
  have := w_nonneg (show 1 - p ≤ 1 by linarith)
  linarith

lemma H_le {ε p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    H ε p ≤ 8 * (1 + Real.log (1 / ε)) + 16 := by
  unfold H
  have := hEps_le hε hε1 hp1
  have := w_le_one (show 1 - p ≤ 1 by linarith)
  linarith

/-- Bregman divergence of `h_ε` is nonnegative on `[0, 1] × [0, 1]`. -/
lemma hEps_breg_nonneg {ε p q : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) :
    0 ≤ hEps ε p + hEps' ε p * (q - p) - hEps ε q := by
  unfold hEps hEps'
  split_ifs with hp hq hq
  · field_simp [ne_of_gt hε]; linarith
  · push_neg at hq
    have hlog := Real.log_le_sub_one_of_pos (div_pos (lt_trans hε hq) hε)
    have heq : p / ε + 1 / ε * (q - p) = q / ε := by field_simp [ne_of_gt hε]; ring
    linarith
  · push_neg at hp
    have hppos : 0 < p := lt_trans hε hp
    have hlog := Real.log_le_sub_one_of_pos (div_pos hε hppos)
    have hlog_eq : Real.log (ε / p) = -Real.log (p / ε) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_eq] at hlog
    have hslope : 1 / p - 1 / ε ≤ 0 := by
      have : 1 / p ≤ 1 / ε := one_div_le_one_div_of_le hε (le_of_lt hp)
      linarith
    have hqstep : q * (1 / p - 1 / ε) ≥ ε * (1 / p - 1 / ε) := by nlinarith
    have hsimp : 1 + Real.log (p / ε) + 1 / p * (q - p) - q / ε =
        Real.log (p / ε) + q * (1 / p - 1 / ε) := by field_simp [ne_of_gt hppos, ne_of_gt hε]; ring
    have hsimp2 : ε * (1 / p - 1 / ε) = ε / p - 1 := by field_simp [ne_of_gt hppos, ne_of_gt hε]
    linarith
  · push_neg at hp hq
    have hppos : 0 < p := lt_trans hε hp
    have hqpos : 0 < q := lt_trans hε hq
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
    have hlog_eq : Real.log (q / p) = Real.log (q / ε) - Real.log (p / ε) := by
      rw [← Real.log_div (ne_of_gt (div_pos hqpos hε)) (ne_of_gt (div_pos hppos hε))]
      congr 1; field_simp [ne_of_gt hε]
    rw [hlog_eq] at hlog
    have heq : 1 + Real.log (p / ε) + 1 / p * (q - p) - (1 + Real.log (q / ε)) =
        q / p - 1 - (Real.log (q / ε) - Real.log (p / ε)) := by field_simp [ne_of_gt hppos]; ring
    linarith

/-- Bregman divergence of `w` is nonnegative for `r > 0`, `s ≥ 0`. -/
lemma w_breg_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    0 ≤ w r + w' r * (s - r) - w s := by
  unfold w w'
  have hrn : ¬ r ≤ 0 := not_le.2 hr
  simp only [hrn, ↓reduceIte]
  split_ifs with hs0
  · have : s = 0 := le_antisymm hs0 hs
    subst this; linarith
  · push_neg at hs0
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr hs0)
    have hlog_eq : Real.log (r / s) = Real.log r - Real.log s :=
      Real.log_div (ne_of_gt hr) (ne_of_gt hs0)
    rw [hlog_eq] at hlog
    have hmul : s * (Real.log r - Real.log s) ≤ s * (r / s - 1) := by nlinarith
    have hsimp : s * (r / s - 1) = r - s := by field_simp [ne_of_gt hs0]
    nlinarith

/-- Core elementary inequality 1: `(u - 1)^2 ≤ 4 * (u - 1 - log u)` for `u ∈ (0, 2]`. -/
lemma sq_sub_one_le_four_breg {u : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) :
    (u - 1) ^ 2 ≤ 4 * (u - 1 - Real.log u) := by
  let g : ℝ → ℝ := fun x => 4 * (x - 1 - Real.log x) - (x - 1) ^ 2
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ x > 0, HasDerivAt g (2 * (x - 1) * (2 - x) / x) x := by
    intro x hx
    have hd1 : HasDerivAt (fun x => x - 1 - Real.log x) (1 - x⁻¹) x :=
      ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log (ne_of_gt hx))
    have hd2 : HasDerivAt (fun x => (x - 1) ^ 2) (2 * (x - 1)) x := by
      have h := ((hasDerivAt_id x).sub_const 1).pow 2
      have h2 : (2 : ℕ) * (x - 1) ^ (2 - 1) * 1 = 2 * (x - 1) := by norm_num
      exact h2 ▸ h
    convert (hd1.const_mul 4).sub hd2 using 1
    field_simp [ne_of_gt hx]; ring
  suffices 0 ≤ g u by dsimp [g] at this; linarith
  rw [← hg1]
  rcases le_or_gt u 1 with h | h
  · have hanti : AntitoneOn g (Set.Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ioc] at hx
          rw [(hderiv x hx.1).deriv]
          apply div_nonpos_of_nonpos_of_nonneg
          · nlinarith [hx.1, hx.2]
          · exact le_of_lt hx.1)
    exact hanti ⟨hu0, h⟩ ⟨by norm_num, le_rfl⟩ h
  · have hmono : MonotoneOn g (Set.Icc 1 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
        (fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hderiv x (by linarith [hx.1])).deriv]
          apply div_nonneg
          · nlinarith [hx.1, hx.2]
          · linarith [hx.1])
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h, hu2⟩ (le_of_lt h)

/-- Core elementary inequality 2: `u - 1 ≤ 8 * (u - 1 - log u)` for `u ≥ 2`. -/
lemma sub_one_le_eight_breg {u : ℝ} (hu2 : 2 ≤ u) :
    u - 1 ≤ 8 * (u - 1 - Real.log u) := by
  let g : ℝ → ℝ := fun x => 7 * (x - 1) - 8 * Real.log x
  have hderiv : ∀ x > 0, HasDerivAt g (7 - 8 / x) x := by
    intro x hx
    have hd1 : HasDerivAt (fun x => 7 * (x - 1)) 7 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul 7
    have hd2 : HasDerivAt (fun x => 8 * Real.log x) (8 * x⁻¹) x :=
      (Real.hasDerivAt_log (ne_of_gt hx)).const_mul 8
    convert hd1.sub hd2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 2) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun x hx => (hderiv x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        have hx2 : 2 < x := hx
        rw [(hderiv x (by linarith)).deriv]
        have : 8 / x ≤ 4 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith)
  have hg2 : 0 ≤ g 2 := by
    dsimp [g]
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have hgu : 0 ≤ g u := le_trans hg2 (hmono (Set.mem_Ici.2 le_rfl) hu2 hu2)
  dsimp [g] at hgu
  linarith

/-- Pointwise bound for `p ∈ (0, 1/2]` and `u > 0`:
`p * |u - 1| - p^2 / 4 ≤ 4 * (u - 1 - log u)`. -/
lemma quad_breg_h {p u : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hu0 : 0 < u) :
    p * |u - 1| - p ^ 2 / 4 ≤ 4 * (u - 1 - Real.log u) := by
  rcases le_or_gt u 2 with hu2 | hu2
  · have h1 : p * |u - 1| - p ^ 2 / 4 ≤ (u - 1) ^ 2 := by
      have habs : |u - 1| ^ 2 = (u - 1) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (p - 2 * |u - 1|)]
    exact le_trans h1 (sq_sub_one_le_four_breg hu0 hu2)
  · have h1 : p * |u - 1| - p ^ 2 / 4 ≤ (u - 1) / 2 := by
      rw [abs_of_pos (by linarith : 0 < u - 1)]
      nlinarith
    have h2 := sub_one_le_eight_breg (le_of_lt hu2)
    linarith

/-- Core elementary inequality 3: `|u - 1| - 1/8 ≤ 16 * (u log u - u + 1)` for `u > 0`. -/
lemma lin_breg_w {u : ℝ} (hu0 : 0 < u) :
    |u - 1| - 1 / 8 ≤ 16 * (u * Real.log u - u + 1) := by
  have hnn : 0 ≤ u * Real.log u - u + 1 := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hu0)
    rw [Real.log_inv] at hlog
    have hmul : u * (-Real.log u) ≤ u * (u⁻¹ - 1) := by nlinarith
    have hsimp : u * (u⁻¹ - 1) = 1 - u := by field_simp [ne_of_gt hu0]
    linarith
  rcases le_or_gt u (7 / 8) with hlow | hlow
  · -- Prove u * log u - u + 1 ≥ (1 - u)^2 / 2 on (0, 1]
    let g : ℝ → ℝ := fun x => x * Real.log x - x + 1 - (1 - x) ^ 2 / 2
    have hderiv : ∀ x > 0, HasDerivAt g (Real.log x + (1 - x)) x := by
      intro x hx
      have hd1 : HasDerivAt (fun x => x * Real.log x) (Real.log x + 1) x := by
        have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx))
        have h2 : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by field_simp [ne_of_gt hx]
        exact h2 ▸ h
      have hd2 : HasDerivAt (fun x => (1 - x) ^ 2 / 2) (x - 1) x := by
        have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).div_const 2
        have h2 : (2 : ℕ) * (1 - x) ^ (2 - 1) * (0 - 1) / 2 = x - 1 := by norm_num; ring
        exact h2 ▸ h
      have hd := ((hd1.sub (hasDerivAt_id x)).add_const 1).sub hd2
      have hval : Real.log x + 1 - 1 - (x - 1) = Real.log x + (1 - x) := by ring
      exact hval ▸ hd
    have hanti : AntitoneOn g (Set.Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ioc] at hx
          rw [(hderiv x hx.1).deriv]
          linarith [Real.log_le_sub_one_of_pos hx.1])
    have hg1 : g 1 = 0 := by simp [g]
    have hgu : 0 ≤ g u := by
      rw [← hg1]; exact hanti ⟨hu0, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
    dsimp [g] at hgu
    rw [abs_of_neg (by linarith)]
    nlinarith [sq_nonneg (2 * (1 - u) - 1 / 4)]
  · rcases le_or_gt u (9 / 8) with hmid | hhigh
    · have habs : |u - 1| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · -- On [9/8, ∞): derivative of 16*(x log x - x + 1) - (x - 9/8) is 16 log x - 1 ≥ 0
      let g : ℝ → ℝ := fun x => 16 * (x * Real.log x - x + 1) - (x - 9 / 8)
      have hderiv : ∀ x > 0, HasDerivAt g (16 * Real.log x - 1) x := by
        intro x hx
        have hd1 : HasDerivAt (fun x => x * Real.log x) (Real.log x + 1) x := by
          have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx))
          have h2 : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by field_simp [ne_of_gt hx]
          exact h2 ▸ h
        have hd2 : HasDerivAt (fun x => 16 * (x * Real.log x - x + 1)) (16 * Real.log x) x := by
          have h := ((hd1.sub (hasDerivAt_id x)).add_const 1).const_mul 16
          have hval : 16 * (Real.log x + 1 - 1) = 16 * Real.log x := by ring
          exact hval ▸ h
        have hd3 : HasDerivAt (fun x => x - 9 / 8) 1 x := (hasDerivAt_id x).sub_const _
        convert hd2.sub hd3 using 1
      have hlog_lb : ∀ x ≥ (9 / 8 : ℝ), 1 / 9 ≤ Real.log x := by
        intro x hx
        have h := Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < x))
        rw [Real.log_inv] at h
        have hinv : x⁻¹ ≤ 8 / 9 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
        linarith
      have hmono : MonotoneOn g (Set.Ici (9 / 8)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici (9 / 8))
          (fun x hx => (hderiv x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt)
          (fun x hx => (hderiv x (by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            have hx9 : 9 / 8 < x := hx
            rw [(hderiv x (by linarith)).deriv]
            linarith [hlog_lb x (le_of_lt hx9)])
      have hg98 : 0 ≤ g (9 / 8) := by
        dsimp [g]
        have := hlog_lb (9 / 8) le_rfl
        linarith
      have hgu : 0 ≤ g u := le_trans hg98 (hmono (Set.mem_Ici.2 le_rfl) (le_of_lt hhigh) (le_of_lt hhigh))
      dsimp [g] at hgu
      rw [abs_of_pos (by linarith)]
      linarith

/-- Explicit Player 2 response strategy `y*(p) ∈ Δ(J)` for each prior `p ∈ [0, 1]`. -/
def yStar (ε p : ℝ) : Prob Action2 :=
  if h1 : p ≤ ε then
    ⟨fun j => match j with | 0 => 1 | 1 => 0 | 2 => 0,
     fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩
  else if h2 : p ≤ 1 / 2 then
    if h0 : 0 ≤ p then
      let y1 := p + p ^ 2 / 4
      let y2 := p ^ 2 / 2
      ⟨fun j => match j with | 0 => 1 - y1 - y2 | 1 => y1 | 2 => y2,
       fun j => by fin_cases j <;> dsimp [y1, y2] <;> nlinarith,
       by simp [Fin.sum_univ_three, y1, y2]; ring⟩
    else
      ⟨fun j => match j with | 0 => 1 | 1 => 0 | 2 => 0,
       fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩
  else if h3 : p ≤ 1 then
    let r := 1 - p
    let y1 := p + r / 8
    let y2 := r / 4
    ⟨fun j => match j with | 0 => 1 - y1 - y2 | 1 => y1 | 2 => y2,
     fun j => by
       have hr0 : 0 ≤ r := by dsimp [r]; linarith
       fin_cases j <;> dsimp [y1, y2, r] <;> nlinarith,
     by simp [Fin.sum_univ_three, y1, y2]; ring⟩
  else
    ⟨fun j => match j with | 0 => 0 | 1 => 1 | 2 => 0,
     fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three]⟩

/-- The **pointwise Bregman inequality**: for every `ε ∈ (0, 1/2]` and `p, q ∈ [0, 1]`
(with `q = 1` when `p = 1`), Player 2's strategy `yStar ε p` bounds Player 1's best-response
stage payoff by the Bregman divergence of `H_ε` plus `2ε`. -/
lemma pointwise_bregman {ε p q : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp1_eq : p = 1 → q = 1) (i : Action1) :
    ∑ j : Action2, (yStar ε p).val j * Ap q i j ≤
      H ε p + H' ε p * (q - p) - H ε q + 2 * ε := by
  have hH_decomp : H ε p + H' ε p * (q - p) - H ε q =
      8 * (hEps ε p + hEps' ε p * (q - p) - hEps ε q) +
      16 * (w (1 - p) + w' (1 - p) * ((1 - q) - (1 - p)) - w (1 - q)) := by
    unfold H H'; ring
  rw [hH_decomp, Ap_dot]
  by_cases hp1_case : p = 1
  · subst hp1_case
    have hq_one : q = 1 := hp1_eq rfl
    subst hq_one
    unfold yStar
    have h1 : ¬ (1 : ℝ) ≤ ε := by linarith
    have h2 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h1, h2, hp1, ↓reduceIte, sub_self, mul_zero, add_zero]
    fin_cases i <;> dsimp <;> linarith
  · have hr_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp1_case]
    have hwb : 0 ≤ w (1 - p) + w' (1 - p) * ((1 - q) - (1 - p)) - w (1 - q) :=
      w_breg_nonneg hr_pos (by linarith)
    have hhb : 0 ≤ hEps ε p + hEps' ε p * (q - p) - hEps ε q :=
      hEps_breg_nonneg hε hp0 hq0
    simp only [yStar, hp0, hp1, ↓reduceIte]
    split_ifs with hpe hp_half
    · -- Case 1: p ≤ ε
      have hfq : (match i with | 0 => q - 0 | 1 => 0 - 0 - q | 2 => 0 - q * 0 | 3 => 0) ≤ q := by
        fin_cases i <;> dsimp <;> linarith
      suffices q ≤ 8 * (hEps ε p + hEps' ε p * (q - p) - hEps ε q) + 2 * ε by linarith
      rcases le_or_gt q (2 * ε) with hq2 | hq2
      · linarith
      · have hqgt : ¬ q ≤ ε := by linarith
        have hbreg_eq : hEps ε p + hEps' ε p * (q - p) - hEps ε q =
            q / ε - 1 - Real.log (q / ε) := by
          unfold hEps hEps'; simp only [hpe, hqgt, ↓reduceIte]
          field_simp [ne_of_gt hε]; ring
        rw [hbreg_eq]
        have hx2 : 2 ≤ q / ε := by rw [le_div_iff₀ hε]; linarith
        have hsub := sub_one_le_eight_breg hx2
        have : q ≤ q / ε - 1 := by
          have : q / ε ≥ 2 := hx2
          have : q ≤ q / ε / 2 := by
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hε]
            nlinarith
          linarith
        linarith
    · -- Case 2: ε < p ≤ 1/2
      push_neg at hpe
      have hppos : 0 < p := lt_trans hε hpe
      have hfq : (match i with
          | 0 => q - (p + p ^ 2 / 4)
          | 1 => (p + p ^ 2 / 4) - p ^ 2 / 2 - q
          | 2 => p ^ 2 / 2 - q * (p + p ^ 2 / 4)
          | 3 => 0) ≤ max 0 (|q - p| - p ^ 2 / 4) := by
        fin_cases i <;> dsimp
        · exact le_trans (by linarith [le_abs_self (q - p)]) (le_max_right _ _)
        · exact le_trans (by linarith [neg_le_abs (q - p)]) (le_max_right _ _)
        · by_cases hq_cmp : q ≤ p - p ^ 2 / 4
          · have habs : |q - p| = p - q := by
              rw [abs_of_neg (by nlinarith)]; ring
            refine le_trans ?_ (le_max_right _ _)
            rw [habs]
            nlinarith [sq_nonneg p]
          · push_neg at hq_cmp
            refine le_trans ?_ (le_max_left _ _)
            nlinarith [sq_nonneg p]
        · exact le_max_left _ _
      suffices max 0 (|q - p| - p ^ 2 / 4) ≤
          8 * (hEps ε p + hEps' ε p * (q - p) - hEps ε q) + 2 * ε by linarith
      apply max_le (by linarith)
      rcases le_or_gt q ε with hq_le | hq_gt
      · have hq_breg : hEps ε p + hEps' ε p * (q - p) - hEps ε q ≥
            ε / p - 1 - Real.log (ε / p) := by
          unfold hEps hEps'
          have hpn : ¬ p ≤ ε := not_le.2 hpe
          simp only [hpn, hq_le, ↓reduceIte]
          have hlog_eq : Real.log (ε / p) = -Real.log (p / ε) := by
            rw [← Real.log_inv, inv_div]
          rw [hlog_eq]
          have hslope : 1 / p - 1 / ε ≤ 0 := by
            have := one_div_le_one_div_of_le hε (le_of_lt hpe); linarith
          have h1 : 1 + Real.log (p / ε) + 1 / p * (q - p) - q / ε =
              Real.log (p / ε) + q * (1 / p - 1 / ε) := by
            field_simp [ne_of_gt hppos, ne_of_gt hε]; ring
          have h2 : ε * (1 / p - 1 / ε) = ε / p - 1 := by
            field_simp [ne_of_gt hppos, ne_of_gt hε]
          nlinarith
        have hqb := quad_breg_h hppos hp_half (div_pos hε hppos)
        have hmul : p * |ε / p - 1| = p - ε := by
          have : ε / p - 1 ≤ 0 := by linarith [(div_le_one hppos).2 (le_of_lt hpe)]
          rw [abs_of_nonpos this]
          field_simp [ne_of_gt hppos]; ring
        have habs_q : |q - p| = p - q := by
          rw [abs_of_neg (by linarith)]; ring
        linarith
      · have hbreg_eq : hEps ε p + hEps' ε p * (q - p) - hEps ε q =
            q / p - 1 - Real.log (q / p) := by
          unfold hEps hEps'
          have hpn : ¬ p ≤ ε := not_le.2 hpe
          have hqn : ¬ q ≤ ε := not_le.2 hq_gt
          simp only [hpn, hqn, ↓reduceIte]
          have hlog_eq : Real.log (q / p) = Real.log (q / ε) - Real.log (p / ε) := by
            rw [← Real.log_div (ne_of_gt (div_pos (lt_trans hε hq_gt) hε))
              (ne_of_gt (div_pos hppos hε))]
            congr 1; field_simp [ne_of_gt hε]
          rw [hlog_eq]
          field_simp [ne_of_gt hppos]; ring
        rw [hbreg_eq]
        have hqb := quad_breg_h hppos hp_half (div_pos (lt_trans hε hq_gt) hppos)
        have hmul : p * |q / p - 1| = |q - p| := by
          have : q / p - 1 = (q - p) / p := by field_simp [ne_of_gt hppos]
          rw [this, abs_div, abs_of_pos hppos, mul_div_cancel₀ _ (ne_of_gt hppos)]
        linarith
    · -- Case 3: 1/2 < p < 1
      push_neg at hpe hp_half
      set r := 1 - p with hr_def
      set s := 1 - q with hs_def
      have hr_le : r ≤ 1 / 2 := by linarith
      have hfq : (match i with
          | 0 => q - (p + r / 8)
          | 1 => (p + r / 8) - r / 4 - q
          | 2 => r / 4 - q * (p + r / 8)
          | 3 => 0) ≤ max 0 (|q - p| - r / 8) := by
        fin_cases i <;> dsimp
        · exact le_trans (by linarith [le_abs_self (q - p)]) (le_max_right _ _)
        · exact le_trans (by linarith [neg_le_abs (q - p)]) (le_max_right _ _)
        · by_cases hq_cmp : q ≤ p - r / 8
          · have habs : |q - p| = p - q := by
              rw [abs_of_neg (by linarith)]; ring
            refine le_trans ?_ (le_max_right _ _)
            rw [habs]
            have : q ≤ 1 - r - r / 8 := by linarith
            nlinarith [sq_nonneg r]
          · push_neg at hq_cmp
            refine le_trans ?_ (le_max_left _ _)
            nlinarith [sq_nonneg r]
        · exact le_max_left _ _
      suffices max 0 (|q - p| - r / 8) ≤
          16 * (w r + w' r * (s - r) - w s) + 2 * ε by linarith
      apply max_le (by linarith)
      by_cases hs0 : s = 0
      · have hbreg : w r + w' r * (s - r) - w s = r := by
          unfold w w'
          have hrn : ¬ r ≤ 0 := not_le.2 hr_pos
          simp only [hrn, hs0, le_refl, ↓reduceIte]; ring
        rw [hbreg]
        have : |q - p| = r := by
          have : q = 1 := by linarith
          subst this; rw [abs_of_pos hr_pos]
        linarith
      · have hs_pos : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
        have hbreg : w r + w' r * (s - r) - w s =
            r * ((s / r) * Real.log (s / r) - (s / r) + 1) := by
          unfold w w'
          have hrn : ¬ r ≤ 0 := not_le.2 hr_pos
          have hsn : ¬ s ≤ 0 := not_le.2 hs_pos
          simp only [hrn, hsn, ↓reduceIte]
          rw [Real.log_div (ne_of_gt hs_pos) (ne_of_gt hr_pos)]
          field_simp [ne_of_gt hr_pos]; ring
        rw [hbreg]
        have hlb := lin_breg_w (div_pos hs_pos hr_pos)
        have hmul : r * (|s / r - 1| - 1 / 8) = |q - p| - r / 8 := by
          have heq : s / r - 1 = (p - q) / r := by
            field_simp [ne_of_gt hr_pos]; dsimp [r, s]; ring
          rw [heq, abs_div, abs_of_pos hr_pos, abs_sub_comm]
          field_simp [ne_of_gt hr_pos]
        have := mul_le_mul_of_nonneg_left hlb (le_of_lt hr_pos)
        linarith

/-- Telescoping upper bound: for any `ε ∈ (0, 1/2]`, horizon `N`, prior `p ∈ [0, 1]`,
and Player 1 strategy `σ`, Player 2 has a response `τ` achieving `G_N(p, σ, τ) ≤ H_ε(p) + 2 N ε`. -/
lemma upper_bound_aux {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∀ (N : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ σ : Strat1 N,
      ∃ τ : Strat2 N, G N p σ τ ≤ H ε p + 2 * (N : ℝ) * ε
  | 0, p, hp0, hp1, _ =>
    ⟨fun n => Fin.elim0 n, by
      simp only [G, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact H_nonneg hε hp0 hp1⟩
  | N + 1, p, hp0, hp1, σ => by
    -- Choose continuation τ_cont for each (i, j) by IH on the posterior
    have hcont : ∀ (i : Action1) (j : Action2),
        let q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
        let q1 := p * (σ 0 Fin.elim0 1).val i
        let prob := q0 + q1
        let post := if prob = 0 then p else q1 / prob
        ∃ τ' : Strat2 N, G N post (shift1 σ i j) τ' ≤ H ε post + 2 * (N : ℝ) * ε := by
      intro i j
      set q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
      set q1 := p * (σ 0 Fin.elim0 1).val i
      set prob := q0 + q1
      set post := if prob = 0 then p else q1 / prob
      have hq0_nn : 0 ≤ q0 := mul_nonneg (by linarith) ((σ 0 Fin.elim0 0).nonneg i)
      have hq1_nn : 0 ≤ q1 := mul_nonneg hp0 ((σ 0 Fin.elim0 1).nonneg i)
      have hpost0 : 0 ≤ post := by
        dsimp [post]; split_ifs with h
        · exact hp0
        · exact div_nonneg hq1_nn (by linarith)
      have hpost1 : post ≤ 1 := by
        dsimp [post]; split_ifs with h
        · exact hp1
        · exact (div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h))).2 (by linarith)
      exact upper_bound_aux hε hε2 N post hpost0 hpost1 (shift1 σ i j)
    choose τcont hτcont using hcont
    refine ⟨cons2 (yStar ε p) τcont, ?_⟩
    rw [G_succ_eq p hp0 hp1 σ (cons2 (yStar ε p) τcont)]
    have h0_eq : cons2 (yStar ε p) τcont 0 Fin.elim0 = yStar ε p := rfl
    simp only [h0_eq, shift2_cons2]
    have hstep : ∀ i : Action1,
        let q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
        let q1 := p * (σ 0 Fin.elim0 1).val i
        let prob := q0 + q1
        let post := if prob = 0 then p else q1 / prob
        prob * (∑ j : Action2, (yStar ε p).val j * Ap post i j) +
        prob * (∑ j : Action2, (yStar ε p).val j * G N post (shift1 σ i j) (τcont i j)) ≤
          prob * (H ε p + H' ε p * (post - p) + 2 * (N + 1 : ℝ) * ε) := by
      intro i
      set q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
      set q1 := p * (σ 0 Fin.elim0 1).val i
      set prob := q0 + q1
      set post := if prob = 0 then p else q1 / prob
      have hq0_nn : 0 ≤ q0 := mul_nonneg (by linarith) ((σ 0 Fin.elim0 0).nonneg i)
      have hq1_nn : 0 ≤ q1 := mul_nonneg hp0 ((σ 0 Fin.elim0 1).nonneg i)
      have hprob_nn : 0 ≤ prob := by linarith
      have hpost0 : 0 ≤ post := by
        dsimp [post]; split_ifs with h
        · exact hp0
        · exact div_nonneg hq1_nn hprob_nn
      have hpost1 : post ≤ 1 := by
        dsimp [post]; split_ifs with h
        · exact hp1
        · exact (div_le_one (lt_of_le_of_ne hprob_nn (Ne.symm h))).2 (by linarith)
      have hp1_eq : p = 1 → post = 1 := by
        intro hp_eq
        dsimp [post]; split_ifs with h
        · exact hp_eq
        · have hq0_eq : q0 = 0 := by dsimp [q0]; rw [hp_eq]; ring
          have hprob_eq : prob = q1 := by dsimp [prob]; linarith
          have hq1_ne : q1 ≠ 0 := by intro h0; exact h (by linarith)
          rw [hprob_eq, div_self hq1_ne]
      have hpb := pointwise_bregman hε hε2 hp0 hp1 hpost0 hpost1 hp1_eq i
      have hsumG : ∑ j : Action2, (yStar ε p).val j * G N post (shift1 σ i j) (τcont i j) ≤
          H ε post + 2 * (N : ℝ) * ε := by
        calc ∑ j : Action2, (yStar ε p).val j * G N post (shift1 σ i j) (τcont i j)
            ≤ ∑ j : Action2, (yStar ε p).val j * (H ε post + 2 * (N : ℝ) * ε) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hτcont i j) ((yStar ε p).nonneg j)
          _ = H ε post + 2 * (N : ℝ) * ε := by
              rw [← Finset.sum_mul, (yStar ε p).sum_eq_one, one_mul]
      have hcomb : (∑ j : Action2, (yStar ε p).val j * Ap post i j) +
          (∑ j : Action2, (yStar ε p).val j * G N post (shift1 σ i j) (τcont i j)) ≤
          H ε p + H' ε p * (post - p) + 2 * (N + 1 : ℝ) * ε := by linarith
      calc prob * (∑ j : Action2, (yStar ε p).val j * Ap post i j) +
            prob * (∑ j : Action2, (yStar ε p).val j * G N post (shift1 σ i j) (τcont i j))
          = prob * ((∑ j : Action2, (yStar ε p).val j * Ap post i j) +
            (∑ j : Action2, (yStar ε p).val j * G N post (shift1 σ i j) (τcont i j))) := by ring
        _ ≤ prob * (H ε p + H' ε p * (post - p) + 2 * (N + 1 : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hcomb hprob_nn
    have hsum_prob : ∑ i : Action1,
        ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (σ 0 Fin.elim0 0).sum_eq_one, (σ 0 Fin.elim0 1).sum_eq_one]; ring
    have hsum_mart : ∑ i : Action1,
        ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) *
        ((if (1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i = 0 then p
          else p * (σ 0 Fin.elim0 1).val i /
            ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i)) - p) = 0 := by
      have hterm : ∀ i : Action1,
          ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) *
          ((if (1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i = 0 then p
            else p * (σ 0 Fin.elim0 1).val i /
              ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i)) - p) =
          p * (σ 0 Fin.elim0 1).val i -
            p * ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) := by
        intro i
        set q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
        set q1 := p * (σ 0 Fin.elim0 1).val i
        set prob := q0 + q1
        have hq0_nn : 0 ≤ q0 := mul_nonneg (by linarith) ((σ 0 Fin.elim0 0).nonneg i)
        have hq1_nn : 0 ≤ q1 := mul_nonneg hp0 ((σ 0 Fin.elim0 1).nonneg i)
        by_cases h : prob = 0
        · have : q1 = 0 := by linarith
          simp [h, this]
        · simp only [h, ↓reduceIte]; field_simp [h]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        (σ 0 Fin.elim0 1).sum_eq_one, hsum_prob]; ring
    calc ∑ i : Action1,
          (let q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
           let q1 := p * (σ 0 Fin.elim0 1).val i
           let prob := q0 + q1
           let post := if prob = 0 then p else q1 / prob
           prob * (∑ j : Action2, (yStar ε p).val j * Ap post i j) +
           prob * (∑ j : Action2, (yStar ε p).val j * G N post (shift1 σ i j) (τcont i j)))
        ≤ ∑ i : Action1,
          (let q0 := (1 - p) * (σ 0 Fin.elim0 0).val i
           let q1 := p * (σ 0 Fin.elim0 1).val i
           let prob := q0 + q1
           let post := if prob = 0 then p else q1 / prob
           prob * (H ε p + H' ε p * (post - p) + 2 * (N + 1 : ℝ) * ε)) :=
        Finset.sum_le_sum fun i _ => hstep i
      _ = (∑ i : Action1, ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i)) *
            (H ε p + 2 * (N + 1 : ℝ) * ε) +
          H' ε p * (∑ i : Action1,
            ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) *
            ((if (1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i = 0 then p
              else p * (σ 0 Fin.elim0 1).val i /
                ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i)) - p)) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = H ε p + 2 * ((N + 1 : ℕ) : ℝ) * ε := by
          rw [hsum_prob, hsum_mart]; push_cast; ring

/-- **Upper bound:** For every `N ≥ 1` and every `p ∈ [0, 1]`,
`V_N(p) ≤ 8 * log N + 26`. -/
theorem gameValue_le_log (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gameValue N p ≤ 8 * Real.log N + 26 := by
  have hbdd_bound : ∀ σ : Strat1 N, ∃ τ : Strat2 N, G N p σ τ ≤ 8 * Real.log N + 26 := by
    by_cases hN1 : N = 1
    · subst hN1
      intro σ
      obtain ⟨y, hy⟩ := (almost_fair p hp0 hp1).2
      refine ⟨cons2 y (fun _ _ n => Fin.elim0 n), ?_⟩
      -- For N = 1, just use the trivial bound |A| ≤ 2
      have h1 : G 1 p σ (cons2 y (fun _ _ n => Fin.elim0 n)) ≤ 2 := by
        simp only [G]
        calc ∑ i : Action1, ∑ j : Action2,
              (cons2 y (fun _ _ n => Fin.elim0 n) 0 Fin.elim0).val j *
                (((1 - p) * (σ 0 Fin.elim0 0).val i * A 0 i j +
                  p * (σ 0 Fin.elim0 1).val i * A 1 i j) +
                ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 0)
            ≤ ∑ i : Action1, ∑ j : Action2,
              y.val j * (((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h0 : cons2 y (fun _ _ n => Fin.elim0 n) 0 Fin.elim0 = y := rfl
              rw [h0, mul_zero, add_zero]
              have hA0 : A 0 i j ≤ 2 := by fin_cases i <;> fin_cases j <;> norm_num [A]
              have hA1 : A 1 i j ≤ 2 := by fin_cases i <;> fin_cases j <;> norm_num [A]
              have hq0 : 0 ≤ (1 - p) * (σ 0 Fin.elim0 0).val i :=
                mul_nonneg (by linarith) ((σ 0 Fin.elim0 0).nonneg i)
              have hq1 : 0 ≤ p * (σ 0 Fin.elim0 1).val i :=
                mul_nonneg hp0 ((σ 0 Fin.elim0 1).nonneg i)
              exact mul_le_mul_of_nonneg_left (by nlinarith) (y.nonneg j)
          _ = 2 := by
              have hsum_i : ∑ i : Action1,
                  ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) = 1 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  (σ 0 Fin.elim0 0).sum_eq_one, (σ 0 Fin.elim0 1).sum_eq_one]; ring
              calc ∑ i : Action1, ∑ j : Action2,
                    y.val j * (((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 2)
                  = ∑ i : Action1, (∑ j : Action2, y.val j) *
                    (((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 2) := by
                    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
                _ = (∑ i : Action1, ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i)) * 2 := by
                    simp_rw [y.sum_eq_one, one_mul, Finset.sum_mul]
                _ = 2 := by rw [hsum_i, one_mul]
      simp only [Nat.cast_one, Real.log_one]; linarith
    · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hε : 0 < (1 : ℝ) / N := by positivity
      have hε2 : (1 : ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
      intro σ
      obtain ⟨τ, hτ⟩ := upper_bound_aux hε hε2 N p hp0 hp1 σ
      refine ⟨τ, ?_⟩
      have hH := H_le hε (by linarith) hp0 hp1
      have hlog : Real.log (1 / (1 / (N : ℝ))) = Real.log N := by simp
      rw [hlog] at hH
      have hNε : 2 * (N : ℝ) * (1 / (N : ℝ)) = 2 := by field_simp [show (N : ℝ) ≠ 0 by linarith]
      linarith
  refine csSup_le ⟨0, ⟨zeroStrat1 N, fun τ => by rw [G_zeroStrat1]⟩⟩ ?_
  rintro x ⟨σ, hσ⟩
  obtain ⟨τ, hτ⟩ := hbdd_bound σ
  exact le_trans (hσ τ) hτ

lemma bddAbove_gameValue (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BddAbove { x : ℝ | ∃ σ : Strat1 N, ∀ τ : Strat2 N, x ≤ G N p σ τ } := by
  refine ⟨8 * Real.log N + 26, ?_⟩
  rintro x ⟨σ, hσ⟩
  by_cases hN1 : N = 1
  · subst hN1
    obtain ⟨y, _⟩ := (almost_fair p hp0 hp1).2
    have h1 := hσ (cons2 y (fun _ _ n => Fin.elim0 n))
    have h2 : G 1 p σ (cons2 y (fun _ _ n => Fin.elim0 n)) ≤ 2 := by
      simp only [G]
      calc ∑ i : Action1, ∑ j : Action2,
            (cons2 y (fun _ _ n => Fin.elim0 n) 0 Fin.elim0).val j *
              (((1 - p) * (σ 0 Fin.elim0 0).val i * A 0 i j +
                p * (σ 0 Fin.elim0 1).val i * A 1 i j) +
              ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 0)
          ≤ ∑ i : Action1, ∑ j : Action2,
            y.val j * (((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h0 : cons2 y (fun _ _ n => Fin.elim0 n) 0 Fin.elim0 = y := rfl
            rw [h0, mul_zero, add_zero]
            have hA0 : A 0 i j ≤ 2 := by fin_cases i <;> fin_cases j <;> norm_num [A]
            have hA1 : A 1 i j ≤ 2 := by fin_cases i <;> fin_cases j <;> norm_num [A]
            have hq0 : 0 ≤ (1 - p) * (σ 0 Fin.elim0 0).val i :=
              mul_nonneg (by linarith) ((σ 0 Fin.elim0 0).nonneg i)
            have hq1 : 0 ≤ p * (σ 0 Fin.elim0 1).val i :=
              mul_nonneg hp0 ((σ 0 Fin.elim0 1).nonneg i)
            exact mul_le_mul_of_nonneg_left (by nlinarith) (y.nonneg j)
        _ = 2 := by
            have hsum_i : ∑ i : Action1,
                ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) = 1 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                (σ 0 Fin.elim0 0).sum_eq_one, (σ 0 Fin.elim0 1).sum_eq_one]; ring
            calc ∑ i : Action1, ∑ j : Action2,
                  y.val j * (((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 2)
                = ∑ i : Action1, (∑ j : Action2, y.val j) *
                  (((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i) * 2) := by
                  refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
              _ = (∑ i : Action1, ((1 - p) * (σ 0 Fin.elim0 0).val i + p * (σ 0 Fin.elim0 1).val i)) * 2 := by
                  simp_rw [y.sum_eq_one, one_mul, Finset.sum_mul]
              _ = 2 := by rw [hsum_i, one_mul]
    simp only [Nat.cast_one, Real.log_one]; linarith
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    have hε : 0 < (1 : ℝ) / N := by positivity
    have hε2 : (1 : ℝ) / N ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN2
    obtain ⟨τ, hτ⟩ := upper_bound_aux hε hε2 N p hp0 hp1 σ
    have hH := H_le hε (by linarith) hp0 hp1
    have hlog : Real.log (1 / (1 / (N : ℝ))) = Real.log N := by simp
    rw [hlog] at hH
    have hNε : 2 * (N : ℝ) * (1 / (N : ℝ)) = 2 := by field_simp [show (N : ℝ) ≠ 0 by linarith]
    linarith [hσ τ]

/-! ## 4. Lower bound: `V_N(1/64) ≥ (1/96) * log N - 1` for all `N ≥ 1` -/

/-- Low posterior of the 3-branch split at `p`. -/
def qMinus (p : ℝ) : ℝ := p - 4 * p ^ 2

/-- High posterior of the 3-branch split at `p`. -/
def qPlus (p : ℝ) : ℝ := p + 8 * p ^ 2 / (1 - qMinus p)

/-- Probability of branch `0` (high posterior `qPlus p`). -/
def a0 (p : ℝ) : ℝ := (1 - qMinus p) / (3 - qMinus p)

/-- Probability of each of branches `1` and `2` (low posterior `qMinus p`). -/
def a1 (p : ℝ) : ℝ := 1 / (3 - qMinus p)

lemma qMinus_bounds {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 16) :
    (3 / 4 : ℝ) * p ≤ qMinus p ∧ qMinus p < p ∧ qMinus p ≤ 1 / 16 := by
  unfold qMinus; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma qPlus_bounds {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 16) :
    p < qPlus p ∧ qPlus p ≤ p + 12 * p ^ 2 ∧ qPlus p ≤ 1 := by
  have ⟨hqm_lo, _, hqm_hi⟩ := qMinus_bounds hp0 hp
  have hden : 15 / 16 ≤ 1 - qMinus p := by linarith
  have hdp_le : 8 * p ^ 2 / (1 - qMinus p) ≤ 12 * p ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold qPlus
  refine ⟨by
    have : 0 < 8 * p ^ 2 / (1 - qMinus p) := div_pos (by positivity) (by linarith)
    linarith, by linarith, by nlinarith⟩

lemma a0_bounds {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 16) :
    0 < a0 p ∧ 0 < a1 p ∧ a0 p + 2 * a1 p = 1 := by
  have ⟨hqm_lo, _, hqm_hi⟩ := qMinus_bounds hp0 hp
  have h3 : 0 < 3 - qMinus p := by linarith
  unfold a0 a1
  refine ⟨div_pos (by linarith) h3, div_pos one_pos h3, ?_⟩
  field_simp [ne_of_gt h3]; ring

lemma split_martingale {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 16) :
    a0 p * qPlus p + (1 - a0 p) * qMinus p = p := by
  have ⟨hqm_lo, _, hqm_hi⟩ := qMinus_bounds hp0 hp
  have h1 : 1 - qMinus p ≠ 0 := by linarith
  have h3 : 3 - qMinus p ≠ 0 := by linarith
  unfold a0 qPlus
  field_simp [h1, h3]
  unfold qMinus; ring

/-- Elementary upper bound: `t - log(1 + t) ≤ t^2` for all `t ≥ -1/2`. -/
lemma sub_log_one_add_le_sq {t : ℝ} (ht : -1 / 2 ≤ t) :
    t - Real.log (1 + t) ≤ t ^ 2 := by
  let g : ℝ → ℝ := fun x => x ^ 2 - x + Real.log (1 + x)
  have hderiv : ∀ x > -1, HasDerivAt g (x * (2 * x + 1) / (1 + x)) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => x ^ 2 - x) (2 * x - 1) x := by
      have h := (hasDerivAt_pow 2 x).sub (hasDerivAt_id x)
      have heq : (2 : ℕ) * x ^ (2 - 1) - 1 = 2 * x - 1 := by ring
      rwa [heq] at h
    have hd2 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + x)⁻¹) x := by
      have h := (Real.hasDerivAt_log h1x).comp x ((hasDerivAt_const x 1).add (hasDerivAt_id x))
      have heq : (1 + x)⁻¹ * (0 + 1) = (1 + x)⁻¹ := by ring
      rwa [heq] at h
    convert hd1.add hd2 using 1
    field_simp [h1x]; ring
  suffices 0 ≤ g t by dsimp [g] at this; linarith
  have hg0 : g 0 = 0 := by simp [g]
  rw [← hg0]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hanti : AntitoneOn g (Set.Icc (-1 / 2) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
        (fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hderiv x (by linarith [hx.1])).deriv]
          apply div_nonpos_of_nonpos_of_nonneg
          · nlinarith [hx.1, hx.2]
          · linarith [hx.1])
    exact hanti ⟨ht, ht0⟩ ⟨by norm_num, le_rfl⟩ ht0
  · have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hderiv x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Ici] at hx
          rw [(hderiv x (by linarith [Set.mem_Ioi.1 hx])).deriv]
          apply div_nonneg
          · nlinarith [Set.mem_Ioi.1 hx]
          · linarith [Set.mem_Ioi.1 hx])
    exact hmono (Set.mem_Ici.2 le_rfl) (le_of_lt ht0) (le_of_lt ht0)

/-- One-step inequality 1: expected stage payoff ≥ `(1/24) * (log p - E[log q])`. -/
lemma split_payoff_ge_log_drop {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 16) :
    (1 / 24 : ℝ) * (Real.log p - (a0 p * Real.log (qPlus p) + (1 - a0 p) * Real.log (qMinus p))) ≤
      (qPlus p - qMinus p - qMinus p * qPlus p) / (3 - qMinus p) := by
  have ⟨hqm_lo, hqm_lt, hqm_hi⟩ := qMinus_bounds hp0 hp
  have ⟨hqp_gt, hqp_le, _⟩ := qPlus_bounds hp0 hp
  have ⟨ha0_pos, _, _⟩ := a0_bounds hp0 hp
  have ha0_le1 : a0 p ≤ 1 := by
    unfold a0; exact (div_le_one (by linarith)).2 (by linarith)
  have hqm_pos : 0 < qMinus p := by linarith
  have hqp_pos : 0 < qPlus p := by linarith
  have hpayoff : 2 * p ^ 2 ≤ (qPlus p - qMinus p - qMinus p * qPlus p) / (3 - qMinus p) := by
    rw [le_div_iff₀ (by linarith)]
    have hdiff : qPlus p - qMinus p = 4 * p ^ 2 * (3 - qMinus p) / (1 - qMinus p) := by
      unfold qPlus
      have hqm_eq : p - qMinus p = 4 * p ^ 2 := by unfold qMinus; ring
      have h1 : 1 - qMinus p ≠ 0 := by linarith
      field_simp [h1]
      calc p * (1 - qMinus p + p * 8) - qMinus p * (1 - qMinus p)
          = (p - qMinus p) * (1 - qMinus p) + 8 * p ^ 2 := by ring
        _ = 4 * p ^ 2 * (1 - qMinus p) + 8 * p ^ 2 := by rw [hqm_eq]
        _ = p ^ 2 * 4 * (3 - qMinus p) := by ring
    have hnum : qPlus p - qMinus p - qMinus p * qPlus p =
        (1 - qMinus p) * (qPlus p - qMinus p) - (qMinus p) ^ 2 := by ring
    rw [hnum, hdiff]
    have hcancel : (1 - qMinus p) * (4 * p ^ 2 * (3 - qMinus p) / (1 - qMinus p)) =
        4 * p ^ 2 * (3 - qMinus p) := by field_simp [show 1 - qMinus p ≠ 0 by linarith]
    rw [hcancel]
    have hqm_sq : (qMinus p) ^ 2 ≤ p ^ 2 := by
      have : 0 ≤ qMinus p := le_of_lt hqm_pos
      nlinarith
    have h4 : 4 * p ^ 2 * (3 - qMinus p) - (qMinus p) ^ 2 ≥ 2 * p ^ 2 * (3 - qMinus p) := by
      nlinarith [hqm_sq, hqm_hi, sq_nonneg p]
    linarith
  have hdrop : Real.log p - (a0 p * Real.log (qPlus p) + (1 - a0 p) * Real.log (qMinus p)) ≤
      48 * p ^ 2 := by
    have hmart := split_martingale hp0 hp
    have ht1 := sub_log_one_add_le_sq (t := (qPlus p - p) / p) (by
      have : 0 ≤ (qPlus p - p) / p := div_nonneg (by linarith) (le_of_lt hp0)
      linarith)
    have ht2 := sub_log_one_add_le_sq (t := (qMinus p - p) / p) (by
      rw [le_div_iff₀ hp0]; linarith)
    have h1p : 1 + (qPlus p - p) / p = qPlus p / p := by field_simp [ne_of_gt hp0]; ring
    have h1m : 1 + (qMinus p - p) / p = qMinus p / p := by field_simp [ne_of_gt hp0]; ring
    rw [h1p, Real.log_div (ne_of_gt hqp_pos) (ne_of_gt hp0)] at ht1
    rw [h1m, Real.log_div (ne_of_gt hqm_pos) (ne_of_gt hp0)] at ht2
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left ht1 (le_of_lt ha0_pos))
      (mul_le_mul_of_nonneg_left ht2 (by linarith : 0 ≤ 1 - a0 p))
    have hlhs : a0 p * ((qPlus p - p) / p - (Real.log (qPlus p) - Real.log p)) +
        (1 - a0 p) * ((qMinus p - p) / p - (Real.log (qMinus p) - Real.log p)) =
        Real.log p - (a0 p * Real.log (qPlus p) + (1 - a0 p) * Real.log (qMinus p)) := by
      have h0 : a0 p * (qPlus p - p) + (1 - a0 p) * (qMinus p - p) = 0 := by linarith
      have : a0 p * ((qPlus p - p) / p) + (1 - a0 p) * ((qMinus p - p) / p) = 0 := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div, h0, zero_div]
      linarith
    rw [hlhs] at hcomb
    have hrhs : a0 p * ((qPlus p - p) / p) ^ 2 + (1 - a0 p) * ((qMinus p - p) / p) ^ 2 =
        (qPlus p - p) * (p - qMinus p) / p ^ 2 := by
      have h0 : a0 p * (qPlus p - p) = (1 - a0 p) * (p - qMinus p) := by linarith
      field_simp [ne_of_gt hp0]
      nlinarith [h0]
    rw [hrhs] at hcomb
    have hvar : (qPlus p - p) * (p - qMinus p) / p ^ 2 ≤ 48 * p ^ 2 := by
      have hdp : qPlus p - p ≤ 12 * p ^ 2 := by linarith
      have hdm : p - qMinus p = 4 * p ^ 2 := by unfold qMinus; ring
      rw [div_le_iff₀ (pow_pos hp0 2), hdm]
      nlinarith [pow_pos hp0 2]
    linarith
  linarith

/-- One-step inequality 2: `E[q^{-2}] - p^{-2} ≥ 1` (in fact ≥ 80). -/
lemma split_inv_sq_gain {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 16) :
    1 ≤ a0 p * (qPlus p) ^ (-2 : ℤ) + (1 - a0 p) * (qMinus p) ^ (-2 : ℤ) - p ^ (-2 : ℤ) := by
  have ⟨hqm_lo, hqm_lt, hqm_hi⟩ := qMinus_bounds hp0 hp
  have ⟨hqp_gt, hqp_le, _⟩ := qPlus_bounds hp0 hp
  have hqm_pos : 0 < qMinus p := by linarith
  have hqp_pos : 0 < qPlus p := by linarith
  have hmart := split_martingale hp0 hp
  -- Exact identity for second difference of x^{-2}:
  -- E[q^{-2}] - p^{-2} = E[(q - p)^2 * (q + 2p) / (p^2 * q^2)]
  -- Since q ≤ 2p on both branches, q + 2p ≥ 2p and q^2 ≤ 4p^2, so (q+2p)/(p^2 q^2) ≥ 1/(2p^3)!
  -- Even simpler: (q - p)^2 * (2p + q) / (p^2 * q^2) ≥ (q - p)^2 / (2 * p^4) since q ≤ 2p!
  have hpt : ∀ q : ℝ, 0 < q → q ≤ 2 * p →
      q⁻¹ ^ 2 - p⁻¹ ^ 2 - (-2 * p⁻¹ ^ 3) * (q - p) ≥ (q - p) ^ 2 / (4 * p ^ 4) := by
    intro q hq hq2
    have h1 : q⁻¹ ^ 2 - p⁻¹ ^ 2 - (-2 * p⁻¹ ^ 3) * (q - p) =
        (q - p) ^ 2 * (p + 2 * q) / (p ^ 3 * q ^ 2) := by
      field_simp [ne_of_gt hq, ne_of_gt hp0]; ring
    rw [h1, ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq_sq : q ^ 2 ≤ 4 * p ^ 2 := by nlinarith
    have h2 : p ≤ p + 2 * q := by linarith
    have h3 : p ^ 3 * q ^ 2 ≤ 4 * p ^ 4 * (p + 2 * q) := by
      calc p ^ 3 * q ^ 2 ≤ p ^ 3 * (4 * p ^ 2) := by nlinarith [pow_pos hp0 3]
        _ = 4 * p ^ 4 * p := by ring
        _ ≤ 4 * p ^ 4 * (p + 2 * q) := by nlinarith [pow_pos hp0 4]
    have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg (q - p))
    linarith [hm]
  have hq2_p : qPlus p ≤ 2 * p := by nlinarith
  have hq2_m : qMinus p ≤ 2 * p := by linarith
  have ⟨ha0_pos, _, _⟩ := a0_bounds hp0 hp
  have ha0_le1 : a0 p ≤ 1 := by
    unfold a0; exact (div_le_one (by linarith)).2 (by linarith)
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left (hpt (qPlus p) hqp_pos hq2_p) (le_of_lt ha0_pos))
    (mul_le_mul_of_nonneg_left (hpt (qMinus p) hqm_pos hq2_m) (by linarith [ha0_le1] : 0 ≤ 1 - a0 p))
  have hlhs : a0 p * ((qPlus p)⁻¹ ^ 2 - p⁻¹ ^ 2 - -2 * p⁻¹ ^ 3 * (qPlus p - p)) +
      (1 - a0 p) * ((qMinus p)⁻¹ ^ 2 - p⁻¹ ^ 2 - -2 * p⁻¹ ^ 3 * (qMinus p - p)) =
      a0 p * (qPlus p) ^ (-2 : ℤ) + (1 - a0 p) * (qMinus p) ^ (-2 : ℤ) - p ^ (-2 : ℤ) := by
    have h0 : a0 p * (qPlus p - p) + (1 - a0 p) * (qMinus p - p) = 0 := by linarith
    simp only [zpow_neg, zpow_two, ← inv_pow]
    have hlin : (-2 * p⁻¹ ^ 3) * (a0 p * (qPlus p - p) + (1 - a0 p) * (qMinus p - p)) = 0 := by
      rw [h0, mul_zero]
    have hrhs_c : a0 p * (p⁻¹ ^ 2) + (1 - a0 p) * (p⁻¹ ^ 2) = p⁻¹ ^ 2 := by ring
    have heq_l : a0 p * ((qPlus p)⁻¹ ^ 2 - p⁻¹ ^ 2 - -2 * p⁻¹ ^ 3 * (qPlus p - p)) +
        (1 - a0 p) * ((qMinus p)⁻¹ ^ 2 - p⁻¹ ^ 2 - -2 * p⁻¹ ^ 3 * (qMinus p - p)) =
        a0 p * (qPlus p)⁻¹ ^ 2 + (1 - a0 p) * (qMinus p)⁻¹ ^ 2 -
        (a0 p * (p⁻¹ ^ 2) + (1 - a0 p) * (p⁻¹ ^ 2)) -
        (-2 * p⁻¹ ^ 3) * (a0 p * (qPlus p - p) + (1 - a0 p) * (qMinus p - p)) := by ring
    rw [heq_l, hrhs_c, hlin, sub_zero]
    simp only [← sq, inv_pow]
  have hvar_eq : a0 p * ((qPlus p - p) ^ 2 / (4 * p ^ 4)) +
      (1 - a0 p) * ((qMinus p - p) ^ 2 / (4 * p ^ 4)) =
      (qPlus p - p) * (p - qMinus p) / (4 * p ^ 4) := by
    have h0 : a0 p * (qPlus p - p) = (1 - a0 p) * (p - qMinus p) := by linarith
    field_simp [ne_of_gt hp0]; nlinarith [h0]
  rw [hlhs, hvar_eq] at hcomb
  have hvar_lb : 1 ≤ (qPlus p - p) * (p - qMinus p) / (4 * p ^ 4) := by
    rw [one_le_div (by positivity)]
    have hdp : 8 * p ^ 2 ≤ qPlus p - p := by
      unfold qPlus
      rw [add_sub_cancel_left, le_div_iff₀ (by linarith)]
      nlinarith
    have hdm : p - qMinus p = 4 * p ^ 2 := by unfold qMinus; ring
    rw [hdm]
    nlinarith [pow_pos hp0 4]
  linarith

/-- One-stage 3-branch splitting strategy of Player 1 at prior `p ∈ (0, 1/16]`. -/
def splitS0 (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / 16) : State → Prob Action1
  | 0 => ⟨fun i => match i with
      | 0 => a0 p * (1 - qPlus p) / (1 - p)
      | 1 => a1 p * (1 - qMinus p) / (1 - p)
      | 2 => a1 p * (1 - qMinus p) / (1 - p)
      | 3 => 0,
    fun i => by
      have ⟨ha0, ha1, _⟩ := a0_bounds hp0 hp
      have ⟨_, _, hqm1⟩ := qMinus_bounds hp0 hp
      have ⟨_, _, hqp1⟩ := qPlus_bounds hp0 hp
      fin_cases i <;> dsimp
      · exact div_nonneg (mul_nonneg (le_of_lt ha0) (by linarith)) (by linarith)
      · exact div_nonneg (mul_nonneg (le_of_lt ha1) (by linarith)) (by linarith)
      · exact div_nonneg (mul_nonneg (le_of_lt ha1) (by linarith)) (by linarith)
      · exact le_rfl,
    by
      have ⟨_, _, hsum⟩ := a0_bounds hp0 hp
      have hmart := split_martingale hp0 hp
      simp only [Fin.sum_univ_four]
      have h2a1 : 2 * a1 p = 1 - a0 p := by linarith
      have hnum : a0 p * (1 - qPlus p) + a1 p * (1 - qMinus p) + a1 p * (1 - qMinus p) = 1 - p := by
        calc a0 p * (1 - qPlus p) + a1 p * (1 - qMinus p) + a1 p * (1 - qMinus p)
            = a0 p * (1 - qPlus p) + (2 * a1 p) * (1 - qMinus p) := by ring
          _ = a0 p * (1 - qPlus p) + (1 - a0 p) * (1 - qMinus p) := by rw [h2a1]
          _ = 1 - (a0 p * qPlus p + (1 - a0 p) * qMinus p) := by ring
          _ = 1 - p := by rw [hmart]
      rw [show (a0 p * (1 - qPlus p) / (1 - p) + a1 p * (1 - qMinus p) / (1 - p) +
            a1 p * (1 - qMinus p) / (1 - p) + 0) =
          (a0 p * (1 - qPlus p) + a1 p * (1 - qMinus p) + a1 p * (1 - qMinus p)) / (1 - p) by ring,
        hnum, div_self (show 1 - p ≠ 0 by linarith)]⟩
  | 1 => ⟨fun i => match i with
      | 0 => a0 p * qPlus p / p
      | 1 => a1 p * qMinus p / p
      | 2 => a1 p * qMinus p / p
      | 3 => 0,
    fun i => by
      have ⟨ha0, ha1, _⟩ := a0_bounds hp0 hp
      have ⟨hqm0, _, _⟩ := qMinus_bounds hp0 hp
      have ⟨hqp0, _, _⟩ := qPlus_bounds hp0 hp
      fin_cases i <;> dsimp
      · exact div_nonneg (mul_nonneg (le_of_lt ha0) (by linarith)) (le_of_lt hp0)
      · exact div_nonneg (mul_nonneg (le_of_lt ha1) (by linarith)) (le_of_lt hp0)
      · exact div_nonneg (mul_nonneg (le_of_lt ha1) (by linarith)) (le_of_lt hp0)
      · exact le_rfl,
    by
      have ⟨_, _, hsum⟩ := a0_bounds hp0 hp
      have hmart := split_martingale hp0 hp
      simp only [Fin.sum_univ_four]
      have h2a1 : 2 * a1 p = 1 - a0 p := by linarith
      have hnum : a0 p * qPlus p + a1 p * qMinus p + a1 p * qMinus p = p := by
        calc a0 p * qPlus p + a1 p * qMinus p + a1 p * qMinus p
            = a0 p * qPlus p + (2 * a1 p) * qMinus p := by ring
          _ = a0 p * qPlus p + (1 - a0 p) * qMinus p := by rw [h2a1]
          _ = p := hmart
      rw [show (a0 p * qPlus p / p + a1 p * qMinus p / p + a1 p * qMinus p / p + 0) =
          (a0 p * qPlus p + a1 p * qMinus p + a1 p * qMinus p) / p by ring,
        hnum, div_self (ne_of_gt hp0)]⟩

/-- Recursive expectation of `g` under the stopped 3-branch random walk. -/
def walkExpect (ε : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, p => g p
  | n + 1, p =>
    if ε < p ∧ p ≤ 1 / 16 then
      a0 p * walkExpect ε g n (qPlus p) + (1 - a0 p) * walkExpect ε g n (qMinus p)
    else g p

/-- Probability that the stopped walk is still active after `n` steps. -/
def walkActive (ε : ℝ) : ℕ → ℝ → ℝ
  | 0, p => if ε < p ∧ p ≤ 1 / 16 then 1 else 0
  | n + 1, p =>
    if ε < p ∧ p ≤ 1 / 16 then
      a0 p * walkActive ε n (qPlus p) + (1 - a0 p) * walkActive ε n (qMinus p)
    else 0

/-- Expected number of active steps `E[τ ∧ n]` in the first `n` stages. -/
def walkSteps (ε : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, p =>
    if ε < p ∧ p ≤ 1 / 16 then
      1 + a0 p * walkSteps ε n (qPlus p) + (1 - a0 p) * walkSteps ε n (qMinus p)
    else 0

/-- Explicit Player 1 strategy playing the 3-branch split while `ε < p ≤ 1/16`. -/
def σLow (ε : ℝ) (hε : 0 < ε) : (n : ℕ) → ℝ → Strat1 n
  | 0, _ => fun k => Fin.elim0 k
  | n + 1, p =>
    if h : ε < p ∧ p ≤ 1 / 16 then
      cons1 (splitS0 p (lt_trans hε h.1) h.2) fun i _ =>
        match i with
        | 0 => σLow ε hε n (qPlus p)
        | 1 => σLow ε hε n (qMinus p)
        | 2 => σLow ε hε n (qMinus p)
        | 3 => zeroStrat1 n
    else zeroStrat1 (n + 1)

/-- Main lower-bound induction: `G_n(p, σLow ε n p, τ) ≥ (1/24) * (log p - walkExpect ε log n p)`. -/
lemma G_σLow_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ τ : Strat2 n,
      (1 / 24 : ℝ) * (Real.log p - walkExpect ε Real.log n p) ≤ G n p (σLow ε hε n p) τ
  | 0, p, _, _, _ => by simp [walkExpect, G]
  | n + 1, p, hp0, hp1, τ => by
    by_cases h : ε < p ∧ p ≤ 1 / 16
    · have hp_pos : 0 < p := lt_trans hε h.1
      have ⟨ha0_pos, ha1_pos, ha_sum⟩ := a0_bounds hp_pos h.2
      have h2a1 : 2 * a1 p = 1 - a0 p := by linarith
      have ⟨hqm0, _, hqm1⟩ := qMinus_bounds hp_pos h.2
      have ⟨hqp0, _, hqp1⟩ := qPlus_bounds hp_pos h.2
      have hσ : σLow ε hε (n + 1) p = cons1 (splitS0 p hp_pos h.2) fun i _ =>
          match i with
          | 0 => σLow ε hε n (qPlus p)
          | 1 => σLow ε hε n (qMinus p)
          | 2 => σLow ε hε n (qMinus p)
          | 3 => zeroStrat1 n := by
        show (if h' : ε < p ∧ p ≤ 1 / 16 then _ else _) = _
        rw [dif_pos h]
      rw [hσ, G_succ_eq p hp0 hp1]
      -- Simplify each branch's marginal probability and posterior
      have hbr0_prob : (1 - p) * (splitS0 p hp_pos h.2 0).val 0 +
          p * (splitS0 p hp_pos h.2 1).val 0 = a0 p := by
        dsimp [splitS0]; field_simp [show 1 - p ≠ 0 by linarith, ne_of_gt hp_pos]; ring
      have hbr0_post : (if (1 - p) * (splitS0 p hp_pos h.2 0).val 0 +
          p * (splitS0 p hp_pos h.2 1).val 0 = 0 then p
          else p * (splitS0 p hp_pos h.2 1).val 0 /
            ((1 - p) * (splitS0 p hp_pos h.2 0).val 0 + p * (splitS0 p hp_pos h.2 1).val 0)) =
          qPlus p := by
        rw [hbr0_prob, if_neg (ne_of_gt ha0_pos)]
        dsimp [splitS0]; field_simp [ne_of_gt hp_pos, ne_of_gt ha0_pos]
      have hbr1_prob : (1 - p) * (splitS0 p hp_pos h.2 0).val 1 +
          p * (splitS0 p hp_pos h.2 1).val 1 = a1 p := by
        dsimp [splitS0]; field_simp [show 1 - p ≠ 0 by linarith, ne_of_gt hp_pos]; ring
      have hbr1_post : (if (1 - p) * (splitS0 p hp_pos h.2 0).val 1 +
          p * (splitS0 p hp_pos h.2 1).val 1 = 0 then p
          else p * (splitS0 p hp_pos h.2 1).val 1 /
            ((1 - p) * (splitS0 p hp_pos h.2 0).val 1 + p * (splitS0 p hp_pos h.2 1).val 1)) =
          qMinus p := by
        rw [hbr1_prob, if_neg (ne_of_gt ha1_pos)]
        dsimp [splitS0]; field_simp [ne_of_gt hp_pos, ne_of_gt ha1_pos]
      have hbr2_prob : (1 - p) * (splitS0 p hp_pos h.2 0).val 2 +
          p * (splitS0 p hp_pos h.2 1).val 2 = a1 p := hbr1_prob
      have hbr2_post : (if (1 - p) * (splitS0 p hp_pos h.2 0).val 2 +
          p * (splitS0 p hp_pos h.2 1).val 2 = 0 then p
          else p * (splitS0 p hp_pos h.2 1).val 2 /
            ((1 - p) * (splitS0 p hp_pos h.2 0).val 2 + p * (splitS0 p hp_pos h.2 1).val 2)) =
          qMinus p := hbr1_post
      have hbr3_prob : (1 - p) * (splitS0 p hp_pos h.2 0).val 3 +
          p * (splitS0 p hp_pos h.2 1).val 3 = 0 := by
        dsimp [splitS0]; ring
      -- Stage payoff cancels y_1 and y_2 identically!
      have hstage :
          a0 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qPlus p) 0 j) +
          a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 1 j) +
          a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 2 j) =
          (qPlus p - qMinus p - qMinus p * qPlus p) / (3 - qMinus p) := by
        simp only [Ap_dot, a0, a1]
        have h3 : 3 - qMinus p ≠ 0 := by linarith
        field_simp [h3]; ring
      have hIH0 : ∀ j, (1 / 24 : ℝ) * (Real.log (qPlus p) - walkExpect ε Real.log n (qPlus p)) ≤
          G n (qPlus p) (σLow ε hε n (qPlus p)) (shift2 τ 0 j) :=
        fun j => G_σLow_ge ε hε n (qPlus p) (by linarith) hqp1 (shift2 τ 0 j)
      have hIH1 : ∀ j, (1 / 24 : ℝ) * (Real.log (qMinus p) - walkExpect ε Real.log n (qMinus p)) ≤
          G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 1 j) :=
        fun j => G_σLow_ge ε hε n (qMinus p) (by linarith) (by linarith) (shift2 τ 1 j)
      have hIH2 : ∀ j, (1 / 24 : ℝ) * (Real.log (qMinus p) - walkExpect ε Real.log n (qMinus p)) ≤
          G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 2 j) :=
        fun j => G_σLow_ge ε hε n (qMinus p) (by linarith) (by linarith) (shift2 τ 2 j)
      have hG_avg : ∀ (q : ℝ) (σ' : Strat1 n) (i : Action1) (b : ℝ),
          (∀ j, b ≤ G n q σ' (shift2 τ i j)) →
          b ≤ ∑ j : Action2, (τ 0 Fin.elim0).val j * G n q σ' (shift2 τ i j) := by
        intro q σ' i b hb
        calc b = ∑ j : Action2, (τ 0 Fin.elim0).val j * b := by
              rw [← Finset.sum_mul, (τ 0 Fin.elim0).sum_eq_one, one_mul]
          _ ≤ ∑ j : Action2, (τ 0 Fin.elim0).val j * G n q σ' (shift2 τ i j) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hb j) ((τ 0 Fin.elim0).nonneg j)
      have hcont0 := hG_avg (qPlus p) (σLow ε hε n (qPlus p)) 0 _ hIH0
      have hcont1 := hG_avg (qMinus p) (σLow ε hε n (qMinus p)) 1 _ hIH1
      have hcont2 := hG_avg (qMinus p) (σLow ε hε n (qMinus p)) 2 _ hIH2
      have hlog_drop := split_payoff_ge_log_drop hp_pos h.2
      simp only [Fin.sum_univ_four, shift1_cons1]
      have hs0 : σLow ε hε (n + 1) p 0 Fin.elim0 = splitS0 p hp_pos h.2 := by
        rw [hσ]; rfl
      rw [hσ] at hs0
      have hpo0_if : (if a0 p = 0 then p else p * (splitS0 p hp_pos h.2 1).val 0 / a0 p) = qPlus p := by
        rw [← hbr0_prob]; exact hbr0_post
      have hpo1_if : (if a1 p = 0 then p else p * (splitS0 p hp_pos h.2 1).val 1 / a1 p) = qMinus p := by
        rw [← hbr1_prob]; exact hbr1_post
      have hpo2_if : (if a1 p = 0 then p else p * (splitS0 p hp_pos h.2 1).val 2 / a1 p) = qMinus p := by
        rw [← hbr2_prob]; exact hbr2_post
      simp only [hs0, hbr0_prob, hbr1_prob, hbr2_prob, hbr3_prob, hpo0_if, hpo1_if, hpo2_if,
        zero_mul, add_zero]
      simp only [walkExpect, h, ↓reduceIte]
      have hlhs : a0 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qPlus p) 0 j) +
          a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 1 j) +
          a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 2 j) ≥
          (1 / 24 : ℝ) * (Real.log p - (a0 p * Real.log (qPlus p) + (1 - a0 p) * Real.log (qMinus p))) := by
        rw [hstage]; exact hlog_drop
      have hcont_sum :
          a0 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
            G n (qPlus p) (σLow ε hε n (qPlus p)) (shift2 τ 0 j)) +
          a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
            G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 1 j)) +
          a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
            G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 2 j)) ≥
          (1 / 24 : ℝ) * (a0 p * (Real.log (qPlus p) - walkExpect ε Real.log n (qPlus p)) +
            (1 - a0 p) * (Real.log (qMinus p) - walkExpect ε Real.log n (qMinus p))) := by
        have h1 := mul_le_mul_of_nonneg_left hcont0 (le_of_lt ha0_pos)
        have h2 := mul_le_mul_of_nonneg_left hcont1 (le_of_lt ha1_pos)
        have h3 := mul_le_mul_of_nonneg_left hcont2 (le_of_lt ha1_pos)
        have heq : a1 p * ((1 / 24 : ℝ) * (Real.log (qMinus p) - walkExpect ε Real.log n (qMinus p))) +
            a1 p * ((1 / 24 : ℝ) * (Real.log (qMinus p) - walkExpect ε Real.log n (qMinus p))) =
            (1 / 24 : ℝ) * ((1 - a0 p) * (Real.log (qMinus p) - walkExpect ε Real.log n (qMinus p))) := by
          rw [← h2a1]; ring
        linarith
      have hG_eq : a0 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qPlus p) 0 j) +
          a0 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
            G n (qPlus p) (σLow ε hε n (qPlus p)) (shift2 τ 0 j)) +
          (a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 1 j) +
            a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
              G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 1 j)) +
            (a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 2 j) +
              a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
                G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 2 j)))) =
          (a0 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qPlus p) 0 j) +
            a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 1 j) +
            a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j * Ap (qMinus p) 2 j)) +
          (a0 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
            G n (qPlus p) (σLow ε hε n (qPlus p)) (shift2 τ 0 j)) +
            a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
              G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 1 j)) +
            a1 p * (∑ j : Action2, (τ 0 Fin.elim0).val j *
              G n (qMinus p) (σLow ε hε n (qMinus p)) (shift2 τ 2 j))) := by ring
      have hrhs_eq : (1 / 24 : ℝ) * (Real.log p - (a0 p * Real.log (qPlus p) + (1 - a0 p) * Real.log (qMinus p))) +
          (1 / 24 : ℝ) * (a0 p * (Real.log (qPlus p) - walkExpect ε Real.log n (qPlus p)) +
            (1 - a0 p) * (Real.log (qMinus p) - walkExpect ε Real.log n (qMinus p))) =
          (1 / 24 : ℝ) * (Real.log p - (a0 p * walkExpect ε Real.log n (qPlus p) +
            (1 - a0 p) * walkExpect ε Real.log n (qMinus p))) := by ring
      simp only [true_and, if_true]
      rw [← hrhs_eq]
      refine le_trans (add_le_add hlhs hcont_sum) ?_
      apply le_of_eq; ring
    · have hσ0 : σLow ε hε (n + 1) p = zeroStrat1 (n + 1) := by
        unfold σLow; exact dif_neg h
      rw [hσ0, G_zeroStrat1]
      unfold walkExpect
      rw [if_neg h]; simp

lemma walkExpect_const (ε c : ℝ) : ∀ (n : ℕ) (p : ℝ), walkExpect ε (fun _ => c) n p = c
  | 0, _ => rfl
  | n + 1, p => by
    unfold walkExpect
    split_ifs with h
    · rw [walkExpect_const ε c n, walkExpect_const ε c n]; ring
    · rfl

lemma walkExpect_id (ε : ℝ) (hε : 0 < ε) : ∀ (n : ℕ) (p : ℝ), walkExpect ε id n p = p
  | 0, _ => rfl
  | n + 1, p => by
    unfold walkExpect
    split_ifs with h
    · rw [walkExpect_id ε hε n, walkExpect_id ε hε n]
      exact split_martingale (lt_trans hε h.1) h.2
    · rfl

lemma walkExpect_mono (ε : ℝ) (hε : 0 < ε) {f g : ℝ → ℝ} (hfg : ∀ q, f q ≤ g q) :
    ∀ (n : ℕ) (p : ℝ), walkExpect ε f n p ≤ walkExpect ε g n p
  | 0, p => hfg p
  | n + 1, p => by
    unfold walkExpect
    split_ifs with h
    · have ⟨ha0, _, _⟩ := a0_bounds (lt_trans hε h.1) h.2
      have hqm_hi := (qMinus_bounds (lt_trans hε h.1) h.2).2.2
      have ha0_le1 : a0 p ≤ 1 := by
        unfold a0; exact (div_le_one (by linarith)).2 (by linarith)
      exact add_le_add
        (mul_le_mul_of_nonneg_left (walkExpect_mono ε hε hfg n _) (le_of_lt ha0))
        (mul_le_mul_of_nonneg_left (walkExpect_mono ε hε hfg n _) (by linarith))
    · exact hfg p

lemma walkExpect_linear (ε a b : ℝ) (f g : ℝ → ℝ) :
    ∀ (n : ℕ) (p : ℝ),
      walkExpect ε (fun q => a * f q + b * g q) n p =
        a * walkExpect ε f n p + b * walkExpect ε g n p
  | 0, _ => rfl
  | n + 1, p => by
    unfold walkExpect
    split_ifs with h
    · rw [walkExpect_linear ε a b f g n, walkExpect_linear ε a b f g n]; ring
    · rfl

lemma walkActive_eq_walkExpect (ε : ℝ) :
    ∀ (n : ℕ) (p : ℝ), walkActive ε n p =
      walkExpect ε (fun q => if ε < q ∧ q ≤ 1 / 16 then (1 : ℝ) else 0) n p
  | 0, _ => rfl
  | n + 1, p => by
    unfold walkActive walkExpect
    split_ifs with h
    · rw [walkActive_eq_walkExpect ε n, walkActive_eq_walkExpect ε n]
    · simp [h]

lemma walkActive_le_one (ε : ℝ) (hε : 0 < ε) : ∀ (n : ℕ) (p : ℝ), walkActive ε n p ≤ 1
  | 0, p => by unfold walkActive; split_ifs <;> norm_num
  | n + 1, p => by
    unfold walkActive
    split_ifs with h
    · have ⟨ha0, _, _⟩ := a0_bounds (lt_trans hε h.1) h.2
      have hqm_hi := (qMinus_bounds (lt_trans hε h.1) h.2).2.2
      have ha0_le1 : a0 p ≤ 1 := by
        unfold a0; exact (div_le_one (by linarith)).2 (by linarith)
      nlinarith [walkActive_le_one ε hε n (qPlus p), walkActive_le_one ε hε n (qMinus p)]
    · norm_num

/-- Discrete Markov inequality: `n * walkActive ε n p ≤ walkSteps ε n p`. -/
lemma mul_walkActive_le_walkSteps (ε : ℝ) (hε : 0 < ε) :
    ∀ (n : ℕ) (p : ℝ), (n : ℝ) * walkActive ε n p ≤ walkSteps ε n p
  | 0, _ => by simp [walkSteps]
  | n + 1, p => by
    unfold walkActive walkSteps
    split_ifs with h
    · have ⟨ha0, _, _⟩ := a0_bounds (lt_trans hε h.1) h.2
      have hqm_hi := (qMinus_bounds (lt_trans hε h.1) h.2).2.2
      have ha0_le1 : a0 p ≤ 1 := by
        unfold a0; exact (div_le_one (by linarith)).2 (by linarith)
      have hih_p := mul_walkActive_le_walkSteps ε hε n (qPlus p)
      have hih_m := mul_walkActive_le_walkSteps ε hε n (qMinus p)
      have h1_p := walkActive_le_one ε hε n (qPlus p)
      have h1_m := walkActive_le_one ε hε n (qMinus p)
      push_cast; nlinarith
    · simp

/-- Time bound: `walkSteps ε n p ≤ walkExpect ε (fun q => q^{-2}) n p - p^{-2}`. -/
lemma walkSteps_le_inv_sq (ε : ℝ) (hε : 0 < ε) :
    ∀ (n : ℕ) (p : ℝ),
      walkSteps ε n p ≤ walkExpect ε (fun q => q ^ (-2 : ℤ)) n p - p ^ (-2 : ℤ)
  | 0, _ => by simp [walkSteps, walkExpect]
  | n + 1, p => by
    unfold walkSteps walkExpect
    split_ifs with h
    · have hp_pos : 0 < p := lt_trans hε h.1
      have ⟨ha0, _, _⟩ := a0_bounds hp_pos h.2
      have hqm_hi := (qMinus_bounds hp_pos h.2).2.2
      have ha0_le1 : a0 p ≤ 1 := by
        unfold a0; exact (div_le_one (by linarith)).2 (by linarith)
      have hih_p := walkSteps_le_inv_sq ε hε n (qPlus p)
      have hih_m := walkSteps_le_inv_sq ε hε n (qMinus p)
      have hgain := split_inv_sq_gain hp_pos h.2
      nlinarith
    · simp

/-- Every stopped state starting from `p > 3/4 * ε` satisfies `q ≥ 3/4 * ε` and `q ≤ 1`. -/
lemma walkExpect_support_bound (ε : ℝ) (hε : 0 < ε) (g : ℝ → ℝ) (c : ℝ)
    (hg : ∀ q, (3 / 4 : ℝ) * ε ≤ q → q ≤ 1 → g q ≤ c) :
    ∀ (n : ℕ) (p : ℝ), (3 / 4 : ℝ) * ε ≤ p → p ≤ 1 → walkExpect ε g n p ≤ c
  | 0, p, hp_lo, hp_hi => hg p hp_lo hp_hi
  | n + 1, p, hp_lo, hp_hi => by
    unfold walkExpect
    split_ifs with h
    · have hp_pos : 0 < p := lt_trans hε h.1
      have ⟨ha0, _, _⟩ := a0_bounds hp_pos h.2
      have ⟨hqm_lo, _, hqm_hi⟩ := qMinus_bounds hp_pos h.2
      have ⟨hqp_gt, _, hqp_hi⟩ := qPlus_bounds hp_pos h.2
      have ha0_le1 : a0 p ≤ 1 := by
        unfold a0; exact (div_le_one (by linarith)).2 (by linarith)
      have h1 := walkExpect_support_bound ε hε g c hg n (qPlus p) (by linarith) hqp_hi
      have h2 := walkExpect_support_bound ε hε g c hg n (qMinus p) (by linarith) (by linarith)
      nlinarith
    · exact hg p hp_lo hp_hi

/-- Combined bound: `walkExpect ε log n p ≤ log ε * (1 - 16 * p - walkActive ε n p)`. -/
lemma walkExpect_log_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ (n : ℕ) (p : ℝ), (3 / 4 : ℝ) * ε ≤ p → p ≤ 1 →
      walkExpect ε Real.log n p ≤ Real.log ε * (1 - 16 * p - walkActive ε n p) := by
  intro n p hp_lo hp_hi
  let ind : ℝ → ℝ := fun q => if ε < q ∧ q ≤ 1 / 16 then 1 else 0
  have hpt : ∀ q, (3 / 4 : ℝ) * ε ≤ q → q ≤ 1 →
      Real.log q ≤ Real.log ε * (1 - 16 * q - ind q) := by
    intro q hq_lo hq_hi
    have hq_pos : 0 < q := by linarith
    have hlogε : Real.log ε < 0 := Real.log_neg hε hε1
    dsimp [ind]
    split_ifs with h
    · have hlogq : Real.log q ≤ 0 := Real.log_nonpos (le_of_lt hq_pos) hq_hi
      nlinarith
    · by_cases hle : q ≤ ε
      · have hlogq : Real.log q ≤ Real.log ε := Real.log_le_log hq_pos hle
        nlinarith
      · have hlogq : Real.log q ≤ 0 := Real.log_nonpos (le_of_lt hq_pos) hq_hi
        have hgt : 1 / 16 < q := by
          push_neg at h; exact h (lt_of_not_ge hle)
        nlinarith
  have hstep := walkExpect_support_bound ε hε
    (fun q => Real.log q - Real.log ε * (1 - 16 * q - ind q)) 0
    (fun q h1 h2 => by linarith [hpt q h1 h2]) n p hp_lo hp_hi
  have hlin : walkExpect ε (fun q => Real.log q - Real.log ε * (1 - 16 * q - ind q)) n p =
      walkExpect ε Real.log n p - Real.log ε * (1 - 16 * p - walkActive ε n p) := by
    have h1 : (fun q => Real.log q - Real.log ε * (1 - 16 * q - ind q)) =
        (fun q => 1 * Real.log q + (-Real.log ε) * (1 * 1 + (-16) * id q + (-1) * ind q)) := by
      funext q; simp [id]; ring
    -- Simplify directly via induction-free linearity
    have h2 : walkExpect ε (fun q => 1 - 16 * q - ind q) n p = 1 - 16 * p - walkActive ε n p := by
      have ha : (fun q => 1 - 16 * q - ind q) =
          (fun q => 1 * (1 * (1 : ℝ) + (-16) * id q) + (-1) * ind q) := by
        funext q; simp [id]; ring
      rw [ha, walkExpect_linear, walkExpect_linear, walkExpect_const, walkExpect_id ε hε,
        ← walkActive_eq_walkExpect]; ring
    have hb : (fun q => Real.log q - Real.log ε * (1 - 16 * q - ind q)) =
        (fun q => 1 * Real.log q + (-Real.log ε) * (1 - 16 * q - ind q)) := by
      funext q; ring
    rw [hb, walkExpect_linear, h2]; ring
  linarith

/-- **Lower bound at `p = 1/64`:** `V_N(1/64) ≥ (1/96) * log N - 1` for all `N ≥ 1`. -/
theorem gameValue_ge_log_at_64 (N : ℕ) (hN : 1 ≤ N) :
    (1 / 96 : ℝ) * Real.log N - 1 ≤ gameValue N (1 / 64) := by
  have hbdd := bddAbove_gameValue N hN (1 / 64) (by norm_num) (by norm_num)
  by_cases hsmall : N < 36864
  · have hlog : Real.log (N : ℝ) ≤ Real.log 36864 :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hsmall)
    have hlog36864 : Real.log (36864 : ℝ) = 12 * Real.log 2 + 2 * Real.log 3 := by
      have : (36864 : ℝ) = 2 ^ (12 : ℕ) * 3 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hneg : (1 / 96 : ℝ) * Real.log N - 1 ≤ 0 := by linarith
    exact le_trans hneg (zero_le_gameValue N (1 / 64) hbdd)
  · push_neg at hsmall
    have hN_pos : (0 : ℝ) < N := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hN_ge : (36864 : ℝ) ≤ N := by exact_mod_cast hsmall
    set ε : ℝ := 4 / Real.sqrt N
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
    have hsqrt_ge : (192 : ℝ) ≤ Real.sqrt N := by
      calc (192 : ℝ) = Real.sqrt 36864 := by rw [show (36864 : ℝ) = 192 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hN_ge
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le : ε ≤ 1 / 48 := by
      dsimp [ε]; rw [div_le_iff₀ hsqrt_pos]; linarith
    have hε_lt1 : ε < 1 := by linarith
    have h34_le : (3 / 4 : ℝ) * ε ≤ 1 / 64 := by linarith
    -- Time bound: walkSteps ε N (1/64) ≤ 2 / ε^2
    have hsteps_le : walkSteps ε N (1 / 64) ≤ 2 / ε ^ 2 := by
      have h1 := walkSteps_le_inv_sq ε hε_pos N (1 / 64)
      have h2 := walkExpect_support_bound ε hε_pos (fun q => q ^ (-2 : ℤ)) (2 / ε ^ 2)
        (fun q hq_lo _ => by
          have hq_pos : 0 < q := by linarith
          have hq_sq : (9 / 16 : ℝ) * ε ^ 2 ≤ q ^ 2 := by nlinarith
          have : q ^ (-2 : ℤ) = 1 / q ^ 2 := by simp [zpow_neg, one_div]
          rw [this, div_le_div_iff₀ (pow_pos hq_pos 2) (pow_pos hε_pos 2)]
          have hε2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
          linarith)
        N (1 / 64) (by linarith) (by norm_num)
      have hpos_inv : 0 ≤ (1 / 64 : ℝ) ^ (-2 : ℤ) := by positivity
      linarith
    -- Markov bound: walkActive ε N (1/64) ≤ 1/8
    have hact_le : walkActive ε N (1 / 64) ≤ 1 / 8 := by
      have hm := mul_walkActive_le_walkSteps ε hε_pos N (1 / 64)
      have hε2 : ε ^ 2 = 16 / (N : ℝ) := by
        dsimp [ε]; rw [div_pow, Real.sq_sqrt (le_of_lt hN_pos)]; norm_num
      have h2ε2 : 2 / ε ^ 2 = (N : ℝ) / 8 := by
        rw [hε2]; field_simp [ne_of_gt hN_pos]; ring
      rw [h2ε2] at hsteps_le
      nlinarith
    -- Log bound
    have hlog_end := walkExpect_log_le ε hε_pos hε_lt1 N (1 / 64) h34_le (by norm_num)
    have hlogε_eq : Real.log ε = 2 * Real.log 2 - (1 / 2) * Real.log N := by
      dsimp [ε]
      rw [Real.log_div (by norm_num) (ne_of_gt hsqrt_pos), Real.log_sqrt (le_of_lt hN_pos),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; ring
    have hlogε_neg : Real.log ε < 0 := Real.log_neg hε_pos hε_lt1
    have hprob_ge : (1 / 2 : ℝ) ≤ 1 - 16 * (1 / 64) - walkActive ε N (1 / 64) := by linarith
    have hlog_upper : walkExpect ε Real.log N (1 / 64) ≤ Real.log 2 - (1 / 4) * Real.log N := by
      have h1 := mul_le_mul_of_nonpos_left hprob_ge (le_of_lt hlogε_neg)
      have h2 : Real.log ε * (1 / 2) = Real.log 2 - (1 / 4) * Real.log N := by
        rw [hlogε_eq]; ring
      linarith
    have hlog64 : Real.log (1 / 64 : ℝ) = -6 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hfinal_const : (1 / 96 : ℝ) * Real.log N - 1 ≤
        (1 / 24 : ℝ) * (Real.log (1 / 64) - walkExpect ε Real.log N (1 / 64)) := by
      rw [hlog64]; linarith
    exact le_trans hfinal_const
      (le_csSup hbdd ⟨σLow ε hε_pos N (1 / 64), fun τ =>
        G_σLow_ge ε hε_pos N (1 / 64) (by norm_num) (by norm_num) τ⟩)

/-- Extension from `p = 1/64` to every interior prior `p ∈ (0, 1)` via a single
splitting stage (with stage-0 payoff bounded below by `-2`). -/
lemma gameValue_ge_scaled (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    min (64 * p) ((1 - p) * (64 / 63)) * gameValue N (1 / 64) - 2 ≤ gameValue (N + 1) p := by
  have hbdd_N := bddAbove_gameValue N hN (1 / 64) (by norm_num) (by norm_num)
  have hbdd_S := bddAbove_gameValue (N + 1) (by omega) p (le_of_lt hp0) (le_of_lt hp1)
  have hGV_nn : 0 ≤ gameValue N (1 / 64) := zero_le_gameValue N (1 / 64) hbdd_N
  set c := min (64 * p) ((1 - p) * (64 / 63))
  have hc_pos : 0 < c := lt_min (by positivity) (by nlinarith)
  have hG_avg_lb : ∀ (τ : Strat2 (N + 1)) (i : Action1) (q : ℝ) (σ' : Strat1 N) (b : ℝ),
      (∀ τ' : Strat2 N, b ≤ G N q σ' τ') →
      b ≤ ∑ j : Action2, (τ 0 Fin.elim0).val j * G N q σ' (shift2 τ i j) := by
    intro τ i q σ' b hb
    calc b = ∑ j : Action2, (τ 0 Fin.elim0).val j * b := by
          rw [← Finset.sum_mul, (τ 0 Fin.elim0).sum_eq_one, one_mul]
      _ ≤ ∑ j : Action2, (τ 0 Fin.elim0).val j * G N q σ' (shift2 τ i j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hb (shift2 τ i j)) ((τ 0 Fin.elim0).nonneg j)
  have hA_lb : ∀ (k : State) (i : Action1) (j : Action2), (-2 : ℝ) ≤ A k i j := by
    intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [A]
  have hAp_lb : ∀ (q : ℝ), 0 ≤ q → q ≤ 1 → ∀ (i : Action1) (τ : Strat2 (N + 1)),
      (-2 : ℝ) ≤ ∑ j : Action2, (τ 0 Fin.elim0).val j * Ap q i j := by
    intro q hq0 hq1 i τ
    calc (-2 : ℝ) = ∑ j : Action2, (τ 0 Fin.elim0).val j * (-2) := by
          rw [← Finset.sum_mul, (τ 0 Fin.elim0).sum_eq_one, one_mul]
      _ ≤ ∑ j : Action2, (τ 0 Fin.elim0).val j * Ap q i j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (by unfold Ap; nlinarith [hA_lb 0 i j, hA_lb 1 i j]) ((τ 0 Fin.elim0).nonneg j)
  have hach : ∀ x, 0 ≤ x → (∃ σ : Strat1 N, ∀ τ : Strat2 N, x ≤ G N (1 / 64) σ τ) →
      c * x - 2 ≤ gameValue (N + 1) p := by
    rintro x hx ⟨σ, hσ⟩
    by_cases hle : p ≤ 1 / 64
    · have hc_le : c ≤ 64 * p := min_le_left _ _
      let s0 : State → Prob Action1 := fun k =>
        match k with
        | 0 => ⟨fun i => match i with
            | 0 => 0
            | 1 => 0
            | 2 => 63 * p / (1 - p)
            | 3 => (1 - 64 * p) / (1 - p),
          fun i => by
            fin_cases i <;> dsimp
            · exact le_rfl
            · exact le_rfl
            · exact div_nonneg (by linarith) (by linarith)
            · exact div_nonneg (by linarith) (by linarith),
          by simp [Fin.sum_univ_four]; field_simp [show 1 - p ≠ 0 by linarith]; ring⟩
        | 1 => ⟨fun i => if i = 2 then 1 else 0,
          fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_four]⟩
      let strat : Strat1 (N + 1) := cons1 s0 fun i _ =>
        match i with | 2 => σ | _ => zeroStrat1 N
      refine le_csSup hbdd_S ⟨strat, fun τ => ?_⟩
      rw [G_succ_eq p (le_of_lt hp0) (le_of_lt hp1)]
      have hpr2 : (1 - p) * (s0 0).val 2 + p * (s0 1).val 2 = 64 * p := by
        dsimp [s0]; field_simp [show 1 - p ≠ 0 by linarith]; ring
      have hpo2 : (if (1 - p) * (s0 0).val 2 + p * (s0 1).val 2 = 0 then p
          else p * (s0 1).val 2 / ((1 - p) * (s0 0).val 2 + p * (s0 1).val 2)) = 1 / 64 := by
        rw [hpr2, if_neg (by positivity)]; dsimp [s0]; field_simp [ne_of_gt hp0]
      have hpr3 : (1 - p) * (s0 0).val 3 + p * (s0 1).val 3 = 1 - 64 * p := by
        dsimp [s0]; field_simp [show 1 - p ≠ 0 by linarith]; ring
      have hpo3 : (if (1 - p) * (s0 0).val 3 + p * (s0 1).val 3 = 0 then p
          else p * (s0 1).val 3 / ((1 - p) * (s0 0).val 3 + p * (s0 1).val 3)) =
          if 1 - 64 * p = 0 then p else 0 := by
        rw [hpr3]; dsimp [s0]; split_ifs <;> simp
      have hpr0 : (1 - p) * (s0 0).val 0 + p * (s0 1).val 0 = 0 := by dsimp [s0]; ring
      have hpr1 : (1 - p) * (s0 0).val 1 + p * (s0 1).val 1 = 0 := by dsimp [s0]; ring
      simp only [Fin.sum_univ_four, shift1_cons1]
      have hs0 : strat 0 Fin.elim0 = s0 := rfl
      simp only [hs0, hpr0, hpr1, hpr2, hpr3, zero_mul, add_zero, zero_add]
      have hpo2_if : (if 64 * p = 0 then p else p * (s0 1).val 2 / (64 * p)) = 1 / 64 := by
        rw [← hpr2]; exact hpo2
      have hpo3_if : (if 1 - 64 * p = 0 then p else p * (s0 1).val 3 / (1 - 64 * p)) =
          if 1 - 64 * p = 0 then p else 0 := by
        split_ifs with h0
        · rfl
        · dsimp [s0]; simp
      have hsh2 : ∀ j, shift1 strat 2 j = σ := fun j => shift1_cons1 s0 _ 2 j
      have hsh3 : ∀ j, shift1 strat 3 j = zeroStrat1 N := fun j => shift1_cons1 s0 _ 3 j
      simp_rw [hpo2_if, hpo3_if, hsh2, hsh3]
      have hg2 := hG_avg_lb τ 2 (1 / 64) σ x hσ
      have hg3 : ∑ j : Action2, (τ 0 Fin.elim0).val j *
          G N (if 1 - 64 * p = 0 then p else 0) (zeroStrat1 N) (shift2 τ 3 j) = 0 := by
        simp_rw [G_zeroStrat1, mul_zero, Finset.sum_const_zero]
      have hs2 := hAp_lb (1 / 64) (by norm_num) (by norm_num) 2 τ
      have hs3 := hAp_lb (if 1 - 64 * p = 0 then p else 0)
        (by split_ifs <;> linarith) (by split_ifs <;> linarith) 3 τ
      rw [hg3]; nlinarith
    · push_neg at hle
      have hc_le : c ≤ (1 - p) * (64 / 63) := min_le_right _ _
      let s0 : State → Prob Action1 := fun k =>
        match k with
        | 0 => ⟨fun i => if i = 3 then 1 else 0,
          fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_four]⟩
        | 1 => ⟨fun i => match i with
            | 0 => 0
            | 1 => 0
            | 2 => (64 * p - 1) / (63 * p)
            | 3 => (1 - p) / (63 * p),
          fun i => by
            fin_cases i <;> dsimp
            · exact le_rfl
            · exact le_rfl
            · exact div_nonneg (by linarith) (by linarith)
            · exact div_nonneg (by linarith) (by linarith),
          by simp [Fin.sum_univ_four]; field_simp [ne_of_gt hp0]; ring⟩
      let strat : Strat1 (N + 1) := cons1 s0 fun i _ =>
        match i with | 3 => σ | _ => zeroStrat1 N
      refine le_csSup hbdd_S ⟨strat, fun τ => ?_⟩
      rw [G_succ_eq p (le_of_lt hp0) (le_of_lt hp1)]
      have hpr3 : (1 - p) * (s0 0).val 3 + p * (s0 1).val 3 = (1 - p) * (64 / 63) := by
        dsimp [s0]; field_simp [ne_of_gt hp0]; ring
      have hpo3 : (if (1 - p) * (s0 0).val 3 + p * (s0 1).val 3 = 0 then p
          else p * (s0 1).val 3 / ((1 - p) * (s0 0).val 3 + p * (s0 1).val 3)) = 1 / 64 := by
        rw [hpr3, if_neg (by nlinarith)]; dsimp [s0]; field_simp [ne_of_gt hp0, show 1 - p ≠ 0 by linarith]
      have hpr2 : (1 - p) * (s0 0).val 2 + p * (s0 1).val 2 = (64 * p - 1) / 63 := by
        dsimp [s0]; field_simp [ne_of_gt hp0]; ring
      have hpo2 : (if (1 - p) * (s0 0).val 2 + p * (s0 1).val 2 = 0 then p
          else p * (s0 1).val 2 / ((1 - p) * (s0 0).val 2 + p * (s0 1).val 2)) = 1 := by
        rw [hpr2, if_neg (by linarith)]; dsimp [s0]
        field_simp [ne_of_gt hp0, show 64 * p - 1 ≠ 0 by linarith]
        exact div_self (by linarith)
      have hpr0 : (1 - p) * (s0 0).val 0 + p * (s0 1).val 0 = 0 := by dsimp [s0]; ring
      have hpr1 : (1 - p) * (s0 0).val 1 + p * (s0 1).val 1 = 0 := by dsimp [s0]; ring
      simp only [Fin.sum_univ_four, shift1_cons1]
      have hs0 : strat 0 Fin.elim0 = s0 := rfl
      simp only [hs0, hpr0, hpr1, hpr2, hpr3, zero_mul, add_zero, zero_add]
      have hpo2_if : (if (64 * p - 1) / 63 = 0 then p else p * (s0 1).val 2 / ((64 * p - 1) / 63)) = 1 := by
        rw [← hpr2]; exact hpo2
      have hpo3_if : (if (1 - p) * (64 / 63) = 0 then p else p * (s0 1).val 3 / ((1 - p) * (64 / 63))) = 1 / 64 := by
        rw [← hpr3]; exact hpo3
      have hsh2 : ∀ j, shift1 strat 2 j = zeroStrat1 N := fun j => shift1_cons1 s0 _ 2 j
      have hsh3 : ∀ j, shift1 strat 3 j = σ := fun j => shift1_cons1 s0 _ 3 j
      simp_rw [hpo2_if, hpo3_if, hsh2, hsh3]
      have hg3 := hG_avg_lb τ 3 (1 / 64) σ x hσ
      have hg2 : ∑ j : Action2, (τ 0 Fin.elim0).val j *
          G N 1 (zeroStrat1 N) (shift2 τ 2 j) = 0 := by
        simp_rw [G_zeroStrat1, mul_zero, Finset.sum_const_zero]
      have hs2 := hAp_lb 1 (by norm_num) (by norm_num) 2 τ
      have hs3 := hAp_lb (1 / 64) (by norm_num) (by norm_num) 3 τ
      rw [hg2]; nlinarith
  -- Apply hach via csSup
  have hgv_le : gameValue N (1 / 64) ≤ (gameValue (N + 1) p + 2) / c := by
    refine csSup_le ⟨0, ⟨zeroStrat1 N, fun τ => by rw [G_zeroStrat1]⟩⟩ ?_
    rintro x ⟨σ, hσ⟩
    rw [le_div_iff₀ hc_pos]
    by_cases hx_nn : 0 ≤ x
    · linarith [hach x hx_nn ⟨σ, hσ⟩]
    · have hpos := zero_le_gameValue (N + 1) p hbdd_S
      nlinarith
  rw [le_div_iff₀ hc_pos] at hgv_le
  linarith

/-! ## 5. Main theorem: `V_N(p) → +∞` and `V_N(p) / √N → 0` for all `p ∈ (0, 1)` -/

/-- **Main Theorem (Answers Sandomirskiy 2016, arXiv:1509.01727v2, Section 5, bullet 3, p. 18):**
There exists a finite almost-fair repeated zero-sum game with incomplete information on one side
(`|I| = 4`, `|J| = 3`, `|K| = 2`, payoffs in `{-2, -1, 0, 1}`) whose value `V_N(p)` satisfies,
for every interior prior `p ∈ (0, 1)`:
1. `V_N(p) → +∞` as `N → ∞`, and
2. `V_N(p) / √N → 0` as `N → ∞`. -/
theorem sandomirskiy_subsqrt_almost_fair :
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      (∃ x : Prob Action1, ∀ j : Action2, 0 ≤ ∑ i : Action1, x.val i * Ap p i j) ∧
      (∃ y : Prob Action2, ∀ i : Action1, ∑ j : Action2, y.val j * Ap p i j ≤ 0)) ∧
    ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N : ℕ => gameValue N p) atTop atTop ∧
      Tendsto (fun N : ℕ => gameValue N p / Real.sqrt N) atTop (nhds 0) := by
  refine ⟨fun p hp => almost_fair p hp.1 hp.2, fun p hp => ?_⟩
  constructor
  · -- V_N(p) → +∞
    set c := min (64 * p) ((1 - p) * (64 / 63))
    have hc_pos : 0 < c := lt_min (by linarith [hp.1]) (by nlinarith [hp.2])
    have hlog_top : Tendsto (fun N : ℕ => c * ((1 / 96 : ℝ) * Real.log (N - 1 : ℕ) - 1) - 2)
        atTop atTop := by
      have hsub : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.sub_le_sub_right hab 1)
          (fun b => ⟨b + 1, by omega⟩)
      exact ((((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hsub)).const_mul_atTop
        (by norm_num)).atTop_add tendsto_const_nhds).const_mul_atTop hc_pos).atTop_add
        tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hlog_top
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h1 := gameValue_ge_log_at_64 (N - 1) (by omega)
    have h2 := gameValue_ge_scaled (N - 1) (by omega) p hp.1 hp.2
    have hN_eq : N - 1 + 1 = N := by omega
    rw [hN_eq] at h2
    linarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)]
  · -- V_N(p) / √N → 0 using log N ≤ 4 * √(√N)
    have hupper : Tendsto (fun N : ℕ => (8 * Real.log N + 26) / Real.sqrt N) atTop (nhds 0) := by
      have hlog_le : ∀ N : ℕ, 1 ≤ N →
          (8 * Real.log N + 26) / Real.sqrt N ≤ 58 / Real.sqrt (Real.sqrt N) := by
        intro N hN
        have hN_pos : (0 : ℝ) < N := by
          have : 0 < N := by omega
          exact_mod_cast this
        have hs1 : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
        have hs2 : 0 < Real.sqrt (Real.sqrt N) := Real.sqrt_pos.2 hs1
        have hs2_ge1 : 1 ≤ Real.sqrt (Real.sqrt N) := by
          calc (1 : ℝ) = Real.sqrt (Real.sqrt 1) := by simp
            _ ≤ Real.sqrt (Real.sqrt N) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hN))
        have hlog4 : Real.log N ≤ 4 * Real.sqrt (Real.sqrt N) := by
          have h1 := Real.log_le_sub_one_of_pos hs2
          rw [Real.log_sqrt (le_of_lt hs1), Real.log_sqrt (le_of_lt hN_pos)] at h1
          linarith
        have hsq : Real.sqrt N = Real.sqrt (Real.sqrt N) * Real.sqrt (Real.sqrt N) :=
          (Real.mul_self_sqrt (le_of_lt hs1)).symm
        rw [div_le_div_iff₀ hs1 hs2]
        nlinarith [hsq, hlog4, hs2_ge1]
      have h58 : Tendsto (fun N : ℕ => (58 : ℝ) / Real.sqrt (Real.sqrt N)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      refine squeeze_zero' ?_ ?_ h58
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        exact div_nonneg (by linarith [Real.log_nonneg hN_ge1]) (Real.sqrt_nonneg N)
      · filter_upwards [eventually_ge_atTop 1] with N hN
        exact hlog_le N hN
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact div_nonneg (zero_le_gameValue N p
        (bddAbove_gameValue N hN p (le_of_lt hp.1) (le_of_lt hp.2))) (Real.sqrt_nonneg N)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      exact div_le_div_of_nonneg_right
        (gameValue_le_log N hN p (le_of_lt hp.1) (le_of_lt hp.2)) (Real.sqrt_nonneg N)

#print axioms sandomirskiy_subsqrt_almost_fair

end SandomirskiySubsqrt
