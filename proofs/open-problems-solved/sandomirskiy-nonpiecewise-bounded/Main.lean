import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A non-piecewise almost-fair repeated zero-sum game with bounded values

This file resolves the open question from Fedor Sandomirskiy,
*"On repeated zero-sum games with incomplete information and asymptotically bounded values"*,
arXiv:1509.01727v2 (Dynamic Games and Applications 8(1), 2018), Section 5, p. 18:

> "Does there exist a non-piecewise almost-fair game with bounded values?"

Answer: **Yes.** We exhibit the explicit finite game with
`I = Fin 3` (Player 1, maximizing), `J = Fin 2` (Player 2, minimizing),
`K = Fin 2` (states of nature), and integer stage payoff matrices:

```
A 0 = [[0, 0], [0, -1], [0, 1]]
A 1 = [[0, 0], [1,  0], [-2, -1]]
```

For a prior `p = (1 - t, t)` on `Fin 2`, the non-revealing matrix is
`A_p = [[0, 0], [t, t - 1], [-2t, 1 - 2t]]`.
For a mixed strategy `y = (1 - s, s)` of Player 2, the expected row payoffs are:
- Row 0: `0`
- Row 1: `t - s`
- Row 2: `s - 2t`

We prove four facts with no `sorry` and no additional axioms:
1. `sando_almost_fair`: for every prior `p`, both players guarantee `0` in the
   non-revealing game (so its value is `0`).
2. `sando_not_piecewise`: there is no finite-range function `y* : Simplex 2 → Simplex 2`
   such that `y*(p)` guarantees `≤ 0` (i.e., is optimal for Player 2) in the non-revealing
   game for every prior `p`.
3. `sando_lower_bound`: for every horizon `N` and prior `p`, Player 1 has a behavioral
   strategy guaranteeing expected total payoff `≥ 0` against every Player 2 strategy.
4. `sando_upper_bound`: for every horizon `N`, prior `p`, and Player 1 behavioral strategy `σ`,
   Player 2 has a behavioral strategy `τ` keeping expected total payoff `≤ phi (p.1 1) ≤ 4`,
   where `phi t = if t ≤ 0 then 0 else -10 * t * Real.log t`.
   (Since the finite game has a value `V_N(p) = sup_σ inf_τ G_N(p, σ, τ)` by Kuhn's theorem
   and the minimax theorem, this yields `0 ≤ V_N(p) ≤ 10 / e < 4` for all `N` and `p`.)
-/

noncomputable section

namespace SandomirskiyNonpiecewise

/-- Probability simplex on `Fin n`: nonnegative weights summing to `1`. -/
def Simplex (n : ℕ) : Type :=
  { x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }

/-- Helper to build a point in `Simplex 2` from the weight `t ∈ [0, 1]` on state/action `1`. -/
def simplex2 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Simplex 2 :=
  ⟨fun i => if i = 0 then 1 - t else t, by
    constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]⟩

/-- The explicit 2-state, 3×2 stage payoff matrices `A_0` and `A_1`. -/
def A (k : Fin 2) (i : Fin 3) (j : Fin 2) : ℝ :=
  match k, i, j with
  | 0, 0, _ => 0
  | 0, 1, 0 => 0
  | 0, 1, 1 => -1
  | 0, 2, 0 => 0
  | 0, 2, 1 => 1
  | 1, 0, _ => 0
  | 1, 1, 0 => 1
  | 1, 1, 1 => 0
  | 1, 2, 0 => -2
  | 1, 2, 1 => -1

/-- Non-revealing expected payoff matrix `A_p = ∑_k p_k A_k`. -/
def nonRevMatrix (p : Simplex 2) (i : Fin 3) (j : Fin 2) : ℝ :=
  ∑ k : Fin 2, p.1 k * A k i j

/-- Expected payoff of row `i` against mixed column strategy `y` in the non-revealing game. -/
def nrRowPayoff (p : Simplex 2) (y : Simplex 2) (i : Fin 3) : ℝ :=
  ∑ j : Fin 2, nonRevMatrix p i j * y.1 j

/-- Explicit formula for the three row payoffs in terms of `t = p(1)` and `s = y(1)`. -/
lemma nrRowPayoff_eq (p : Simplex 2) (y : Simplex 2) (i : Fin 3) :
    nrRowPayoff p y i =
      match i with
      | 0 => 0
      | 1 => p.1 1 - y.1 1
      | 2 => y.1 1 - 2 * p.1 1 := by
  have hp : p.1 0 = 1 - p.1 1 := by
    have h := p.2.2; simp [Fin.sum_univ_two] at h; linarith
  have hy : y.1 0 = 1 - y.1 1 := by
    have h := y.2.2; simp [Fin.sum_univ_two] at h; linarith
  fin_cases i <;>
    simp [nrRowPayoff, nonRevMatrix, Fin.sum_univ_two, A, hp, hy] <;> ring

/-- Almost-fair: for every prior `p`, the non-revealing game has value `0`.
    Specifically, Player 1 has a mixed strategy guaranteeing `≥ 0`,
    and Player 2 has a mixed strategy guaranteeing `≤ 0`. -/
def IsAlmostFair : Prop :=
  ∀ p : Simplex 2,
    (∃ x : Simplex 3, ∀ j : Fin 2, 0 ≤ ∑ i : Fin 3, x.1 i * nonRevMatrix p i j) ∧
    (∃ y : Simplex 2, ∀ i : Fin 3, nrRowPayoff p y i ≤ 0)

theorem sando_almost_fair : IsAlmostFair := by
  intro p
  have hp0 : 0 ≤ p.1 1 := p.2.1 1
  have hp1 : p.1 1 ≤ 1 := by
    have h := p.2.2; simp [Fin.sum_univ_two] at h; linarith [p.2.1 0]
  constructor
  · -- Player 1 plays pure action 0, yielding 0 against every column.
    refine ⟨⟨fun i => if i = 0 then 1 else 0, by
      constructor
      · intro i; fin_cases i <;> simp
      · simp⟩, ?_⟩
    intro j
    fin_cases j <;> simp [nonRevMatrix, Fin.sum_univ_two, A]
  · -- Player 2 plays y = (1 - t, t) with t = p(1), yielding (0, 0, -t) ≤ 0.
    refine ⟨simplex2 (p.1 1) hp0 hp1, ?_⟩
    intro i
    rw [nrRowPayoff_eq]
    fin_cases i <;> simp [simplex2]
    linarith

/-- Definition 2.1 of Sandomirskiy (2018): a game is *piecewise* if there exists a
    finite-valued selection of optimal strategies for Player 2 in the non-revealing game.
    Since the game is almost-fair (value 0 everywhere), `y` is optimal for Player 2 at `p`
    iff every row payoff against `y` is `≤ 0`. -/
def IsPiecewise : Prop :=
  ∃ y : Simplex 2 → Simplex 2,
    (Set.range y).Finite ∧ ∀ p : Simplex 2, ∀ i : Fin 3, nrRowPayoff p (y p) i ≤ 0

theorem sando_not_piecewise : ¬ IsPiecewise := by
  rintro ⟨y, hfin, hopt⟩
  -- Consider the finite set of positive second coordinates of strategies in `range y`.
  let S : Set ℝ := { s : ℝ | 0 < s ∧ ∃ p : Simplex 2, (y p).1 1 = s }
  have hSfin : S.Finite := by
    have hproj : ((fun z : Simplex 2 => z.1 1) '' Set.range y).Finite := hfin.image _
    refine hproj.subset ?_
    rintro s ⟨_, p, rfl⟩
    exact ⟨y p, ⟨p, rfl⟩, rfl⟩
  -- Choose ε ∈ (0, 1] such that no element of S lies in (0, ε).
  have hε : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ s ∈ S, ε ≤ s := by
    by_cases hne : S.Nonempty
    · have hfinS := hSfin.toFinset
      have hne' : hSfin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hSfin).mpr hne
      let m := hSfin.toFinset.min' hne'
      have hm_mem : m ∈ S := (Set.Finite.mem_toFinset hSfin).mp (Finset.min'_mem _ hne')
      have hm_pos : 0 < m := hm_mem.1
      have hm_le1 : m ≤ 1 := by
        rcases hm_mem.2 with ⟨p, hp⟩
        rw [← hp]
        have h := (y p).2.2; simp [Fin.sum_univ_two] at h; linarith [(y p).2.1 0]
      exact ⟨m, hm_pos, hm_le1, fun s hs =>
        Finset.min'_le _ s ((Set.Finite.mem_toFinset hSfin).mpr hs)⟩
    · refine ⟨1, by norm_num, le_rfl, ?_⟩
      intro s hs
      exact absurd ⟨s, hs⟩ hne
  rcases hε with ⟨ε, hε_pos, hε_le1, hε_min⟩
  -- Evaluate Player 2's selection at prior p with p(1) = ε / 3.
  let p0 : Simplex 2 := simplex2 (ε / 3) (by linarith) (by linarith)
  have hrow1 := hopt p0 1
  have hrow2 := hopt p0 2
  rw [nrRowPayoff_eq] at hrow1 hrow2
  have hp0_val : p0.1 1 = ε / 3 := by simp [p0, simplex2]
  rw [hp0_val] at hrow1 hrow2
  have hlow : ε / 3 ≤ (y p0).1 1 := by linarith
  have hhigh : (y p0).1 1 ≤ 2 * ε / 3 := by linarith
  have hmem : (y p0).1 1 ∈ S := ⟨by linarith, p0, rfl⟩
  have hge := hε_min ((y p0).1 1) hmem
  linarith

/-! ## Repeated game with behavioral strategies -/

/-- Behavioral strategy for the informed player (Player 1) in the `N`-stage game. -/
def Strat1 : ℕ → Type
  | 0 => Unit
  | N + 1 => (Fin 2 → Simplex 3) × (Fin 3 → Fin 2 → Strat1 N)

/-- Behavioral strategy for the uninformed player (Player 2) in the `N`-stage game. -/
def Strat2 : ℕ → Type
  | 0 => Unit
  | N + 1 => Simplex 2 × (Fin 3 → Fin 2 → Strat2 N)

/-- Expected total payoff in the `N`-stage game conditional on the true state `k`. -/
def payoffK : (N : ℕ) → Fin 2 → Strat1 N → Strat2 N → ℝ
  | 0, _, _, _ => 0
  | N + 1, k, (σ1, σ'), (τ1, τ') =>
      ∑ i : Fin 3, ∑ j : Fin 2, (σ1 k).1 i * τ1.1 j * (A k i j + payoffK N k (σ' i j) (τ' i j))

/-- Expected total payoff `G_N(p, σ, τ)` under prior `p ∈ Δ(Fin 2)`. -/
def expectedPayoff (N : ℕ) (p : Simplex 2) (σ : Strat1 N) (τ : Strat2 N) : ℝ :=
  ∑ k : Fin 2, p.1 k * payoffK N k σ τ

/-- Always-play-row-0 strategy for Player 1. -/
def zeroStrat1 : (N : ℕ) → Strat1 N
  | 0 => ()
  | N + 1 =>
      (fun _ => ⟨fun i => if i = 0 then 1 else 0, by
        constructor
        · intro i; fin_cases i <;> simp
        · simp⟩,
       fun _ _ => zeroStrat1 N)

lemma payoffK_zeroStrat1 (N : ℕ) (k : Fin 2) (τ : Strat2 N) :
    payoffK N k (zeroStrat1 N) τ = 0 := by
  induction N generalizing k with
  | zero => rfl
  | succ N ih =>
    rcases τ with ⟨τ1, τ'⟩
    simp only [payoffK, zeroStrat1, ih, add_zero]
    fin_cases k <;> simp [Fin.sum_univ_two, A]

/-- Lower bound: for every `N` and prior `p`, Player 1 guarantees payoff `≥ 0`. -/
theorem sando_lower_bound (N : ℕ) (p : Simplex 2) :
    ∃ σ : Strat1 N, ∀ τ : Strat2 N, 0 ≤ expectedPayoff N p σ τ := by
  refine ⟨zeroStrat1 N, fun τ => ?_⟩
  simp [expectedPayoff, payoffK_zeroStrat1]

/-! ## Elementary Lyapunov function and superharmonic inequality -/

/-- Superharmonic upper-bound function `φ(t) = -10 t log t` for `t > 0`, `φ(0) = 0`. -/
def phi (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else -10 * t * Real.log t

/-- Stage-1 worst-case payoff function `f(p, s) = max(0, p - s, s - 2p)`. -/
def fStage (p s : ℝ) : ℝ :=
  max 0 (max (p - s) (s - 2 * p))

/-- Nonnegativity of `φ` on `[0, 1]`. -/
lemma phi_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ phi t := by
  unfold phi
  split_ifs with h
  · exact le_rfl
  · have ht_pos : 0 < t := lt_of_not_ge h
    have hlog : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt ht_pos) h1
    nlinarith

/-- Uniform upper bound `φ(t) ≤ 10 / e` for all `t ∈ [0, 1]`. -/
lemma phi_le_bound {t : ℝ} (h0 : 0 ≤ t) : phi t ≤ 10 / Real.exp 1 := by
  unfold phi
  split_ifs with h
  · positivity
  · have ht_pos : 0 < t := lt_of_not_ge h
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    -- Apply log x ≤ x - 1 to x = 1 / (t * e)
    have hx_pos : 0 < 1 / (t * Real.exp 1) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hx_pos
    have hlog_eq : Real.log (1 / (t * Real.exp 1)) = -Real.log t - 1 := by
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt ht_pos) (ne_of_gt he_pos), Real.log_exp]
      ring
    rw [hlog_eq] at hlog
    have hmul : t * (-Real.log t) ≤ t * (1 / (t * Real.exp 1)) := by nlinarith
    have hrhs : t * (1 / (t * Real.exp 1)) = 1 / Real.exp 1 := by
      field_simp [ne_of_gt ht_pos, ne_of_gt he_pos]
    rw [hrhs] at hmul
    have hmul10 : 10 * (t * -Real.log t) ≤ 10 * (1 / Real.exp 1) := by linarith
    have heq1 : -10 * t * Real.log t = 10 * (t * -Real.log t) := by ring
    have heq2 : 10 * (1 / Real.exp 1) = 10 / Real.exp 1 := by ring
    linarith

lemma ten_div_exp_le_four : 10 / Real.exp 1 ≤ 4 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_le_iff₀ he_pos]
  linarith

/-- Key helper: `log (4/3) ≤ 3/10`. -/
lemma log_four_thirds_le : Real.log (4 / 3 : ℝ) ≤ 3 / 10 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hle : (4 / 3 : ℝ) ≤ Real.exp (3 / 10) := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 4 / 3) hle
  rwa [Real.log_exp] at hlog

/-- Key helper: `1/3 ≤ log (3/2)`. -/
lemma one_third_le_log_three_halves : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  have he : Real.exp 1 < 27 / 8 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    by_contra h
    push Not at h
    have h3 : (3 / 2 : ℝ) ^ 3 < (Real.exp (1 / 3 : ℝ)) ^ 3 := by
      gcongr
    rw [hpow] at h3
    norm_num at h3
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at hlog

/-- Normalized entropy divergence `g(r) = r log r - r + 1` satisfies
    `max(0, r - 3/2, 3/2 - 2r) ≤ 10 g(r)` for all `r ≥ 0`. -/
lemma scaled_divergence_bound {r : ℝ} (hr : 0 ≤ r) :
    max 0 (max (r - 3 / 2) (3 / 2 - 2 * r)) ≤
      10 * (if r ≤ 0 then 1 else r * Real.log r - r + 1) := by
  split_ifs with h0
  · have hr0 : r = 0 := le_antisymm h0 hr
    subst hr0
    norm_num
  · have hr_pos : 0 < r := lt_of_not_ge h0
    -- Nonnegativity of g(r) = r log r - r + 1 from log(1/r) ≤ 1/r - 1
    have hg_nonneg : 0 ≤ r * Real.log r - r + 1 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 / r by positivity)
      rw [one_div, Real.log_inv] at h
      have hmul : r * (-Real.log r) ≤ r * (r⁻¹ - 1) := by nlinarith
      have hrhs : r * (r⁻¹ - 1) = 1 - r := by field_simp [ne_of_gt hr_pos]
      rw [hrhs] at hmul
      linarith
    refine max_le (by linarith) (max_le ?_ ?_)
    · -- Case r - 3/2 ≤ 10 g(r)
      by_cases hbig : r ≤ 3 / 2
      · linarith
      · push Not at hbig
        -- Tangent bound at r0 = 3/2: log(3/(2r)) ≤ 3/(2r) - 1
        have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 2 : ℝ) / r by positivity)
        rw [Real.log_div (by norm_num : (3 / 2 : ℝ) ≠ 0) (ne_of_gt hr_pos)] at h
        have hmul : r * (Real.log (3 / 2) - Real.log r) ≤ r * ((3 / 2 : ℝ) / r - 1) := by
          nlinarith
        have hrhs : r * ((3 / 2 : ℝ) / r - 1) = 3 / 2 - r := by
          field_simp [ne_of_gt hr_pos]
        rw [hrhs] at hmul
        have htan : r * Real.log (3 / 2) - 1 / 2 ≤ r * Real.log r - r + 1 := by linarith
        have hlog := one_third_le_log_three_halves
        have hlb : r / 3 - 1 / 2 ≤ r * Real.log (3 / 2) - 1 / 2 := by nlinarith
        linarith
    · -- Case 3/2 - 2r ≤ 10 g(r)
      by_cases hsmall : 3 / 4 ≤ r
      · linarith
      · push Not at hsmall
        -- Tangent bound at r0 = 3/4: log(3/(4r)) ≤ 3/(4r) - 1
        have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 : ℝ) / r by positivity)
        rw [Real.log_div (by norm_num : (3 / 4 : ℝ) ≠ 0) (ne_of_gt hr_pos)] at h
        have hmul : r * (Real.log (3 / 4) - Real.log r) ≤ r * ((3 / 4 : ℝ) / r - 1) := by
          nlinarith
        have hrhs : r * ((3 / 4 : ℝ) / r - 1) = 3 / 4 - r := by
          field_simp [ne_of_gt hr_pos]
        rw [hrhs] at hmul
        have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
          have : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
          rw [this, Real.log_inv]
        rw [hlog34] at hmul
        have hlog := log_four_thirds_le
        have htan : 1 / 4 - r * Real.log (4 / 3 : ℝ) ≤ r * Real.log r - r + 1 := by linarith
        have hlb : 1 / 4 - (3 / 10 : ℝ) * r ≤ 1 / 4 - r * Real.log (4 / 3 : ℝ) := by nlinarith
        linarith

/-- Supporting hyperplane (superharmonic) inequality for `φ` at any `p0 ∈ (0, 1]`. -/
lemma phi_superharmonic_step {p0 p : ℝ} (hp0_pos : 0 < p0) (hp_nonneg : 0 ≤ p) (hp_le1 : p ≤ 1) :
    fStage p (min 1 (3 / 2 * p0)) + phi p ≤
      phi p0 + (-10 * (Real.log p0 + 1)) * (p - p0) := by
  have hf_le : fStage p (min 1 (3 / 2 * p0)) ≤ p0 * max 0 (max (p / p0 - 3 / 2) (3 / 2 - 2 * (p / p0))) := by
    unfold fStage
    have h1 : 0 ≤ p0 * max 0 (max (p / p0 - 3 / 2) (3 / 2 - 2 * (p / p0))) :=
      mul_nonneg (le_of_lt hp0_pos) (le_max_left _ _)
    refine max_le h1 (max_le ?_ ?_)
    · by_cases hmin : 3 / 2 * p0 ≤ 1
      · rw [min_eq_right hmin]
        have : p - 3 / 2 * p0 = p0 * (p / p0 - 3 / 2) := by field_simp [ne_of_gt hp0_pos]
        rw [this]
        exact mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hp0_pos)
      · push Not at hmin
        rw [min_eq_left (le_of_lt hmin)]
        linarith
    · have hmin_le : min 1 (3 / 2 * p0) ≤ 3 / 2 * p0 := min_le_right _ _
      have hsub : min 1 (3 / 2 * p0) - 2 * p ≤ 3 / 2 * p0 - 2 * p := by linarith
      have : 3 / 2 * p0 - 2 * p = p0 * (3 / 2 - 2 * (p / p0)) := by field_simp [ne_of_gt hp0_pos]
      calc min 1 (3 / 2 * p0) - 2 * p
          ≤ 3 / 2 * p0 - 2 * p := hsub
        _ = p0 * (3 / 2 - 2 * (p / p0)) := this
        _ ≤ p0 * max 0 (max (p / p0 - 3 / 2) (3 / 2 - 2 * (p / p0))) :=
            mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hp0_pos)
  have hdiv := scaled_divergence_bound (div_nonneg hp_nonneg (le_of_lt hp0_pos))
  have hscaled : p0 * max 0 (max (p / p0 - 3 / 2) (3 / 2 - 2 * (p / p0))) ≤
      p0 * (10 * (if p / p0 ≤ 0 then 1 else (p / p0) * Real.log (p / p0) - p / p0 + 1)) :=
    mul_le_mul_of_nonneg_left hdiv (le_of_lt hp0_pos)
  have hident : p0 * (10 * (if p / p0 ≤ 0 then 1 else (p / p0) * Real.log (p / p0) - p / p0 + 1)) =
      phi p0 + (-10 * (Real.log p0 + 1)) * (p - p0) - phi p := by
    unfold phi
    have hp0_not_le : ¬ (p0 ≤ 0) := not_le_of_gt hp0_pos
    rw [ite_eq_right hp0_not_le]
    by_cases hp0' : p ≤ 0
    · have hp_eq : p = 0 := le_antisymm hp0' hp_nonneg
      subst hp_eq
      simp; ring
    · have hp_pos : 0 < p := lt_of_not_ge hp0'
      have hdiv_not_le : ¬ (p / p0 ≤ 0) := not_le_of_gt (div_pos hp_pos hp0_pos)
      rw [ite_eq_right hdiv_not_le, ite_eq_right hp0', Real.log_div (ne_of_gt hp_pos) (ne_of_gt hp0_pos)]
      field_simp [ne_of_gt hp0_pos]
      ring
  linarith

/-! ## Inductive proof of the uniform upper bound on `G_N` -/

/-- Exact value of `∑_j y_j A_{k,i,j}` in terms of `s = y(1)`. -/
lemma stage_col_expect (k : Fin 2) (i : Fin 3) (y : Simplex 2) :
    ∑ j : Fin 2, y.1 j * A k i j =
      match k, i with
      | 0, 0 => 0
      | 0, 1 => -y.1 1
      | 0, 2 => y.1 1
      | 1, 0 => 0
      | 1, 1 => 1 - y.1 1
      | 1, 2 => y.1 1 - 2 := by
  have hy : y.1 0 = 1 - y.1 1 := by
    have h := y.2.2; simp [Fin.sum_univ_two] at h; linarith
  fin_cases k <;> fin_cases i <;> simp [Fin.sum_univ_two, A, hy]
  ring

/-- For any prior `p` and any `N`, Player 2 can hold every Player 1 strategy `σ`
    to at most `φ(p(1))` in expected total payoff. -/
theorem sando_upper_bound_phi :
    ∀ (N : ℕ) (p : Simplex 2) (σ : Strat1 N),
      ∃ τ : Strat2 N, expectedPayoff N p σ τ ≤ phi (p.1 1)
  | 0, p, _ => by
    refine ⟨(), ?_⟩
    simp only [expectedPayoff, payoffK, mul_zero, Finset.sum_const_zero]
    have hp0 : 0 ≤ p.1 1 := p.2.1 1
    have hp1 : p.1 1 ≤ 1 := by
      have h := p.2.2; simp [Fin.sum_univ_two] at h; linarith [p.2.1 0]
    exact phi_nonneg hp0 hp1
  | N + 1, p, (σ1, σ') => by
    have hp0_nonneg : 0 ≤ p.1 1 := p.2.1 1
    have hp0_le1 : p.1 1 ≤ 1 := by
      have h := p.2.2; simp [Fin.sum_univ_two] at h; linarith [p.2.1 0]
    -- Stage-1 mixed action of Player 2: s0 = min(1, 3/2 * p(1)).
    let s0 : ℝ := min 1 (3 / 2 * p.1 1)
    have hs0_nonneg : 0 ≤ s0 := le_min (by norm_num) (by linarith)
    have hs0_le1 : s0 ≤ 1 := min_le_left _ _
    let τ1 : Simplex 2 := simplex2 s0 hs0_nonneg hs0_le1
    have hτ1_val : τ1.1 1 = s0 := by simp [τ1, simplex2]
    -- Marginal probability of Player 1 playing action i at stage 1.
    let q : Fin 3 → ℝ := fun i => p.1 0 * (σ1 0).1 i + p.1 1 * (σ1 1).1 i
    have hq_nonneg : ∀ i, 0 ≤ q i := fun i =>
      add_nonneg (mul_nonneg (p.2.1 0) ((σ1 0).2.1 i)) (mul_nonneg (p.2.1 1) ((σ1 1).2.1 i))
    have hq_sum : ∑ i : Fin 3, q i = 1 := by
      simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, (σ1 0).2.2, (σ1 1).2.2, mul_one]
      have h := p.2.2; simp [Fin.sum_univ_two] at h; linarith
    -- Posterior distribution of k given Player 1's stage-1 action i.
    let post : Fin 3 → Simplex 2 := fun i =>
      if h : q i = 0 then p
      else
        have hpos : 0 < q i := lt_of_le_of_ne (hq_nonneg i) (Ne.symm h)
        ⟨fun k => p.1 k * (σ1 k).1 i / q i, by
          constructor
          · intro k; exact div_nonneg (mul_nonneg (p.2.1 k) ((σ1 k).2.1 i)) (le_of_lt hpos)
          · simp [Fin.sum_univ_two]
            rw [← add_div]
            exact div_self h⟩
    have hpost_val : ∀ (i : Fin 3) (_hqi : q i ≠ 0) (k : Fin 2),
        (post i).1 k = p.1 k * (σ1 k).1 i / q i := by
      intro i hqi k
      dsimp only [post]
      split_ifs with h
      · exact absurd h hqi
      · simp [h]
    -- Choose optimal continuation strategy τ'(i, j) by induction hypothesis at posterior post(i).
    have hcont : ∀ (i : Fin 3) (j : Fin 2),
        ∃ τij : Strat2 N, expectedPayoff N (post i) (σ' i j) τij ≤ phi ((post i).1 1) :=
      fun i j => sando_upper_bound_phi N (post i) (σ' i j)
    choose τ' hτ' using hcont
    refine ⟨(τ1, τ'), ?_⟩
    -- Rewrite expected total payoff grouped by (i, j).
    have hrewrite :
        expectedPayoff (N + 1) p (σ1, σ') (τ1, τ') =
          ∑ i : Fin 3, q i * (∑ j : Fin 2, τ1.1 j *
            (if q i = 0 then 0
             else (∑ k : Fin 2, (post i).1 k * A k i j) +
                  expectedPayoff N (post i) (σ' i j) (τ' i j))) := by
      simp only [expectedPayoff, payoffK]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hqi : q i = 0
      · simp only [hqi, ite_true, mul_zero, Finset.sum_const_zero]
        have h00 : p.1 0 * (σ1 0).1 i = 0 := by
          have ha := mul_nonneg (p.2.1 0) ((σ1 0).2.1 i)
          have hb := mul_nonneg (p.2.1 1) ((σ1 1).2.1 i)
          dsimp [q] at hqi; linarith
        have h11 : p.1 1 * (σ1 1).1 i = 0 := by
          have ha := mul_nonneg (p.2.1 0) ((σ1 0).2.1 i)
          have hb := mul_nonneg (p.2.1 1) ((σ1 1).2.1 i)
          dsimp [q] at hqi; linarith
        simp only [Fin.sum_univ_two]
        calc p.1 0 * ((σ1 0).1 i * τ1.1 0 * (A 0 i 0 + payoffK N 0 (σ' i 0) (τ' i 0))) +
               p.1 0 * ((σ1 0).1 i * τ1.1 1 * (A 0 i 1 + payoffK N 0 (σ' i 1) (τ' i 1))) +
               (p.1 1 * ((σ1 1).1 i * τ1.1 0 * (A 1 i 0 + payoffK N 1 (σ' i 0) (τ' i 0))) +
                p.1 1 * ((σ1 1).1 i * τ1.1 1 * (A 1 i 1 + payoffK N 1 (σ' i 1) (τ' i 1))))
            = (p.1 0 * (σ1 0).1 i) *
                (τ1.1 0 * (A 0 i 0 + payoffK N 0 (σ' i 0) (τ' i 0)) +
                 τ1.1 1 * (A 0 i 1 + payoffK N 0 (σ' i 1) (τ' i 1))) +
              (p.1 1 * (σ1 1).1 i) *
                (τ1.1 0 * (A 1 i 0 + payoffK N 1 (σ' i 0) (τ' i 0)) +
                 τ1.1 1 * (A 1 i 1 + payoffK N 1 (σ' i 1) (τ' i 1))) := by ring
          _ = 0 := by rw [h00, h11]; ring
      · simp only [ite_eq_right hqi, hpost_val i hqi, Fin.sum_univ_two]
        field_simp [hqi]
        ring
    rw [hrewrite]
    -- Bound each action i's contribution by q(i) * (fStage(post(i).1 1, s0) + phi(post(i).1 1)).
    have hstep1 :
        ∑ i : Fin 3, q i * (∑ j : Fin 2, τ1.1 j *
          (if q i = 0 then 0
           else (∑ k : Fin 2, (post i).1 k * A k i j) +
                expectedPayoff N (post i) (σ' i j) (τ' i j)))
        ≤ ∑ i : Fin 3, q i * (fStage ((post i).1 1) s0 + phi ((post i).1 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hqi : q i = 0
      · simp [hqi]
      · simp only [ite_eq_right hqi]
        refine mul_le_mul_of_nonneg_left ?_ (hq_nonneg i)
        calc ∑ j : Fin 2, τ1.1 j * ((∑ k : Fin 2, (post i).1 k * A k i j) +
                expectedPayoff N (post i) (σ' i j) (τ' i j))
            ≤ ∑ j : Fin 2, τ1.1 j * ((∑ k : Fin 2, (post i).1 k * A k i j) +
                phi ((post i).1 1)) := by
              refine Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (by linarith [hτ' i j]) (τ1.2.1 j)
          _ = (∑ k : Fin 2, (post i).1 k * (∑ j : Fin 2, τ1.1 j * A k i j)) +
                phi ((post i).1 1) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, τ1.2.2, one_mul]
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun j _ => by ring
          _ = nrRowPayoff (post i) τ1 i + phi ((post i).1 1) := by
              congr 1
              simp only [nrRowPayoff, nonRevMatrix]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun j _ => by ring
          _ ≤ fStage ((post i).1 1) s0 + phi ((post i).1 1) := by
              suffices nrRowPayoff (post i) τ1 i ≤ fStage ((post i).1 1) s0 by linarith
              rw [nrRowPayoff_eq, hτ1_val]
              unfold fStage
              fin_cases i
              · exact le_max_left _ _
              · exact le_trans (le_max_left _ _) (le_max_right _ _)
              · exact le_trans (le_max_right _ _) (le_max_right _ _)
    refine le_trans hstep1 ?_
    -- Split into p(1) = 0 and p(1) > 0.
    by_cases hp0_zero : p.1 1 = 0
    · -- At p(1) = 0, every positive-probability posterior also has post(i).1 1 = 0.
      have hsum_zero : ∑ i : Fin 3, q i * (fStage ((post i).1 1) s0 + phi ((post i).1 1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hqi : q i = 0
        · simp [hqi]
        · have hpost1 : (post i).1 1 = 0 := by
            rw [hpost_val i hqi 1, hp0_zero]
            simp
          have hs0_zero : s0 = 0 := by simp [s0, hp0_zero]
          simp [hpost1, hs0_zero, fStage, phi]
      rw [hsum_zero, hp0_zero]
      simp [phi]
    · have hp0_pos : 0 < p.1 1 := lt_of_le_of_ne hp0_nonneg (Ne.symm hp0_zero)
      let lam : ℝ := -10 * (Real.log (p.1 1) + 1)
      have hstep2 :
          ∑ i : Fin 3, q i * (fStage ((post i).1 1) s0 + phi ((post i).1 1))
          ≤ ∑ i : Fin 3, q i * (phi (p.1 1) + lam * ((post i).1 1 - p.1 1)) := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ?_ (hq_nonneg i)
        have hpi0 : 0 ≤ (post i).1 1 := (post i).2.1 1
        have hpi1 : (post i).1 1 ≤ 1 := by
          have h := (post i).2.2; simp [Fin.sum_univ_two] at h; linarith [(post i).2.1 0]
        exact phi_superharmonic_step hp0_pos hpi0 hpi1
      refine le_trans hstep2 ?_
      -- By Bayes' rule, ∑_i q(i) * post(i)(1) = p(1), so the linear term vanishes.
      have hbayes : ∑ i : Fin 3, q i * (post i).1 1 = p.1 1 := by
        have hterm : ∀ i : Fin 3, q i * (post i).1 1 = p.1 1 * (σ1 1).1 i := by
          intro i
          by_cases hqi : q i = 0
          · simp only [hqi, zero_mul]
            have ha := mul_nonneg (p.2.1 0) ((σ1 0).2.1 i)
            have hb := mul_nonneg (p.2.1 1) ((σ1 1).2.1 i)
            dsimp [q] at hqi
            linarith
          · rw [hpost_val i hqi 1]
            field_simp [hqi]
        simp_rw [hterm, ← Finset.mul_sum, (σ1 1).2.2, mul_one]
      have hcancel :
          ∑ i : Fin 3, q i * (phi (p.1 1) + lam * ((post i).1 1 - p.1 1)) = phi (p.1 1) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum, one_mul]
        have hlin : ∑ i : Fin 3, q i * (lam * ((post i).1 1 - p.1 1)) =
            lam * (∑ i : Fin 3, q i * (post i).1 1 - (∑ i : Fin 3, q i) * p.1 1) := by
          simp only [Fin.sum_univ_three]; ring
        rw [hlin, hbayes, hq_sum, one_mul, sub_self, mul_zero, add_zero]
      rw [hcancel]

/-- Uniform horizon-free upper bound: `G_N(p, σ, τ) ≤ 4` (in fact `≤ 10 / e`). -/
theorem sando_upper_bound (N : ℕ) (p : Simplex 2) (σ : Strat1 N) :
    ∃ τ : Strat2 N, expectedPayoff N p σ τ ≤ 4 := by
  obtain ⟨τ, hτ⟩ := sando_upper_bound_phi N p σ
  refine ⟨τ, le_trans hτ (le_trans (phi_le_bound (p.2.1 1)) ten_div_exp_le_four)⟩

/-- Combined answer to Sandomirskiy (2018), Section 5, p. 18:
    the explicit 2-state, 3×2 game `(A_0, A_1)` is almost-fair, is not piecewise,
    and has uniformly bounded repeated-game values `0 ≤ V_N(p) ≤ 4` for all `N` and `p`. -/
theorem sandomirskiy_nonpiecewise_bounded :
    IsAlmostFair ∧
    ¬ IsPiecewise ∧
    (∀ (N : ℕ) (p : Simplex 2),
      (∃ σ : Strat1 N, ∀ τ : Strat2 N, 0 ≤ expectedPayoff N p σ τ) ∧
      (∀ σ : Strat1 N, ∃ τ : Strat2 N, expectedPayoff N p σ τ ≤ 4)) :=
  ⟨sando_almost_fair, sando_not_piecewise,
    fun N p => ⟨sando_lower_bound N p, sando_upper_bound N p⟩⟩

#print axioms sandomirskiy_nonpiecewise_bounded

end SandomirskiyNonpiecewise
