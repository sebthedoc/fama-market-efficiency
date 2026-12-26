import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
Non-even fire sale games of Bertschinger, Hoefer, Krogmann, Lenzner, Schuldenzucker and Wilhelmi
(arXiv 2206.14429v3, Section 6, pp. 17–18, and Section 7, p. 19), and a concrete 2-agent, 2-asset
game with `α = 1` and strictly increasing linear price impact that has no pure Nash equilibrium.
-/

namespace NonEvenFireSale

/-- The data of a fire sale game: agents `N`, liquid assets `M`. -/
structure Game (N M : Type) where
  /-- illiquid assets of each agent -/
  aI : N → ℝ
  /-- liabilities of each agent -/
  l : N → ℝ
  /-- holding of asset `j` by agent `i` before any sale -/
  x : N → M → ℝ
  /-- price of asset `j` as a function of the amount that has not been sold -/
  p : M → ℝ → ℝ
  /-- implementation shortfall: share of a sale paid at the post-sale price -/
  α : ℝ
  /-- largest leverage allowed -/
  lam : ℝ

variable {N M : Type} [Fintype N] [DecidableEq N] [Fintype M]

/-- The conditions of the paper on the data. (The price before sales is `p j 1`.) -/
structure Game.Valid (g : Game N M) : Prop where
  aI_pos : ∀ i, 0 < g.aI i
  l_nonneg : ∀ i, 0 ≤ g.l i
  x_mem : ∀ i j, g.x i j ∈ Set.Icc (0 : ℝ) 1
  x_sum : ∀ j, ∑ i, g.x i j = 1
  p_zero : ∀ j, g.p j 0 = 0
  p_cont : ∀ j, ContinuousOn (g.p j) (Set.Icc 0 1)
  p_mono : ∀ j, StrictMonoOn (g.p j) (Set.Icc 0 1)
  α_mem : g.α ∈ Set.Icc (0 : ℝ) 1
  lam_gt : 1 < g.lam

/-- Linear price impact: `p_j(X) = p_j^0 * X` for every asset `j`. -/
def Game.LinearPrices (g : Game N M) : Prop :=
  ∀ j X, g.p j X = g.p j 1 * X

/-- Amount of asset `j` that has not been sold under non-even strategy profile `y`. -/
def Game.kept (g : Game N M) (y : N → M → ℝ) (j : M) : ℝ :=
  ∑ i, y i j * g.x i j

/-- Price of asset `j` after the sales. -/
def Game.price (g : Game N M) (y : N → M → ℝ) (j : M) : ℝ :=
  g.p j (g.kept y j)

/-- Value of the remaining asset holdings of agent `i`: `a_i(y)`. -/
def Game.assets (g : Game N M) (y : N → M → ℝ) (i : N) : ℝ :=
  g.aI i + ∑ j, y i j * g.x i j * g.price y j

/-- Revenue of agent `i` from her sales: `Δ_i(y)`. -/
def Game.revenue (g : Game N M) (y : N → M → ℝ) (i : N) : ℝ :=
  ∑ j, (1 - y i j) * g.x i j * ((1 - g.α) * g.p j 1 + g.α * g.price y j)

/-- Equity `e_i(y)`. -/
def Game.equity (g : Game N M) (y : N → M → ℝ) (i : N) : ℝ :=
  g.assets y i + g.revenue y i - g.l i

/-- Positive equity, and leverage (assets over equity) at most `lam`. -/
def Game.Allowed (g : Game N M) (y : N → M → ℝ) (i : N) : Prop :=
  0 < g.equity y i ∧ g.assets y i / g.equity y i ≤ g.lam

open Classical in
/-- Utility `u_i(y)` for non-even sales: minus infinity if the agent keeps a positive share of
some asset and violates the equity/leverage constraint, otherwise her equity. -/
noncomputable def Game.utility (g : Game N M) (y : N → M → ℝ) (i : N) : EReal :=
  if (∃ j, y i j ≠ 0) ∧ ¬ g.Allowed y i then ⊥ else ((g.equity y i : ℝ) : EReal)

/-- Pure Nash equilibrium for non-even sales: every agent plays in `[0,1]^M` and cannot strictly
improve her utility by deviating to any other vector in `[0,1]^M`. -/
def Game.Nash (g : Game N M) (y : N → M → ℝ) : Prop :=
  ∀ i, (∀ j, y i j ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ s : M → ℝ, (∀ j, s j ∈ Set.Icc (0 : ℝ) 1) →
      g.utility (Function.update y i s) i ≤ g.utility y i

/-! ### Concrete 2-agent, 2-asset counterexample with `α = 1` and linear prices -/

/-- The counterexample game:
- `α = 1`, `lam = 9/5`, linear prices `p_0(X) = 4 X`, `p_1(X) = 400 X`.
- Agent 0: `aI = 404`, `l = 360`, `x_0 = (1/2, 1)`.
- Agent 1: `aI = 1`, `l = 83/60`, `x_1 = (1/2, 0)`. -/
noncomputable def ceGame : Game (Fin 2) (Fin 2) where
  aI := fun i => if i = 0 then 404 else 1
  l := fun i => if i = 0 then 360 else 83 / 60
  x := fun i j =>
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1
    | 1, 0 => 1 / 2
    | 1, 1 => 0
  p := fun j X => if j = 0 then 4 * X else 400 * X
  α := 1
  lam := 9 / 5

lemma ceGame_valid : ceGame.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [ceGame]
  · intro i; fin_cases i
    · simp [ceGame]
    · simp [ceGame]; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [ceGame] <;> norm_num
  · intro j; fin_cases j
    · simp [ceGame, Fin.sum_univ_two]; norm_num
    · simp [ceGame, Fin.sum_univ_two]
  · intro j; fin_cases j <;> simp [ceGame]
  · intro j; fin_cases j <;> (simp [ceGame]; exact (continuous_const.mul continuous_id).continuousOn)
  · intro j a _ b _ hab; fin_cases j <;> (simp [ceGame]; linarith)
  · simp [ceGame]
  · simp [ceGame]; norm_num

lemma ceGame_linear : ceGame.LinearPrices := by
  intro j X; fin_cases j <;> simp [ceGame]

lemma ceGame_alpha : ceGame.α = 1 := rfl

lemma ceGame_hypotheses : ceGame.Valid ∧ ceGame.LinearPrices ∧ ceGame.α = 1 :=
  ⟨ceGame_valid, ceGame_linear, ceGame_alpha⟩

/-! ### Exact formulas for assets, equity, and leverage -/

lemma ce_assets0 (y : Fin 2 → Fin 2 → ℝ) :
    ceGame.assets y 0 = 404 + (y 0 0) ^ 2 + y 0 0 * y 1 0 + 400 * (y 0 1) ^ 2 := by
  simp [Game.assets, Game.price, Game.kept, ceGame, Fin.sum_univ_two]
  ring

lemma ce_equity0 (y : Fin 2 → Fin 2 → ℝ) :
    ceGame.equity y 0 = 44 + y 0 0 + y 1 0 + 400 * y 0 1 := by
  simp [Game.equity, Game.assets, Game.revenue, Game.price, Game.kept, ceGame, Fin.sum_univ_two]
  ring

lemma ce_assets1 (y : Fin 2 → Fin 2 → ℝ) :
    ceGame.assets y 1 = 1 + y 1 0 * y 0 0 + (y 1 0) ^ 2 := by
  simp [Game.assets, Game.price, Game.kept, ceGame, Fin.sum_univ_two]
  ring

lemma ce_equity1 (y : Fin 2 → Fin 2 → ℝ) :
    ceGame.equity y 1 = y 0 0 + y 1 0 - 23 / 60 := by
  simp [Game.equity, Game.assets, Game.revenue, Game.price, Game.kept, ceGame, Fin.sum_univ_two]
  ring

/-- Auxiliary quantities describing Agent 0's unique best response to `w = y 1 0`. -/
noncomputable def u0 (w : ℝ) : ℝ := 9 / 10 - w / 2
noncomputable def R (w : ℝ) : ℝ := w ^ 2 / 4 + 9 / 10 * w + 1 / 100
noncomputable def t (w : ℝ) : ℝ := Real.sqrt (R w / 401)
noncomputable def uStar (w : ℝ) : ℝ := u0 w + t w
noncomputable def vStar (w : ℝ) : ℝ := 9 / 10 + t w

lemma R_pos {w : ℝ} (hw0 : 0 ≤ w) : 0 < R w := by
  unfold R; nlinarith

lemma t_pos {w : ℝ} (hw0 : 0 ≤ w) : 0 < t w := by
  unfold t
  exact Real.sqrt_pos.mpr (by linarith [R_pos hw0])

lemma t_sq {w : ℝ} (hw0 : 0 ≤ w) : (t w) ^ 2 = R w / 401 := by
  unfold t
  exact Real.sq_sqrt (by linarith [R_pos hw0])

lemma t_lt_tenth {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : t w < 1 / 10 := by
  have hR : R w ≤ 29 / 25 := by unfold R; nlinarith
  have htsq : (t w) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
    rw [t_sq hw0]; linarith
  nlinarith [t_pos hw0]

lemma uStar_mem {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : uStar w ∈ Set.Icc (0 : ℝ) 1 := by
  have ht0 := t_pos hw0
  have ht1 := t_lt_tenth hw0 hw1
  unfold uStar u0
  exact ⟨by linarith, by linarith⟩

lemma vStar_mem {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : vStar w ∈ Set.Icc (0 : ℝ) 1 := by
  have ht0 := t_pos hw0
  have ht1 := t_lt_tenth hw0 hw1
  unfold vStar
  exact ⟨by linarith, by linarith⟩

lemma lev0_identity (u v w : ℝ) :
    (9 / 5 : ℝ) * (44 + u + w + 400 * v) - (404 + u ^ 2 + u * w + 400 * v ^ 2)
      = R w - ((u - u0 w) ^ 2 + 400 * (v - 9 / 10) ^ 2) := by
  unfold R u0; ring

lemma lev1_identity (u w : ℝ) :
    (9 / 5 : ℝ) * (u + w - 23 / 60) - (1 + w * u + w ^ 2)
      = (u - 4 / 5) * (u + 22 / 5) / 4 - (w - (9 / 5 - u) / 2) ^ 2 := by
  ring

/-- Helper vector for Agent 0's best response. -/
noncomputable def s0Star (w : ℝ) : Fin 2 → ℝ := fun j => if j = 0 then uStar w else vStar w

lemma s0Star_mem {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (j : Fin 2) :
    s0Star w j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j
  · exact uStar_mem hw0 hw1
  · exact vStar_mem hw0 hw1

/-- Helper vector for Agent 1's deviation. -/
def s1Vec (w : ℝ) : Fin 2 → ℝ := fun j => if j = 0 then w else 0

lemma s1Vec_mem {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (j : Fin 2) :
    s1Vec w j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j
  · exact ⟨hw0, hw1⟩
  · exact ⟨by simp [s1Vec], by simp [s1Vec]⟩

/-- In any Nash equilibrium `y`, Agent 0 must choose `y 0 0 = uStar (y 1 0)`. -/
lemma nash_forces_agent0 {y : Fin 2 → Fin 2 → ℝ} (hN : ceGame.Nash y) :
    y 0 0 = uStar (y 1 0) := by
  set w := y 1 0 with hw_def
  have hw0 : 0 ≤ w := ((hN 1).1 0).1
  have hw1 : w ≤ 1 := ((hN 1).1 0).2
  set y' := Function.update y 0 (s0Star w) with hy'_def
  have h_eq' : ceGame.equity y' 0 = 44 + uStar w + w + 400 * vStar w := by
    rw [ce_equity0]; simp [hy'_def, s0Star, hw_def]
  have h_as' : ceGame.assets y' 0 = 404 + (uStar w) ^ 2 + uStar w * w + 400 * (vStar w) ^ 2 := by
    rw [ce_assets0]; simp [hy'_def, s0Star, hw_def]
  have h_eq'_pos : 0 < ceGame.equity y' 0 := by
    rw [h_eq']
    have hu0 := (uStar_mem hw0 hw1).1
    have hv0 := (vStar_mem hw0 hw1).1
    linarith
  have h_allow' : ceGame.Allowed y' 0 := by
    refine ⟨h_eq'_pos, ?_⟩
    rw [div_le_iff₀ h_eq'_pos]
    have hlam : ceGame.lam = 9 / 5 := rfl
    rw [hlam, h_eq', h_as']
    have hid := lev0_identity (uStar w) (vStar w) w
    have hq : (uStar w - u0 w) ^ 2 + 400 * (vStar w - 9 / 10) ^ 2 = R w := by
      unfold uStar vStar
      have hts := t_sq hw0
      nlinarith
    linarith
  have h_util' : ceGame.utility y' 0 = ((ceGame.equity y' 0 : ℝ) : EReal) := by
    unfold Game.utility
    rw [ite_eq_right]
    exact fun hh => hh.2 h_allow'
  have h_le : ceGame.utility y' 0 ≤ ceGame.utility y 0 :=
    (hN 0).2 (s0Star w) (s0Star_mem hw0 hw1)
  rw [h_util'] at h_le
  -- Rule out `utility y 0 = ⊥`, so `equity y' 0 ≤ equity y 0`.
  have h_eq_le : ceGame.equity y' 0 ≤ ceGame.equity y 0 := by
    unfold Game.utility at h_le
    split_ifs at h_le
    · exact absurd h_le (not_le_of_gt (EReal.bot_lt_coe _))
    · exact EReal.coe_le_coe_iff.mp h_le
  -- Rule out full liquidation `(0, 0)`.
  have h_nonzero : ∃ j, y 0 j ≠ 0 := by
    by_contra h
    push Not at h
    have h00 : y 0 0 = 0 := h 0
    have h01 : y 0 1 = 0 := h 1
    rw [h_eq', ce_equity0, h00, h01, ← hw_def] at h_eq_le
    have hu0 := (uStar_mem hw0 hw1).1
    have hv0 : 0 < vStar w := by unfold vStar; linarith [t_pos hw0]
    linarith
  have h_allow_y : ceGame.Allowed y 0 := by
    by_contra hna
    have hu_bot : ceGame.utility y 0 = ⊥ := by
      unfold Game.utility; rw [ite_eq_left ⟨h_nonzero, hna⟩]
    rw [hu_bot] at h_le
    exact absurd h_le (not_le_of_gt (EReal.bot_lt_coe _))
  -- Apply the ellipsoid KKT identity.
  have h_Q_le : (y 0 0 - u0 w) ^ 2 + 400 * (y 0 1 - 9 / 10) ^ 2 ≤ R w := by
    have h1 := h_allow_y.2
    rw [div_le_iff₀ h_allow_y.1] at h1
    have hlam : ceGame.lam = 9 / 5 := rfl
    rw [hlam, ce_equity0, ce_assets0, ← hw_def] at h1
    have hid := lev0_identity (y 0 0) (y 0 1) w
    linarith
  have h_lin : 0 ≤ (y 0 0 - uStar w) + 400 * (y 0 1 - vStar w) := by
    rw [h_eq', ce_equity0, ← hw_def] at h_eq_le
    linarith
  have h_qstar : (uStar w - u0 w) ^ 2 + 400 * (vStar w - 9 / 10) ^ 2 = R w := by
    unfold uStar vStar
    have hts := t_sq hw0
    nlinarith
  have h_expand :
      (y 0 0 - uStar w) ^ 2 + 400 * (y 0 1 - vStar w) ^ 2
        = ((y 0 0 - u0 w) ^ 2 + 400 * (y 0 1 - 9 / 10) ^ 2)
          - ((uStar w - u0 w) ^ 2 + 400 * (vStar w - 9 / 10) ^ 2)
          - 2 * t w * ((y 0 0 - uStar w) + 400 * (y 0 1 - vStar w)) := by
    unfold uStar vStar; ring
  have h_sq_nonpos : (y 0 0 - uStar w) ^ 2 + 400 * (y 0 1 - vStar w) ^ 2 ≤ 0 := by
    nlinarith [t_pos hw0, h_Q_le, h_qstar, h_lin, h_expand]
  nlinarith

/-- The concrete game `ceGame` has no pure Nash equilibrium. -/
theorem ceGame_no_nash (y : Fin 2 → Fin 2 → ℝ) : ¬ ceGame.Nash y := by
  intro hN
  set w := y 1 0 with hw_def
  have hw0 : 0 ≤ w := ((hN 1).1 0).1
  have hw1 : w ≤ 1 := ((hN 1).1 0).2
  have hu : y 0 0 = uStar w := nash_forces_agent0 hN
  have hu0 : 0 ≤ uStar w := (uStar_mem hw0 hw1).1
  have hu1 : uStar w ≤ 1 := (uStar_mem hw0 hw1).2
  by_cases hcase : 4 / 5 ≤ uStar w
  · -- Case 1: Agent 1 can profitably deviate to `w' = (9/5 - uStar w)/2`.
    set w' := (9 / 5 - uStar w) / 2 with hw'_def
    have hw'_ge : 2 / 5 ≤ w' := by linarith
    have hw'_le : w' ≤ 1 / 2 := by linarith
    have hw_lt : w < 2 / 5 := by
      by_contra hge
      push Not at hge
      have ht := t_lt_tenth hw0 hw1
      unfold uStar u0 at hcase
      linarith
    set y' := Function.update y 1 (s1Vec w') with hy'_def
    have h_eq' : ceGame.equity y' 1 = uStar w + w' - 23 / 60 := by
      rw [ce_equity1]; simp [hy'_def, s1Vec, hu]
    have h_as' : ceGame.assets y' 1 = 1 + w' * uStar w + w' ^ 2 := by
      rw [ce_assets1]; simp [hy'_def, s1Vec, hu]
    have h_eq'_pos : 0 < ceGame.equity y' 1 := by
      rw [h_eq']; linarith
    have h_allow' : ceGame.Allowed y' 1 := by
      refine ⟨h_eq'_pos, ?_⟩
      rw [div_le_iff₀ h_eq'_pos]
      have hlam : ceGame.lam = 9 / 5 := rfl
      rw [hlam, h_eq', h_as']
      have hid := lev1_identity (uStar w) w'
      have hmid : w' - (9 / 5 - uStar w) / 2 = 0 := by linarith
      rw [hmid] at hid
      nlinarith
    have h_util' : ceGame.utility y' 1 = ((ceGame.equity y' 1 : ℝ) : EReal) := by
      unfold Game.utility
      rw [ite_eq_right]
      exact fun hh => hh.2 h_allow'
    have h_le : ceGame.utility y' 1 ≤ ceGame.utility y 1 :=
      (hN 1).2 (s1Vec w') (s1Vec_mem (by linarith) (by linarith))
    rw [h_util'] at h_le
    unfold Game.utility at h_le
    split_ifs at h_le
    · exact absurd h_le (not_le_of_gt (EReal.bot_lt_coe _))
    · have h_eq_le : ceGame.equity y' 1 ≤ ceGame.equity y 1 := EReal.coe_le_coe_iff.mp h_le
      rw [h_eq', ce_equity1, hu, ← hw_def] at h_eq_le
      linarith
  · -- Case 2: `uStar w < 4/5`, so Agent 1 has no allowed strategy, yet `w = 0` contradicts `uStar 0 > 9/10`.
    push Not at hcase
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0] at hcase
      unfold uStar u0 at hcase
      have ht := t_pos le_rfl
      linarith
    have h_not_allow : ¬ ceGame.Allowed y 1 := by
      intro hA
      have h1 := hA.2
      rw [div_le_iff₀ hA.1] at h1
      have hlam : ceGame.lam = 9 / 5 := rfl
      rw [hlam, ce_equity1, ce_assets1, hu, ← hw_def] at h1
      have hid := lev1_identity (uStar w) w
      nlinarith
    have h_util_bot : ceGame.utility y 1 = ⊥ := by
      unfold Game.utility
      rw [ite_eq_left ⟨⟨0, hw_ne⟩, h_not_allow⟩]
    set y0 := Function.update y 1 (s1Vec 0) with hy0_def
    have h_util0 : ceGame.utility y0 1 = ((ceGame.equity y0 1 : ℝ) : EReal) := by
      unfold Game.utility
      rw [ite_eq_right]
      intro hh
      rcases hh.1 with ⟨j, hj⟩
      fin_cases j <;> simp [hy0_def, s1Vec] at hj
    have h_le : ceGame.utility y0 1 ≤ ceGame.utility y 1 :=
      (hN 1).2 (s1Vec 0) (s1Vec_mem le_rfl (by norm_num))
    rw [h_util0, h_util_bot] at h_le
    exact absurd h_le (not_le_of_gt (EReal.bot_lt_coe _))

/-- Main theorem: there exists a valid 2-agent, 2-asset non-even fire sale game with `α = 1`
and strictly increasing linear price impact that has no pure Nash equilibrium. -/
theorem non_even_linear_alpha_one_no_nash_exists :
    ∃ g : Game (Fin 2) (Fin 2), g.Valid ∧ g.LinearPrices ∧ g.α = 1 ∧ ∀ y, ¬ g.Nash y :=
  ⟨ceGame, ceGame_valid, ceGame_linear, ceGame_alpha, ceGame_no_nash⟩

#print axioms non_even_linear_alpha_one_no_nash_exists
#print axioms ceGame_hypotheses

end NonEvenFireSale
