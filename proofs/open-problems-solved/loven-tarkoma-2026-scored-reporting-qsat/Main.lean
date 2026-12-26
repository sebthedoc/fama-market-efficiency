import Mathlib

/-!
# Counterexample: `q_sat` does not beat every rule approving types below `p_min`

Formalizes the open question from Section 6.5 (referring to Proposition 4.15
and Definition 4.1) of Lovén and Tarkoma, *"The Endogeneity of Miscalibration:
Impossibility and Escape in Scored Reporting"*, arXiv:2605.07671v4 (19 Nov 2026):

> "whether `q_sat` beats every rule approving types below `p_min` (Proposition 4.15)"

We prove the answer is **no** via an explicit oversight game satisfying
Definition 4.1, hypothesis (A1) (in fact smooth Brier score `G(p) = p^2`),
the saturated regime `γ / β > D_G(p_min, 1)`, and the uniform density
`f(p) = 1` on `[0, 1]`, with the admissible deterministic step rule
`q₁(r) = 1{r ≥ 1}` strictly beating `q_sat(r) = λ_sat · 1{r ≥ 1}`:

  `W(q₁) - W(q_sat) = 3/25 - 25/288 = 239/7200 > 0`.
-/

noncomputable section

namespace LovenTarkomaQSat

open Set MeasureTheory

/-- Bregman divergence of a generator `G`. -/
def bregman (G : ℝ → ℝ) (p r : ℝ) : ℝ :=
  G p - G r - deriv G r * (p - r)

/-- Generator regularity hypothesis `(A1)`: continuous and strictly convex on
`[0, 1]`, continuously differentiable on `(0, 1)`. -/
def satisfiesA1 (G : ℝ → ℝ) : Prop :=
  ContinuousOn G (Icc 0 1) ∧
  StrictConvexOn ℝ (Icc 0 1) G ∧
  DifferentiableOn ℝ G (Ioo 0 1) ∧
  ContinuousOn (deriv G) (Ioo 0 1)

/-- An oversight game `(Θ_O, R_O, Ω_O, G, F, u_s, u_f, u_d, β, γ)` from
Definition 4.1 (without fixing the approval rule `q`). -/
structure OversightGame where
  G : ℝ → ℝ
  f : ℝ → ℝ
  u_s : ℝ
  u_d : ℝ
  u_f : ℝ
  β : ℝ
  γ : ℝ
  hu_sd : u_d < u_s
  hu_fd : u_f < u_d
  hβ : 0 < β
  hγ : 0 < γ
  hf_cont : ContinuousOn f (Icc 0 1)
  hf_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < f p
  hf_int : ∫ p in (0 : ℝ)..1, f p = 1

/-- First-best approval threshold `p_min = (u_d - u_f) / (u_s - u_f)`. -/
def OversightGame.pMin (g : OversightGame) : ℝ :=
  (g.u_d - g.u_f) / (g.u_s - g.u_f)

/-- Stake `A = u_s - u_f`. -/
def OversightGame.stake (g : OversightGame) : ℝ :=
  g.u_s - g.u_f

/-- Net gain `Π(p) = A (p - p_min)` from approving type `p`. -/
def OversightGame.Pi (g : OversightGame) (p : ℝ) : ℝ :=
  g.stake * (p - g.pMin)

/-- Agent's combined objective `V(r; p) = -β D_G(p, r) + γ q(r)`. -/
def agentObj (g : OversightGame) (q : ℝ → ℝ) (p r : ℝ) : ℝ :=
  -g.β * bregman g.G p r + g.γ * q r

/-- Global best-response set `arg max_{r ∈ [0, 1]} V(r; p)`. -/
def argmaxSet (g : OversightGame) (q : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {r ∈ Icc (0 : ℝ) 1 | ∀ r' ∈ Icc (0 : ℝ) 1, agentObj g q p r' ≤ agentObj g q p r}

/-- Admissible approval rule under Definition 4.1: maps `[0, 1]` to `[0, 1]`
and has a non-empty `argmax` at every type `p ∈ [0, 1]`. -/
def admissible (g : OversightGame) (q : ℝ → ℝ) : Prop :=
  (∀ r ∈ Icc (0 : ℝ) 1, q r ∈ Icc (0 : ℝ) 1) ∧
  ∀ p ∈ Icc (0 : ℝ) 1, (argmaxSet g q p).Nonempty

/-- Principal-favorable induced screening probability
`τ(p) = max { q(r) : r ∈ arg max_{r ∈ [0, 1]} V(r; p) }`. -/
def tau (g : OversightGame) (q : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup (q '' argmaxSet g q p)

/-- Principal's expected utility `W(q) = u_d + ∫_0^1 τ(p) Π(p) f(p) dp`. -/
def welfare (g : OversightGame) (q : ℝ → ℝ) : ℝ :=
  g.u_d + ∫ p in (0 : ℝ)..1, tau g q p * g.Pi p * g.f p

/-- Saturation intensity `λ_sat = β D_G(p_min, 1) / γ`. -/
def lambdaSat (g : OversightGame) : ℝ :=
  g.β * bregman g.G g.pMin 1 / g.γ

/-- The reduced-intensity exact-screening rule `q_sat(r) = λ_sat · 1{r ≥ 1}`
of Proposition 4.15. -/
def qSat (g : OversightGame) (r : ℝ) : ℝ :=
  if 1 ≤ r then lambdaSat g else 0

/-- The deterministic step rule `q₁(r) = 1{r ≥ 1}`. -/
def qOne (r : ℝ) : ℝ :=
  if 1 ≤ r then 1 else 0

/-- Parametric step rule `q_λ(r) = λ · 1{r ≥ 1}`. -/
def qStep (lam : ℝ) (r : ℝ) : ℝ :=
  if 1 ≤ r then lam else 0

/-! ### The Brier-score uniform counterexample -/

/-- Brier score generator `G(p) = p²`. -/
def brier (p : ℝ) : ℝ := p ^ 2

lemma deriv_brier (r : ℝ) : deriv brier r = 2 * r := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
  rw [show brier = fun x : ℝ => x ^ 2 from rfl, h.deriv, pow_one]

lemma bregman_brier (p r : ℝ) : bregman brier p r = (p - r) ^ 2 := by
  unfold bregman
  rw [deriv_brier]
  unfold brier
  ring

lemma brier_satisfiesA1 : satisfiesA1 brier := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (continuous_pow 2).continuousOn
  · exact strictConvexOn_pow (n := 2) (by decide)
      |>.subset (fun x hx => hx.1) (convex_Icc 0 1)
  · exact (differentiable_pow 2).differentiableOn
  · have hEq : deriv brier = fun r : ℝ => 2 * r := funext deriv_brier
    rw [hEq]
    exact (continuous_const.mul continuous_id).continuousOn

/-- Concrete oversight game: Brier score, uniform density, `u_f = 0`,
`u_d = 1/2`, `u_s = 1` (so `p_min = 1/2`, `A = 1`), `β = 1`, `γ = 9/25`. -/
def exGame : OversightGame where
  G := brier
  f := fun _ => 1
  u_s := 1
  u_d := 1 / 2
  u_f := 0
  β := 1
  γ := 9 / 25
  hu_sd := by norm_num
  hu_fd := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hf_cont := continuousOn_const
  hf_pos := fun _ _ => by norm_num
  hf_int := by simp

lemma exGame_pMin : exGame.pMin = 1 / 2 := by
  unfold OversightGame.pMin exGame; norm_num

lemma exGame_stake : exGame.stake = 1 := by
  unfold OversightGame.stake exGame; norm_num

lemma exGame_Pi (p : ℝ) : exGame.Pi p = p - 1 / 2 := by
  unfold OversightGame.Pi
  rw [exGame_stake, exGame_pMin]
  ring

lemma exGame_saturated : exGame.γ / exGame.β > bregman exGame.G exGame.pMin 1 := by
  rw [exGame_pMin]
  change (9 / 25 : ℝ) / 1 > bregman brier (1 / 2) 1
  rw [bregman_brier]
  norm_num

lemma exGame_lambdaSat : lambdaSat exGame = 25 / 36 := by
  unfold lambdaSat
  rw [exGame_pMin]
  change (1 : ℝ) * bregman brier (1 / 2) 1 / (9 / 25) = 25 / 36
  rw [bregman_brier]
  norm_num

lemma exGame_qSat_eq : qSat exGame = qStep (25 / 36) := by
  funext r
  unfold qSat qStep
  rw [exGame_lambdaSat]

lemma exGame_qOne_eq : qOne = qStep 1 := rfl

lemma agentObj_exGame_step (lam p r : ℝ) :
    agentObj exGame (qStep lam) p r =
      -(p - r) ^ 2 + if 1 ≤ r then (9 / 25) * lam else 0 := by
  unfold agentObj qStep
  change -(1 : ℝ) * bregman brier p r + (9 / 25) * (if 1 ≤ r then lam else 0) = _
  rw [bregman_brier]
  split_ifs <;> ring

lemma agentObj_exGame_step_le_zero (lam p r : ℝ) (hr : r < 1) :
    agentObj exGame (qStep lam) p r ≤ 0 := by
  rw [agentObj_exGame_step, if_neg (not_le.mpr hr)]
  nlinarith

lemma agentObj_exGame_step_one (lam p : ℝ) :
    agentObj exGame (qStep lam) p 1 = (9 / 25) * lam - (1 - p) ^ 2 := by
  rw [agentObj_exGame_step, if_pos (le_refl 1)]
  ring

lemma agentObj_exGame_step_self (lam p : ℝ) (hp : p < 1) :
    agentObj exGame (qStep lam) p p = 0 := by
  rw [agentObj_exGame_step, if_neg (not_le.mpr hp)]
  ring

/-- Every step rule `qStep lam` with `lam ∈ (0, 1]` is admissible in `exGame`. -/
lemma exGame_admissible_step (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    admissible exGame (qStep lam) := by
  refine ⟨?_, ?_⟩
  · intro r _
    unfold qStep
    split_ifs <;> constructor <;> linarith
  · intro p hp
    by_cases h : (1 - p) ^ 2 ≤ (9 / 25) * lam
    · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro r' hr'
      by_cases h1 : r' = 1
      · rw [h1]
      · have hlt : r' < 1 := lt_of_le_of_ne hr'.2 h1
        have hle := agentObj_exGame_step_le_zero lam p r' hlt
        rw [agentObj_exGame_step_one]
        linarith
    · push_neg at h
      have hp_lt : p < 1 := by
        by_contra hc
        push_neg at hc
        have : p = 1 := le_antisymm hp.2 hc
        rw [this] at h
        norm_num at h
        linarith
      refine ⟨p, hp, ?_⟩
      intro r' hr'
      rw [agentObj_exGame_step_self lam p hp_lt]
      by_cases h1 : r' = 1
      · rw [h1, agentObj_exGame_step_one]
        linarith
      · exact agentObj_exGame_step_le_zero lam p r' (lt_of_le_of_ne hr'.2 h1)

/-- Induced screening probability `τ(p)` for `qStep lam` in `exGame`, including
principal-favorable tie-breaking at the indifference point. -/
lemma exGame_tau_step (lam : ℝ) (hlam0 : 0 < lam) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    tau exGame (qStep lam) p = if (1 - p) ^ 2 ≤ (9 / 25) * lam then lam else 0 := by
  unfold tau
  by_cases h : (1 - p) ^ 2 ≤ (9 / 25) * lam
  · rw [if_pos h]
    have hmem : lam ∈ qStep lam '' argmaxSet exGame (qStep lam) p := by
      refine ⟨1, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
      · intro r' hr'
        by_cases h1 : r' = 1
        · rw [h1]
        · have hle := agentObj_exGame_step_le_zero lam p r' (lt_of_le_of_ne hr'.2 h1)
          rw [agentObj_exGame_step_one]
          linarith
      · simp [qStep]
    have hub : ∀ y ∈ qStep lam '' argmaxSet exGame (qStep lam) p, y ≤ lam := by
      rintro y ⟨r, _, rfl⟩
      unfold qStep
      split_ifs <;> linarith
    exact le_antisymm (csSup_le ⟨lam, hmem⟩ hub) (le_csSup ⟨lam, hub⟩ hmem)
  · rw [if_neg h]
    push_neg at h
    have hp_lt : p < 1 := by
      by_contra hc
      push_neg at hc
      have : p = 1 := le_antisymm hp.2 hc
      rw [this] at h
      norm_num at h
      linarith
    have hmem : (0 : ℝ) ∈ qStep lam '' argmaxSet exGame (qStep lam) p := by
      refine ⟨p, ⟨hp, ?_⟩, ?_⟩
      · intro r' hr'
        rw [agentObj_exGame_step_self lam p hp_lt]
        by_cases h1 : r' = 1
        · rw [h1, agentObj_exGame_step_one]
          linarith
        · exact agentObj_exGame_step_le_zero lam p r' (lt_of_le_of_ne hr'.2 h1)
      · simp [qStep, not_le.mpr hp_lt]
    have hub : ∀ y ∈ qStep lam '' argmaxSet exGame (qStep lam) p, y ≤ 0 := by
      rintro y ⟨r, ⟨hr_mem, hr_max⟩, rfl⟩
      by_cases h1 : r = 1
      · exfalso
        have := hr_max p hp
        rw [h1, agentObj_exGame_step_one, agentObj_exGame_step_self lam p hp_lt] at this
        linarith
      · simp [qStep, not_le.mpr (lt_of_le_of_ne hr_mem.2 h1)]
    exact le_antisymm (csSup_le ⟨0, hmem⟩ hub) (le_csSup ⟨0, hub⟩ hmem)

lemma exGame_tau_qSat (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    tau exGame (qSat exGame) p = if 1 / 2 ≤ p then 25 / 36 else 0 := by
  rw [exGame_qSat_eq, exGame_tau_step (25 / 36) (by norm_num) p hp]
  have hiff : (1 - p) ^ 2 ≤ (9 / 25 : ℝ) * (25 / 36) ↔ 1 / 2 ≤ p := by
    constructor
    · intro h; nlinarith [hp.2]
    · intro h; nlinarith [hp.2]
  simp [hiff]

lemma exGame_tau_qOne (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    tau exGame qOne p = if 2 / 5 ≤ p then 1 else 0 := by
  rw [exGame_qOne_eq, exGame_tau_step 1 (by norm_num) p hp]
  by_cases h : 2 / 5 ≤ p
  · rw [if_pos h, if_pos (by nlinarith [hp.2])]
  · rw [if_neg h, if_neg (by nlinarith [hp.2])]

private lemma intervalIntegral_linear_half (a b : ℝ) :
    ∫ p in a..b, (p - 1 / 2) = (b - 1 / 2) ^ 2 / 2 - (a - 1 / 2) ^ 2 / 2 := by
  have hderiv : ∀ p ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 2 / 2) (p - 1 / 2) p := by
    intro p _
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 p := (hasDerivAt_id p).sub_const (1 / 2)
    have h2 : HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 2) (2 * (p - 1 / 2) ^ 1 * 1) p :=
      h1.pow 2
    convert h2.div_const 2 using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).intervalIntegrable a b)

private lemma welfare_indicator_half (c lam : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ p in (0 : ℝ)..1, (if c ≤ p then lam else 0) * (p - 1 / 2) =
      lam * ((1 - 1 / 2) ^ 2 / 2 - (c - 1 / 2) ^ 2 / 2) := by
  have h1 : IntervalIntegrable (fun p : ℝ => (if c ≤ p then lam else 0) * (p - 1 / 2))
      volume 0 c := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 c :=
      intervalIntegrable_const
    refine h0.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ c} = 0)] with p hpne hmem
    rw [uIoc_of_le hc0] at hmem
    have hlt : p < c := lt_of_le_of_ne hmem.2 hpne
    simp [not_le.mpr hlt]
  have h2 : IntervalIntegrable (fun p : ℝ => (if c ≤ p then lam else 0) * (p - 1 / 2))
      volume c 1 := by
    have hc : IntervalIntegrable (fun p : ℝ => lam * (p - 1 / 2)) volume c 1 :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable c 1
    refine hc.congr ?_
    intro p hp
    rw [uIoc_of_le hc1] at hp
    simp [le_of_lt hp.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hleft : ∫ p in (0 : ℝ)..c, (if c ≤ p then lam else 0) * (p - 1 / 2) = 0 := by
    rw [intervalIntegral.integral_of_le hc0]
    have hae : ∀ᵐ p ∂volume, p ∈ Ioc (0 : ℝ) c →
        (if c ≤ p then lam else 0) * (p - 1 / 2) = 0 := by
      filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ c} = 0)] with p hpne hmem
      have hlt : p < c := lt_of_le_of_ne hmem.2 hpne
      simp [not_le.mpr hlt]
    rw [setIntegral_congr_ae measurableSet_Ioc hae]
    simp
  have hright : ∫ p in c..1, (if c ≤ p then lam else 0) * (p - 1 / 2) =
      lam * ((1 - 1 / 2) ^ 2 / 2 - (c - 1 / 2) ^ 2 / 2) := by
    have hcongr : ∫ p in c..1, (if c ≤ p then lam else 0) * (p - 1 / 2) =
        ∫ p in c..1, lam * (p - 1 / 2) := by
      apply intervalIntegral.integral_congr
      intro p hp
      rw [uIcc_of_le hc1] at hp
      simp [hp.1]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_linear_half]
  rw [hleft, hright, zero_add]

lemma exGame_welfare_qSat : welfare exGame (qSat exGame) = 1 / 2 + 25 / 288 := by
  unfold welfare
  have hcongr : ∫ p in (0 : ℝ)..1, tau exGame (qSat exGame) p * exGame.Pi p * exGame.f p =
      ∫ p in (0 : ℝ)..1, (if (1 / 2 : ℝ) ≤ p then (25 / 36 : ℝ) else 0) * (p - 1 / 2) := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hp
    dsimp only
    rw [exGame_tau_qSat p hp, exGame_Pi p]
    change _ * _ * 1 = _
    ring
  rw [hcongr, welfare_indicator_half (1 / 2) (25 / 36) (by norm_num) (by norm_num)]
  change (1 / 2 : ℝ) + _ = _
  norm_num

lemma exGame_welfare_qOne : welfare exGame qOne = 1 / 2 + 3 / 25 := by
  unfold welfare
  have hcongr : ∫ p in (0 : ℝ)..1, tau exGame qOne p * exGame.Pi p * exGame.f p =
      ∫ p in (0 : ℝ)..1, (if (2 / 5 : ℝ) ≤ p then (1 : ℝ) else 0) * (p - 1 / 2) := by
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hp
    dsimp only
    rw [exGame_tau_qOne p hp, exGame_Pi p]
    change _ * _ * 1 = _
    ring
  rw [hcongr, welfare_indicator_half (2 / 5) 1 (by norm_num) (by norm_num)]
  change (1 / 2 : ℝ) + _ = _
  norm_num

/-- Main theorem: `q_sat` does **not** beat every admissible rule approving
types below `p_min` in the saturated regime under `(A1)`. -/
theorem qsat_not_optimal :
    ∃ (g : OversightGame) (q : ℝ → ℝ),
      satisfiesA1 g.G ∧
      g.γ / g.β > bregman g.G g.pMin 1 ∧
      admissible g (qSat g) ∧
      admissible g q ∧
      (∀ p ∈ Ico (2 / 5 : ℝ) (1 / 2), p < g.pMin ∧ tau g q p = 1) ∧
      welfare g (qSat g) < welfare g q := by
  refine ⟨exGame, qOne, brier_satisfiesA1, exGame_saturated, ?_, ?_, ?_, ?_⟩
  · rw [exGame_qSat_eq]
    exact exGame_admissible_step (25 / 36) (by norm_num) (by norm_num)
  · rw [exGame_qOne_eq]
    exact exGame_admissible_step 1 (by norm_num) (by norm_num)
  · intro p hp
    refine ⟨?_, ?_⟩
    · rw [exGame_pMin]; exact hp.2
    · rw [exGame_tau_qOne p ⟨by linarith [hp.1], by linarith [hp.2]⟩, if_pos hp.1]
  · rw [exGame_welfare_qSat, exGame_welfare_qOne]
    norm_num

#print axioms qsat_not_optimal

end LovenTarkomaQSat
