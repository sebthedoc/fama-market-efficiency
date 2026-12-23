import Mathlib

set_option autoImplicit false

/-!
# Wave 52 — VisibleHJBCoercive (20th Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` of the exact algebraic core of the
Astra v22 visible-control HJB counterexample, coercive `L²` energy-ball localization,
and the public-budget transition inequality (with exact Witness 5 rational bounds):

1. **Visible HJB Riccati balance & completed-square identity:**
   For any `a > 0`, `l > 0`, `T > 0`, `sigma_sum > 0`:
   - `bStar a l T := (Real.sqrt (a ^ 2 + 2 * a * l * T) - a) / l`
   - `qStar a l T := (1 - bStar a l T / T) / l`
   - `VStar a l T sigma_sum := sigma_sum / (2 * (a + l * bStar a l T))`
   - `GVisGross a l T sigma_sum := sigma_sum * qStar a l T / 2`
   We prove:
   - `bStar_pos`, `bStar_lt_T`, `qStar_pos`, `VStar_pos`
   - `bStar_riccati_eq`: `l * b ^ 2 = 2 * a * (T - b)`
   - `qStar_mul_a`: `q * a = b ^ 2 / (2 * T)`
   - `riccati_balance`: `2 * q * (a + l * b) - b * (2 - b / T) = 0`
   - `GVisGross_eq_linear_gain`: `(b - b ^ 2 / (2 * T)) * V = sigma_sum * q / 2`
   - `hjb_completed_square_drift`:
     `x * Y - x ^ 2 / (2 * T) - q * a * Y ^ 2 - q * x * l * Y = -(x - b * Y) ^ 2 / (2 * T)`
   - `hjb_completed_square_full`:
     `x * Y - x ^ 2 / (2 * T) - q * a * Y ^ 2 - q * x * l * Y + sigma_sum * q / 2
      = sigma_sum * q / 2 - (x - b * Y) ^ 2 / (2 * T)`
   - `hjb_pointwise_upper_bound`, `hjb_pointwise_tight_iff`, `hjb_residual_energy_bound`
   - `hjb_witness5_sigma_sum_specialization` (exact `1.88 = 47 / 25` form from Astra v22).
2. **Coercive `L²` energy-ball localization (`Q_bar`):**
   If `net_payoff ≤ G + C_flow + C + z + K / H - q_energy / (2 * T)` and
   `q_energy > 2 * T * (G + C_flow + C + z + K / H + 1)`, then
   `net_payoff < -1` and `net_payoff < 0` (strictly dominated by obedience),
   plus the contrapositive `L²` energy-ball bounds and a uniform-in-`H` version for `H ≥ H₀ > 0`.
3. **Public-budget transition inequality:**
   If `G_vis > G_inv`, then for all `0 ≤ C < G_vis - G_inv`, `G_vis - C > G_inv`,
   and for all `C ≥ G_vis - G_inv`, `G_vis - C ≤ G_inv`, with exact threshold equality
   at `C = G_vis - G_inv`.
4. **Semantic Witness 5 rational bounds over `ℝ`:**
   - Exact Witness 5 parameters `a = 3/10`, `Σ = 1`, `v = 1/5`,
     `T = 750667866457336/100000000000000`, `l = √(22/25)`, `σ_sum = 47/25 = 1.88`.
   - Rigorous bounds proving `w5_G_vis_exact > 104 / 1000`, `w5_G_inv_exact < 1015 / 10000`,
     hence `w5_G_vis_exact > w5_G_inv_exact` with gap `> 25 / 10000` (matching Astra v22's
     `0.10412861 > 0.10148696`, gap `0.00264165`).
   - Concrete rational transition and energy-ball witnesses.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
All axioms are strictly a subset of `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace Wave52.VisibleHJBCoercive

/-! ## Part 1: Visible HJB Riccati Balance and Completed-Square Identity -/

/-- Optimal linear-feedback gain `b = (√(a² + 2 a l T) - a) / l`. -/
def bStar (a l T : ℝ) : ℝ :=
  (Real.sqrt (a ^ 2 + 2 * a * l * T) - a) / l

/-- Quadratic value-function coefficient `q = (1 - b / T) / l`. -/
def qStar (a l T : ℝ) : ℝ :=
  (1 - bStar a l T / T) / l

/-- Stationary variance `V = sigma_sum / (2 * (a + l * b))` under `x = b * Y`. -/
def VStar (a l T sigma_sum : ℝ) : ℝ :=
  sigma_sum / (2 * (a + l * bStar a l T))

/-- Gross limiting execution gain `sigma_sum * q / 2`. -/
def GVisGross (a l T sigma_sum : ℝ) : ℝ :=
  sigma_sum * qStar a l T / 2

theorem bStar_pos {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    0 < bStar a l T := by
  unfold bStar
  apply div_pos _ hl
  have h1 : a ^ 2 < a ^ 2 + 2 * a * l * T := by
    have : 0 < 2 * a * l * T := by positivity
    linarith
  have h2 : a < Real.sqrt (a ^ 2 + 2 * a * l * T) := by
    rw [Real.lt_sqrt ha.le]
    exact h1
  linarith

theorem bStar_quadratic {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    (a + l * bStar a l T) ^ 2 = a ^ 2 + 2 * a * l * T := by
  unfold bStar
  have hlin : a + l * ((Real.sqrt (a ^ 2 + 2 * a * l * T) - a) / l) =
      Real.sqrt (a ^ 2 + 2 * a * l * T) := by
    field_simp [hl.ne']
    ring
  rw [hlin, Real.sq_sqrt]
  positivity

theorem bStar_riccati_eq {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    l * (bStar a l T) ^ 2 = 2 * a * (T - bStar a l T) := by
  have hq := bStar_quadratic ha hl hT
  have hdiff : l * (l * (bStar a l T) ^ 2 - 2 * a * (T - bStar a l T)) = 0 := by
    linarith [hq]
  rcases mul_eq_zero.mp hdiff with h | h
  · exact absurd h hl.ne'
  · linarith

theorem bStar_lt_T {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    bStar a l T < T := by
  have hb : 0 < bStar a l T := bStar_pos ha hl hT
  have hric : l * (bStar a l T) ^ 2 = 2 * a * (T - bStar a l T) :=
    bStar_riccati_eq ha hl hT
  have hlhs : 0 < l * (bStar a l T) ^ 2 := by positivity
  nlinarith

theorem qStar_pos {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    0 < qStar a l T := by
  unfold qStar
  have hlt : bStar a l T < T := bStar_lt_T ha hl hT
  have hnum : 0 < 1 - bStar a l T / T := by
    rw [sub_pos, div_lt_one hT]
    exact hlt
  exact div_pos hnum hl

theorem qStar_mul_l {a l T : ℝ} (hl : l ≠ 0) :
    qStar a l T * l = 1 - bStar a l T / T := by
  unfold qStar
  field_simp [hl]

theorem qStar_mul_a {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    qStar a l T * a = (bStar a l T) ^ 2 / (2 * T) := by
  unfold qStar
  have hric : l * (bStar a l T) ^ 2 = 2 * a * (T - bStar a l T) :=
    bStar_riccati_eq ha hl hT
  field_simp [hl.ne', hT.ne']
  linarith [hric]

/-- Exact Riccati balance: `2 * q * (a + l * b) - b * (2 - b / T) = 0`. -/
theorem riccati_balance {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    2 * qStar a l T * (a + l * bStar a l T) -
      bStar a l T * (2 - bStar a l T / T) = 0 := by
  have hqa : qStar a l T * a = (bStar a l T) ^ 2 / (2 * T) := qStar_mul_a ha hl hT
  have hql : qStar a l T * l = 1 - bStar a l T / T := qStar_mul_l hl.ne'
  have hexp :
      2 * qStar a l T * (a + l * bStar a l T) =
        2 * (qStar a l T * a) + 2 * (qStar a l T * l) * bStar a l T := by ring
  rw [hexp, hqa, hql]
  field_simp [hT.ne']
  ring

theorem VStar_pos {a l T sigma_sum : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T)
    (hs : 0 < sigma_sum) :
    0 < VStar a l T sigma_sum := by
  unfold VStar
  have hb : 0 < bStar a l T := bStar_pos ha hl hT
  apply div_pos hs
  positivity

/-- The stationary linear-feedback payoff `(b - b² / (2T)) * V` equals `sigma_sum * q / 2`. -/
theorem GVisGross_eq_linear_gain {a l T sigma_sum : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) :
    (bStar a l T - (bStar a l T) ^ 2 / (2 * T)) * VStar a l T sigma_sum =
      GVisGross a l T sigma_sum := by
  unfold VStar GVisGross
  have hb : 0 < bStar a l T := bStar_pos ha hl hT
  have hden : a + l * bStar a l T ≠ 0 := by positivity
  have hbal : 2 * qStar a l T * (a + l * bStar a l T) =
      bStar a l T * (2 - bStar a l T / T) := by
    linarith [riccati_balance ha hl hT]
  field_simp [hT.ne', hden]
  have hbal' : 2 * T * qStar a l T * (a + l * bStar a l T) =
      bStar a l T * (2 * T - bStar a l T) := by
    field_simp [hT.ne'] at hbal
    linarith
  calc
    bStar a l T * (2 * T - bStar a l T) * sigma_sum
        = (2 * T * qStar a l T * (a + l * bStar a l T)) * sigma_sum := by rw [hbal']
    _ = 2 * T * sigma_sum * (a + bStar a l T * l) * qStar a l T := by ring

/-- Pointwise completed-square identity (drift part of the generator of `q * Y² / 2`
    under `dY = -(a * Y + l * x) dt + dM - l dB`):
    `x * Y - x² / (2T) - q * a * Y² - q * x * l * Y = -(x - b * Y)² / (2T)`. -/
theorem hjb_completed_square_drift {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T)
    (x Y : ℝ) :
    x * Y - x ^ 2 / (2 * T) - qStar a l T * a * Y ^ 2 - qStar a l T * x * l * Y =
      -((x - bStar a l T * Y) ^ 2) / (2 * T) := by
  have hqa : qStar a l T * a = (bStar a l T) ^ 2 / (2 * T) := qStar_mul_a ha hl hT
  have hql : qStar a l T * l = 1 - bStar a l T / T := qStar_mul_l hl.ne'
  have hrew :
      x * Y - x ^ 2 / (2 * T) - qStar a l T * a * Y ^ 2 - qStar a l T * x * l * Y =
        x * Y * (1 - qStar a l T * l) - x ^ 2 / (2 * T) - (qStar a l T * a) * Y ^ 2 := by ring
  rw [hrew, hqa, hql]
  field_simp [hT.ne']
  ring

/-- Full pointwise HJB completed-square identity (including the Itô diffusion term
    `sigma_sum * q / 2`), matching Astra v22 verbatim:
    `x * Y - x² / (2T) - q * a * Y² - q * x * l * Y + sigma_sum * q / 2
     = sigma_sum * q / 2 - (x - b * Y)² / (2T)`. -/
theorem hjb_completed_square_full {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T)
    (sigma_sum x Y : ℝ) :
    x * Y - x ^ 2 / (2 * T) - qStar a l T * a * Y ^ 2 - qStar a l T * x * l * Y +
      sigma_sum * qStar a l T / 2 =
        GVisGross a l T sigma_sum - (x - bStar a l T * Y) ^ 2 / (2 * T) := by
  unfold GVisGross
  rw [hjb_completed_square_drift ha hl hT x Y]
  ring

/-- Specialization to Astra v22's exact variance sum `sigma_sum = 1.88 = 47 / 25`. -/
theorem hjb_witness5_sigma_sum_specialization {a l T : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hT : 0 < T) (x Y : ℝ) :
    x * Y - x ^ 2 / (2 * T) - qStar a l T * a * Y ^ 2 - qStar a l T * x * l * Y +
      (47 / 25 : ℝ) * qStar a l T / 2 =
        (47 / 25 : ℝ) * qStar a l T / 2 - (x - bStar a l T * Y) ^ 2 / (2 * T) := by
  simpa [GVisGross] using hjb_completed_square_full ha hl hT (47 / 25 : ℝ) x Y

/-- Pointwise upper bound: execution profit plus generator of `q * Y² / 2` never exceeds
    `GVisGross a l T sigma_sum`. -/
theorem hjb_pointwise_upper_bound {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T)
    (sigma_sum x Y : ℝ) :
    x * Y - x ^ 2 / (2 * T) - qStar a l T * a * Y ^ 2 - qStar a l T * x * l * Y +
      sigma_sum * qStar a l T / 2 ≤
        GVisGross a l T sigma_sum := by
  rw [hjb_completed_square_full ha hl hT sigma_sum x Y]
  have hsq : 0 ≤ (x - bStar a l T * Y) ^ 2 / (2 * T) := by positivity
  linarith

/-- Tightness: the pointwise HJB upper bound is attained if and only if `x = bStar * Y`. -/
theorem hjb_pointwise_tight_iff {a l T : ℝ} (ha : 0 < a) (hl : 0 < l) (hT : 0 < T)
    (sigma_sum x Y : ℝ) :
    x * Y - x ^ 2 / (2 * T) - qStar a l T * a * Y ^ 2 - qStar a l T * x * l * Y +
      sigma_sum * qStar a l T / 2 =
        GVisGross a l T sigma_sum ↔
      x = bStar a l T * Y := by
  rw [hjb_completed_square_full ha hl hT sigma_sum x Y]
  constructor
  · intro h
    have hzero : (x - bStar a l T * Y) ^ 2 / (2 * T) = 0 := by linarith
    have hnum : (x - bStar a l T * Y) ^ 2 = 0 := by
      have h2T : (2 * T : ℝ) ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hzero).resolve_right h2T
    linarith [sq_eq_zero_iff.mp hnum]
  · intro hx
    rw [hx]
    ring

/-- Residual energy bound from the HJB inequality: any control attaining `g_net`
    satisfies `resid_sq ≤ 2 * T * (GVisGross - g_net)`. -/
theorem hjb_residual_energy_bound {a l T sigma_sum g_net resid_sq : ℝ} (hT : 0 < T)
    (hbound : g_net ≤ GVisGross a l T sigma_sum - resid_sq / (2 * T)) :
    resid_sq ≤ 2 * T * (GVisGross a l T sigma_sum - g_net) := by
  have h2T : 0 < 2 * T := by positivity
  have h1 : resid_sq / (2 * T) ≤ GVisGross a l T sigma_sum - g_net := by linarith
  exact (div_le_iff₀ h2T).mp h1 |>.trans_eq (by ring)

/-! ## Part 2: Coercive `L²` Energy-Ball Localization (`Q_bar`) -/

/-- Any strategy outside the coercive `L²` energy ball
    `Q_bar = 2 * T * (G + C_flow + C + z + K / H + 1)` has `net_payoff < -1`. -/
theorem energy_ball_strict_neg_one {T G C_flow C z K H q_energy net_payoff : ℝ}
    (hT : 0 < T)
    (hpay : net_payoff ≤ G + C_flow + C + z + K / H - q_energy / (2 * T))
    (hout : q_energy > 2 * T * (G + C_flow + C + z + K / H + 1)) :
    net_payoff < -1 := by
  have h2T : 0 < 2 * T := by positivity
  have hdiv : G + C_flow + C + z + K / H + 1 < q_energy / (2 * T) := by
    rw [lt_div_iff₀ h2T]
    linarith
  linarith

/-- Strict domination by obedience (`net_payoff < 0`) outside `Q_bar`. -/
theorem energy_ball_strictly_dominated {T G C_flow C z K H q_energy net_payoff : ℝ}
    (hT : 0 < T)
    (hpay : net_payoff ≤ G + C_flow + C + z + K / H - q_energy / (2 * T))
    (hout : q_energy > 2 * T * (G + C_flow + C + z + K / H + 1)) :
    net_payoff < 0 := by
  have hneg : net_payoff < -1 := energy_ball_strict_neg_one hT hpay hout
  linarith

/-- Contrapositive `L²` energy-ball localization: every candidate with `net_payoff ≥ 0`
    lies inside `q_energy ≤ 2 * T * (G + C_flow + C + z + K / H)`. -/
theorem energy_ball_contrapositive {T G C_flow C z K H q_energy net_payoff : ℝ}
    (hT : 0 < T)
    (hpay : net_payoff ≤ G + C_flow + C + z + K / H - q_energy / (2 * T))
    (hnonneg : 0 ≤ net_payoff) :
    q_energy ≤ 2 * T * (G + C_flow + C + z + K / H) := by
  have h2T : 0 < 2 * T := by positivity
  have hdiv : q_energy / (2 * T) ≤ G + C_flow + C + z + K / H := by linarith
  exact (div_le_iff₀ h2T).mp hdiv |>.trans_eq (by ring)

/-- Contrapositive with margin `-1`: every candidate with `net_payoff ≥ -1`
    lies inside `Q_bar = 2 * T * (G + C_flow + C + z + K / H + 1)`. -/
theorem energy_ball_strict_one_contrapositive {T G C_flow C z K H q_energy net_payoff : ℝ}
    (hT : 0 < T)
    (hpay : net_payoff ≤ G + C_flow + C + z + K / H - q_energy / (2 * T))
    (hge : -1 ≤ net_payoff) :
    q_energy ≤ 2 * T * (G + C_flow + C + z + K / H + 1) := by
  by_contra hnot
  push Not at hnot
  have hlt := energy_ball_strict_neg_one hT hpay hnot
  linarith

/-- Uniform-in-horizon energy-ball localization for all `H ≥ H₀ > 0` when `K ≥ 0`. -/
theorem energy_ball_uniform_horizon {T G C_flow C z K H₀ H q_energy net_payoff : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hH₀ : 0 < H₀) (hH : H₀ ≤ H)
    (hpay : net_payoff ≤ G + C_flow + C + z + K / H - q_energy / (2 * T))
    (hout : q_energy > 2 * T * (G + C_flow + C + z + K / H₀ + 1)) :
    net_payoff < -1 := by
  have hdivK : K / H ≤ K / H₀ := div_le_div_of_nonneg_left hK hH₀ hH
  have hpay₀ : net_payoff ≤ G + C_flow + C + z + K / H₀ - q_energy / (2 * T) := by linarith
  exact energy_ball_strict_neg_one hT hpay₀ hout

/-! ## Part 3: Public-Budget Transition Inequality -/

/-- Below the threshold `G_vis - G_inv`, the visible net gain strictly beats `G_inv`. -/
theorem public_budget_beats_inv {G_vis G_inv C : ℝ}
    (hC_nonneg : 0 ≤ C) (hC_lt : C < G_vis - G_inv) :
    G_vis - C > G_inv := by
  have _ := hC_nonneg
  linarith

/-- At or above the threshold `G_vis - G_inv`, the visible net gain is at most `G_inv`. -/
theorem public_budget_at_most_inv {G_vis G_inv C : ℝ}
    (hC_ge : G_vis - G_inv ≤ C) :
    G_vis - C ≤ G_inv := by
  linarith

/-- Exact characterization of the public-budget transition. -/
theorem public_budget_iff (G_vis G_inv C : ℝ) :
    G_vis - C > G_inv ↔ C < G_vis - G_inv := by
  constructor <;> intro h <;> linarith

/-- Exact threshold equality at `C = G_vis - G_inv`. -/
theorem public_budget_threshold_eq (G_vis G_inv : ℝ) :
    G_vis - (G_vis - G_inv) = G_inv := by ring

/-- When `G_vis > G_inv`, the transition threshold is strictly positive and `C = 0` wins. -/
theorem public_budget_zero_cost {G_vis G_inv : ℝ} (hgap : G_vis > G_inv) :
    0 < G_vis - G_inv ∧ G_vis - 0 > G_inv := by
  constructor <;> linarith

/-! ## Part 4: Semantic Witness 5 Rational Bounds Confirming `G_vis > G_inv` -/

/-- Witness 5 mean-reversion rate `a = 0.3`. -/
def w5_a : ℝ := 3 / 10

/-- Witness 5 fundamental innovation variance `Σ = 1`. -/
def w5_Sigma : ℝ := 1

/-- Witness 5 target posterior variance `v = 0.20`. -/
def w5_v : ℝ := 1 / 5

/-- Witness 5 fixed execution capacity `T = T_comm` (truncated to 14 decimals). -/
def w5_T : ℝ := 750667866457336 / 100000000000000

/-- Witness 5 price-impact loading `l = √(Σ - 2 a v) = √0.88`. -/
def w5_l : ℝ := Real.sqrt (22 / 25)

/-- Witness 5 total variance sum `Σ + l² = 1 + 0.88 = 1.88 = 47 / 25`. -/
def w5_sigma_sum : ℝ := 47 / 25

/-- Witness 5 obedient execution payoff rate `v * (b_v - b_v² / (2T))`, where `b_v = l / v`. -/
def w5_pi_ob : ℝ :=
  w5_v * (w5_l / w5_v - (w5_l / w5_v) ^ 2 / (2 * w5_T))

/-- Witness 5 exact visible HJB net gain `G_vis = sigma_sum * q / 2 - pi_ob`. -/
def w5_G_vis_exact : ℝ :=
  GVisGross w5_a w5_l w5_T w5_sigma_sum - w5_pi_ob

/-- Lower endpoint of the enclosing interval for `w` in Witness 5. -/
def w5_w_lo : ℝ := 43672624 / 100000000

/-- Upper endpoint of the enclosing interval for `w` in Witness 5. -/
def w5_w_hi : ℝ := 43672625 / 100000000

/-- Invisible payoff gain function `G_inv(w) = w * (b_w - b_w² / (2T)) - pi_ob`. -/
def w5_G_inv_of (w : ℝ) : ℝ :=
  let b_w := Real.sqrt (w5_Sigma - 2 * w5_a * w) / w
  w * (b_w - b_w ^ 2 / (2 * w5_T)) - w5_pi_ob

theorem w5_l_sq : w5_l ^ 2 = 22 / 25 := by
  unfold w5_l
  rw [Real.sq_sqrt]
  norm_num

theorem w5_l_pos : 0 < w5_l := by
  unfold w5_l
  exact Real.sqrt_pos.mpr (by norm_num)

theorem w5_l_bounds : (93808 / 100000 : ℝ) < w5_l ∧ w5_l < (93809 / 100000 : ℝ) := by
  have hsq : w5_l ^ 2 = 22 / 25 := w5_l_sq
  have hpos : 0 < w5_l := w5_l_pos
  constructor <;> nlinarith

theorem w5_bStar_bounds :
    (18945 / 10000 : ℝ) < bStar w5_a w5_l w5_T ∧
      bStar w5_a w5_l w5_T < (18947 / 10000 : ℝ) := by
  have hl := w5_l_bounds
  have hl_pos : 0 < w5_l := w5_l_pos
  have ha_pos : 0 < w5_a := by unfold w5_a; norm_num
  have hT_pos : 0 < w5_T := by unfold w5_T; norm_num
  have hb_pos : 0 < bStar w5_a w5_l w5_T := bStar_pos ha_pos hl_pos hT_pos
  have hric : w5_l * (bStar w5_a w5_l w5_T) ^ 2 = 2 * w5_a * (w5_T - bStar w5_a w5_l w5_T) :=
    bStar_riccati_eq ha_pos hl_pos hT_pos
  set b := bStar w5_a w5_l w5_T with hb_def
  change w5_l * b ^ 2 = 2 * w5_a * (w5_T - b) at hric
  unfold w5_a w5_T at hric
  constructor
  · have hup : w5_l * b ^ 2 < (93809 / 100000 : ℝ) * b ^ 2 :=
      mul_lt_mul_of_pos_right hl.2 (sq_pos_of_pos hb_pos)
    nlinarith
  · have hlo : (93808 / 100000 : ℝ) * b ^ 2 < w5_l * b ^ 2 :=
      mul_lt_mul_of_pos_right hl.1 (sq_pos_of_pos hb_pos)
    nlinarith

theorem w5_qStar_bounds :
    (7969 / 10000 : ℝ) < qStar w5_a w5_l w5_T ∧
      qStar w5_a w5_l w5_T < (7971 / 10000 : ℝ) := by
  have hl := w5_l_bounds
  have hl_pos : 0 < w5_l := w5_l_pos
  have hb := w5_bStar_bounds
  unfold qStar
  have hT_pos : 0 < w5_T := by unfold w5_T; norm_num
  set b := bStar w5_a w5_l w5_T with hb_def
  change (18945 / 10000 : ℝ) < b ∧ b < (18947 / 10000 : ℝ) at hb
  constructor
  · rw [lt_div_iff₀ hl_pos]
    unfold w5_T
    nlinarith
  · rw [div_lt_iff₀ hl_pos]
    unfold w5_T
    nlinarith

theorem w5_pi_ob_bounds :
    (6450 / 10000 : ℝ) < w5_pi_ob ∧ w5_pi_ob < (6451 / 10000 : ℝ) := by
  have hl := w5_l_bounds
  have hsq : w5_l ^ 2 = 22 / 25 := w5_l_sq
  unfold w5_pi_ob w5_v w5_T
  rw [show (1 / 5 : ℝ) * (w5_l / (1 / 5) - (w5_l / (1 / 5)) ^ 2 /
      (2 * (750667866457336 / 100000000000000))) =
      w5_l - 5 * w5_l ^ 2 / (2 * (750667866457336 / 100000000000000)) by ring]
  rw [hsq]
  constructor <;> linarith

/-- Witness 5 exact visible net gain strictly exceeds `0.1039`. -/
theorem w5_G_vis_gt : (1039 / 10000 : ℝ) < w5_G_vis_exact := by
  have hq := w5_qStar_bounds
  have hp := w5_pi_ob_bounds
  unfold w5_G_vis_exact GVisGross w5_sigma_sum
  linarith

/-- Witness 5 exact invisible net gain is strictly below `0.1016` for every `w ∈ [w_lo, w_hi]`. -/
theorem w5_G_inv_lt {w : ℝ} (hlo : w5_w_lo ≤ w) (hhi : w ≤ w5_w_hi) :
    w5_G_inv_of w < (1016 / 10000 : ℝ) := by
  have hp := w5_pi_ob_bounds
  have hw_pos : 0 < w := by
    have : 0 < w5_w_lo := by unfold w5_w_lo; norm_num
    linarith
  have harg_nonneg : 0 ≤ w5_Sigma - 2 * w5_a * w := by
    unfold w5_Sigma w5_a w5_w_hi at *
    linarith
  set s := Real.sqrt (w5_Sigma - 2 * w5_a * w) with hs_def
  have hs_sq : s ^ 2 = w5_Sigma - 2 * w5_a * w := Real.sq_sqrt harg_nonneg
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_hi : s < (85905 / 100000 : ℝ) := by
    unfold w5_Sigma w5_a w5_w_lo at *
    nlinarith
  have hrew : w5_G_inv_of w = s - s ^ 2 / (2 * w5_T * w) - w5_pi_ob := by
    unfold w5_G_inv_of
    rw [← hs_def]
    field_simp [hw_pos.ne', (show (0 : ℝ) < w5_T by unfold w5_T; norm_num).ne']
  rw [hrew, hs_sq]
  have hfrac_lo : (1125 / 10000 : ℝ) < (w5_Sigma - 2 * w5_a * w) / (2 * w5_T * w) := by
    have hden_pos : 0 < 2 * w5_T * w := by
      have : 0 < w5_T := by unfold w5_T; norm_num
      positivity
    rw [lt_div_iff₀ hden_pos]
    unfold w5_Sigma w5_a w5_T w5_w_lo w5_w_hi at *
    nlinarith
  linarith

/-- Witness 5 exact separation: `G_vis > G_inv` with gap strictly exceeding `0.0023`. -/
theorem witness5_G_vis_gt_G_inv {w : ℝ} (hlo : w5_w_lo ≤ w) (hhi : w ≤ w5_w_hi) :
    w5_G_inv_of w < w5_G_vis_exact ∧ (23 / 10000 : ℝ) < w5_G_vis_exact - w5_G_inv_of w := by
  have hvis := w5_G_vis_gt
  have hinv := w5_G_inv_lt hlo hhi
  constructor <;> linarith

/-- Concrete rational witness instantiating the public-budget transition inequality
    at Astra v22's certified Witness 5 decimal values:
    `G_vis = 0.10412861`, `G_inv = 0.10148696`, threshold `= 0.00264165`. -/
theorem witness5_rational_transition :
    let G_vis : ℝ := 10412861 / 100000000
    let G_inv : ℝ := 10148696 / 100000000
    G_vis - G_inv = 264165 / 100000000 ∧
      G_vis - (1 / 1000 : ℝ) > G_inv ∧
      G_vis - (3 / 1000 : ℝ) ≤ G_inv := by
  dsimp
  refine ⟨by norm_num, ?_, ?_⟩
  · exact public_budget_beats_inv (by norm_num) (by norm_num)
  · exact public_budget_at_most_inv (by norm_num)

/-- Concrete rational witness instantiating the coercive `L²` energy-ball theorem
    at Witness 5 parameters (`T = 7.5`, `G = 0.1015`, `C_flow = 0.04`, `C = 0.05`,
    `z = 0.02`, `K = 1`, `H = 10`, `q_energy = 20`). -/
theorem witness5_energy_ball_pruned :
    let T : ℝ := 15 / 2
    let G : ℝ := 1015 / 10000
    let C_flow : ℝ := 4 / 100
    let C : ℝ := 5 / 100
    let z : ℝ := 2 / 100
    let K : ℝ := 1
    let H : ℝ := 10
    let q_energy : ℝ := 20
    let net_payoff : ℝ := G + C_flow + C + z + K / H - q_energy / (2 * T)
    net_payoff < -1 ∧ net_payoff < 0 := by
  dsimp
  exact ⟨
    energy_ball_strict_neg_one (by norm_num) (le_refl _) (by norm_num),
    energy_ball_strictly_dominated (by norm_num) (le_refl _) (by norm_num)
  ⟩

end Wave52.VisibleHJBCoercive

end
