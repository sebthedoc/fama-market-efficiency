import Mathlib

set_option autoImplicit false

/-!
# Wave 56 — LocalFisherDeterrence (24th Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` of three core results from the
local-Fisher-score deterrence analysis (`CARBON_V24_TIER4PLUS_VERDICT.md` §2.1):

1. **Local-shading deterrence dominance:**
   - `rebatedNetPayoff G z TV := G - z * TV`
   - `participationDualRent G B z μ E_div := G - μ * B - z * E_div`
   - `local_shading_strict_dominance`: if `G(u) > 0`, `z_w * TV(u) < G(u)`, and
     `z_w * TV(w) = G(w)`, then `x^w` is strictly dominated by `x^u` at `z_w`.
   - `local_shading_deterrence_threshold_strict_lt`: `G(w) / TV(w) < G(u) / TV(u)`.
   - `local_shading_not_deterred_under_participation`: participation-constrained
     dual rent strictly exceeds `0` whenever `z_w * TV(u) < G(u)` and the
     constrained penalty is no larger than `z_w * TV(u)`.
   - `local_fisher_limit_dominates`: infinitesimal shading `u = v + ε` earns
     strictly positive rent whenever `z_w < Jp / S_pos`.
   - Exact rational Witness 5 witnesses for `x^{0.30}` at `z_w = 0.399285`:
     - Unconditional `μ = 0` lower bound: `G_030 - z_w * TV_030 > 0.0248 > 0`
       and strictly dominates `x^w`.
     - Participation-constrained dual bound: `> 0.026` whenever the binding
       optimal-`μ*` penalty satisfies `μ* * B_W5 + z_w * E_{1+μ*} < 0.0524676`
       (matching the reported `0.05148983` penalty giving `+0.02697777`).
     - Threshold jump ratios: `z_IC^{1-pole} > 7 * z_w` and
       `z_IC^{1-pole, reb} > 2 * z_w^{reb}`.

2. **2D elliptical Student-`t_ν` local-shading floor formula:**
   - `B_ell nu Jp eta1 eta2 := 2 * Jp / ((nu + 2) * eta1 - (eta1 + eta2))`
   - `B_ell_pos`: strictly positive for `Jp > 0`, `eta1 > 0`, `(nu + 1) * eta1 > eta2`.
   - `B_ell_strictAnti_nu`: strictly antitone in `nu`.
   - `B_ell_le_of_le_nu`: monotone corollary for `nu₁ ≤ nu₂`.
   - Exact rational Witness 5 reversal of `v24`:
     `B_ell 3 > B_W5`, `B_ell 4 > B_W5`, and `B_ell 5 < B_W5`.

3. **Finite-space participation-constrained `E_{1+μ}` duality & exact contract attainment:**
   - General `Fin n` definitions: `hockeyStickDiv`, `expectedUnder`,
     `FeasibleContract`, `primalPayoff`, `dualValue`.
   - `weak_duality_fin`: for every `μ ≥ 0` and every feasible contract
     `0 ≤ F ≤ z` with `E_0[F] ≤ B`, `dualValue μ ≤ primalPayoff F`.
   - `strong_duality_threshold_attainment_fin`: for any complementary-slackness
     threshold contract `F*` at `μ* ≥ 0`, exact zero duality gap
     `dualValue μ* = primalPayoff F*`, primal optimality over all feasible `F`,
     and dual optimality over all `μ ≥ 0`.
   - `fin2_exact_minimax_attainment`: concrete `Fin 2` witness with binding budget.
   - `fin3_exact_minimax_attainment`: concrete `Fin 3` witness with three distinct
     likelihood ratios (`1/4 < 3/2 < 2`), strictly positive optimal multiplier
     `μ* = 1/2`, binding budget `E_0[F*] = B = 3/8`, and interior contract
     `F* = ![0, 1/2, 1]` attaining zero duality gap `3/16`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `extern`.
-/

namespace Wave56
namespace LocalFisherDeterrence

/-! ## Section 1: Local-shading deterrence dominance -/

/-- Rebated (`μ = 0`, `C = 0`) net excess payoff of a `Q`-invisible strategy. -/
def rebatedNetPayoff (G z TV : ℝ) : ℝ :=
  G - z * TV

/-- Participation-constrained Lagrangian dual rent of a `Q`-invisible strategy. -/
def participationDualRent (G B z μ E_div : ℝ) : ℝ :=
  G - μ * B - z * E_div

/-- **Local-shading deterrence dominance:**
If `x^u` earns strictly positive gross gain `G_u > 0`, satisfies `z_w * TV_u < G_u`,
while `x^w` is pushed to indifference `z_w * TV_w = G_w`, then `x^w` is strictly
dominated by `x^u` at penalty slope `z_w`. -/
theorem local_shading_strict_dominance {G_u G_w z_w TV_u TV_w : ℝ}
    (_hGu : 0 < G_u)
    (hu : z_w * TV_u < G_u)
    (hw : z_w * TV_w = G_w) :
    rebatedNetPayoff G_w z_w TV_w = 0 ∧
    0 < rebatedNetPayoff G_u z_w TV_u ∧
    rebatedNetPayoff G_w z_w TV_w < rebatedNetPayoff G_u z_w TV_u := by
  unfold rebatedNetPayoff
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Strict ordering of rebated deterrence thresholds `G_w / TV_w < G_u / TV_u`. -/
theorem local_shading_deterrence_threshold_strict_lt {G_u G_w z_w TV_u TV_w : ℝ}
    (hTVu : 0 < TV_u)
    (hTVw : 0 < TV_w)
    (hu : z_w * TV_u < G_u)
    (hw : z_w * TV_w = G_w) :
    G_w / TV_w < G_u / TV_u := by
  have h1 : G_w / TV_w = z_w := by
    rw [div_eq_iff (ne_of_gt hTVw)]
    linarith
  have h2 : z_w < G_u / TV_u := by
    rw [lt_div_iff₀ hTVu]
    linarith
  linarith

/-- Under a participation constraint `E_0[F] ≤ B`, any strategy with `z_w * TV_u < G_u`
retains strictly positive dual rent at any `μ* ≥ 0` whose constrained penalty does not
exceed the unconstrained `TV` penalty. -/
theorem local_shading_not_deterred_under_participation
    {G_u B z_w TV_u μ_star E_div_star : ℝ}
    (hu : z_w * TV_u < G_u)
    (hpen : μ_star * B + z_w * E_div_star ≤ z_w * TV_u) :
    0 < rebatedNetPayoff G_u z_w TV_u ∧
    rebatedNetPayoff G_u z_w TV_u ≤ participationDualRent G_u B z_w μ_star E_div_star ∧
    0 < participationDualRent G_u B z_w μ_star E_div_star := by
  unfold rebatedNetPayoff participationDualRent
  refine ⟨by linarith, by linarith, by linarith⟩

/-- First-order local-Fisher limit: for any `z_w < Jp / S_pos`, infinitesimal
shading `ε > 0` yields strictly positive excess rent. -/
theorem local_fisher_limit_dominates {Jp S_pos z_w ε : ℝ}
    (hS : 0 < S_pos)
    (hz : z_w < Jp / S_pos)
    (hε : 0 < ε) :
    0 < rebatedNetPayoff (Jp * ε) z_w (S_pos * ε) := by
  unfold rebatedNetPayoff
  have h1 : z_w * S_pos < Jp := (lt_div_iff₀ hS).mp hz
  have h2 : 0 < Jp - z_w * S_pos := by linarith
  have h3 : 0 < (Jp - z_w * S_pos) * ε := mul_pos h2 hε
  linarith

/-! ### Exact rational Witness 5 constants & local-shading witnesses -/

/-- Witness 5 obedient excess gain of `x^w`. -/
noncomputable def G_W5 : ℝ := 101486958585591724 / 10 ^ 18

/-- Witness 5 total variation `TV_A(w)`. -/
noncomputable def TV_W5 : ℝ := 2557250 / 10 ^ 7

/-- Witness 5 participation budget `B_W5`. -/
noncomputable def B_W5 : ℝ := 69676862997311709 / 10 ^ 18

/-- Witness 5 `v24` rebated 3-policy threshold `z_IC^reb(w)`. -/
noncomputable def z_w_reb : ℝ := 3968597420 / 10 ^ 10

/-- Witness 5 `v24` participation-constrained 3-policy threshold `z_IC(B_W5)`. -/
noncomputable def z_w_part : ℝ := 399285 / 10 ^ 6

/-- Witness 5 excess gain `G(0.30)` of intermediate stealth control `x^{0.30}`. -/
noncomputable def G_030 : ℝ := 784676 / 10 ^ 7

/-- Witness 5 total variation `TV_A(0.30)`. -/
noncomputable def TV_030 : ℝ := 1342902 / 10 ^ 7

/-- Witness 5 marginal profit at obedience `J'(v, T)`. -/
noncomputable def Jp_W5 : ℝ := 1345382764891052 / 10 ^ 15

/-- Witness 5 local-Fisher positive score expectation `E_0[S(X)_+]`. -/
noncomputable def S_pos_W5 : ℝ := 1640816 / 10 ^ 6

/-- Witness 5 exact 1-pole rebated local-Fisher deterrence threshold. -/
noncomputable def z_IC_1pole_reb_W5 : ℝ := 8199475724 / 10 ^ 10

/-- Witness 5 exact 1-pole participation-constrained deterrence threshold. -/
noncomputable def z_IC_1pole_W5 : ℝ := 28102042560 / 10 ^ 10

/-- Exact rational Witness 5 check: even the unconstrained (`μ = 0`) TV lower bound
for `x^{0.30}` at `z_w = 0.399285` is strictly above `0.0248` (`0.024847537493`). -/
theorem witness5_x030_rebated_gt_00248 :
    248 / 10000 < rebatedNetPayoff G_030 z_w_part TV_030 := by
  unfold rebatedNetPayoff G_030 z_w_part TV_030
  norm_num

/-- Exact rational Witness 5 check: `x^{0.30}` strictly dominates `x^w` at
`z_w = 0.399285` (where `x^w` earns `≤ 0` while `x^{0.30}` earns `> 0.0248`). -/
theorem witness5_x030_strict_dominates_xw :
    rebatedNetPayoff G_W5 z_w_part TV_W5 < 0 ∧
    248 / 10000 < rebatedNetPayoff G_030 z_w_part TV_030 ∧
    rebatedNetPayoff G_W5 z_w_part TV_W5 < rebatedNetPayoff G_030 z_w_part TV_030 := by
  unfold rebatedNetPayoff G_W5 TV_W5 G_030 TV_030 z_w_part
  norm_num

/-- Exact rational Witness 5 check: applying `local_shading_strict_dominance` to
`x^{0.30}` at the exact `x^w` indifference slope `G_W5 / TV_W5`. -/
theorem witness5_x030_dominates_at_xw_indifference :
    let z_indiff := G_W5 / TV_W5
    rebatedNetPayoff G_W5 z_indiff TV_W5 = 0 ∧
    0 < rebatedNetPayoff G_030 z_indiff TV_030 ∧
    rebatedNetPayoff G_W5 z_indiff TV_W5 < rebatedNetPayoff G_030 z_indiff TV_030 := by
  intro z_indiff
  apply local_shading_strict_dominance
  · unfold G_030; norm_num
  · change (G_W5 / TV_W5) * TV_030 < G_030
    unfold G_W5 TV_W5 G_030 TV_030; norm_num
  · change (G_W5 / TV_W5) * TV_W5 = G_W5
    have hpos : TV_W5 ≠ 0 := by unfold TV_W5; norm_num
    field_simp [hpos]

/-- Exact rational Witness 5 check: under the participation constraint `B_W5`,
any optimal-`μ*` penalty satisfying `μ* * B_W5 + z_w * E_{1+μ*} ≤ 0.0524676`
(such as the reported `0.05148983` yielding `+0.02697777`) gives `x^{0.30}`
strictly more than `0.026` net rent at `z_w = 0.399285`. -/
theorem witness5_x030_participation_gt_0026 {μ_star E_div_star : ℝ}
    (hpen : μ_star * B_W5 + z_w_part * E_div_star < 524676 / 10 ^ 7) :
    26 / 1000 < participationDualRent G_030 B_W5 z_w_part μ_star E_div_star := by
  unfold participationDualRent G_030
  linarith

/-- Exact rational Witness 5 threshold jumps: `z_IC^{1-pole} > 7 * z_w`
(`7.038x`) and `z_IC^{1-pole, reb} > 2 * z_w^{reb}` (`2.066x`). -/
theorem witness5_1pole_threshold_ratios :
    7 * z_w_part < z_IC_1pole_W5 ∧
    2 * z_w_reb < z_IC_1pole_reb_W5 := by
  unfold z_w_part z_IC_1pole_W5 z_w_reb z_IC_1pole_reb_W5
  norm_num

/-! ## Section 2: 2D elliptical Student-`t_ν` local-shading floor formula -/

/-- Closed-form 2D elliptical Student-`t_ν` local-shading participation floor. -/
noncomputable def B_ell (nu Jp eta1 eta2 : ℝ) : ℝ :=
  2 * Jp / ((nu + 2) * eta1 - (eta1 + eta2))

lemma B_ell_denom_eq (nu eta1 eta2 : ℝ) :
    (nu + 2) * eta1 - (eta1 + eta2) = (nu + 1) * eta1 - eta2 := by
  ring

lemma B_ell_denom_pos {nu eta1 eta2 : ℝ}
    (hcond : eta2 < (nu + 1) * eta1) :
    0 < (nu + 2) * eta1 - (eta1 + eta2) := by
  rw [B_ell_denom_eq]
  linarith

/-- Strict positivity of `B_ell nu Jp eta1 eta2` for `Jp > 0`, `eta1 > 0`,
and `(nu + 1) * eta1 > eta2`. -/
theorem B_ell_pos {nu Jp eta1 eta2 : ℝ}
    (hJp : 0 < Jp)
    (_heta1 : 0 < eta1)
    (hcond : eta2 < (nu + 1) * eta1) :
    0 < B_ell nu Jp eta1 eta2 := by
  unfold B_ell
  exact div_pos (by linarith) (B_ell_denom_pos hcond)

/-- Strict antitonicity of `B_ell nu Jp eta1 eta2` in the tail index `nu`. -/
theorem B_ell_strictAnti_nu {nu1 nu2 Jp eta1 eta2 : ℝ}
    (hJp : 0 < Jp)
    (heta1 : 0 < eta1)
    (hcond1 : eta2 < (nu1 + 1) * eta1)
    (hnu : nu1 < nu2) :
    B_ell nu2 Jp eta1 eta2 < B_ell nu1 Jp eta1 eta2 := by
  unfold B_ell
  have hd1 : 0 < (nu1 + 2) * eta1 - (eta1 + eta2) := B_ell_denom_pos hcond1
  have hlt : (nu1 + 2) * eta1 - (eta1 + eta2) < (nu2 + 2) * eta1 - (eta1 + eta2) := by
    nlinarith
  exact div_lt_div_of_pos_left (by linarith) hd1 hlt

/-- Weak antitonicity corollary for `nu1 ≤ nu2`. -/
theorem B_ell_le_of_le_nu {nu1 nu2 Jp eta1 eta2 : ℝ}
    (hJp : 0 < Jp)
    (heta1 : 0 < eta1)
    (hcond1 : eta2 < (nu1 + 1) * eta1)
    (hnu : nu1 ≤ nu2) :
    B_ell nu2 Jp eta1 eta2 ≤ B_ell nu1 Jp eta1 eta2 := by
  rcases lt_or_eq_of_le hnu with hlt | heq
  · exact le_of_lt (B_ell_strictAnti_nu hJp heta1 hcond1 hlt)
  · rw [heq]

/-- Witness 5 leading eigenvalue `η₁` of whitened local covariance perturbation. -/
noncomputable def eta1_W5 : ℝ := 66010540323 / 10 ^ 10

/-- Witness 5 second eigenvalue `η₂` of whitened local covariance perturbation. -/
noncomputable def eta2_W5 : ℝ := -17389434874 / 10 ^ 10

/-- Exact Witness 5 reversal: `B_ell 3 > B_W5` (`0.095610 > 0.069677`). -/
theorem witness5_B_ell_3_gt_B_W5 :
    B_W5 < B_ell 3 Jp_W5 eta1_W5 eta2_W5 := by
  unfold B_ell B_W5 Jp_W5 eta1_W5 eta2_W5
  norm_num

/-- Exact Witness 5 reversal: `B_ell 4 > B_W5` (`0.077445 > 0.069677`). -/
theorem witness5_B_ell_4_gt_B_W5 :
    B_W5 < B_ell 4 Jp_W5 eta1_W5 eta2_W5 := by
  unfold B_ell B_W5 Jp_W5 eta1_W5 eta2_W5
  norm_num

/-- Exact Witness 5 boundary: `B_ell 5 < B_W5` (`0.065080 < 0.069677`). -/
theorem witness5_B_ell_5_lt_B_W5 :
    B_ell 5 Jp_W5 eta1_W5 eta2_W5 < B_W5 := by
  unfold B_ell B_W5 Jp_W5 eta1_W5 eta2_W5
  norm_num

/-- Complete Witness 5 tail-index ordering across `ν ∈ {3, 4, 5}`:
`B_ell 5 < B_W5 < B_ell 4 < B_ell 3`. -/
theorem witness5_B_ell_ordering :
    B_ell 5 Jp_W5 eta1_W5 eta2_W5 < B_W5 ∧
    B_W5 < B_ell 4 Jp_W5 eta1_W5 eta2_W5 ∧
    B_ell 4 Jp_W5 eta1_W5 eta2_W5 < B_ell 3 Jp_W5 eta1_W5 eta2_W5 := by
  refine ⟨witness5_B_ell_5_lt_B_W5, witness5_B_ell_4_gt_B_W5, ?_⟩
  apply B_ell_strictAnti_nu
  · unfold Jp_W5; norm_num
  · unfold eta1_W5; norm_num
  · unfold eta1_W5 eta2_W5; norm_num
  · norm_num

/-! ## Section 3: Finite-space participation-constrained `E_{1+μ}` duality & exact contract attainment -/

/-- Discrete hockey-stick divergence `E_{1+μ}(q ‖ p) = ∑ max(q_i - (1 + μ) p_i, 0)`. -/
def hockeyStickDiv {n : ℕ} (p q : Fin n → ℝ) (μ : ℝ) : ℝ :=
  ∑ i : Fin n, max (q i - (1 + μ) * p i) 0

/-- Expectation of a contract `F` under distribution `p`. -/
def expectedUnder {n : ℕ} (p F : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * F i

/-- Feasibility of a limited-liability, capped, participation-constrained contract. -/
def FeasibleContract {n : ℕ} (p : Fin n → ℝ) (z B : ℝ) (F : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ F i ∧ F i ≤ z) ∧ expectedUnder p F ≤ B

/-- Agent's net excess payoff against contract `F`: `g - (E_q[F] - E_p[F])`. -/
def primalPayoff {n : ℕ} (g : ℝ) (p q F : Fin n → ℝ) : ℝ :=
  g - (expectedUnder q F - expectedUnder p F)

/-- Lagrangian dual objective: `g - μ * B - z * E_{1+μ}(q ‖ p)`. -/
def dualValue {n : ℕ} (g B z μ : ℝ) (p q : Fin n → ℝ) : ℝ :=
  g - μ * B - z * hockeyStickDiv p q μ

lemma pointwise_hockeyStick_upper {a f z : ℝ} (hf0 : 0 ≤ f) (hfz : f ≤ z) :
    a * f ≤ z * max a 0 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    have h := mul_le_mul_of_nonneg_left hfz ha
    linarith
  · push Not at ha
    rw [max_eq_right (le_of_lt ha)]
    have h : a * f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hf0
    linarith

lemma pointwise_hockeyStick_eq {a f z : ℝ}
    (hgt : 0 < a → f = z)
    (hlt : a < 0 → f = 0) :
    a * f = z * max a 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [hlt ha, max_eq_right (le_of_lt ha)]
    ring
  · subst ha
    simp
  · rw [hgt ha, max_eq_left (le_of_lt ha)]
    ring

/-- **Weak minimax duality on any finite space `Fin n`:**
For every `μ ≥ 0` and every feasible contract `F` (`0 ≤ F ≤ z`, `E_p[F] ≤ B`),
`dualValue g B z μ p q ≤ primalPayoff g p q F`. -/
theorem weak_duality_fin {n : ℕ} {g B z μ : ℝ} {p q F : Fin n → ℝ}
    (hμ : 0 ≤ μ)
    (hF : FeasibleContract p z B F) :
    dualValue g B z μ p q ≤ primalPayoff g p q F := by
  unfold dualValue primalPayoff hockeyStickDiv expectedUnder
  have hsum :
      ∑ i : Fin n, (q i - (1 + μ) * p i) * F i ≤
      z * ∑ i : Fin n, max (q i - (1 + μ) * p i) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    exact pointwise_hockeyStick_upper (hF.1 i).1 (hF.1 i).2
  have hdecomp :
      ∑ i : Fin n, q i * F i - ∑ i : Fin n, p i * F i =
      μ * ∑ i : Fin n, p i * F i + ∑ i : Fin n, (q i - (1 + μ) * p i) * F i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hbud : μ * ∑ i : Fin n, p i * F i ≤ μ * B :=
    mul_le_mul_of_nonneg_left hF.2 hμ
  linarith

/-- **Strong minimax duality and exact optimal contract attainment on `Fin n`:**
Any feasible threshold contract `F*` satisfying complementary slackness at `μ* ≥ 0`
achieves exact zero duality gap, minimizes `primalPayoff` over all feasible contracts,
and maximizes `dualValue` over all `μ ≥ 0`. -/
theorem strong_duality_threshold_attainment_fin {n : ℕ} {g B z μ_star : ℝ}
    {p q F_star : Fin n → ℝ}
    (hμ : 0 ≤ μ_star)
    (hF : FeasibleContract p z B F_star)
    (hcs : μ_star * (B - expectedUnder p F_star) = 0)
    (hgt : ∀ i : Fin n, (1 + μ_star) * p i < q i → F_star i = z)
    (hlt : ∀ i : Fin n, q i < (1 + μ_star) * p i → F_star i = 0) :
    dualValue g B z μ_star p q = primalPayoff g p q F_star ∧
    (∀ F : Fin n → ℝ, FeasibleContract p z B F →
      primalPayoff g p q F_star ≤ primalPayoff g p q F) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      dualValue g B z μ p q ≤ dualValue g B z μ_star p q) := by
  have heq_sum :
      ∑ i : Fin n, (q i - (1 + μ_star) * p i) * F_star i =
      z * ∑ i : Fin n, max (q i - (1 + μ_star) * p i) 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact pointwise_hockeyStick_eq
      (fun ha => hgt i (by linarith))
      (fun ha => hlt i (by linarith))
  have hdecomp :
      expectedUnder q F_star - expectedUnder p F_star =
      μ_star * expectedUnder p F_star +
      ∑ i : Fin n, (q i - (1 + μ_star) * p i) * F_star i := by
    unfold expectedUnder
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hgap : dualValue g B z μ_star p q = primalPayoff g p q F_star := by
    unfold dualValue primalPayoff hockeyStickDiv
    have hmuB : μ_star * expectedUnder p F_star = μ_star * B := by linarith
    linarith
  refine ⟨hgap, ?_, ?_⟩
  · intro F hF'
    rw [← hgap]
    exact weak_duality_fin hμ hF'
  · intro μ hμ'
    rw [hgap]
    exact weak_duality_fin hμ' hF

/-! ### Concrete `Fin 2` and `Fin 3` minimax attainment witnesses -/

/-- Concrete `Fin 2` participation-constrained witness:
`p = ![1/2, 1/2]`, `q = ![1/4, 3/4]`, `z = 1`, `B = 1/4`, `g = 1/2`,
optimal multiplier `μ* = 1/2`, optimal contract `F* = ![0, 1/2]`
with binding budget `E_p[F*] = 1/4 = B` and exact minimax value `3/8`. -/
theorem fin2_exact_minimax_attainment :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let q : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let F_star : Fin 2 → ℝ := ![0, 1 / 2]
    let z : ℝ := 1
    let B : ℝ := 1 / 4
    let g : ℝ := 1 / 2
    let μ_star : ℝ := 1 / 2
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
    expectedUnder p F_star = B ∧
    dualValue g B z μ_star p q = 3 / 8 ∧
    primalPayoff g p q F_star = 3 / 8 ∧
    (∀ F : Fin 2 → ℝ, FeasibleContract p z B F →
      primalPayoff g p q F_star ≤ primalPayoff g p q F) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      dualValue g B z μ p q ≤ dualValue g B z μ_star p q) := by
  intro p q F_star z B g μ_star
  have hF : FeasibleContract p z B F_star := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simp [F_star, z]
      · simp [F_star, z]; norm_num
    · simp [expectedUnder, p, F_star, B, Fin.sum_univ_two]
      norm_num
  have hcs : μ_star * (B - expectedUnder p F_star) = 0 := by
    simp [expectedUnder, p, F_star, B, μ_star, Fin.sum_univ_two]
    norm_num
  have hgt : ∀ i : Fin 2, (1 + μ_star) * p i < q i → F_star i = z := by
    intro i hi
    fin_cases i
    · simp [p, q, μ_star] at hi; norm_num at hi
    · simp [p, q, μ_star] at hi; norm_num at hi
  have hlt : ∀ i : Fin 2, q i < (1 + μ_star) * p i → F_star i = 0 := by
    intro i hi
    fin_cases i
    · simp [F_star]
    · simp [p, q, μ_star] at hi; norm_num at hi
  have hsd := strong_duality_threshold_attainment_fin
    (g := g) (by norm_num [μ_star]) hF hcs hgt hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsd.2.1, hsd.2.2⟩
  · intro i
    fin_cases i
    · simp [p]
    · simp [p]
  · simp [p, Fin.sum_univ_two]; norm_num
  · intro i
    fin_cases i
    · simp [q]
    · simp [q]; norm_num
  · simp [q, Fin.sum_univ_two]; norm_num
  · simp [expectedUnder, p, F_star, B, Fin.sum_univ_two]; norm_num
  · simp [dualValue, hockeyStickDiv, p, q, g, B, z, μ_star, Fin.sum_univ_two]; norm_num
  · simp [primalPayoff, expectedUnder, p, q, F_star, g, Fin.sum_univ_two]; norm_num

/-- Concrete `Fin 3` participation-constrained witness with strictly ordered
likelihood ratios `1/4 < 3/2 < 2`, strictly interior optimal multiplier `μ* = 1/2`,
binding budget `E_p[F*] = 3/8 = B`, and three-regime optimal contract
`F* = ![0, 1/2, 1]` attaining exact zero duality gap `3/16`. -/
theorem fin3_exact_minimax_attainment :
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let q : Fin 3 → ℝ := ![1 / 8, 3 / 8, 1 / 2]
    let F_star : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let z : ℝ := 1
    let B : ℝ := 3 / 8
    let g : ℝ := 1 / 2
    let μ_star : ℝ := 1 / 2
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
    q 0 / p 0 < q 1 / p 1 ∧ q 1 / p 1 < q 2 / p 2 ∧
    expectedUnder p F_star = B ∧
    dualValue g B z μ_star p q = 3 / 16 ∧
    primalPayoff g p q F_star = 3 / 16 ∧
    (∀ F : Fin 3 → ℝ, FeasibleContract p z B F →
      primalPayoff g p q F_star ≤ primalPayoff g p q F) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      dualValue g B z μ p q ≤ dualValue g B z μ_star p q) := by
  intro p q F_star z B g μ_star
  have hF : FeasibleContract p z B F_star := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simp [F_star, z]
      · simp [F_star, z]; norm_num
      · simp [F_star, z]
    · simp [expectedUnder, p, F_star, B, Fin.sum_univ_three]
      norm_num
  have hcs : μ_star * (B - expectedUnder p F_star) = 0 := by
    simp [expectedUnder, p, F_star, B, μ_star, Fin.sum_univ_three]
    norm_num
  have hgt : ∀ i : Fin 3, (1 + μ_star) * p i < q i → F_star i = z := by
    intro i hi
    fin_cases i
    · simp [p, q, μ_star] at hi; norm_num at hi
    · simp [p, q, μ_star] at hi; norm_num at hi
    · simp [F_star, z]
  have hlt : ∀ i : Fin 3, q i < (1 + μ_star) * p i → F_star i = 0 := by
    intro i hi
    fin_cases i
    · simp [F_star]
    · simp [p, q, μ_star] at hi; norm_num at hi
    · simp [p, q, μ_star] at hi; norm_num at hi
  have hsd := strong_duality_threshold_attainment_fin
    (g := g) (by norm_num [μ_star]) hF hcs hgt hlt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsd.2.1, hsd.2.2⟩
  · intro i
    fin_cases i
    · simp [p]
    · simp [p]
    · simp [p]
  · simp [p, Fin.sum_univ_three]; norm_num
  · intro i
    fin_cases i
    · simp [q]
    · simp [q]; norm_num
    · simp [q]
  · simp [q, Fin.sum_univ_three]; norm_num
  · simp [p, q]; norm_num
  · simp [p, q]; norm_num
  · simp [expectedUnder, p, F_star, B, Fin.sum_univ_three]; norm_num
  · simp [dualValue, hockeyStickDiv, p, q, g, B, z, μ_star, Fin.sum_univ_three]; norm_num
  · simp [primalPayoff, expectedUnder, p, q, F_star, g, Fin.sum_univ_three]; norm_num

end LocalFisherDeterrence
end Wave56
