import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fostel and Geanakoplos (2008), p. 1241, footnote 30: Two Separating Collateral Equilibria

Formalizes an explicit one-issuing-state, two-terminal-state economy in the model of
Ana Fostel and John Geanakoplos, *"Leverage Cycles and the Anxious Economy"*,
*American Economic Review* 98(4), 2008, pp. 1226–1228 (Section IV.A) and pp. 1239–1241
(Section V.A), footnote 30 (*"Whether there are other equilibria in this model is an open
question."*), under **N2** (the literal inactive-market price schedule of footnote 31, with
no upper cap needed).

## Economy parameters (all small rationals)
- States: root `1` (issuance) and two terminal states `U, D`, with `δ = 1`, `q_U = q_D = 1/2`.
- Assets: `J = J^c = {G, B}` (both collateralizable), deliveries `D_G = (2, 2)`, `D_B = (1, 1)`.
- Explicit positive type weights: `μ_G = 1`, `μ_B = 1/100`.
- Representative investor:
  - `u_I(x) = -1 / (3 * (x + 1/100)^3)` (differentiable, strictly increasing, strictly concave on `[0, ∞)`).
  - Endowments: `e_1^I = 3/10`, `e_U^I = e_D^I = 1/50`, initial assets `y_{1*G}^I = y_{1*B}^I = 1/100`
    (so effective terminal income is `e_2_eff = 1/20`).
  - Whole budget set: `y_G, y_B ≥ 0`, promise `φ ∈ ℝ` of either sign, collateral constraint
    `φ ≤ y_G * min(D_{UG}, D_{DG}) + y_B * min(D_{UB}, D_{DB})`, consumption `x_1, x_U, x_D ≥ 0`.
- Emerging countries (`k ∈ {G, B}`):
  - `u_C(x) = 24 * x - 1 / (x + 1/500)` (identical for both types; differentiable, strictly
    increasing, strictly concave, unbounded above on `[0, ∞)`).
  - Zero consumption endowment at `1`, one unit of asset `k`, terminal endowments `e_U^k = e_D^k = 1`.
  - Budget set over all `z ∈ [0, 1]` and whole price schedule `p : ℝ → ℝ`.

## Main theorems proved (zero `sorry`, zero custom axioms)
1. `uI_hasDerivAt`, `uI_strictMonoOn`, `uI_strictConcaveOn`,
   `uC_hasDerivAt`, `uC_strictMonoOn`, `uC_strictConcaveOn`:
   printed utility assumptions proved on all of `Set.Ici (0 : ℝ)`.
2. `investor_prices_unique`: for every fixed `(zG, zB) ∈ [0, 1]^2`, the investor's
   `z`-collateral equilibrium prices `(pG, pB, r)` are **unique**.
3. `exists_fn31_schedule`: for each separating equilibrium candidate, the literal footnote 31
   inactive-market price schedule exists, is unique, strictly positive, and finite for every
   `z ∈ (0, 1]` (no cap needed).
4. `exists_two_separating_equilibria`: there exist two N2 separating collateral equilibria
   `E₁, E₂` with `E₁.zG ∈ (31/100, 34/100)` and `E₂.zG ∈ (34/100, 37/100)`, strictly differing
   in issuance `zG`, active prices `pG, pB`, interest rate `r`, and consumption of the investor
   and both country types.

The Dubey–Geanakoplos (2002) optimistic `d`-agent refinement (**N3**) is proved on paper in
`PROOF.md` (not formalized in this Lean file). Pooling equilibria are not settled here.
-/

namespace FostelGeanakoplos2008

noncomputable section

open Set

/-! ### 1. Exact parameters -/

def alpha : ℝ := 24
def cB    : ℝ := 1 / 500
def cI    : ℝ := 1 / 100
def e1I   : ℝ := 3 / 10
def e2Raw : ℝ := 1 / 50
def y0G   : ℝ := 1 / 100
def y0B   : ℝ := 1 / 100
def e2Eff : ℝ := 1 / 20  -- = e2Raw + dUG * y0G + dUB * y0B
def eC    : ℝ := 1
def dUG   : ℝ := 2
def dDG   : ℝ := 2
def dUB   : ℝ := 1
def dDB   : ℝ := 1
def muG   : ℝ := 1
def muB   : ℝ := 1 / 100

lemma e2Eff_eq : e2Eff = e2Raw + dUG * y0G + dUB * y0B := by
  unfold e2Eff e2Raw dUG y0G dUB y0B; norm_num

lemma muG_pos : 0 < muG := by unfold muG; norm_num
lemma muB_pos : 0 < muB := by unfold muB; norm_num
lemma cB_pos : 0 < cB := by unfold cB; norm_num
lemma cI_pos : 0 < cI := by unfold cI; norm_num
lemma dG_gt_dB : dUB < dUG ∧ dDB < dDG := by unfold dUG dDG dUB dDB; norm_num

/-! ### 2. Utilities and proofs of their printed assumptions on `[0, ∞)` -/

/-- Investor Bernoulli utility `u_I(x) = -1 / (3 * (x + cI)^3)`. -/
def uI (x : ℝ) : ℝ := -1 / (3 * (x + cI) ^ 3)

/-- Derivative `u_I'(x) = 1 / (x + cI)^4`. -/
def duI (x : ℝ) : ℝ := 1 / (x + cI) ^ 4

/-- Investor expected utility (`δ = 1`, `q_U = q_D = 1/2`). -/
def UI (x1 xU xD : ℝ) : ℝ := uI x1 + (1 / 2) * uI xU + (1 / 2) * uI xD

/-- Country Bernoulli utility `u_C(x) = 24 * x - 1 / (x + cB)` (same for G and B). -/
def uC (x : ℝ) : ℝ := alpha * x - 1 / (x + cB)

/-- Derivative `u_C'(x) = 24 + 1 / (x + cB)^2`. -/
def duC (x : ℝ) : ℝ := alpha + 1 / (x + cB) ^ 2

/-- Country expected utility (`δ = 1`, `q_U = q_D = 1/2`). -/
def UC (x1 xU xD : ℝ) : ℝ := uC x1 + (1 / 2) * uC xU + (1 / 2) * uC xD

lemma duI_pos {x : ℝ} (hx : 0 ≤ x) : 0 < duI x := by
  unfold duI
  have h : 0 < x + cI := by linarith [cI_pos]
  positivity

lemma duC_pos {x : ℝ} (hx : 0 ≤ x) : 0 < duC x := by
  unfold duC alpha
  have h : 0 < x + cB := by linarith [cB_pos]
  positivity

/-- Exact tangent-line upper bound for `u_I` on `[0, ∞)` (proves strict concavity directly). -/
lemma uI_le_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    uI y ≤ uI x + duI x * (y - x) := by
  unfold uI duI
  set a := x + cI
  set b := y + cI
  have ha : 0 < a := by linarith [cI_pos]
  have hb : 0 < b := by linarith [cI_pos]
  have hdiff : y - x = b - a := by ring
  rw [hdiff]
  have hnum : -1 / (3 * b ^ 3) - (-1 / (3 * a ^ 3) + 1 / a ^ 4 * (b - a)) =
      -((b - a) ^ 2 * (3 * b ^ 2 + 2 * a * b + a ^ 2)) / (3 * a ^ 4 * b ^ 3) := by
    field_simp
    ring
  have hnonpos : -((b - a) ^ 2 * (3 * b ^ 2 + 2 * a * b + a ^ 2)) / (3 * a ^ 4 * b ^ 3) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · have : 0 ≤ (b - a) ^ 2 * (3 * b ^ 2 + 2 * a * b + a ^ 2) := by positivity
      linarith
    · positivity
  linarith

/-- Strict tangent-line upper bound for `u_I` when `y ≠ x`. -/
lemma uI_lt_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≠ x) :
    uI y < uI x + duI x * (y - x) := by
  unfold uI duI
  set a := x + cI
  set b := y + cI
  have ha : 0 < a := by linarith [cI_pos]
  have hb : 0 < b := by linarith [cI_pos]
  have hdiff : y - x = b - a := by ring
  have hne : b - a ≠ 0 := by intro h; exact hxy (by linarith)
  rw [hdiff]
  have hnum : -1 / (3 * b ^ 3) - (-1 / (3 * a ^ 3) + 1 / a ^ 4 * (b - a)) =
      -((b - a) ^ 2 * (3 * b ^ 2 + 2 * a * b + a ^ 2)) / (3 * a ^ 4 * b ^ 3) := by
    field_simp
    ring
  have hneg : -((b - a) ^ 2 * (3 * b ^ 2 + 2 * a * b + a ^ 2)) / (3 * a ^ 4 * b ^ 3) < 0 := by
    apply div_neg_of_neg_of_pos
    · have h1 : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero hne
      have h2 : 0 < 3 * b ^ 2 + 2 * a * b + a ^ 2 := by positivity
      have : 0 < (b - a) ^ 2 * (3 * b ^ 2 + 2 * a * b + a ^ 2) := mul_pos h1 h2
      linarith
    · positivity
  linarith

/-- Exact tangent-line upper bound for `u_C` on `[0, ∞)`. -/
lemma uC_le_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    uC y ≤ uC x + duC x * (y - x) := by
  unfold uC duC
  set a := x + cB
  set b := y + cB
  have ha : 0 < a := by linarith [cB_pos]
  have hb : 0 < b := by linarith [cB_pos]
  have hdiff : y - x = b - a := by ring
  have hnum : (alpha * y - 1 / b) - ((alpha * x - 1 / a) + (alpha + 1 / a ^ 2) * (y - x)) =
      -(b - a) ^ 2 / (a ^ 2 * b) := by
    rw [hdiff]; field_simp; ring
  have hnonpos : -(b - a) ^ 2 / (a ^ 2 * b) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · have : 0 ≤ (b - a) ^ 2 := sq_nonneg _; linarith
    · positivity
  linarith

/-- Strict tangent-line upper bound for `u_C` when `y ≠ x`. -/
lemma uC_lt_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≠ x) :
    uC y < uC x + duC x * (y - x) := by
  unfold uC duC
  set a := x + cB
  set b := y + cB
  have ha : 0 < a := by linarith [cB_pos]
  have hb : 0 < b := by linarith [cB_pos]
  have hdiff : y - x = b - a := by ring
  have hne : b - a ≠ 0 := by intro h; exact hxy (by linarith)
  have hnum : (alpha * y - 1 / b) - ((alpha * x - 1 / a) + (alpha + 1 / a ^ 2) * (y - x)) =
      -(b - a) ^ 2 / (a ^ 2 * b) := by
    rw [hdiff]; field_simp; ring
  have hneg : -(b - a) ^ 2 / (a ^ 2 * b) < 0 := by
    apply div_neg_of_neg_of_pos
    · have : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero hne; linarith
    · positivity
  linarith

lemma uI_strictMonoOn : StrictMonoOn uI (Ici 0) := by
  intro x hx y hy hxy
  unfold uI
  have h1 : 0 < x + cI := by linarith [cI_pos, mem_Ici.mp hx]
  have h2 : x + cI < y + cI := by linarith
  have h3 : (x + cI) ^ 3 < (y + cI) ^ 3 := by gcongr
  have h4 : 1 / (3 * (y + cI) ^ 3) < 1 / (3 * (x + cI) ^ 3) := by
    apply one_div_lt_one_div_of_lt (by positivity) (by linarith)
  rw [neg_div, neg_div]
  linarith

lemma uC_strictMonoOn : StrictMonoOn uC (Ici 0) := by
  intro x hx y hy hxy
  unfold uC alpha
  have h1 : 0 < x + cB := by linarith [cB_pos, mem_Ici.mp hx]
  have h2 : x + cB < y + cB := by linarith
  have h3 : 1 / (y + cB) < 1 / (x + cB) := one_div_lt_one_div_of_lt h1 h2
  linarith

lemma uI_hasDerivAt {x : ℝ} (hx : 0 ≤ x) : HasDerivAt uI (duI x) x := by
  unfold uI duI
  have hne : x + cI ≠ 0 := by linarith [cI_pos]
  have hadd : HasDerivAt (fun t : ℝ => t + cI) 1 x := (hasDerivAt_id x).add_const cI
  have hpow : HasDerivAt (fun t : ℝ => (t + cI) ^ 3) (3 * (x + cI) ^ 2 * 1) x := hadd.pow 3
  have hmul : HasDerivAt (fun t : ℝ => 3 * (t + cI) ^ 3) (3 * (3 * (x + cI) ^ 2 * 1)) x :=
    hpow.const_mul 3
  have hne3 : 3 * (x + cI) ^ 3 ≠ 0 := by positivity
  have hinv : HasDerivAt (fun t : ℝ => (3 * (t + cI) ^ 3)⁻¹)
      (-(3 * (3 * (x + cI) ^ 2 * 1)) / (3 * (x + cI) ^ 3) ^ 2) x := hmul.inv hne3
  have hneg := hinv.neg
  convert hneg using 1
  · ext t; simp [div_eq_mul_inv]
  · field_simp

lemma hasDerivAt_uI_affine {a b : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun s : ℝ => uI (a + b * s)) (duI a * b) 0 := by
  have hne : a + cI ≠ 0 := by linarith [cI_pos]
  have hlin : HasDerivAt (fun s : ℝ => a + b * s + cI) b 0 := by
    have h1 : HasDerivAt (fun s : ℝ => b * s) (b * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul b
    have h2 : HasDerivAt (fun s : ℝ => a + b * s) (b * 1) 0 := h1.const_add a
    have h3 : HasDerivAt (fun s : ℝ => a + b * s + cI) (b * 1) 0 := h2.add_const cI
    rwa [mul_one] at h3
  have hpow : HasDerivAt (fun s : ℝ => (a + b * s + cI) ^ 3) (3 * (a + b * 0 + cI) ^ 2 * b) 0 :=
    hlin.pow 3
  have hmul : HasDerivAt (fun s : ℝ => 3 * (a + b * s + cI) ^ 3)
      (3 * (3 * (a + b * 0 + cI) ^ 2 * b)) 0 := hpow.const_mul 3
  have hne3 : 3 * (a + b * 0 + cI) ^ 3 ≠ 0 := by
    rw [mul_zero, add_zero]; positivity
  have hinv := (hmul.inv hne3).neg
  have hfun : (fun s : ℝ => uI (a + b * s)) = -(fun s : ℝ => (3 * (a + b * s + cI) ^ 3)⁻¹) := by
    ext s; unfold uI; rw [neg_div, one_div]; rfl
  rw [hfun]
  have hval : duI a * b = -(-(3 * (3 * (a + b * 0 + cI) ^ 2 * b)) / (3 * (a + b * 0 + cI) ^ 3) ^ 2) := by
    unfold duI; rw [mul_zero, add_zero]; field_simp
  rw [hval]
  exact hinv

lemma uC_hasDerivAt {x : ℝ} (hx : 0 ≤ x) : HasDerivAt uC (duC x) x := by
  unfold uC duC
  have hne : x + cB ≠ 0 := by linarith [cB_pos]
  have hlin : HasDerivAt (fun t : ℝ => alpha * t) (alpha * 1) x := (hasDerivAt_id x).const_mul alpha
  have hadd : HasDerivAt (fun t : ℝ => t + cB) 1 x := (hasDerivAt_id x).add_const cB
  have hinv : HasDerivAt (fun t : ℝ => (t + cB)⁻¹) (-1 / (x + cB) ^ 2) x := hadd.inv hne
  have hsub := hlin.sub hinv
  convert hsub using 1
  · ext t; simp [div_eq_mul_inv]
  · ring

lemma uI_strictConcaveOn : StrictConcaveOn ℝ (Ici 0) uI := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  set z := a * x + b * y
  have hz : 0 ≤ z := by
    have hx' : 0 ≤ x := mem_Ici.mp hx
    have hy' : 0 ≤ y := mem_Ici.mp hy
    nlinarith
  have hxz : x ≠ z := by
    intro h; apply hxy
    have : b * (y - x) = 0 := by linear_combination -h - x * hab
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hb.ne'
    · linarith
  have hyz : y ≠ z := by
    intro h; apply hxy
    have : a * (x - y) = 0 := by linear_combination -h - y * hab
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 ha.ne'
    · linarith
  have h1 := uI_lt_tangent hz (mem_Ici.mp hx) hxz
  have h2 := uI_lt_tangent hz (mem_Ici.mp hy) hyz
  have hlin : a * (x - z) + b * (y - z) = 0 := by
    change a * (x - (a * x + b * y)) + b * (y - (a * x + b * y)) = 0
    linear_combination -(a * x + b * y) * hab
  have hm1 := mul_lt_mul_of_pos_left h1 ha
  have hm2 := mul_lt_mul_of_pos_left h2 hb
  have heq : a * (uI z + duI z * (x - z)) + b * (uI z + duI z * (y - z)) = uI z := by
    linear_combination uI z * hab + duI z * hlin
  simp only [smul_eq_mul]
  change a * uI x + b * uI y < uI z
  linarith

lemma uC_strictConcaveOn : StrictConcaveOn ℝ (Ici 0) uC := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  set z := a * x + b * y
  have hz : 0 ≤ z := by
    have hx' : 0 ≤ x := mem_Ici.mp hx
    have hy' : 0 ≤ y := mem_Ici.mp hy
    nlinarith
  have hxz : x ≠ z := by
    intro h; apply hxy
    have : b * (y - x) = 0 := by linear_combination -h - x * hab
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hb.ne'
    · linarith
  have hyz : y ≠ z := by
    intro h; apply hxy
    have : a * (x - y) = 0 := by linear_combination -h - y * hab
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 ha.ne'
    · linarith
  have h1 := uC_lt_tangent hz (mem_Ici.mp hx) hxz
  have h2 := uC_lt_tangent hz (mem_Ici.mp hy) hyz
  have hlin : a * (x - z) + b * (y - z) = 0 := by
    change a * (x - (a * x + b * y)) + b * (y - (a * x + b * y)) = 0
    linear_combination -(a * x + b * y) * hab
  have hm1 := mul_lt_mul_of_pos_left h1 ha
  have hm2 := mul_lt_mul_of_pos_left h2 hb
  have heq : a * (uC z + duC z * (x - z)) + b * (uC z + duC z * (y - z)) = uC z := by
    linear_combination uC z * hab + duC z * hlin
  simp only [smul_eq_mul]
  change a * uC x + b * uC y < uC z
  linarith

lemma uC_continuousOn : ContinuousOn uC (Ici 0) :=
  fun _ hx => (uC_hasDerivAt (mem_Ici.mp hx)).continuousAt.continuousWithinAt

lemma uI_continuousOn : ContinuousOn uI (Ici 0) :=
  fun _ hx => (uI_hasDerivAt (mem_Ici.mp hx)).continuousAt.continuousWithinAt

/-! ### 3. Printed economy definitions: budget sets, z-collateral equilibrium, and N2 -/

/-- An investor choice `(x1, xU, xD, yG, yB, φ)`. -/
structure InvestorChoice where
  x1 : ℝ
  xU : ℝ
  xD : ℝ
  yG : ℝ
  yB : ℝ
  phi : ℝ

/-- The printed investor budget set `B^I(p, r)` (Section IV.A, p. 1228). -/
def inInvestorBudget (r pG pB : ℝ) (c : InvestorChoice) : Prop :=
  0 ≤ c.x1 ∧ 0 ≤ c.xU ∧ 0 ≤ c.xD ∧
  0 ≤ c.yG ∧ 0 ≤ c.yB ∧
  (c.x1 - e1I) + pG * (c.yG - y0G) + pB * (c.yB - y0B) ≤ c.phi / (1 + r) ∧
  (c.xU - e2Raw) ≤ -c.phi + c.yG * dUG + c.yB * dUB ∧
  (c.xD - e2Raw) ≤ -c.phi + c.yG * dDG + c.yB * dDB ∧
  c.phi ≤ c.yG * min dUG dDG + c.yB * min dUB dDB

/-- Standard `z`-collateral equilibrium (Section V.A, p. 1240; `r ≥ 0` per p. 1228). -/
structure ZCollateralEq (zG zB : ℝ) where
  pG : ℝ
  pB : ℝ
  r  : ℝ
  inv : InvestorChoice
  hpG : 0 ≤ pG
  hpB : 0 ≤ pB
  hr  : 0 ≤ r
  h_inv_mem : inInvestorBudget r pG pB inv
  h_inv_opt : ∀ c : InvestorChoice, inInvestorBudget r pG pB c →
    UI c.x1 c.xU c.xD ≤ UI inv.x1 inv.xU inv.xD
  h_clear_yG : inv.yG - y0G = muG * zG
  h_clear_yB : inv.yB - y0B = muB * zB
  h_clear_phi : inv.phi = 0
  h_clear_x1 : (inv.x1 - e1I) + muG * (pG * zG) + muB * (pB * zB) = 0
  h_clear_xU : inv.xU - e2Raw = inv.yG * dUG + inv.yB * dUB
  h_clear_xD : inv.xD - e2Raw = inv.yG * dDG + inv.yB * dDB

/-- A country choice `(x1, xU, xD, z)`. -/
structure CountryChoice where
  x1 : ℝ
  xU : ℝ
  xD : ℝ
  z  : ℝ

/-- The printed country budget set `B^{k,1}(p_sched)` (Section V.A, p. 1240). -/
def inCountryBudget (dU dD : ℝ) (pSched : ℝ → ℝ) (c : CountryChoice) : Prop :=
  0 ≤ c.x1 ∧ 0 ≤ c.xU ∧ 0 ≤ c.xD ∧
  0 ≤ c.z ∧ c.z ≤ 1 ∧
  c.x1 ≤ pSched c.z * c.z ∧
  c.xU = eC + (1 - c.z) * dU ∧
  c.xD = eC + (1 - c.z) * dD

/-- Exact footnote 31 (N2) separating collateral equilibrium (pp. 1241, fn. 31),
    with NO upper cap needed: every inactive `z ∈ (0, 1]` has a finite, strictly positive
    indifference price `pSched z > 0`. -/
structure SeparatingEqN2 where
  zG : ℝ
  zB : ℝ
  pSched : ℝ → ℝ
  zEq : ZCollateralEq zG zB
  xG : CountryChoice
  xB : CountryChoice
  hpSched_pos : ∀ z : ℝ, 0 < z → z ≤ 1 → 0 < pSched z
  h_match_G : pSched zG = zEq.pG
  h_match_B : pSched zB = zEq.pB
  h_xG_z : xG.z = zG
  h_xB_z : xB.z = zB
  h_xG_full : xG.x1 = zEq.pG * zG
  h_xB_full : xB.x1 = zEq.pB * zB
  h_xG_mem : inCountryBudget dUG dDG pSched xG
  h_xB_mem : inCountryBudget dUB dDB pSched xB
  h_xG_opt : ∀ c : CountryChoice, inCountryBudget dUG dDG pSched c →
    UC c.x1 c.xU c.xD ≤ UC xG.x1 xG.xU xG.xD
  h_xB_opt : ∀ c : CountryChoice, inCountryBudget dUB dDB pSched c →
    UC c.x1 c.xU c.xD ≤ UC xB.x1 xB.xU xB.xD
  h_sep : zG < zB
  h_fn31_below : ∀ z : ℝ, 0 < z → z < zG →
    UC (pSched z * z) (eC + (1 - z) * dUG) (eC + (1 - z) * dDG) = UC xG.x1 xG.xU xG.xD
  h_fn31_above : ∀ z : ℝ, zG < z → z ≤ 1 →
    UC (pSched z * z) (eC + (1 - z) * dUB) (eC + (1 - z) * dDB) = UC xB.x1 xB.xU xB.xD

/-! ### 4. Total supply and uniqueness of investor prices for every fixed `(zG, zB)` -/

def totalSupply (zG zB : ℝ) : ℝ := muG * zG * dUG + muB * zB * dUB

lemma totalSupply_eq (zG : ℝ) : totalSupply zG 1 = 2 * zG + 1 / 100 := by
  unfold totalSupply muG muB dUG dUB; ring

lemma totalSupply_nonneg {zG zB : ℝ} (hzG : 0 ≤ zG) (hzB : 0 ≤ zB) :
    0 ≤ totalSupply zG zB := by
  unfold totalSupply muG muB dUG dUB; linarith

/-- Key theorem: for ANY `z`-collateral equilibrium with `zG, zB ∈ [0, 1]`, the gross
    interest rate `R = 1 + r` satisfies `pG = 2 / R`, `pB = 1 / R`, and
    `R * (e1I + cI - S / R)^4 = (e2Eff + S + cI)^4` with `S = totalSupply zG zB`. -/
lemma investor_eq_characterization {zG zB : ℝ} (hzG : 0 ≤ zG) (hzG1 : zG ≤ 1)
    (hzB : 0 ≤ zB) (hzB1 : zB ≤ 1)
    (E : ZCollateralEq zG zB) :
    let R := 1 + E.r
    let S := totalSupply zG zB
    0 < R ∧ E.pG = 2 / R ∧ E.pB = 1 / R ∧
    E.inv.x1 = e1I - S / R ∧ E.inv.xU = e2Eff + S ∧ E.inv.xD = e2Eff + S ∧
    R * (e1I + cI - S / R) ^ 4 = (e2Eff + S + cI) ^ 4 := by
  intro R S
  have hR : 0 < R := by linarith [E.hr]
  have hx1_nn : 0 ≤ E.inv.x1 := E.h_inv_mem.1
  have hxU_nn : 0 ≤ E.inv.xU := E.h_inv_mem.2.1
  have hxD_nn : 0 ≤ E.inv.xD := E.h_inv_mem.2.2.1
  have hyG_val : E.inv.yG = y0G + muG * zG := by linarith [E.h_clear_yG]
  have hyB_val : E.inv.yB = y0B + muB * zB := by linarith [E.h_clear_yB]
  have hyG_pos : 0 < E.inv.yG := by
    rw [hyG_val]; unfold y0G muG; linarith
  have hyB_pos : 0 < E.inv.yB := by
    rw [hyB_val]; unfold y0B muB; linarith
  have hxU_eq : E.inv.xU = e2Eff + S := by
    have := E.h_clear_xU
    rw [hyG_val, hyB_val] at this
    unfold S totalSupply e2Eff e2Raw dUG dUB y0G y0B muG muB at *
    linarith
  have hxD_eq : E.inv.xD = e2Eff + S := by
    have := E.h_clear_xD
    rw [hyG_val, hyB_val] at this
    unfold S totalSupply e2Eff e2Raw dUG dDG dUB dDB y0G y0B muG muB at *
    linarith
  have hS_nn : 0 ≤ S := totalSupply_nonneg hzG hzB
  have h_e2_pos : 0 < e2Eff + S := by unfold e2Eff; linarith
  -- First prove pG = 2 / R and pB = 1 / R by testing feasible promise deviations!
  -- To prove pG ≤ 2 / R: sell ε of asset G (for small ε > 0), buy ε * pG of good 1,
  -- reduce phi by -2 * ε (lend 2ε at t=1? No, borrow -2ε -> lend 2ε at t=1, get +2ε at t=2).
  -- Actually: at optimum φ = 0, yG > 0, yB > 0, so we can vary yG by ±ε and φ by ±2ε,
  -- keeping xU and xD unchanged and changing x1 by ε * (2/R - pG)!
  have hpG_eq : E.pG = 2 / R := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- pG < 2 / R: increase yG by ε = 1, increase φ by 2, increase x1 by (2/R - pG) > 0!
      let c' : InvestorChoice :=
        { x1 := E.inv.x1 + (2 / R - E.pG)
          xU := E.inv.xU
          xD := E.inv.xD
          yG := E.inv.yG + 1
          yB := E.inv.yB
          phi := 2 }
      have hc' : inInvestorBudget E.r E.pG E.pB c' := by
        refine ⟨by simp only [c']; linarith, hxU_nn, hxD_nn, by simp only [c']; linarith,
          by simp only [c']; linarith [hyB_pos], ?_, ?_, ?_, ?_⟩
        · have h1 := E.h_inv_mem.2.2.2.2.2.1
          rw [E.h_clear_phi, zero_div] at h1
          have h1' : (c'.x1 - e1I) + E.pG * (c'.yG - y0G) + E.pB * (c'.yB - y0B) =
                 (E.inv.x1 - e1I) + E.pG * (E.inv.yG - y0G) + E.pB * (E.inv.yB - y0B) + 2 / R := by
            simp only [c']; ring
          rw [h1', show 1 + E.r = R from rfl]; simp only [c']; linarith
        · have h2 := E.h_inv_mem.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h2
          simp only [c', dUG, dUB] at h2 ⊢; linarith
        · have h3 := E.h_inv_mem.2.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h3
          simp only [c', dDG, dDB] at h3 ⊢; linarith
        · simp only [c', dUG, dDG, dUB, dDB, min_self]; linarith
      have hopt := E.h_inv_opt c' hc'
      have hlt_u : uI E.inv.x1 < uI (E.inv.x1 + (2 / R - E.pG)) :=
        uI_strictMonoOn hx1_nn (mem_Ici.mpr (by linarith)) (by linarith)
      have hopt' : uI (E.inv.x1 + (2 / R - E.pG)) ≤ uI E.inv.x1 := by
        have h : UI c'.x1 c'.xU c'.xD = UI E.inv.x1 E.inv.xU E.inv.xD + (uI (E.inv.x1 + (2 / R - E.pG)) - uI E.inv.x1) := by
          unfold UI; dsimp only [c']; ring
        linarith
      linarith
    · -- pG > 2 / R: decrease yG by ε = E.inv.yG > 0, decrease φ by 2 * ε, increase x1 by ε * (pG - 2/R) > 0!
      let ε := E.inv.yG
      let c' : InvestorChoice :=
        { x1 := E.inv.x1 + ε * (E.pG - 2 / R)
          xU := E.inv.xU
          xD := E.inv.xD
          yG := 0
          yB := E.inv.yB
          phi := -2 * ε }
      have hinc : 0 < ε * (E.pG - 2 / R) := mul_pos hyG_pos (by linarith)
      have hc' : inInvestorBudget E.r E.pG E.pB c' := by
        refine ⟨by simp only [c']; linarith, hxU_nn, hxD_nn, le_rfl,
          by simp only [c']; linarith [hyB_pos], ?_, ?_, ?_, ?_⟩
        · have h1 := E.h_inv_mem.2.2.2.2.2.1
          rw [E.h_clear_phi, zero_div] at h1
          have h1' : (c'.x1 - e1I) + E.pG * (c'.yG - y0G) + E.pB * (c'.yB - y0B) =
                 (E.inv.x1 - e1I) + E.pG * (E.inv.yG - y0G) + E.pB * (E.inv.yB - y0B) + (-2 * ε) / R := by
            simp only [c', ε]; ring
          rw [h1', show 1 + E.r = R from rfl]; simp only [c']; linarith
        · have h2 := E.h_inv_mem.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h2
          simp only [c', ε, dUG, dUB] at h2 ⊢; linarith
        · have h3 := E.h_inv_mem.2.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h3
          simp only [c', ε, dDG, dDB] at h3 ⊢; linarith
        · simp only [c', ε, dUG, dDG, dUB, dDB, min_self]; linarith
      have hopt := E.h_inv_opt c' hc'
      have hlt_u : uI E.inv.x1 < uI (E.inv.x1 + ε * (E.pG - 2 / R)) :=
        uI_strictMonoOn hx1_nn (mem_Ici.mpr (by linarith)) (by linarith)
      have hopt' : uI (E.inv.x1 + ε * (E.pG - 2 / R)) ≤ uI E.inv.x1 := by
        have h : UI c'.x1 c'.xU c'.xD = UI E.inv.x1 E.inv.xU E.inv.xD + (uI (E.inv.x1 + ε * (E.pG - 2 / R)) - uI E.inv.x1) := by
          unfold UI; dsimp only [c']; ring
        linarith
      linarith
  have hpB_eq : E.pB = 1 / R := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let c' : InvestorChoice :=
        { x1 := E.inv.x1 + (1 / R - E.pB)
          xU := E.inv.xU
          xD := E.inv.xD
          yG := E.inv.yG
          yB := E.inv.yB + 1
          phi := 1 }
      have hc' : inInvestorBudget E.r E.pG E.pB c' := by
        refine ⟨by simp only [c']; linarith, hxU_nn, hxD_nn,
          by simp only [c']; linarith [hyG_pos], by simp only [c']; linarith, ?_, ?_, ?_, ?_⟩
        · have h1 := E.h_inv_mem.2.2.2.2.2.1
          rw [E.h_clear_phi, zero_div] at h1
          have h1' : (c'.x1 - e1I) + E.pG * (c'.yG - y0G) + E.pB * (c'.yB - y0B) =
                 (E.inv.x1 - e1I) + E.pG * (E.inv.yG - y0G) + E.pB * (E.inv.yB - y0B) + 1 / R := by
            simp only [c']; ring
          rw [h1', show 1 + E.r = R from rfl]; simp only [c']; linarith
        · have h2 := E.h_inv_mem.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h2
          simp only [c', dUG, dUB] at h2 ⊢; linarith
        · have h3 := E.h_inv_mem.2.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h3
          simp only [c', dDG, dDB] at h3 ⊢; linarith
        · simp only [c', dUG, dDG, dUB, dDB, min_self]; linarith
      have hopt := E.h_inv_opt c' hc'
      have hlt_u : uI E.inv.x1 < uI (E.inv.x1 + (1 / R - E.pB)) :=
        uI_strictMonoOn hx1_nn (mem_Ici.mpr (by linarith)) (by linarith)
      have hopt' : uI (E.inv.x1 + (1 / R - E.pB)) ≤ uI E.inv.x1 := by
        have h : UI c'.x1 c'.xU c'.xD = UI E.inv.x1 E.inv.xU E.inv.xD + (uI (E.inv.x1 + (1 / R - E.pB)) - uI E.inv.x1) := by
          unfold UI; dsimp only [c']; ring
        linarith
      linarith
    · let ε := E.inv.yB
      let c' : InvestorChoice :=
        { x1 := E.inv.x1 + ε * (E.pB - 1 / R)
          xU := E.inv.xU
          xD := E.inv.xD
          yG := E.inv.yG
          yB := 0
          phi := -ε }
      have hinc : 0 < ε * (E.pB - 1 / R) := mul_pos hyB_pos (by linarith)
      have hc' : inInvestorBudget E.r E.pG E.pB c' := by
        refine ⟨by simp only [c']; linarith, hxU_nn, hxD_nn,
          by simp only [c']; linarith [hyG_pos], le_rfl, ?_, ?_, ?_, ?_⟩
        · have h1 := E.h_inv_mem.2.2.2.2.2.1
          rw [E.h_clear_phi, zero_div] at h1
          have h1' : (c'.x1 - e1I) + E.pG * (c'.yG - y0G) + E.pB * (c'.yB - y0B) =
                 (E.inv.x1 - e1I) + E.pG * (E.inv.yG - y0G) + E.pB * (E.inv.yB - y0B) + (-ε) / R := by
            simp only [c', ε]; ring
          rw [h1', show 1 + E.r = R from rfl]; simp only [c']; linarith
        · have h2 := E.h_inv_mem.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h2
          simp only [c', ε, dUG, dUB] at h2 ⊢; linarith
        · have h3 := E.h_inv_mem.2.2.2.2.2.2.2.1
          rw [E.h_clear_phi] at h3
          simp only [c', ε, dDG, dDB] at h3 ⊢; linarith
        · simp only [c', ε, dUG, dDG, dUB, dDB, min_self]; linarith
      have hopt := E.h_inv_opt c' hc'
      have hlt_u : uI E.inv.x1 < uI (E.inv.x1 + ε * (E.pB - 1 / R)) :=
        uI_strictMonoOn hx1_nn (mem_Ici.mpr (by linarith)) (by linarith)
      have hopt' : uI (E.inv.x1 + ε * (E.pB - 1 / R)) ≤ uI E.inv.x1 := by
        have h : UI c'.x1 c'.xU c'.xD = UI E.inv.x1 E.inv.xU E.inv.xD + (uI (E.inv.x1 + ε * (E.pB - 1 / R)) - uI E.inv.x1) := by
          unfold UI; dsimp only [c']; ring
        linarith
      linarith
  have hx1_eq : E.inv.x1 = e1I - S / R := by
    have h := E.h_clear_x1
    rw [hpG_eq, hpB_eq] at h
    unfold S totalSupply dUG dUB at *
    field_simp at h ⊢
    linarith
  -- Now prove the investor FOC: duI x1 = R * duI x2, by ruling out both strict inequalities
  -- via small feasible promise deviations φ = ±t (using x2 > 0, yG > 0, yB > 0).
  have hfoc : duI E.inv.x1 = R * duI (e2Eff + S) := by
    by_contra hne
    have hdu1_pos : 0 < duI E.inv.x1 := duI_pos hx1_nn
    have hdu2_pos : 0 < duI (e2Eff + S) := duI_pos h_e2_pos.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- duI x1 < R * duI x2: cannot have x1 = 0 because at x1 = 0, R = S/e1I ≤ 6.7 and
      -- duI 0 = 10^8 > R * duI (e2Eff + S).
      have hx1_pos : 0 < E.inv.x1 := by
        by_contra hx0
        have hx1_zero : E.inv.x1 = 0 := le_antisymm (not_lt.mp hx0) hx1_nn
        have hRS : S = R * e1I := by
          rw [hx1_zero] at hx1_eq
          have h1 : S / R = e1I := by linarith
          have h2 : S = e1I * R := (div_eq_iff hR.ne').mp h1
          linarith
        have hS_le : S ≤ 201 / 100 := by
          unfold S totalSupply muG muB dUG dUB
          linarith
        have hR_le : R ≤ 67 / 10 := by
          unfold e1I at hRS; linarith
        have hdu0 : duI 0 = 100000000 := by unfold duI cI; norm_num
        have hdu2_tight : duI (e2Eff + S) ≤ 1 / (6 / 100 : ℝ) ^ 4 := by
          unfold duI
          have h1 : (6 / 100 : ℝ) ≤ e2Eff + S + cI := by unfold e2Eff cI; linarith
          have h2 : (6 / 100 : ℝ) ^ 4 ≤ (e2Eff + S + cI) ^ 4 := by gcongr
          exact one_div_le_one_div_of_le (by norm_num) h2
        rw [hx1_zero, hdu0] at hlt
        norm_num at hdu2_tight
        nlinarith
      let f : ℝ → ℝ := fun s => uI (E.inv.x1 + -(1 / R) * s) + uI (e2Eff + S + 1 * s)
      have hf_deriv : HasDerivAt f (duI (e2Eff + S) - duI E.inv.x1 / R) 0 := by
        have h2 := hasDerivAt_uI_affine (a := E.inv.x1) (b := -(1 / R)) hx1_nn
        have h4 := hasDerivAt_uI_affine (a := e2Eff + S) (b := 1) h_e2_pos.le
        have hadd := h2.add h4
        rw [show duI (e2Eff + S) - duI E.inv.x1 / R =
            duI E.inv.x1 * -(1 / R) + duI (e2Eff + S) * 1 by ring]
        exact hadd
      have hf_dpos : 0 < duI (e2Eff + S) - duI E.inv.x1 / R := by
        have : duI E.inv.x1 / R < duI (e2Eff + S) := (div_lt_iff₀ hR).mpr (by linarith)
        linarith
      have hslope := hf_deriv.tendsto_slope_zero_right
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < (f s - f 0) / s := by
        have := hslope.eventually (lt_mem_nhds hf_dpos)
        exact this.mono fun s hs => by
          change 0 < s⁻¹ * (f (0 + s) - f 0) at hs
          rw [zero_add] at hs
          rw [div_eq_inv_mul]; exact hs
      have hpos_mem : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), s < R * E.inv.x1 :=
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (mul_pos hR hx1_pos))
      have hgt0 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < s := self_mem_nhdsWithin
      obtain ⟨s, hs_pos, hs_lt, hs_inc⟩ := Filter.Eventually.exists (hgt0.and (hpos_mem.and hev))
      have hfs_gt : f 0 < f s := by
        have := (div_pos_iff_of_pos_right hs_pos).mp hs_inc
        linarith
      let c' : InvestorChoice :=
        { x1 := E.inv.x1 - s / R
          xU := e2Eff + S + s
          xD := e2Eff + S + s
          yG := E.inv.yG
          yB := E.inv.yB
          phi := -s }
      have hc' : inInvestorBudget E.r E.pG E.pB c' := by
        refine ⟨?_, by dsimp only [c']; linarith, by dsimp only [c']; linarith,
          hyG_pos.le, hyB_pos.le, ?_, ?_, ?_, ?_⟩
        · have : s / R < E.inv.x1 := (div_lt_iff₀ hR).mpr (by linarith)
          dsimp only [c']; linarith
        · have h1 := E.h_inv_mem.2.2.2.2.2.1
          rw [E.h_clear_phi, zero_div] at h1
          rw [show 1 + E.r = R from rfl]
          dsimp only [c']; rw [neg_div]; linarith
        · have h2 := E.h_inv_mem.2.2.2.2.2.2.1
          rw [E.h_clear_phi, hxU_eq] at h2
          dsimp only [c']; linarith
        · have h3 := E.h_inv_mem.2.2.2.2.2.2.2.1
          rw [E.h_clear_phi, hxD_eq] at h3
          dsimp only [c']; linarith
        · have h4 := E.h_inv_mem.2.2.2.2.2.2.2.2
          rw [E.h_clear_phi] at h4
          dsimp only [c']; linarith
      have hopt := E.h_inv_opt c' hc'
      have hf0 : f 0 = UI E.inv.x1 E.inv.xU E.inv.xD := by
        dsimp only [f]; rw [mul_zero, add_zero, mul_zero, add_zero, hxU_eq, hxD_eq]; unfold UI; ring
      have hfs : f s = UI c'.x1 c'.xU c'.xD := by
        dsimp only [f, c']; unfold UI
        rw [show E.inv.x1 + -(1 / R) * s = E.inv.x1 - s / R by ring, one_mul]; ring
      linarith
    · -- duI x1 > R * duI x2: borrow small s > 0 (since e2Eff + S > 0 and collateral 2yG + yB > 0)
      let f : ℝ → ℝ := fun s => uI (E.inv.x1 + (1 / R) * s) + uI (e2Eff + S + (-1) * s)
      have hf_deriv : HasDerivAt f (duI E.inv.x1 / R - duI (e2Eff + S)) 0 := by
        have h2 := hasDerivAt_uI_affine (a := E.inv.x1) (b := 1 / R) hx1_nn
        have h4 := hasDerivAt_uI_affine (a := e2Eff + S) (b := -1) h_e2_pos.le
        have hadd := h2.add h4
        rw [show duI E.inv.x1 / R - duI (e2Eff + S) =
            duI E.inv.x1 * (1 / R) + duI (e2Eff + S) * (-1) by ring]
        exact hadd
      have hf_dpos : 0 < duI E.inv.x1 / R - duI (e2Eff + S) := by
        have : duI (e2Eff + S) < duI E.inv.x1 / R := (lt_div_iff₀ hR).mpr (by linarith)
        linarith
      have hcoll_pos : 0 < E.inv.yG * min dUG dDG + E.inv.yB * min dUB dDB := by
        unfold dUG dDG dUB dDB; simp only [min_self]; linarith
      have hslope := hf_deriv.tendsto_slope_zero_right
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < (f s - f 0) / s := by
        have := hslope.eventually (lt_mem_nhds hf_dpos)
        exact this.mono fun s hs => by
          change 0 < s⁻¹ * (f (0 + s) - f 0) at hs
          rw [zero_add] at hs
          rw [div_eq_inv_mul]; exact hs
      have hcap1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), s < e2Eff + S :=
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h_e2_pos)
      have hcap2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0),
          s < E.inv.yG * min dUG dDG + E.inv.yB * min dUB dDB :=
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hcoll_pos)
      have hgt0 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), 0 < s := self_mem_nhdsWithin
      obtain ⟨s, hs_pos, hs_1, hs_2, hs_inc⟩ := Filter.Eventually.exists (hgt0.and (hcap1.and (hcap2.and hev)))
      have hfs_gt : f 0 < f s := by
        have := (div_pos_iff_of_pos_right hs_pos).mp hs_inc
        linarith
      let c' : InvestorChoice :=
        { x1 := E.inv.x1 + s / R
          xU := e2Eff + S - s
          xD := e2Eff + S - s
          yG := E.inv.yG
          yB := E.inv.yB
          phi := s }
      have hc' : inInvestorBudget E.r E.pG E.pB c' := by
        refine ⟨by dsimp only [c']; positivity, by dsimp only [c']; linarith,
          by dsimp only [c']; linarith, hyG_pos.le, hyB_pos.le, ?_, ?_, ?_, ?_⟩
        · have h1 := E.h_inv_mem.2.2.2.2.2.1
          rw [E.h_clear_phi, zero_div] at h1
          rw [show 1 + E.r = R from rfl]
          dsimp only [c']; linarith
        · have h2 := E.h_inv_mem.2.2.2.2.2.2.1
          rw [E.h_clear_phi, hxU_eq] at h2
          dsimp only [c']; linarith
        · have h3 := E.h_inv_mem.2.2.2.2.2.2.2.1
          rw [E.h_clear_phi, hxD_eq] at h3
          dsimp only [c']; linarith
        · dsimp only [c']; linarith
      have hopt := E.h_inv_opt c' hc'
      have hf0 : f 0 = UI E.inv.x1 E.inv.xU E.inv.xD := by
        dsimp only [f]; rw [mul_zero, add_zero, mul_zero, add_zero, hxU_eq, hxD_eq]; unfold UI; ring
      have hfs : f s = UI c'.x1 c'.xU c'.xD := by
        dsimp only [f, c']; unfold UI
        rw [show E.inv.x1 + (1 / R) * s = E.inv.x1 + s / R by ring,
            show e2Eff + S + (-1) * s = e2Eff + S - s by ring]; ring
      linarith
  refine ⟨hR, hpG_eq, hpB_eq, hx1_eq, hxU_eq, hxD_eq, ?_⟩
  unfold duI at hfoc
  rw [hx1_eq] at hfoc
  have ha : 0 < e1I + cI - S / R := by linarith [cI_pos, hx1_eq, hx1_nn]
  have hb : 0 < e2Eff + S + cI := by linarith [cI_pos]
  have hrew : e1I - S / R + cI = e1I + cI - S / R := by ring
  rw [hrew] at hfoc
  have h1 : (e1I + cI - S / R) ^ 4 ≠ 0 := by positivity
  have h2 : (e2Eff + S + cI) ^ 4 ≠ 0 := by positivity
  have h' : 1 / (e1I + cI - S / R) ^ 4 = R / (e2Eff + S + cI) ^ 4 := by
    rw [hfoc, mul_one_div]
  have hcross := (div_eq_div_iff h1 h2).mp h'
  linarith

/-! ### 5. Uniqueness of investor prices for every fixed `(zG, zB) ∈ [0, 1]^2` -/

/-- Auxiliary pricing function `h(S, R) = R * (e1I + cI - S / R)^4 - (e2Eff + S + cI)^4`. -/
def invH (S R : ℝ) : ℝ :=
  R * (e1I + cI - S / R) ^ 4 - (e2Eff + S + cI) ^ 4

lemma invH_strictMono {S R₁ R₂ : ℝ} (hS : 0 ≤ S)
    (h1 : S / (e1I + cI) < R₁) (h12 : R₁ < R₂) :
    invH S R₁ < invH S R₂ := by
  unfold invH
  have hR1 : 0 < R₁ := lt_of_le_of_lt (by unfold e1I cI; positivity) h1
  have hR2 : 0 < R₂ := lt_trans hR1 h12
  have ha1 : 0 < e1I + cI - S / R₁ := by
    have : S / R₁ < e1I + cI := by
      have := (div_lt_iff₀ (by unfold e1I cI; norm_num : (0 : ℝ) < e1I + cI)).mp h1
      exact (div_lt_iff₀ hR1).mpr (by linarith)
    linarith
  have ha_le : e1I + cI - S / R₁ ≤ e1I + cI - S / R₂ := by
    have : S / R₂ ≤ S / R₁ := by
      apply div_le_div_of_nonneg_left hS hR1 h12.le
    linarith
  have hpow : (e1I + cI - S / R₁) ^ 4 ≤ (e1I + cI - S / R₂) ^ 4 := by gcongr
  have hpow_pos : 0 < (e1I + cI - S / R₁) ^ 4 := by positivity
  nlinarith

/-- **Uniqueness on the investors' side:** for every fixed `(zG, zB) ∈ [0, 1]^2`,
    any two `z`-collateral equilibria have the exact same prices `(pG, pB, r)`. -/
theorem investor_prices_unique {zG zB : ℝ} (hzG : 0 ≤ zG) (hzG1 : zG ≤ 1)
    (hzB : 0 ≤ zB) (hzB1 : zB ≤ 1)
    (E₁ E₂ : ZCollateralEq zG zB) :
    E₁.pG = E₂.pG ∧ E₁.pB = E₂.pB ∧ E₁.r = E₂.r := by
  have c1 := investor_eq_characterization hzG hzG1 hzB hzB1 E₁
  have c2 := investor_eq_characterization hzG hzG1 hzB hzB1 E₂
  set S := totalSupply zG zB
  have hS : 0 ≤ S := totalSupply_nonneg hzG hzB
  have hR1_lb : S / (e1I + cI) < 1 + E₁.r := by
    have hx1 : 0 ≤ E₁.inv.x1 := E₁.h_inv_mem.1
    rw [c1.2.2.2.1] at hx1
    have hpos : 0 < e1I + cI - S / (1 + E₁.r) := by linarith [cI_pos]
    have := (div_lt_iff₀ c1.1).mp (by linarith : S / (1 + E₁.r) < e1I + cI)
    exact (div_lt_iff₀ (by unfold e1I cI; norm_num : (0 : ℝ) < e1I + cI)).mpr (by linarith)
  have hR2_lb : S / (e1I + cI) < 1 + E₂.r := by
    have hx1 : 0 ≤ E₂.inv.x1 := E₂.h_inv_mem.1
    rw [c2.2.2.2.1] at hx1
    have hpos : 0 < e1I + cI - S / (1 + E₂.r) := by linarith [cI_pos]
    have := (div_lt_iff₀ c2.1).mp (by linarith : S / (1 + E₂.r) < e1I + cI)
    exact (div_lt_iff₀ (by unfold e1I cI; norm_num : (0 : ℝ) < e1I + cI)).mpr (by linarith)
  have hR_eq : 1 + E₁.r = 1 + E₂.r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := invH_strictMono hS hR1_lb hlt
      unfold invH at hm
      linarith [c1.2.2.2.2.2.2, c2.2.2.2.2.2.2]
    · have hm := invH_strictMono hS hR2_lb hgt
      unfold invH at hm
      linarith [c1.2.2.2.2.2.2, c2.2.2.2.2.2.2]
  have hr_eq : E₁.r = E₂.r := by linarith
  refine ⟨?_, ?_, hr_eq⟩
  · rw [c1.2.1, c2.2.1, hR_eq]
  · rw [c1.2.2.1, c2.2.2.1, hR_eq]

/-! ### 6. Existence and continuity of the equilibrium gross interest rate `R_of S` -/

/-- For `S > 0`, there is a unique `R > S / (e1I + cI)` solving `invH S R = 0`. -/
lemma exists_unique_R_pos_S {S : ℝ} (hS : 0 < S) :
    ∃! R : ℝ, S / (e1I + cI) < R ∧ invH S R = 0 := by
  set lo := S / (e1I + cI)
  have hlo_pos : 0 < lo := div_pos hS (by unfold e1I cI; norm_num)
  have h_e2_pos : 0 < e2Eff + S + cI := by unfold e2Eff cI; linarith
  set hi := max (2 * lo + 1) (16 * ((e2Eff + S + cI) / (e1I + cI)) ^ 4 + 1)
  have hlo_lt_hi : lo < hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hhi_pos : 0 < hi := lt_trans hlo_pos hlo_lt_hi
  have hhi_val : 0 < invH S hi := by
    unfold invH
    have he_pos : 0 < e1I + cI := by unfold e1I cI; norm_num
    have hS_div : S / hi ≤ (e1I + cI) / 2 := by
      have h1 : 2 * lo ≤ hi := by
        have := le_max_left (2 * lo + 1) (16 * ((e2Eff + S + cI) / (e1I + cI)) ^ 4 + 1)
        linarith
      have h2 : S / (e1I + cI) ≤ hi / 2 := by linarith
      have h3 : S ≤ hi / 2 * (e1I + cI) := (div_le_iff₀ he_pos).mp h2
      exact (div_le_iff₀ hhi_pos).mpr (by linarith)
    have hbase : (e1I + cI) / 2 ≤ e1I + cI - S / hi := by linarith
    have hpow : ((e1I + cI) / 2) ^ 4 ≤ (e1I + cI - S / hi) ^ 4 := by gcongr
    have hbound : 16 * ((e2Eff + S + cI) / (e1I + cI)) ^ 4 < hi := by
      have := le_max_right (2 * lo + 1) (16 * ((e2Eff + S + cI) / (e1I + cI)) ^ 4 + 1)
      linarith
    have hmul : hi * ((e1I + cI) / 2) ^ 4 ≤ hi * (e1I + cI - S / hi) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow hhi_pos.le
    have hcmp : (e2Eff + S + cI) ^ 4 < hi * ((e1I + cI) / 2) ^ 4 := by
      have hq : 0 < ((e1I + cI) / 2) ^ 4 := by positivity
      have := mul_lt_mul_of_pos_right hbound hq
      have hident : 16 * ((e2Eff + S + cI) / (e1I + cI)) ^ 4 * ((e1I + cI) / 2) ^ 4 =
          (e2Eff + S + cI) ^ 4 := by
        field_simp; ring
      linarith
    linarith
  have hcont_lo : ContinuousAt (invH S) lo := by
    unfold invH
    have hdiv : ContinuousAt (fun R : ℝ => S / R) lo :=
      continuousAt_const.div continuousAt_id hlo_pos.ne'
    exact (continuousAt_id.mul ((continuousAt_const.sub hdiv).pow 4)).sub continuousAt_const
  have hlo_neg : invH S lo < 0 := by
    unfold invH
    have he_ne : (e1I + cI : ℝ) ≠ 0 := by unfold e1I cI; norm_num
    have hdiv : S / lo = e1I + cI := by unfold lo; field_simp
    rw [hdiv, sub_self, zero_pow (by norm_num), mul_zero, zero_sub]
    have : 0 < (e2Eff + S + cI) ^ 4 := by positivity
    linarith
  have hev := hcont_lo.eventually (gt_mem_nhds hlo_neg)
  have hev_r : ∀ᶠ x in nhdsWithin lo (Ioi lo), x < hi ∧ invH S x < 0 :=
    eventually_nhdsWithin_of_eventually_nhds ((gt_mem_nhds hlo_lt_hi).and hev)
  have hgt_lo : ∀ᶠ x in nhdsWithin lo (Ioi lo), x ∈ Ioi lo := self_mem_nhdsWithin
  obtain ⟨lo', hlo_lt, hlo'_lt, hlo'_neg⟩ := (hgt_lo.and hev_r).exists
  have hcont_Icc : ContinuousOn (invH S) (Icc lo' hi) := by
    intro R hR
    unfold invH
    have hR_pos : 0 < R := lt_trans hlo_pos (lt_of_lt_of_le hlo_lt hR.1)
    have hdiv : ContinuousAt (fun t : ℝ => S / t) R :=
      continuousAt_const.div continuousAt_id hR_pos.ne'
    exact ((continuousAt_id.mul ((continuousAt_const.sub hdiv).pow 4)).sub continuousAt_const).continuousWithinAt
  obtain ⟨R, hR_mem, hR_eq⟩ := intermediate_value_Icc hlo'_lt.le hcont_Icc ⟨hlo'_neg.le, hhi_val.le⟩
  have hR_lb : lo < R := lt_of_lt_of_le hlo_lt hR_mem.1
  refine ⟨R, ⟨hR_lb, hR_eq⟩, ?_⟩
  intro R' ⟨hR'_lb, hR'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [invH_strictMono hS.le hR'_lb hlt]
  · linarith [invH_strictMono hS.le hR_lb hgt]

/-- Unique equilibrium gross interest rate `R(zG)` for `zG ∈ [0, 1]` with `zB = 1`. -/
def RofZ (zG : ℝ) : ℝ :=
  if h : 0 ≤ zG then
    (exists_unique_R_pos_S (by unfold totalSupply muG muB dUG dUB; linarith : 0 < totalSupply zG 1)).choose
  else 1

lemma RofZ_spec {zG : ℝ} (hzG : 0 ≤ zG) :
    totalSupply zG 1 / (e1I + cI) < RofZ zG ∧ invH (totalSupply zG 1) (RofZ zG) = 0 := by
  unfold RofZ
  rw [dif_pos hzG]
  exact (exists_unique_R_pos_S (by unfold totalSupply muG muB dUG dUB; linarith)).choose_spec.1

lemma RofZ_pos {zG : ℝ} (hzG : 0 ≤ zG) : 0 < RofZ zG := by
  have hS : 0 < totalSupply zG 1 := by unfold totalSupply muG muB dUG dUB; linarith
  have hlb := (RofZ_spec hzG).1
  exact lt_trans (div_pos hS (by unfold e1I cI; norm_num)) hlb

lemma RofZ_lt_iff {zG r : ℝ} (hzG : 0 ≤ zG) (hr : totalSupply zG 1 / (e1I + cI) < r) :
    RofZ zG < r ↔ 0 < invH (totalSupply zG 1) r := by
  have hspec := RofZ_spec hzG
  have hS : 0 ≤ totalSupply zG 1 := by unfold totalSupply muG muB dUG dUB; linarith
  constructor
  · intro hlt
    have := invH_strictMono hS hspec.1 hlt
    linarith [hspec.2]
  · intro hpos
    by_contra hge
    push_neg at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at hspec; linarith [hspec.2]
    · have := invH_strictMono hS hr hgt
      linarith [hspec.2]

lemma RofZ_gt_iff {zG r : ℝ} (hzG : 0 ≤ zG) (hr : totalSupply zG 1 / (e1I + cI) < r) :
    r < RofZ zG ↔ invH (totalSupply zG 1) r < 0 := by
  have hspec := RofZ_spec hzG
  have hS : 0 ≤ totalSupply zG 1 := by unfold totalSupply muG muB dUG dUB; linarith
  constructor
  · intro hlt
    have := invH_strictMono hS hr hlt
    linarith [hspec.2]
  · intro hneg
    by_contra hge
    push_neg at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hspec; linarith [hspec.2]
    · have := invH_strictMono hS hspec.1 hgt
      linarith [hspec.2]

/-- `invH S R` is strictly decreasing in `S` when `R > 0` and `e1I + cI - S / R ≥ 0`. -/
lemma invH_anti_S {S₁ S₂ R : ℝ} (hS1 : 0 ≤ S₁) (h12 : S₁ ≤ S₂) (hR : 0 < R)
    (hdom : S₂ / R ≤ e1I + cI) :
    invH S₂ R ≤ invH S₁ R := by
  unfold invH
  have h1 : S₁ / R ≤ S₂ / R := div_le_div_of_nonneg_right h12 hR.le
  have ha2_nn : 0 ≤ e1I + cI - S₂ / R := by linarith
  have ha_le : e1I + cI - S₂ / R ≤ e1I + cI - S₁ / R := by linarith
  have hp1 : (e1I + cI - S₂ / R) ^ 4 ≤ (e1I + cI - S₁ / R) ^ 4 := by gcongr
  have hb1_nn : 0 ≤ e2Eff + S₁ + cI := by unfold e2Eff cI; linarith
  have hp2 : (e2Eff + S₁ + cI) ^ 4 ≤ (e2Eff + S₂ + cI) ^ 4 := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hp1 hR.le
  linarith

lemma RofZ_bounds_on_Icc {zG : ℝ} (hz1 : 31 / 100 ≤ zG) (hz2 : zG ≤ 37 / 100) :
    31 < RofZ zG ∧ RofZ zG < 56 := by
  have hz_nn : 0 ≤ zG := by linarith
  have hS_lb : 63 / 100 ≤ totalSupply zG 1 := by rw [totalSupply_eq]; linarith
  have hS_ub : totalSupply zG 1 ≤ 75 / 100 := by rw [totalSupply_eq]; linarith
  have h31_dom : totalSupply zG 1 / (e1I + cI) < 31 := by
    rw [totalSupply_eq]; unfold e1I cI; apply (div_lt_iff₀ (by norm_num)).mpr; linarith
  have h56_dom : totalSupply zG 1 / (e1I + cI) < 56 := by
    rw [totalSupply_eq]; unfold e1I cI; apply (div_lt_iff₀ (by norm_num)).mpr; linarith
  constructor
  · rw [RofZ_gt_iff hz_nn h31_dom]
    have hanti := invH_anti_S (by norm_num : (0 : ℝ) ≤ 63 / 100) hS_lb (by norm_num : (0 : ℝ) < 31)
      (by rw [totalSupply_eq]; unfold e1I cI; apply (div_le_iff₀ (by norm_num)).mpr; linarith)
    have hval : invH (63 / 100) 31 < 0 := by unfold invH e1I cI e2Eff; norm_num
    linarith
  · rw [RofZ_lt_iff hz_nn h56_dom]
    have hanti := invH_anti_S (by linarith : 0 ≤ totalSupply zG 1) hS_ub (by norm_num : (0 : ℝ) < 56)
      (by unfold e1I cI; norm_num)
    have hval : 0 < invH (75 / 100) 56 := by unfold invH e1I cI e2Eff; norm_num
    linarith

/-- Continuity of `RofZ` on `[31/100, 37/100]` (via monotonicity of `invH` + sandwich). -/
lemma RofZ_continuousOn_Icc : ContinuousOn RofZ (Icc (31 / 100) (37 / 100)) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  have hz_nn : 0 ≤ z := by linarith [hz.1]
  have hR_b := RofZ_bounds_on_Icc hz.1 hz.2
  set lo := max (30 : ℝ) (RofZ z - ε / 2)
  set hi := min (57 : ℝ) (RofZ z + ε / 2)
  have hlo_lt : lo < RofZ z := max_lt (by linarith) (by linarith)
  have hlt_hi : RofZ z < hi := lt_min (by linarith) (by linarith)
  have hlo_dom : totalSupply z 1 / (e1I + cI) < lo := by
    rw [totalSupply_eq]; unfold e1I cI
    have : (2 * z + 1 / 100) / (3 / 10 + 1 / 100) < 30 := by
      apply (div_lt_iff₀ (by norm_num)).mpr; linarith [hz.2]
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hhi_dom : totalSupply z 1 / (e1I + cI) < hi := lt_trans hlo_dom (lt_trans hlo_lt hlt_hi)
  have hneg : invH (totalSupply z 1) lo < 0 := (RofZ_gt_iff hz_nn hlo_dom).mp hlo_lt
  have hpos : 0 < invH (totalSupply z 1) hi := (RofZ_lt_iff hz_nn hhi_dom).mp hlt_hi
  have hc_lo : ContinuousAt (fun w : ℝ => invH (totalSupply w 1) lo) z := by
    have hlo_ne : lo ≠ 0 := by
      have : (0 : ℝ) < 30 := by norm_num
      linarith [le_max_left (30 : ℝ) (RofZ z - ε / 2)]
    rw [show (fun w : ℝ => invH (totalSupply w 1) lo) =
        fun w : ℝ => lo * (e1I + cI - (2 * w + 1 / 100) / lo) ^ 4 - (e2Eff + (2 * w + 1 / 100) + cI) ^ 4
      by ext w; unfold invH; rw [totalSupply_eq]]
    exact (continuousAt_const.mul ((continuousAt_const.sub
      (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div_const lo)).pow 4)).sub
      (((continuousAt_const.add ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).add
        continuousAt_const).pow 4)
  have hc_hi : ContinuousAt (fun w : ℝ => invH (totalSupply w 1) hi) z := by
    rw [show (fun w : ℝ => invH (totalSupply w 1) hi) =
        fun w : ℝ => hi * (e1I + cI - (2 * w + 1 / 100) / hi) ^ 4 - (e2Eff + (2 * w + 1 / 100) + cI) ^ 4
      by ext w; unfold invH; rw [totalSupply_eq]]
    exact (continuousAt_const.mul ((continuousAt_const.sub
      (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div_const hi)).pow 4)).sub
      (((continuousAt_const.add ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).add
        continuousAt_const).pow 4)
  have hev := (hc_lo.eventually (gt_mem_nhds hneg)).and (hc_hi.eventually (lt_mem_nhds hpos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun w hw hdist => ?_⟩
  have ⟨hw_neg, hw_pos⟩ := hδ hdist
  have hw_nn : 0 ≤ w := by linarith [hw.1]
  have hw_lo_dom : totalSupply w 1 / (e1I + cI) < lo := by
    rw [totalSupply_eq]; unfold e1I cI
    have : (2 * w + 1 / 100) / (3 / 10 + 1 / 100) < 30 := by
      apply (div_lt_iff₀ (by norm_num)).mpr; linarith [hw.2]
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hw_hi_dom : totalSupply w 1 / (e1I + cI) < hi := lt_trans hw_lo_dom (lt_trans hlo_lt hlt_hi)
  have h1 : lo < RofZ w := (RofZ_gt_iff hw_nn hw_lo_dom).mpr hw_neg
  have h2 : RofZ w < hi := (RofZ_lt_iff hw_nn hw_hi_dom).mpr hw_pos
  rw [Real.dist_eq, abs_lt]
  have hlo_ge : RofZ z - ε / 2 ≤ lo := le_max_right _ _
  have hhi_le : hi ≤ RofZ z + ε / 2 := min_le_right _ _
  constructor <;> linarith

/-! ### 7. Bad-type indifference function and two roots via IVT -/

/-- `diffBAt z R = U_C^B(z * dG / R, eC + (1 - z) * dB) - U_C^B(dB / R, eC)`. -/
def diffBAt (z R : ℝ) : ℝ :=
  (uC (z * dUG / R) + uC (eC + (1 - z) * dUB)) - (uC (dUB / R) + uC eC)

/-- `diffB z = diffBAt z (RofZ z)`. -/
def diffB (z : ℝ) : ℝ := diffBAt z (RofZ z)

/-- For `z ∈ [31/100, 37/100]` and `R ∈ [31, 56]`, `diffBAt z R` is strictly decreasing in `R`. -/
lemma diffBAt_anti_R {z R₁ R₂ : ℝ} (hz1 : 31 / 100 ≤ z) (hz2 : z ≤ 37 / 100)
    (h1 : 31 ≤ R₁) (h12 : R₁ < R₂) (h2 : R₂ ≤ 56) :
    diffBAt z R₂ < diffBAt z R₁ := by
  have hanti : StrictAntiOn (diffBAt z) (Icc 31 56) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 31 56) ?_ ?_
    · intro R hR
      have hRp : 0 < R := by linarith [hR.1]
      unfold diffBAt uC dUG dUB alpha cB eC
      have hd : z * 2 / R + 1 / 500 ≠ 0 := by positivity
      have hb : 1 / R + 1 / 500 ≠ 0 := by positivity
      exact (((continuousAt_const.mul (continuousAt_const.div continuousAt_id hRp.ne')).sub
        (continuousAt_const.div ((continuousAt_const.div continuousAt_id hRp.ne').add continuousAt_const) hd)).add
        continuousAt_const).sub
        (((continuousAt_const.mul (continuousAt_const.div continuousAt_id hRp.ne')).sub
        (continuousAt_const.div ((continuousAt_const.div continuousAt_id hRp.ne').add continuousAt_const) hb)).add
        continuousAt_const) |>.continuousWithinAt
    · intro R hR
      have hR_lo : 31 < R := (interior_Icc (a := (31 : ℝ)) (b := 56) ▸ hR).1
      have hR_hi : R < 56 := (interior_Icc (a := (31 : ℝ)) (b := 56) ▸ hR).2
      have hRp : 0 < R := by linarith
      have hd_pos : 0 < z * 2 / R + 1 / 500 := by positivity
      have hb_pos : 0 < 1 / R + 1 / 500 := by positivity
      have hderiv : HasDerivAt (diffBAt z)
          (-(1 / R ^ 2) * (2 * z / (z * 2 / R + 1 / 500) ^ 2 -
            1 / (1 / R + 1 / 500) ^ 2 - 24 * (1 - 2 * z))) R := by
        unfold diffBAt uC dUG dUB alpha cB eC
        have h_inv : HasDerivAt (fun x : ℝ => x⁻¹) (-(R ^ 2)⁻¹) R := hasDerivAt_inv hRp.ne'
        have hd_arg : HasDerivAt (fun x : ℝ => z * 2 / x + 1 / 500) (-(z * 2 / R ^ 2)) R := by
          have := (h_inv.const_mul (z * 2)).add_const (1 / 500 : ℝ)
          convert this using 1
          · ext x; simp [div_eq_mul_inv]
          · field_simp
        have hb_arg : HasDerivAt (fun x : ℝ => 1 / x + 1 / 500) (-(1 / R ^ 2)) R := by
          have := h_inv.add_const (1 / 500 : ℝ)
          convert this using 1
          · ext x; simp [one_div]
          · field_simp
        have hG_lin : HasDerivAt (fun x : ℝ => 24 * (z * 2 / x)) (-(24 * (z * 2 / R ^ 2))) R := by
          have := (h_inv.const_mul (z * 2)).const_mul (24 : ℝ)
          convert this using 1
          · ext x; simp [div_eq_mul_inv]
          · field_simp
        have hB_lin : HasDerivAt (fun x : ℝ => 24 * (1 / x)) (-(24 * (1 / R ^ 2))) R := by
          have := h_inv.const_mul (24 : ℝ)
          convert this using 1
          · ext x; simp [one_div]
          · field_simp
        have hG_rec : HasDerivAt (fun x : ℝ => (z * 2 / x + 1 / 500)⁻¹)
            (-(-(z * 2 / R ^ 2)) / (z * 2 / R + 1 / 500) ^ 2) R := hd_arg.inv hd_pos.ne'
        have hB_rec : HasDerivAt (fun x : ℝ => (1 / x + 1 / 500)⁻¹)
            (-(-(1 / R ^ 2)) / (1 / R + 1 / 500) ^ 2) R := hb_arg.inv hb_pos.ne'
        have hall := ((hG_lin.sub hG_rec).add_const (24 * (1 + (1 - z) * 1) - 1 / (1 + (1 - z) * 1 + 1 / 500))).sub
          ((hB_lin.sub hB_rec).add_const (24 * 1 - 1 / (1 + 1 / 500)))
        have hfun : (fun x : ℝ => 24 * (z * 2 / x) - 1 / (z * 2 / x + 1 / 500) +
            (24 * (1 + (1 - z) * 1) - 1 / (1 + (1 - z) * 1 + 1 / 500)) -
            (24 * (1 / x) - 1 / (1 / x + 1 / 500) + (24 * 1 - 1 / (1 + 1 / 500)))) =
          fun x : ℝ => ((24 * (z * 2 / x) - (z * 2 / x + 1 / 500)⁻¹) +
              (24 * (1 + (1 - z) * 1) - 1 / (1 + (1 - z) * 1 + 1 / 500))) -
            ((24 * (1 / x) - (1 / x + 1 / 500)⁻¹) + (24 * 1 - 1 / (1 + 1 / 500))) := by
          ext x; simp only [one_div]
        rw [hfun]
        have hval : -(1 / R ^ 2) * (2 * z / (z * 2 / R + 1 / 500) ^ 2 -
            1 / (1 / R + 1 / 500) ^ 2 - 24 * (1 - 2 * z)) =
          (-(24 * (z * 2 / R ^ 2)) - -(-(z * 2 / R ^ 2)) / (z * 2 / R + 1 / 500) ^ 2) -
          (-(24 * (1 / R ^ 2)) - -(-(1 / R ^ 2)) / (1 / R + 1 / 500) ^ 2) := by
          field_simp; ring
        rw [hval]
        exact hall
      rw [hderiv.deriv]
      apply mul_neg_of_neg_of_pos (by linarith [div_pos (one_pos : (0 : ℝ) < 1) (sq_pos_of_pos hRp)])
      set t := 1 / R
      have ht_lo : 1 / 56 < t := one_div_lt_one_div_of_lt hRp hR_hi
      have ht_hi : t < 1 / 31 := one_div_lt_one_div_of_lt (by norm_num) hR_lo
      have ht_pos : 0 < t := by linarith
      have hnum : 2 * z * (t + 1 / 500) ^ 2 - (2 * z * t + 1 / 500) ^ 2 ≥ 4 / 100000 := by
        have h1 : 2 * z * (1 - 2 * z) * t ^ 2 ≥ (62 / 100) * (26 / 100) * (1 / 56) ^ 2 := by
          have ha : (62 / 100 : ℝ) * (26 / 100) ≤ 2 * z * (1 - 2 * z) := by nlinarith
          have hb : (1 / 56 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
          exact mul_le_mul ha hb (by norm_num) (by nlinarith)
        have h3 : (2 * z - 1) * (1 / 500 : ℝ) ^ 2 ≥ -(38 / 100) * (1 / 500) ^ 2 := by nlinarith
        have hid : 2 * z * (t + 1 / 500) ^ 2 - (2 * z * t + 1 / 500) ^ 2 =
            2 * z * (1 - 2 * z) * t ^ 2 + (2 * z - 1) * (1 / 500) ^ 2 := by ring
        rw [hid]; norm_num at h1 h3 ⊢; linarith
      have hden_ub : (2 * z * t + 1 / 500) ^ 2 * (t + 1 / 500) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        have ha : 2 * z * t + 1 / 500 ≤ 74 / 100 / 31 + 1 / 500 := by
          have : 2 * z * t ≤ (74 / 100) * (1 / 31) := mul_le_mul (by linarith) ht_hi.le ht_pos.le (by norm_num)
          linarith
        have hb : t + 1 / 500 ≤ 1 / 31 + 1 / 500 := by linarith
        have hp1 : 0 ≤ 2 * z * t + 1 / 500 := by positivity
        have hp2 : 0 ≤ t + 1 / 500 := by positivity
        have hsq1 : (2 * z * t + 1 / 500) ^ 2 ≤ (74 / 100 / 31 + 1 / 500 : ℝ) ^ 2 := by nlinarith
        have hsq2 : (t + 1 / 500) ^ 2 ≤ (1 / 31 + 1 / 500 : ℝ) ^ 2 := by nlinarith
        have hprod := mul_le_mul hsq1 hsq2 (sq_nonneg _) (by norm_num)
        have hnum_bd : (74 / 100 / 31 + 1 / 500 : ℝ) ^ 2 * (1 / 31 + 1 / 500 : ℝ) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          norm_num
        linarith
      have hden_pos : 0 < (2 * z * t + 1 / 500) ^ 2 * (t + 1 / 500) ^ 2 := by positivity
      have hdiff_eq : 2 * z / (z * 2 / R + 1 / 500) ^ 2 - 1 / (1 / R + 1 / 500) ^ 2 =
          (2 * z * (t + 1 / 500) ^ 2 - (2 * z * t + 1 / 500) ^ 2) /
            ((2 * z * t + 1 / 500) ^ 2 * (t + 1 / 500) ^ 2) := by
        have : z * 2 / R = 2 * z * t := by unfold t; ring
        have : 1 / R = t := rfl
        rw [‹z * 2 / R = 2 * z * t›, ‹1 / R = t›]
        field_simp
      rw [hdiff_eq]
      have hlb : 40 ≤ (2 * z * (t + 1 / 500) ^ 2 - (2 * z * t + 1 / 500) ^ 2) /
          ((2 * z * t + 1 / 500) ^ 2 * (t + 1 / 500) ^ 2) := by
        apply (le_div_iff₀ hden_pos).mpr; norm_num at hden_ub; linarith
      linarith
  exact hanti ⟨h1, by linarith⟩ ⟨by linarith, h2⟩ h12

lemma diffB_31_pos : 0 < diffB (31 / 100) := by
  have hb := RofZ_bounds_on_Icc (le_refl (31 / 100 : ℝ)) (by norm_num)
  have hR_lt : RofZ (31 / 100) < 3193 / 100 := by
    rw [RofZ_lt_iff (by norm_num) (by rw [totalSupply_eq]; unfold e1I cI; norm_num)]
    unfold invH totalSupply muG muB dUG dUB e1I cI e2Eff
    norm_num
  have hmono := diffBAt_anti_R (le_refl (31 / 100 : ℝ)) (by norm_num) hb.1.le hR_lt (by norm_num)
  have hval : 0 < diffBAt (31 / 100) (3193 / 100) := by
    unfold diffBAt uC dUG dUB alpha cB eC; norm_num
  unfold diffB; linarith

lemma diffB_32_neg : diffB (32 / 100) < 0 := by
  have hb := RofZ_bounds_on_Icc (by norm_num : (31 / 100 : ℝ) ≤ 32 / 100) (by norm_num)
  have hR_gt : 35 < RofZ (32 / 100) := by
    rw [RofZ_gt_iff (by norm_num) (by rw [totalSupply_eq]; unfold e1I cI; norm_num)]
    unfold invH totalSupply muG muB dUG dUB e1I cI e2Eff
    norm_num
  have hmono := diffBAt_anti_R (by norm_num : (31 / 100 : ℝ) ≤ 32 / 100) (by norm_num)
    (by norm_num : (31 : ℝ) ≤ 35) hR_gt hb.2.le
  have hval : diffBAt (32 / 100) 35 < 0 := by
    unfold diffBAt uC dUG dUB alpha cB eC; norm_num
  unfold diffB; linarith

lemma diffB_36_neg : diffB (36 / 100) < 0 := by
  have hb := RofZ_bounds_on_Icc (by norm_num : (31 / 100 : ℝ) ≤ 36 / 100) (by norm_num)
  have hR_gt : 254 / 5 < RofZ (36 / 100) := by
    rw [RofZ_gt_iff (by norm_num) (by rw [totalSupply_eq]; unfold e1I cI; norm_num)]
    unfold invH totalSupply muG muB dUG dUB e1I cI e2Eff
    norm_num
  have hmono := diffBAt_anti_R (by norm_num : (31 / 100 : ℝ) ≤ 36 / 100) (by norm_num)
    (by norm_num : (31 : ℝ) ≤ 254 / 5) hR_gt hb.2.le
  have hval : diffBAt (36 / 100) (254 / 5) < 0 := by
    unfold diffBAt uC dUG dUB alpha cB eC; norm_num
  unfold diffB; linarith

lemma diffB_34_neg : diffB (34 / 100) < 0 := by
  have hb := RofZ_bounds_on_Icc (by norm_num : (31 / 100 : ℝ) ≤ 34 / 100) (by norm_num)
  have hR_gt : 42 < RofZ (34 / 100) := by
    rw [RofZ_gt_iff (by norm_num) (by rw [totalSupply_eq]; unfold e1I cI; norm_num)]
    unfold invH totalSupply muG muB dUG dUB e1I cI e2Eff
    norm_num
  have hmono := diffBAt_anti_R (by norm_num : (31 / 100 : ℝ) ≤ 34 / 100) (by norm_num)
    (by norm_num : (31 : ℝ) ≤ 42) hR_gt hb.2.le
  have hval : diffBAt (34 / 100) 42 < 0 := by
    unfold diffBAt uC dUG dUB alpha cB eC; norm_num
  unfold diffB; linarith

lemma diffB_37_pos : 0 < diffB (37 / 100) := by
  have hb := RofZ_bounds_on_Icc (by norm_num : (31 / 100 : ℝ) ≤ 37 / 100) (le_refl (37 / 100 : ℝ))
  have hR_lt : RofZ (37 / 100) < 56 := hb.2
  have hmono := diffBAt_anti_R (by norm_num : (31 / 100 : ℝ) ≤ 37 / 100) (le_refl (37 / 100 : ℝ))
    hb.1.le hR_lt (le_refl 56)
  have hval : 0 < diffBAt (37 / 100) 56 := by
    unfold diffBAt uC dUG dUB alpha cB eC; norm_num
  unfold diffB; linarith

lemma diffB_continuousOn_Icc : ContinuousOn diffB (Icc (31 / 100) (37 / 100)) := by
  have hR : ContinuousOn RofZ (Icc (31 / 100) (37 / 100)) := RofZ_continuousOn_Icc
  intro z hz
  have hRp : 0 < RofZ z := RofZ_pos (by linarith [hz.1])
  have hRz := hR z hz
  have hx1G : ContinuousWithinAt (fun w => w * dUG / RofZ w) (Icc (31 / 100) (37 / 100)) z :=
    (continuousWithinAt_id.mul continuousWithinAt_const).div hRz hRp.ne'
  have hx2B : ContinuousWithinAt (fun w => eC + (1 - w) * dUB) (Icc (31 / 100) (37 / 100)) z :=
    continuousWithinAt_const.add ((continuousWithinAt_const.sub continuousWithinAt_id).mul continuousWithinAt_const)
  have hx1B : ContinuousWithinAt (fun w => dUB / RofZ w) (Icc (31 / 100) (37 / 100)) z :=
    continuousWithinAt_const.div hRz hRp.ne'
  have hG1 : ContinuousWithinAt (fun w => uC (w * dUG / RofZ w)) (Icc (31 / 100) (37 / 100)) z := by
    have hne : z * dUG / RofZ z + cB ≠ 0 := by
      have : 0 ≤ z * dUG / RofZ z := div_nonneg (mul_nonneg (by linarith [hz.1]) (by unfold dUG; norm_num)) hRp.le
      linarith [cB_pos]
    unfold uC
    exact (continuousWithinAt_const.mul hx1G).sub (continuousWithinAt_const.div (hx1G.add continuousWithinAt_const) hne)
  have hB2 : ContinuousWithinAt (fun w => uC (eC + (1 - w) * dUB)) (Icc (31 / 100) (37 / 100)) z := by
    have hne : eC + (1 - z) * dUB + cB ≠ 0 := by unfold eC dUB cB; linarith [hz.2]
    unfold uC
    exact (continuousWithinAt_const.mul hx2B).sub (continuousWithinAt_const.div (hx2B.add continuousWithinAt_const) hne)
  have hB1 : ContinuousWithinAt (fun w => uC (dUB / RofZ w)) (Icc (31 / 100) (37 / 100)) z := by
    have hne : dUB / RofZ z + cB ≠ 0 := by
      have : 0 ≤ dUB / RofZ z := div_nonneg (by unfold dUB; norm_num) hRp.le
      linarith [cB_pos]
    unfold uC
    exact (continuousWithinAt_const.mul hx1B).sub (continuousWithinAt_const.div (hx1B.add continuousWithinAt_const) hne)
  exact (hG1.add hB2).sub (hB1.add continuousWithinAt_const)

/-! ### 8. Construction of the literal footnote 31 (N2) schedule and both equilibria -/

/-- For any target utility `T` and terminal consumption `x2 ≥ 0` with `uC 0 + uC x2 < T`,
    there exists a unique `x1 > 0` such that `uC x1 + uC x2 = T`. -/
lemma exists_unique_x1_of_uC {x2 T : ℝ} (hx2 : 0 ≤ x2) (hlow : uC 0 + uC x2 < T) :
    ∃! x1 : ℝ, 0 < x1 ∧ uC x1 + uC x2 = T := by
  set hi := (T - uC x2 + 1 / cB) / alpha + 1
  have hhi_pos : 0 < hi := by
    have h1 : uC 0 = -1 / cB := by unfold uC; rw [mul_zero, zero_add, zero_sub, neg_div]
    have h2 : 0 < T - uC x2 + 1 / cB := by rw [h1, neg_div] at hlow; linarith
    have h3 : 0 < alpha := by unfold alpha; norm_num
    unfold hi; positivity
  have hhi_val : T < uC hi + uC x2 := by
    have h1 : 0 < hi + cB := by linarith [cB_pos]
    have h2 : 1 / (hi + cB) < 1 / cB := one_div_lt_one_div_of_lt cB_pos (by linarith)
    have h3 : alpha * hi = T - uC x2 + 1 / cB + alpha := by
      have ha : alpha ≠ 0 := by unfold alpha; norm_num
      change alpha * ((T - uC x2 + 1 / cB) / alpha + 1) = T - uC x2 + 1 / cB + alpha
      field_simp
    have h4 : 0 < alpha := by unfold alpha; norm_num
    change T < (alpha * hi - 1 / (hi + cB)) + uC x2
    linarith
  have hcont : ContinuousOn (fun x => uC x + uC x2) (Icc 0 hi) :=
    (uC_continuousOn.mono fun x (hx : x ∈ Icc 0 hi) => mem_Ici.mpr hx.1).add continuousOn_const
  obtain ⟨x1, hx1_mem, hx1_eq⟩ := intermediate_value_Icc hhi_pos.le hcont ⟨hlow.le, hhi_val.le⟩
  have hx1_pos : 0 < x1 := by
    rcases eq_or_lt_of_le hx1_mem.1 with heq | hlt
    · rw [← heq] at hx1_eq; linarith
    · exact hlt
  refine ⟨x1, ⟨hx1_pos, hx1_eq⟩, ?_⟩
  intro x1' ⟨hx1'_pos, hx1'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [uC_strictMonoOn (mem_Ici.mpr hx1'_pos.le) (mem_Ici.mpr hx1_pos.le) hlt]
  · linarith [uC_strictMonoOn (mem_Ici.mpr hx1_pos.le) (mem_Ici.mpr hx1'_pos.le) hgt]

/-- Global single-crossing lemma for `u_C` with `dG = 2`, `dB = 1`, `eC = 1`:
    for any `0 ≤ z₁ < z₂ ≤ 1`,
    `uC (eC + (1 - z₁) * dUB) - uC (eC + (1 - z₂) * dUB) < uC (eC + (1 - z₁) * dUG) - uC (eC + (1 - z₂) * dUG)`. -/
lemma single_crossing_uC {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h12 : z₁ < z₂) (hz₂ : z₂ ≤ 1) :
    uC (eC + (1 - z₁) * dUB) - uC (eC + (1 - z₂) * dUB) <
    uC (eC + (1 - z₁) * dUG) - uC (eC + (1 - z₂) * dUG) := by
  unfold uC eC dUB dUG alpha cB
  have ha1 : 0 < 1 + (1 - z₁) * 1 + 1 / 500 := by linarith
  have ha2 : 0 < 1 + (1 - z₂) * 1 + 1 / 500 := by linarith
  have hb1 : 0 < 1 + (1 - z₁) * 2 + 1 / 500 := by linarith
  have hb2 : 0 < 1 + (1 - z₂) * 2 + 1 / 500 := by linarith
  have h1 : 1 / ((1 + (1 - z₁) * 1 + 1 / 500) * (1 + (1 - z₂) * 1 + 1 / 500)) ≤ 1 := by
    apply (div_le_one (mul_pos ha1 ha2)).mpr
    nlinarith
  have h2 : 0 < 2 / ((1 + (1 - z₁) * 2 + 1 / 500) * (1 + (1 - z₂) * 2 + 1 / 500)) := by positivity
  have hsub_a : 1 / (1 + (1 - z₂) * 1 + 1 / 500) - 1 / (1 + (1 - z₁) * 1 + 1 / 500) =
      (z₂ - z₁) / ((1 + (1 - z₁) * 1 + 1 / 500) * (1 + (1 - z₂) * 1 + 1 / 500)) := by
    rw [div_sub_div _ _ ha2.ne' ha1.ne']; ring
  have hsub_b : 1 / (1 + (1 - z₂) * 2 + 1 / 500) - 1 / (1 + (1 - z₁) * 2 + 1 / 500) =
      2 * (z₂ - z₁) / ((1 + (1 - z₁) * 2 + 1 / 500) * (1 + (1 - z₂) * 2 + 1 / 500)) := by
    rw [div_sub_div _ _ hb2.ne' hb1.ne']; ring
  have hrew :
      ((24 * (1 + (1 - z₁) * 2) - 1 / (1 + (1 - z₁) * 2 + 1 / 500)) -
       (24 * (1 + (1 - z₂) * 2) - 1 / (1 + (1 - z₂) * 2 + 1 / 500))) -
      ((24 * (1 + (1 - z₁) * 1) - 1 / (1 + (1 - z₁) * 1 + 1 / 500)) -
       (24 * (1 + (1 - z₂) * 1) - 1 / (1 + (1 - z₂) * 1 + 1 / 500))) =
      (z₂ - z₁) * (24 + 2 / ((1 + (1 - z₁) * 2 + 1 / 500) * (1 + (1 - z₂) * 2 + 1 / 500)) -
        1 / ((1 + (1 - z₁) * 1 + 1 / 500) * (1 + (1 - z₂) * 1 + 1 / 500))) := by
    linear_combination hsub_b - hsub_a
  have hpos : 0 < (z₂ - z₁) * (24 + 2 / ((1 + (1 - z₁) * 2 + 1 / 500) * (1 + (1 - z₂) * 2 + 1 / 500)) -
        1 / ((1 + (1 - z₁) * 1 + 1 / 500) * (1 + (1 - z₂) * 1 + 1 / 500))) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Build a full `SeparatingEqN2` from any root `zG ∈ [31/100, 37/100]` of `diffB`. -/
lemma build_separating_eq {zG : ℝ} (hz1 : 31 / 100 ≤ zG) (hz2 : zG ≤ 37 / 100)
    (hroot : diffB zG = 0) :
    ∃ E : SeparatingEqN2, E.zG = zG ∧ E.zB = 1 ∧
      E.zEq.pG = 2 / RofZ zG ∧ E.zEq.pB = 1 / RofZ zG ∧ E.zEq.r = RofZ zG - 1 ∧
      E.zEq.inv.x1 = e1I - totalSupply zG 1 / RofZ zG ∧
      E.zEq.inv.xU = e2Eff + totalSupply zG 1 ∧
      E.xG.x1 = 2 / RofZ zG * zG ∧
      E.xG.xU = eC + (1 - zG) * dUG ∧
      E.xB.x1 = 1 / RofZ zG := by
  have hzG_nn : 0 ≤ zG := by linarith
  have hzG_lt1 : zG < 1 := by linarith
  set R := RofZ zG
  have hRb := RofZ_bounds_on_Icc hz1 hz2
  have hR_pos : 0 < R := by linarith
  set S := totalSupply zG 1
  have hS_eq : S = 2 * zG + 1 / 100 := totalSupply_eq zG
  have hS_pos : 0 < S := by linarith
  set pG := 2 / R
  set pB := 1 / R
  set r := R - 1
  have hpG_pos : 0 < pG := by positivity
  have hpB_pos : 0 < pB := by positivity
  have hr_nn : 0 ≤ r := by linarith
  set x1I := e1I - S / R
  set x2I := e2Eff + S
  have hx1I_pos : 0 < x1I := by
    unfold x1I e1I
    have : S / R < 3 / 10 := by
      have : S / R ≤ (75 / 100) / 31 :=
        div_le_div₀ (by norm_num) (by linarith) (by norm_num) hRb.1.le
      linarith
    linarith
  have hx2I_pos : 0 < x2I := by unfold x2I e2Eff; linarith
  have hinv_spec := (RofZ_spec hzG_nn).2
  have hfoc : duI x1I = R * duI x2I := by
    unfold invH at hinv_spec
    unfold duI
    have ha : 0 < x1I + cI := by linarith [cI_pos]
    have hb : 0 < x2I + cI := by linarith [cI_pos]
    have heq : R * (x1I + cI) ^ 4 = (x2I + cI) ^ 4 := by
      have : e1I + cI - S / R = x1I + cI := by unfold x1I; ring
      rw [this] at hinv_spec
      unfold x2I; linarith
    field_simp
    linarith
  -- Build the z-collateral equilibrium
  let invC : InvestorChoice :=
    { x1 := x1I, xU := x2I, xD := x2I, yG := y0G + muG * zG, yB := y0B + muB * 1, phi := 0 }
  let hzEq : ZCollateralEq zG 1 := by
    refine
      { pG := pG, pB := pB, r := r, inv := invC
        hpG := hpG_pos.le, hpB := hpB_pos.le, hr := hr_nn
        h_inv_mem := ?_, h_inv_opt := ?_,
        h_clear_yG := by simp [invC],
        h_clear_yB := by simp [invC],
        h_clear_phi := by simp [invC],
        h_clear_x1 := ?_,
        h_clear_xU := ?_,
        h_clear_xD := ?_ }
    · refine ⟨hx1I_pos.le, hx2I_pos.le, hx2I_pos.le,
        by simp only [invC, y0G, muG]; linarith, by simp only [invC, y0B, muB]; norm_num, ?_, ?_, ?_, ?_⟩
      · simp only [invC, x1I, pG, pB, hS_eq, muG, muB, add_sub_cancel_left]
        rw [show (e1I - (2 * zG + 1 / 100) / R - e1I) + 2 / R * (1 * zG) + 1 / R * (1 / 100 * 1) = 0 by ring]
        rw [zero_div]
      · simp only [invC, x2I, hS_eq, e2Eff, e2Raw, y0G, y0B, muG, muB, dUG, dUB]; linarith
      · simp only [invC, x2I, hS_eq, e2Eff, e2Raw, y0G, y0B, muG, muB, dDG, dDB]; linarith
      · simp only [invC, dUG, dDG, dUB, dDB, min_self, y0G, y0B, muG, muB]; linarith
    · -- Investor global optimality over the ENTIRE budget set via exact tangent-line concavity!
      intro c hc
      have hbud : R * c.x1 + (c.xU + c.xD) / 2 ≤ R * x1I + x2I := by
        have h1 := hc.2.2.2.2.2.1
        have h2 := hc.2.2.2.2.2.2.1
        have h3 := hc.2.2.2.2.2.2.2.1
        have hR1 : 1 + r = R := by unfold r; ring
        rw [hR1] at h1
        have h1' : R * c.x1 + (2 * c.yG + c.yB) ≤ R * e1I + (2 * y0G + y0B) + c.phi := by
          have hm := mul_le_mul_of_nonneg_left h1 hR_pos.le
          have hpG' : R * pG = 2 := by unfold pG; field_simp
          have hpB' : R * pB = 1 := by unfold pB; field_simp
          have hph' : R * (c.phi / R) = c.phi := by field_simp
          have hsub : R * c.x1 + (2 * c.yG + c.yB) - (R * e1I + (2 * y0G + y0B)) ≤ c.phi :=
            calc R * c.x1 + (2 * c.yG + c.yB) - (R * e1I + (2 * y0G + y0B))
                = R * c.x1 + (R * pG * c.yG + R * pB * c.yB) - (R * e1I + (R * pG * y0G + R * pB * y0B)) := by
                    rw [hpG', hpB']; ring
              _ = R * ((c.x1 - e1I) + pG * (c.yG - y0G) + pB * (c.yB - y0B)) := by ring
              _ ≤ R * (c.phi / R) := hm
              _ = c.phi := hph'
          linarith
        have h2' : c.xU ≤ e2Raw - c.phi + 2 * c.yG + c.yB := by
          change c.xU - e2Raw ≤ -c.phi + c.yG * 2 + c.yB * 1 at h2; linarith
        have h3' : c.xD ≤ e2Raw - c.phi + 2 * c.yG + c.yB := by
          change c.xD - e2Raw ≤ -c.phi + c.yG * 2 + c.yB * 1 at h3; linarith
        have hx1_id : R * x1I + x2I = R * e1I + e2Raw + (2 * y0G + y0B) := by
          unfold x1I x2I e2Eff e2Raw y0G y0B
          have : R * (S / R) = S := by field_simp
          linarith
        linarith
      have t1 := uI_le_tangent hx1I_pos.le hc.1
      have tU := uI_le_tangent hx2I_pos.le hc.2.1
      have tD := uI_le_tangent hx2I_pos.le hc.2.2.1
      have hdu2_pos : 0 < duI x2I := duI_pos hx2I_pos.le
      unfold UI; simp only [invC]
      have hlin := mul_le_mul_of_nonneg_left hbud hdu2_pos.le
      rw [hfoc] at t1
      linarith
    · simp only [invC, x1I, pG, pB, hS_eq, muG, muB]; field_simp; ring
    · simp only [invC, x2I, hS_eq, e2Eff, e2Raw, y0G, y0B, muG, muB, dUG, dUB]; ring
    · simp only [invC, x2I, hS_eq, e2Eff, e2Raw, y0G, y0B, muG, muB, dDG, dDB]; ring
  -- Country equilibrium choices
  set x1G := pG * zG
  set x2G := eC + (1 - zG) * dUG
  set x1B := pB * 1
  set x2B := eC + (1 - 1) * dUB
  have hx1G_pos : 0 < x1G := mul_pos hpG_pos (by linarith)
  have hx2G_pos : 0 < x2G := by unfold x2G eC dUG; linarith
  have hx1B_pos : 0 < x1B := by unfold x1B; linarith
  have hx2B_pos : 0 < x2B := by unfold x2B eC dUB; norm_num
  set TG := uC x1G + uC x2G
  set TB := uC x1B + uC x2B
  -- Verify strict beating of autarky (so NO upper cap is needed for literal fn. 31!)
  have hTG_gt_z : ∀ z : ℝ, 0 ≤ z → z < zG → uC 0 + uC (eC + (1 - z) * dUG) < TG := by
    intro z hz hlt
    have hdiff_u : uC (eC + (1 - z) * dUG) - uC x2G ≤ alpha * (zG - z) * dUG + (zG - z) * dUG := by
      unfold uC x2G eC dUG alpha cB
      have h1 : 0 < 1 + (1 - z) * 2 + 1 / 500 := by linarith
      have h2 : 0 < 1 + (1 - zG) * 2 + 1 / 500 := by linarith
      have h3 : 1 / ((1 + (1 - z) * 2 + 1 / 500) * (1 + (1 - zG) * 2 + 1 / 500)) ≤ 1 := by
        apply (div_le_one (mul_pos h1 h2)).mpr; nlinarith
      have hsub : 1 / (1 + (1 - zG) * 2 + 1 / 500) - 1 / (1 + (1 - z) * 2 + 1 / 500) =
          2 * (zG - z) / ((1 + (1 - z) * 2 + 1 / 500) * (1 + (1 - zG) * 2 + 1 / 500)) := by
        rw [div_sub_div _ _ h2.ne' h1.ne']; ring
      have hrew : (24 * (1 + (1 - z) * 2) - 1 / (1 + (1 - z) * 2 + 1 / 500)) -
          (24 * (1 + (1 - zG) * 2) - 1 / (1 + (1 - zG) * 2 + 1 / 500)) =
          24 * (zG - z) * 2 + 2 * (zG - z) * (1 / ((1 + (1 - z) * 2 + 1 / 500) * (1 + (1 - zG) * 2 + 1 / 500))) := by
        linear_combination hsub
      have hmul := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * (zG - z))
      rw [hrew]; linarith
    have hgain : uC x1G - uC 0 ≥ 400 := by
      unfold uC x1G pG alpha cB
      have hlo_x : (62 / 100 : ℝ) / 56 ≤ 2 / R * zG := by
        have hz_nn' : (0 : ℝ) ≤ zG := by linarith
        have : (62 / 100 : ℝ) ≤ 2 * zG := by linarith
        calc (62 / 100 : ℝ) / 56 ≤ (2 * zG) / R := div_le_div₀ (by linarith) this hR_pos hRb.2.le
          _ = 2 / R * zG := by ring
      have hinv_ub : (2 / R * zG + 1 / 500 : ℝ)⁻¹ ≤ 7000 / 91 := by
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 500 + 62 / 100 / 56)
          (by linarith : 1 / 500 + 62 / 100 / 56 ≤ 2 / R * zG + 1 / 500)
        have hnum : (1 : ℝ) / (1 / 500 + 62 / 100 / 56 : ℝ) ≤ 7000 / 91 := by norm_num
        rw [one_div] at h; linarith
      have h0 : 0 ≤ 24 * (2 / R * zG) := by positivity
      simp only [mul_zero, zero_add, zero_sub, one_div]
      norm_num; linarith
    have hbound : alpha * (zG - z) * dUG + (zG - z) * dUG ≤ 50 * (37 / 100) := by
      unfold alpha dUG; nlinarith
    linarith
  have hTB_gt_z : ∀ z : ℝ, zG < z → z ≤ 1 → uC 0 + uC (eC + (1 - z) * dUB) < TB := by
    intro z hgt hz1'
    have hdiff_u : uC (eC + (1 - z) * dUB) - uC x2B ≤ 25 * (1 - z) := by
      unfold uC x2B eC dUB alpha cB
      have h1 : 0 < 1 + (1 - z) * 1 + 1 / 500 := by linarith
      have h2 : (0 : ℝ) < 1 + (1 - 1) * 1 + 1 / 500 := by norm_num
      have h3 : 1 / ((1 + (1 - z) * 1 + 1 / 500) * (1 + (1 - 1) * 1 + 1 / 500)) ≤ 1 := by
        apply (div_le_one (mul_pos h1 h2)).mpr; nlinarith
      have hrew : (24 * (1 + (1 - z) * 1) - 1 / (1 + (1 - z) * 1 + 1 / 500)) -
          (24 * (1 + (1 - 1) * 1) - 1 / (1 + (1 - 1) * 1 + 1 / 500)) =
          24 * (1 - z) + (1 - z) * (1 / ((1 + (1 - z) * 1 + 1 / 500) * (1 + (1 - 1) * 1 + 1 / 500))) := by
        field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - z)
      rw [hrew]; linarith
    have hgain : uC x1B - uC 0 ≥ 400 := by
      unfold uC x1B pB alpha cB
      have hlo_x : (1 : ℝ) / 56 ≤ 1 / R := one_div_le_one_div_of_le hR_pos hRb.2.le
      have hinv_ub : (R⁻¹ + 1 / 500 : ℝ)⁻¹ ≤ 7000 / 139 := by
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 56 + 1 / 500)
          (by linarith : 1 / 56 + 1 / 500 ≤ 1 / R + 1 / 500)
        have hnum : (1 : ℝ) / (1 / 56 + 1 / 500 : ℝ) = 7000 / 139 := by norm_num
        rw [hnum] at h
        simpa [one_div] using h
      have h0 : 0 ≤ 24 * R⁻¹ := by positivity
      simp only [mul_one, mul_zero, zero_add, one_div]
      norm_num; linarith
    have : 1 - z ≤ 1 := by linarith
    linarith
  -- Define the exact literal footnote 31 (N2) schedule pSched : ℝ → ℝ
  let pSched : ℝ → ℝ := fun z =>
    if h1 : 0 < z ∧ z < zG then
      (exists_unique_x1_of_uC (by unfold eC dUG; linarith : 0 ≤ eC + (1 - z) * dUG)
        (hTG_gt_z z h1.1.le h1.2)).choose / z
    else if h2 : zG < z ∧ z ≤ 1 then
      (exists_unique_x1_of_uC (by unfold eC dUB; linarith : 0 ≤ eC + (1 - z) * dUB)
        (hTB_gt_z z h2.1 h2.2)).choose / z
    else if z = zG then pG else pB
  have hsched_below : ∀ z : ℝ, 0 < z → z < zG →
      0 < pSched z ∧ uC (pSched z * z) + uC (eC + (1 - z) * dUG) = TG := by
    intro z hz0 hzl
    have hspec := (exists_unique_x1_of_uC (by unfold eC dUG; linarith : 0 ≤ eC + (1 - z) * dUG)
      (hTG_gt_z z hz0.le hzl)).choose_spec.1
    have hp : pSched z = (exists_unique_x1_of_uC (by unfold eC dUG; linarith : 0 ≤ eC + (1 - z) * dUG)
      (hTG_gt_z z hz0.le hzl)).choose / z := by
      simp only [pSched]; rw [dif_pos ⟨hz0, hzl⟩]
    rw [hp]
    refine ⟨div_pos hspec.1 hz0, ?_⟩
    have : (exists_unique_x1_of_uC (by unfold eC dUG; linarith : 0 ≤ eC + (1 - z) * dUG)
      (hTG_gt_z z hz0.le hzl)).choose / z * z = _ := div_mul_cancel₀ _ hz0.ne'
    rw [this]; exact hspec.2
  have hsched_above : ∀ z : ℝ, zG < z → z ≤ 1 →
      0 < pSched z ∧ uC (pSched z * z) + uC (eC + (1 - z) * dUB) = TB := by
    intro z hzl hz1'
    have hspec := (exists_unique_x1_of_uC (by unfold eC dUB; linarith : 0 ≤ eC + (1 - z) * dUB)
      (hTB_gt_z z hzl hz1')).choose_spec.1
    have hp : pSched z = (exists_unique_x1_of_uC (by unfold eC dUB; linarith : 0 ≤ eC + (1 - z) * dUB)
      (hTB_gt_z z hzl hz1')).choose / z := by
      simp only [pSched]
      rw [dif_neg (by intro h; linarith [h.2]), dif_pos ⟨hzl, hz1'⟩]
    have hz_pos : 0 < z := by linarith
    rw [hp]
    refine ⟨div_pos hspec.1 hz_pos, ?_⟩
    have : (exists_unique_x1_of_uC (by unfold eC dUB; linarith : 0 ≤ eC + (1 - z) * dUB)
      (hTB_gt_z z hzl hz1')).choose / z * z = _ := div_mul_cancel₀ _ hz_pos.ne'
    rw [this]; exact hspec.2
  have hmatchG : pSched zG = pG := by
    simp only [pSched]
    rw [dif_neg (by intro h; linarith [h.2]), dif_neg (by intro h; linarith [h.1])]
    simp
  have hmatchB : pSched 1 = pB := by
    have hab := hsched_above 1 hzG_lt1 le_rfl
    have hmul : uC (pSched 1 * 1) = uC (pB * 1) := by
      have := hab.2; unfold TB x1B x2B at this; linarith
    have hp1_nn : 0 ≤ pSched 1 * 1 := by linarith [hab.1]
    have hinj := uC_strictMonoOn.injOn (mem_Ici.mpr hp1_nn)
      (mem_Ici.mpr (by linarith [hpB_pos] : 0 ≤ pB * 1)) hmul
    linarith
  have h_indiff_B : uC x1G + uC (eC + (1 - zG) * dUB) = TB := by
    unfold diffB diffBAt at hroot
    have hx1G_eq : x1G = zG * dUG / R := by unfold x1G pG dUG; ring
    have hx1B_eq : x1B = dUB / R := by unfold x1B pB dUB; ring
    have hx2B_eq : x2B = eC := by unfold x2B; ring
    unfold TB; rw [hx1G_eq, hx1B_eq, hx2B_eq]; linarith
  -- Build SeparatingEqN2
  let xG_ch : CountryChoice := { x1 := x1G, xU := x2G, xD := x2G, z := zG }
  let xB_ch : CountryChoice := { x1 := x1B, xU := x2B, xD := x2B, z := 1 }
  refine ⟨{
    zG := zG, zB := 1, pSched := pSched, zEq := hzEq, xG := xG_ch, xB := xB_ch
    hpSched_pos := fun z hz0 hz1' => by
      by_cases h1 : z < zG
      · exact (hsched_below z hz0 h1).1
      · by_cases h2 : z = zG
        · rw [h2, hmatchG]; exact hpG_pos
        · exact (hsched_above z (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)) hz1').1
    h_match_G := by change pSched zG = pG; exact hmatchG
    h_match_B := by change pSched 1 = pB; exact hmatchB
    h_xG_z := rfl, h_xB_z := rfl
    h_xG_full := rfl, h_xB_full := rfl
    h_xG_mem := ⟨hx1G_pos.le, hx2G_pos.le, hx2G_pos.le, hzG_nn, hzG_lt1.le,
      by rw [hmatchG], rfl, by simp [xG_ch, x2G, dUG, dDG]⟩
    h_xB_mem := ⟨hx1B_pos.le, hx2B_pos.le, hx2B_pos.le, by norm_num, le_rfl,
      by rw [hmatchB], rfl, by simp [xB_ch, x2B, dUB, dDB]⟩
    h_xG_opt := fun c hc => by
      have hU_eq : c.xU = c.xD := by rw [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2]; unfold dUG dDG; ring
      have huc : UC c.x1 c.xU c.xD = uC c.x1 + uC (eC + (1 - c.z) * dUG) := by
        unfold UC; rw [hU_eq, hc.2.2.2.2.2.2.2]; unfold dUG dDG; ring
      have hucG : UC xG_ch.x1 xG_ch.xU xG_ch.xD = TG := by
        unfold UC TG; simp [xG_ch]; ring
      rw [huc, hucG]
      by_cases hz0 : c.z = 0
      · have hxc1 : c.x1 = 0 := le_antisymm (by have := hc.2.2.2.2.2.1; rw [hz0] at this; linarith) hc.1
        rw [hxc1, hz0]; exact (hTG_gt_z 0 le_rfl (by linarith)).le
      · have hz_pos : 0 < c.z := lt_of_le_of_ne hc.2.2.2.1 (Ne.symm hz0)
        have hm1 : uC c.x1 ≤ uC (pSched c.z * c.z) :=
          uC_strictMonoOn.monotoneOn (mem_Ici.mpr hc.1)
            (mem_Ici.mpr (by linarith [hc.1, hc.2.2.2.2.2.1])) hc.2.2.2.2.2.1
        by_cases hlt : c.z < zG
        · linarith [(hsched_below c.z hz_pos hlt).2]
        · by_cases heq : c.z = zG
          · rw [heq, hmatchG] at hm1; rw [heq]; unfold TG x1G x2G; linarith
          · have hgt : zG < c.z := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hab := (hsched_above c.z hgt hc.2.2.2.2.1).2
            have hsc := single_crossing_uC hzG_nn hgt hc.2.2.2.2.1
            unfold TG x2G; linarith
    h_xB_opt := fun c hc => by
      have hU_eq : c.xU = c.xD := by rw [hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2]; unfold dUB dDB; ring
      have huc : UC c.x1 c.xU c.xD = uC c.x1 + uC (eC + (1 - c.z) * dUB) := by
        unfold UC; rw [hU_eq, hc.2.2.2.2.2.2.2]; unfold dUB dDB; ring
      have hucB : UC xB_ch.x1 xB_ch.xU xB_ch.xD = TB := by
        unfold UC TB; simp [xB_ch]; ring
      rw [huc, hucB]
      by_cases hz0 : c.z = 0
      · have hxc1 : c.x1 = 0 := le_antisymm (by have := hc.2.2.2.2.2.1; rw [hz0] at this; linarith) hc.1
        rw [hxc1, hz0]
        have hlo_x : (1 : ℝ) / 56 ≤ 1 / R := one_div_le_one_div_of_le hR_pos hRb.2.le
        have hinv_ub' : (R⁻¹ + 1 / 500 : ℝ)⁻¹ ≤ 7000 / 139 := by
          have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 56 + 1 / 500)
            (by linarith : 1 / 56 + 1 / 500 ≤ 1 / R + 1 / 500)
          have hnum : (1 : ℝ) / (1 / 56 + 1 / 500 : ℝ) = 7000 / 139 := by norm_num
          rw [hnum, one_div] at h
          simpa [one_div] using h
        have hpos_r : 0 ≤ 24 * R⁻¹ := by positivity
        show uC 0 + uC (eC + (1 - 0) * dUB) ≤ uC (1 / R * 1) + uC (eC + (1 - 1) * dUB)
        unfold uC eC dUB alpha cB
        simp only [mul_one, mul_zero, zero_add, sub_zero, sub_self, add_zero, one_div]
        norm_num
        linarith
      · have hz_pos : 0 < c.z := lt_of_le_of_ne hc.2.2.2.1 (Ne.symm hz0)
        have hm1 : uC c.x1 ≤ uC (pSched c.z * c.z) :=
          uC_strictMonoOn.monotoneOn (mem_Ici.mpr hc.1)
            (mem_Ici.mpr (by linarith [hc.1, hc.2.2.2.2.2.1])) hc.2.2.2.2.2.1
        by_cases hlt : c.z < zG
        · have hbe := (hsched_below c.z hz_pos hlt).2
          have hsc := single_crossing_uC hc.2.2.2.1 hlt hzG_lt1.le
          unfold TG x2G at hbe; linarith
        · by_cases heq : c.z = zG
          · rw [heq, hmatchG] at hm1; rw [heq]; unfold x1G at h_indiff_B; linarith
          · have hgt : zG < c.z := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            linarith [(hsched_above c.z hgt hc.2.2.2.2.1).2]
    h_sep := hzG_lt1
    h_fn31_below := fun z hz0 hzl => by
      have hbe := (hsched_below z hz0 hzl).2
      have h1 : UC (pSched z * z) (eC + (1 - z) * dUG) (eC + (1 - z) * dDG) =
          uC (pSched z * z) + uC (eC + (1 - z) * dUG) := by unfold UC dUG dDG; ring
      have h2 : UC xG_ch.x1 xG_ch.xU xG_ch.xD = TG := by unfold UC TG; dsimp only [xG_ch]; ring
      rw [h1, h2]; exact hbe
    h_fn31_above := fun z hzl hz1' => by
      have hab := (hsched_above z hzl hz1').2
      have h1 : UC (pSched z * z) (eC + (1 - z) * dUB) (eC + (1 - z) * dDB) =
          uC (pSched z * z) + uC (eC + (1 - z) * dUB) := by unfold UC dUB dDB; ring
      have h2 : UC xB_ch.x1 xB_ch.xU xB_ch.xD = TB := by unfold UC TB; dsimp only [xB_ch]; ring
      rw [h1, h2]; exact hab
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by unfold xB_ch x1B pB; ring⟩

/-! ### 9. Main Theorem: Two Distinct Separating Collateral Equilibria (N2) -/

/-- **Main theorem:** Fostel and Geanakoplos (2008), Section V.A, admits at least two
    distinct separating collateral equilibria `E₁, E₂` satisfying the literal footnote 31
    inactive-market schedule (**N2**, no upper cap needed), with
    `E₁.zG ∈ (31/100, 34/100)` and `E₂.zG ∈ (34/100, 37/100)`, strictly differing in
    issuance `zG`, active prices `pG, pB`, interest rate `r`, and consumption of the
    investor and both country types. -/
theorem exists_two_separating_equilibria :
    ∃ E₁ E₂ : SeparatingEqN2,
      31 / 100 < E₁.zG ∧ E₁.zG < 34 / 100 ∧
      34 / 100 < E₂.zG ∧ E₂.zG < 37 / 100 ∧
      E₁.zG ≠ E₂.zG ∧
      E₁.zEq.pG ≠ E₂.zEq.pG ∧
      E₁.zEq.pB ≠ E₂.zEq.pB ∧
      E₁.zEq.r ≠ E₂.zEq.r ∧
      E₁.zEq.inv.x1 ≠ E₂.zEq.inv.x1 ∧
      E₁.zEq.inv.xU ≠ E₂.zEq.inv.xU ∧
      E₁.xG.x1 ≠ E₂.xG.x1 ∧
      E₁.xG.xU ≠ E₂.xG.xU ∧
      E₁.xB.x1 ≠ E₂.xB.x1 := by
  have hc1 : ContinuousOn diffB (Icc (31 / 100) (32 / 100)) :=
    diffB_continuousOn_Icc.mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hc2 : ContinuousOn diffB (Icc (36 / 100) (37 / 100)) :=
    diffB_continuousOn_Icc.mono fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have h0_1 : (0 : ℝ) ∈ Icc (diffB (32 / 100)) (diffB (31 / 100)) :=
    ⟨diffB_32_neg.le, diffB_31_pos.le⟩
  have h0_2 : (0 : ℝ) ∈ Icc (diffB (36 / 100)) (diffB (37 / 100)) :=
    ⟨diffB_36_neg.le, diffB_37_pos.le⟩
  obtain ⟨z₁, hz₁_mem, hz₁_root⟩ := intermediate_value_Icc' (by norm_num : (31 / 100 : ℝ) ≤ 32 / 100) hc1 h0_1
  obtain ⟨z₂, hz₂_mem, hz₂_root⟩ := intermediate_value_Icc (by norm_num : (36 / 100 : ℝ) ≤ 37 / 100) hc2 h0_2
  have hz₁_lo : 31 / 100 < z₁ := by
    rcases eq_or_lt_of_le hz₁_mem.1 with heq | hlt
    · rw [← heq] at hz₁_root; linarith [diffB_31_pos]
    · exact hlt
  have hz₁_hi : z₁ < 32 / 100 := by
    rcases eq_or_lt_of_le hz₁_mem.2 with heq | hlt
    · rw [heq] at hz₁_root; linarith [diffB_32_neg]
    · exact hlt
  have hz₂_lo : 36 / 100 < z₂ := by
    rcases eq_or_lt_of_le hz₂_mem.1 with heq | hlt
    · rw [← heq] at hz₂_root; linarith [diffB_36_neg]
    · exact hlt
  have hz₂_hi : z₂ < 37 / 100 := by
    rcases eq_or_lt_of_le hz₂_mem.2 with heq | hlt
    · rw [heq] at hz₂_root; linarith [diffB_37_pos]
    · exact hlt
  obtain ⟨E₁, h1zG, h1zB, h1pG, h1pB, h1r, h1x1I, h1xUI, h1x1G, h1xUG, h1x1B⟩ :=
    build_separating_eq hz₁_lo.le (by linarith) hz₁_root
  obtain ⟨E₂, h2zG, h2zB, h2pG, h2pB, h2r, h2x1I, h2xUI, h2x1G, h2xUG, h2x1B⟩ :=
    build_separating_eq (by linarith) hz₂_hi.le hz₂_root
  have hR1_pos : 0 < RofZ z₁ := RofZ_pos (by linarith)
  have hR2_pos : 0 < RofZ z₂ := RofZ_pos (by linarith)
  have hR1_lt36 : RofZ z₁ < 36 := by
    have hdom : totalSupply z₁ 1 / (e1I + cI) < 36 := by
      rw [totalSupply_eq]; unfold e1I cI; apply (div_lt_iff₀ (by norm_num)).mpr; linarith
    rw [RofZ_lt_iff (by linarith) hdom]
    have hS1_ub : totalSupply z₁ 1 ≤ 65 / 100 := by rw [totalSupply_eq]; linarith
    have hanti := invH_anti_S (by rw [totalSupply_eq]; linarith) hS1_ub (by norm_num : (0 : ℝ) < 36)
      (by unfold e1I cI; norm_num)
    have hval : 0 < invH (65 / 100) 36 := by unfold invH e1I cI e2Eff; norm_num
    linarith
  have hR2_gt50 : 50 < RofZ z₂ := by
    have hdom : totalSupply z₂ 1 / (e1I + cI) < 50 := by
      rw [totalSupply_eq]; unfold e1I cI; apply (div_lt_iff₀ (by norm_num)).mpr; linarith
    rw [RofZ_gt_iff (by linarith) hdom]
    have hS2_lb : 73 / 100 ≤ totalSupply z₂ 1 := by rw [totalSupply_eq]; linarith
    have hanti := invH_anti_S (by norm_num : (0 : ℝ) ≤ 73 / 100) hS2_lb (by norm_num : (0 : ℝ) < 50)
      (by rw [totalSupply_eq]; unfold e1I cI; apply (div_le_iff₀ (by norm_num)).mpr; linarith)
    have hval : invH (73 / 100) 50 < 0 := by unfold invH e1I cI e2Eff; norm_num
    linarith
  have hR_lt : RofZ z₁ < RofZ z₂ := by linarith
  refine ⟨E₁, E₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [h1pG, h2pG]; intro h
    have : RofZ z₁ = RofZ z₂ := by field_simp at h; linarith
    linarith
  · rw [h1pB, h2pB]; intro h
    have : RofZ z₁ = RofZ z₂ := by field_simp at h; linarith
    linarith
  · rw [h1r, h2r]; linarith
  · intro h
    rw [h1x1I, h2x1I] at h
    have hS1_lb : 63 / 100 ≤ totalSupply z₁ 1 := by rw [totalSupply_eq]; linarith
    have hS2_ub : totalSupply z₂ 1 ≤ 75 / 100 := by rw [totalSupply_eq]; linarith
    have h1 : (63 / 100 : ℝ) / 36 ≤ totalSupply z₁ 1 / RofZ z₁ :=
      div_le_div₀ (by linarith) hS1_lb hR1_pos hR1_lt36.le
    have h2 : totalSupply z₂ 1 / RofZ z₂ ≤ (75 / 100 : ℝ) / 50 :=
      div_le_div₀ (by norm_num) hS2_ub (by norm_num) hR2_gt50.le
    norm_num at h1 h2; linarith
  · intro h
    rw [h1xUI, h2xUI] at h
    have hS_lt : totalSupply z₁ 1 < totalSupply z₂ 1 := by
      rw [totalSupply_eq, totalSupply_eq]; linarith
    linarith
  · intro h
    rw [h1x1G, h2x1G] at h
    have h1 : (62 / 100 : ℝ) / 36 ≤ 2 / RofZ z₁ * z₁ := by
      calc (62 / 100 : ℝ) / 36 ≤ (2 * z₁) / RofZ z₁ :=
            div_le_div₀ (by linarith) (by linarith) hR1_pos hR1_lt36.le
        _ = 2 / RofZ z₁ * z₁ := by ring
    have h2 : 2 / RofZ z₂ * z₂ ≤ (74 / 100 : ℝ) / 50 := by
      calc 2 / RofZ z₂ * z₂ = (2 * z₂) / RofZ z₂ := by ring
        _ ≤ (74 / 100 : ℝ) / 50 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) hR2_gt50.le
    norm_num at h1 h2; linarith
  · intro h
    rw [h1xUG, h2xUG] at h
    unfold dUG at h; linarith
  · intro h
    rw [h1x1B, h2x1B] at h
    have : RofZ z₁ = RofZ z₂ := by field_simp at h; linarith
    linarith

#print axioms exists_two_separating_equilibria
#print axioms investor_prices_unique
#print axioms uI_strictConcaveOn
#print axioms uC_strictConcaveOn

end

end FostelGeanakoplos2008
