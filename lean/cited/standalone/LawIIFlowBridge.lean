/-
# Track D4: Law II Flow Bridge, Scaling Counterexample, and Composite Max Floor

Standalone Lean 4 formalization of the Law II / Theorem MU flow bridge analysis
from `MU_BRIDGE_AUDIT.md`, covering:

1. **Exact `c²` scaling counterexample for unrestricted `(P2)` strategies:**
   For the linear scaling family `θ_c = c · T · δ` (`c > 0`, `T > 0`, `σ_z > 0`,
   `V_c > 0`):
   - `M_flow(c) / (T² · V_c / σ_z²) = c²` (`scaling_ratio_eq_sq`),
   - at `c = 2`, the ratio is `4` (`scaling_ratio_two`),
   - for every `c > 1`, the claimed bridge inequality strictly fails
     (`scaling_violates_bridge`),
   - for every finite constant `K`, there exists `c > 1` exceeding `K`
     (`scaling_exceeds_any_const`),
   - in stationary OU equilibrium `V_c = ouFloor (c² · T² / σ_z²) a s`, the
     uncertainty relation `V_c · (M_flow(c) + 2a) = s²` still holds with
     equality (`ur_holds_for_all_c`), while `V_c < V_1` for every `c > 1`
     (`equilibrium_error_strictly_below_floor`).

2. **Flow bridge inequality under `(P3)` FOC, `RD13` `τ_u`-Lipschitz, and
   `RD12` conditional-variance / covariance cap:**
   - Exact `(P3)` mean-variance FOC equality (`p3_foc_flow_eq`,
     `p3_foc_general_var_flow_eq`, `p3_heterogeneous_cs_bound`),
   - `RD13` `τ_u`-Lipschitz optimal-response bound (`rd13_abs_sum_le`,
     `rd13_sq_sum_le`, `rd13_flow_bridge`),
   - `RD12` covariance characterization (`finExpect_mul_le_mul_iff_cov_nonpos`),
     combined bridge (`rd12_flow_bridge`, `rd12_flow_bridge_of_bound`), and
     explicit two-state counterexample where positive covariance violates the
     product bound (`twoState_pos_cov_counterexample`),
   - Break-even (IR) quadratic-cost constant-`4` bound
     (`breakeven_ir_bound_four`).

3. **Composite Law I + Law II max floor and exact closed-form crossover `T_*`:**
   - Law I floor `L₁(C, T) = 2C / T` and Law II OU capacity floor
     `L₂(T, σ_z, a, s) = s² / (a + √(a² + (T² / σ_z²) · s²))`,
   - `V ≥ max (L₁) (L₂)` and strict positivity (`composite_max_floor`,
     `composite_max_floor_pos`),
   - Exact closed-form crossover
     `T_* = 4 C a σ_z² / (s² σ_z² - 4 C²)` under `4 C² < s² σ_z²`:
     equality at `T = T_*`, Law I strictly binds on `0 < T < T_*`, and Law II
     strictly binds on `T > T_*` (`crossover_eq`, `crossover_lawI_binds`,
     `crossover_lawII_binds`, `crossover_lawI_always_binds_of_le`).

4. **Bundled headline theorem (`lawII_flow_bridge_headline`).**

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`, or `extern`.
-/
import Mathlib

namespace Fama.TrackD.LawIIFlowBridge

open scoped BigOperators

/-! ### Part 1: Core Flow Bridge and OU Floor Definitions -/

/-- Unexplained order-flow information `M_flow = E[(x - x̂)^2] / σ_z^2`. -/
noncomputable def flowInfo (flowVar σ_z : ℝ) : ℝ :=
  flowVar / σ_z ^ 2

/-- Claimed flow-bridge upper bound `T^2 * V / σ_z^2`. -/
noncomputable def flowBridgeBound (T V σ_z : ℝ) : ℝ :=
  T ^ 2 * V / σ_z ^ 2

/-- Finite-state expectation with weights `π`. -/
noncomputable def finExpect {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, π ω * f ω

/-- Finite-state probability weight predicate. -/
def IsProbWeight {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ π ω) ∧ ∑ ω, π ω = 1

/-- Finite-state covariance `Cov(f, g) = E[f · g] - E[f] · E[g]`. -/
noncomputable def finCov {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  finExpect π (fun ω => f ω * g ω) - finExpect π f * finExpect π g

/-- Exact Theorem MU / OU noise floor
`w(κ, a, s^2) = s^2 / (a + √(a^2 + κ · s^2))`. -/
noncomputable def ouFloor (κ a s : ℝ) : ℝ :=
  s ^ 2 / (a + Real.sqrt (a ^ 2 + κ * s ^ 2))

theorem ouFloor_denom_pos {κ a s : ℝ} (_hκ : 0 ≤ κ) (ha : 0 ≤ a) (hs : 0 < s)
    (hpos : 0 < a ∨ 0 < κ) :
    0 < a + Real.sqrt (a ^ 2 + κ * s ^ 2) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  rcases hpos with ha' | hκ'
  · have hsqrt : 0 ≤ Real.sqrt (a ^ 2 + κ * s ^ 2) := Real.sqrt_nonneg _
    linarith
  · have hinner : 0 < a ^ 2 + κ * s ^ 2 := by nlinarith
    have hsqrt : 0 < Real.sqrt (a ^ 2 + κ * s ^ 2) := Real.sqrt_pos.mpr hinner
    linarith

theorem ouFloor_pos {κ a s : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hs : 0 < s)
    (hpos : 0 < a ∨ 0 < κ) :
    0 < ouFloor κ a s := by
  unfold ouFloor
  exact div_pos (sq_pos_of_pos hs) (ouFloor_denom_pos hκ ha hs hpos)

theorem ouFloor_nonneg {κ a s : ℝ} (ha : 0 ≤ a) :
    0 ≤ ouFloor κ a s := by
  unfold ouFloor
  apply div_nonneg (sq_nonneg s)
  linarith [Real.sqrt_nonneg (a ^ 2 + κ * s ^ 2)]

/-- `V = ouFloor κ a s` solves the stationary Kalman–Bucy quadratic
`κ · V^2 + 2 · a · V - s^2 = 0`. -/
theorem ouFloor_quadratic {κ a s : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hs : 0 < s)
    (hpos : 0 < a ∨ 0 < κ) :
    κ * (ouFloor κ a s) ^ 2 + 2 * a * ouFloor κ a s - s ^ 2 = 0 := by
  set D := a + Real.sqrt (a ^ 2 + κ * s ^ 2)
  have hD : 0 < D := ouFloor_denom_pos hκ ha hs hpos
  have hsq : Real.sqrt (a ^ 2 + κ * s ^ 2) ^ 2 = a ^ 2 + κ * s ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg a, sq_nonneg s])
  unfold ouFloor
  change κ * (s ^ 2 / D) ^ 2 + 2 * a * (s ^ 2 / D) - s ^ 2 = 0
  have hD_ne : D ≠ 0 := ne_of_gt hD
  field_simp [hD_ne]
  have hrel : D ^ 2 = 2 * a * D + κ * s ^ 2 := by
    dsimp [D]
    nlinarith [hsq]
  nlinarith [hrel]

/-- `ouFloor κ a s` is strictly decreasing in `κ`. -/
theorem ouFloor_strictAnti_kappa {κ₁ κ₂ a s : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂) (ha : 0 ≤ a) (hs : 0 < s)
    (hpos : 0 < a ∨ 0 < κ₁) :
    ouFloor κ₂ a s < ouFloor κ₁ a s := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hinner₁ : 0 ≤ a ^ 2 + κ₁ * s ^ 2 := by nlinarith [sq_nonneg a]
  have hinner_lt : a ^ 2 + κ₁ * s ^ 2 < a ^ 2 + κ₂ * s ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (a ^ 2 + κ₁ * s ^ 2) < Real.sqrt (a ^ 2 + κ₂ * s ^ 2) :=
    Real.sqrt_lt_sqrt hinner₁ hinner_lt
  have hD₁ : 0 < a + Real.sqrt (a ^ 2 + κ₁ * s ^ 2) :=
    ouFloor_denom_pos hκ₁ ha hs hpos
  unfold ouFloor
  exact div_lt_div_of_pos_left hs2 hD₁ (by linarith)

/-! ### Part 2: Exact `c²` Scaling Counterexample for Unrestricted `(P2)` Strategies -/

/-- Exact scaling ratio: under `θ_c = c · T · δ`, the ratio of actual flow
information `M_flow(c) = c² · T² · V_c / σ_z²` to the claimed bridge bound
`T² · V_c / σ_z²` is identically `c²`. -/
theorem scaling_ratio_eq_sq {T σ_z V c : ℝ}
    (hT : 0 < T) (hσ : 0 < σ_z) (hV : 0 < V) :
    flowInfo (c ^ 2 * T ^ 2 * V) σ_z / flowBridgeBound T V σ_z = c ^ 2 := by
  unfold flowInfo flowBridgeBound
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hσ_ne : σ_z ≠ 0 := ne_of_gt hσ
  have hV_ne : V ≠ 0 := ne_of_gt hV
  field_simp [hT_ne, hσ_ne, hV_ne]

/-- At `c = 2` (strategy `x_t = 2T(μ_t - p_t)`), the ratio is exactly `4`. -/
theorem scaling_ratio_two {T σ_z V : ℝ}
    (hT : 0 < T) (hσ : 0 < σ_z) (hV : 0 < V) :
    flowInfo ((2 : ℝ) ^ 2 * T ^ 2 * V) σ_z / flowBridgeBound T V σ_z = 4 := by
  rw [scaling_ratio_eq_sq hT hσ hV]
  norm_num

/-- For every `c > 1`, the claimed flow-bridge inequality strictly fails. -/
theorem scaling_violates_bridge {T σ_z V c : ℝ}
    (hT : 0 < T) (hσ : 0 < σ_z) (hV : 0 < V) (hc : 1 < c) :
    flowBridgeBound T V σ_z < flowInfo (c ^ 2 * T ^ 2 * V) σ_z := by
  unfold flowInfo flowBridgeBound
  have hbase : 0 < T ^ 2 * V / σ_z ^ 2 :=
    div_pos (mul_pos (sq_pos_of_pos hT) hV) (sq_pos_of_pos hσ)
  have hc2 : 1 < c ^ 2 := by nlinarith
  have heq : c ^ 2 * T ^ 2 * V / σ_z ^ 2 = c ^ 2 * (T ^ 2 * V / σ_z ^ 2) := by ring
  rw [heq]
  nlinarith

/-- For every finite constant `K`, there exists `c > 1` such that `M_flow(c)`
strictly exceeds `K` times the claimed bridge bound. -/
theorem scaling_exceeds_any_const {T σ_z V : ℝ} (K : ℝ)
    (hT : 0 < T) (hσ : 0 < σ_z) (hV : 0 < V) :
    ∃ c : ℝ, 1 < c ∧
      K * flowBridgeBound T V σ_z < flowInfo (c ^ 2 * T ^ 2 * V) σ_z := by
  refine ⟨max 2 (|K| + 1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  set c := max 2 (|K| + 1)
  have hc_ge : |K| + 1 ≤ c := le_max_right _ _
  have hc_nonneg : 0 ≤ c := by linarith [abs_nonneg K]
  have hK_lt_c2 : K < c ^ 2 := by
    have hK_le : K ≤ |K| := le_abs_self K
    nlinarith [sq_nonneg (c - 1)]
  unfold flowInfo flowBridgeBound
  have hbase : 0 < T ^ 2 * V / σ_z ^ 2 :=
    div_pos (mul_pos (sq_pos_of_pos hT) hV) (sq_pos_of_pos hσ)
  have heq : c ^ 2 * T ^ 2 * V / σ_z ^ 2 = c ^ 2 * (T ^ 2 * V / σ_z ^ 2) := by ring
  rw [heq]
  nlinarith

/-- Finite-state version of the `c²` scaling ratio for `θ_c(ω) = c · θ_0(ω)`
with `θ_0(ω) = T · δ(ω)`. -/
theorem fin_scaling_ratio_eq_sq {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (δ : Ω → ℝ)
    {T σ_z c : ℝ} (hT : 0 < T) (hσ : 0 < σ_z)
    (hV : 0 < finExpect π (fun ω => (δ ω) ^ 2)) :
    flowInfo (finExpect π (fun ω => (c * (T * δ ω)) ^ 2)) σ_z /
      flowBridgeBound T (finExpect π (fun ω => (δ ω) ^ 2)) σ_z = c ^ 2 := by
  have heq : finExpect π (fun ω => (c * (T * δ ω)) ^ 2) =
      c ^ 2 * T ^ 2 * finExpect π (fun ω => (δ ω) ^ 2) := by
    unfold finExpect
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  rw [heq]
  exact scaling_ratio_eq_sq hT hσ hV

/-- Theorem 6 (UR) continues to hold with exact equality for every scaling
factor `c > 0` in stationary OU equilibrium. -/
theorem ur_holds_for_all_c {T σ_z a s c : ℝ}
    (hT : 0 < T) (hσ : 0 < σ_z) (ha : 0 ≤ a) (hs : 0 < s) (hc : 0 < c) :
    let Vc := ouFloor (c ^ 2 * T ^ 2 / σ_z ^ 2) a s
    Vc * (flowInfo (c ^ 2 * T ^ 2 * Vc) σ_z + 2 * a) = s ^ 2 := by
  intro Vc
  have hκ : 0 < c ^ 2 * T ^ 2 / σ_z ^ 2 :=
    div_pos (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hT)) (sq_pos_of_pos hσ)
  have hquad := ouFloor_quadratic (le_of_lt hκ) ha hs (Or.inr hκ)
  unfold flowInfo
  have hσ_ne : σ_z ≠ 0 := ne_of_gt hσ
  have heq : Vc * (c ^ 2 * T ^ 2 * Vc / σ_z ^ 2 + 2 * a) - s ^ 2 =
      c ^ 2 * T ^ 2 / σ_z ^ 2 * Vc ^ 2 + 2 * a * Vc - s ^ 2 := by
    field_simp [hσ_ne]
  linarith [hquad, heq]

/-- For every `c > 1`, the stationary equilibrium error `V_c` lies strictly
below the claimed Theorem MU floor `V_1 = ouFloor (T² / σ_z²) a s`. -/
theorem equilibrium_error_strictly_below_floor {T σ_z a s c : ℝ}
    (hT : 0 < T) (hσ : 0 < σ_z) (ha : 0 ≤ a) (hs : 0 < s) (hc : 1 < c) :
    ouFloor (c ^ 2 * T ^ 2 / σ_z ^ 2) a s < ouFloor (T ^ 2 / σ_z ^ 2) a s := by
  have hbase : 0 < T ^ 2 / σ_z ^ 2 := div_pos (sq_pos_of_pos hT) (sq_pos_of_pos hσ)
  have hc2 : 1 < c ^ 2 := by nlinarith
  have hlt : T ^ 2 / σ_z ^ 2 < c ^ 2 * T ^ 2 / σ_z ^ 2 := by
    have : c ^ 2 * T ^ 2 / σ_z ^ 2 = c ^ 2 * (T ^ 2 / σ_z ^ 2) := by ring
    rw [this]
    nlinarith
  exact ouFloor_strictAnti_kappa (le_of_lt hbase) hlt ha hs (Or.inr hbase)

/-! ### Part 3: Flow Bridge Under `(P3)` FOC, `RD13` Lipschitz, and `RD12` Cap -/

/-- Exact `(P3)` mean-variance FOC equality (unit variance): if `θ u ω = τ u ω · δ ω`
for every buyer `u`, then `M_flow = E[(T · δ)²] / σ_z²` identically. -/
theorem p3_foc_flow_eq {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ : ι → Ω → ℝ) (δ : Ω → ℝ) (θ : ι → Ω → ℝ) (σ_z : ℝ)
    (hfoc : ∀ u ω, θ u ω = τ u ω * δ ω) :
    let T := fun ω => ∑ u, τ u ω
    flowInfo (finExpect π (fun ω => (∑ u, θ u ω) ^ 2)) σ_z =
      finExpect π (fun ω => (T ω) ^ 2 * (δ ω) ^ 2) / σ_z ^ 2 := by
  intro T
  unfold flowInfo finExpect
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  dsimp only
  have hsum : ∑ u, θ u ω = T ω * δ ω := by
    dsimp [T]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun u _ => hfoc u ω)
  rw [hsum]
  ring

/-- Exact `(P3)` mean-variance FOC equality with heterogeneous conditional
variances `v u ω > 0`: if `θ u ω = τ u ω · δ ω / v u ω`, then
`M_flow = E[(T_eff · δ)²] / σ_z²` identically. -/
theorem p3_foc_general_var_flow_eq {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ v : ι → Ω → ℝ) (δ : Ω → ℝ) (θ : ι → Ω → ℝ) (σ_z : ℝ)
    (hfoc : ∀ u ω, θ u ω = τ u ω * δ ω / v u ω) :
    let T_eff := fun ω => ∑ u, τ u ω / v u ω
    flowInfo (finExpect π (fun ω => (∑ u, θ u ω) ^ 2)) σ_z =
      finExpect π (fun ω => (T_eff ω) ^ 2 * (δ ω) ^ 2) / σ_z ^ 2 := by
  apply p3_foc_flow_eq π (fun u ω => τ u ω / v u ω) δ θ σ_z
  intro u ω
  rw [hfoc u ω]
  ring

/-- Pointwise heterogeneous-signal `(P3)` Cauchy–Schwarz bound from Lemma 10:
`(∑ u, τ u · δ_u)² ≤ (∑ u, τ u) · (∑ u, τ u · δ_u²)`. -/
theorem p3_heterogeneous_cs_bound {ι : Type*} [Fintype ι]
    (τ δ_u : ι → ℝ) (hτ : ∀ u, 0 ≤ τ u) :
    (∑ u, τ u * δ_u u) ^ 2 ≤ (∑ u, τ u) * (∑ u, τ u * (δ_u u) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun u => Real.sqrt (τ u))
    (fun u => Real.sqrt (τ u) * δ_u u)
  convert h using 2
  · apply Finset.sum_congr rfl
    intro u _
    have hsq : Real.sqrt (τ u) * Real.sqrt (τ u) = τ u := Real.mul_self_sqrt (hτ u)
    rw [← mul_assoc, hsq]
  · apply Finset.sum_congr rfl
    intro u _
    exact (Real.sq_sqrt (hτ u)).symm
  · apply Finset.sum_congr rfl
    intro u _
    have : (Real.sqrt (τ u) * δ_u u) ^ 2 = Real.sqrt (τ u) ^ 2 * (δ_u u) ^ 2 := by ring
    rw [this, Real.sq_sqrt (hτ u)]

/-- `RD13` `τ_u`-Lipschitz pointwise triangle bound: if `|Δθ u| ≤ τ u · |δ|` for
every buyer `u`, then `|∑ u, Δθ u| ≤ (∑ u, τ u) · |δ|`. -/
theorem rd13_abs_sum_le {ι : Type*} [Fintype ι]
    (τ Δθ : ι → ℝ) (δ : ℝ)
    (hlip : ∀ u, |Δθ u| ≤ τ u * |δ|) :
    |∑ u, Δθ u| ≤ (∑ u, τ u) * |δ| := by
  calc
    |∑ u, Δθ u| ≤ ∑ u, |Δθ u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, τ u * |δ| := Finset.sum_le_sum (fun u _ => hlip u)
    _ = (∑ u, τ u) * |δ| := (Finset.sum_mul _ _ _).symm

/-- `RD13` `τ_u`-Lipschitz squared bound: `(∑ u, Δθ u)² ≤ T² · δ²`. -/
theorem rd13_sq_sum_le {ι : Type*} [Fintype ι]
    (τ Δθ : ι → ℝ) (δ : ℝ)
    (hlip : ∀ u, |Δθ u| ≤ τ u * |δ|) :
    (∑ u, Δθ u) ^ 2 ≤ (∑ u, τ u) ^ 2 * δ ^ 2 := by
  have habs := rd13_abs_sum_le τ Δθ δ hlip
  have hsq : |∑ u, Δθ u| ^ 2 ≤ ((∑ u, τ u) * |δ|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc
    (∑ u, Δθ u) ^ 2 = |∑ u, Δθ u| ^ 2 := (sq_abs _).symm
    _ ≤ ((∑ u, τ u) * |δ|) ^ 2 := hsq
    _ = (∑ u, τ u) ^ 2 * |δ| ^ 2 := by ring
    _ = (∑ u, τ u) ^ 2 * δ ^ 2 := by rw [sq_abs]

/-- `RD13` `τ_u`-Lipschitz flow bridge in finite-state expectation:
`M_flow ≤ E[T² · δ²] / σ_z²`. -/
theorem rd13_flow_bridge {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ Δθ : ι → Ω → ℝ) (δ : Ω → ℝ) {σ_z : ℝ}
    (hπ : ∀ ω, 0 ≤ π ω)
    (hlip : ∀ u ω, |Δθ u ω| ≤ τ u ω * |δ ω|) :
    let T := fun ω => ∑ u, τ u ω
    flowInfo (finExpect π (fun ω => (∑ u, Δθ u ω) ^ 2)) σ_z ≤
      finExpect π (fun ω => (T ω) ^ 2 * (δ ω) ^ 2) / σ_z ^ 2 := by
  intro T
  unfold flowInfo finExpect
  apply div_le_div_of_nonneg_right _ (sq_nonneg σ_z)
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hπ ω)
  exact rd13_sq_sum_le (fun u => τ u ω) (fun u => Δθ u ω) (δ ω) (fun u => hlip u ω)

/-- Exact iff characterization of the `RD12` product bound step:
`E[T² · δ²] ≤ E[T²] · E[δ²] ↔ Cov(T², δ²) ≤ 0`. -/
theorem finExpect_mul_le_mul_iff_cov_nonpos {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (T δ : Ω → ℝ) :
    finExpect π (fun ω => (T ω) ^ 2 * (δ ω) ^ 2) ≤
      finExpect π (fun ω => (T ω) ^ 2) * finExpect π (fun ω => (δ ω) ^ 2) ↔
    finCov π (fun ω => (T ω) ^ 2) (fun ω => (δ ω) ^ 2) ≤ 0 := by
  unfold finCov
  constructor <;> intro h <;> linarith

/-- Combined `RD13` + `RD12` flow bridge under non-positive covariance
`Cov(T², δ²) ≤ 0`: `M_flow ≤ E[T²] · E[δ²] / σ_z²`. -/
theorem rd12_flow_bridge {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ Δθ : ι → Ω → ℝ) (δ : Ω → ℝ) {σ_z : ℝ}
    (hπ : ∀ ω, 0 ≤ π ω)
    (hlip : ∀ u ω, |Δθ u ω| ≤ τ u ω * |δ ω|)
    (hcov : finCov π (fun ω => (∑ u, τ u ω) ^ 2) (fun ω => (δ ω) ^ 2) ≤ 0) :
    let T := fun ω => ∑ u, τ u ω
    flowInfo (finExpect π (fun ω => (∑ u, Δθ u ω) ^ 2)) σ_z ≤
      finExpect π (fun ω => (T ω) ^ 2) * finExpect π (fun ω => (δ ω) ^ 2) / σ_z ^ 2 := by
  intro T
  have h1 := rd13_flow_bridge π τ Δθ δ hπ hlip (σ_z := σ_z)
  have h2 := (finExpect_mul_le_mul_iff_cov_nonpos π T δ).mpr hcov
  have h3 : finExpect π (fun ω => (T ω) ^ 2 * (δ ω) ^ 2) / σ_z ^ 2 ≤
      finExpect π (fun ω => (T ω) ^ 2) * finExpect π (fun ω => (δ ω) ^ 2) / σ_z ^ 2 :=
    div_le_div_of_nonneg_right h2 (sq_nonneg σ_z)
  exact le_trans h1 h3

/-- Sure-bound capacity corollary (`0 ≤ T(ω) ≤ T_max`): no independence premise
is needed when `T_max` bounds aggregate tolerance across all states. -/
theorem rd12_flow_bridge_of_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ Δθ : ι → Ω → ℝ) (δ : Ω → ℝ) {σ_z T_max : ℝ}
    (hπ : ∀ ω, 0 ≤ π ω)
    (hτ : ∀ u ω, 0 ≤ τ u ω)
    (hbound : ∀ ω, ∑ u, τ u ω ≤ T_max)
    (hlip : ∀ u ω, |Δθ u ω| ≤ τ u ω * |δ ω|) :
    flowInfo (finExpect π (fun ω => (∑ u, Δθ u ω) ^ 2)) σ_z ≤
      T_max ^ 2 * finExpect π (fun ω => (δ ω) ^ 2) / σ_z ^ 2 := by
  have h1 := rd13_flow_bridge π τ Δθ δ hπ hlip (σ_z := σ_z)
  refine le_trans h1 ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg σ_z)
  unfold finExpect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  have hT_nonneg : 0 ≤ ∑ u, τ u ω := Finset.sum_nonneg (fun u _ => hτ u ω)
  have hT_sq : (∑ u, τ u ω) ^ 2 ≤ T_max ^ 2 :=
    pow_le_pow_left₀ hT_nonneg (hbound ω) 2
  calc
    π ω * ((∑ u, τ u ω) ^ 2 * (δ ω) ^ 2)
        ≤ π ω * (T_max ^ 2 * (δ ω) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (hπ ω)
          exact mul_le_mul_of_nonneg_right hT_sq (sq_nonneg _)
    _ = T_max ^ 2 * (π ω * (δ ω) ^ 2) := by ring

/-- Explicit two-state counterexample where positive covariance `Cov(T², δ²) > 0`
strictly violates the product bound `E[T² · δ²] ≤ E[T²] · E[δ²]`.
Here `π = (1/2, 1/2)`, `T = (1, 3)`, `δ = (1, 2)`:
`E[T² · δ²] = 37/2 > 25/2 = E[T²] · E[δ²]`, `Cov(T², δ²) = 6 > 0`. -/
theorem twoState_pos_cov_counterexample :
    ∃ (π T δ : Fin 2 → ℝ),
      IsProbWeight π ∧
      0 < finCov π (fun ω => (T ω) ^ 2) (fun ω => (δ ω) ^ 2) ∧
      finExpect π (fun ω => (T ω) ^ 2) * finExpect π (fun ω => (δ ω) ^ 2) <
        finExpect π (fun ω => (T ω) ^ 2 * (δ ω) ^ 2) := by
  let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let T : Fin 2 → ℝ := ![1, 3]
  let δ : Fin 2 → ℝ := ![1, 2]
  refine ⟨π, T, δ, ?_, ?_, ?_⟩
  · constructor
    · intro ω
      fin_cases ω <;> norm_num [π]
    · simp [Fin.sum_univ_two, π]
      norm_num
  · simp [finCov, finExpect, Fin.sum_univ_two, π, T, δ]
    norm_num
  · simp [finExpect, Fin.sum_univ_two, π, T, δ]
    norm_num

/-- Break-even (IR) quadratic-cost bound (C5 from `MU_BRIDGE_AUDIT.md`):
without optimal FOC, `x · δ - x² / (2T) ≥ 0` implies `x² ≤ 4 · T² · δ²`
(constant `4`, sharply hit by `x = 2Tδ`). -/
theorem breakeven_ir_bound_four {x δ T : ℝ} (hT : 0 < T)
    (hir : x ^ 2 / (2 * T) ≤ x * δ) :
    x ^ 2 ≤ 4 * T ^ 2 * δ ^ 2 := by
  have h1 : x ^ 2 ≤ 2 * T * (x * δ) := by
    have h2T : 0 < 2 * T := by linarith
    exact (div_le_iff₀ h2T).mp hir |>.trans_eq (by ring)
  nlinarith [sq_nonneg (x - T * δ), sq_nonneg (x - 2 * T * δ)]

/-! ### Part 4: Composite Law I + Law II Max Floor and Exact Crossover `T_*` -/

/-- Law I pricing-error floor `L₁(C, T) = 2 · C / T`. -/
noncomputable def lawIFloor (C T : ℝ) : ℝ :=
  2 * C / T

/-- Law II OU capacity floor `L₂(T, σ_z, a, s) = ouFloor (T² / σ_z²) a s`. -/
noncomputable def lawIIFloor (T σ_z a s : ℝ) : ℝ :=
  ouFloor (T ^ 2 / σ_z ^ 2) a s

/-- Exact closed-form crossover `T_* = 4 · C · a · σ_z² / (s² · σ_z² - 4 · C²)`. -/
noncomputable def crossoverT (C σ_z a s : ℝ) : ℝ :=
  4 * C * a * σ_z ^ 2 / (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2)

/-- Composite Law I + Law II max floor. -/
theorem composite_max_floor {V C T σ_z a s : ℝ}
    (h1 : lawIFloor C T ≤ V) (h2 : lawIIFloor T σ_z a s ≤ V) :
    max (lawIFloor C T) (lawIIFloor T σ_z a s) ≤ V :=
  max_le h1 h2

/-- Strict positivity of the composite max floor whenever `C > 0` or `s > 0`. -/
theorem composite_max_floor_pos {C T σ_z a s : ℝ}
    (hT : 0 < T) (hσ : 0 < σ_z) (ha : 0 ≤ a)
    (hpos : 0 < C ∨ 0 < s) :
    0 < max (lawIFloor C T) (lawIIFloor T σ_z a s) := by
  rcases hpos with hC | hs
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    unfold lawIFloor
    exact div_pos (by linarith) hT
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    unfold lawIIFloor
    have hκ : 0 < T ^ 2 / σ_z ^ 2 := div_pos (sq_pos_of_pos hT) (sq_pos_of_pos hσ)
    exact ouFloor_pos (le_of_lt hκ) ha hs (Or.inr hκ)

/-- Positivity of the closed-form crossover `T_*` under `4 C² < s² σ_z²`. -/
theorem crossoverT_pos {C σ_z a s : ℝ}
    (hC : 0 < C) (hσ : 0 < σ_z) (ha : 0 < a)
    (hden : 4 * C ^ 2 < s ^ 2 * σ_z ^ 2) :
    0 < crossoverT C σ_z a s := by
  unfold crossoverT
  have hnum : 0 < 4 * C * a * σ_z ^ 2 := by positivity
  have hden' : 0 < s ^ 2 * σ_z ^ 2 - 4 * C ^ 2 := by linarith
  exact div_pos hnum hden'

/-- Algebraic comparison lemma connecting `lawIFloor` and `lawIIFloor` to the
sign of `T · (s² · σ_z² - 4 · C²) - 4 · C · a · σ_z²`. -/
private theorem lawIFloor_sub_lawIIFloor_sign {C T σ_z a s : ℝ}
    (hC : 0 < C) (hT : 0 < T) (_hσ : 0 < σ_z) (ha : 0 < a) (_hs : 0 < s) :
    let D := a + Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)
    let rhs := T * s ^ 2 - 2 * C * a
    let lhs := 2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)
    (0 < D) ∧
    (lawIFloor C T = lawIIFloor T σ_z a s ↔ lhs = rhs) ∧
    (lawIIFloor T σ_z a s < lawIFloor C T ↔ rhs < lhs) ∧
    (lawIFloor C T < lawIIFloor T σ_z a s ↔ lhs < rhs) := by
  intro D rhs lhs
  have hD : 0 < D := by
    dsimp [D]
    linarith [Real.sqrt_nonneg (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)]
  have hL_eq : lawIFloor C T = (2 * C * D) / (T * D) := by
    unfold lawIFloor
    field_simp [ne_of_gt hT, ne_of_gt hD]
  have hR_eq : lawIIFloor T σ_z a s = (T * s ^ 2) / (T * D) := by
    unfold lawIIFloor ouFloor
    change s ^ 2 / D = T * s ^ 2 / (T * D)
    exact (mul_div_mul_left (s ^ 2) D (ne_of_gt hT)).symm
  have hTD : 0 < T * D := mul_pos hT hD
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hL_eq, hR_eq, div_eq_div_iff (ne_of_gt hTD) (ne_of_gt hTD)]
    dsimp [D, lhs, rhs]
    constructor <;> intro h <;> nlinarith
  · rw [hL_eq, hR_eq, div_lt_div_iff_of_pos_right hTD]
    dsimp [D, lhs, rhs]
    constructor <;> intro h <;> nlinarith
  · rw [hL_eq, hR_eq, div_lt_div_iff_of_pos_right hTD]
    dsimp [D, lhs, rhs]
    constructor <;> intro h <;> nlinarith

/-- Key squared identity behind the crossover:
`lhs² - rhs² = T · (4 C a σ_z² - T (s² σ_z² - 4 C²)) · s² / σ_z²`. -/
private theorem crossover_sq_diff {C T σ_z a s : ℝ} (hσ : 0 < σ_z) :
    (2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)) ^ 2 -
      (T * s ^ 2 - 2 * C * a) ^ 2 =
    T * s ^ 2 / σ_z ^ 2 * (4 * C * a * σ_z ^ 2 - T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2)) := by
  have hnonneg : 0 ≤ a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2 := by
    have : 0 ≤ (T ^ 2 / σ_z ^ 2) * s ^ 2 := by positivity
    nlinarith [sq_nonneg a]
  have hsq : Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2) ^ 2 =
      a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2 := Real.sq_sqrt hnonneg
  have h1 : (2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)) ^ 2 =
      4 * C ^ 2 * (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2) := by
    calc
      (2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)) ^ 2
          = 4 * C ^ 2 * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2) ^ 2 := by ring
      _ = 4 * C ^ 2 * (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2) := by rw [hsq]
  rw [h1]
  field_simp [ne_of_gt hσ]
  ring

/-- At the exact closed-form crossover `T = T_*`, Law I and Law II coincide. -/
theorem crossover_eq {C σ_z a s : ℝ}
    (hC : 0 < C) (hσ : 0 < σ_z) (ha : 0 < a) (hs : 0 < s)
    (hden : 4 * C ^ 2 < s ^ 2 * σ_z ^ 2) :
    lawIFloor C (crossoverT C σ_z a s) =
      lawIIFloor (crossoverT C σ_z a s) σ_z a s := by
  set T := crossoverT C σ_z a s
  have hT : 0 < T := crossoverT_pos hC hσ ha hden
  have hsign := (lawIFloor_sub_lawIIFloor_sign hC hT hσ ha hs).2.1
  rw [hsign]
  set lhs := 2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)
  set rhs := T * s ^ 2 - 2 * C * a
  have hden' : 0 < s ^ 2 * σ_z ^ 2 - 4 * C ^ 2 := by linarith
  have hden_ne : s ^ 2 * σ_z ^ 2 - 4 * C ^ 2 ≠ 0 := ne_of_gt hden'
  have hzero : 4 * C * a * σ_z ^ 2 - T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) = 0 := by
    have hT_eq : T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) = 4 * C * a * σ_z ^ 2 := by
      dsimp [T, crossoverT]
      exact div_mul_cancel₀ _ hden_ne
    linarith
  have hsq_eq : lhs ^ 2 = rhs ^ 2 := by
    have hd := crossover_sq_diff (C := C) (T := T) (a := a) (s := s) hσ
    rw [hzero] at hd
    linarith
  have hlhs_pos : 0 < lhs := by
    have : 0 < a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2 := by positivity
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr this)
  have hrhs_pos : 0 < rhs := by
    have hT_mul : T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) = 4 * C * a * σ_z ^ 2 := by linarith
    have hmul : rhs * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) =
        2 * C * a * (s ^ 2 * σ_z ^ 2 + 4 * C ^ 2) := by
      dsimp [rhs]
      nlinarith [hT_mul]
    have hpos_rhs_prod : 0 < rhs * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) := by
      rw [hmul]; positivity
    exact pos_of_mul_pos_left hpos_rhs_prod (le_of_lt hden')
  nlinarith

/-- On `0 < T < T_*`, Law I strictly binds above Law II. -/
theorem crossover_lawI_binds {C T σ_z a s : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hσ : 0 < σ_z) (ha : 0 < a) (hs : 0 < s)
    (hden : 4 * C ^ 2 < s ^ 2 * σ_z ^ 2)
    (hT_lt : T < crossoverT C σ_z a s) :
    lawIIFloor T σ_z a s < lawIFloor C T := by
  have hsign := (lawIFloor_sub_lawIIFloor_sign hC hT hσ ha hs).2.2.1
  rw [hsign]
  set lhs := 2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)
  set rhs := T * s ^ 2 - 2 * C * a
  have hlhs_pos : 0 < lhs := by
    have : 0 < a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2 := by positivity
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr this)
  by_cases hrhs : rhs ≤ 0
  · linarith
  · push Not at hrhs
    have hden' : 0 < s ^ 2 * σ_z ^ 2 - 4 * C ^ 2 := by linarith
    have hfac : 0 < 4 * C * a * σ_z ^ 2 - T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) := by
      have := (lt_div_iff₀ hden').mp hT_lt
      linarith
    have hcoef : 0 < T * s ^ 2 / σ_z ^ 2 := by positivity
    have hd := crossover_sq_diff (C := C) (T := T) (a := a) (s := s) hσ
    have hsq_lt : rhs ^ 2 < lhs ^ 2 := by
      have : 0 < lhs ^ 2 - rhs ^ 2 := by rw [hd]; exact mul_pos hcoef hfac
      linarith
    nlinarith

/-- On `T > T_*`, Law II strictly binds above Law I. -/
theorem crossover_lawII_binds {C T σ_z a s : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hσ : 0 < σ_z) (ha : 0 < a) (hs : 0 < s)
    (hden : 4 * C ^ 2 < s ^ 2 * σ_z ^ 2)
    (hT_gt : crossoverT C σ_z a s < T) :
    lawIFloor C T < lawIIFloor T σ_z a s := by
  have hsign := (lawIFloor_sub_lawIIFloor_sign hC hT hσ ha hs).2.2.2
  rw [hsign]
  set lhs := 2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)
  set rhs := T * s ^ 2 - 2 * C * a
  have hden' : 0 < s ^ 2 * σ_z ^ 2 - 4 * C ^ 2 := by linarith
  have hfac : 4 * C * a * σ_z ^ 2 - T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) < 0 := by
    have := (div_lt_iff₀ hden').mp hT_gt
    linarith
  have hrhs_pos : 0 < rhs := by
    have hden_ne : s ^ 2 * σ_z ^ 2 - 4 * C ^ 2 ≠ 0 := ne_of_gt hden'
    have hT_mul : crossoverT C σ_z a s * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) = 4 * C * a * σ_z ^ 2 := by
      unfold crossoverT
      exact div_mul_cancel₀ _ hden_ne
    have hmul : (crossoverT C σ_z a s * s ^ 2 - 2 * C * a) * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) =
        2 * C * a * (s ^ 2 * σ_z ^ 2 + 4 * C ^ 2) := by
      nlinarith [hT_mul]
    have hstar : 0 < crossoverT C σ_z a s * s ^ 2 - 2 * C * a :=
      pos_of_mul_pos_left (by rw [hmul]; positivity) (le_of_lt hden')
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    dsimp [rhs]
    nlinarith
  have hcoef : 0 < T * s ^ 2 / σ_z ^ 2 := by positivity
  have hd := crossover_sq_diff (C := C) (T := T) (a := a) (s := s) hσ
  have hsq_lt : lhs ^ 2 < rhs ^ 2 := by
    have : lhs ^ 2 - rhs ^ 2 < 0 := by rw [hd]; exact mul_neg_of_pos_of_neg hcoef hfac
    linarith
  have hlhs_pos : 0 < lhs := by
    have : 0 < a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2 := by positivity
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr this)
  nlinarith

/-- When `s² σ_z² ≤ 4 C²` (non-positive crossover denominator), Law I strictly
dominates Law II for every `T > 0`. -/
theorem crossover_lawI_always_binds_of_le {C T σ_z a s : ℝ}
    (hC : 0 < C) (hT : 0 < T) (hσ : 0 < σ_z) (ha : 0 < a) (hs : 0 < s)
    (hden : s ^ 2 * σ_z ^ 2 ≤ 4 * C ^ 2) :
    lawIIFloor T σ_z a s < lawIFloor C T := by
  have hsign := (lawIFloor_sub_lawIIFloor_sign hC hT hσ ha hs).2.2.1
  rw [hsign]
  set lhs := 2 * C * Real.sqrt (a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2)
  set rhs := T * s ^ 2 - 2 * C * a
  have hlhs_pos : 0 < lhs := by
    have : 0 < a ^ 2 + (T ^ 2 / σ_z ^ 2) * s ^ 2 := by positivity
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr this)
  by_cases hrhs : rhs ≤ 0
  · linarith
  · push Not at hrhs
    have hfac : 0 < 4 * C * a * σ_z ^ 2 - T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) := by
      have h1 : 0 < 4 * C * a * σ_z ^ 2 := by positivity
      have h2 : T * (s ^ 2 * σ_z ^ 2 - 4 * C ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hT) (by linarith)
      linarith
    have hcoef : 0 < T * s ^ 2 / σ_z ^ 2 := by positivity
    have hd := crossover_sq_diff (C := C) (T := T) (a := a) (s := s) hσ
    have hsq_lt : rhs ^ 2 < lhs ^ 2 := by
      have : 0 < lhs ^ 2 - rhs ^ 2 := by rw [hd]; exact mul_pos hcoef hfac
      linarith
    nlinarith

/-! ### Part 5: Bundled Headline Theorem -/

/-- Headline theorem bundling:
1. Exact `c²` scaling counterexample for unrestricted `(P2)` strategies
   (ratio `c²`, equals `4` at `c = 2`, strictly fails for all `c > 1`).
2. `RD13` `τ_u`-Lipschitz and `RD12` non-positive covariance flow bridge
   inequality `M_flow ≤ E[T²] · E[δ²] / σ_z²`.
3. Explicit two-state positive-covariance counterexample to the product bound.
4. Composite Law I + Law II max floor with exact closed-form crossover `T_*`. -/
theorem lawII_flow_bridge_headline {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ Δθ : ι → Ω → ℝ) (δ : Ω → ℝ)
    {T σ_z V c C a s : ℝ}
    (hT : 0 < T) (hσ : 0 < σ_z) (hV : 0 < V) (hc : 1 < c)
    (hC : 0 < C) (ha : 0 < a) (hs : 0 < s)
    (hden : 4 * C ^ 2 < s ^ 2 * σ_z ^ 2)
    (hπ : ∀ ω, 0 ≤ π ω)
    (hlip : ∀ u ω, |Δθ u ω| ≤ τ u ω * |δ ω|)
    (hcov : finCov π (fun ω => (∑ u, τ u ω) ^ 2) (fun ω => (δ ω) ^ 2) ≤ 0) :
    -- (1) Unrestricted (P2) c² scaling counterexample
    (flowInfo (c ^ 2 * T ^ 2 * V) σ_z / flowBridgeBound T V σ_z = c ^ 2 ∧
     flowInfo ((2 : ℝ) ^ 2 * T ^ 2 * V) σ_z / flowBridgeBound T V σ_z = 4 ∧
     flowBridgeBound T V σ_z < flowInfo (c ^ 2 * T ^ 2 * V) σ_z) ∧
    -- (2) RD13 + RD12 flow bridge inequality
    (flowInfo (finExpect π (fun ω => (∑ u, Δθ u ω) ^ 2)) σ_z ≤
      finExpect π (fun ω => (∑ u, τ u ω) ^ 2) *
        finExpect π (fun ω => (δ ω) ^ 2) / σ_z ^ 2) ∧
    -- (3) Two-state positive-covariance counterexample
    (∃ (π₀ T₀ δ₀ : Fin 2 → ℝ),
      IsProbWeight π₀ ∧
      0 < finCov π₀ (fun ω => (T₀ ω) ^ 2) (fun ω => (δ₀ ω) ^ 2) ∧
      finExpect π₀ (fun ω => (T₀ ω) ^ 2) * finExpect π₀ (fun ω => (δ₀ ω) ^ 2) <
        finExpect π₀ (fun ω => (T₀ ω) ^ 2 * (δ₀ ω) ^ 2)) ∧
    -- (4) Exact Law I / Law II crossover T_*
    (0 < crossoverT C σ_z a s ∧
     lawIFloor C (crossoverT C σ_z a s) =
       lawIIFloor (crossoverT C σ_z a s) σ_z a s ∧
     (∀ T' : ℝ, 0 < T' → T' < crossoverT C σ_z a s →
       lawIIFloor T' σ_z a s < lawIFloor C T') ∧
     (∀ T' : ℝ, crossoverT C σ_z a s < T' →
       lawIFloor C T' < lawIIFloor T' σ_z a s)) := by
  refine ⟨⟨scaling_ratio_eq_sq hT hσ hV,
           scaling_ratio_two hT hσ hV,
           scaling_violates_bridge hT hσ hV hc⟩,
          rd12_flow_bridge π τ Δθ δ hπ hlip hcov,
          twoState_pos_cov_counterexample,
          ⟨crossoverT_pos hC hσ ha hden,
           crossover_eq hC hσ ha hs hden,
           fun T' hT' hlt => crossover_lawI_binds hC hT' hσ ha hs hden hlt,
           fun T' hgt =>
             crossover_lawII_binds hC
               (lt_trans (crossoverT_pos hC hσ ha hden) hgt) hσ ha hs hden hgt⟩⟩

/-! ### Part 6: Axiom Verification -/

#print axioms scaling_ratio_eq_sq
#print axioms scaling_ratio_two
#print axioms scaling_violates_bridge
#print axioms scaling_exceeds_any_const
#print axioms ur_holds_for_all_c
#print axioms equilibrium_error_strictly_below_floor
#print axioms p3_foc_flow_eq
#print axioms p3_foc_general_var_flow_eq
#print axioms p3_heterogeneous_cs_bound
#print axioms rd13_abs_sum_le
#print axioms rd13_sq_sum_le
#print axioms rd13_flow_bridge
#print axioms finExpect_mul_le_mul_iff_cov_nonpos
#print axioms rd12_flow_bridge
#print axioms rd12_flow_bridge_of_bound
#print axioms twoState_pos_cov_counterexample
#print axioms breakeven_ir_bound_four
#print axioms composite_max_floor
#print axioms composite_max_floor_pos
#print axioms crossover_eq
#print axioms crossover_lawI_binds
#print axioms crossover_lawII_binds
#print axioms crossover_lawI_always_binds_of_le
#print axioms lawII_flow_bridge_headline

end Fama.TrackD.LawIIFlowBridge
