/-
# Track D4: Law III Large-N Poisson Limit (`N → ∞`)

Standalone Lean 4 formalization of the large-`N` (Poisson) limit of the
symmetric `N`-insider observed-entry equilibrium normalized expected posterior
variance:

  `V_N(z) = (N / 3) * z - ((N - 3) / 3) * z ^ (N / (N - 1))`
  `V_inf(z) = z * (1 - (1 / 3) * Real.log z)`

## Main results
1. **Pointwise Poisson limit (`tendsto_V_N_atTop`):** for every `z ∈ (0, 1)`,
   `V_N N z → V_inf z` as `N → ∞`.
2. **Vanishing-cost limit (`tendsto_V_inf_zero`):**
   `V_inf z → 0` as `z → 0⁺`.
3. **Strict monotonicity (`hasDerivAt_V_inf`, `strictMonoOn_V_inf_Ioc`,
   `strictMonoOn_V_inf_Ioo`):** `V_inf` has derivative `2/3 - (1/3) * log z > 0`
   on `(0, 1)`, hence is strictly increasing on `(0, 1]` and `(0, 1)`.
4. **Verified rational bracket for the monopoly-floor (`1/3`) crossing:**
   `V_inf (221 / 1000) < 1 / 3` and `1 / 3 < V_inf (222 / 1000)`.
5. **Existence, uniqueness, bracket, and crossing iff
   (`existsUnique_zStar_poisson`, `zStar_crossing_iff`):** there is a unique
   `z* ∈ (0, 1)` with `V_inf z* = 1 / 3`; it satisfies
   `221 / 1000 < z* < 222 / 1000` (numerically `z* ≈ 0.2219637`); and for all
   `z ∈ (0, 1)`, `1 / 3 < V_inf z ↔ z* < z`.
6. **Bundled headline theorem (`lawIII_poisson_headline`).**

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`, or `extern`.
-/
import Mathlib

namespace Fama.TrackD.LawIIIPoisson

open Set Filter Topology

/-! ### Part 1: Definitions -/

/-- Exact general-`N` normalized expected posterior variance at the observed-entry
mixed Nash equilibrium (matches `normVarFn` in `LawIIIGeneralN.lean`). -/
noncomputable def V_N (N : ℕ) (z : ℝ) : ℝ :=
  ((N : ℝ) / 3) * z - (((N : ℝ) - 3) / 3) * z ^ ((N : ℝ) / ((N : ℝ) - 1))

/-- Large-`N` (Poisson) limiting normalized expected posterior variance:
`V_inf(z) = z * (1 - (1 / 3) * log z)`. -/
noncomputable def V_inf (z : ℝ) : ℝ :=
  z * (1 - (1 / 3) * Real.log z)

/-! ### Part 2: Pointwise Poisson limit (`N → ∞`) -/

/-- Algebraic rewrite of `V_N N z` for `N ≥ 2` and `z > 0` isolating the
exponential difference quotient `(exp(log z / (N - 1)) - 1)`. -/
lemma V_N_eq_exp_form {N : ℕ} (hN : 2 ≤ N) {z : ℝ} (hz : 0 < z) :
    V_N N z = z * (1 - (((N : ℝ) - 3) / 3) * (Real.exp (Real.log z / ((N : ℝ) - 1)) - 1)) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hexp_split : (N : ℝ) / ((N : ℝ) - 1) = 1 + 1 / ((N : ℝ) - 1) := by
    field_simp [hNm1_ne]
    ring
  have hrpow : z ^ ((N : ℝ) / ((N : ℝ) - 1)) = z * Real.exp (Real.log z / ((N : ℝ) - 1)) := by
    rw [hexp_split, Real.rpow_add hz, Real.rpow_one, Real.rpow_def_of_pos hz, mul_one_div]
  unfold V_N
  rw [hrpow]
  ring

/-- Helper: `1 / ((N : ℝ) - 1) → 0` as `N → ∞`. -/
lemma tendsto_one_div_sub_one :
    Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 (0 : ℝ)) := by
  have hsub : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hsub

/-- **Pointwise Poisson limit:** for every `z ∈ (0, 1)`,
`V_N N z → V_inf z` as `N → ∞`. -/
theorem tendsto_V_N_atTop {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ => V_N N z) atTop (𝓝 (V_inf z)) := by
  have hz_pos : 0 < z := hz.1
  let t : ℕ → ℝ := fun N => (1 : ℝ) / ((N : ℝ) - 1)
  have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_sub_one
  have ht_ne : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0 ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (div_pos one_pos hpos))
  -- Derivative of `s ↦ exp (s * log z)` at `s = 0` equals `log z`.
  have hderiv : HasDerivAt (fun s : ℝ => Real.exp (s * Real.log z)) (Real.log z) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => s * Real.log z) (1 * Real.log z) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (Real.log z)
    have hcomp := hlin.exp
    rw [zero_mul, Real.exp_zero, one_mul, one_mul] at hcomp
    exact hcomp
  have hslope_lim :
      Tendsto (fun s : ℝ => (Real.exp (s * Real.log z) - 1) / s) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.log z)) := by
    have hs := hderiv.tendsto_slope_zero
    have heq : (fun s : ℝ => s⁻¹ • (Real.exp ((0 + s) * Real.log z) - Real.exp (0 * Real.log z))) =
        (fun s : ℝ => (Real.exp (s * Real.log z) - 1) / s) := by
      ext s
      simp [div_eq_inv_mul, smul_eq_mul]
    rw [heq] at hs
    exact hs
  have hq_lim :
      Tendsto (fun N : ℕ => (Real.exp (t N * Real.log z) - 1) / t N) atTop (𝓝 (Real.log z)) :=
    hslope_lim.comp ht_ne
  have hcoef_lim : Tendsto (fun N : ℕ => (1 : ℝ) - 2 * t N) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht0)
  have hmain_lim :
      Tendsto
        (fun N : ℕ =>
          z * (1 - ((1 : ℝ) / 3) * ((1 - 2 * t N) * ((Real.exp (t N * Real.log z) - 1) / t N))))
        atTop (𝓝 (V_inf z)) := by
    have hprod := hcoef_lim.mul hq_lim
    have hinner := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ((1 : ℝ) / 3))).mul hprod)
    have hall := (tendsto_const_nhds (x := z)).mul hinner
    simpa [V_inf] using hall
  refine hmain_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  rw [V_N_eq_exp_form hN hz_pos]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have ht_ne' : t N ≠ 0 := div_ne_zero one_ne_zero hNm1_ne
  have harg : t N * Real.log z = Real.log z / ((N : ℝ) - 1) := by
    dsimp [t]
    ring
  rw [harg]
  have hcoef_eq :
      ((1 : ℝ) / 3) * ((1 - 2 * t N) * ((Real.exp (Real.log z / ((N : ℝ) - 1)) - 1) / t N)) =
        (((N : ℝ) - 3) / 3) * (Real.exp (Real.log z / ((N : ℝ) - 1)) - 1) := by
    dsimp [t]
    field_simp [hNm1_ne]
    ring
  rw [hcoef_eq]

/-! ### Part 3: Vanishing-cost limit (`z → 0⁺`) -/

/-- **Vanishing-cost limit:** `V_inf z → 0` as `z → 0⁺`. -/
theorem tendsto_V_inf_zero :
    Tendsto V_inf (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hmul_log : Tendsto (fun z : ℝ => z * Real.log z) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (Real.continuous_mul_log.tendsto (0 : ℝ))
  have hid : Tendsto (fun z : ℝ => z) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := continuous_id.tendsto 0
  have hsub :
      Tendsto (fun z : ℝ => z - (1 / 3) * (z * Real.log z)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hid.sub (tendsto_const_nhds.mul hmul_log)
  have heq : V_inf = fun z : ℝ => z - (1 / 3) * (z * Real.log z) := by
    ext z
    unfold V_inf
    ring
  rw [heq]
  exact hsub.mono_left nhdsWithin_le_nhds

/-! ### Part 4: Derivative, continuity, and strict monotonicity on `(0, 1]` -/

/-- Derivative of `V_inf` for `z > 0`:
`V_inf'(z) = 2 / 3 - (1 / 3) * log z`. -/
theorem hasDerivAt_V_inf {z : ℝ} (hz : 0 < z) :
    HasDerivAt V_inf (2 / 3 - (1 / 3) * Real.log z) z := by
  have hlog : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log (ne_of_gt hz)
  have hfac : HasDerivAt (fun x : ℝ => 1 - (1 / 3) * Real.log x) (-(1 / 3) * z⁻¹) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hlog.const_mul ((1 : ℝ) / 3)) using 1
    ring
  have hprod :
      HasDerivAt (fun x : ℝ => x * (1 - (1 / 3) * Real.log x))
        (1 * (1 - (1 / 3) * Real.log z) + z * (-(1 / 3) * z⁻¹)) z :=
    (hasDerivAt_id z).mul hfac
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hsimp : 1 * (1 - (1 / 3) * Real.log z) + z * (-(1 / 3) * z⁻¹) =
      2 / 3 - (1 / 3) * Real.log z := by
    field_simp [hz_ne]
    ring
  rw [hsimp] at hprod
  exact hprod

/-- `V_inf` is continuous on `(0, ∞)`. -/
theorem continuousOn_V_inf_Ioi : ContinuousOn V_inf (Ioi (0 : ℝ)) := fun _ hz =>
  (hasDerivAt_V_inf hz).continuousAt.continuousWithinAt

/-- **Strict monotonicity on `(0, 1]`:** `V_inf` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_V_inf_Ioc : StrictMonoOn V_inf (Ioc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc (0 : ℝ) 1)
  · exact continuousOn_V_inf_Ioi.mono (fun _ hx => hx.1)
  · intro x hx
    rw [interior_Ioc] at hx
    have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
    rw [(hasDerivAt_V_inf hx.1).deriv]
    linarith

/-- **Strict monotonicity on `(0, 1)`.** -/
theorem strictMonoOn_V_inf_Ioo : StrictMonoOn V_inf (Ioo (0 : ℝ) 1) :=
  strictMonoOn_V_inf_Ioc.mono Ioo_subset_Ioc_self

/-! ### Part 5: Verified rational bracket for the monopoly-floor crossing `z*` -/

/-- Lower-endpoint inequality: `V_inf (221 / 1000) < 1 / 3`.
Uses the elementary Taylor lower bound `∑_{m < 6} x^m / m! ≤ exp x` at
`x = 1000 / 221 - 3 = 337 / 221 > 0`. -/
theorem V_inf_221_div_1000_lt : V_inf (221 / 1000) < 1 / 3 := by
  have hx_nn : (0 : ℝ) ≤ (337 : ℝ) / 221 := by norm_num
  have hexp_lb :
      ∑ m ∈ Finset.range 6, ((337 : ℝ) / 221) ^ m / (m.factorial : ℝ) ≤
        Real.exp ((337 : ℝ) / 221) :=
    Real.sum_le_exp_of_nonneg hx_nn 6
  have hsum_gt :
      (1000 : ℝ) / 221 <
        ∑ m ∈ Finset.range 6, ((337 : ℝ) / 221) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hgt_exp : (1000 : ℝ) / 221 < Real.exp ((337 : ℝ) / 221) :=
    lt_of_lt_of_le hsum_gt hexp_lb
  have hlog_lt : Real.log ((1000 : ℝ) / 221) < (337 : ℝ) / 221 := by
    calc
      Real.log ((1000 : ℝ) / 221)
          < Real.log (Real.exp ((337 : ℝ) / 221)) :=
            Real.log_lt_log (by norm_num) hgt_exp
      _ = (337 : ℝ) / 221 := Real.log_exp _
  have hlog_neg : -Real.log ((221 : ℝ) / 1000) = Real.log ((1000 : ℝ) / 221) := by
    rw [← Real.log_inv]
    norm_num
  unfold V_inf
  have hlog_gt : -(337 : ℝ) / 221 < Real.log ((221 : ℝ) / 1000) := by
    linarith [hlog_lt, hlog_neg]
  linarith

/-- Upper-endpoint inequality: `1 / 3 < V_inf (222 / 1000)`.
Uses `Real.exp_bound` at `y = (1000 / 222 - 3) / 2 = 167 / 222 ∈ (0, 1]` with `n = 5`,
then squares to bound `exp (167 / 111) < 1000 / 222`. -/
theorem V_inf_222_div_1000_gt : 1 / 3 < V_inf (222 / 1000) := by
  have hy_abs : |(167 : ℝ) / 222| ≤ 1 := by
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have hb := Real.exp_bound hy_abs (n := 5) (by norm_num)
  have hle_abs :
      Real.exp ((167 : ℝ) / 222) -
          ∑ m ∈ Finset.range 5, ((167 : ℝ) / 222) ^ m / (m.factorial : ℝ) ≤
        |(167 : ℝ) / 222| ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ))) :=
    (abs_le.mp hb).2
  have hexp_half_lt : Real.exp ((167 : ℝ) / 222) < 21219 / 10000 := by
    rw [abs_of_nonneg (by norm_num)] at hle_abs
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hle_abs
    norm_num at hle_abs
    linarith
  have hexp_lt : Real.exp ((167 : ℝ) / 111) < (1000 : ℝ) / 222 := by
    have hsq : Real.exp ((167 : ℝ) / 111) = Real.exp ((167 : ℝ) / 222) * Real.exp ((167 : ℝ) / 222) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsq]
    have hpos : 0 < Real.exp ((167 : ℝ) / 222) := Real.exp_pos _
    nlinarith
  have hlog_gt_pos : (167 : ℝ) / 111 < Real.log ((1000 : ℝ) / 222) := by
    calc
      (167 : ℝ) / 111 = Real.log (Real.exp ((167 : ℝ) / 111)) := (Real.log_exp _).symm
      _ < Real.log ((1000 : ℝ) / 222) := Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog_neg : -Real.log ((222 : ℝ) / 1000) = Real.log ((1000 : ℝ) / 222) := by
    rw [← Real.log_inv]
    norm_num
  unfold V_inf
  have hlog_lt : Real.log ((222 : ℝ) / 1000) < -(167 : ℝ) / 111 := by
    linarith [hlog_gt_pos, hlog_neg]
  linarith

/-! ### Part 6: Existence, uniqueness, bracket, and crossing equivalence -/

/-- **Existence and uniqueness of the Poisson monopoly-floor crossing `z*`:**
there is a unique `z* ∈ (0, 1)` with `V_inf z* = 1 / 3`, and it lies strictly
inside `(221 / 1000, 222 / 1000)` (numerically `z* ≈ 0.2219637`). -/
theorem existsUnique_zStar_poisson :
    ∃! zStar : ℝ, zStar ∈ Ioo (0 : ℝ) 1 ∧ V_inf zStar = 1 / 3 := by
  have hab : (221 : ℝ) / 1000 ≤ (222 : ℝ) / 1000 := by norm_num
  have hcont : ContinuousOn V_inf (Icc ((221 : ℝ) / 1000) ((222 : ℝ) / 1000)) :=
    continuousOn_V_inf_Ioi.mono (fun _ hx => lt_of_lt_of_le (show (0 : ℝ) < 221 / 1000 by norm_num) hx.1)
  have hmem :
      (1 : ℝ) / 3 ∈ Icc (V_inf (221 / 1000)) (V_inf (222 / 1000)) :=
    ⟨le_of_lt V_inf_221_div_1000_lt, le_of_lt V_inf_222_div_1000_gt⟩
  obtain ⟨zStar, hzIcc, hzEq⟩ := intermediate_value_Icc hab hcont hmem
  have hzIoo : zStar ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) hzIcc.1, lt_of_le_of_lt hzIcc.2 (by norm_num)⟩
  refine ⟨zStar, ⟨hzIoo, hzEq⟩, ?_⟩
  intro y ⟨hyIoo, hyEq⟩
  exact strictMonoOn_V_inf_Ioo.injOn hyIoo hzIoo (hyEq.trans hzEq.symm)

/-- **Verified bracket on any root `z* ∈ (0, 1)` with `V_inf z* = 1 / 3`:**
`221 / 1000 < z* < 222 / 1000`. -/
theorem zStar_bracket {zStar : ℝ} (hz : zStar ∈ Ioo (0 : ℝ) 1) (hEq : V_inf zStar = 1 / 3) :
    (221 : ℝ) / 1000 < zStar ∧ zStar < (222 : ℝ) / 1000 := by
  have hlo : (221 : ℝ) / 1000 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hhi : (222 : ℝ) / 1000 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  constructor
  · exact (strictMonoOn_V_inf_Ioo.lt_iff_lt hlo hz).mp (by rw [hEq]; exact V_inf_221_div_1000_lt)
  · exact (strictMonoOn_V_inf_Ioo.lt_iff_lt hz hhi).mp (by rw [hEq]; exact V_inf_222_div_1000_gt)

/-- **Crossing equivalence:** for any `z* ∈ (0, 1)` with `V_inf z* = 1 / 3` and
any `z ∈ (0, 1)`, `1 / 3 < V_inf z ↔ z* < z`. -/
theorem zStar_crossing_iff {zStar : ℝ} (hzStar : zStar ∈ Ioo (0 : ℝ) 1)
    (hEq : V_inf zStar = 1 / 3) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (1 : ℝ) / 3 < V_inf z ↔ zStar < z := by
  rw [← hEq]
  exact strictMonoOn_V_inf_Ioo.lt_iff_lt hzStar hz

/-! ### Part 7: Bundled headline theorem -/

/-- **Headline Theorem: Law III Large-`N` Poisson Limit.**
Bundles:
1. Pointwise convergence `V_N N z → V_inf z` as `N → ∞` for every `z ∈ (0, 1)`.
2. Vanishing-cost limit `V_inf z → 0` as `z → 0⁺`.
3. Strict monotonicity of `V_inf` on `(0, 1]`.
4. Existence and uniqueness of the monopoly-floor crossing `z* ∈ (0, 1)` with
   `V_inf z* = 1 / 3`, together with the verified rational bracket
   `221 / 1000 < z* < 222 / 1000` and the crossing equivalence
   `1 / 3 < V_inf z ↔ z* < z` for all `z ∈ (0, 1)`. -/
theorem lawIII_poisson_headline :
    (∀ z ∈ Ioo (0 : ℝ) 1, Tendsto (fun N : ℕ => V_N N z) atTop (𝓝 (V_inf z))) ∧
    Tendsto V_inf (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
    StrictMonoOn V_inf (Ioc (0 : ℝ) 1) ∧
    (∃ zStar : ℝ,
      zStar ∈ Ioo (0 : ℝ) 1 ∧
      V_inf zStar = 1 / 3 ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, V_inf y = 1 / 3 → y = zStar) ∧
      ((221 : ℝ) / 1000 < zStar ∧ zStar < (222 : ℝ) / 1000) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, (1 : ℝ) / 3 < V_inf z ↔ zStar < z)) := by
  obtain ⟨zStar, ⟨hzIoo, hzEq⟩, hzUniq⟩ := existsUnique_zStar_poisson
  refine ⟨fun z hz => tendsto_V_N_atTop hz, tendsto_V_inf_zero, strictMonoOn_V_inf_Ioc, ?_⟩
  refine ⟨zStar, hzIoo, hzEq, ?_, zStar_bracket hzIoo hzEq, ?_⟩
  · intro y hyIoo hyEq
    exact hzUniq y ⟨hyIoo, hyEq⟩
  · intro z hz
    exact zStar_crossing_iff hzIoo hzEq hz

end Fama.TrackD.LawIIIPoisson
