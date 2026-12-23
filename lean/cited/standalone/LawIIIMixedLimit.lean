/-
# Track D4: Law III N = 2 Observed-Entry Mixed-Equilibrium Limit

Standalone end-to-end Lean 4 prototype formalizing the symmetric two-insider
observed-entry game and its market-efficiency (expected posterior variance)
consequences.

## Economic primitives
- Prior variance `Σ₀ > 0`.
- Entry cost `k` with `0 < k < Gmax`.
- Symmetric gross trading payoffs conditional on the number of entrants:
  - `m = 1` (monopoly): `π₁ = Gmax > 0`, posterior variance `V₁ = Σ₀ / 3`.
  - `m = 2` (duopoly): `π₂ = 0` (Bertrand/competitive dissipation), posterior variance `V₂ = 0`.
  - `m = 0` (no entry): payoff `0`, posterior variance `V₀ = Σ₀`.
- Entry-cost ratio `z = k / Gmax ∈ (0, 1)`.

## Main results
1. For any general 2-player symmetric entry game with `π₂ < k < π₁`, there is a
   **unique** symmetric Nash equilibrium on `[0, 1]`: `p* = (π₁ - k) / (π₁ - π₂) ∈ (0, 1)`.
   Neither pure profile `p = 0` nor `p = 1` is a symmetric Nash equilibrium.
2. Specializing to the observed-entry game (`π₁ = Gmax`, `π₂ = 0`), the unique
   symmetric Nash equilibrium is `p* = 1 - z`.
3. The normalized expected posterior variance equals `(z² + 2z) / 3`.
4. It strictly exceeds the monopoly floor `1/3` iff `√2 - 1 < z`, and is strictly
   below `1` for all `z ∈ (0, 1)`.
5. At `z = 1/2`, the normalized expected posterior variance is exactly `5/12`.
6. As `z → 0⁺`, the normalized expected posterior variance tends to `0`.
7. The variance function `z ↦ (z² + 2z) / 3` is strictly increasing on `[0, 1]`.

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe`.
-/
import Mathlib

namespace Fama.TrackD.LawIIIMixedLimit

open Set Filter Topology

/-! ### Part 1: General symmetric 2-player entry game -/

/-- Primitives of a symmetric two-player binary entry game where entering
incurs fixed cost `k` and yields gross payoff `π₁` alone or `π₂` with the
other player also entering. -/
structure SymEntryGame where
  π₁ : ℝ
  π₂ : ℝ
  k : ℝ
  hπ₂_lt_k : π₂ < k
  hk_lt_π₁ : k < π₁

namespace SymEntryGame

/-- Expected net payoff to a player choosing entry probability `q` when the
opponent chooses entry probability `p`. -/
def expectedPayoff (g : SymEntryGame) (p q : ℝ) : ℝ :=
  q * (p * g.π₂ + (1 - p) * g.π₁ - g.k)

/-- Best-response symmetric Nash equilibrium predicate on `[0, 1]`. -/
def IsSymEntryNE (g : SymEntryGame) (p : ℝ) : Prop :=
  p ∈ Icc (0 : ℝ) 1 ∧ ∀ q ∈ Icc (0 : ℝ) 1, g.expectedPayoff p q ≤ g.expectedPayoff p p

/-- Interior (mixed) symmetric Nash equilibrium predicate on `(0, 1)`. -/
def IsInteriorSymEntryNE (g : SymEntryGame) (p : ℝ) : Prop :=
  p ∈ Ioo (0 : ℝ) 1 ∧ ∀ q ∈ Icc (0 : ℝ) 1, g.expectedPayoff p q ≤ g.expectedPayoff p p

/-- Closed-form unique mixed entry probability `p* = (π₁ - k) / (π₁ - π₂)`. -/
noncomputable def pStar (g : SymEntryGame) : ℝ :=
  (g.π₁ - g.k) / (g.π₁ - g.π₂)

lemma denom_pos (g : SymEntryGame) : 0 < g.π₁ - g.π₂ :=
  sub_pos.mpr (lt_trans g.hπ₂_lt_k g.hk_lt_π₁)

lemma pStar_mem_Ioo (g : SymEntryGame) : g.pStar ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < g.π₁ - g.π₂ := g.denom_pos
  constructor
  · exact div_pos (sub_pos.mpr g.hk_lt_π₁) hd
  · rw [pStar, div_lt_one hd]
    linarith [g.hπ₂_lt_k]

/-- Indifference condition holds if and only if `p = pStar`. -/
lemma indiff_iff_eq_pStar (g : SymEntryGame) (p : ℝ) :
    p * g.π₂ + (1 - p) * g.π₁ = g.k ↔ p = g.pStar := by
  have hd : g.π₁ - g.π₂ ≠ 0 := ne_of_gt g.denom_pos
  rw [pStar, eq_div_iff hd]
  constructor <;> intro h <;> linarith

/-- An interior strategy profile is a symmetric NE iff the indifference
condition holds. -/
theorem isInteriorSymEntryNE_iff_indiff (g : SymEntryGame) (p : ℝ) :
    g.IsInteriorSymEntryNE p ↔
      p ∈ Ioo (0 : ℝ) 1 ∧ p * g.π₂ + (1 - p) * g.π₁ = g.k := by
  constructor
  · rintro ⟨hp, hbr⟩
    refine ⟨hp, ?_⟩
    set m : ℝ := p * g.π₂ + (1 - p) * g.π₁ - g.k
    have h0 : g.expectedPayoff p 0 ≤ g.expectedPayoff p p :=
      hbr 0 ⟨le_rfl, zero_le_one⟩
    have h1 : g.expectedPayoff p 1 ≤ g.expectedPayoff p p :=
      hbr 1 ⟨zero_le_one, le_rfl⟩
    simp only [expectedPayoff, zero_mul, one_mul] at h0 h1
    have hle : m ≤ 0 := by
      have : (1 - p) * m ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right this (sub_pos.mpr hp.2)
    have hge : 0 ≤ m := by
      exact nonneg_of_mul_nonneg_right h0 hp.1
    linarith
  · rintro ⟨hp, hind⟩
    refine ⟨hp, ?_⟩
    intro q _
    have hm : p * g.π₂ + (1 - p) * g.π₁ - g.k = 0 := sub_eq_zero.mpr hind
    simp [expectedPayoff, hm]

/-- Neither pure profile `p = 0` nor `p = 1` is a symmetric Nash equilibrium. -/
theorem zero_not_isSymEntryNE (g : SymEntryGame) : ¬ g.IsSymEntryNE 0 := by
  rintro ⟨_, hbr⟩
  have h1 := hbr 1 ⟨zero_le_one, le_rfl⟩
  simp only [expectedPayoff, zero_mul, one_mul, sub_zero] at h1
  linarith [g.hk_lt_π₁]

theorem one_not_isSymEntryNE (g : SymEntryGame) : ¬ g.IsSymEntryNE 1 := by
  rintro ⟨_, hbr⟩
  have h0 := hbr 0 ⟨le_rfl, zero_le_one⟩
  simp only [expectedPayoff, zero_mul, one_mul, sub_self] at h0
  linarith [g.hπ₂_lt_k]

/-- **Uniqueness of symmetric Nash equilibrium on `[0, 1]`.**
Every symmetric Nash equilibrium equals `p* = (π₁ - k) / (π₁ - π₂)`, and `p*`
itself is an interior symmetric Nash equilibrium. -/
theorem existsUnique_isSymEntryNE (g : SymEntryGame) :
    ∃! p, g.IsSymEntryNE p := by
  refine ⟨g.pStar, ?_, ?_⟩
  · have hmem : g.pStar ∈ Ioo (0 : ℝ) 1 := g.pStar_mem_Ioo
    have hind : g.pStar * g.π₂ + (1 - g.pStar) * g.π₁ = g.k :=
      (g.indiff_iff_eq_pStar g.pStar).mpr rfl
    have hint : g.IsInteriorSymEntryNE g.pStar :=
      (g.isInteriorSymEntryNE_iff_indiff g.pStar).mpr ⟨hmem, hind⟩
    exact ⟨⟨le_of_lt hmem.1, le_of_lt hmem.2⟩, hint.2⟩
  · intro p ⟨hp, hbr⟩
    have hp0 : p ≠ 0 := fun h => g.zero_not_isSymEntryNE (h ▸ ⟨hp, hbr⟩)
    have hp1 : p ≠ 1 := fun h => g.one_not_isSymEntryNE (h ▸ ⟨hp, hbr⟩)
    have hmem : p ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0), lt_of_le_of_ne hp.2 hp1⟩
    have hind : p * g.π₂ + (1 - p) * g.π₁ = g.k :=
      ((g.isInteriorSymEntryNE_iff_indiff p).mp ⟨hmem, hbr⟩).2
    exact (g.indiff_iff_eq_pStar p).mp hind

end SymEntryGame

/-! ### Part 2: Law III N = 2 observed-entry game and expected variance -/

/-- Primitives of the N = 2 observed-entry game with competitive duopoly
dissipation (`π₂ = 0`, `V₂ = 0`) and monopoly benchmark (`π₁ = Gmax`,
`V₁ = Σ₀ / 3`). -/
structure ObservedEntryGame where
  Sigma0 : ℝ
  Gmax : ℝ
  k : ℝ
  hSigma0_pos : 0 < Sigma0
  hGmax_pos : 0 < Gmax
  hk_pos : 0 < k
  hk_lt_Gmax : k < Gmax

namespace ObservedEntryGame

/-- Induced symmetric 2-player entry game (`π₁ = Gmax`, `π₂ = 0`). -/
def toSymEntryGame (g : ObservedEntryGame) : SymEntryGame where
  π₁ := g.Gmax
  π₂ := 0
  k := g.k
  hπ₂_lt_k := g.hk_pos
  hk_lt_π₁ := g.hk_lt_Gmax

/-- Entry-cost ratio `z = k / Gmax`. -/
noncomputable def z (g : ObservedEntryGame) : ℝ :=
  g.k / g.Gmax

lemma z_mem_Ioo (g : ObservedEntryGame) : g.z ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos g.hk_pos g.hGmax_pos, (div_lt_one g.hGmax_pos).mpr g.hk_lt_Gmax⟩

/-- Equilibrium mixed entry probability `p* = 1 - z`. -/
noncomputable def pStar (g : ObservedEntryGame) : ℝ :=
  1 - g.z

lemma toSymEntryGame_pStar_eq (g : ObservedEntryGame) :
    g.toSymEntryGame.pStar = g.pStar := by
  have hG : g.Gmax ≠ 0 := ne_of_gt g.hGmax_pos
  simp [SymEntryGame.pStar, toSymEntryGame, pStar, z]
  field_simp [hG]

/-- Conditional posterior variance given `m ∈ {0, 1, 2}` entrants. -/
noncomputable def V0 (g : ObservedEntryGame) : ℝ := g.Sigma0
noncomputable def V1 (g : ObservedEntryGame) : ℝ := g.Sigma0 / 3
noncomputable def V2 (_g : ObservedEntryGame) : ℝ := 0

/-- Binomial entry-count probabilities sum to `1` for any `p`. -/
lemma entry_probs_sum_one (p : ℝ) :
    (1 - p) ^ 2 + 2 * p * (1 - p) + p ^ 2 = 1 := by ring

/-- Expected posterior variance under symmetric independent entry probability `p`. -/
noncomputable def Vbar (g : ObservedEntryGame) (p : ℝ) : ℝ :=
  (1 - p) ^ 2 * g.V0 + 2 * p * (1 - p) * g.V1 + p ^ 2 * g.V2

/-- Normalized expected posterior variance `V̄ / Sigma0`. -/
noncomputable def normVbar (g : ObservedEntryGame) (p : ℝ) : ℝ :=
  g.Vbar p / g.Sigma0

/-- Closed-form normalized variance function `f(z) = (z² + 2z) / 3`. -/
noncomputable def normVarFn (z : ℝ) : ℝ :=
  (z ^ 2 + 2 * z) / 3

/-- Unique symmetric Nash equilibrium of the observed-entry game is `p* = 1 - z`. -/
theorem existsUnique_ne_eq_one_sub_z (g : ObservedEntryGame) :
    g.toSymEntryGame.IsSymEntryNE g.pStar ∧
      ∀ p, g.toSymEntryGame.IsSymEntryNE p → p = g.pStar := by
  obtain ⟨p, hp, huniq⟩ := g.toSymEntryGame.existsUnique_isSymEntryNE
  have heq : p = g.pStar := by
    rw [← g.toSymEntryGame_pStar_eq]
    exact (huniq g.toSymEntryGame.pStar ⟨⟨le_of_lt g.toSymEntryGame.pStar_mem_Ioo.1,
      le_of_lt g.toSymEntryGame.pStar_mem_Ioo.2⟩,
      ((g.toSymEntryGame.isInteriorSymEntryNE_iff_indiff g.toSymEntryGame.pStar).mpr
        ⟨g.toSymEntryGame.pStar_mem_Ioo,
          (g.toSymEntryGame.indiff_iff_eq_pStar _).mpr rfl⟩).2⟩).symm
  refine ⟨heq ▸ hp, ?_⟩
  intro q hq
  rw [huniq q hq, heq]

/-- **Exact normalized expected posterior variance at equilibrium.**
`V̄(p*) / Σ₀ = (z² + 2z) / 3`. -/
theorem normVbar_pStar_eq (g : ObservedEntryGame) :
    g.normVbar g.pStar = normVarFn g.z := by
  have hS : g.Sigma0 ≠ 0 := ne_of_gt g.hSigma0_pos
  unfold normVbar Vbar V0 V1 V2 pStar normVarFn
  field_simp [hS]
  ring

/-- Normalized variance strictly exceeds the monopoly floor `1/3`
if and only if `z > √2 - 1`. -/
theorem normVarFn_gt_one_third_iff {z : ℝ} (hz : 0 ≤ z) :
    (1 : ℝ) / 3 < normVarFn z ↔ Real.sqrt 2 - 1 < z := by
  unfold normVarFn
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos_z1 : 0 < z + 1 := by linarith
  have hpos_s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h2 : 2 < (z + 1) ^ 2 := by nlinarith
    have h3 : Real.sqrt 2 < z + 1 := by nlinarith [hsq, hpos_z1, hpos_s2]
    linarith
  · intro h
    have h3 : Real.sqrt 2 < z + 1 := by linarith
    have h2 : 2 < (z + 1) ^ 2 := by nlinarith [hsq, hpos_z1, hpos_s2]
    nlinarith

/-- Equilibrium normalized variance strictly exceeds the monopoly floor `1/3`
if and only if `z ∈ (√2 - 1, 1)`. -/
theorem normVbar_gt_monopoly_floor_iff (g : ObservedEntryGame) :
    (1 : ℝ) / 3 < g.normVbar g.pStar ↔ Real.sqrt 2 - 1 < g.z := by
  rw [g.normVbar_pStar_eq]
  exact normVarFn_gt_one_third_iff (le_of_lt g.z_mem_Ioo.1)

/-- Equilibrium normalized variance is strictly below `1` (the no-entry prior variance). -/
theorem normVbar_lt_one (g : ObservedEntryGame) :
    g.normVbar g.pStar < 1 := by
  rw [g.normVbar_pStar_eq]
  unfold normVarFn
  have ⟨hz0, hz1⟩ := g.z_mem_Ioo
  nlinarith

/-- Exact numerical evaluation at `z = 1/2`: `V̄ / Σ₀ = 5/12`. -/
theorem normVarFn_half : normVarFn (1 / 2) = 5 / 12 := by
  unfold normVarFn
  norm_num

theorem normVbar_at_half (g : ObservedEntryGame) (hz : g.z = 1 / 2) :
    g.normVbar g.pStar = 5 / 12 := by
  rw [g.normVbar_pStar_eq, hz, normVarFn_half]

/-- `5/12` strictly exceeds the monopoly floor `1/3`. -/
theorem five_twelfths_gt_one_third : (1 : ℝ) / 3 < 5 / 12 := by norm_num

/-- Strict monotonicity of `z ↦ (z² + 2z) / 3` on `[0, 1]`. -/
theorem normVarFn_strictMonoOn : StrictMonoOn normVarFn (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  unfold normVarFn
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : 0 < a + b + 2 := by linarith [ha.1, hb.1]
  have hdiff : (b ^ 2 + 2 * b) / 3 - (a ^ 2 + 2 * a) / 3 = (b - a) * (a + b + 2) / 3 := by
    ring
  linarith [div_pos (mul_pos h1 h2) (show (0 : ℝ) < 3 by norm_num)]

/-- **Vanishing-cost limit (`z → 0⁺`).**
As `z → 0⁺`, the normalized expected posterior variance `(z² + 2z) / 3 → 0`. -/
theorem tendsto_normVarFn_zero :
    Tendsto normVarFn (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous normVarFn := by
    unfold normVarFn
    fun_prop
  have h0 : normVarFn 0 = 0 := by unfold normVarFn; norm_num
  have ht : Tendsto normVarFn (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [h0] using hcont.tendsto 0
  exact ht.mono_left nhdsWithin_le_nhds

/-- Parametric vanishing-cost limit for fixed `Σ₀ > 0` and `Gmax > 0` as `k → 0⁺`. -/
theorem tendsto_normVarFn_cost_zero {Gmax : ℝ} (_hG : 0 < Gmax) :
    Tendsto (fun k : ℝ => normVarFn (k / Gmax)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous (fun k : ℝ => normVarFn (k / Gmax)) := by
    unfold normVarFn
    fun_prop
  have h0 : normVarFn 0 = 0 := by unfold normVarFn; norm_num
  have ht : Tendsto (fun k : ℝ => normVarFn (k / Gmax)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have := hcont.tendsto 0
    simpa [h0] using this
  exact ht.mono_left nhdsWithin_le_nhds

/-- **Headline Theorem: Law III N = 2 Observed-Entry Mixed-Equilibrium Limit.**
Combines equilibrium uniqueness, exact normalized variance formula, monopoly-floor
crossing threshold `√2 - 1`, strict bound below prior variance `1`, evaluation
at `z = 1/2`, and the vanishing-cost limit `z → 0⁺`. -/
theorem lawIII_n2_observed_entry_headline (g : ObservedEntryGame) :
    g.toSymEntryGame.IsSymEntryNE g.pStar ∧
    (∀ p, g.toSymEntryGame.IsSymEntryNE p → p = g.pStar) ∧
    g.normVbar g.pStar = (g.z ^ 2 + 2 * g.z) / 3 ∧
    ((1 : ℝ) / 3 < g.normVbar g.pStar ↔ Real.sqrt 2 - 1 < g.z) ∧
    g.normVbar g.pStar < 1 ∧
    (g.z = 1 / 2 → g.normVbar g.pStar = 5 / 12) ∧
    Tendsto normVarFn (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨hne, huniq⟩ := g.existsUnique_ne_eq_one_sub_z
  exact ⟨hne, huniq, g.normVbar_pStar_eq, g.normVbar_gt_monopoly_floor_iff,
    g.normVbar_lt_one, g.normVbar_at_half, tendsto_normVarFn_zero⟩

end ObservedEntryGame

end Fama.TrackD.LawIIIMixedLimit
