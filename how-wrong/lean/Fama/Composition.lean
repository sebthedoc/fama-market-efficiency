/-
# Theorem 3 of version 2 (Composition, not number)

Errors `ε_i = β_i f + u_i` with `E|f| < ∞`, `E[u_i | f] = 0`, `E[u_i u_j] = 0` for `i ≠ j` and
`E u_i² ≤ σ̄_u²`; capital in error `c_i` (`c_i = A w_i` under A4); net exposure
`B = ∑ c_i β_i`; noise demand `D = ∑ c_i ε_i`; `L(B) = λ E[(|B f| - K)^+]`. Then for every `K ≥ 0`

  `L(B) ≤ G ≤ L(B) + λ σ̄_u sqrt(∑ c_i²)` ( `= L(B) + λ A σ̄_u sqrt(H(w))` when `c_i = A w_i`).

No equicorrelation and no normality. The conditional mean assumption `E[u_i | f] = 0` enters in
its test-function form `E[h(f) u_i] = 0` for every measurable `h` with `|h| ≤ 1`;
`condMeanZero_of_condExp` derives this form from Mathlib's conditional expectation
`μ[u_i | σ(f)] = 0`. The lower bound is the subgradient form of the conditional Jensen
inequality used in the paper's proof; the upper bound uses that `x ↦ (|x| - K)^+` is
1-Lipschitz.
-/
import Fama.Gap

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Fama

/-- `φ_K(x) = (|x| - K)^+`. -/
noncomputable def phiK (K x : ℝ) : ℝ := max (|x| - K) 0

/-- A subgradient of `φ_K`. -/
noncomputable def subg (K x : ℝ) : ℝ := if K < x then 1 else if x < -K then -1 else 0

theorem phiK_nonneg (K x : ℝ) : 0 ≤ phiK K x := le_max_right _ _

theorem subgrad_ineq {K : ℝ} (hK : 0 ≤ K) (x y : ℝ) :
    phiK K x + subg K x * (y - x) ≤ phiK K y := by
  unfold phiK subg
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith : 0 < x), max_eq_left (by linarith)]
    exact le_max_of_le_left (by linarith [le_abs_self y])
  · rw [abs_of_neg (by linarith : x < 0), max_eq_left (by linarith)]
    exact le_max_of_le_left (by linarith [neg_abs_le y])
  · have : |x| ≤ K := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_right (by linarith)]; simp

theorem abs_subg_le (K x : ℝ) : |subg K x| ≤ 1 := by
  unfold subg; split_ifs <;> simp

theorem measurable_subg (K : ℝ) : Measurable (subg K) := by
  unfold subg
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

theorem phiK_add_le (K x y : ℝ) : phiK K (x + y) ≤ phiK K x + |y| := by
  unfold phiK
  refine max_le ?_ (by positivity)
  have := abs_add_le x y
  linarith [le_max_left (|x| - K) 0]

theorem phiK_mono {K a b : ℝ} (h : |a| ≤ |b|) : phiK K a ≤ phiK K b :=
  max_le_max (by linarith) le_rfl

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_phiK {X : Ω → ℝ} (hX : Integrable X μ) (K : ℝ) :
    Integrable (fun ω => phiK K (X ω)) μ :=
  (hX.abs.sub (integrable_const K)).pos_part

/-- `E[u | σ(f)] = 0` implies the test-function form used below. -/
theorem condMeanZero_of_condExp {f u : Ω → ℝ} (hf : Measurable f) (hu : Integrable u μ)
    (hce : μ[u | MeasurableSpace.comap f Real.measurableSpace] =ᵐ[μ] 0)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ x, |h x| ≤ 1) :
    ∫ ω, h (f ω) * u ω ∂μ = 0 := by
  have hm : MeasurableSpace.comap f Real.measurableSpace ≤ _ := hf.comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap f Real.measurableSpace]
      (fun ω => h (f ω)) :=
    (hh.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hint : Integrable (fun ω => h (f ω) * u ω) μ :=
    hu.bdd_mul (hh.comp hf).aestronglyMeasurable (.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hb (f ω))
  rw [← integral_condExp hm]
  have := condExp_mul_of_stronglyMeasurable_left (μ := μ) hsm hint hu
  change ∫ x, (μ[(fun ω => h (f ω)) * u | MeasurableSpace.comap f Real.measurableSpace]) x ∂μ = 0
  rw [integral_congr_ae this]
  have h2 : (fun ω => h (f ω)) * μ[u | MeasurableSpace.comap f Real.measurableSpace] =ᵐ[μ] 0 := by
    filter_upwards [hce] with ω hω; simp [hω]
  rw [integral_congr_ae h2]; simp

variable {N : ℕ}

/-- Hypotheses of Theorem 3. -/
structure CompositionHyp (μ : Measure Ω) (f : Ω → ℝ) (u : Fin N → Ω → ℝ) (σu : ℝ) : Prop where
  int_f : Integrable f μ
  meas_f : Measurable f
  memLp_u : ∀ i, MemLp (u i) 2 μ
  cond : ∀ i (h : ℝ → ℝ), Measurable h → (∀ x, |h x| ≤ 1) → ∫ ω, h (f ω) * u i ω ∂μ = 0
  orth : ∀ i j, i ≠ j → ∫ ω, u i ω * u j ω ∂μ = 0
  var_le : ∀ i, ∫ ω, u i ω ^ 2 ∂μ ≤ σu ^ 2
  σu_nonneg : 0 ≤ σu

/-- Noise demand `D = ∑ c_i (β_i f + u_i)`. -/
def demand (c β : Fin N → ℝ) (f : Ω → ℝ) (u : Fin N → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ i, c i * (β i * f ω + u i ω)

/-- `L(B) = λ E[(|B f| - K)^+]`. -/
noncomputable def Lfloor (μ : Measure Ω) (lam K B : ℝ) (f : Ω → ℝ) : ℝ :=
  lam * ∫ ω, phiK K (B * f ω) ∂μ

/-- `G = λ E[(|D| - K)^+]`. -/
noncomputable def gapD (μ : Measure Ω) (lam K : ℝ) (D : Ω → ℝ) : ℝ :=
  lam * ∫ ω, phiK K (D ω) ∂μ

theorem demand_eq (c β : Fin N → ℝ) (f : Ω → ℝ) (u : Fin N → Ω → ℝ) (ω : Ω) :
    demand c β f u ω = (∑ i, c i * β i) * f ω + ∑ i, c i * u i ω := by
  unfold demand
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- **Theorem 3 (Composition, not number).** `L(B) ≤ G ≤ L(B) + λ σ̄_u sqrt(∑ c_i²)`. -/
theorem theorem3 {f : Ω → ℝ} {u : Fin N → Ω → ℝ} {σu : ℝ} (h : CompositionHyp μ f u σu)
    (c β : Fin N → ℝ) {lam K : ℝ} (hlam : 0 ≤ lam) (hK : 0 ≤ K) :
    Lfloor μ lam K (∑ i, c i * β i) f ≤ gapD μ lam K (demand c β f u) ∧
    gapD μ lam K (demand c β f u)
      ≤ Lfloor μ lam K (∑ i, c i * β i) f + lam * σu * Real.sqrt (∑ i, c i ^ 2) := by
  set B := ∑ i, c i * β i
  set U : Ω → ℝ := fun ω => ∑ i, c i * u i ω
  have hUi : ∀ i, Integrable (u i) μ := fun i => (h.memLp_u i).integrable one_le_two
  have hUmem : MemLp U 2 μ := memLp_finsetSum _ fun i _ => (h.memLp_u i).const_mul (c i)
  have hU : Integrable U μ := hUmem.integrable one_le_two
  have hBf : Integrable (fun ω => B * f ω) μ := h.int_f.const_mul B
  have hD : ∀ ω, demand c β f u ω = B * f ω + U ω := demand_eq c β f u
  have hDint : Integrable (demand c β f u) μ := by
    have : demand c β f u = fun ω => B * f ω + U ω := funext hD
    rw [this]; exact hBf.add hU
  have hsg_meas : AEStronglyMeasurable (fun ω => subg K (B * f ω)) μ :=
    ((measurable_subg K).comp (measurable_const.mul h.meas_f)).aestronglyMeasurable
  have hsgU : Integrable (fun ω => subg K (B * f ω) * U ω) μ :=
    hU.bdd_mul hsg_meas (.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using abs_subg_le K (B * f ω))
  constructor
  · -- lower bound
    have hzero : ∫ ω, subg K (B * f ω) * U ω ∂μ = 0 := by
      have e : (fun ω => subg K (B * f ω) * U ω)
          = fun ω => ∑ i, c i * (subg K (B * f ω) * u i ω) := by
        funext ω; simp only [U, Finset.mul_sum]; congr 1; funext i; ring
      rw [e, integral_finsetSum _ fun i _ => (((hUi i).bdd_mul hsg_meas (.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using abs_subg_le K (B * f ω))).const_mul (c i))]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul,
        h.cond i (fun x => subg K (B * x)) ((measurable_subg K).comp (measurable_const.mul
          measurable_id)) (fun x => abs_subg_le K (B * x)), mul_zero]
    have hmono : ∫ ω, (phiK K (B * f ω) + subg K (B * f ω) * U ω) ∂μ
        ≤ ∫ ω, phiK K (demand c β f u ω) ∂μ := by
      refine integral_mono ((integrable_phiK hBf K).add hsgU) (integrable_phiK hDint K)
        fun ω => ?_
      have := subgrad_ineq hK (B * f ω) (demand c β f u ω)
      rw [hD ω] at this ⊢
      simpa using this
    rw [integral_add (integrable_phiK hBf K) hsgU, hzero, add_zero] at hmono
    exact mul_le_mul_of_nonneg_left hmono hlam
  · -- upper bound
    have h1 : ∫ ω, phiK K (demand c β f u ω) ∂μ
        ≤ ∫ ω, phiK K (B * f ω) ∂μ + ∫ ω, |U ω| ∂μ := by
      rw [← integral_add (integrable_phiK hBf K) hU.abs]
      refine integral_mono (integrable_phiK hDint K) ((integrable_phiK hBf K).add hU.abs)
        fun ω => ?_
      simp only [hD ω]; exact phiK_add_le K _ _
    have hsq : ∫ ω, U ω ^ 2 ∂μ ≤ σu ^ 2 * ∑ i, c i ^ 2 := by
      have e : (fun ω => U ω ^ 2) = fun ω => ∑ i, ∑ j, c i * c j * (u i ω * u j ω) := by
        funext ω; simp only [U, sq, Finset.sum_mul_sum]; congr 1; funext i; congr 1; funext j
        ring
      have hij : ∀ i j, Integrable (fun ω => c i * c j * (u i ω * u j ω)) μ := fun i j =>
        ((h.memLp_u i).integrable_mul (h.memLp_u j)).const_mul _
      rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
      simp_rw [integral_finsetSum _ fun j _ => hij _ j, integral_const_mul]
      have hdiag : ∀ i, ∑ j, c i * c j * ∫ ω, u i ω * u j ω ∂μ
          = c i ^ 2 * ∫ ω, u i ω ^ 2 ∂μ := by
        intro i
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [h.orth i j (Ne.symm hj), mul_zero])
          (by simp)]
        simp only [sq]
      simp_rw [hdiag, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm (σu ^ 2)]; exact mul_le_mul_of_nonneg_left (h.var_le i) (sq_nonneg _)
    have h2 : ∫ ω, |U ω| ∂μ ≤ σu * Real.sqrt (∑ i, c i ^ 2) := by
      refine (integral_abs_le_sqrt hUmem).trans ?_
      calc Real.sqrt (∫ ω, U ω ^ 2 ∂μ) ≤ Real.sqrt (σu ^ 2 * ∑ i, c i ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = σu * Real.sqrt (∑ i, c i ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.σu_nonneg]
    unfold gapD Lfloor
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam, mul_le_mul_of_nonneg_left h2 hlam]

/-- **Theorem 3, first consequence**: no population with net exposure `B` is δ-efficient when
`δ < L(B)`, whatever `N`, the weights and the idiosyncratic parts. -/
theorem theorem3_no_eff {f : Ω → ℝ} {u : Fin N → Ω → ℝ} {σu : ℝ} (h : CompositionHyp μ f u σu)
    (c β : Fin N → ℝ) {lam K δ : ℝ} (hlam : 0 ≤ lam) (hK : 0 ≤ K)
    (hδ : δ < Lfloor μ lam K (∑ i, c i * β i) f) :
    δ < gapD μ lam K (demand c β f u) :=
  lt_of_lt_of_le hδ (theorem3 h c β hlam hK).1

/-- With `c_i = A w_i`, `sqrt(∑ c_i²) = A sqrt(H(w))`. -/
theorem sqrt_sum_capital {A : ℝ} (hA : 0 ≤ A) (w : Fin N → ℝ) :
    Real.sqrt (∑ i, (A * w i) ^ 2) = A * Real.sqrt (herf w) := by
  unfold herf
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]

/-- **Theorem 3, second consequence**: with `c_i = A w_i`, `H(w) ≤ 1/n`, `δ > L(B)` and
`n ≥ (λ A σ̄_u)² / (δ - L(B))²`, the population is δ-efficient. -/
theorem theorem3_eff {f : Ω → ℝ} {u : Fin N → Ω → ℝ} {σu : ℝ} (h : CompositionHyp μ f u σu)
    (w β : Fin N → ℝ) {A lam K δ : ℝ} (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hK : 0 ≤ K) {n : ℕ}
    (hn : 0 < n) (hH : herf w ≤ 1 / n)
    (hδ : Lfloor μ lam K (∑ i, A * w i * β i) f < δ)
    (hnbig : (lam * A * σu) ^ 2 / (δ - Lfloor μ lam K (∑ i, A * w i * β i) f) ^ 2 ≤ n) :
    gapD μ lam K (demand (fun i => A * w i) β f u) ≤ δ := by
  set L := Lfloor μ lam K (∑ i, A * w i * β i) f
  have hup := (theorem3 h (fun i => A * w i) β hlam hK).2
  rw [sqrt_sum_capital hA] at hup
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hgap : 0 < δ - L := by linarith
  have hc : 0 ≤ lam * A * σu := by have := h.σu_nonneg; positivity
  -- `sqrt H ≤ (δ - L) / (λ A σ̄_u)` when `λ A σ̄_u > 0`
  have key : lam * σu * (A * Real.sqrt (herf w)) ≤ δ - L := by
    rcases hc.eq_or_lt with h0 | hpos
    · have : lam * σu * (A * Real.sqrt (herf w)) = (lam * A * σu) * Real.sqrt (herf w) := by
        ring
      rw [this, ← h0, zero_mul]; exact hgap.le
    · have h1 : herf w ≤ ((δ - L) / (lam * A * σu)) ^ 2 := by
        refine hH.trans ?_
        rw [div_pow, one_div_le hnR (by positivity), one_div_div]
        exact hnbig
      have h2 : Real.sqrt (herf w) ≤ (δ - L) / (lam * A * σu) := by
        rw [← Real.sqrt_sq (div_pos hgap hpos).le]; exact Real.sqrt_le_sqrt h1
      calc lam * σu * (A * Real.sqrt (herf w)) = (lam * A * σu) * Real.sqrt (herf w) := by ring
        _ ≤ (lam * A * σu) * ((δ - L) / (lam * A * σu)) := mul_le_mul_of_nonneg_left h2 hc
        _ = δ - L := by
          rw [mul_div_assoc', mul_comm (lam * A * σu) (δ - L), mul_div_assoc, div_self hpos.ne',
            mul_one]
  have hB : (∑ i, (fun i => A * w i) i * β i) = ∑ i, A * w i * β i := rfl
  rw [hB] at hup
  linarith

/-- **`L` is nondecreasing in `|B|`.** -/
theorem Lfloor_mono {f : Ω → ℝ} (hf : Integrable f μ) {lam K B B' : ℝ} (hlam : 0 ≤ lam)
    (hB : |B| ≤ |B'|) : Lfloor μ lam K B f ≤ Lfloor μ lam K B' f := by
  unfold Lfloor
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_phiK (hf.const_mul B) K)
    (integrable_phiK (hf.const_mul B') K) fun ω => phiK_mono ?_) hlam
  rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hB (abs_nonneg _)

/-- With `c_i = A w_i` the gap of Theorem 3 is the population gap of Definition 1. -/
theorem gapD_eq_gapOf (w β : Fin N → ℝ) (f : Ω → ℝ) (u : Fin N → Ω → ℝ) {A lam K : ℝ}
    (hA : 0 ≤ A) :
    gapD μ lam K (demand (fun i => A * w i) β f u) = gapOf μ lam A K (agg w (factorErr β f u)) := by
  unfold gapD gapOf phiK demand agg factorErr
  congr 1; congr 1; funext ω
  rw [← abs_of_nonneg hA, ← abs_mul, Finset.mul_sum, abs_of_nonneg hA]
  simp_rw [mul_assoc]

end Fama
