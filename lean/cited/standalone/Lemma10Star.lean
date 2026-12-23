/-
# Wave 8 OP-2.1: Lemma 10* (L² Cauchy–Schwarz, Minkowski, and Conditional Tower Property)

Standalone Lean 4 formalization of Lemma 10* (the rigorous flow-bridge lemma)
using pure `L²` Cauchy–Schwarz, Minkowski's triangle inequality, and the
conditional-expectation tower property:

1. **Abstract Real Inner-Product / `L²` Hilbert-Space Version:**
   For any real inner product space `H` (in particular, `MeasureTheory.Lp ℝ 2 μ`):
   - Minkowski triangle inequality for heterogeneous informed-trader flows
     `θ_i = τ_i • δ_i` (`τ_i ≥ 0`):
     `‖∑ i, τ i • δ i‖ ≤ ∑ i, τ i * ‖δ i‖` (`hilbert_minkowski_flow`),
   - Squared inner-product Cauchy–Schwarz flow-variance bound:
     `⟪∑ i, τ i • δ i, ∑ i, τ i • δ i⟫_ℝ ≤ (∑ i, τ i * √⟪δ i, δ i⟫_ℝ)²`
     (`hilbert_cs_flow_var_bound`),
   - Uniform signal-variance bound (`⟪δ i, δ i⟫_ℝ ≤ V`):
     `⟪∑ i, τ i • δ i, ∑ i, τ i • δ i⟫_ℝ ≤ (∑ i, τ i)² * V`
     (`hilbert_uniform_flow_var_bound`),
   - Direct instantiation for `MeasureTheory.Lp ℝ 2 μ` (`lp_flow_var_bound`).

2. **Finite-State / Finite-Partition Conditional-Expectation Tower Property:**
   Given a finite state space `Ω`, probability weights `π ≥ 0` summing to `1`,
   and a measurable partition map `G : Ω → Κ`:
   - `condExpG G π X ω`: conditional expectation `E[X | G]` evaluated at `ω`,
   - Tower property: `E[E[X | G]] = E[X]` (`condExpG_tower`),
   - Orthogonality: `E[(X - E[X | G]) · E[Y | G]] = 0` (`condExpG_orthogonality`),
   - Pull-out property for `G`-measurable factors (`condExpG_pull_out`),
   - Conditional Cauchy–Schwarz:
     `(E[X · Y | G])² ≤ E[X² | G] · E[Y² | G]` (`condExpG_cauchy_schwarz`),
   - Conditional Minkowski:
     `√(E[(∑ i, X i)² | G]) ≤ ∑ i, √(E[(X i)² | G])` (`condExpG_minkowski`),
   - Lemma 10* conditional flow-information bound:
     `M_flow(G) = E[(∑ i, τ_i · δ_i)² | G] / σ_z² ≤ (∑ i, √(E[τ_i² · δ_i² | G]))² / σ_z²`
     (`lemma10_star_cond_flow_bound`),
   - Conditional independence / constant-tolerance bound and tower-property
     aggregation:
     `E[M_flow(G)] ≤ E[(∑ i, T_i(G))² · V(G)] / σ_z²`
     (`lemma10_star_uncond_tower_bound`),
   - Sharp `G`-measurable tolerance + `max_i δ_i²` bound:
     `E[(∑ i, τ_i · δ_i)²] / σ_z² ≤ E[(∑ i, τ_i)² · max_i δ_i²] / σ_z²`
     (`lemma10_star_max_signal_bound`) and factored form under non-positive
     covariance (`lemma10_star_max_signal_cov_bound`).

3. **General Mathlib `MeasureTheory.condExp` Tower-Property Helper:**
   Exact helper lemma `measure_integral_condExp_tower` wrapping
   `MeasureTheory.integral_condExp`.

4. **Bundled Headline Theorem (`lemma10_star_headline`).**

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`, or `extern`.
-/
import Mathlib

namespace Fama.TrackD.Lemma10Star

open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Abstract Real Inner-Product / `L²` Hilbert-Space Version -/

/-- Minkowski triangle inequality in any real inner product space for
non-negatively weighted informed-trader flows `θ_i = τ_i • δ_i`. -/
theorem hilbert_minkowski_flow {H ι : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    (τ : ι → ℝ) (δ : ι → H) (hτ : ∀ i, 0 ≤ τ i) :
    ‖∑ i, τ i • δ i‖ ≤ ∑ i, τ i * ‖δ i‖ := by
  calc
    ‖∑ i, τ i • δ i‖ ≤ ∑ i, ‖τ i • δ i‖ := norm_sum_le _ _
    _ = ∑ i, τ i * ‖δ i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (hτ i)]

/-- Squared Minkowski / Cauchy–Schwarz flow-variance bound in any real inner
product space:
`⟪∑ i, τ i • δ i, ∑ i, τ i • δ i⟫_ℝ ≤ (∑ i, τ i * √⟪δ i, δ i⟫_ℝ)²`. -/
theorem hilbert_cs_flow_var_bound {H ι : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    (τ : ι → ℝ) (δ : ι → H) (hτ : ∀ i, 0 ≤ τ i) :
    inner ℝ (∑ i, τ i • δ i) (∑ i, τ i • δ i) ≤
      (∑ i, τ i * Real.sqrt (inner ℝ (δ i) (δ i))) ^ 2 := by
  have hnorm := hilbert_minkowski_flow τ δ hτ
  have hsq : ‖∑ i, τ i • δ i‖ ^ 2 ≤ (∑ i, τ i * ‖δ i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [← real_inner_self_eq_norm_sq] at hsq
  have hrhs : (∑ i, τ i * ‖δ i‖) = ∑ i, τ i * Real.sqrt (inner ℝ (δ i) (δ i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_eq_sqrt_real_inner]
  rw [hrhs] at hsq
  exact hsq

/-- Uniform signal-variance bound in any real inner product space: if
`⟪δ i, δ i⟫_ℝ ≤ V` for all `i` (with `0 ≤ V` and `0 ≤ τ i`), then
`⟪∑ i, τ i • δ i, ∑ i, τ i • δ i⟫_ℝ ≤ (∑ i, τ i)² * V`. -/
theorem hilbert_uniform_flow_var_bound {H ι : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
    (τ : ι → ℝ) (δ : ι → H) {V : ℝ}
    (hτ : ∀ i, 0 ≤ τ i) (hV : 0 ≤ V)
    (hδ : ∀ i, inner ℝ (δ i) (δ i) ≤ V) :
    inner ℝ (∑ i, τ i • δ i) (∑ i, τ i • δ i) ≤ (∑ i, τ i) ^ 2 * V := by
  have h1 := hilbert_cs_flow_var_bound τ δ hτ
  have hsum_le : ∑ i, τ i * Real.sqrt (inner ℝ (δ i) (δ i)) ≤ (∑ i, τ i) * Real.sqrt V := by
    calc
      ∑ i, τ i * Real.sqrt (inner ℝ (δ i) (δ i))
          ≤ ∑ i, τ i * Real.sqrt V := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hδ i)) (hτ i)
      _ = (∑ i, τ i) * Real.sqrt V := (Finset.sum_mul _ _ _).symm
  have hnonneg : 0 ≤ ∑ i, τ i * Real.sqrt (inner ℝ (δ i) (δ i)) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hτ i) (Real.sqrt_nonneg _))
  have hsq : (∑ i, τ i * Real.sqrt (inner ℝ (δ i) (δ i))) ^ 2 ≤ ((∑ i, τ i) * Real.sqrt V) ^ 2 :=
    pow_le_pow_left₀ hnonneg hsum_le 2
  calc
    inner ℝ (∑ i, τ i • δ i) (∑ i, τ i • δ i)
        ≤ (∑ i, τ i * Real.sqrt (inner ℝ (δ i) (δ i))) ^ 2 := h1
    _ ≤ ((∑ i, τ i) * Real.sqrt V) ^ 2 := hsq
    _ = (∑ i, τ i) ^ 2 * Real.sqrt V ^ 2 := by ring
    _ = (∑ i, τ i) ^ 2 * V := by rw [Real.sq_sqrt hV]

/-- Direct instantiation of Lemma 10* on `MeasureTheory.Lp ℝ 2 μ`. -/
theorem lp_flow_var_bound {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) [Fintype ι]
    (τ : ι → ℝ) (δ : ι → MeasureTheory.Lp ℝ 2 μ) {V : ℝ}
    (hτ : ∀ i, 0 ≤ τ i) (hV : 0 ≤ V)
    (hδ : ∀ i, inner ℝ (δ i) (δ i) ≤ V) :
    inner ℝ (∑ i, τ i • δ i) (∑ i, τ i • δ i) ≤ (∑ i, τ i) ^ 2 * V :=
  hilbert_uniform_flow_var_bound τ δ hτ hV hδ

/-! ### Part 2: Finite-State / Finite-Partition Conditional Expectation -/

/-- Finite-state expectation with weights `π`. -/
noncomputable def finExpect {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ ω, π ω * X ω

/-- Finite-state probability weight predicate. -/
def IsProbWeight {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ π ω) ∧ ∑ ω, π ω = 1

/-- Finite-state covariance `Cov(X, Y) = E[X · Y] - E[X] · E[Y]`. -/
noncomputable def finCov {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (X Y : Ω → ℝ) : ℝ :=
  finExpect π (fun ω => X ω * Y ω) - finExpect π X * finExpect π Y

/-- Probability mass of the fiber `G⁻¹({k})`. -/
noncomputable def fiberProb {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (k : Κ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => G ω = k), π ω

/-- Conditional expectation `E[X | G = k]`, taking value `0` on null fibers. -/
noncomputable def condExpAt {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X : Ω → ℝ) (k : Κ) : ℝ :=
  if fiberProb G π k = 0 then 0
  else (∑ ω ∈ Finset.univ.filter (fun ω => G ω = k), π ω * X ω) / fiberProb G π k

/-- Per-state conditional expectation `E[X | G](ω) := E[X | G = G(ω)]`. -/
noncomputable def condExpG {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  condExpAt G π X (G ω)

/-- Conditional flow-information density `M_flow(G)(ω) = E[(∑ i, τ_i δ_i)² | G](ω) / σ_z²`. -/
noncomputable def condFlowInfo {Ω Κ ι : Type*} [Fintype Ω] [DecidableEq Κ] [Fintype ι]
    (G : Ω → Κ) (π : Ω → ℝ) (τ δ : ι → Ω → ℝ) (σ_z : ℝ) (ω : Ω) : ℝ :=
  condExpG G π (fun ω' => (∑ i, τ i ω' * δ i ω') ^ 2) ω / σ_z ^ 2

private theorem fiberProb_nonneg {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (k : Κ) :
    0 ≤ fiberProb G π k :=
  Finset.sum_nonneg (fun ω _ => hπ ω)

private theorem fiberProb_mul_condExpAt {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (k : Κ) :
    fiberProb G π k * condExpAt G π X k =
      ∑ ω ∈ Finset.univ.filter (fun ω => G ω = k), π ω * X ω := by
  unfold condExpAt
  by_cases h0 : fiberProb G π k = 0
  · rw [ite_eq_left h0, h0, zero_mul]
    have hzero : ∀ ω ∈ Finset.univ.filter (fun ω => G ω = k), π ω = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hπ ω)).mp h0
    symm
    apply Finset.sum_eq_zero
    intro ω hω
    rw [hzero ω hω, zero_mul]
  · rw [ite_eq_right h0]
    exact mul_div_cancel₀ _ h0

/-- Non-negativity of `condExpG`. -/
theorem condExpG_nonneg {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X : Ω → ℝ)
    (hπ : ∀ ω, 0 ≤ π ω) (hX : ∀ ω, 0 ≤ X ω) (ω : Ω) :
    0 ≤ condExpG G π X ω := by
  unfold condExpG condExpAt
  by_cases h0 : fiberProb G π (G ω) = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    exact div_nonneg
      (Finset.sum_nonneg (fun ω' _ => mul_nonneg (hπ ω') (hX ω')))
      (fiberProb_nonneg G π hπ (G ω))

/-- Monotonicity of `condExpG`. -/
theorem condExpG_mono {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X Y : Ω → ℝ)
    (hπ : ∀ ω, 0 ≤ π ω) (hXY : ∀ ω, X ω ≤ Y ω) (ω : Ω) :
    condExpG G π X ω ≤ condExpG G π Y ω := by
  unfold condExpG condExpAt
  by_cases h0 : fiberProb G π (G ω) = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    apply div_le_div_of_nonneg_right _ (fiberProb_nonneg G π hπ (G ω))
    apply Finset.sum_le_sum
    intro ω' _
    exact mul_le_mul_of_nonneg_left (hXY ω') (hπ ω')

/-- Pull-out property for `G`-measurable functions:
`E[f(G) · X | G](ω) = f(G(ω)) · E[X | G](ω)`. -/
theorem condExpG_pull_out {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (f : Κ → ℝ) (X : Ω → ℝ) (ω : Ω) :
    condExpG G π (fun ω' => f (G ω') * X ω') ω = f (G ω) * condExpG G π X ω := by
  unfold condExpG condExpAt
  by_cases h0 : fiberProb G π (G ω) = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hsum : ∑ ω' ∈ Finset.univ.filter (fun ω' => G ω' = G ω), π ω' * (f (G ω') * X ω') =
        f (G ω) * ∑ ω' ∈ Finset.univ.filter (fun ω' => G ω' = G ω), π ω' * X ω' := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω' hω'
      have hG : G ω' = G ω := (Finset.mem_filter.mp hω').2
      rw [hG]
      ring
    rw [hsum, mul_div_assoc]

/-- Tower property for finite-partition conditional expectation:
`E[E[X | G]] = E[X]`. -/
theorem condExpG_tower {Ω Κ : Type*} [Fintype Ω] [Fintype Κ] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) :
    finExpect π (condExpG G π X) = finExpect π X := by
  unfold finExpect condExpG
  calc
    ∑ ω, π ω * condExpAt G π X (G ω)
        = ∑ k : Κ, ∑ ω ∈ Finset.univ.filter (fun ω => G ω = k),
            π ω * condExpAt G π X (G ω) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := G) (s := Finset.univ) (t := Finset.univ)]
          intro ω _
          exact Finset.mem_univ _
    _ = ∑ k : Κ, fiberProb G π k * condExpAt G π X k := by
          apply Finset.sum_congr rfl
          intro k _
          unfold fiberProb
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ω hω
          have hG : G ω = k := (Finset.mem_filter.mp hω).2
          rw [hG]
    _ = ∑ k : Κ, ∑ ω ∈ Finset.univ.filter (fun ω => G ω = k), π ω * X ω := by
          apply Finset.sum_congr rfl
          intro k _
          exact fiberProb_mul_condExpAt G π X hπ k
    _ = ∑ ω, π ω * X ω := by
          rw [Finset.sum_fiberwise_of_maps_to (g := G) (s := Finset.univ) (t := Finset.univ)]
          intro ω _
          exact Finset.mem_univ _

/-- Orthogonality of the conditional expectation residual `X - E[X | G]` to
every `G`-measurable random variable `f(G)`. -/
theorem condExpG_orthogonality_meas {Ω Κ : Type*} [Fintype Ω] [Fintype Κ] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X : Ω → ℝ) (f : Κ → ℝ) (hπ : ∀ ω, 0 ≤ π ω) :
    finExpect π (fun ω => (X ω - condExpG G π X ω) * f (G ω)) = 0 := by
  have h1 : finExpect π (fun ω => X ω * f (G ω)) =
      finExpect π (condExpG G π (fun ω => X ω * f (G ω))) :=
    (condExpG_tower G π (fun ω => X ω * f (G ω)) hπ).symm
  have h2 : finExpect π (condExpG G π (fun ω => X ω * f (G ω))) =
      finExpect π (fun ω => condExpG G π X ω * f (G ω)) := by
    unfold finExpect
    apply Finset.sum_congr rfl
    intro ω _
    congr 1
    have hp := condExpG_pull_out G π f X ω
    have hcomm : (fun ω' => X ω' * f (G ω')) = (fun ω' => f (G ω') * X ω') := by
      funext ω'; ring
    rw [hcomm, hp]
    ring
  have hsub : finExpect π (fun ω => (X ω - condExpG G π X ω) * f (G ω)) =
      finExpect π (fun ω => X ω * f (G ω)) -
        finExpect π (fun ω => condExpG G π X ω * f (G ω)) := by
    unfold finExpect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  rw [hsub, h1, h2, sub_self]

/-- Orthogonality of the conditional expectation residual to any conditional
expectation: `E[(X - E[X | G]) · E[Y | G]] = 0`. -/
theorem condExpG_orthogonality {Ω Κ : Type*} [Fintype Ω] [Fintype Κ] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X Y : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) :
    finExpect π (fun ω => (X ω - condExpG G π X ω) * condExpG G π Y ω) = 0 :=
  condExpG_orthogonality_meas G π X (condExpAt G π Y) hπ

/-- Conditional Cauchy–Schwarz inequality for finite-partition conditional
expectation: `(E[X · Y | G])² ≤ E[X² | G] · E[Y² | G]`. -/
theorem condExpG_cauchy_schwarz {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X Y : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (ω : Ω) :
    (condExpG G π (fun ω' => X ω' * Y ω') ω) ^ 2 ≤
      condExpG G π (fun ω' => (X ω') ^ 2) ω *
        condExpG G π (fun ω' => (Y ω') ^ 2) ω := by
  unfold condExpG condExpAt
  by_cases h0 : fiberProb G π (G ω) = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
    set S := Finset.univ.filter (fun ω' => G ω' = G ω)
    set p := fiberProb G π (G ω)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun ω' => Real.sqrt (π ω') * X ω')
      (fun ω' => Real.sqrt (π ω') * Y ω')
    have hxy : ∑ ω' ∈ S, Real.sqrt (π ω') * X ω' * (Real.sqrt (π ω') * Y ω') =
        ∑ ω' ∈ S, π ω' * (X ω' * Y ω') := by
      apply Finset.sum_congr rfl
      intro ω' _
      have hsq : Real.sqrt (π ω') * Real.sqrt (π ω') = π ω' :=
        Real.mul_self_sqrt (hπ ω')
      calc
        Real.sqrt (π ω') * X ω' * (Real.sqrt (π ω') * Y ω')
            = (Real.sqrt (π ω') * Real.sqrt (π ω')) * (X ω' * Y ω') := by ring
        _ = π ω' * (X ω' * Y ω') := by rw [hsq]
    have hx2 : ∑ ω' ∈ S, (Real.sqrt (π ω') * X ω') ^ 2 =
        ∑ ω' ∈ S, π ω' * (X ω') ^ 2 := by
      apply Finset.sum_congr rfl
      intro ω' _
      rw [mul_pow, Real.sq_sqrt (hπ ω')]
    have hy2 : ∑ ω' ∈ S, (Real.sqrt (π ω') * Y ω') ^ 2 =
        ∑ ω' ∈ S, π ω' * (Y ω') ^ 2 := by
      apply Finset.sum_congr rfl
      intro ω' _
      rw [mul_pow, Real.sq_sqrt (hπ ω')]
    rw [hxy, hx2, hy2] at hcs
    have hp_pos : 0 < p := lt_of_le_of_ne (fiberProb_nonneg G π hπ (G ω)) (Ne.symm h0)
    have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp_pos
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (le_of_lt hp2_pos)

/-- Two-term conditional Minkowski inequality. -/
private theorem condExpG_minkowski_pair {Ω Κ : Type*} [Fintype Ω] [DecidableEq Κ]
    (G : Ω → Κ) (π : Ω → ℝ) (X Y : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (ω : Ω) :
    Real.sqrt (condExpG G π (fun ω' => (X ω' + Y ω') ^ 2) ω) ≤
      Real.sqrt (condExpG G π (fun ω' => (X ω') ^ 2) ω) +
        Real.sqrt (condExpG G π (fun ω' => (Y ω') ^ 2) ω) := by
  have hcs := condExpG_cauchy_schwarz G π X Y hπ ω
  have hX2 := condExpG_nonneg G π (fun ω' => (X ω') ^ 2) hπ (fun _ => sq_nonneg _) ω
  have hY2 := condExpG_nonneg G π (fun ω' => (Y ω') ^ 2) hπ (fun _ => sq_nonneg _) ω
  have hcross : condExpG G π (fun ω' => X ω' * Y ω') ω ≤
      Real.sqrt (condExpG G π (fun ω' => (X ω') ^ 2) ω) *
        Real.sqrt (condExpG G π (fun ω' => (Y ω') ^ 2) ω) := by
    have hprod_nonneg : 0 ≤ condExpG G π (fun ω' => (X ω') ^ 2) ω *
        condExpG G π (fun ω' => (Y ω') ^ 2) ω := mul_nonneg hX2 hY2
    rw [← Real.sqrt_mul hX2]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs)
  have hexpand : condExpG G π (fun ω' => (X ω' + Y ω') ^ 2) ω =
      condExpG G π (fun ω' => (X ω') ^ 2) ω +
        2 * condExpG G π (fun ω' => X ω' * Y ω') ω +
          condExpG G π (fun ω' => (Y ω') ^ 2) ω := by
    unfold condExpG condExpAt
    by_cases h0 : fiberProb G π (G ω) = 0
    · simp [h0]
    · simp only [ite_eq_right h0]
      have hnum : ∑ ω' ∈ Finset.univ.filter (fun ω' => G ω' = G ω), π ω' * (X ω' + Y ω') ^ 2 =
          (∑ ω' ∈ Finset.univ.filter (fun ω' => G ω' = G ω), π ω' * (X ω') ^ 2) +
            2 * (∑ ω' ∈ Finset.univ.filter (fun ω' => G ω' = G ω), π ω' * (X ω' * Y ω')) +
              (∑ ω' ∈ Finset.univ.filter (fun ω' => G ω' = G ω), π ω' * (Y ω') ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ω' _
        ring
      rw [hnum]
      ring
  have hsq_le : condExpG G π (fun ω' => (X ω' + Y ω') ^ 2) ω ≤
      (Real.sqrt (condExpG G π (fun ω' => (X ω') ^ 2) ω) +
        Real.sqrt (condExpG G π (fun ω' => (Y ω') ^ 2) ω)) ^ 2 := by
    rw [hexpand]
    have hsx : Real.sqrt (condExpG G π (fun ω' => (X ω') ^ 2) ω) ^ 2 =
        condExpG G π (fun ω' => (X ω') ^ 2) ω := Real.sq_sqrt hX2
    have hsy : Real.sqrt (condExpG G π (fun ω' => (Y ω') ^ 2) ω) ^ 2 =
        condExpG G π (fun ω' => (Y ω') ^ 2) ω := Real.sq_sqrt hY2
    nlinarith [hcross, hsx, hsy]
  have hrhs_nonneg : 0 ≤ Real.sqrt (condExpG G π (fun ω' => (X ω') ^ 2) ω) +
      Real.sqrt (condExpG G π (fun ω' => (Y ω') ^ 2) ω) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    Real.sqrt (condExpG G π (fun ω' => (X ω' + Y ω') ^ 2) ω)
        ≤ Real.sqrt ((Real.sqrt (condExpG G π (fun ω' => (X ω') ^ 2) ω) +
            Real.sqrt (condExpG G π (fun ω' => (Y ω') ^ 2) ω)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (condExpG G π (fun ω' => (X ω') ^ 2) ω) +
          Real.sqrt (condExpG G π (fun ω' => (Y ω') ^ 2) ω) :=
          Real.sqrt_sq hrhs_nonneg

/-- Conditional Minkowski inequality for any finite sum of random variables:
`√(E[(∑ i, X i)² | G]) ≤ ∑ i, √(E[(X i)² | G])`. -/
theorem condExpG_minkowski {Ω Κ ι : Type*} [Fintype Ω] [DecidableEq Κ] [DecidableEq ι]
    (G : Ω → Κ) (π : Ω → ℝ) (s : Finset ι) (X : ι → Ω → ℝ)
    (hπ : ∀ ω, 0 ≤ π ω) (ω : Ω) :
    Real.sqrt (condExpG G π (fun ω' => (∑ i ∈ s, X i ω') ^ 2) ω) ≤
      ∑ i ∈ s, Real.sqrt (condExpG G π (fun ω' => (X i ω') ^ 2) ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [condExpG, condExpAt]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hpair := condExpG_minkowski_pair G π (X a) (fun ω' => ∑ i ∈ s, X i ω') hπ ω
    exact le_trans hpair (add_le_add le_rfl ih)

/-! ### Part 3: Lemma 10* Flow-Information Bounds -/

/-- **Lemma 10* (Conditional flow-information bound):**
For any random risk tolerances `τ_i` and private signals `δ_i`,
`M_flow(G)(ω) = E[(∑ i, τ_i δ_i)² | G](ω) / σ_z² ≤ (∑ i, √(E[τ_i² δ_i² | G](ω)))² / σ_z²`. -/
theorem lemma10_star_cond_flow_bound {Ω Κ ι : Type*}
    [Fintype Ω] [DecidableEq Κ] [Fintype ι] [DecidableEq ι]
    (G : Ω → Κ) (π : Ω → ℝ) (τ δ : ι → Ω → ℝ) (σ_z : ℝ)
    (hπ : ∀ ω, 0 ≤ π ω) (ω : Ω) :
    condFlowInfo G π τ δ σ_z ω ≤
      (∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω)) ^ 2 / σ_z ^ 2 := by
  unfold condFlowInfo
  apply div_le_div_of_nonneg_right _ (sq_nonneg σ_z)
  have hmink := condExpG_minkowski G π Finset.univ (fun i ω' => τ i ω' * δ i ω') hπ ω
  have hnonneg : 0 ≤ condExpG G π (fun ω' => (∑ i, τ i ω' * δ i ω') ^ 2) ω :=
    condExpG_nonneg G π _ hπ (fun _ => sq_nonneg _) ω
  have hsq : condExpG G π (fun ω' => (∑ i, τ i ω' * δ i ω') ^ 2) ω ≤
      (∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω' * δ i ω') ^ 2) ω)) ^ 2 := by
    calc
      condExpG G π (fun ω' => (∑ i, τ i ω' * δ i ω') ^ 2) ω
          = Real.sqrt (condExpG G π (fun ω' => (∑ i, τ i ω' * δ i ω') ^ 2) ω) ^ 2 :=
            (Real.sq_sqrt hnonneg).symm
      _ ≤ (∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω' * δ i ω') ^ 2) ω)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hmink 2
  have heq : (∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω' * δ i ω') ^ 2) ω)) =
      ∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    funext ω'
    ring
  rw [heq] at hsq
  exact hsq

/-- **Lemma 10* (Aggregated unconditional bound via the tower property):**
Under the conditional product bound
`E[τ_i² · δ_i² | G] ≤ E[τ_i² | G] · E[δ_i² | G]` and uniform conditional signal
variance bound `E[δ_i² | G] ≤ V(G)`, letting `T_i(G) = √(E[τ_i² | G])`,
the tower property gives:
`E[M_flow(G)] ≤ E[(∑ i, T_i(G))² · V(G)] / σ_z²`. -/
theorem lemma10_star_uncond_tower_bound {Ω Κ ι : Type*}
    [Fintype Ω] [Fintype Κ] [DecidableEq Κ] [Fintype ι] [DecidableEq ι]
    (G : Ω → Κ) (π : Ω → ℝ) (τ δ : ι → Ω → ℝ) (V : Ω → ℝ) (σ_z : ℝ)
    (hπ : ∀ ω, 0 ≤ π ω)
    (hV : ∀ ω, 0 ≤ V ω)
    (hind : ∀ i ω,
      condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω ≤
        condExpG G π (fun ω' => (τ i ω') ^ 2) ω *
          condExpG G π (fun ω' => (δ i ω') ^ 2) ω)
    (hvar : ∀ i ω, condExpG G π (fun ω' => (δ i ω') ^ 2) ω ≤ V ω) :
    let T_i := fun i ω => Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2) ω)
    finExpect π (condFlowInfo G π τ δ σ_z) ≤
      finExpect π (fun ω => (∑ i, T_i i ω) ^ 2 * V ω) / σ_z ^ 2 := by
  intro T_i
  have hpoint : ∀ ω, condFlowInfo G π τ δ σ_z ω ≤ (∑ i, T_i i ω) ^ 2 * V ω / σ_z ^ 2 := by
    intro ω
    refine le_trans (lemma10_star_cond_flow_bound G π τ δ σ_z hπ ω) ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg σ_z)
    have hsum_le : ∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω) ≤
        (∑ i, T_i i ω) * Real.sqrt (V ω) := by
      calc
        ∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω)
            ≤ ∑ i, T_i i ω * Real.sqrt (V ω) := by
              apply Finset.sum_le_sum
              intro i _
              have hτ_nn : 0 ≤ condExpG G π (fun ω' => (τ i ω') ^ 2) ω :=
                condExpG_nonneg G π _ hπ (fun _ => sq_nonneg _) ω
              have hstep : condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω ≤
                  condExpG G π (fun ω' => (τ i ω') ^ 2) ω * V ω :=
                le_trans (hind i ω) (mul_le_mul_of_nonneg_left (hvar i ω) hτ_nn)
              calc
                Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω)
                    ≤ Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2) ω * V ω) :=
                      Real.sqrt_le_sqrt hstep
                _ = Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2) ω) * Real.sqrt (V ω) :=
                      Real.sqrt_mul hτ_nn (V ω)
        _ = (∑ i, T_i i ω) * Real.sqrt (V ω) := (Finset.sum_mul _ _ _).symm
    have hnn : 0 ≤ ∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω) :=
      Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
    calc
      (∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω)) ^ 2
          ≤ ((∑ i, T_i i ω) * Real.sqrt (V ω)) ^ 2 := pow_le_pow_left₀ hnn hsum_le 2
      _ = (∑ i, T_i i ω) ^ 2 * Real.sqrt (V ω) ^ 2 := by ring
      _ = (∑ i, T_i i ω) ^ 2 * V ω := by rw [Real.sq_sqrt (hV ω)]
  unfold finExpect
  calc
    ∑ ω, π ω * condFlowInfo G π τ δ σ_z ω
        ≤ ∑ ω, π ω * ((∑ i, T_i i ω) ^ 2 * V ω / σ_z ^ 2) := by
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left (hpoint ω) (hπ ω)
    _ = (∑ ω, π ω * ((∑ i, T_i i ω) ^ 2 * V ω)) / σ_z ^ 2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro ω _
          ring

/-- Sharp Cauchy–Schwarz max-signal bound: for non-negative tolerances `τ_i ≥ 0`
and any signal bound `D` satisfying `δ_i(ω)² ≤ D(ω)` for all `i, ω` (e.g.,
`D(ω) = max_i δ_i(ω)²`),
`E[(∑ i, τ_i δ_i)²] / σ_z² ≤ E[(∑ i, τ_i)² · D] / σ_z²`. -/
theorem lemma10_star_max_signal_bound {Ω ι : Type*}
    [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ δ : ι → Ω → ℝ) (D : Ω → ℝ) (σ_z : ℝ)
    (hπ : ∀ ω, 0 ≤ π ω)
    (hτ : ∀ i ω, 0 ≤ τ i ω)
    (hD : ∀ i ω, (δ i ω) ^ 2 ≤ D ω) :
    finExpect π (fun ω => (∑ i, τ i ω * δ i ω) ^ 2) / σ_z ^ 2 ≤
      finExpect π (fun ω => (∑ i, τ i ω) ^ 2 * D ω) / σ_z ^ 2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg σ_z)
  unfold finExpect
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (hπ ω)
  have hcs : (∑ i, τ i ω * δ i ω) ^ 2 ≤
      (∑ i, τ i ω) * (∑ i, τ i ω * (δ i ω) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (τ i ω))
      (fun i => Real.sqrt (τ i ω) * δ i ω)
    convert h using 2
    · apply Finset.sum_congr rfl
      intro i _
      have hsq : Real.sqrt (τ i ω) * Real.sqrt (τ i ω) = τ i ω :=
        Real.mul_self_sqrt (hτ i ω)
      rw [← mul_assoc, hsq]
    · apply Finset.sum_congr rfl
      intro i _
      exact (Real.sq_sqrt (hτ i ω)).symm
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, Real.sq_sqrt (hτ i ω)]
  have hT_nn : 0 ≤ ∑ i, τ i ω := Finset.sum_nonneg (fun i _ => hτ i ω)
  have hsum_le : ∑ i, τ i ω * (δ i ω) ^ 2 ≤ (∑ i, τ i ω) * D ω := by
    calc
      ∑ i, τ i ω * (δ i ω) ^ 2
          ≤ ∑ i, τ i ω * D ω := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (hD i ω) (hτ i ω)
      _ = (∑ i, τ i ω) * D ω := (Finset.sum_mul _ _ _).symm
  calc
    (∑ i, τ i ω * δ i ω) ^ 2
        ≤ (∑ i, τ i ω) * (∑ i, τ i ω * (δ i ω) ^ 2) := hcs
    _ ≤ (∑ i, τ i ω) * ((∑ i, τ i ω) * D ω) := mul_le_mul_of_nonneg_left hsum_le hT_nn
    _ = (∑ i, τ i ω) ^ 2 * D ω := by ring

/-- Factored max-signal bound under non-positive covariance
`Cov((∑ i, τ_i)², D) ≤ 0`:
`E[(∑ i, τ_i δ_i)²] / σ_z² ≤ E[(∑ i, τ_i)²] · E[D] / σ_z²`. -/
theorem lemma10_star_max_signal_cov_bound {Ω ι : Type*}
    [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (τ δ : ι → Ω → ℝ) (D : Ω → ℝ) (σ_z : ℝ)
    (hπ : ∀ ω, 0 ≤ π ω)
    (hτ : ∀ i ω, 0 ≤ τ i ω)
    (hD : ∀ i ω, (δ i ω) ^ 2 ≤ D ω)
    (hcov : finCov π (fun ω => (∑ i, τ i ω) ^ 2) D ≤ 0) :
    finExpect π (fun ω => (∑ i, τ i ω * δ i ω) ^ 2) / σ_z ^ 2 ≤
      finExpect π (fun ω => (∑ i, τ i ω) ^ 2) * finExpect π D / σ_z ^ 2 := by
  refine le_trans (lemma10_star_max_signal_bound π τ δ D σ_z hπ hτ hD) ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg σ_z)
  unfold finCov at hcov
  linarith

/-! ### Part 4: General Mathlib `MeasureTheory.condExp` Tower-Property Helper -/

/-- Exact Mathlib `MeasureTheory.condExp` tower-property helper lemma for any
integrable random variable: `∫ ω, E[f | m] ω ∂μ = ∫ ω, f ω ∂μ`. -/
theorem measure_integral_condExp_tower {α : Type*}
    {m m0 : MeasurableSpace α} (hm : m ≤ m0)
    (μ : MeasureTheory.Measure α) [MeasureTheory.SigmaFinite (μ.trim hm)]
    (f : α → ℝ) :
    ∫ ω, MeasureTheory.condExp m μ f ω ∂μ = ∫ ω, f ω ∂μ :=
  MeasureTheory.integral_condExp hm

/-! ### Part 5: Bundled Headline Theorem -/

/-- Headline theorem bundling:
1. Abstract Hilbert-space / `L²` Cauchy–Schwarz + Minkowski uniform flow bound.
2. Finite-partition tower property and residual orthogonality.
3. Conditional Cauchy–Schwarz and conditional Minkowski.
4. Lemma 10* conditional and tower-aggregated unconditional flow-information bounds.
5. Sharp max-signal bound under non-positive covariance. -/
theorem lemma10_star_headline {H Ω Κ ι : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype Ω] [Fintype Κ] [DecidableEq Κ] [Fintype ι] [DecidableEq ι]
    (τ_h : ι → ℝ) (δ_h : ι → H) {V_h : ℝ}
    (G : Ω → Κ) (π : Ω → ℝ) (τ δ : ι → Ω → ℝ) (V D : Ω → ℝ) (σ_z : ℝ)
    (hτ_h : ∀ i, 0 ≤ τ_h i) (hV_h : 0 ≤ V_h) (hδ_h : ∀ i, inner ℝ (δ_h i) (δ_h i) ≤ V_h)
    (hπ : ∀ ω, 0 ≤ π ω)
    (hτ : ∀ i ω, 0 ≤ τ i ω)
    (hV : ∀ ω, 0 ≤ V ω)
    (hind : ∀ i ω,
      condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω ≤
        condExpG G π (fun ω' => (τ i ω') ^ 2) ω *
          condExpG G π (fun ω' => (δ i ω') ^ 2) ω)
    (hvar : ∀ i ω, condExpG G π (fun ω' => (δ i ω') ^ 2) ω ≤ V ω)
    (hD : ∀ i ω, (δ i ω) ^ 2 ≤ D ω)
    (hcov : finCov π (fun ω => (∑ i, τ i ω) ^ 2) D ≤ 0) :
    let T_i := fun i ω => Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2) ω)
    -- (1) Abstract Hilbert-space / L² bound
    (inner ℝ (∑ i, τ_h i • δ_h i) (∑ i, τ_h i • δ_h i) ≤ (∑ i, τ_h i) ^ 2 * V_h) ∧
    -- (2) Finite-partition tower property for flow variance
    (finExpect π (condExpG G π (fun ω => (∑ i, τ i ω * δ i ω) ^ 2)) =
      finExpect π (fun ω => (∑ i, τ i ω * δ i ω) ^ 2)) ∧
    -- (3) Conditional Lemma 10* flow-information bound
    (∀ ω, condFlowInfo G π τ δ σ_z ω ≤
      (∑ i, Real.sqrt (condExpG G π (fun ω' => (τ i ω') ^ 2 * (δ i ω') ^ 2) ω)) ^ 2 / σ_z ^ 2) ∧
    -- (4) Unconditional tower-aggregated Lemma 10* bound
    (finExpect π (condFlowInfo G π τ δ σ_z) ≤
      finExpect π (fun ω => (∑ i, T_i i ω) ^ 2 * V ω) / σ_z ^ 2) ∧
    -- (5) Sharp max-signal bound under non-positive covariance
    (finExpect π (fun ω => (∑ i, τ i ω * δ i ω) ^ 2) / σ_z ^ 2 ≤
      finExpect π (fun ω => (∑ i, τ i ω) ^ 2) * finExpect π D / σ_z ^ 2) := by
  refine ⟨hilbert_uniform_flow_var_bound τ_h δ_h hτ_h hV_h hδ_h,
          condExpG_tower G π (fun ω => (∑ i, τ i ω * δ i ω) ^ 2) hπ,
          fun ω => lemma10_star_cond_flow_bound G π τ δ σ_z hπ ω,
          lemma10_star_uncond_tower_bound G π τ δ V σ_z hπ hV hind hvar,
          lemma10_star_max_signal_cov_bound π τ δ D σ_z hπ hτ hD hcov⟩

/-! ### Part 6: Axiom Verification -/

#print axioms hilbert_minkowski_flow
#print axioms hilbert_cs_flow_var_bound
#print axioms hilbert_uniform_flow_var_bound
#print axioms lp_flow_var_bound
#print axioms condExpG_nonneg
#print axioms condExpG_mono
#print axioms condExpG_pull_out
#print axioms condExpG_tower
#print axioms condExpG_orthogonality_meas
#print axioms condExpG_orthogonality
#print axioms condExpG_cauchy_schwarz
#print axioms condExpG_minkowski
#print axioms lemma10_star_cond_flow_bound
#print axioms lemma10_star_uncond_tower_bound
#print axioms lemma10_star_max_signal_bound
#print axioms lemma10_star_max_signal_cov_bound
#print axioms measure_integral_condExp_tower
#print axioms lemma10_star_headline

end Fama.TrackD.Lemma10Star
