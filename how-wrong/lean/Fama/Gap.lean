/-
# The population gap (Definition 4) and distribution-free bounds

`G = λ E[(A |e(w)| - K)^+]` (Assumptions A3 and A4). The paper's closed form (Proposition 1)
needs normal noise demand (A5) and Gaussian integrals; this file proves the bounds on `G` that
need no distributional assumption beyond second moments:

* upper bound `G ≤ λ A sqrt(E e²) = λ A σ sqrt((1-ρ) H + ρ)` (Proposition 2 (ii), generalised);
* lower bound `G ≥ λ (A E[e f] - K)` for any factor `|f| ≤ 1`, which in the factor model of
  Lemma 2 is `λ (A β̄(w) Var f - K)`: a floor that no number of investors of the same kind
  lowers (distribution-free counterpart of Proposition 2 (i));
* monotonicity in scale and capital (Proposition 1 (iv)).
-/
import Fama.Probability

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Fama

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Definition 4 (population gap)** for an aggregate error `e`, exposed capital `A`,
arbitrage capital `K` and price impact `λ`: `G = λ E[(A|e| - K)^+]`. -/
noncomputable def gapOf (μ : Measure Ω) (lam A K : ℝ) (e : Ω → ℝ) : ℝ :=
  lam * ∫ ω, max (A * |e ω| - K) 0 ∂μ

theorem gapOf_nonneg (lam A K : ℝ) (hlam : 0 ≤ lam) (e : Ω → ℝ) : 0 ≤ gapOf μ lam A K e :=
  mul_nonneg hlam (integral_nonneg fun _ => le_max_right _ _)

/-- `E|X| ≤ sqrt(E X²)`. -/
theorem integral_abs_le_sqrt {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, |X ω| ∂μ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
  have hA : MemLp (fun ω => |X ω|) 2 μ := by simpa [Real.norm_eq_abs] using hX.norm
  have h0 := variance_nonneg (fun ω => |X ω|) μ
  rw [variance_eq_sub hA] at h0
  have : (∫ ω, |X ω| ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ := by
    simp only [Pi.pow_apply, sq_abs] at h0; linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt this)

/-- Upper bound of the gap by the second moment of the aggregate error. -/
theorem gap_le_sqrt {e : Ω → ℝ} (he : MemLp e 2 μ) {lam A K : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (hK : 0 ≤ K) : gapOf μ lam A K e ≤ lam * A * Real.sqrt (∫ ω, e ω ^ 2 ∂μ) := by
  unfold gapOf
  have hint : Integrable (fun ω => A * |e ω|) μ := ((he.integrable one_le_two).abs).const_mul A
  have h1 : ∫ ω, max (A * |e ω| - K) 0 ∂μ ≤ ∫ ω, A * |e ω| ∂μ := by
    refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) hint
      (.of_forall fun ω => ?_)
    exact max_le (by linarith) (by positivity)
  rw [integral_const_mul] at h1
  have h2 := integral_abs_le_sqrt he
  calc lam * ∫ ω, max (A * |e ω| - K) 0 ∂μ ≤ lam * (A * ∫ ω, |e ω| ∂μ) :=
        mul_le_mul_of_nonneg_left h1 hlam
    _ ≤ lam * (A * Real.sqrt (∫ ω, e ω ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hA) hlam
    _ = _ := by ring

/-- **Gap bound under A1 and A2** (generalises Proposition 2 (ii) to every `ρ` and needs no
normality): `G ≤ λ A σ sqrt((1-ρ) H(w) + ρ)`. -/
theorem gap_le_equicorr {ε : ι → Ω → ℝ} {σ ρ : ℝ} (h1 : A1 μ ε σ) (h2 : A2 μ ε σ ρ) (hσ : 0 ≤ σ)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) {lam A K : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    gapOf μ lam A K (agg w ε) ≤ lam * A * σ * Real.sqrt ((1 - ρ) * herf w + ρ) := by
  refine (gap_le_sqrt (agg_memLp h1.memLp w) hlam hA hK).trans (le_of_eq ?_)
  rw [agg_second_moment h1, lemma1_var h1 h2 w hw, Real.sqrt_mul (sq_nonneg σ),
    Real.sqrt_sq hσ]
  ring

/-- **Proposition 2 (ii)**: with `ρ = 0`, `G ≤ λ A σ sqrt(H(w))`, without A5. -/
theorem prop2_ii {ε : ι → Ω → ℝ} {σ : ℝ} (h1 : A1 μ ε σ) (h2 : A2 μ ε σ 0) (hσ : 0 ≤ σ)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) {lam A K : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    gapOf μ lam A K (agg w ε) ≤ lam * A * σ * Real.sqrt (herf w) := by
  simpa using gap_le_equicorr h1 h2 hσ w hw hlam hA hK

/-- Under A1 alone (any correlations) and weights in the simplex, `E[e(w)²] ≤ σ²` (Jensen). -/
theorem agg_sq_le {ε : ι → Ω → ℝ} {σ : ℝ} (h1 : A1 μ ε σ) (w : ι → ℝ) (hw : Simplex w) :
    ∫ ω, agg w ε ω ^ 2 ∂μ ≤ σ ^ 2 := by
  have hpt : ∀ ω, agg w ε ω ^ 2 ≤ ∑ i, w i * ε i ω ^ 2 := fun ω => by
    have := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le
      (t := Finset.univ) (w := w) (p := fun i => ε i ω) (fun i _ => hw.1 i) hw.2
      (fun i _ => Set.mem_univ _)
    simpa [agg, smul_eq_mul] using this
  have hsq : ∀ i, ∫ ω, ε i ω ^ 2 ∂μ = σ ^ 2 := fun i => by
    rw [← variance_of_integral_eq_zero (h1.memLp i).aemeasurable (h1.mean i), h1.var]
  have hint : ∀ i, Integrable (fun ω => w i * ε i ω ^ 2) μ := fun i =>
    (h1.memLp i).integrable_sq.const_mul _
  calc ∫ ω, agg w ε ω ^ 2 ∂μ ≤ ∫ ω, ∑ i, w i * ε i ω ^ 2 ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
          (integrable_finsetSum _ fun i _ => hint i) (.of_forall hpt)
    _ = σ ^ 2 := by
        rw [integral_finsetSum _ fun i _ => hint i]
        simp_rw [integral_const_mul, hsq, ← Finset.sum_mul, hw.2, one_mul]

/-- Under A1 alone, `G ≤ λ A σ` for every population. -/
theorem gap_le_scale {ε : ι → Ω → ℝ} {σ : ℝ} (h1 : A1 μ ε σ) (hσ : 0 ≤ σ) (w : ι → ℝ)
    (hw : Simplex w) {lam A K : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    gapOf μ lam A K (agg w ε) ≤ lam * A * σ := by
  refine (gap_le_sqrt (agg_memLp h1.memLp w) hlam hA hK).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlam hA)
  calc Real.sqrt (∫ ω, agg w ε ω ^ 2 ∂μ) ≤ Real.sqrt (σ ^ 2) :=
        Real.sqrt_le_sqrt (agg_sq_le h1 w hw)
    _ = σ := Real.sqrt_sq hσ

/-- Lower bound of the gap through any random variable bounded by one:
`G ≥ λ (A E[e f] - K)`. -/
theorem gap_ge_of_bounded {e f : Ω → ℝ} (he : MemLp e 2 μ) (hf : MemLp f 2 μ)
    (hfb : ∀ ω, |f ω| ≤ 1) {lam A K : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) :
    lam * (A * ∫ ω, e ω * f ω ∂μ - K) ≤ gapOf μ lam A K e := by
  unfold gapOf
  have hei : Integrable e μ := he.integrable one_le_two
  have hef : Integrable (fun ω => e ω * f ω) μ := by
    exact he.integrable_mul hf
  have h1 : ∫ ω, e ω * f ω ∂μ ≤ ∫ ω, |e ω| ∂μ := by
    refine integral_mono hef hei.abs fun ω => ?_
    calc e ω * f ω ≤ |e ω * f ω| := le_abs_self _
      _ = |e ω| * |f ω| := abs_mul _ _
      _ ≤ |e ω| * 1 := mul_le_mul_of_nonneg_left (hfb ω) (abs_nonneg _)
      _ = |e ω| := mul_one _
  have hg : Integrable (fun ω => A * |e ω| - K) μ := (hei.abs.const_mul A).sub (integrable_const K)
  have h2 : ∫ ω, (A * |e ω| - K) ∂μ ≤ ∫ ω, max (A * |e ω| - K) 0 ∂μ :=
    integral_mono hg hg.pos_part fun ω => le_max_left _ _
  rw [integral_sub (hei.abs.const_mul A) (integrable_const K), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h2
  apply mul_le_mul_of_nonneg_left _ hlam
  nlinarith [mul_le_mul_of_nonneg_left h1 hA]

/-- In the factor model of Lemma 2 with a centred factor, `E[e(w) f] = β̄(w) Var f`. -/
theorem factor_cross {f : Ω → ℝ} {u : ι → Ω → ℝ} (h : FactorModel μ f u) (hf0 : μ[f] = 0)
    (β w : ι → ℝ) :
    ∫ ω, agg w (factorErr β f u) ω * f ω ∂μ = betaBar w β * Var[f; μ] := by
  have hcov : cov[agg w (factorErr β f u), f; μ] = betaBar w β * Var[f; μ] := by
    unfold agg
    rw [covariance_fun_sum_left (fun i => (h.memLp β i).const_mul (w i)) h.memLp_f]
    unfold betaBar
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariance_const_mul_left]
    have e : factorErr β f u i = (fun ω => β i * f ω) + u i := rfl
    rw [e, covariance_add_left (h.memLp_f.const_mul _) (h.memLp_u i) h.memLp_f,
      covariance_const_mul_left, covariance_self h.memLp_f.aemeasurable, covariance_comm,
      h.cov_fu i]
    ring
  rw [covariance_eq_sub (agg_memLp (h.memLp β) w) h.memLp_f, hf0, mul_zero, sub_zero] at hcov
  simpa [Pi.mul_apply] using hcov

/-- **Floor for investors of the same kind, distribution-free** (counterpart of
Proposition 2 (i) and Theorem 2 (ii), "only if" direction). In the factor model with a centred
factor bounded by one, every weight vector gives `G ≥ λ (A β̄(w) Var f - K)`. With a common
loading `β_i = β` and weights in the simplex, `β̄(w) = β` for every `N` and every `w`, so the
floor does not depend on the number of investors. -/
theorem factor_floor {f : Ω → ℝ} {u : ι → Ω → ℝ} (h : FactorModel μ f u) (hf0 : μ[f] = 0)
    (hfb : ∀ ω, |f ω| ≤ 1) (β w : ι → ℝ) {lam A K : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) :
    lam * (A * (betaBar w β * Var[f; μ]) - K) ≤ gapOf μ lam A K (agg w (factorErr β f u)) := by
  have := gap_ge_of_bounded (agg_memLp (h.memLp β) w) h.memLp_f hfb hlam hA (K := K)
  rwa [factor_cross h hf0] at this

theorem betaBar_const (b : ℝ) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    betaBar w (fun _ => b) = b := by
  unfold betaBar; rw [← Finset.sum_mul, hw, one_mul]

/-- **Proposition 1 (iv)**: if `D = s Z` with the law of `Z` fixed, `G` is nondecreasing in the
scale `s ≥ 0` and nonincreasing in the arbitrage capital `K`. -/
theorem prop1_iv {Z : Ω → ℝ} (hZ : Integrable Z μ) {lam s s' K K' : ℝ} (hlam : 0 ≤ lam)
    (hs : s ≤ s') (hK : K' ≤ K) :
    gapOf μ lam s K Z ≤ gapOf μ lam s' K' Z := by
  unfold gapOf
  apply mul_le_mul_of_nonneg_left _ hlam
  refine integral_mono ((hZ.abs.const_mul s).sub (integrable_const K)).pos_part
    ((hZ.abs.const_mul s').sub (integrable_const K')).pos_part fun ω => ?_
  have : s * |Z ω| ≤ s' * |Z ω| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  exact max_le_max (by linarith) le_rfl

/-- With `K = 0` the gap is linear in the scale: `G(sZ) = λ s E|Z|` for `s ≥ 0`. -/
theorem gap_K0 (Z : Ω → ℝ) {lam s : ℝ} (hs : 0 ≤ s) :
    gapOf μ lam s 0 Z = lam * s * ∫ ω, |Z ω| ∂μ := by
  unfold gapOf
  have : ∀ ω, max (s * |Z ω| - 0) 0 = s * |Z ω| := fun ω => by
    rw [sub_zero]; exact max_eq_left (by positivity)
  simp_rw [this, integral_const_mul]; ring

end Fama
