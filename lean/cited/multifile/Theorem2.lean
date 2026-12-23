/-
# Theorem 2 (ii), Corollary 2 and Proposition 2 (iii) in the closed-form model

Under A1 to A5, Proposition 1 says that the gap of every population of `𝒬(ρ)` is `g(s)`, a
continuous strictly increasing function of the scale of noise demand
`s = A σ sqrt((1-ρ) H(w) + ρ)`; in the paper `g(s) = 2 λ s ψ(K/s)`. The Gaussian computation behind
Proposition 1 (i)-(ii) is not formalised; this file takes its conclusion as a hypothesis on `g`
(`StrictMonoOn` and `ContinuousOn` on `[0, ∞)`) and proves everything the paper derives from it:

* `theorem2_ii`: `(S_ρ)` holds iff `δ > G_∞(ρ) = g(A σ √ρ)`;
* `theorem2_ii_at`, `nstar_iff`: for given `n`, `(S_ρ)` holds at `n` iff
  `(1-ρ)/n + ρ ≤ τ²` iff `n ≥ (1-ρ)/(τ² - ρ)` (the least such `n` is `n*`);
* `floor_iff_tau`: `δ > G_∞(ρ)` iff `ρ < τ²` (Corollary 2);
* `prop2_iii`: `(1-ρ) H + ρ ≤ τ²` iff `ρ ≤ ρ* = (τ² - H)/(1 - H)`;
* `theorem2_ii_K0`: the hypothesis on `g` is *proved* for `K = 0` and any noise demand of the
  form `D = s Z` (`G = λ s E|Z|`, Proposition 1 (iv) with `K = 0`).
-/
import Fama.Gap

open Filter Topology Set

namespace Fama

/-- Scale of noise demand `s(H) = a sqrt((1-ρ) H + ρ)` with `a = A σ`. -/
noncomputable def scale (a ρ H : ℝ) : ℝ := a * Real.sqrt ((1 - ρ) * H + ρ)

theorem scale_nonneg {a : ℝ} (ha : 0 ≤ a) (ρ H : ℝ) : 0 ≤ scale a ρ H :=
  mul_nonneg ha (Real.sqrt_nonneg _)

theorem scale_mono {a ρ H H' : ℝ} (ha : 0 ≤ a) (hρ1 : ρ ≤ 1) (h : H ≤ H') :
    scale a ρ H ≤ scale a ρ H' :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) ha

/-- `(S_ρ)` in the closed-form model. The populations of `𝒬(ρ)` enter only through
`H(w) ∈ (0,1]`, and `Many_n` is `n H ≤ 1`; every value `H = 1/m` is attained by `m` equally
weighted investors, and the constraint binds at `H = 1/n`. -/
def SRho (g : ℝ → ℝ) (a ρ δ : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ H : ℝ, 0 < H → (n : ℝ) * H ≤ 1 → g (scale a ρ H) ≤ δ

/-- `(S_ρ)` at a given `n`. -/
def SRhoAt (g : ℝ → ℝ) (a ρ δ : ℝ) (n : ℕ) : Prop :=
  ∀ H : ℝ, 0 < H → (n : ℝ) * H ≤ 1 → g (scale a ρ H) ≤ δ

variable {g : ℝ → ℝ}

/-- **Theorem 2 (ii).** `(S_ρ)` holds if and only if `δ > G_∞(ρ) = g(A σ √ρ)`. -/
theorem theorem2_ii (hg : StrictMonoOn g (Ici 0)) (hgc : ContinuousOn g (Ici 0))
    {a ρ δ : ℝ} (ha : 0 < a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    SRho g a ρ δ ↔ g (a * Real.sqrt ρ) < δ := by
  have hinf : 0 ≤ a * Real.sqrt ρ := mul_nonneg ha.le (Real.sqrt_nonneg _)
  constructor
  · rintro ⟨n, hn, h⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hle := h (1 / n) (by positivity) (by field_simp; rfl)
    have hlt : a * Real.sqrt ρ < scale a ρ (1 / n) := by
      apply mul_lt_mul_of_pos_left _ ha
      apply Real.sqrt_lt_sqrt hρ0
      have : 0 < (1 - ρ) * (1 / (n : ℝ)) := mul_pos (by linarith) (by positivity)
      linarith
    exact lt_of_lt_of_le (hg hinf (scale_nonneg ha.le _ _) hlt) hle
  · intro hδ
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => scale a ρ (1 / n)) atTop (𝓝 (a * Real.sqrt ρ)) := by
      have := ((Real.continuous_sqrt.tendsto _).comp ((h1.const_mul (1 - ρ)).add_const ρ))
      simpa [scale, Function.comp] using this.const_mul a
    have h3 : Tendsto (fun n : ℕ => scale a ρ (1 / n)) atTop (𝓝[Ici 0] (a * Real.sqrt ρ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨h2, .of_forall fun n => scale_nonneg ha.le _ _⟩
    have h4 := ((hgc _ (mem_Ici.mpr hinf)).tendsto.comp h3).eventually (gt_mem_nhds hδ)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp h4
    refine ⟨N0 + 1, by omega, fun H hH hnH => ?_⟩
    have hn : ((N0 + 1 : ℕ) : ℝ) > 0 := by positivity
    have hH1 : H ≤ 1 / ((N0 + 1 : ℕ) : ℝ) := by rw [le_div_iff₀ hn, mul_comm]; exact hnH
    have hs := scale_mono ha.le hρ1.le hH1
    exact (hg.monotoneOn (scale_nonneg ha.le _ _) (scale_nonneg ha.le _ _) hs).trans
      (hN0 (N0 + 1) (by omega)).le

/-- **Theorem 2 (ii), "whatever its N and w"**: if `δ ≤ G_∞(ρ)`, every population of `𝒬(ρ)`
has gap `> δ`. -/
theorem theorem2_ii_floor (hg : StrictMonoOn g (Ici 0)) {a ρ δ H : ℝ} (ha : 0 < a)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hH : 0 < H) (hδ : δ ≤ g (a * Real.sqrt ρ)) :
    δ < g (scale a ρ H) := by
  have hlt : a * Real.sqrt ρ < scale a ρ H := by
    apply mul_lt_mul_of_pos_left _ ha
    apply Real.sqrt_lt_sqrt hρ0
    have : 0 < (1 - ρ) * H := mul_pos (by linarith) hH
    linarith
  exact lt_of_le_of_lt hδ
    (hg (mul_nonneg ha.le (Real.sqrt_nonneg _)) (scale_nonneg ha.le _ _) hlt)

/-- `(S_ρ)` at `n`, with `g(s*) = δ` and `τ = s*/a`, holds iff `(1-ρ)/n + ρ ≤ τ²`. -/
theorem theorem2_ii_at (hg : StrictMonoOn g (Ici 0)) {a ρ δ sstar : ℝ} (ha : 0 < a)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : 0 < sstar) (hgs : g sstar = δ) {n : ℕ} (hn : 0 < n) :
    SRhoAt g a ρ δ n ↔ (1 - ρ) / n + ρ ≤ (sstar / a) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ H, 0 ≤ (1 - ρ) * H + ρ →
      (g (scale a ρ H) ≤ δ ↔ (1 - ρ) * H + ρ ≤ (sstar / a) ^ 2) := by
    intro H hq
    rw [← hgs, hg.le_iff_le (scale_nonneg ha.le _ _) hs.le, scale, ← le_div_iff₀' ha,
      Real.sqrt_le_left (by positivity)]
  constructor
  · intro h
    have := h (1 / n) (by positivity) (by field_simp; rfl)
    rw [key _ (by positivity)] at this
    simpa [div_eq_mul_one_div (1 - ρ)] using this
  · intro h H hH hnH
    have hH1 : H ≤ 1 / (n : ℝ) := by rw [le_div_iff₀ hnR, mul_comm]; exact hnH
    rw [key _ (by nlinarith)]
    have : (1 - ρ) * H ≤ (1 - ρ) / n := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hH1 (by linarith)
    linarith

/-- **The least number `n*`**: for `ρ < τ²`, `(1-ρ)/n + ρ ≤ τ²` iff `n ≥ (1-ρ)/(τ² - ρ)`. -/
theorem nstar_iff {ρ τ2 : ℝ} (h : ρ < τ2) {n : ℕ} (hn : 0 < n) :
    (1 - ρ) / n + ρ ≤ τ2 ↔ (1 - ρ) / (τ2 - ρ) ≤ n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith), ← le_sub_iff_add_le, div_le_iff₀ hnR, mul_comm]

/-- If `ρ ≥ τ²` no `n` works (the requirement grows without bound as `ρ ↑ τ²`). -/
theorem no_n_of_ge {ρ τ2 : ℝ} (hρ1 : ρ < 1) (h : τ2 ≤ ρ) {n : ℕ} (hn : 0 < n) :
    ¬ (1 - ρ) / n + ρ ≤ τ2 := by
  have : 0 < (1 - ρ) / n := div_pos (by linarith) (by exact_mod_cast hn)
  linarith

/-- **Corollary 2 (the premise is about `ρ`)**: with `g(s*) = δ`, `δ > G_∞(ρ)` iff `ρ < τ²`. -/
theorem floor_iff_tau (hg : StrictMonoOn g (Ici 0)) {a ρ δ sstar : ℝ} (ha : 0 < a)
    (hs : 0 < sstar) (hgs : g sstar = δ) :
    g (a * Real.sqrt ρ) < δ ↔ ρ < (sstar / a) ^ 2 := by
  rw [← hgs, hg.lt_iff_lt (mul_nonneg ha.le (Real.sqrt_nonneg _)) hs.le, ← lt_div_iff₀' ha,
    Real.sqrt_lt' (by positivity)]

/-- **Proposition 2 (iii)**: for `H < 1`, `(1-ρ) H + ρ ≤ τ²` iff `ρ ≤ ρ* = (τ² - H)/(1 - H)`. -/
theorem prop2_iii {ρ H τ2 : ℝ} (hH : H < 1) :
    (1 - ρ) * H + ρ ≤ τ2 ↔ ρ ≤ (τ2 - H) / (1 - H) := by
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-! ## The case `K = 0`: the hypothesis on `g` is a theorem -/

/-- With `K = 0` and `D = s Z`, `G = λ s E|Z|`, which is continuous and strictly increasing
when `λ E|Z| > 0`; Theorem 2 (ii) then holds without the closed form. -/
theorem theorem2_ii_K0 {lam m a ρ δ : ℝ} (hlm : 0 < lam * m) (ha : 0 < a) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    SRho (fun s => lam * m * s) a ρ δ ↔ lam * m * (a * Real.sqrt ρ) < δ := by
  apply theorem2_ii _ _ ha hρ0 hρ1
  · intro x _ y _ hxy; exact mul_lt_mul_of_pos_left hxy hlm
  · exact (continuous_const.mul continuous_id).continuousOn

/-- The gap of `D = s Z` with `K = 0` is `g(s) = λ E|Z| s`: link to `gapOf`. -/
theorem gap_K0_is_linear {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (lam : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    gapOf μ lam s 0 Z = lam * (∫ ω, |Z ω| ∂μ) * s := by
  rw [gap_K0 Z hs]; ring

/-- **Profit identity of Corollary 1 (version 2)**: arbitrage capital `K` holds `min(|D|, K)` at
the deviation `d = λ(|D| - K)^+`, so pointwise `d · min(|D|, K) = K · d`, and its expected profit
is `K · G(K)`. -/
theorem profit_pointwise (lam K x : ℝ) :
    lam * max (|x| - K) 0 * min |x| K = K * (lam * max (|x| - K) 0) := by
  by_cases h : |x| ≤ K
  · rw [max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith)]; ring

theorem profit_identity {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (e : Ω → ℝ) (lam A K : ℝ) (hA : 0 ≤ A) :
    ∫ ω, lam * max (A * |e ω| - K) 0 * min (A * |e ω|) K ∂μ = K * gapOf μ lam A K e := by
  have : ∀ ω, lam * max (A * |e ω| - K) 0 * min (A * |e ω|) K
      = K * (lam * max (A * |e ω| - K) 0) := fun ω => by
    have := profit_pointwise lam K (A * e ω)
    rwa [abs_mul, abs_of_nonneg hA] at this
  simp_rw [this, MeasureTheory.integral_const_mul, gapOf]

end Fama
