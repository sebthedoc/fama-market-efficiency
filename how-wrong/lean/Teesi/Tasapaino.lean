import Mathlib

/-!
# Equilibrium arbitrage, effective number, herding and the choice in Theorem 5

* Proposition S1 (a): the profit identity `Π(K) = K G(K)` (`voitto_pisteittain`, `voitto_identiteetti`).
* Proposition S1 (b): free entry of arbitrage capital supplied at per-unit cost `κ(K)`.
  For any gap function `G` that is continuous, nonincreasing in `K` and tends to zero, and any
  continuous nondecreasing cost with `κ(0) > 0`: an equilibrium exists (`tasapaino_olemassa`), its
  gap is at least `min(G(0), κ(0))` (`tasapaino_lattia`), the market is `δ`-efficient in equilibrium
  for `δ < κ(0)` iff `G(0) ≤ δ` (`tasapaino_toleranssi`), and the equilibrium gap is nondecreasing in
  the noise scale (`tasapaino_monotoninen`). With a constant required return `δ < G(0)` the
  equilibrium gap is `δ` (`tasapaino_vakiotuotto`, the equilibrium sentence of Corollary 1).
* Corollary 1: the count reading holds iff `K > K*` (`korollaari1_kynnys`), and `K*` rises with the
  floor gap (`korollaari1_monotoninen`).
* Proposition S1 (c): the fixed point of the selection dynamics and its gap (`valikoituminen_kiintopiste`,
  `valikoituminen_aukko`, `valikoituminen_vakaa`).
* Lemma 1, effective number: `N_eff = 1/((1-ρ)H + ρ) < 1/ρ` (`tehollinen_lukumaara`).
* Lemma S2, moments of the beta-binomial herding model (`lemmaS2_keskiarvo`, `lemmaS2_korrelaatio`).
* Theorem 5, the final quantifier step: for every sample length, gap and power margin a persistence
  `φ < 1` exists that makes the Kullback-Leibler bound of S4 small (`theorem5_valinta`).
-/

open Set Filter Topology MeasureTheory

namespace Teesi

/-! ## Proposition S1 (a): profit identity -/

/-- Arbitrage capital `K ≥ 0` holds `min(|D|, K)` at the deviation `d = λ (|D| - K)⁺`; pointwise
`min(|D|, K) d = K d`, because `d = 0` unless `|D| > K`. -/
theorem voitto_pisteittain {K : ℝ} (_hK : 0 ≤ K) (lam D : ℝ) :
    min |D| K * (lam * max (|D| - K) 0) = K * (lam * max (|D| - K) 0) := by
  rcases le_total |D| K with h | h
  · rw [max_eq_right (by linarith)]; simp
  · rw [min_eq_right h]

/-- **Proposition S1 (a).** The expected profit of arbitrage capital is `K G(K)`, with
`G(K) = E[λ (|D| - K)⁺]`: the gap is the expected return per unit of arbitrage capital. -/
theorem voitto_identiteetti {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (lam : ℝ) :
    ∫ ω, min |D ω| K * (lam * max (|D ω| - K) 0) ∂μ =
      K * ∫ ω, lam * max (|D ω| - K) 0 ∂μ := by
  simp_rw [voitto_pisteittain hK]
  exact integral_const_mul K _

/-! ## Proposition S1 (b): free entry -/

/-- Competitive equilibrium of arbitrage capital: either no capital enters because the gap at zero
does not cover the cost, or capital enters until the gap equals the per-unit cost. -/
def Tasapaino (G κ : ℝ → ℝ) (K : ℝ) : Prop :=
  (K = 0 ∧ G 0 ≤ κ 0) ∨ (0 < K ∧ G K = κ K)

/-- **Proposition S1 (b), floor.** The equilibrium gap is at least `min(G(0), κ(0))`. -/
theorem tasapaino_lattia {G κ : ℝ → ℝ} (hκ : MonotoneOn κ (Ici 0)) {K : ℝ}
    (h : Tasapaino G κ K) : min (G 0) (κ 0) ≤ G K := by
  rcases h with ⟨rfl, -⟩ | ⟨hK, he⟩
  · exact min_le_left _ _
  · rw [he]
    exact (min_le_right _ _).trans (hκ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hK.le) hK.le)

/-- **Proposition S1 (b), tolerance.** For `δ < κ(0)` the market is `δ`-efficient in equilibrium if
and only if `G(0) ≤ δ`: arbitrage cannot deliver a tolerance below its own cost. -/
theorem tasapaino_toleranssi {G κ : ℝ → ℝ} (hG : AntitoneOn G (Ici 0))
    (hκ : MonotoneOn κ (Ici 0)) {K δ : ℝ} (hδ : δ < κ 0) (h : Tasapaino G κ K) :
    G K ≤ δ ↔ G 0 ≤ δ := by
  rcases h with ⟨rfl, -⟩ | ⟨hK, he⟩
  · rfl
  · have h1 : κ 0 ≤ κ K := hκ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hK.le) hK.le
    have h2 : G K ≤ G 0 := hG (mem_Ici.mpr le_rfl) (mem_Ici.mpr hK.le) hK.le
    constructor <;> intro h <;> linarith

/-- **Proposition S1 (b), existence.** If `G` is continuous and nonincreasing on `[0, ∞)` with
limit `0`, and `κ` is continuous, nondecreasing and `κ(0) > 0`, an equilibrium exists. -/
theorem tasapaino_olemassa {G κ : ℝ → ℝ} (hGc : ContinuousOn G (Ici 0))
    (hG0 : Tendsto G atTop (𝓝 0)) (hκc : ContinuousOn κ (Ici 0))
    (hκ : MonotoneOn κ (Ici 0)) (hκ0 : 0 < κ 0) : ∃ K, 0 ≤ K ∧ Tasapaino G κ K := by
  by_cases h : G 0 ≤ κ 0
  · exact ⟨0, le_rfl, Or.inl ⟨rfl, h⟩⟩
  rw [not_le] at h
  obtain ⟨K1, hK1⟩ := (hG0.eventually (gt_mem_nhds hκ0)).exists_forall_of_atTop
  set K2 := max K1 1
  have hK2 : 0 < K2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlt : G K2 < κ K2 :=
    (hK1 K2 (le_max_left _ _)).trans_le (hκ (mem_Ici.mpr le_rfl) (mem_Ici.mpr hK2.le) hK2.le)
  have hcont : ContinuousOn (fun K => G K - κ K) (Icc 0 K2) :=
    (hGc.mono Icc_subset_Ici_self).sub (hκc.mono Icc_subset_Ici_self)
  have hivt := intermediate_value_Icc' hK2.le hcont
  have h0mem : (0 : ℝ) ∈ Icc (G K2 - κ K2) (G 0 - κ 0) := ⟨by linarith, by linarith⟩
  obtain ⟨K, ⟨hK0, -⟩, hK⟩ := hivt h0mem
  have hKpos : 0 < K := by
    rcases hK0.lt_or_eq with h' | h'
    · exact h'
    · subst h'; simp at hK; linarith
  exact ⟨K, hKpos.le, Or.inr ⟨hKpos, by simpa [sub_eq_zero] using hK⟩⟩

/-- **Proposition S1 (b), uniqueness of the positive equilibrium** when `G` is strictly decreasing. -/
theorem tasapaino_yksikasitteinen {G κ : ℝ → ℝ} (hG : StrictAntiOn G (Ici 0))
    (hκ : MonotoneOn κ (Ici 0)) {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h : G K = κ K) (h' : G K' = κ K') : K = K' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := hG (mem_Ici.mpr hK.le) (mem_Ici.mpr hK'.le) hl
    have := hκ (mem_Ici.mpr hK.le) (mem_Ici.mpr hK'.le) hl.le
    linarith
  · have := hG (mem_Ici.mpr hK'.le) (mem_Ici.mpr hK.le) hl
    have := hκ (mem_Ici.mpr hK'.le) (mem_Ici.mpr hK.le) hl.le
    linarith

/-- **Proposition S1 (b), comparative statics.** If the gap function rises pointwise (larger noise
scale `s`, hence larger `ρ` or `H`), the equilibrium gap does not fall. -/
theorem tasapaino_monotoninen {G₁ G₂ κ : ℝ → ℝ} (hG₁ : AntitoneOn G₁ (Ici 0))
    (hκ : MonotoneOn κ (Ici 0)) (h12 : ∀ K, 0 ≤ K → G₁ K ≤ G₂ K) {K₁ K₂ : ℝ}
    (e₁ : Tasapaino G₁ κ K₁) (e₂ : Tasapaino G₂ κ K₂) : G₁ K₁ ≤ G₂ K₂ := by
  have m0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  rcases e₂ with ⟨rfl, h2⟩ | ⟨hK₂, h2⟩
  · rcases e₁ with ⟨rfl, -⟩ | ⟨hK₁, h1⟩
    · exact h12 0 le_rfl
    · have a := hG₁ m0 (mem_Ici.mpr hK₁.le) hK₁.le
      have b := hκ m0 (mem_Ici.mpr hK₁.le) hK₁.le
      have c := h12 0 le_rfl
      linarith
  · rcases e₁ with ⟨rfl, h1⟩ | ⟨hK₁, h1⟩
    · have := hκ m0 (mem_Ici.mpr hK₂.le) hK₂.le
      linarith
    · rcases le_total K₁ K₂ with hl | hl
      · have := hκ (mem_Ici.mpr hK₁.le) (mem_Ici.mpr hK₂.le) hl
        linarith
      · have a := hκ (mem_Ici.mpr hK₂.le) (mem_Ici.mpr hK₁.le) hl
        have b := hG₁ (mem_Ici.mpr hK₂.le) (mem_Ici.mpr hK₁.le) hl
        have c := h12 K₂ hK₂.le
        linarith

/-- **Corollary 1, equilibrium sentence.** If arbitrage capital is supplied at the constant
required return `δ < G(0)`, the equilibrium gap is `δ`. -/
theorem tasapaino_vakiotuotto {G : ℝ → ℝ} {δ K : ℝ} (hδ : δ < G 0)
    (h : Tasapaino G (fun _ => δ) K) : G K = δ := by
  rcases h with ⟨rfl, h⟩ | ⟨-, h⟩
  · exact absurd h (not_le.mpr hδ)
  · exact h

/-! ## Proposition S1 (c): selection with entry -/

/-- **Proposition S1 (c), fixed point.** With `c = λσ²v > 0` and entry `I ≥ 0`, the capital in
error `A* = √(I/c)` is a fixed point of `A ↦ A + I - c A²`. -/
theorem valikoituminen_kiintopiste {c I : ℝ} (hc : 0 < c) (hI : 0 ≤ I) :
    Real.sqrt (I / c) + I - c * Real.sqrt (I / c) ^ 2 = Real.sqrt (I / c) := by
  rw [Real.sq_sqrt (div_nonneg hI hc.le)]
  field_simp
  ring

/-- **Proposition S1 (c), the gap at the fixed point** does not depend on `σ`, `v` or `ρ`:
`λ A* σ √(2v/π) = √(2λI/π)` with `A* = √(I/(λσ²v))`. -/
theorem valikoituminen_aukko {lam σ v I : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hv : 0 < v)
    (hI : 0 ≤ I) :
    lam * Real.sqrt (I / (lam * σ ^ 2 * v)) * σ * Real.sqrt (2 * v / Real.pi) =
      Real.sqrt (2 * lam * I / Real.pi) := by
  have hpi := Real.pi_pos
  have e1 : lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam.le).symm
  have e2 : σ = Real.sqrt (σ ^ 2) := (Real.sqrt_sq hσ.le).symm
  conv_lhs => rw [e1, e2]
  rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  rw [Real.sqrt_sq hlam.le, Real.sqrt_sq hσ.le]
  ring

/-- **Proposition S1 (c), local stability.** The derivative of the map at the fixed point,
`1 - 2√(cI)`, has absolute value below one when `0 < cI < 1`. -/
theorem valikoituminen_vakaa {c I : ℝ} (h0 : 0 < c * I) (h1 : c * I < 1) :
    |1 - 2 * Real.sqrt (c * I)| < 1 := by
  have hs0 : 0 < Real.sqrt (c * I) := Real.sqrt_pos.mpr h0
  have hs1 : Real.sqrt (c * I) < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt h0.le h1
  rw [abs_lt]; constructor <;> linarith

/-! ## Lemma 1: effective number -/

/-- **Lemma 1, effective number.** With `0 < ρ < 1` and `H(w) > 0`, the aggregate error equals that of
`N_eff = 1/((1-ρ)H + ρ) < 1/ρ` independent investors, whatever `N`. -/
theorem tehollinen_lukumaara {ρ H : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hH : 0 < H) :
    1 / ((1 - ρ) * H + ρ) < 1 / ρ := by
  apply one_div_lt_one_div_of_lt hρ0
  nlinarith

/-! ## Lemma S2: the beta-binomial herding model -/

/-- **Lemma S2, mean.** With `a = b̄(1-ρ)/ρ`, `b = (1-b̄)(1-ρ)/ρ`, the mean of the beta law is `b̄`. -/
theorem lemmaS2_keskiarvo {bb ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (bb * (1 - ρ) / ρ) / (bb * (1 - ρ) / ρ + (1 - bb) * (1 - ρ) / ρ) = bb := by
  have : (1 - ρ) ≠ 0 := by linarith
  field_simp
  ring

/-- **Lemma S2, correlation.** The pairwise correlation of the buy indicators, `1/(a+b+1)`, is `ρ`. -/
theorem lemmaS2_korrelaatio {bb ρ : ℝ} (hρ0 : 0 < ρ) :
    1 / (bb * (1 - ρ) / ρ + (1 - bb) * (1 - ρ) / ρ + 1) = ρ := by
  have : bb * (1 - ρ) / ρ + (1 - bb) * (1 - ρ) / ρ + 1 = 1 / ρ := by
    field_simp; ring
  rw [this, one_div_one_div]

/-! ## Theorem 5: choice of the persistence -/

/-- **Theorem 5, final step.** For every sample length `T`, deviation variance `v_d > 0`, value
innovation variance `σ_ξ² > 0` and margin `η > 0` there is `φ ∈ (0,1)` such that the condition
`2(1-φ)v_d ≤ σ_ξ²` of S4 holds and the Kullback-Leibler bound of S4,
`T (v_d/σ_r²)² (1-φ)³/(1+φ)` with `σ_r² = σ_ξ² + 2(1-φ)v_d`, is at most `2η²`; by Pinsker's inequality
the power of every level-`α` test is then at most `α + η`. -/
theorem theorem5_valinta (T : ℕ) {vd sx η : ℝ} (hvd : 0 < vd) (hsx : 0 < sx) (hη : 0 < η) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 1 ∧ 2 * (1 - φ) * vd ≤ sx ∧
      T * (vd / (sx + 2 * (1 - φ) * vd)) ^ 2 * (1 - φ) ^ 3 / (1 + φ) ≤ 2 * η ^ 2 := by
  set B : ℝ := T * (vd / sx) ^ 2 + 1 with hB
  have hB0 : 0 < B := by positivity
  set t : ℝ := min (1 / 2) (min (sx / (2 * vd)) (2 * η ^ 2 / B)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ sx / (2 * vd) := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ 2 * η ^ 2 / B := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1 - t, by linarith, by linarith, ?_, ?_⟩
  · have : t * (2 * vd) ≤ sx := by rwa [le_div_iff₀ (by positivity)] at ht2
    simp only [sub_sub_cancel]; nlinarith
  · simp only [sub_sub_cancel]
    have hr : vd / (sx + 2 * t * vd) ≤ vd / sx :=
      div_le_div_of_nonneg_left hvd.le hsx (by nlinarith)
    have hr0 : 0 ≤ vd / (sx + 2 * t * vd) := by positivity
    have hsq : (vd / (sx + 2 * t * vd)) ^ 2 ≤ (vd / sx) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have ht3' : t ^ 3 ≤ t := pow_le_of_le_one ht0.le (by linarith) (by norm_num)
    have hden : 1 ≤ 1 + (1 - t) := by linarith
    have hnum : (T : ℝ) * (vd / (sx + 2 * t * vd)) ^ 2 * t ^ 3 ≤ B * t := by
      have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      calc (T : ℝ) * (vd / (sx + 2 * t * vd)) ^ 2 * t ^ 3
          ≤ T * (vd / sx) ^ 2 * t := by gcongr
        _ ≤ B * t := by rw [hB]; nlinarith
    have hBt : B * t ≤ 2 * η ^ 2 := by rwa [le_div_iff₀ hB0, mul_comm] at ht3
    calc (T : ℝ) * (vd / (sx + 2 * t * vd)) ^ 2 * t ^ 3 / (1 + (1 - t))
        ≤ (T : ℝ) * (vd / (sx + 2 * t * vd)) ^ 2 * t ^ 3 :=
          div_le_self (by positivity) hden
      _ ≤ 2 * η ^ 2 := hnum.trans hBt

/-! ## Corollary 1: the capital requirement as a threshold -/

/-- **Corollary 1, threshold form.** If the floor gap `G_∞(K)` is strictly decreasing in arbitrage
capital and `K*` solves `G_∞(K*) = δ`, the count reading holds (`δ > G_∞(K)`, Theorem 4) if and only
if `K > K*`. -/
theorem korollaari1_kynnys {G : ℝ → ℝ} (hG : StrictAntiOn G (Ici 0)) {K Kst δ : ℝ}
    (hK : 0 ≤ K) (hKst : 0 ≤ Kst) (h : G Kst = δ) : G K < δ ↔ Kst < K := by
  rw [← h]
  constructor
  · intro hlt
    by_contra hle
    rw [not_lt] at hle
    rcases hle.lt_or_eq with hl | rfl
    · exact absurd (hG (mem_Ici.mpr hK) (mem_Ici.mpr hKst) hl) (not_lt.mpr hlt.le)
    · exact lt_irrefl _ hlt
  · intro hl
    exact hG (mem_Ici.mpr hKst) (mem_Ici.mpr hK) hl

/-- **Corollary 1, monotonicity.** If the floor gap rises pointwise (larger `ρ`, hence larger
`s_∞ = Aσ√ρ`), the capital requirement does not fall. -/
theorem korollaari1_monotoninen {G₁ G₂ : ℝ → ℝ} (hG₂ : StrictAntiOn G₂ (Ici 0))
    (h12 : ∀ K, 0 ≤ K → G₁ K ≤ G₂ K) {K₁ K₂ δ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (e₁ : G₁ K₁ = δ) (e₂ : G₂ K₂ = δ) : K₁ ≤ K₂ := by
  by_contra hlt
  rw [not_le] at hlt
  have := hG₂ (mem_Ici.mpr hK₂) (mem_Ici.mpr hK₁) hlt
  have := h12 K₁ hK₁
  linarith

end Teesi
