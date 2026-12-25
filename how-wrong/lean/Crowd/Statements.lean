import Teesi.Paperi
import Teesi.Harkittu
import Teesi.Tasapaino
import Fama.Composition

/-!
# The appendix statements, one theorem per sentence

Each theorem below has the hypotheses and the conclusion of the sentence in Appendix A
(`appendix_a_crowd.tex`) or Appendix D (`appendix_d_data.tex`) that it is named after, with two
limits: `groups_and_persons` leaves out random weights (so also the bound on the effective group
size), and `choice_of_theta` is one arithmetic step of Theorem A.8, not the theorem.
The proofs rest on the copied files in `Teesi/` and `Fama/`.

Numbers below are the printed ones: Assumption A.1 (the price comes from inside), Proposition A.2
(closed population), Theorem A.3 (coverage), Lemma A.4 (floor of likeness), Assumption A.5 (demand
and correction), Theorem A.6 (composition), Proposition A.7 (closed form), Theorem A.8 (tests on
returns), Lemma D.1 (groups and persons).

Conventions: `E` is any real normed space (so `ℝ^q` with any norm); `X i` is the valuation of
investor `i`, `w i` the weight, `μ₀` the value. Where the value or the set `S` is random, the
statements are applied state by state.
-/

open Finset MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace Crowd

universe u
variable {ι : Type u} [Fintype ι]

/-! ## Proposition A.2: a closed population -/

theorem closed_population [Nonempty ι] (X : ι → ℝ) (x : ι → ℝ → ℝ)
    (hpos : ∀ i p, p < X i → 0 < x i p) (hneg : ∀ i p, X i < p → x i p < 0)
    {p : ℝ} (hclear : ∑ i, x i p = 0) :
    (∃ i, X i ≤ p) ∧ (∃ j, p ≤ X j) :=
  ⟨(Teesi.prop1_valissa X x hpos hneg hclear).1,
    (Teesi.prop1_valissa X x hpos hneg hclear).2.1⟩

theorem closed_population_linear [Nonempty ι] (X a : ι → ℝ) (ha : ∀ i, 0 < a i) {p : ℝ}
    (hclear : ∑ i, a i * (X i - p) = 0) :
    p = ∑ i, (a i / ∑ j, a j) * X i :=
  Teesi.prop1_lineaarinen X a ha hclear

/-! ## Theorem A.3: coverage, under Assumption A.1 (`p` in the hull of the weighted valuations) -/

section Coverage
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coverage_i (X : ι → E) (w : ι → ℝ) (μ₀ p : E)
    (hA0 : p ∈ convexHull ℝ (X '' {i | 0 < w i})) :
    Metric.infDist μ₀ (convexHull ℝ (X '' {i | 0 < w i})) ≤ ‖p - μ₀‖ :=
  Teesi.theorem1_i hA0 μ₀

theorem coverage_ii (X : ι → E) (w : ι → ℝ) (S : Set E) (hS : ∀ i, X i ∈ S) (μ₀ p : E)
    (hA0 : p ∈ convexHull ℝ (X '' {i | 0 < w i})) :
    Metric.infDist μ₀ (convexHull ℝ S) ≤ ‖p - μ₀‖ :=
  Teesi.theorem1_ii (by rintro _ ⟨i, -, rfl⟩; exact hS i) hA0 μ₀

/-- One `d > 0` for every number of investors, all weights and every population from `S`. -/
theorem coverage_ii_uniform (S : Set E) (μ₀ : E) (hμ : μ₀ ∉ closure (convexHull ℝ S)) :
    ∃ d > 0, ∀ (κ : Type u) [Fintype κ] (X : κ → E) (w : κ → ℝ) (p : E),
      (∀ i, X i ∈ S) → p ∈ convexHull ℝ (X '' {i | 0 < w i}) → d ≤ ‖p - μ₀‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun κ _ X w p hX hp => ?_⟩
    have h0 : X '' {i | 0 < w i} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨i, -, rfl⟩
      exact (h ▸ hX i : X i ∈ (∅ : Set E))
    rw [h0, convexHull_empty] at hp
    exact hp.elim
  · have hne : (closure (convexHull ℝ S)).Nonempty := (h.mono (subset_convexHull ℝ S)).closure
    have hd : 0 < Metric.infDist μ₀ (convexHull ℝ S) := by
      rw [← Metric.infDist_closure]
      exact (isClosed_closure.notMem_iff_infDist_pos hne).mp hμ
    exact ⟨_, hd, fun κ _ X w p hX hp => coverage_ii X w S hX μ₀ p hp⟩

theorem coverage_iii (X : ι → E) (w : ι → ℝ) (x₁ μ₀ p : E) (h : ∀ i, X i = x₁)
    (hA0 : p ∈ convexHull ℝ (X '' {i | 0 < w i})) :
    p - μ₀ = x₁ - μ₀ := by
  have hsub : X '' {i | 0 < w i} ⊆ {x₁} := by
    rintro _ ⟨i, -, rfl⟩; exact h i
  have := convexHull_mono (𝕜 := ℝ) hsub hA0
  rw [convexHull_singleton] at this
  rw [Set.mem_singleton_iff.mp this]

theorem coverage_iv (X : ι → ℝ) (w : ι → ℝ) (μ₀ b p : ℝ) (h : ∀ i, μ₀ + b ≤ X i)
    (hA0 : p ∈ convexHull ℝ (X '' {i | 0 < w i})) :
    b ≤ p - μ₀ := by
  have hsub : X '' {i | 0 < w i} ⊆ Set.Ici (μ₀ + b) := by
    rintro _ ⟨i, -, rfl⟩; exact h i
  have := convexHull_min hsub (convex_Ici (μ₀ + b)) hA0
  have : μ₀ + b ≤ p := this
  linarith

/-- (v): a finite population with valuations in `S` and a weighted mean as price. -/
theorem coverage_v (S : Set E) (μ₀ : E) (hμ : μ₀ ∈ closure (convexHull ℝ S)) (η : ℝ)
    (hη : 0 < η) :
    ∃ (κ : Type) (_ : Fintype κ) (P : Teesi.Populaatio κ E),
      (∀ i, P.arvio i ∈ S) ∧ ‖Teesi.hinta P - μ₀‖ ≤ η := by
  obtain ⟨κ, hκ, P, hP, hlt⟩ := Teesi.kattavuus_riittaa hμ η hη
  exact ⟨κ, hκ, P, hP, hlt.le⟩

/-- (vi): `2N + 2` investors, equal weights, `N + 1` of them at the value. -/
theorem coverage_vi (X μ₀ : E) (N : ℕ) :
    μ₀ ∈ convexHull ℝ ({μ₀, X} : Set E) ∧
    ∃ P : Teesi.Populaatio (Fin (N + 1) ⊕ Fin (N + 1)) E,
      Fintype.card (Fin (N + 1) ⊕ Fin (N + 1)) = 2 * N + 2 ∧
      (∀ i, P.paino i = 1 / ((2 * N + 2 : ℕ) : ℝ)) ∧
      (∀ j, P.arvio (Sum.inl j) = μ₀) ∧ (∀ j, P.arvio (Sum.inr j) = X) ∧
      ‖Teesi.hinta P - μ₀‖ = ‖X - μ₀‖ / 2 := by
  have : NeZero ((N + 1) + (N + 1)) := ⟨by omega⟩
  refine ⟨subset_convexHull ℝ _ (Set.mem_insert _ _),
    Teesi.kaksiRyhmaa (N + 1) (N + 1) μ₀ X, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · intro i
    show (1 : ℝ) / (((N + 1) + (N + 1) : ℕ) : ℝ) = 1 / ((2 * N + 2 : ℕ) : ℝ)
    congr 2; omega
  · have hr : ((N + 1 : ℕ) : ℝ) / (((N + 1) + (N + 1) : ℕ) : ℝ) = 1 / 2 := by
      push_cast
      field_simp
      ring
    rw [Teesi.kaksiRyhmaa_virhe, hr, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring

end Coverage

/-! ## Lemma A.4: the floor of likeness -/

theorem floor_of_likeness [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ι → Ω → ℝ} {σ ρ : ℝ} (h1 : Fama.A1 μ ε σ)
    (h2 : Fama.A2 μ ε σ ρ) (hρ1 : ρ ≤ 1) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    Var[Fama.agg w ε; μ] = σ ^ 2 * ((1 - ρ) * Fama.herf w + ρ) ∧
      ρ * σ ^ 2 ≤ Var[Fama.agg w ε; μ] :=
  ⟨Fama.lemma1_var h1 h2 w hw, Fama.lemma1_var_floor h1 h2 hρ1 w hw⟩

/-! ## Theorem A.6: composition, not number, under Assumption A.5 -/

theorem composition {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} {f : Ω → ℝ} {u : Fin N → Ω → ℝ} {σu A lam K : ℝ} (w β : Fin N → ℝ)
    (hf : Measurable f) (hfi : Integrable f μ) (hu : ∀ i, MemLp (u i) 2 μ)
    (hcond : ∀ i, μ[u i | MeasurableSpace.comap f Real.measurableSpace] =ᵐ[μ] 0)
    (horth : ∀ i j, i ≠ j → ∫ ω, u i ω * u j ω ∂μ = 0)
    (hvar : ∀ i, ∫ ω, u i ω ^ 2 ∂μ ≤ σu ^ 2) (hσ : 0 ≤ σu)
    (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hK : 0 ≤ K) :
    let G := Fama.gapD μ lam K (Fama.demand (fun i => A * w i) β f u)
    let L := Fama.Lfloor μ lam K (∑ i, A * w i * β i) f
    (L ≤ G ∧ G ≤ L + lam * A * σu * Real.sqrt (Fama.herf w)) ∧
      (∀ δ : ℝ, L < δ → ∀ n : ℕ, 0 < n → Fama.herf w ≤ 1 / n →
        (lam * A * σu) ^ 2 / (δ - L) ^ 2 ≤ n → G ≤ δ) := by
  intro G L
  have h : Fama.CompositionHyp μ f u σu :=
    ⟨hfi, hf, hu, fun i g hg hb => Fama.condMeanZero_of_condExp hf
      ((hu i).integrable one_le_two) (hcond i) g hg hb, horth, hvar, hσ⟩
  have h3 := Fama.theorem3 h (fun i => A * w i) β hlam hK
  rw [Fama.sqrt_sum_capital hA] at h3
  refine ⟨⟨h3.1, h3.2.trans (le_of_eq ?_)⟩, fun δ hδ n hn hH hbig =>
    Fama.theorem3_eff h w β hA hlam hK hn hH hδ hbig⟩
  show L + lam * σu * (A * Real.sqrt (Fama.herf w)) = _
  ring

theorem composition_floor_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {lam K B B' : ℝ} (hlam : 0 ≤ lam)
    (hB : |B| ≤ |B'|) : Fama.Lfloor μ lam K B f ≤ Fama.Lfloor μ lam K B' f :=
  Fama.Lfloor_mono hf hlam hB

/-! ## After Proposition A.7: the directions in `s` and `K`, for any fixed law of `Z = D/s`
with a finite mean -/

theorem directions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ : Integrable Z μ) {lam s s' K K' : ℝ} (hlam : 0 ≤ lam) (hs0 : 0 ≤ s)
    (hs : s ≤ s') (hK : K' ≤ K) :
    lam * ∫ ω, max (|s * Z ω| - K) 0 ∂μ ≤ lam * ∫ ω, max (|s' * Z ω| - K') 0 ∂μ := by
  have h := Fama.prop1_iv (μ := μ) hZ hlam hs hK
  simp only [Fama.gapOf] at h
  simpa only [abs_mul, abs_of_nonneg hs0, abs_of_nonneg (hs0.trans hs)] using h

/-! ## Theorem A.8, last arithmetic step only: the choice of `ϑ`

Not here: the bound on the relative entropy itself, Gershgorin, Pinsker, the choice of the gap
variance `v`, the statement on the power of tests. -/

/-- Every `ϑ` below one that is as close to one as the text says satisfies the two conditions:
the variance condition and the bound `KL ≤ 2 η²` (stated for the bound on KL). Here `v` is the
gap variance and `sx` is `σ_ξ²`. -/
theorem choice_of_theta (T : ℕ) (hT : 0 < T) {v sx η ϑ : ℝ} (hv : 0 < v) (hsx : 0 < sx)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (h : 1 - ϑ ≤ min ((2 * η ^ 2 * sx ^ 2 / (T * v ^ 2)) ^ ((1 : ℝ) / 3)) (sx / (2 * v))) :
    2 * (1 - ϑ) * v ≤ sx ∧
      T * (v / (sx + 2 * (1 - ϑ) * v)) ^ 2 * (1 - ϑ) ^ 3 / (1 + ϑ) ≤ 2 * η ^ 2 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set t := 1 - ϑ with ht
  have ht0 : 0 < t := by linarith
  have h2 : t ≤ sx / (2 * v) := h.trans (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * v)).mp h2
    nlinarith
  · have hX : (0 : ℝ) ≤ 2 * η ^ 2 * sx ^ 2 / (T * v ^ 2) := by positivity
    have h3 : t ^ 3 ≤ 2 * η ^ 2 * sx ^ 2 / (T * v ^ 2) := by
      have h1 := h.trans (min_le_left _ _)
      have := pow_le_pow_left₀ ht0.le h1 3
      rwa [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hX,
        show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at this
    have hr : v / (sx + 2 * t * v) ≤ v / sx :=
      div_le_div_of_nonneg_left hv.le hsx (by nlinarith)
    have hr0 : 0 ≤ v / (sx + 2 * t * v) := by positivity
    have hsq := pow_le_pow_left₀ hr0 hr 2
    calc (T : ℝ) * (v / (sx + 2 * t * v)) ^ 2 * t ^ 3 / (1 + ϑ)
        ≤ (T : ℝ) * (v / (sx + 2 * t * v)) ^ 2 * t ^ 3 :=
          div_le_self (by positivity) (by linarith)
      _ ≤ (T : ℝ) * (v / sx) ^ 2 * (2 * η ^ 2 * sx ^ 2 / (T * v ^ 2)) := by gcongr
      _ = 2 * η ^ 2 := by field_simp

/-- Such a `ϑ` in `(0, 1)` exists. -/
theorem choice_of_theta_exists (T : ℕ) {v sx η : ℝ} (hv : 0 < v) (hsx : 0 < sx) (hη : 0 < η) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ < 1 ∧ 2 * (1 - ϑ) * v ≤ sx ∧
      T * (v / (sx + 2 * (1 - ϑ) * v)) ^ 2 * (1 - ϑ) ^ 3 / (1 + ϑ) ≤ 2 * η ^ 2 :=
  Teesi.theorem5_valinta T hv hsx hη

/-! ## Lemma D.1: groups and persons, equal weights only

Not here: random trade sizes and the bound `n_eff ≤ π n`, which also covers equal trade sizes when
only some members trade. -/

/-- Two disjoint groups of `n` persons: the correlation of their averages, and `ρ` recovered
from it. -/
theorem groups_and_persons {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ε : Fin n ⊕ Fin n → Ω → ℝ} {σ ρ : ℝ} (h1 : Fama.A1 μ ε σ)
    (h2 : Fama.A2 μ ε σ ρ) (hσ : σ ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hn : 0 < n) :
    let r := cov[Fama.agg (Fama.leftMean n) ε, Fama.agg (Fama.rightMean n) ε; μ] /
      Real.sqrt (Var[Fama.agg (Fama.leftMean n) ε; μ] * Var[Fama.agg (Fama.rightMean n) ε; μ])
    r = ρ / (ρ + (1 - ρ) / n) ∧ ρ = r / (n * (1 - r) + r) := by
  intro r
  have hr : r = Fama.rk ρ n := (Fama.lemma3_prob h1 h2 hσ hρ0 hρ1 hn).2.2.2
  refine ⟨hr, ?_⟩
  rw [hr]
  rcases hρ0.eq_or_lt with h0 | hpos
  · subst h0; simp [Fama.rk]
  · exact Fama.lemma3_inverse ρ n hpos hρ1 (by exact_mod_cast hn)

end Crowd
