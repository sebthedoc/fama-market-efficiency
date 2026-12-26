import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Data.EReal.Inv
/-!
# Betting less often never helps

Conjecture 1 of C.-H. Hsieh, B. R. Barmish and J. A. Gubner, "At What Frequency Should the Kelly
Bettor Bet?" (American Control Conference 2018, arXiv 1801.06737v2), and the same step for many
assets in the setting of C.-H. Hsieh, "On Asymptotic Log-Optimal Buy-and-Hold Strategy" (arXiv
2103.04898v1). His Conjecture 4.1, the comparison with `n = 1` only, comes out as well; it was
already a consequence of Algoet and Cover (Annals of Probability, 1988).

A bettor puts the share `K` of the wealth on a bet and does not touch it for `n` rounds. The best
expected logarithmic growth per round does not rise when `n` grows by one.

Order of the file: the inequality of Loomis and Whitney for product probability measures
(`loomis_whitney`), the first-order condition for the best weights (`first_order`, `best_weights`),
the step from `n` to `n+1` (`one_more`), many assets (`optGrowthAssets_succ_le`), and at the end the
statements in the notation of their authors (`conjecture_one`, `conjecture_four_one`).
Expected logarithms are taken in `[-∞, ∞]`, with `log 0 = -∞` (`Elog`). `g_n*` is the supremum over
the allowed bets; it equals the maximum wherever that exists (`conjecture_one_attained`).
-/
set_option linter.deprecated false
set_option linter.unusedVariables false
open MeasureTheory Finset
open scoped ENNReal
namespace BetFreq
variable {E : Type*} [MeasurableSpace E]

/-- Integrate the first coordinate apart. -/
theorem lintegral_cons (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ)
    (f : (Fin (n+1) → E) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin (n+1) => μ)
      = ∫⁻ y, ∫⁻ t, f (Fin.cons t y : Fin (n+1) → E) ∂μ ∂(Measure.pi fun _ : Fin n => μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [← h.lintegral_comp hf, lintegral_prod_symm]
  · refine lintegral_congr fun y => lintegral_congr fun t => ?_
    congr 1
    exact Fin.insertNth_zero' t y
  · exact (hf.comp h.measurable).aemeasurable

theorem measurable_cons (n : ℕ) :
    Measurable (fun p : E × (Fin n → E) => (Fin.cons p.1 p.2 : Fin (n+1) → E)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem measurable_removeNth (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun x : Fin (n+1) → E => (i.removeNth x : Fin n → E)) :=
  measurable_pi_iff.2 fun j => measurable_pi_apply _

/-- The inequality of Loomis and Whitney for a product of equal probability measures. -/
theorem loomis_whitney (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ F : Fin (n+2) → (Fin (n+1) → E) → ℝ≥0∞, (∀ i, Measurable (F i)) →
    ∫⁻ x, ∏ i, F i (i.removeNth x) ^ (1/((n:ℝ)+1)) ∂(Measure.pi fun _ : Fin (n+2) => μ)
      ≤ ∏ i, (∫⁻ y, F i y ∂(Measure.pi fun _ : Fin (n+1) => μ)) ^ (1/((n:ℝ)+1)) := by
  induction n with
  | zero =>
    intro F hF
    rw [lintegral_cons]
    swap
    · exact Finset.measurable_prod _ fun i _ =>
        ((hF i).comp (measurable_removeNth _ i)).pow_const _
    have p2 : ∀ g : Fin (0+2) → ℝ≥0∞, ∏ i, g i = g 0 * g 1 := fun g => Fin.prod_univ_two g
    simp only [p2, Nat.cast_zero, zero_add, div_one, ENNReal.rpow_one]
    have e0 : ∀ (t : E) (y : Fin 1 → E), (0 : Fin 2).removeNth (Fin.cons t y : Fin 2 → E) = y := by
      intro t y; simp
    have e1 : ∀ (t : E) (y : Fin 1 → E),
        (1 : Fin 2).removeNth (Fin.cons t y : Fin 2 → E) = fun _ => t := by
      intro t y; funext j; fin_cases j; rfl
    simp only [e0, e1]
    have m1 : Measurable fun t : E => F 1 (fun _ => t) :=
      (hF 1).comp (measurable_pi_iff.2 fun _ => measurable_id)
    simp_rw [lintegral_const_mul _ m1]
    rw [lintegral_mul_const _ (hF 0)]
    refine le_of_eq ?_
    congr 1
    rw [lintegral_cons μ 0 (F 1) (hF 1)]
    have e2 : ∀ y : Fin 0 → E, ∫⁻ t, F 1 (Fin.cons t y : Fin 1 → E) ∂μ = ∫⁻ t, F 1 (fun _ => t) ∂μ := by
      intro y
      refine lintegral_congr fun t => ?_
      congr 1; funext j; fin_cases j; rfl
    have e3 := lintegral_congr (μ := Measure.pi fun _ : Fin 0 => μ) e2
    refine Eq.trans ?_ e3.symm
    rw [lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    intro F hF
    set p : ℝ := 1/(((n+1:ℕ):ℝ)+1) with hp
    set q : ℝ := 1/((n:ℝ)+1) with hq
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hp0 : 0 < p := by rw [hp]; positivity
    have hp' : p = 1/((n:ℝ)+2) := by rw [hp]; push_cast; ring_nf
    have hpq : q * (1-p) = p := by rw [hp', hq]; field_simp; ring
    have hp1 : 0 ≤ 1 - p := by
      have : p ≤ 1 := by rw [hp', div_le_one (by linarith)]; linarith
      linarith
    let H : Fin (n+2) → (Fin (n+1) → E) → ℝ≥0∞ :=
      fun j z => ∫⁻ t, F j.succ (Fin.cons t z) ∂μ
    have hH : ∀ j, Measurable (H j) := fun j =>
      Measurable.lintegral_prod_left' (f := fun p : E × (Fin (n+1) → E) => F j.succ (Fin.cons p.1 p.2))
        ((hF j.succ).comp (measurable_cons _))
    have hHi : ∀ j, ∫⁻ z, H j z ∂(Measure.pi fun _ : Fin (n+1) => μ)
        = ∫⁻ y, F j.succ y ∂(Measure.pi fun _ : Fin (n+2) => μ) := fun j =>
      (lintegral_cons μ (n+1) _ (hF j.succ)).symm
    rw [lintegral_cons]
    swap
    · exact Finset.measurable_prod _ fun i _ =>
        ((hF i).comp (measurable_removeNth _ i)).pow_const _
    have es : ∀ (t : E) (y : Fin (n+2) → E) (j : Fin (n+2)),
        (j.succ).removeNth (Fin.cons t y : Fin (n+3) → E) = Fin.cons t (j.removeNth y) := by
      intro t y j; funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [Fin.removeNth]
      · simp [Fin.removeNth]
    have step1 : ∀ y : Fin (n+2) → E,
        ∫⁻ t, ∏ i, F i (i.removeNth (Fin.cons t y : Fin (n+3) → E)) ^ p ∂μ
          ≤ F 0 y ^ p * (∏ j, H j (j.removeNth y) ^ q) ^ (1-p) := by
      intro y
      have : ∀ t : E, ∏ i, F i (i.removeNth (Fin.cons t y : Fin (n+3) → E)) ^ p
          = F 0 y ^ p * ∏ j : Fin (n+2), F j.succ (Fin.cons t (j.removeNth y)) ^ p := by
        intro t
        rw [Fin.prod_univ_succ]
        congr 1
        exact Finset.prod_congr rfl fun j _ => by rw [es]
      simp_rw [this]
      have mj : ∀ j : Fin (n+2), Measurable fun t : E => F j.succ (Fin.cons t (j.removeNth y)) :=
        fun j => (hF j.succ).comp ((measurable_cons _).comp (measurable_id.prodMk measurable_const))
      rw [lintegral_const_mul _ (Finset.measurable_prod _ fun j _ => (mj j).pow_const _)]
      gcongr
      refine (ENNReal.lintegral_prod_norm_pow_le (μ := μ) univ (fun j _ => (mj j).aemeasurable)
        (p := fun _ => p) ?_ (fun _ _ => hp0.le)).trans (le_of_eq ?_)
      · simp [hp']; field_simp
      · rw [← ENNReal.prod_rpow_of_nonneg hp1]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_mul, hpq]
    refine (lintegral_mono step1).trans ?_
    have mG : Measurable fun y : Fin (n+2) → E => ∏ j, H j (j.removeNth y) ^ q :=
      Finset.measurable_prod _ fun j _ => ((hH j).comp (measurable_removeNth _ j)).pow_const _
    have step2 := ENNReal.lintegral_mul_norm_pow_le (μ := Measure.pi fun _ : Fin (n+2) => μ)
      (hF 0).aemeasurable mG.aemeasurable hp0.le hp1 (by ring)
    refine step2.trans ?_
    rw [Fin.prod_univ_succ]
    gcongr
    refine (ENNReal.rpow_le_rpow (ih H hH) hp1).trans (le_of_eq ?_)
    rw [← ENNReal.prod_rpow_of_nonneg hp1]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← ENNReal.rpow_mul, hpq, hHi]

/-- First-order condition: if moving from the wealth `f` towards the wealth `g` never raises the
expected logarithm, then `g / f` has mean at most one. -/
theorem first_order {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) (c M : ℝ) (hc : 0 < c)
    (hfc : ∀ x, c ≤ f x) (hfM : ∀ x, f x ≤ M) (hgc : ∀ x, c ≤ g x) (hgM : ∀ x, g x ≤ M)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫ x, Real.log ((1-t) * f x + t * g x) ∂P ≤ ∫ x, Real.log (f x) ∂P) :
    ∫ x, g x / f x ∂P ≤ 1 := by
  have hbl : ∀ u : Ω → ℝ, Measurable u → (∀ x, c ≤ u x) → (∀ x, u x ≤ M) →
      Integrable (fun x => Real.log (u x)) P := by
    intro u hu h1 h2
    refine Integrable.of_bound (hu.log.aestronglyMeasurable) (max |Real.log c| |Real.log M|)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (Real.log_le_log hc (h1 x))
      (Real.log_le_log (hc.trans_le (h1 x)) (h2 x))
  have hf0 : ∀ x, 0 < f x := fun x => hc.trans_le (hfc x)
  have hg0 : ∀ x, 0 < g x := fun x => hc.trans_le (hgc x)
  have hr0 : ∀ x, 0 < g x / f x := fun x => div_pos (hg0 x) (hf0 x)
  have hrM : ∀ x, g x / f x ≤ M / c := fun x =>
    div_le_div₀ ((hg0 x).le.trans (hgM x)) (hgM x) hc (hfc x)
  have hri : Integrable (fun x => g x / f x) P :=
    Integrable.of_bound (hg.div hf).aestronglyMeasurable (M/c)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (hr0 x)]; exact hrM x)
  obtain ⟨x0⟩ : Nonempty Ω := P.nonempty_of_neZero
  set B : ℝ := M / c + 1 with hB
  have hB1 : 1 ≤ B := by have := (hr0 x0).trans_le (hrM x0); linarith
  have key : ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∫ x, g x / f x ∂P - 1 ≤ 2 * B^2 * t := by
    intro t ht ht2
    have hpt : ∀ x, t * (g x / f x - 1) - 2 * B^2 * t^2
        ≤ Real.log ((1-t) * f x + t * g x) - Real.log (f x) := by
      intro x
      set r := g x / f x with hr
      have hgr : g x = r * f x := by rw [hr, div_mul_cancel₀ _ (hf0 x).ne']
      have hy : 1/2 ≤ 1 + t * (r - 1) := by nlinarith [mul_pos ht (hr0 x)]
      have e : (1-t) * f x + t * g x = (1 + t * (r-1)) * f x := by rw [hgr]; ring
      rw [e, Real.log_mul (by linarith) (hf0 x).ne', add_sub_cancel_right]
      have h1 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1 + t * (r-1) by linarith)
      refine le_trans ?_ h1
      set s := t * (r-1) with hs
      have hsB : s^2 ≤ B^2 * t^2 := by
        have : (r-1)^2 ≤ B^2 := by
          have a1 := hr0 x; have a2 := hrM x
          apply sq_le_sq'
          · linarith
          · linarith
        rw [hs, mul_pow]; nlinarith [sq_nonneg t]
      have : 1 - (1+s)⁻¹ = s - s^2/(1+s) := by
        have : (1+s) ≠ 0 := by linarith
        field_simp; ring
      rw [this]
      have : s^2/(1+s) ≤ 2 * s^2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg s]
      linarith
    have i0 : Integrable (fun x => t * (g x / f x - 1)) P :=
      (hri.sub (integrable_const 1)).const_mul t
    have i1 : Integrable (fun x => t * (g x / f x - 1) - 2 * B^2 * t^2) P :=
      i0.sub (integrable_const _)
    have i2 := hbl f hf hfc hfM
    have i3 := hbl (fun x => (1-t) * f x + t * g x)
      ((hf.const_mul _).add (hg.const_mul _))
      (fun x => by nlinarith [hfc x, hgc x]) (fun x => by nlinarith [hfM x, hgM x])
    have := integral_mono i1 (i3.sub i2) hpt
    have e1 : ∫ x, (t * (g x / f x - 1) - 2 * B^2 * t^2) ∂P
        = t * (∫ x, g x / f x ∂P - 1) - 2 * B^2 * t^2 := by
      rw [integral_sub i0 (integrable_const _),
        integral_const_mul, integral_sub hri (integrable_const 1)]
      simp
    have e2 := integral_sub i3 i2
    simp only [Pi.sub_apply] at this
    rw [e1, e2] at this
    have h3 := h t ht (by linarith)
    have : t * (∫ x, g x / f x ∂P - 1) ≤ t * (2 * B^2 * t) := by nlinarith
    exact le_of_mul_le_mul_left this ht
  by_contra hcon
  push Not at hcon
  set d := ∫ x, g x / f x ∂P - 1 with hd
  have hd0 : 0 < d := by linarith
  have hB2 : 0 < 2 * B^2 := by positivity
  have k := key (min (1/2) (d / (2 * (2 * B^2)))) (by positivity) (min_le_left _ _)
  have : 2 * B^2 * min (1/2) (d / (2 * (2 * B^2))) ≤ d/2 := by
    calc _ ≤ 2 * B^2 * (d / (2 * (2 * B^2))) := by gcongr; exact min_le_right _ _
      _ = d/2 := by field_simp
  linarith

/-! ### Wealth of a holder who does not trade for `n` periods -/
variable {J : Type*} [Fintype J]

/-- Product of the gross returns of asset `j` over `n` periods. -/
def gross (ρ : E → J → ℝ) (n : ℕ) (j : J) (x : Fin n → E) : ℝ := ∏ k, ρ (x k) j
/-- Wealth after `n` periods from the weights `w`, starting from one. -/
def wealth (ρ : E → J → ℝ) (n : ℕ) (w : J → ℝ) (x : Fin n → E) : ℝ := ∑ j, w j * gross ρ n j x

/-- Returns are measurable, between `0` and `M`, and asset `j₀` returns at least `c > 0`. -/
structure Good (ρ : E → J → ℝ) (j₀ : J) (c M : ℝ) : Prop where
  meas : ∀ j, Measurable fun e => ρ e j
  nonneg : ∀ e j, 0 ≤ ρ e j
  le : ∀ e j, ρ e j ≤ M
  one_le : 1 ≤ M
  safe : ∀ e, c ≤ ρ e j₀
  pos : 0 < c

section
variable {ρ : E → J → ℝ} {j₀ : J} {c M : ℝ}

theorem gross_meas (h : Good ρ j₀ c M) (n : ℕ) (j : J) : Measurable (gross ρ n j) :=
  Finset.measurable_prod _ fun k _ => (h.meas j).comp (measurable_pi_apply k)
theorem gross_nonneg (h : Good ρ j₀ c M) (n : ℕ) (j : J) (x : Fin n → E) : 0 ≤ gross ρ n j x :=
  Finset.prod_nonneg fun k _ => h.nonneg _ _
theorem gross_le (h : Good ρ j₀ c M) (n : ℕ) (j : J) (x : Fin n → E) : gross ρ n j x ≤ M^n := by
  unfold gross
  calc _ ≤ ∏ _k : Fin n, M := Finset.prod_le_prod₀ (fun k _ => h.nonneg _ _) fun k _ => h.le _ _
    _ = M^n := by simp
theorem gross_safe (h : Good ρ j₀ c M) (n : ℕ) (x : Fin n → E) : c^n ≤ gross ρ n j₀ x := by
  unfold gross
  calc c^n = ∏ _k : Fin n, c := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun k _ => h.pos.le) fun k _ => h.safe _
theorem wealth_meas (h : Good ρ j₀ c M) (n : ℕ) (w : J → ℝ) : Measurable (wealth ρ n w) :=
  Finset.measurable_sum _ fun j _ => (gross_meas h n j).const_mul _
theorem wealth_nonneg (h : Good ρ j₀ c M) (n : ℕ) {w : J → ℝ} (hw : w ∈ stdSimplex ℝ J)
    (x : Fin n → E) : 0 ≤ wealth ρ n w x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw.1 j) (gross_nonneg h n j x)
theorem wealth_le (h : Good ρ j₀ c M) (n : ℕ) {w : J → ℝ} (hw : w ∈ stdSimplex ℝ J)
    (x : Fin n → E) : wealth ρ n w x ≤ M^n := by
  calc wealth ρ n w x ≤ ∑ j, w j * M^n :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (gross_le h n j x) (hw.1 j)
    _ = M^n := by rw [← Finset.sum_mul, hw.2, one_mul]
theorem wealth_ge (h : Good ρ j₀ c M) (n : ℕ) {w : J → ℝ} (hw : w ∈ stdSimplex ℝ J) {d : ℝ}
    (hd : d ≤ w j₀) (x : Fin n → E) : d * c^n ≤ wealth ρ n w x := by
  have h1 : d * c^n ≤ w j₀ * gross ρ n j₀ x := by
    have := gross_safe h n x
    have hc : (0:ℝ) ≤ c^n := pow_nonneg h.pos.le n
    calc d * c^n ≤ w j₀ * c^n := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left this (hw.1 j₀)
  exact h1.trans (Finset.single_le_sum (f := fun j => w j * gross ρ n j x)
    (fun j _ => mul_nonneg (hw.1 j) (gross_nonneg h n j x)) (Finset.mem_univ j₀))

theorem log_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {u : Ω → ℝ} (hu : Measurable u) {a b : ℝ} (ha : 0 < a) (h1 : ∀ x, a ≤ u x) (h2 : ∀ x, u x ≤ b) :
    Integrable (fun x => Real.log (u x)) P :=
  Integrable.of_bound (hu.log.aestronglyMeasurable) (max |Real.log a| |Real.log b|)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs (Real.log_le_log ha (h1 x))
        (Real.log_le_log (ha.trans_le (h1 x)) (h2 x)))

/-- The best weights among those that keep at least `d` in the safe asset, and what the
first-order condition says about every single asset. -/
theorem best_weights [DecidableEq J] (h : Good ρ j₀ c M) (μ : Measure E) [IsProbabilityMeasure μ]
    (n : ℕ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ k ∈ stdSimplex ℝ J, d ≤ k j₀ ∧ ∀ j,
      ∫ y, gross ρ n j y / wealth ρ n k y ∂(Measure.pi fun _ : Fin n => μ) ≤ 1/(1-d) := by
  have hcn : 0 < d * c^n := mul_pos hd (pow_pos h.pos n)
  let D : Set (J → ℝ) := stdSimplex ℝ J ∩ {w | d ≤ w j₀}
  have hD : IsCompact D := (isCompact_stdSimplex ℝ J).inter_right
    (isClosed_le continuous_const (continuous_apply j₀))
  have hmem0 : ∀ j, (fun i => (1-d) * (Pi.single j 1 : J → ℝ) i + d * (Pi.single j₀ 1 : J → ℝ) i) ∈ D := by
    intro j
    refine ⟨convex_stdSimplex ℝ J (single_mem_stdSimplex ℝ j) (single_mem_stdSimplex ℝ j₀)
      (by linarith) hd.le (by ring), ?_⟩
    have : 0 ≤ (Pi.single j 1 : J → ℝ) j₀ := (single_mem_stdSimplex ℝ j).1 j₀
    simp only [Set.mem_setOf_eq, Pi.single_eq_same]
    nlinarith
  have hcont : ContinuousOn (fun w => ∫ y, Real.log (wealth ρ n w y) ∂(Measure.pi fun _ : Fin n => μ)) D := by
    refine continuousOn_of_dominated (bound := fun _ => max |Real.log (d*c^n)| |Real.log (M^n)|)
      (fun w _ => (wealth_meas h n w).log.aestronglyMeasurable) ?_ (integrable_const _) ?_
    · intro w hw
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs]
      have a1 := wealth_ge h n hw.1 hw.2 y
      exact abs_le_max_abs_abs (Real.log_le_log hcn a1)
        (Real.log_le_log (hcn.trans_le a1) (wealth_le h n hw.1 y))
    · refine Filter.Eventually.of_forall fun y => ?_
      refine ContinuousOn.log ?_ fun w hw => (hcn.trans_le (wealth_ge h n hw.1 hw.2 y)).ne'
      exact (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).continuousOn
  obtain ⟨k, hk, hmax⟩ := hD.exists_isMaxOn ⟨_, hmem0 j₀⟩ hcont
  refine ⟨k, hk.1, hk.2, fun j => ?_⟩
  set v : J → ℝ := fun i => (1-d) * (Pi.single j 1 : J → ℝ) i + d * (Pi.single j₀ 1 : J → ℝ) i with hv
  have hvD : v ∈ D := hmem0 j
  have hDc : Convex ℝ D := (convex_stdSimplex ℝ J).inter
    (convex_halfSpace_ge (IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)) d)
  have hlin : ∀ (t : ℝ) y, (1-t) * wealth ρ n k y + t * wealth ρ n v y
      = wealth ρ n ((1-t) • k + t • v) y := by
    intro t y
    simp only [wealth, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfo := first_order (Measure.pi fun _ : Fin n => μ) (wealth ρ n k) (wealth ρ n v)
    (wealth_meas h n k) (wealth_meas h n v) (d*c^n) (M^n) hcn
    (wealth_ge h n hk.1 hk.2) (wealth_le h n hk.1) (wealth_ge h n hvD.1 hvD.2) (wealth_le h n hvD.1)
    (fun t ht ht1 => by
      simp_rw [hlin]
      exact hmax (hDc hk hvD (by linarith) ht.le (by ring)))
  have hvW : ∀ y, (1-d) * gross ρ n j y ≤ wealth ρ n v y := by
    intro y
    have : wealth ρ n v y = (1-d) * gross ρ n j y + d * gross ρ n j₀ y := by
      simp only [wealth, hv, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      simp [Pi.single_apply]
    rw [this]
    have := mul_nonneg hd.le (gross_nonneg h n j₀ y); linarith
  have hkpos : ∀ y, 0 < wealth ρ n k y := fun y => hcn.trans_le (wealth_ge h n hk.1 hk.2 y)
  have hbd : ∀ u : (Fin n → E) → ℝ, Measurable u → (∀ y, 0 ≤ u y) → (∀ y, u y ≤ M^n) →
      Integrable (fun y => u y / wealth ρ n k y) (Measure.pi fun _ : Fin n => μ) := by
    intro u hu h1 h2
    refine Integrable.of_bound (hu.div (wealth_meas h n k)).aestronglyMeasurable (M^n/(d*c^n))
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h1 y) (hkpos y).le)]
    exact div_le_div₀ ((h1 y).trans (h2 y)) (h2 y) hcn (wealth_ge h n hk.1 hk.2 y)
  have hm : ∫ y, (1-d) * (gross ρ n j y / wealth ρ n k y) ∂(Measure.pi fun _ : Fin n => μ)
      ≤ ∫ y, wealth ρ n v y / wealth ρ n k y ∂(Measure.pi fun _ : Fin n => μ) := by
    refine integral_mono ((hbd _ (gross_meas h n j) (gross_nonneg h n j) (gross_le h n j)).const_mul _)
      (hbd _ (wealth_meas h n v) (wealth_nonneg h n hvD.1) (wealth_le h n hvD.1)) fun y => ?_
    simp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hvW y) (hkpos y).le
  rw [integral_const_mul] at hm
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Leave out each period once: the product of all these products is the whole to the power. -/
theorem prod_leave_out (n : ℕ) (a : Fin (n+2) → ℝ) :
    ∏ i : Fin (n+2), ∏ k : Fin (n+1), a (i.succAbove k) = (∏ l, a l)^(n+1) := by
  have h1 : ∀ i : Fin (n+2), ∏ k : Fin (n+1), a (i.succAbove k)
      = ∏ l : Fin (n+2), if l = i then 1 else a l := by
    intro i
    rw [Fin.prod_univ_succAbove _ i]
    simp [Fin.succAbove_ne]
  simp_rw [h1]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_ite]
  simp [Finset.filter_ne]

/-- One period more. -/
theorem one_more [DecidableEq J] (h : Good ρ j₀ c M) (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℕ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ k ∈ stdSimplex ℝ J, d ≤ k j₀ ∧ ∀ w ∈ stdSimplex ℝ J,
      (∀ᵐ x ∂(Measure.pi fun _ : Fin (m+2) => μ), 0 < wealth ρ (m+2) w x) →
      Integrable (fun x => Real.log (wealth ρ (m+2) w x)) (Measure.pi fun _ : Fin (m+2) => μ) →
      ∫ x, Real.log (wealth ρ (m+2) w x) ∂(Measure.pi fun _ : Fin (m+2) => μ)
        ≤ ((m:ℝ)+2)/((m:ℝ)+1) * (Real.log (1/(1-d))
            + ∫ y, Real.log (wealth ρ (m+1) k y) ∂(Measure.pi fun _ : Fin (m+1) => μ)) := by
  obtain ⟨k, hk, hkd, hfoc⟩ := best_weights h μ (m+1) hd hd1
  refine ⟨k, hk, hkd, fun w hw hpos hint => ?_⟩
  set p : ℝ := 1/((m:ℝ)+1) with hp
  have hm1 : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hp0 : 0 < p := by rw [hp]; positivity
  have hcn : 0 < d * c^(m+1) := mul_pos hd (pow_pos h.pos _)
  have hkge := wealth_ge h (m+1) hk hkd
  have hkpos : ∀ y, 0 < wealth ρ (m+1) k y := fun y => hcn.trans_le (hkge y)
  set Q := Measure.pi fun _ : Fin (m+2) => μ with hQ
  set Q' := Measure.pi fun _ : Fin (m+1) => μ with hQ'
  set a : ℝ := 1/(1-d) with ha
  have ha0 : 0 < a := by rw [ha]; exact div_pos one_pos (by linarith)
  -- the inverse of the best wealth, over all ways to leave out one period
  let Z : (Fin (m+2) → E) → ℝ := fun x => ∏ i : Fin (m+2), (1 / wealth ρ (m+1) k (i.removeNth x))^p
  have hZpos : ∀ x, 0 < Z x := fun x =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (div_pos one_pos (hkpos _)) _
  have hZmeas : Measurable Z := Finset.measurable_prod _ fun i _ =>
    ((measurable_const.div ((wealth_meas h (m+1) k).comp (measurable_removeNth _ i))).pow_const _)
  have hZle : ∀ x, Z x ≤ ∏ _i : Fin (m+2), (1/(d*c^(m+1)))^p := fun x =>
    Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (div_pos one_pos (hkpos _)) _).le)
      fun i _ => Real.rpow_le_rpow (div_pos one_pos (hkpos _)).le
        (one_div_le_one_div_of_le hcn (hkge _)) hp0.le
  set B := ∏ _i : Fin (m+2), (1/(d*c^(m+1)))^p with hB
  have hratio : ∀ j y, 0 ≤ gross ρ (m+1) j y / wealth ρ (m+1) k y := fun j y =>
    div_nonneg (gross_nonneg h _ j y) (hkpos y).le
  have hrint : ∀ j, Integrable (fun y => gross ρ (m+1) j y / wealth ρ (m+1) k y) Q' := by
    intro j
    refine Integrable.of_bound ((gross_meas h _ j).div (wealth_meas h _ k)).aestronglyMeasurable
      (M^(m+1)/(d*c^(m+1))) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hratio j y)]
    exact div_le_div₀ ((gross_nonneg h _ j y).trans (gross_le h _ j y)) (gross_le h _ j y) hcn (hkge y)
  have hident : ∀ j x, gross ρ (m+2) j x * Z x
      = ∏ i : Fin (m+2), (gross ρ (m+1) j (i.removeNth x) / wealth ρ (m+1) k (i.removeNth x))^p := by
    intro j x
    have e1 : ∀ i : Fin (m+2), (gross ρ (m+1) j (i.removeNth x) / wealth ρ (m+1) k (i.removeNth x))^p
        = (gross ρ (m+1) j (i.removeNth x))^p * (1 / wealth ρ (m+1) k (i.removeNth x))^p := by
      intro i
      rw [← Real.mul_rpow (gross_nonneg h _ _ _) (div_pos one_pos (hkpos _)).le, mul_one_div]
    simp_rw [e1]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Real.finsetProd_rpow _ _ (fun i _ => gross_nonneg h _ _ _)]
    have e2 : ∏ i : Fin (m+2), gross ρ (m+1) j (i.removeNth x) = (gross ρ (m+2) j x)^(m+1) :=
      prod_leave_out m (fun l => ρ (x l) j)
    rw [e2, hp]
    have := Real.pow_rpow_inv_natCast (gross_nonneg h (m+2) j x) (Nat.succ_ne_zero m)
    rw [one_div]; push_cast at this; exact this.symm
  set A : ℝ := a^(p*((m:ℝ)+2)) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos ha0 _
  have hgZint : ∀ j, Integrable (fun x => gross ρ (m+2) j x * Z x) Q := by
    intro j
    refine Integrable.of_bound ((gross_meas h _ j).mul hZmeas).aestronglyMeasurable (M^(m+2) * B)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gross_nonneg h _ j x) (hZpos x).le)]
    exact mul_le_mul (gross_le h _ j x) (hZle x) (hZpos x).le
      ((gross_nonneg h _ j x).trans (gross_le h _ j x))
  have hgZ : ∀ j, ∫ x, gross ρ (m+2) j x * Z x ∂Q ≤ A := by
    intro j
    have hlw := loomis_whitney μ m
      (fun _ y => ENNReal.ofReal (gross ρ (m+1) j y / wealth ρ (m+1) k y))
      (fun _ => ((gross_meas h _ j).div (wealth_meas h _ k)).ennreal_ofReal)
    have hl : ∀ x, ∏ i : Fin (m+2), ENNReal.ofReal (gross ρ (m+1) j (i.removeNth x)
        / wealth ρ (m+1) k (i.removeNth x)) ^ (1/((m:ℝ)+1)) = ENNReal.ofReal (gross ρ (m+2) j x * Z x) := by
      intro x
      rw [hident, ENNReal.ofReal_prod_of_nonneg fun i _ => Real.rpow_nonneg (hratio _ _) _]
      exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_rpow_of_nonneg (hratio _ _) hp0.le
    simp_rw [hl] at hlw
    have hr : ∫⁻ y, ENNReal.ofReal (gross ρ (m+1) j y / wealth ρ (m+1) k y) ∂Q' ≤ ENNReal.ofReal a := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hrint j) (Filter.Eventually.of_forall (hratio j))]
      exact ENNReal.ofReal_le_ofReal (hfoc j)
    have hr2 : ∏ _i : Fin (m+2), (∫⁻ y, ENNReal.ofReal (gross ρ (m+1) j y / wealth ρ (m+1) k y) ∂Q')
        ^ (1/((m:ℝ)+1)) ≤ ENNReal.ofReal A := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, hA, ← ENNReal.ofReal_rpow_of_pos ha0]
      have : (1/((m:ℝ)+1)) * ((m+2:ℕ):ℝ) = p*((m:ℝ)+2) := by rw [hp]; push_cast; ring
      rw [this]
      exact ENNReal.rpow_le_rpow hr (by positivity)
    have h3 := hlw.trans hr2
    rw [← ofReal_integral_eq_lintegral_ofReal (hgZint j) (Filter.Eventually.of_forall fun x =>
      mul_nonneg (gross_nonneg h _ j x) (hZpos x).le)] at h3
    exact (ENNReal.ofReal_le_ofReal_iff hA0.le).1 h3
  have hWZ : ∀ x, wealth ρ (m+2) w x * Z x = ∑ j, w j * (gross ρ (m+2) j x * Z x) := by
    intro x; simp only [wealth, Finset.sum_mul, mul_assoc]
  have hWZint : Integrable (fun x => wealth ρ (m+2) w x * Z x) Q := by
    simp_rw [hWZ]; exact integrable_finsetSum _ fun j _ => (hgZint j).const_mul _
  have hWZle : ∫ x, wealth ρ (m+2) w x * Z x ∂Q ≤ A := by
    simp_rw [hWZ]
    rw [integral_finsetSum _ fun j _ => (hgZint j).const_mul _]
    simp_rw [integral_const_mul]
    calc _ ≤ ∑ j, w j * A := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgZ j) (hw.1 j)
      _ = A := by rw [← Finset.sum_mul, hw.2, one_mul]
  have hlogk : Integrable (fun y => Real.log (wealth ρ (m+1) k y)) Q' :=
    log_int Q' (wealth_meas h _ k) hcn hkge (wealth_le h _ hk)
  have hmp : ∀ i : Fin (m+2), MeasurePreserving (fun x : Fin (m+2) → E => (i.removeNth x : Fin (m+1) → E)) Q Q' :=
    fun i => measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (m+2) => μ) i)
  have hlogki : ∀ i : Fin (m+2), Integrable (fun x : Fin (m+2) → E => Real.log (wealth ρ (m+1) k (i.removeNth x))) Q :=
    fun i => (hmp i).integrable_comp_of_integrable hlogk
  have hlogZ : ∀ x, Real.log (Z x) = -(p * ∑ i : Fin (m+2), Real.log (wealth ρ (m+1) k (i.removeNth x))) := by
    intro x
    rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (div_pos one_pos (hkpos _)) _).ne',
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_rpow (div_pos one_pos (hkpos _)), one_div, Real.log_inv]; ring
  have hpt : ∀ᵐ x ∂Q, Real.log (wealth ρ (m+2) w x) ≤
      (wealth ρ (m+2) w x * Z x) / A + (Real.log A - 1)
        + p * ∑ i : Fin (m+2), Real.log (wealth ρ (m+1) k (i.removeNth x)) := by
    filter_upwards [hpos] with x hx
    have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx (hZpos x)) hA0)
    rw [Real.log_div (mul_pos hx (hZpos x)).ne' hA0.ne', Real.log_mul hx.ne' (hZpos x).ne', hlogZ x] at h1
    linarith
  have hS : Integrable (fun x => p * ∑ i : Fin (m+2), Real.log (wealth ρ (m+1) k (i.removeNth x))) Q :=
    (integrable_finsetSum _ fun i _ => hlogki i).const_mul _
  have hT : Integrable (fun x => (wealth ρ (m+2) w x * Z x) / A + (Real.log A - 1)) Q :=
    (hWZint.div_const A).add (integrable_const _)
  have hfin := integral_mono_ae hint (hT.add hS) hpt
  have e1 : ∫ x, ((fun x : Fin (m+2) → E => (wealth ρ (m+2) w x * Z x) / A + (Real.log A - 1))
      + (fun x : Fin (m+2) → E => p * ∑ i : Fin (m+2), Real.log (wealth ρ (m+1) k (i.removeNth x)))) x ∂Q
      = (∫ x, wealth ρ (m+2) w x * Z x ∂Q) / A + (Real.log A - 1)
        + p * (((m:ℝ)+2) * ∫ y, Real.log (wealth ρ (m+1) k y) ∂Q') := by
    rw [integral_add' hT hS, integral_add (hWZint.div_const A) (integrable_const _), integral_div,
      integral_const_mul, integral_finsetSum _ fun i _ => hlogki i]
    have : ∀ i : Fin (m+2), ∫ x, Real.log (wealth ρ (m+1) k (i.removeNth x)) ∂Q
        = ∫ y, Real.log (wealth ρ (m+1) k y) ∂Q' := fun i => by
      rw [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable
        (wealth_meas h _ k).log.aestronglyMeasurable]
    simp_rw [this]
    simp
  have hq : (∫ x, wealth ρ (m+2) w x * Z x ∂Q) / A ≤ 1 := (div_le_one hA0).2 hWZle
  have hlA : Real.log A = p*((m:ℝ)+2) * Real.log a := by rw [hA, Real.log_rpow ha0]
  have hpp : ((m:ℝ)+2)/((m:ℝ)+1) = p*((m:ℝ)+2) := by rw [hp]; ring
  rw [hpp]
  have := hfin.trans (le_of_eq e1)
  rw [hlA] at this
  linarith
end

/-! ### Expected logarithm with the value `-∞` where it belongs -/

/-- Expected logarithm of a nonnegative quantity, as a number in `[-∞, ∞]`: the mean of the positive
part less the mean of the negative part, where the logarithm of zero (ruin) counts as `-∞`. -/
noncomputable def Elog {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (Real.log (f ω)) ∂P : ℝ≥0∞) : EReal)
    - ((∫⁻ ω, (if f ω ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (f ω))) ∂P : ℝ≥0∞) : EReal)

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem Elog_congr {f g : Ω → ℝ} (h : f =ᵐ[P] g) : Elog P f = Elog P g := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.log (f ω)) ∂P = ∫⁻ ω, ENNReal.ofReal (Real.log (g ω)) ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  have h2 : ∫⁻ ω, (if f ω ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (f ω))) ∂P
      = ∫⁻ ω, (if g ω ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (g ω))) ∂P :=
    lintegral_congr_ae (h.mono fun ω hω => by simp only [hω])
  unfold Elog
  rw [h1, h2]

theorem Elog_neg_meas {f : Ω → ℝ} (hf : Measurable f) :
    Measurable fun ω => (if f ω ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log (f ω))) :=
  Measurable.ite (measurableSet_le hf measurable_const) measurable_const hf.log.neg.ennreal_ofReal

theorem Elog_map {Ω' : Type*} [MeasurableSpace Ω'] {T : Ω → Ω'} (hT : Measurable T) {f : Ω' → ℝ}
    (hf : Measurable f) : Elog P (fun ω => f (T ω)) = Elog (P.map T) f := by
  unfold Elog
  rw [lintegral_map hf.log.ennreal_ofReal hT, lintegral_map (Elog_neg_meas hf) hT]

theorem Elog_eq {f : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < f ω) (hint : Integrable (fun ω => Real.log (f ω)) P) :
    Elog P f = ((∫ ω, Real.log (f ω) ∂P : ℝ) : EReal) := by
  unfold Elog
  have e : ∫⁻ ω, (if f ω ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (f ω))) ∂P
      = ∫⁻ ω, ENNReal.ofReal (-Real.log (f ω)) ∂P :=
    lintegral_congr_ae (hpos.mono fun ω hω => by simp [not_le.2 hω])
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.log (f ω)) ∂P ≠ ⊤ := hint.lintegral_lt_top.ne
  have h2 : ∫⁻ ω, ENNReal.ofReal (-Real.log (f ω)) ∂P ≠ ⊤ := hint.neg.lintegral_lt_top.ne
  rw [e, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

/-- A bounded wealth has expected logarithm `-∞`, or it is positive almost surely and its logarithm
has a finite mean. -/
theorem Elog_cases [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ ω, f ω ≤ b)
    (hb1 : 1 ≤ b) :
    Elog P f = ⊥ ∨ ((∀ᵐ ω ∂P, 0 < f ω) ∧ Integrable (fun ω => Real.log (f ω)) P) := by
  by_cases hN : ∫⁻ ω, (if f ω ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (f ω))) ∂P = ⊤
  · left
    unfold Elog
    rw [hN]; simp
  · right
    have hpos : ∀ᵐ ω ∂P, 0 < f ω := by
      filter_upwards [ae_lt_top (Elog_neg_meas hf) hN] with ω hω
      by_contra hc
      simp [not_lt.1 hc] at hω
    refine ⟨hpos, hf.log.aestronglyMeasurable, ?_⟩
    have hle : ∀ᵐ ω ∂P, ‖Real.log (f ω)‖ₑ ≤ ENNReal.ofReal (Real.log b)
        + (if f ω ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (f ω))) := by
      filter_upwards [hpos] with ω hω
      rw [if_neg (not_le.2 hω), Real.enorm_eq_ofReal_abs]
      rcases le_total 0 (Real.log (f ω)) with h0 | h0
      · rw [abs_of_nonneg h0]
        exact (ENNReal.ofReal_le_ofReal (Real.log_le_log hω (hb ω))).trans le_self_add
      · rw [abs_of_nonpos h0]; exact le_add_self
    refine (lintegral_mono_ae hle).trans_lt ?_
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, lt_top_iff_ne_top.2 hN⟩
end

/-! ### The theorem for many assets -/
section
variable {ρ : E → J → ℝ} {j₀ : J} {c M : ℝ}

theorem main_pi [DecidableEq J] (h : Good ρ j₀ c M) (μ : Measure E) [IsProbabilityMeasure μ] (m : ℕ)
    (S : EReal) (hS : ∀ k ∈ stdSimplex ℝ J, ((1/((m+1:ℕ):ℝ) : ℝ) : EReal)
      * Elog (Measure.pi fun _ : Fin (m+1) => μ) (wealth ρ (m+1) k) ≤ S)
    {w : J → ℝ} (hw : w ∈ stdSimplex ℝ J) :
    ((1/((m+2:ℕ):ℝ) : ℝ) : EReal) * Elog (Measure.pi fun _ : Fin (m+2) => μ) (wealth ρ (m+2) w) ≤ S := by
  have hm1 : (0:ℝ) < (m:ℝ)+1 := by positivity
  have hm2 : (0:ℝ) < (m:ℝ)+2 := by positivity
  rcases Elog_cases (P := Measure.pi fun _ : Fin (m+2) => μ) (wealth_meas h (m+2) w)
    (wealth_le h (m+2) hw) (one_le_pow₀ h.one_le) with hb | ⟨hpos, hint⟩
  · rw [hb, EReal.coe_mul_bot_of_pos (by positivity)]; exact bot_le
  rw [Elog_eq hpos hint, ← EReal.coe_mul]
  set I := ∫ x, Real.log (wealth ρ (m+2) w x) ∂(Measure.pi fun _ : Fin (m+2) => μ) with hI
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hr2' : r < 1/((m+2:ℕ):ℝ) * I := by exact_mod_cast hr2
  set ε := 1/((m+2:ℕ):ℝ) * I - r with hε
  have hε0 : 0 < ε := by linarith
  -- a small share kept safe costs less than ε
  set d := 1 - Real.exp (-(((m:ℝ)+1)*ε)) with hd
  have hx : Real.exp (-(((m:ℝ)+1)*ε)) < 1 := by
    have h9 := Real.exp_lt_exp.2 (neg_lt_zero.2 (mul_pos hm1 hε0))
    rwa [Real.exp_zero] at h9
  have hx0 := Real.exp_pos (-(((m:ℝ)+1)*ε))
  obtain ⟨k, hk, hkd, hbound⟩ := one_more h μ m (d := d) (by linarith) (by linarith)
  have hb := hbound w hw hpos hint
  have hlog : Real.log (1/(1-d)) = ((m:ℝ)+1)*ε := by
    have : 1 - d = Real.exp (-(((m:ℝ)+1)*ε)) := by rw [hd]; ring
    rw [this, one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlog] at hb
  have hcn : 0 < d * c^(m+1) := mul_pos (by linarith) (pow_pos h.pos _)
  have hge := wealth_ge h (m+1) hk hkd
  have hki := hS k hk
  rw [Elog_eq (Filter.Eventually.of_forall fun y => hcn.trans_le (hge y))
    (log_int _ (wealth_meas h _ k) hcn hge (wealth_le h _ hk)), ← EReal.coe_mul] at hki
  have hlt2 := hki.trans_lt hr1
  rw [EReal.coe_lt_coe_iff] at hlt2
  set L := ∫ y, Real.log (wealth ρ (m+1) k y) ∂(Measure.pi fun _ : Fin (m+1) => μ) with hL
  have h5 : 1/((m+2:ℕ):ℝ) * I ≤ ε + 1/((m+1:ℕ):ℝ) * L := by
    push_cast
    have := mul_le_mul_of_nonneg_left hb (one_div_pos.2 hm2).le
    refine this.trans (le_of_eq ?_)
    field_simp
  linarith
end

/-- Best expected logarithmic growth per period of a holder who buys the weights `w`
(nonnegative, sum one) and does not trade for `n` periods. `R k ω j` is the gross return of asset
`j` in period `k`. -/
noncomputable def optGrowthAssets {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R : ℕ → Ω → J → ℝ) (n : ℕ) : EReal :=
  ⨆ w ∈ stdSimplex ℝ J, ((1/(n:ℝ) : ℝ) : EReal) *
    Elog P fun ω => ∑ j, w j * ∏ k ∈ Finset.range n, R k ω j

/-- **Many assets.** Gross returns i.i.d. over time (assets may depend on each other in any way),
between `0` and `M`, one asset always returning at least `c > 0`. Then the best growth per
period does not rise when the holding period is made one period longer. -/
theorem optGrowthAssets_succ_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → Ω → J → ℝ) (hR : ∀ k, Measurable (R k)) (hind : ProbabilityTheory.iIndepFun R P)
    (hid : ∀ k, ProbabilityTheory.IdentDistrib (R k) (R 0) P P)
    (M c : ℝ) (j₀ : J) (hc : 0 < c)
    (hb : ∀ k, ∀ᵐ ω ∂P, (∀ j, 0 ≤ R k ω j ∧ R k ω j ≤ M) ∧ c ≤ R k ω j₀)
    (n : ℕ) (hn : 1 ≤ n) :
    optGrowthAssets P R (n+1) ≤ optGrowthAssets P R n := by
  classical
  -- returns cut to their bounds: the same almost surely
  set M' := max M 1 with hM'
  set c' := min c 1 with hc'
  have hc0 : 0 < c' := lt_min hc one_pos
  have hcM : c' ≤ M' := (min_le_right _ _).trans (le_max_right _ _)
  let ρ : (J → ℝ) → J → ℝ := fun e j => max (if j = j₀ then c' else 0) (min M' (e j))
  have hgood : Good ρ j₀ c' M' := by
    refine ⟨fun j => measurable_const.max (measurable_const.min (measurable_pi_apply j)), ?_, ?_,
      le_max_right _ _, ?_, hc0⟩
    · intro e j
      refine le_max_of_le_left ?_
      split_ifs
      · exact hc0.le
      · exact le_rfl
    · intro e j
      refine max_le ?_ (min_le_left _ _)
      split_ifs
      · exact hcM
      · exact zero_le_one.trans (le_max_right _ _)
    · intro e
      refine le_max_of_le_left ?_
      simp
  set μ : Measure (J → ℝ) := P.map (R 0) with hμ
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.map_apply (hR 0) MeasurableSet.univ]; simp
  have key : ∀ (n : ℕ) (w : J → ℝ), Elog P (fun ω => ∑ j, w j * ∏ k ∈ Finset.range n, R k ω j)
      = Elog (Measure.pi fun _ : Fin n => μ) (wealth ρ n w) := by
    intro n w
    have hT : Measurable fun ω => fun k : Fin n => R k ω := measurable_pi_iff.2 fun k => hR k
    have hmap : P.map (fun ω => fun k : Fin n => R k ω) = Measure.pi fun _ : Fin n => μ := by
      have h1 : ProbabilityTheory.iIndepFun (fun k : Fin n => R k) P :=
        hind.precomp (g := fun k : Fin n => (k : ℕ)) Fin.val_injective
      have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        (f := fun k : Fin n => R k) fun k => (hR k).aemeasurable).1 h1
      refine h2.trans ?_
      congr 1; funext k; exact (hid k).map_eq
    rw [← hmap, ← Elog_map hT (wealth_meas hgood n w)]
    refine Elog_congr ?_
    filter_upwards [ae_all_iff.2 hb] with ω hω
    simp only [wealth, gross]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_range]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨h1, h2⟩ := hω k
    have h3 : min M' (R k ω j) = R k ω j := min_eq_right ((h1 j).2.trans (le_max_left _ _))
    change _ = max _ (min M' (R k ω j))
    rw [h3]
    symm; apply max_eq_right
    split_ifs with hj
    · rw [hj]; exact (min_le_left _ _).trans h2
    · exact (h1 j).1
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  unfold optGrowthAssets
  refine iSup₂_le fun w hw => ?_
  rw [key]
  refine main_pi hgood μ m _ (fun k hk => ?_) hw
  rw [← key]
  exact le_iSup₂ (f := fun (w : J → ℝ) (_ : w ∈ stdSimplex ℝ J) => ((1/((m+1:ℕ):ℝ) : ℝ) : EReal) *
    Elog P fun ω => ∑ j, w j * ∏ k ∈ Finset.range (m+1), R k ω j) k hk

/-- Hence every holding period is at most as good as trading in every period: the inequality of
Conjecture 4.1 in Hsieh (2021), for these returns. -/
theorem optGrowthAssets_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → Ω → J → ℝ) (hR : ∀ k, Measurable (R k)) (hind : ProbabilityTheory.iIndepFun R P)
    (hid : ∀ k, ProbabilityTheory.IdentDistrib (R k) (R 0) P P)
    (M c : ℝ) (j₀ : J) (hc : 0 < c)
    (hb : ∀ k, ∀ᵐ ω ∂P, (∀ j, 0 ≤ R k ω j ∧ R k ω j ≤ M) ∧ c ≤ R k ω j₀)
    (n : ℕ) (hn : 1 ≤ n) :
    optGrowthAssets P R n ≤ optGrowthAssets P R 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (optGrowthAssets_succ_le P R hR hind hid M c j₀ hc hb n hn).trans ih

/-! ### Conjecture 1 of Hsieh, Barmish and Gubner (2018), in their notation -/
section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total return over `n` periods: `X_n = ∏_{k<n} (1 + X(k)) - 1`. -/
def totalReturn (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∏ k ∈ Finset.range n, (1 + X k ω) - 1

/-- Expected logarithmic growth `g_n(K) = (1/n) E[log(1 + K X_n)]`. -/
noncomputable def growth (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (K : ℝ) : EReal :=
  ((1/(n:ℝ) : ℝ) : EReal) * Elog P fun ω => 1 + K * totalReturn X n ω

/-- The optimal growth `g_n*`: the supremum of `g_n(K)` over `K ∈ [0,1]`. -/
noncomputable def optGrowth (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : EReal :=
  ⨆ K ∈ Set.Icc (0:ℝ) 1, growth P X n K

/-- **Conjecture 1.** `X(k)` i.i.d. with `-1 ≤ X_min ≤ X(k) ≤ X_max`. Then `g_n* ≥ g_{n+1}*` for
all `n ≥ 1`. (The authors also assume `X_min < 0 < X_max` and `E X(0) > 0`; not needed.) -/
theorem conjecture_one (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hind : ProbabilityTheory.iIndepFun X P)
    (hid : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (Xmin Xmax : ℝ) (hmin : -1 ≤ Xmin) (hb : ∀ k, ∀ᵐ ω ∂P, Xmin ≤ X k ω ∧ X k ω ≤ Xmax)
    (n : ℕ) (hn : 1 ≤ n) :
    optGrowth P X n ≥ optGrowth P X (n+1) := by
  let φ : ℝ → Fin 2 → ℝ := fun x => ![1, 1 + x]
  have hφ : Measurable φ := by
    refine measurable_pi_iff.2 fun j => ?_
    fin_cases j
    · exact measurable_const
    · exact measurable_const.add measurable_id
  let R : ℕ → Ω → Fin 2 → ℝ := fun k ω => φ (X k ω)
  have e : ∀ n, optGrowth P X n = optGrowthAssets P R n := by
    intro n
    have hval : ∀ w : Fin 2 → ℝ, w ∈ stdSimplex ℝ (Fin 2) →
        ((1/(n:ℝ) : ℝ) : EReal) * Elog P (fun ω => ∑ j, w j * ∏ k ∈ Finset.range n, R k ω j)
          = growth P X n (w 1) := by
      intro w hw
      have h2 := hw.2
      rw [Fin.sum_univ_two] at h2
      unfold growth
      congr 2; funext ω
      rw [Fin.sum_univ_two]
      simp only [R, φ, totalReturn, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_const_one]
      have : w 0 = 1 - w 1 := by linarith
      rw [this]; ring
    apply le_antisymm
    · refine iSup₂_le fun K hK => ?_
      have hw : (![1-K, K] : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := by
        refine ⟨fun j => ?_, by simp [Fin.sum_univ_two]⟩
        fin_cases j
        · simpa using hK.2
        · simpa using hK.1
      have := hval _ hw
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rw [← this]
      exact le_iSup₂ (f := fun (w : Fin 2 → ℝ) (_ : w ∈ stdSimplex ℝ (Fin 2)) => ((1/(n:ℝ) : ℝ) : EReal) *
        Elog P fun ω => ∑ j, w j * ∏ k ∈ Finset.range n, R k ω j) _ hw
    · refine iSup₂_le fun w hw => ?_
      rw [hval w hw]
      have h1 : w 1 ∈ Set.Icc (0:ℝ) 1 := by
        have h2 := hw.2
        rw [Fin.sum_univ_two] at h2
        exact ⟨hw.1 1, by have := hw.1 0; linarith⟩
      exact le_iSup₂ (f := fun (K : ℝ) (_ : K ∈ Set.Icc (0:ℝ) 1) => growth P X n K) _ h1
  rw [ge_iff_le, e, e]
  refine optGrowthAssets_succ_le P R (fun k => hφ.comp (hX k)) (hind.comp (fun _ => φ) fun _ => hφ)
    (fun k => (hid k).comp hφ) (max 1 (1 + Xmax)) 1 0 one_pos (fun k => ?_) n hn
  filter_upwards [hb k] with ω hω
  refine ⟨fun j => ?_, by simp [R, φ]⟩
  fin_cases j
  · simp [R, φ]
  · simp only [R, φ]
    exact ⟨by simp; linarith [hω.1], by simp [hω.2]⟩

/-- The same for growth rates that are attained: if `K` is optimal for `n` and `K'` any bet, then
`g_{n+1}(K') ≤ g_n(K)`. -/
theorem conjecture_one_attained (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hind : ProbabilityTheory.iIndepFun X P)
    (hid : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (Xmin Xmax : ℝ) (hmin : -1 ≤ Xmin) (hb : ∀ k, ∀ᵐ ω ∂P, Xmin ≤ X k ω ∧ X k ω ≤ Xmax)
    (n : ℕ) (hn : 1 ≤ n) (K K' : ℝ) (hK' : K' ∈ Set.Icc (0:ℝ) 1)
    (hopt : ∀ L ∈ Set.Icc (0:ℝ) 1, growth P X n L ≤ growth P X n K) :
    growth P X (n+1) K' ≤ growth P X n K :=
  (le_iSup₂ (f := fun (K : ℝ) (_ : K ∈ Set.Icc (0:ℝ) 1) => growth P X (n+1) K) K' hK').trans
    ((conjecture_one P X hX hind hid Xmin Xmax hmin hb n hn).trans (iSup₂_le hopt))
end

/-! ### Many assets in the notation of Hsieh (2021): neighbouring periods, and his Conjecture 4.1,
which already followed from Algoet and Cover (1988) -/
section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `g_n* = max_{K ∈ 𝒦} (1/n) E[log(1 + Kᵀ 𝒳_n)]` with `𝒳_{n,i} = ∏_{k<n}(1 + X_i(k)) - 1` and `𝒦`
the unit simplex. -/
noncomputable def optGrowthPortfolio (P : Measure Ω) (X : ℕ → Ω → J → ℝ) (n : ℕ) : EReal :=
  ⨆ K ∈ stdSimplex ℝ J, ((1/(n:ℝ) : ℝ) : EReal) *
    Elog P fun ω => 1 + ∑ i, K i * (∏ k ∈ Finset.range n, (1 + X k ω i) - 1)

/-- Return vectors i.i.d. over time, arbitrarily dependent across assets, with
`-1 < X_min,i ≤ X_i(k) ≤ X_max,i`. Then `g_{n+1}* ≤ g_n*` and `g_n* ≤ g_1*` for all `n ≥ 1`. -/
theorem conjecture_four_one [Nonempty J] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → J → ℝ)
    (hX : ∀ k, Measurable (X k)) (hind : ProbabilityTheory.iIndepFun X P)
    (hid : ∀ k, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (Xmin Xmax : J → ℝ) (hmin : ∀ i, -1 < Xmin i)
    (hb : ∀ k, ∀ᵐ ω ∂P, ∀ i, Xmin i ≤ X k ω i ∧ X k ω i ≤ Xmax i) (n : ℕ) (hn : 1 ≤ n) :
    optGrowthPortfolio P X (n+1) ≤ optGrowthPortfolio P X n ∧
      optGrowthPortfolio P X n ≤ optGrowthPortfolio P X 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let φ : (J → ℝ) → J → ℝ := fun x i => 1 + x i
  have hφ : Measurable φ := measurable_pi_iff.2 fun i => measurable_const.add (measurable_pi_apply i)
  let R : ℕ → Ω → J → ℝ := fun k ω => φ (X k ω)
  have e : ∀ n, optGrowthPortfolio P X n = optGrowthAssets P R n := by
    intro n
    unfold optGrowthPortfolio optGrowthAssets
    refine iSup_congr fun K => iSup_congr fun hK => ?_
    congr 2; funext ω
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hK.2, R, φ]
    ring
  have hb' : ∀ k, ∀ᵐ ω ∂P, (∀ j, 0 ≤ R k ω j ∧ R k ω j ≤ ∑ i, |1 + Xmax i|) ∧ 1 + Xmin j₀ ≤ R k ω j₀ := by
    intro k
    filter_upwards [hb k] with ω hω
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · change 0 ≤ 1 + X k ω j
      linarith [(hω j).1, hmin j]
    · change 1 + X k ω j ≤ _
      calc 1 + X k ω j ≤ |1 + Xmax j| := by linarith [(hω j).2, le_abs_self (1 + Xmax j)]
        _ ≤ _ := Finset.single_le_sum (f := fun i => |1 + Xmax i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    · change _ ≤ 1 + X k ω j₀
      linarith [(hω j₀).1]
  have hc : 0 < 1 + Xmin j₀ := by linarith [hmin j₀]
  rw [e, e, e]
  exact ⟨optGrowthAssets_succ_le P R (fun k => hφ.comp (hX k)) (hind.comp (fun _ => φ) fun _ => hφ)
      (fun k => (hid k).comp hφ) _ _ j₀ hc hb' n hn,
    optGrowthAssets_le_one P R (fun k => hφ.comp (hX k)) (hind.comp (fun _ => φ) fun _ => hφ)
      (fun k => (hid k).comp hφ) _ _ j₀ hc hb' n hn⟩
end

end BetFreq
#print axioms BetFreq.conjecture_one
#print axioms BetFreq.conjecture_one_attained
#print axioms BetFreq.conjecture_four_one
