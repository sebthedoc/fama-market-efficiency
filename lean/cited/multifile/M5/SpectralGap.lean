import Fama.M5.ThmQpp

/-!
# `SpectralGapLemma` is a THEOREM (no Fourier analysis needed)

`ThmQpp.SpectralGapLemma` was left as a named hypothesis because the paper's proof goes through
tempered distributions, division by `ν̂0` and a Schwartz test function with compactly supported
Fourier transform.  None of that is needed.  Write `g = t (f − c)`; then `g * ν0 ≡ 0`.  By
Fubini (`ThmQ.integrable_prod`) convolutions with two first-moment laws commute, so
`h := g * ν1` satisfies `h * ν0 = (g * ν0) * ν1 ≡ 0`.  But `h ≥ ε > 0` on a half-line and has
linear growth, while `ν0` has a first moment: evaluating `h * ν0` at a far point of the
half-line gives `≥ ε − (ε+K) ∫_{|u| ≥ M} (1+|u|) dν0 > 0`, a contradiction.

So the lemma holds with ONLY first moments of `ρ0, ρ1` (the `ρ` with all moments in the
statement is more than needed), and the Gaussian smoothing / non-vanishing of `ν̂0` is not used.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Fama.M5.SpectralGap

open Fama.M5.ThmQ Fama.M5.ThmQ0 Fama.M5.ThmQFull Fama.M5.ThmQpp

lemma integrable_shift (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (x : ℝ) : Integrable (fun u => f (x + u)) ν := by
  have h1 : Integrable (fun u : ℝ => |L| * (|x| + ‖u‖) + |C|) ν :=
    (((integrable_const (|x|)).add hν.norm).const_mul |L|).add (integrable_const _)
  refine h1.mono' ((hf.comp (by fun_prop)).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro u
  have := hb (x + u)
  have h3 : |x + u| ≤ |x| + ‖u‖ := by simpa using abs_add_le x u
  have hL : L * |x + u| ≤ |L| * (|x| + ‖u‖) :=
    calc L * |x + u| ≤ |L| * |x + u| := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  rw [Real.norm_eq_abs]
  linarith [le_abs_self C]

lemma measurable_conv (g : ℝ → ℝ) (hg : Measurable g) (ν : Measure ℝ) [SFinite ν] :
    Measurable (conv g ν) := by
  have : StronglyMeasurable (fun p : ℝ × ℝ => g (p.1 + p.2)) :=
    (hg.comp (by fun_prop)).stronglyMeasurable
  exact (this.integral_prod_right' (ν := ν)).measurable

lemma conv_bound (g : ℝ → ℝ) (L C : ℝ) (hg : Measurable g)
    (hb : ∀ y, |g y| ≤ L * |y| + C) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (x : ℝ) :
    |conv g ν x| ≤ |L| * |x| + (|L| * ∫ u, |u| ∂ν + |C|) := by
  have hi := integrable_shift g L C hg hb ν hν x
  have h1 : Integrable (fun u : ℝ => |L| * (|x| + ‖u‖) + |C|) ν :=
    (((integrable_const (|x|)).add hν.norm).const_mul |L|).add (integrable_const _)
  have hle : ∀ u, ‖g (x + u)‖ ≤ |L| * (|x| + ‖u‖) + |C| := by
    intro u
    have := hb (x + u)
    have h3 : |x + u| ≤ |x| + ‖u‖ := by simpa using abs_add_le x u
    have hL : L * |x + u| ≤ |L| * (|x| + ‖u‖) :=
      calc L * |x + u| ≤ |L| * |x + u| := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    rw [Real.norm_eq_abs]
    linarith [le_abs_self C]
  calc |conv g ν x| = ‖∫ u, g (x + u) ∂ν‖ := rfl
    _ ≤ ∫ u, ‖g (x + u)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ u, (|L| * (|x| + ‖u‖) + |C|) ∂ν := integral_mono hi.norm h1 hle
    _ = |L| * |x| + (|L| * ∫ u, |u| ∂ν + |C|) := by
        have hA : Integrable (fun u : ℝ => |L| * (|x| + ‖u‖)) ν :=
          ((integrable_const (|x|)).add hν.norm).const_mul |L|
        rw [integral_add (f := fun u : ℝ => |L| * (|x| + ‖u‖)) (g := fun _ => |C|) hA
          (integrable_const _), integral_const_mul,
          integral_add (f := fun _ : ℝ => |x|) (g := fun u : ℝ => ‖u‖) (integrable_const _) hν.norm]
        simp [Real.norm_eq_abs]; ring

/-- Commutation of two convolutions against first-moment laws. -/
lemma conv_conv_comm (g : ℝ → ℝ) (L C : ℝ) (hg : Measurable g)
    (hb : ∀ y, |g y| ≤ L * |y| + C) (ν0 ν1 : Measure ℝ)
    [IsProbabilityMeasure ν0] [IsProbabilityMeasure ν1]
    (h0 : Integrable id ν0) (h1 : Integrable id ν1) (x : ℝ) :
    conv (conv g ν1) ν0 x = conv (conv g ν0) ν1 x := by
  have hint := integrable_prod g L C hg hb ν0 ν1 h0 h1 x
  have swap := integral_integral_swap (μ := ν0) (ν := ν1)
    (f := fun s t => g (x + s + t)) hint
  show (∫ s, ∫ t, g (x + s + t) ∂ν1 ∂ν0) = ∫ t, ∫ s, g (x + t + s) ∂ν0 ∂ν1
  rw [swap]
  exact integral_congr_ae (Eventually.of_forall fun t =>
    integral_congr_ae (Eventually.of_forall fun s => by
      show g (x + s + t) = g (x + t + s)
      rw [add_right_comm]))

/-- Core: a function of linear growth that is `≥ ε > 0` on a half-line cannot have
`h * ν ≡ 0` for a probability law `ν` with a first moment. -/
lemma no_halfline (h : ℝ → ℝ) (hm : Measurable h) (L C : ℝ)
    (hb : ∀ y, |h y| ≤ L * |y| + C) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (s : ℝ) (hs : s = 1 ∨ s = -1) (ε : ℝ) (hε : 0 < ε) (R : ℝ)
    (hge : ∀ x, R ≤ s * x → ε ≤ h x) (h0 : ∀ x, conv h ν x = 0) : False := by
  set F : ℝ → ℝ := fun u => 1 + |u| with hF
  have hFint : Integrable F ν := (integrable_const _).add hν.norm
  set K : ℝ := 2 * |L| + |L| * |R| + |C| with hK
  have hK0 : 0 ≤ K := by positivity
  -- tail integrals tend to 0
  have htend : Tendsto (fun n : ℕ => ∫ u, Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u ∂ν)
      atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun (n : ℕ) u => Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u)
      (f := fun _ => (0 : ℝ)) F
      (fun n => (hFint.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const (by fun_prop))))
      hFint
      (fun n => Eventually.of_forall fun u => (norm_indicator_le_norm_self _ _).trans (by
        simp only [hF, Real.norm_eq_abs]; exact (abs_of_nonneg (by positivity)).le))
      (Eventually.of_forall fun u => by
        obtain ⟨N, hN⟩ := exists_nat_gt |u|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have : ¬ ((n : ℝ) ≤ |u|) := by
          push_neg; exact lt_of_lt_of_le hN (by exact_mod_cast hn)
        simp [Set.indicator, this])
    simpa using this
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ∫ u, Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u ∂ν < ε / (ε + K) :=
    htend.eventually (Iio_mem_nhds (div_pos hε (by linarith)))
  obtain ⟨n, hn⟩ := hsmall.exists
  have hsu : ∀ u : ℝ, -|u| ≤ s * u := by
    intro u
    rcases hs with h | h <;> rw [h]
    · simpa using neg_abs_le u
    · simpa using le_abs_self u
  set X : ℝ := n + |R| with hX
  have hX0 : 0 ≤ X := by positivity
  set x : ℝ := s * X with hx
  have hsx : s * x = X := by
    rw [hx, ← mul_assoc]; rcases hs with h | h <;> rw [h] <;> ring
  have habsx : |x| = X := by
    rw [hx, abs_mul, abs_of_nonneg hX0]; rcases hs with h | h <;> rw [h] <;> simp
  -- pointwise lower bound
  have hlow : ∀ u, ε - (ε + K) * Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u ≤ h (x + u) := by
    intro u
    by_cases hA : s * u < R - X
    · have hu : (n : ℝ) ≤ |u| := by
        have h1 : -|u| ≤ s * u := hsu u
        have : (n : ℝ) + |R| = X := hX.symm
        have h2 : -|R| ≤ R := neg_abs_le R
        have h3 : |R| ≥ R := le_abs_self R
        linarith
      have hFu : 1 ≤ F u := by simp [hF]
      have hb' := hb (x + u)
      have hab : |x + u| ≤ X + |u| := by rw [← habsx]; exact abs_add_le _ _
      have hXu : X ≤ |R| + |u| := by
        have h1 : -|u| ≤ s * u := hsu u
        have h2 : R ≤ |R| := le_abs_self R
        linarith
      have hlow1 : -(|L| * |x + u| + |C|) ≤ h (x + u) := by
        have := abs_le.mp (le_trans (le_refl _) hb')
        have hL : L * |x + u| ≤ |L| * |x + u| := by gcongr; exact le_abs_self _
        have hC := le_abs_self C
        linarith [(abs_le.mp hb').1]
      have hL2 : |L| * |x + u| ≤ |L| * (2 * |u| + |R|) := by
        gcongr; linarith
      have hKF : |L| * (2 * |u| + |R|) + |C| ≤ K * F u := by
        simp only [hF, hK]
        have h0 : 0 ≤ |L| := abs_nonneg _
        have : |L| * (2 * |u| + |R|) = 2 * |L| * |u| + |L| * |R| := by ring
        rw [this]
        nlinarith [abs_nonneg u, abs_nonneg L, abs_nonneg R, abs_nonneg C,
          mul_nonneg (abs_nonneg L) (abs_nonneg R), mul_nonneg h0 (abs_nonneg u)]
      have hind : Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u = F u := by
        simp [Set.indicator, hu]
      rw [hind]
      nlinarith
    · push_neg at hA
      have := hge (x + u) (by rw [mul_add, hsx]; linarith)
      have hind : 0 ≤ Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u := by
        apply Set.indicator_nonneg; intro u _; simp [hF]; positivity
      have : 0 ≤ (ε + K) * Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u :=
        mul_nonneg (by positivity) hind
      linarith
  have hIint : Integrable (fun u => Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u) ν :=
    hFint.indicator (measurableSet_le measurable_const (by fun_prop))
  have hhi : Integrable (fun u => h (x + u)) ν := by
    have := integrable_shift h L C hm hb ν hν x
    exact this
  have hmono : ∫ u, (ε - (ε + K) * Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u) ∂ν
      ≤ ∫ u, h (x + u) ∂ν :=
    integral_mono ((integrable_const _).sub (hIint.const_mul _)) hhi hlow
  have hval : ∫ u, (ε - (ε + K) * Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u) ∂ν
      = ε - (ε + K) * ∫ u, Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u ∂ν := by
    rw [integral_sub (integrable_const _) (hIint.const_mul _), integral_const_mul]
    simp
  have h00 : ∫ u, h (x + u) ∂ν = 0 := h0 x
  rw [hval, h00] at hmono
  have hpos : 0 < ε + K := by positivity
  have : (ε + K) * ∫ u, Set.indicator {u : ℝ | (n : ℝ) ≤ |u|} F u ∂ν < ε := by
    calc _ < (ε + K) * (ε / (ε + K)) := mul_lt_mul_of_pos_left hn hpos
      _ = ε := by field_simp
  linarith

lemma conv_affine (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (t c x : ℝ) :
    conv (fun y => t * (f y - c)) ν x = t * (conv f ν x - c) := by
  have hi := integrable_shift f L C hf hb ν hν x
  unfold conv
  rw [integral_const_mul, integral_sub hi (integrable_const _)]
  simp

lemma integrable_id_of_moments (ρ : Measure ℝ)
    (h : ∀ k : ℕ, Integrable (fun s : ℝ => |s| ^ k) ρ) : Integrable id ρ := by
  have := h 1
  simp only [pow_one] at this
  exact (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa using this)

/-- **`SpectralGapLemma` is a theorem** (unconditional; only first moments of `ρ0, ρ1` are used). -/
theorem spectralGapLemma : SpectralGapLemma := by
  intro f L C hf hb a0 a1 _ _ ρ0 ρ1 _ _ hm0 hm1 c hc s t hs ht ε hε R H
  haveI : IsProbabilityMeasure (nu a0 ρ0) := inferInstance
  haveI : IsProbabilityMeasure (nu a1 ρ1) := inferInstance
  have h0 : Integrable id (nu a0 ρ0) := integrable_id_nu ρ0 (integrable_id_of_moments ρ0 hm0)
  have h1 : Integrable id (nu a1 ρ1) := integrable_id_nu ρ1 (integrable_id_of_moments ρ1 hm1)
  set g : ℝ → ℝ := fun y => t * (f y - c) with hg
  have hgm : Measurable g := by simp only [hg]; fun_prop
  have ht1 : |t| = 1 := by rcases ht with h | h <;> rw [h] <;> simp
  have hgb : ∀ y, |g y| ≤ L * |y| + (C + |c|) := by
    intro y
    simp only [hg]
    rw [abs_mul, ht1, one_mul]
    calc |f y - c| ≤ |f y| + |c| := abs_sub _ _
      _ ≤ _ := by linarith [hb y]
  have hg0 : ∀ x, conv g (nu a0 ρ0) x = 0 := by
    intro x; simp only [hg]; rw [conv_affine f L C hf hb _ h0, hc x]; simp
  set h : ℝ → ℝ := conv g (nu a1 ρ1) with hh
  have hhm : Measurable h := measurable_conv g hgm _
  have hhb := conv_bound g L (C + |c|) hgm hgb (nu a1 ρ1) h1
  have hh0 : ∀ x, conv h (nu a0 ρ0) x = 0 := by
    intro x
    rw [hh, conv_conv_comm g L (C + |c|) hgm hgb (nu a0 ρ0) (nu a1 ρ1) h0 h1 x]
    have : conv g (nu a0 ρ0) = fun _ => 0 := funext hg0
    rw [this]; simp [conv]
  refine no_halfline h hhm |L| (|L| * ∫ u, |u| ∂(nu a1 ρ1) + |(C + |c|)|) ?_ (nu a0 ρ0) h0 s hs ε hε R
    ?_ hh0
  · intro y; have := hhb y; linarith [abs_nonneg (C + |c|), le_abs_self (C + |c|)]
  · intro x hx
    have := H x hx
    simp only [hh, hg]
    rw [conv_affine f L C hf hb _ h1]
    exact this

/-- **Theorem Q″, unconditional.** -/
theorem thmQ_dprime_unconditional
    {f : ℝ → ℝ} {var : ℝ → ℝ≥0} {ρ : ℝ → Measure ℝ} {q : ℝ → ℝ} {D : ℝ → Set ℝ}
    (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hmom : ∀ v (k : ℕ), Integrable (fun s : ℝ => |s| ^ k) (ρ v))
    (hq : ∀ v, q v ≠ 0) (hD : ∀ v, D v = Set.univ)
    (σ : ℝ → Measure ℝ) [hσP : ∀ v, IsProbabilityMeasure (σ v)]
    (hσ : ∀ v, σ v (argmaxSet f var ρ q D v)ᶜ = 0) :
    V1 f var ρ q D = ∅ ∧
    ∀ v (R : ℝ), ∃ F : Finset ℝ, (↑F ⊆ argmaxSet f var ρ q D v) ∧
      σ v (Set.Icc (-R) R \ ↑F) = 0 :=
  thmQ_dprime spectralGapLemma L C hf hb hvar hρ hmom hq hD σ hσ

#print axioms no_halfline
#print axioms conv_conv_comm
#print axioms spectralGapLemma
#print axioms thmQ_dprime_unconditional

end Fama.M5.SpectralGap
