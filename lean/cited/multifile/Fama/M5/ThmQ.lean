import Mathlib

/-!
# Theorem Q (commuting convolutions)

Setting (Thm Q).  `f : ℝ → ℝ` is measurable with
linear growth `|f y| ≤ L|y| + C`; `ν, ν'` are probability measures on ℝ with a finite first
moment.  **Sign convention:** `conv f ν x = ∫ f(x+s) dν(s)` is the *correlation* (not the
standard convolution `∫ f(x-s) dν(s)`).  Hence `conv f ν = m_v` (`m_v(x) = E f(x+S_v+u)`) requires
`ν` = the law of `+(S_v+u)` (and `ν'` = the law of `+(S_{v'}+u)`); the law of `-(S_v+u)` is the
right `ν` only for the standard convolution `(f*ν)(x) = ∫ f(x-s) dν(s)` of the paper's text.
The theorem is generic in `ν, ν'`, so only the instantiation depends on this.

Analytic hypotheses (stated explicitly):
* `f` measurable, linear growth;
* `ν, ν'` probability, `Integrable id`;
* `conv f ν`, `conv f ν'` are real-analytic on all of ℝ (in the paper: entire, Lemma Q0,
  Gaussian smoothing; here taken as a hypothesis);
* `conv f ν = v` on a set `S` having an accumulation point, `conv f ν' = v'` on a set `S'`
  having an accumulation point.
Conclusion: `v = v'`.

**Lean-checked vs not.**  Checked: only the identity-theorem + Fubini/commutation kernel
(`conv_eq_const_of_accPt`, `integrable_prod`, `thmQ`), *given* analyticity of `conv f ν` and
`conv f ν'` as HYPOTHESES `hA`, `hA'`.  NOT checked here: analyticity itself (proved separately,
for Gaussian-smoothed `ν`, in `ThmQ0.lean`), Lemma Q1 (argmax with accumulation point ⇒
`f*ν ≡ v`), `|V1| ≤ 1` and the finite-support conclusion (those are in `ThmQFull.lean`).
This file alone is NOT the paper's Theorem Q.
-/

open MeasureTheory Filter Topology

namespace Fama.M5.ThmQ

/-- `m_ν(x) = ∫ f(x+s) dν(s)`. -/
noncomputable def conv (f : ℝ → ℝ) (ν : Measure ℝ) (x : ℝ) : ℝ := ∫ s, f (x + s) ∂ν

/-- Identity theorem step: analytic `m` equal to `v` on a set with an accumulation point
is `≡ v`. -/
theorem conv_eq_const_of_accPt (f : ℝ → ℝ) (ν : Measure ℝ) (v : ℝ)
    (hA : AnalyticOnNhd ℝ (conv f ν) Set.univ) (S : Set ℝ) (x0 : ℝ)
    (hx0 : AccPt x0 (𝓟 S)) (hS : ∀ x ∈ S, conv f ν x = v) :
    ∀ x, conv f ν x = v := by
  have hfreq : ∃ᶠ z in 𝓝[≠] x0, z ∈ S := (frequently_nhdsWithin_iff.mpr (by simpa [and_comm] using accPt_iff_frequently.mp hx0))
  have hconst : AnalyticOnNhd ℝ (fun _ : ℝ => v) Set.univ := analyticOnNhd_const
  have := hA.eqOn_of_preconnected_of_frequently_eq hconst isPreconnected_univ
    (Set.mem_univ x0) (hfreq.mono fun z hz => hS z hz)
  intro x
  exact this (Set.mem_univ x)

/-- Integrability of `(s,t) ↦ f(x+s+t)` on the product. -/
theorem integrable_prod (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C)
    (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : Integrable id ν) (hν' : Integrable id ν') (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => f (x + p.1 + p.2)) (ν.prod ν') := by
  have h1 : Integrable (fun p : ℝ × ℝ => ‖p.1‖) (ν.prod ν') :=
    (hν.norm).comp_fst ν'
  have h2 : Integrable (fun p : ℝ × ℝ => ‖p.2‖) (ν.prod ν') :=
    (hν'.norm).comp_snd ν
  have hdom : Integrable (fun p : ℝ × ℝ => |L| * (|x| + ‖p.1‖ + ‖p.2‖) + |C|) (ν.prod ν') := by
    have := (((integrable_const (|x|)).add h1).add h2).const_mul |L|
    exact this.add (integrable_const _)
  refine hdom.mono' ((hf.comp (by fun_prop)).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
  intro p
  have := hb (x + p.1 + p.2)
  have h3 : |x + p.1 + p.2| ≤ |x| + ‖p.1‖ + ‖p.2‖ := by
    simp only [Real.norm_eq_abs]
    calc |x + p.1 + p.2| ≤ |x + p.1| + |p.2| := abs_add_le _ _
      _ ≤ |x| + |p.1| + |p.2| := by gcongr; exact abs_add_le _ _
  have hL : L * |x + p.1 + p.2| ≤ |L| * (|x| + ‖p.1‖ + ‖p.2‖) :=
    calc L * |x + p.1 + p.2| ≤ |L| * |x + p.1 + p.2| := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  rw [Real.norm_eq_abs]
  linarith [le_abs_self C]

/-- **Theorem Q.** If `f*ν = v` on a set with an accumulation point and `f*ν' = v'` on a set
with an accumulation point (with `f*ν`, `f*ν'` real-analytic on ℝ), then `v = v'`. -/
theorem thmQ (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C)
    (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : Integrable id ν) (hν' : Integrable id ν')
    (hA : AnalyticOnNhd ℝ (conv f ν) Set.univ)
    (hA' : AnalyticOnNhd ℝ (conv f ν') Set.univ)
    (v v' : ℝ) (S S' : Set ℝ) (x0 x0' : ℝ) (hx0 : AccPt x0 (𝓟 S)) (hx0' : AccPt x0' (𝓟 S'))
    (hS : ∀ x ∈ S, conv f ν x = v) (hS' : ∀ x ∈ S', conv f ν' x = v') :
    v = v' := by
  have c1 := conv_eq_const_of_accPt f ν v hA S x0 hx0 hS
  have c2 := conv_eq_const_of_accPt f ν' v' hA' S' x0' hx0' hS'
  have hint0 := integrable_prod f L C hf hb ν ν' hν hν' 0
  have hint : Integrable (Function.uncurry fun s t => f (s + t)) (ν.prod ν') := by
    simp only [zero_add] at hint0
    exact hint0
  have swap := integral_integral_swap (μ := ν) (ν := ν')
    (f := fun s t => f (s + t)) hint
  have e1 : ∫ t, ∫ s, f (s + t) ∂ν ∂ν' = v := by
    have : ∀ t, ∫ s, f (s + t) ∂ν = v := fun t => by
      have := c1 t
      simp only [conv] at this
      simpa only [add_comm] using this
    simp only [this]
    simp
  have e2 : ∫ s, ∫ t, f (s + t) ∂ν' ∂ν = v' := by
    have : ∀ s, ∫ t, f (s + t) ∂ν' = v' := fun s => by
      have := c2 s
      simp only [conv] at this
      exact this
    simp only [this]
    simp
  rw [← e2, swap, e1]

#print axioms thmQ
#print axioms conv_eq_const_of_accPt

end Fama.M5.ThmQ
