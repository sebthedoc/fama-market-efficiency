import Fama.M5.ThmQ0

/-!
# Theorem Q in full (Gaussian-smoothed class): Lemma Q1, `|V1| ≤ 1`, finite support

Formalises Thm Q′ (a),(b),(c) for the class
`ν_v = N(0, var v) * ρ_v`, i.e. the law of `−(S'_v + u)` with `u` Gaussian (`var v ≠ 0`) and
`S'_v` (law `ρ_v`, reflected) with a first moment.

Per type `v : ℝ` the data are: payoff `U_v(x) = q_v · x · (v − (f*ν_v)(x))`, a feasible set
`D v ⊆ ℝ` (`ℝ` uncapped, `[−B,B]` capped), and the order law `σ v` with `σ v (argmax)ᶜ = 0`
(best reply).  `A v = argmaxSet` is the set of maximisers over `D v`.  `V1 = {v | A v has an
accumulation point in ℝ}`.

Lean-checked here (chain Q0 → Q1 → thmQ → |V1| ≤ 1 → finite support):
* `lemmaQ1`   : `A v` has an accumulation point ⇒ `f*ν_v ≡ v` on ℝ and `U_v ≡ 0` (so `u_v = 0`).
* `V1_subsingleton` : `|V1| ≤ 1`.
* `argmax_finite_of_not_V1`, `support_finite_of_not_V1` : `v ∉ V1` ⇒ `A v ∩ [−R,R]` finite and
  `σ_v` is carried by a finite subset of `A v` in every compact.
* `thmQ_full` : the conjunction.

Explicit hypotheses (everything is an argument; nothing is hidden): `f` measurable with
`|f y| ≤ L|y| + C`; `var v ≠ 0`; `ρ v` probability with `Integrable id`; `q v ≠ 0`;
`σ v` supported on `A v`.

NOT Lean-checked (still paper-only): that an equilibrium's `ν_v` has this form (modelling
hypothesis: `S'_v` has a first moment and `u` Gaussian), `ν_v` non-Gaussian-smoothed variants,
and Theorem Q″ (spectral-gap argument that `V1 = ∅` in the uncapped game with all-moment order
laws).  Also not formalised: that `σ_v` is `N(dv)`-a.e. purely atomic as a statement about
equilibria of the whole game (only the per-type consequence is proved); the measure-zero
statement is proved for any type law with null singletons (e.g. atomless) (`V1_null`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Fama.M5.ThmQFull

open Fama.M5.ThmQ Fama.M5.ThmQ0

/-- Lemma Q1 on a feasible set `D`: if the maximisers `S ⊆ D` of `U` over `D` have an
accumulation point then `f*ν ≡ v`. -/
theorem conv_eq_of_argmaxOn (f : ℝ → ℝ) (ν : Measure ℝ)
    (hA : AnalyticOnNhd ℝ (conv f ν) Set.univ) (q v : ℝ) (hq : q ≠ 0) (D S : Set ℝ)
    (hSD : S ⊆ D) (x0 : ℝ) (hx0 : AccPt x0 (𝓟 S))
    (hmax : ∀ x ∈ S, ∀ y ∈ D, q * y * (v - conv f ν y) ≤ q * x * (v - conv f ν x)) :
    ∀ x, conv f ν x = v := by
  have hfreq : ∃ᶠ z in 𝓝[≠] x0, z ∈ S := accPt_iff_frequently.mp hx0 |> fun h => by
    simpa [frequently_nhdsWithin_iff, and_comm] using h
  obtain ⟨x1, hx1⟩ := (hfreq.mono fun z hz => hz).exists
  set M := q * x1 * (v - conv f ν x1) with hM
  have hU : AnalyticOnNhd ℝ (fun x => q * x * (v - conv f ν x)) Set.univ := by
    intro x hx
    exact ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub (hA x hx)))
  have hconst : AnalyticOnNhd ℝ (fun _ : ℝ => M) Set.univ := analyticOnNhd_const
  have hEq := hU.eqOn_of_preconnected_of_frequently_eq hconst isPreconnected_univ
    (Set.mem_univ x0) (hfreq.mono fun z hz =>
      le_antisymm (hmax x1 hx1 z (hSD hz)) (hmax z hz x1 (hSD hx1)))
  have h0 : M = 0 := by
    have := hEq (Set.mem_univ 0)
    simp at this
    linarith
  have hne : ∀ x, x ≠ 0 → conv f ν x = v := by
    intro x hx
    have := hEq (Set.mem_univ x)
    simp only [h0] at this
    have h2 : q * x ≠ 0 := mul_ne_zero hq hx
    have h3 : v - conv f ν x = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h
    linarith
  have hacc : AccPt (1 : ℝ) (𝓟 {x : ℝ | x ≠ 0}) := by
    have h0 : ∀ᶠ z in 𝓝 (1 : ℝ), z ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have h : ∃ᶠ z in 𝓝[≠] (1 : ℝ), z ∈ {x : ℝ | x ≠ 0} :=
      (eventually_nhdsWithin_of_eventually_nhds h0).frequently
    exact accPt_iff_frequently.mpr (by simpa [frequently_nhdsWithin_iff, and_comm] using h)
  exact conv_eq_const_of_accPt f ν v hA {x : ℝ | x ≠ 0} 1 hacc hne

section family
variable (f : ℝ → ℝ) (var : ℝ → ℝ≥0) (ρ : ℝ → Measure ℝ) (q : ℝ → ℝ) (D : ℝ → Set ℝ)

/-- Entrant payoff of type `v` at order `x`. -/
noncomputable def U (v x : ℝ) : ℝ := q v * x * (v - conv f (nu (var v) (ρ v)) x)

/-- Set of maximisers of `U v` over the feasible set `D v`. -/
def argmaxSet (v : ℝ) : Set ℝ := {x ∈ D v | ∀ y ∈ D v, U f var ρ q v y ≤ U f var ρ q v x}

/-- `V1`: types whose argmax set has an accumulation point in ℝ. -/
def V1 : Set ℝ := {v | ∃ x0, AccPt x0 (𝓟 (argmaxSet f var ρ q D v))}

variable {f var ρ q D}

/-- **Lemma Q1.** (Hypotheses explicit.) -/
theorem lemmaQ1 (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hq : ∀ v, q v ≠ 0) {v : ℝ} (hv : v ∈ V1 f var ρ q D) :
    (∀ x, conv f (nu (var v) (ρ v)) x = v) ∧ (∀ x, U f var ρ q v x = 0) := by
  obtain ⟨x0, hx0⟩ := hv
  have h := conv_eq_of_argmaxOn f _ (lemmaQ0 f L C hf hb (ρ v) (hρ v) (hvar v)) (q v) v (hq v)
    (D v) (argmaxSet f var ρ q D v) (fun x hx => hx.1) x0 hx0
    (fun x hx y hy => hx.2 y hy)
  refine ⟨h, fun x => ?_⟩
  simp [U, h x]

lemma accPt_univ0 : AccPt (0:ℝ) (𝓟 (Set.univ : Set ℝ)) := by
  rw [AccPt, Filter.principal_univ, inf_top_eq]
  infer_instance

/-- **`|V1| ≤ 1`** (Theorem Q′(b)). -/
theorem V1_subsingleton (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hq : ∀ v, q v ≠ 0) :
    (V1 f var ρ q D).Subsingleton := by
  intro a ha b hb'
  obtain ⟨x0, hx0⟩ := ha
  obtain ⟨x0', hx0'⟩ := hb'
  have ca := (lemmaQ1 L C hf hb hvar hρ hq ⟨x0, hx0⟩).1
  have cb := (lemmaQ1 L C hf hb hvar hρ hq ⟨x0', hx0'⟩).1
  exact thmQ_gauss f L C hf hb (var a) (var b) (hvar a) (hvar b) (ρ a) (ρ b) (hρ a) (hρ b)
    a b Set.univ Set.univ 0 0
    accPt_univ0
    accPt_univ0
    (fun x _ => ca x) (fun x _ => cb x)

/-- `V1` is null for any type law with null singletons (e.g. atomless). -/
theorem V1_null (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hq : ∀ v, q v ≠ 0) (N : Measure ℝ) [NullSingletonClass N] :
    N (V1 f var ρ q D) = 0 :=
  (V1_subsingleton L C hf hb hvar hρ hq).measure_zero N

/-- For `v ∉ V1` the argmax set is finite in every compact interval. -/
theorem argmax_finite_of_not_V1 {v : ℝ} (hv : v ∉ V1 f var ρ q D) (R : ℝ) :
    (argmaxSet f var ρ q D v ∩ Set.Icc (-R) R).Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    Set.inter_subset_right
  exact hv ⟨x, hx.mono (by simp)⟩

/-- Finite support: for `v ∉ V1` and any order law `σ` carried by the argmax set, `σ` is carried
by a finite subset of the argmax set inside each compact. -/
theorem support_finite_of_not_V1 {v : ℝ} (hv : v ∉ V1 f var ρ q D) (σ : Measure ℝ)
    (hσ : σ (argmaxSet f var ρ q D v)ᶜ = 0) (R : ℝ) :
    ∃ F : Finset ℝ, (↑F ⊆ argmaxSet f var ρ q D v) ∧ σ (Set.Icc (-R) R \ ↑F) = 0 := by
  have hfin := argmax_finite_of_not_V1 (D := D) (q := q) (ρ := ρ) (var := var) (f := f) hv R
  refine ⟨hfin.toFinset, by intro x hx; simpa using (hfin.mem_toFinset.mp hx).1, ?_⟩
  refine measure_mono_null (fun x hx => ?_) hσ
  intro hxA
  exact hx.2 (by simp [hfin.mem_toFinset, hxA, hx.1])

/-- **Theorem Q (full, Gaussian-smoothed class).** -/
theorem thmQ_full (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hq : ∀ v, q v ≠ 0) (σ : ℝ → Measure ℝ)
    (hσ : ∀ v, σ v (argmaxSet f var ρ q D v)ᶜ = 0) :
    (∀ v ∈ V1 f var ρ q D, (∀ x, conv f (nu (var v) (ρ v)) x = v) ∧ ∀ x, U f var ρ q v x = 0) ∧
    (V1 f var ρ q D).Subsingleton ∧
    (∀ N : Measure ℝ, NullSingletonClass N → N (V1 f var ρ q D) = 0) ∧
    (∀ v ∉ V1 f var ρ q D, ∀ R : ℝ, ∃ F : Finset ℝ,
        (↑F ⊆ argmaxSet f var ρ q D v) ∧ σ v (Set.Icc (-R) R \ ↑F) = 0) :=
  ⟨fun _ hv => lemmaQ1 L C hf hb hvar hρ hq hv,
   V1_subsingleton L C hf hb hvar hρ hq,
   fun N _ => V1_null L C hf hb hvar hρ hq N,
   fun _ hv R => support_finite_of_not_V1 hv _ (hσ _) R⟩

end family

#print axioms lemmaQ1
#print axioms V1_subsingleton
#print axioms argmax_finite_of_not_V1
#print axioms support_finite_of_not_V1
#print axioms thmQ_full

end Fama.M5.ThmQFull
