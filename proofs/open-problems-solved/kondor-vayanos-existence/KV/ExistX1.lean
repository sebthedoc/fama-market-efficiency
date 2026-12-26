import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-!
# Global solutions of a bounded Lipschitz equation, and continuous dependence

For `f : ℝ → E → E` that is bounded, continuous in time and Lipschitz in the state with one constant:
a solution through every point on the whole line, and a Grönwall bound on both sides of the initial time.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace KV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two solutions separate at most exponentially, forward in time. -/
lemma ode_dist_right {f : ℝ → E → E} {K : ℝ≥0} (hL : ∀ t, LipschitzWith K (f t))
    {x y : ℝ → E} {a b : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (f t (x t)) t)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (f t (y t)) t) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤ dist (x a) (y a) * Real.exp (K * (t - a)) :=
  dist_le_of_trajectories_ODE hL
    (fun t ht => (hx t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl

/-- The same backward in time. -/
lemma ode_dist_left {f : ℝ → E → E} {K : ℝ≥0} (hL : ∀ t, LipschitzWith K (f t))
    {x y : ℝ → E} {a b : ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (f t (x t)) t)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (f t (y t)) t) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤ dist (x b) (y b) * Real.exp (K * (b - t)) := by
  intro t ht
  have hL' : ∀ t, LipschitzWith K (fun v => -(f (-t) v)) := fun t => (hL (-t)).neg
  have key : ∀ z : ℝ → E, (∀ t ∈ Icc a b, HasDerivAt z (f t (z t)) t) →
      ∀ u ∈ Icc (-b) (-a), HasDerivAt (fun u => z (-u)) (-(f (-u) (z (-u)))) u := by
    intro z hz u hu
    have h := hz (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 := h.scomp u (hasDerivAt_neg u)
    rw [neg_one_smul] at h2
    exact h2
  have h := ode_dist_right (f := fun t v => -(f (-t) v)) hL' (key x hx) (key y hy) (-t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [neg_neg] at h
  have e : -t - -b = b - t := by ring
  rwa [e] at h

/-- Two-sided bound for global solutions. -/
lemma ode_dist {f : ℝ → E → E} {K : ℝ≥0} (hL : ∀ t, LipschitzWith K (f t))
    {x y : ℝ → E} (hx : ∀ t, HasDerivAt x (f t (x t)) t) (hy : ∀ t, HasDerivAt y (f t (y t)) t)
    (t₀ t : ℝ) : dist (x t) (y t) ≤ dist (x t₀) (y t₀) * Real.exp (K * |t - t₀|) := by
  rcases le_total t₀ t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ode_dist_right hL (fun t _ => hx t) (fun t _ => hy t) t ⟨h, le_rfl⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact ode_dist_left hL (fun t _ => hx t) (fun t _ => hy t) t ⟨le_rfl, h⟩

/-- A bounded Lipschitz equation has a solution through every point, on the whole line. -/
theorem ode_global [CompleteSpace E] {f : ℝ → E → E} {K C : ℝ≥0}
    (hL : ∀ t, LipschitzWith K (f t))
    (hc : ∀ x, Continuous (fun t => f t x)) (hb : ∀ t x, ‖f t x‖ ≤ C) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ ∀ t, HasDerivAt x (f t (x t)) t := by
  -- a solution on every interval `[t₀ - n - 1, t₀ + n + 1]`
  have h1 : ∀ n : ℕ, ∃ x : ℝ → E, x t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - (n + 1)) (t₀ + (n + 1)), HasDerivAt x (f t (x t)) t := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hP : IsPicardLindelof f (tmin := t₀ - (n + 1)) (tmax := t₀ + (n + 1))
        ⟨t₀, by constructor <;> linarith⟩ x₀ (C * (n + 1)) 0 C K :=
      { lipschitzOnWith := fun t _ => (hL t).lipschitzOnWith
        continuousOn := fun x _ => (hc x).continuousOn
        norm_le := fun t _ x _ => hb t x
        mul_max_le := by simp }
    obtain ⟨x, hx0, hx⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := x₀) (by simp)
    exact ⟨x, hx0, fun t ht => (hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose x hx0 hx using h1
  -- they agree where both are defined
  have h2 : ∀ (m n : ℕ) (t : ℝ), |t - t₀| < m + 1 → |t - t₀| < n + 1 → x m t = x n t := by
    intro m n t hm hn
    rw [abs_lt] at hm hn
    have h3 : dist (x m t₀) (x n t₀) = 0 := by rw [hx0, hx0, dist_self]
    have h4 : dist (x m t) (x n t) ≤ 0 := by
      rcases le_total t₀ t with h | h
      · have := ode_dist_right hL (a := t₀) (b := t)
          (fun s hs => hx m s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (fun s hs => hx n s ⟨by linarith [hs.1], by linarith [hs.2]⟩) t ⟨h, le_rfl⟩
        rwa [h3, zero_mul] at this
      · have := ode_dist_left hL (a := t) (b := t₀)
          (fun s hs => hx m s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (fun s hs => hx n s ⟨by linarith [hs.1], by linarith [hs.2]⟩) t ⟨le_rfl, h⟩
        rwa [h3, zero_mul] at this
    exact dist_le_zero.mp h4
  refine ⟨fun t => x ⌈|t - t₀|⌉₊ t, hx0 _, fun t => ?_⟩
  set N : ℕ := ⌈|t - t₀|⌉₊ + 1 with hN
  have hle : |t - t₀| ≤ ⌈|t - t₀|⌉₊ := Nat.le_ceil _
  have htN : |t - t₀| < N := by rw [hN]; push_cast; linarith
  have hev : (fun s => x ⌈|s - t₀|⌉₊ s) =ᶠ[𝓝 t] x N := by
    have hop : ∀ᶠ s in 𝓝 t, |s - t₀| < N :=
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually
        (gt_mem_nhds htN)
    filter_upwards [hop] with s hs
    exact h2 _ _ s (by linarith [Nat.le_ceil |s - t₀|]) (by linarith)
  have hd : HasDerivAt (x N) (f t (x N t)) t := by
    rw [abs_lt] at htN
    exact hx N t ⟨by linarith [htN.1], by linarith [htN.2]⟩
  have := hd.congr_of_eventuallyEq hev
  rwa [← hev.eq_of_nhds] at this

end KV
