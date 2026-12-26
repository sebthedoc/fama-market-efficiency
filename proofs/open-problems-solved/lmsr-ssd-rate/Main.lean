import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

open scoped Gradient RealInnerProductSpace
open Finset MeasureTheory

noncomputable section
namespace SingleSecurity

/-- Bundles of `K` securities. -/
abbrev Vec (K : ℕ) := EuclideanSpace ℝ (Fin K)
variable {K N : ℕ}

def gradSpace (f : Vec K → ℝ) : Submodule ℝ (Vec K) :=
  Submodule.span ℝ {v | ∃ u u', v = ∇ f u - ∇ f u'}

structure ConvexPlus (f : Vec K → ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  convex : ConvexOn ℝ Set.univ f
  range_hess : ∀ u, LinearMap.range (fderiv ℝ (∇ f) u : Vec K →ₗ[ℝ] Vec K) = gradSpace f

abbrev proj (f : Vec K → ℝ) : Vec K →L[ℝ] Vec K := (gradSpace f).starProjection

variable {f : Vec K → ℝ}

lemma inner_grad (_hf : Differentiable ℝ f) (u v : Vec K) : ⟪∇ f u, v⟫ = fderiv ℝ f u v := by
  simp [gradient]

lemma grad_contDiff (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (∇ f) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ((InnerProductSpace.toDual ℝ (Vec K)).symm.toContinuousLinearEquiv.contDiff).comp h1

lemma inner_hess (hf : ContDiff ℝ 3 f) (u v w : Vec K) :
    ⟪fderiv ℝ (∇ f) u v, w⟫ = fderiv ℝ (fderiv ℝ f) u v w := by
  have h1 : Differentiable ℝ (∇ f) := (grad_contDiff hf).differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have h3 : HasFDerivAt (fun x => ⟪∇ f x, w⟫) ((innerSL ℝ w).comp (fderiv ℝ (∇ f) u)) u := by
    have := (innerSL ℝ w).hasFDerivAt.comp u (h1 u).hasFDerivAt
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp
  have h4 : HasFDerivAt (fun x => ⟪∇ f x, w⟫) ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) u)) u := by
    have := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp u (h2 u).hasFDerivAt
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [inner_grad (hf.differentiable (by norm_num))]
  have := congrArg (fun A => A v) (h3.unique h4)
  simpa [real_inner_comm] using this

lemma hess_symm (hf : ContDiff ℝ 3 f) (u v w : Vec K) :
    ⟪fderiv ℝ (∇ f) u v, w⟫ = ⟪v, fderiv ℝ (∇ f) u w⟫ := by
  rw [real_inner_comm (fderiv ℝ (∇ f) u w) v, inner_hess hf, inner_hess hf]
  have : IsSymmSndFDerivAt ℝ f u := hf.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)
  exact this v w

lemma grad_sub_mem (u u' : Vec K) : ∇ f u - ∇ f u' ∈ gradSpace f :=
  Submodule.subset_span ⟨u, u', rfl⟩

lemma inner_grad_sub (u u' v : Vec K) : ⟪∇ f u - ∇ f u', v⟫ = ⟪∇ f u - ∇ f u', proj f v⟫ := by
  have h := (gradSpace f).sub_starProjection_mem_orthogonal v
  have := (Submodule.mem_orthogonal _ _).1 h _ (grad_sub_mem (f := f) u u')
  rw [inner_sub_right] at this
  linarith

/-- Along a direction that the gradient does not see, the function is a straight line. -/
lemma line_of_proj_zero (hf : ContDiff ℝ 3 f) (x v : Vec K) (hv : proj f v = 0) :
    f (x + v) = f x + ⟪∇ f x, v⟫ := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v) - t * ⟪∇ f x, v⟫) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 := (hd (x + t • v)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := h2.sub ((hasDerivAt_id t).mul_const ⟪∇ f x, v⟫)
    have h4 := inner_grad_sub (f := f) (x + t • v) x v
    rw [hv, inner_zero_right, inner_sub_left, inner_grad hd] at h4
    rw [one_mul, h4] at h3
    exact h3
  have := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) 1 0
  rw [inner_grad hd] at this ⊢
  simp at this; linarith

lemma grad_add_of_proj_zero (hf : ContDiff ℝ 3 f) (x v : Vec K) (hv : proj f v = 0) :
    ∇ f (x + v) = ∇ f x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h0 : (fun y => f (y + v)) = fun y => f y + ⟪∇ f x, v⟫ := by
    funext y
    rw [line_of_proj_zero hf y v hv]
    have := inner_grad_sub (f := f) y x v
    rw [hv, inner_zero_right, inner_sub_left] at this
    linarith
  have h1 : fderiv ℝ (fun y => f (y + v)) x = fderiv ℝ f (x + v) := fderiv_comp_add_right v
  rw [h0, fderiv_add_const] at h1
  simp [gradient, h1]

lemma grad_proj (hf : ContDiff ℝ 3 f) (x : Vec K) : ∇ f (proj f x) = ∇ f x := by
  have h : proj f (x - proj f x) = 0 := by
    have := (gradSpace f).sub_starProjection_mem_orthogonal x
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 this
  have := grad_add_of_proj_zero hf (proj f x) (x - proj f x) h
  simpa using this.symm

lemma hess_nonneg (hf : ConvexPlus f) (u w : Vec K) : 0 ≤ ⟪fderiv ℝ (∇ f) u w, w⟫ := by
  have hd : Differentiable ℝ f := hf.smooth.differentiable (by norm_num)
  have hg : Differentiable ℝ (∇ f) := (grad_contDiff hf.smooth).differentiable (by norm_num)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add u
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (u + t • w)) ⟪∇ f (u + t • w), w⟫ t := by
    intro t
    have := (hd (u + t • w)).hasFDerivAt.comp_hasDerivAt t (hl t)
    rwa [← inner_grad hd] at this
  have h2 : ConvexOn ℝ Set.univ (fun t : ℝ => f (u + t • w)) := by
    have := hf.convex.comp_affineMap (AffineMap.lineMap u (u + w))
    simpa [Function.comp_def, AffineMap.lineMap_apply, add_comm] using this
  have h3 : Monotone (fun t : ℝ => ⟪∇ f (u + t • w), w⟫) := by
    have h := h2.monotoneOn_deriv (fun t _ => (h1 t).differentiableAt)
    intro a b hab
    have := h (Set.mem_univ a) (Set.mem_univ b) hab
    rwa [(h1 a).deriv, (h1 b).deriv] at this
  have h4 : HasDerivAt (fun t : ℝ => ⟪∇ f (u + t • w), w⟫) ⟪fderiv ℝ (∇ f) u w, w⟫ 0 := by
    have h5 := (hg (u + (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hl 0)
    have := h5.inner ℝ (hasDerivAt_const (0:ℝ) w)
    simpa using this
  rw [← h4.deriv]; exact h3.deriv_nonneg

lemma hess_pos (hf : ConvexPlus f) (u w : Vec K) (hw : w ∈ gradSpace f) (h0 : w ≠ 0) :
    0 < ⟪fderiv ℝ (∇ f) u w, w⟫ := by
  refine lt_of_le_of_ne (hess_nonneg hf u w) fun h => h0 ?_
  set A := fderiv ℝ (∇ f) u with hA
  have hAw : A w = 0 := by
    -- Cauchy-Schwarz for the non-negative symmetric form
    by_contra hne
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * ⟪A w, A w⟫ + t ^ 2 * ⟪A (A w), A w⟫ := by
      intro t
      have := hess_nonneg hf u (w + t • A w)
      rw [← hA] at this
      have hs : ⟪A (A w), w⟫ = ⟪A w, A w⟫ := hess_symm hf.smooth u (A w) w
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at this
      rw [hs] at this; nlinarith [h]
    have hp : 0 < ⟪A w, A w⟫ := real_inner_self_pos.2 hne
    set p := ⟪A w, A w⟫
    set s := ⟪A (A w), A w⟫
    have hs0 : 0 ≤ s := hess_nonneg hf u (A w)
    have := hq (-(p / (s + 1)))
    have h1 : 0 < s + 1 := by linarith
    have h2 : 2 * -(p / (s + 1)) * p + (-(p / (s + 1))) ^ 2 * s = -(p ^ 2 * (s + 2)) / (s + 1) ^ 2 := by
      field_simp; ring
    rw [h2] at this
    have : -(p ^ 2 * (s + 2)) / (s + 1) ^ 2 < 0 := div_neg_of_neg_of_pos (by nlinarith [mul_pos (pow_pos hp 2) (by linarith : 0 < s + 2)]) (by positivity)
    linarith
  rw [← hf.range_hess u] at hw
  obtain ⟨v, hv⟩ := hw
  have hv' : A v = w := hv
  have : ⟪w, w⟫ = 0 := by
    nth_rewrite 1 [← hv']
    rw [hess_symm hf.smooth u v w, ← hA, hAw, inner_zero_right]
  exact inner_self_eq_zero.1 this

/-- Fact (1) of the proof. -/
theorem local_bounds (hf : ConvexPlus f) (z : Vec K) : ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
    ∀ x y, ‖proj f (x - z)‖ ≤ 1 → ‖proj f (y - z)‖ ≤ 1 →
      ‖∇ f x - ∇ f y‖ ≤ L * ‖proj f (x - y)‖ ∧
      c * ‖proj f (x - y)‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫ := by
  have hg2 := grad_contDiff hf.smooth
  have hg : Differentiable ℝ (∇ f) := hg2.differentiable (by norm_num)
  have hcont : Continuous (fderiv ℝ (∇ f)) := hg2.continuous_fderiv (by norm_num)
  set B := Metric.closedBall (proj f z) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hmem : ∀ x, ‖proj f (x - z)‖ ≤ 1 → proj f x ∈ B := by
    intro x hx; rw [map_sub] at hx; simpa [B, dist_eq_norm] using hx
  obtain ⟨L0, hL0⟩ := hB.exists_bound_of_continuousOn (f := fderiv ℝ (∇ f)) hcont.continuousOn
  -- the least curvature
  have hc : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ B, ∀ w ∈ gradSpace f, c * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) u w, w⟫ := by
    set S := Metric.sphere (0 : Vec K) 1 ∩ (gradSpace f : Set (Vec K))
    have hS : IsCompact S := (isCompact_sphere _ _).inter_right (gradSpace f).isClosed_of_finiteDimensional
    have hφ : Continuous (fun p : Vec K × Vec K => ⟪fderiv ℝ (∇ f) p.1 p.2, p.2⟫) :=
      ((hcont.comp continuous_fst).clm_apply continuous_snd).inner continuous_snd
    have hscale : ∀ c : ℝ, (∀ p ∈ B ×ˢ S, c ≤ ⟪fderiv ℝ (∇ f) p.1 p.2, p.2⟫) →
        ∀ u ∈ B, ∀ w ∈ gradSpace f, c * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) u w, w⟫ := by
      intro c hc u hu w hw
      by_cases h0 : w = 0
      · simp [h0]
      have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
      have hm : (‖w‖⁻¹ • w) ∈ S := ⟨by simp [norm_smul, hn.ne'], (gradSpace f).smul_mem _ hw⟩
      have := hc (u, ‖w‖⁻¹ • w) ⟨hu, hm⟩
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at this
      calc c * ‖w‖ ^ 2 ≤ (‖w‖⁻¹ * (‖w‖⁻¹ * ⟪fderiv ℝ (∇ f) u w, w⟫)) * ‖w‖ ^ 2 := by gcongr
        _ = _ := by field_simp
    rcases (B ×ˢ S).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, hscale 1 (by simp [he])⟩
    · obtain ⟨p, hp, hmin⟩ := (hB.prod hS).exists_isMinOn hne hφ.continuousOn
      refine ⟨_, hess_pos hf p.1 p.2 hp.2.2 ?_, hscale _ fun q hq => hmin hq⟩
      intro h; have := hp.2.1; simp [h] at this
  obtain ⟨c, hc0, hc⟩ := hc
  refine ⟨c, max L0 1, hc0, by positivity, fun x y hx hy => ⟨?_, ?_⟩⟩
  · have := (convex_closedBall (proj f z) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hg u) hL0 (hmem y hy) (hmem x hx)
    rw [grad_proj hf.smooth, grad_proj hf.smooth, ← map_sub] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  · set w := proj f (x - y) with hw
    have hwG : w ∈ gradSpace f := Submodule.starProjection_apply_mem _ _
    rw [inner_grad_sub, ← hw]
    have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ⟪∇ f (proj f y + t • w), w⟫)
        ⟪fderiv ℝ (∇ f) (proj f y + t • w) w, w⟫ t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => proj f y + t • w) w t := by
        simpa using ((hasDerivAt_id t).smul_const w).const_add (proj f y)
      have h5 := (hg (proj f y + t • w)).hasFDerivAt.comp_hasDerivAt t h1
      simpa using h5.inner ℝ (hasDerivAt_const t w)
    obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope _ _ (zero_lt_one' ℝ)
      (fun t _ => (hl t).continuousAt.continuousWithinAt) (fun t _ => hl t)
    have hu : proj f y + t • w ∈ B := by
      have := (convex_closedBall (proj f z) 1).add_smul_sub_mem (hmem y hy) (hmem x hx)
        ⟨ht.1.le, ht.2.le⟩
      rwa [← map_sub, ← hw] at this
    have h2 := hc _ hu w hwG
    rw [h] at h2
    have h3 : proj f y + (1:ℝ) • w = proj f x := by rw [hw, map_sub]; simp
    rw [h3] at h2
    simp only [zero_smul, add_zero, sub_zero, div_one, grad_proj hf.smooth] at h2
    rwa [← inner_sub_left] at h2

/-- How differently the traders are away from their final holdings (sum of squared
distances from the mean). -/
def spread (z : Fin N → Vec K) : ℝ := ∑ i, ‖z i‖ ^ 2 - ‖∑ i, z i‖ ^ 2 / N

lemma spread_update (z : Fin N → Vec K) (i : Fin N) (v : Vec K) (hN : 0 < N) :
    spread (Function.update z i (z i + v)) =
      spread z + 2 * ⟪z i - (N : ℝ)⁻¹ • ∑ j, z j, v⟫ + (1 - 1 / N) * ‖v‖ ^ 2 := by
  have h1 : ∑ j, Function.update z i (z i + v) j = ∑ j, z j + v := by
    rw [Finset.sum_update_of_mem (mem_univ i), ← Finset.add_sum_erase univ z (mem_univ i)]
    simp [Finset.sdiff_singleton_eq_erase]; abel
  have h2 : ∑ j, ‖Function.update z i (z i + v) j‖ ^ 2 =
      ∑ j, ‖z j‖ ^ 2 + (‖z i + v‖ ^ 2 - ‖z i‖ ^ 2) := by
    rw [← Finset.add_sum_erase univ _ (mem_univ i),
      ← Finset.add_sum_erase univ (fun j => ‖z j‖ ^ 2) (mem_univ i)]
    have : ∑ j ∈ univ.erase i, ‖Function.update z i (z i + v) j‖ ^ 2 =
        ∑ j ∈ univ.erase i, ‖z j‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]; simp; ring
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold spread
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real, inner_sub_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  field_simp; ring

/-- Step (d) of the proof: the sum over all possible trades. -/
theorem sum_step (z : Fin N → Vec K) (S : Vec K) (δ : Fin N → Fin K → ℝ) (p : Fin K → Vec K)
    (A b W p0 : ℝ) (hN : 2 ≤ N) (hA : 0 < A) (hb : 0 < b) (hb1 : b ≤ 1) (hW : 0 ≤ W)
    (hp0 : 0 < p0) (hWz : W ^ 2 = ∑ i, ‖z i‖ ^ 2 + ‖S‖ ^ 2) (hS : ‖∑ i, z i‖ ≤ ‖S‖)
    (hp : ∀ k, ‖p k‖ ≤ 1) (hp' : ∀ k, p0 ≤ ‖p k‖ ^ 2)
    (h1 : ∀ i j k, |δ i k - δ j k| ≤ A * b * W)
    (h2 : ∀ i, ‖S‖ ^ 2 ≤ A * (∑ k, δ i k ^ 2 + b ^ 2 * W ^ 2)) :
    N * K * spread z + p0 / (2 * A) * ‖S‖ ^ 2 - (4 * N * K * A + N * p0 / 2) * b * W ^ 2 ≤
      ∑ i, ∑ k, spread (Function.update z i (z i + δ i k • p k)) := by
  have hN0 : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set m := (N : ℝ)⁻¹ • ∑ j, z j with hm
  have hSW : ‖S‖ ≤ W := by
    refine abs_le_of_sq_le_sq' ?_ hW |>.2
    rw [hWz]; have : 0 ≤ ∑ i, ‖z i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hzW : ∀ i, ‖z i‖ ≤ W := fun i => by
    refine abs_le_of_sq_le_sq' ?_ hW |>.2
    rw [hWz]
    have := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)
    have h3 : 0 ≤ ‖S‖ ^ 2 := by positivity
    linarith
  have hmW : ‖m‖ ≤ W := by
    rw [hm, norm_smul, norm_inv, Real.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ j, z j‖ ≤ 1 * W := by
          gcongr
          · exact inv_le_one_of_one_le₀ (by linarith)
          · exact hS.trans hSW
      _ = W := one_mul W
  have hdev : ∀ i k, |⟪z i - m, p k⟫| ≤ 2 * W := fun i k => by
    calc _ ≤ ‖z i - m‖ * ‖p k‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖z i‖ + ‖m‖) * 1 := by gcongr; exact norm_sub_le _ _; exact hp k
      _ ≤ 2 * W := by linarith [hzW i]
  have hzero : ∀ k, ∑ i, ⟪z i - m, p k⟫ = 0 := fun k => by
    have hNp : (0:ℝ) < N := by linarith
    rw [← sum_inner, Finset.sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, hm]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0), one_smul, sub_self, inner_zero_left]
  have hfirst : ∀ k, -(4 * N * A * b * W ^ 2) ≤ ∑ i, 2 * (δ i k * ⟪z i - m, p k⟫) := fun k => by
    let o : Fin N := ⟨0, hN0⟩
    have h3 : ∑ i, 2 * (δ i k * ⟪z i - m, p k⟫) = ∑ i, 2 * ((δ i k - δ o k) * ⟪z i - m, p k⟫) := by
      have : ∑ i, 2 * (δ o k * ⟪z i - m, p k⟫) = 0 := by
        rw [← mul_sum, ← mul_sum, hzero]; simp
      rw [← sub_zero (∑ i, 2 * (δ i k * ⟪z i - m, p k⟫)), ← this, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h3]
    calc -(4 * N * A * b * W ^ 2) = ∑ _i : Fin N, -(2 * (A * b * W * (2 * W))) := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => by
        have h4 : |(δ i k - δ o k) * ⟪z i - m, p k⟫| ≤ A * b * W * (2 * W) := by
          rw [abs_mul]; exact mul_le_mul (h1 i o k) (hdev i k) (abs_nonneg _) (by positivity)
        linarith [(abs_le.1 h4).1]
  have hsq : ∀ i, ‖S‖ ^ 2 / A - b * W ^ 2 ≤ ∑ k, δ i k ^ 2 := fun i => by
    have h3 : ‖S‖ ^ 2 / A ≤ ∑ k, δ i k ^ 2 + b ^ 2 * W ^ 2 := by
      rw [div_le_iff₀ hA]; linarith [h2 i]
    have : b ^ 2 * W ^ 2 ≤ b * W ^ 2 := by gcongr; nlinarith
    linarith
  have hterm : ∀ i k, spread z + 2 * (δ i k * ⟪z i - m, p k⟫) + p0 / 2 * δ i k ^ 2 ≤
      spread (Function.update z i (z i + δ i k • p k)) := fun i k => by
    rw [spread_update z i _ hN0, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← hm]
    have h3 : (1 : ℝ) / 2 ≤ 1 - 1 / N := by
      have : (1 : ℝ) / N ≤ 1 / 2 := by gcongr
      linarith
    have h4 : 1 / 2 * p0 ≤ (1 - 1 / N) * ‖p k‖ ^ 2 := by
      apply mul_le_mul h3 (hp' k) hp0.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (δ i k))]
  have hK : ∑ i, ∑ k, 2 * (δ i k * ⟪z i - m, p k⟫) ≥ -(4 * N * K * A * b * W ^ 2) := by
    rw [sum_comm]
    calc _ ≥ ∑ _k : Fin K, -(4 * N * A * b * W ^ 2) := sum_le_sum fun k _ => hfirst k
      _ = _ := by simp; ring
  have hD : ∑ i, ∑ k, p0 / 2 * δ i k ^ 2 ≥ p0 / (2 * A) * ‖S‖ ^ 2 - N * p0 / 2 * b * W ^ 2 := by
    have h3 : ∑ i, ∑ k, p0 / 2 * δ i k ^ 2 ≥ ∑ _i : Fin N, p0 / 2 * (‖S‖ ^ 2 / A - b * W ^ 2) :=
      sum_le_sum fun i _ => by rw [← mul_sum]; have := hsq i; gcongr
    have h4 : ∑ _i : Fin N, p0 / 2 * (‖S‖ ^ 2 / A - b * W ^ 2) =
        N * (p0 / (2 * A) * ‖S‖ ^ 2) - N * p0 / 2 * b * W ^ 2 := by simp; field_simp
    have h5 : 0 ≤ p0 / (2 * A) * ‖S‖ ^ 2 := by positivity
    nlinarith
  calc _ ≤ ∑ i, ∑ k, (spread z + 2 * (δ i k * ⟪z i - m, p k⟫) + p0 / 2 * δ i k ^ 2) := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun k _ => hterm i k

lemma spread_le (z : Fin N → Vec K) : spread z ≤ ∑ i, ‖z i‖ ^ 2 := by
  unfold spread; have : 0 ≤ ‖∑ i, z i‖ ^ 2 / N := by positivity
  linarith

lemma le_spread (z : Fin N → Vec K) (S : Vec K) (hN : 1 ≤ N) (hS : ‖∑ i, z i‖ ≤ ‖S‖) :
    ∑ i, ‖z i‖ ^ 2 ≤ spread z + ‖S‖ ^ 2 := by
  have h1 : ‖∑ i, z i‖ ^ 2 / N ≤ ‖S‖ ^ 2 := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc _ ≤ ‖∑ i, z i‖ ^ 2 := div_le_self (by positivity) hN'
      _ ≤ _ := by gcongr
  unfold spread; linarith

/-- The two bounds of fact (1), on the set of points whose visible part is within 1 of `z`. -/
def Bounds (f : Vec K → ℝ) (z : Vec K) (c L : ℝ) : Prop :=
  ∀ x y, ‖proj f (x - z)‖ ≤ 1 → ‖proj f (y - z)‖ ≤ 1 →
      ‖∇ f x - ∇ f y‖ ≤ L * ‖proj f (x - y)‖ ∧
      c * ‖proj f (x - y)‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫

/-- The `k`-th unit vector: one unit of security `k`. -/
abbrev unit (k : Fin K) : Vec K := EuclideanSpace.single k (1 : ℝ)

lemma norm_proj_le (f : Vec K → ℝ) (v : Vec K) : ‖proj f v‖ ≤ ‖v‖ :=
  (gradSpace f).norm_starProjection_apply_le v

lemma norm_unit (k : Fin K) : ‖unit k‖ = 1 := by simp

lemma inner_unit_abs_le (v : Vec K) (k : Fin K) : |⟪v, unit k⟫| ≤ ‖v‖ := by
  simpa using abs_real_inner_le_norm v (unit k)

/-- The price of a security moves at least in proportion to the amount bought. -/
lemma price_moves {f : Vec K → ℝ} {z : Vec K} {c L g : ℝ} (hB : Bounds f z c L) (hc : 0 < c)
    (k : Fin K) (hg : g ≤ ‖proj f (unit k)‖ ^ 2) (x y : Vec K) (t : ℝ)
    (hx : ‖proj f (x - z)‖ ≤ 1) (hy : ‖proj f (y - z)‖ ≤ 1) (hxy : x - y = t • unit k) :
    c * g * |t| ≤ |⟪∇ f x - ∇ f y, unit k⟫| := by
  have h := (hB x y hx hy).2
  rw [hxy, map_smul, norm_smul, mul_pow, inner_smul_right, Real.norm_eq_abs, sq_abs] at h
  by_cases ht : t = 0
  · simp [ht]
  have ht' : 0 < |t| := abs_pos.2 ht
  have h1 : t * ⟪∇ f x - ∇ f y, unit k⟫ ≤ |t| * |⟪∇ f x - ∇ f y, unit k⟫| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : c * (|t| ^ 2 * g) ≤ c * (t ^ 2 * ‖proj f (unit k)‖ ^ 2) := by
    rw [sq_abs]; gcongr
  have h3 : |t| * (c * g * |t|) ≤ |t| * |⟪∇ f x - ∇ f y, unit k⟫| := by
    calc _ = c * (|t| ^ 2 * g) := by ring
      _ ≤ _ := h2.trans (h.trans h1)
  exact le_of_mul_le_mul_left h3 ht'

/-- If the price vector is off, it is off in proportion to the visible part of the holdings. -/
lemma gap_le {f : Vec K → ℝ} {z : Vec K} {c L : ℝ} (hB : Bounds f z c L)
    (x y : Vec K) (hx : ‖proj f (x - z)‖ ≤ 1) (hy : ‖proj f (y - z)‖ ≤ 1) :
    c * ‖proj f (x - y)‖ ≤ ‖∇ f x - ∇ f y‖ := by
  have h := (hB x y hx hy).2
  rw [inner_grad_sub] at h
  have h1 := h.trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (proj f (x - y))).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · refine le_of_mul_le_mul_right ?_ h0
    calc _ = c * ‖proj f (x - y)‖ ^ 2 := by ring
      _ ≤ _ := h1

/-- Steps (a), (b), (c) of the proof, for one state. `y i` is the point at which trader `i`
stands, `u` the state of the market maker, starred letters belong to the minimiser,
`W` measures the distance from the minimiser. -/
theorem step_bounds {T C : Vec K → ℝ} {τ s : Vec K} {c L g α b W : ℝ}
    (hBT : Bounds T τ c L) (hBC : Bounds C s c L) (hc : 0 < c) (hL : 0 < L)
    (hg : 0 < g) (hgk : ∀ k, g ≤ ‖proj C (unit k)‖ ^ 2) (hα : 0 < α)
    (hb : 0 < b) (hb1 : b ≤ 1) (hb2 : b * (2 * L * α) ≤ c * g) (hW : 0 ≤ W)
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) (haα : ∀ i, a i ≤ α)
    (x : Fin N → Vec K) (y ystar : Fin N → Vec K) (u ustar m S : Vec K)
    (hy : ∀ i, y i - ystar i = -(a i • x i)) (hu : u - ustar = b⁻¹ • S)
    (hmT : ∀ i, ∇ T (ystar i) = m) (hmC : ∇ C ustar = m)
    (hysB : ∀ i, ‖proj T (ystar i - τ)‖ ≤ 1)
    (huB : ‖proj C (u - s)‖ ≤ 1) (husB : ‖proj C (ustar - s)‖ ≤ 1)
    (hxW : ∀ i, ‖proj T (x i)‖ ≤ W) (hSW : ‖proj C S‖ ≤ W)
    (δ : Fin N → Fin K → ℝ)
    (hyB' : ∀ i k, ‖proj T (y i - (a i * δ i k) • unit k - τ)‖ ≤ 1)
    (huB' : ∀ i k, ‖proj C (u + (b⁻¹ * δ i k) • unit k - s)‖ ≤ 1)
    (hfoc : ∀ i k, ⟪∇ C (u + (b⁻¹ * δ i k) • unit k), unit k⟫ =
      ⟪∇ T (y i - (a i * δ i k) • unit k), unit k⟫) :
    let C3 := 2 * L * (α + 1) / (c * g)
    let C4 := L * α * (1 + C3)
    (∀ i k, |δ i k| ≤ C3 * W) ∧
    (∀ i j k, |δ i k - δ j k| ≤ 2 * C4 / (c * g) * b * W) ∧
    (∀ i, ‖proj C S‖ ^ 2 ≤ 2 * L ^ 2 / c ^ 2 * ∑ k, δ i k ^ 2 +
      2 * K * C4 ^ 2 / c ^ 2 * (b ^ 2 * W ^ 2)) := by
  intro C3 C4
  have hcg : 0 < c * g := by positivity
  have hC3 : 0 < C3 := by positivity
  have hC4 : 0 < C4 := by positivity
  -- the right side of the first-order condition is small
  have hR : ∀ i k, |⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - m, unit k⟫| ≤ L * α * (W + |δ i k|) := by
    intro i k
    rw [inner_sub_left, hfoc, ← inner_sub_left, ← hmT i]
    refine (inner_unit_abs_le _ _).trans (((hBT _ _ (hyB' i k) (hysB i)).1).trans ?_)
    have h1 : y i - (a i * δ i k) • unit k - ystar i = -(a i • (x i + δ i k • unit k)) := by
      have := hy i
      rw [sub_right_comm, this, smul_add, smul_smul]; abel
    rw [h1, map_neg, norm_neg, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (ha i), map_add,
      map_smul, mul_assoc]
    have h2 : ‖proj T (x i) + δ i k • proj T (unit k)‖ ≤ W + |δ i k| := by
      refine (norm_add_le _ _).trans (add_le_add (hxW i) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have := (norm_proj_le T (unit k)).trans (norm_unit k).le
      nlinarith [abs_nonneg (δ i k)]
    have := haα i
    gcongr
  have hbu : ∀ i k, u + (b⁻¹ * δ i k) • unit k - u = (b⁻¹ * δ i k) • unit k := fun i k => by abel
  have hSn : ‖proj C (u - ustar)‖ = b⁻¹ * ‖proj C S‖ := by
    rw [hu, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hbabs : ∀ t : ℝ, |b⁻¹ * t| = b⁻¹ * |t| := fun t => by
    rw [abs_mul, abs_of_pos (by positivity)]
  -- (a)
  have hA : ∀ i k, |δ i k| ≤ C3 * W := by
    intro i k
    have h1 := price_moves hBC hc k (hgk k) _ u _ (huB' i k) huB (hbu i k)
    have h2 : |⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - ∇ C u, unit k⟫| ≤
        L * α * (W + |δ i k|) + L * (b⁻¹ * W) := by
      have h3 : ⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - ∇ C u, unit k⟫ =
          ⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - m, unit k⟫ - ⟪∇ C u - ∇ C ustar, unit k⟫ := by
        rw [hmC, ← inner_sub_left]; congr 1; abel
      rw [h3]
      refine (abs_sub _ _).trans (add_le_add (hR i k) ?_)
      refine (inner_unit_abs_le _ _).trans ((hBC _ _ huB husB).1.trans ?_)
      rw [hSn]; gcongr
    rw [hbabs] at h1
    have h3 := h1.trans h2
    have h4 : b * (c * g * (b⁻¹ * |δ i k|)) ≤ b * (L * α * (W + |δ i k|) + L * (b⁻¹ * W)) := by
      gcongr
    have h5 : c * g * |δ i k| ≤ b * (L * α) * (W + |δ i k|) + L * W := by
      calc _ = b * (c * g * (b⁻¹ * |δ i k|)) := by field_simp
        _ ≤ _ := h4
        _ = _ := by field_simp
    have h6 : b * (L * α) * W ≤ L * α * W := by
      have : b * (L * α * W) ≤ 1 * (L * α * W) := by gcongr
      linarith
    have h7 : c * g * |δ i k| ≤ 2 * L * (α + 1) * W := by
      have h8 : b * (2 * L * α) * |δ i k| ≤ c * g * |δ i k| := by gcongr
      nlinarith
    calc |δ i k| ≤ (2 * L * (α + 1) * W) / (c * g) := by rw [le_div_iff₀ hcg]; linarith
      _ = _ := by simp only [C3]; ring
  have hR' : ∀ i k, |⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - m, unit k⟫| ≤ C4 * W := by
    intro i k
    refine (hR i k).trans ?_
    calc _ ≤ L * α * (W + C3 * W) := by gcongr; exact hA i k
      _ = _ := by simp only [C4]; ring
  refine ⟨hA, ?_, ?_⟩
  · -- (b)
    intro i j k
    have h0 : u + (b⁻¹ * δ i k) • unit k - (u + (b⁻¹ * δ j k) • unit k) =
        (b⁻¹ * (δ i k - δ j k)) • unit k := by rw [mul_sub, sub_smul]; abel
    have h1 := price_moves hBC hc k (hgk k) _ _ _ (huB' i k) (huB' j k) h0
    have h2 : |⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - ∇ C (u + (b⁻¹ * δ j k) • unit k), unit k⟫|
        ≤ C4 * W + C4 * W := by
      have h3 : ⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - ∇ C (u + (b⁻¹ * δ j k) • unit k), unit k⟫ =
          ⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - m, unit k⟫ -
          ⟪∇ C (u + (b⁻¹ * δ j k) • unit k) - m, unit k⟫ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [h3]; exact (abs_sub _ _).trans (add_le_add (hR' i k) (hR' j k))
    rw [hbabs] at h1
    have h3 := h1.trans h2
    have h4 : c * g * |δ i k - δ j k| ≤ b * (C4 * W + C4 * W) := by
      calc _ = b * (c * g * (b⁻¹ * |δ i k - δ j k|)) := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ (b * (C4 * W + C4 * W)) / (c * g) := by rw [le_div_iff₀ hcg]; linarith
      _ = _ := by ring
  · -- (c)
    intro i
    have h1 := gap_le hBC u ustar huB husB
    rw [hSn, hmC] at h1
    have h2 : ∀ k, ⟪∇ C u - m, unit k⟫ ^ 2 ≤ 2 * (L * (b⁻¹ * |δ i k|)) ^ 2 + 2 * (C4 * W) ^ 2 := by
      intro k
      have h3 : ⟪∇ C u - m, unit k⟫ = ⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - m, unit k⟫ -
          ⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - ∇ C u, unit k⟫ := by
        rw [← inner_sub_left]; congr 1; abel
      have h4 : |⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - ∇ C u, unit k⟫| ≤ L * (b⁻¹ * |δ i k|) := by
        refine (inner_unit_abs_le _ _).trans ((hBC _ _ (huB' i k) huB).1.trans ?_)
        rw [hbu, map_smul, norm_smul, Real.norm_eq_abs, hbabs]
        have := (norm_proj_le C (unit k)).trans (norm_unit k).le
        have h7 : b⁻¹ * |δ i k| * ‖proj C (unit k)‖ ≤ b⁻¹ * |δ i k| :=
          mul_le_of_le_one_right (by positivity) this
        exact mul_le_mul_of_nonneg_left h7 hL.le
      have h5 := sq_le_sq' (by linarith [(abs_le.1 h4).1]) (abs_le.1 h4).2
      have h6 := sq_le_sq' (by linarith [(abs_le.1 (hR' i k)).1]) (abs_le.1 (hR' i k)).2
      rw [h3]
      nlinarith [sq_nonneg (⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - m, unit k⟫ +
          ⟪∇ C (u + (b⁻¹ * δ i k) • unit k) - ∇ C u, unit k⟫)]
    have h3 : ‖∇ C u - m‖ ^ 2 = ∑ k, ⟪∇ C u - m, unit k⟫ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun k _ => ?_
      rw [EuclideanSpace.inner_single_right]; simp
    have h4 : (c * (b⁻¹ * ‖proj C S‖)) ^ 2 ≤
        ∑ k, (2 * (L * (b⁻¹ * |δ i k|)) ^ 2 + 2 * (C4 * W) ^ 2) := by
      calc _ ≤ ‖∇ C u - m‖ ^ 2 := by gcongr
        _ = _ := h3
        _ ≤ _ := sum_le_sum fun k _ => h2 k
    have h5 : ∑ k, (2 * (L * (b⁻¹ * |δ i k|)) ^ 2 + 2 * (C4 * W) ^ 2) =
        2 * L ^ 2 * b⁻¹ ^ 2 * ∑ k, δ i k ^ 2 + 2 * K * C4 ^ 2 * W ^ 2 := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun k _ => by rw [mul_pow, mul_pow, sq_abs]; ring
      · simp; ring
    rw [h5] at h4
    calc ‖proj C S‖ ^ 2 = b ^ 2 / c ^ 2 * (c * (b⁻¹ * ‖proj C S‖)) ^ 2 := by field_simp
      _ ≤ b ^ 2 / c ^ 2 * (2 * L ^ 2 * b⁻¹ ^ 2 * ∑ k, δ i k ^ 2 + 2 * K * C4 ^ 2 * W ^ 2) := by gcongr
      _ = _ := by field_simp

/-- The Bregman gap: how far `f` at `y` lies above its tangent at `z`. -/
def breg (f : Vec K → ℝ) (z y : Vec K) : ℝ := f y - f z - ⟪∇ f z, y - z⟫

lemma line_deriv {f : Vec K → ℝ} (hf : Differentiable ℝ f) (z w : Vec K) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (z + t • w)) ⟪∇ f (z + t • w), w⟫ t := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add z
  have := (hf (z + t • w)).hasFDerivAt.comp_hasDerivAt t h1
  rwa [← inner_grad hf] at this

lemma line_convex {f : Vec K → ℝ} (hc : ConvexOn ℝ Set.univ f) (z w : Vec K) :
    ConvexOn ℝ Set.univ (fun t : ℝ => f (z + t • w)) := by
  have := hc.comp_affineMap (AffineMap.lineMap z (z + w))
  simpa [Function.comp_def, AffineMap.lineMap_apply, add_comm] using this

lemma breg_nonneg {f : Vec K → ℝ} (hf : Differentiable ℝ f) (hc : ConvexOn ℝ Set.univ f)
    (z y : Vec K) : 0 ≤ breg f z y := by
  have h := (line_convex hc z (y - z)).deriv_le_slope (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one (line_deriv hf z (y - z) 0).differentiableAt
  rw [(line_deriv hf z (y - z) 0).deriv, slope_def_field] at h
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at h
  unfold breg; linarith

lemma breg_le {f : Vec K → ℝ} {z : Vec K} {c L : ℝ} (hB : Bounds f z c L)
    (hf : Differentiable ℝ f) (hc : ConvexOn ℝ Set.univ f)
    (x y : Vec K) (hx : ‖proj f (x - z)‖ ≤ 1) (hy : ‖proj f (y - z)‖ ≤ 1) :
    breg f x y ≤ L * ‖proj f (y - x)‖ ^ 2 := by
  have h1 := breg_nonneg hf hc y x
  have h2 : breg f x y ≤ ⟪∇ f y - ∇ f x, y - x⟫ := by
    unfold breg at *
    rw [inner_sub_left]
    have : ⟪∇ f y, x - y⟫ = - ⟪∇ f y, y - x⟫ := by rw [← inner_neg_right]; congr 1; abel
    linarith
  refine h2.trans ?_
  rw [inner_grad_sub]
  refine (real_inner_le_norm _ _).trans ?_
  have := (hB y x hy hx).1
  nlinarith [norm_nonneg (proj f (y - x))]

lemma le_breg {f : Vec K → ℝ} {z : Vec K} {c L : ℝ} (hB : Bounds f z c L)
    (hf : Differentiable ℝ f)
    (x y : Vec K) (hx : ‖proj f (x - z)‖ ≤ 1) (hy : ‖proj f (y - z)‖ ≤ 1) :
    c / 2 * ‖proj f (y - x)‖ ^ 2 ≤ breg f x y := by
  set w := y - x with hw
  set d := ‖proj f w‖ ^ 2 with hd
  let φ : ℝ → ℝ := fun t => f (x + t • w) - t * ⟪∇ f x, w⟫ - c / 2 * d * t ^ 2
  have hφ : ∀ t, HasDerivAt φ (⟪∇ f (x + t • w) - ∇ f x, w⟫ - c * d * t) t := by
    intro t
    have h1 := ((line_deriv hf x w t).sub ((hasDerivAt_id t).mul_const ⟪∇ f x, w⟫)).sub
      (((hasDerivAt_pow 2 t)).const_mul (c / 2 * d))
    refine h1.congr_deriv ?_
    rw [inner_sub_left]; push_cast; ring
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hφ t).deriv]
    have hin : ‖proj f (x + t • w - z)‖ ≤ 1 := by
      have : proj f (x + t • w - z) = (1 - t) • proj f (x - z) + t • proj f (y - z) := by
        rw [← map_smul, ← map_smul, ← map_add]; congr 1; rw [hw]; module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1,
        abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
      nlinarith [ht.1, ht.2]
    have h := (hB _ x hin hx).2
    rw [add_sub_cancel_left, map_smul, norm_smul, mul_pow, inner_smul_right, Real.norm_eq_abs,
      sq_abs, ← hd] at h
    have h3 : t * (c * d * t) ≤ t * ⟪∇ f (x + t • w) - ∇ f x, w⟫ := by linarith
    linarith [le_of_mul_le_mul_left h3 ht.1]
  have h := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul] at h
  have hy' : x + w = y := by rw [hw]; abel
  rw [hy'] at h
  unfold breg; linarith

/-- Outside the neighbourhood the gap is at least `c/2`. -/
lemma near_of_breg_lt {f : Vec K → ℝ} {z : Vec K} {c L : ℝ} (hB : Bounds f z c L)
    (hf : Differentiable ℝ f) (hc : ConvexOn ℝ Set.univ f)
    (y : Vec K) (h : breg f z y < c / 2) : ‖proj f (y - z)‖ ≤ 1 := by
  by_contra hcon
  push Not at hcon
  set n := ‖proj f (y - z)‖ with hn
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < n⁻¹ := by positivity
  have hl1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcon.le
  have hpx : ‖proj f (z + n⁻¹ • (y - z) - z)‖ = 1 := by
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hl0, ← hn,
      inv_mul_cancel₀ hn0.ne']
  have h1 := le_breg hB hf z (z + n⁻¹ • (y - z)) (by simp) hpx.le
  rw [hpx] at h1
  have h2 : f (z + n⁻¹ • (y - z)) ≤ (1 - n⁻¹) * f z + n⁻¹ * f y := by
    have := hc.2 (Set.mem_univ z) (Set.mem_univ y) (by linarith : 0 ≤ 1 - n⁻¹) hl0.le (by ring)
    simp only [smul_eq_mul] at this
    refine le_of_eq_of_le ?_ this
    congr 1; module
  have h3 : breg f z (z + n⁻¹ • (y - z)) ≤ n⁻¹ * breg f z y := by
    unfold breg
    rw [add_sub_cancel_left, inner_smul_right]
    nlinarith
  have h4 := breg_nonneg hf hc z y
  nlinarith

/-- A market with a cost-function market maker (`C`) and `N` traders with exponential utility:
risk aversions `a`, natural parameters `θ` of their beliefs, log partition function `T`. -/
structure Market (N K : ℕ) where
  C : Vec K → ℝ
  T : Vec K → ℝ
  a : Fin N → ℝ
  θ : Fin N → Vec K

/-- The potential of the paper: `F(r) = ∑ T(θ_i - a_i r_i)/a_i + b C(∑ r_i / b)`. -/
def potential (M : Market N K) (b : ℝ) (r : Fin N → Vec K) : ℝ :=
  ∑ i, (M.a i)⁻¹ * M.T (M.θ i - M.a i • r i) + b * M.C (b⁻¹ • ∑ i, r i)

/-- Trader `i` buys the amount `δ` of security `k`. -/
def trade (r : Fin N → Vec K) (i : Fin N) (k : Fin K) (δ : ℝ) : Fin N → Vec K :=
  Function.update r i (r i + δ • unit k)

/-- The single-security dynamics: when trader `i` and security `k` are drawn, the trader buys an
amount of `k` that is best for them, that is, one that makes the potential least. -/
def IsSSD (M : Market N K) (b : ℝ)
    (Ψ : Fin N × Fin K → (Fin N → Vec K) → (Fin N → Vec K)) : Prop :=
  ∀ e r, ∃ δ, Ψ e r = trade r e.1 e.2 δ ∧
    ∀ δ', potential M b (trade r e.1 e.2 δ) ≤ potential M b (trade r e.1 e.2 δ')

lemma sum_update_add (r : Fin N → Vec K) (i : Fin N) (v : Vec K) :
    ∑ j, Function.update r i (r i + v) j = ∑ j, r j + v := by
  rw [Finset.sum_update_of_mem (mem_univ i), ← Finset.add_sum_erase univ r (mem_univ i)]
  simp [Finset.sdiff_singleton_eq_erase]; abel

/-- The potential written around any points `Y i`, `U` with one common gradient `m`. -/
lemma potential_eq (M : Market N K) (b : ℝ) (hb : 0 < b) (ha : ∀ i, 0 < M.a i)
    (Y : Fin N → Vec K) (U m : Vec K) (hY : ∀ i, ∇ M.T (Y i) = m) (hU : ∇ M.C U = m) :
    ∃ κ0, ∀ r, potential M b r = κ0 + (∑ i, (M.a i)⁻¹ * breg M.T (Y i) (M.θ i - M.a i • r i) +
      b * breg M.C U (b⁻¹ • ∑ i, r i)) := by
  refine ⟨∑ i, (M.a i)⁻¹ * (M.T (Y i) + ⟪m, M.θ i - Y i⟫) + b * (M.C U - ⟪m, U⟫), fun r => ?_⟩
  have h1 : ∀ i, (M.a i)⁻¹ * breg M.T (Y i) (M.θ i - M.a i • r i) =
      (M.a i)⁻¹ * M.T (M.θ i - M.a i • r i) - (M.a i)⁻¹ * (M.T (Y i) + ⟪m, M.θ i - Y i⟫)
        + ⟪m, r i⟫ := fun i => by
    unfold breg
    have := (ha i).ne'
    rw [hY]
    simp only [inner_sub_right, inner_smul_right]
    field_simp; ring
  have h2 : b * breg M.C U (b⁻¹ • ∑ i, r i) = b * M.C (b⁻¹ • ∑ i, r i)
      - b * (M.C U - ⟪m, U⟫) - ⟪m, ∑ i, r i⟫ := by
    unfold breg
    rw [hU, inner_sub_right, inner_smul_right]
    field_simp; ring
  rw [h2, sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_sub_distrib, inner_sum]
  unfold potential; ring

/-- The derivative of the potential when trader `i` moves in direction `v`. -/
lemma potential_deriv (M : Market N K) (b : ℝ) (hb : 0 < b) (ha : ∀ i, 0 < M.a i)
    (hT : Differentiable ℝ M.T) (hC : Differentiable ℝ M.C)
    (r : Fin N → Vec K) (i : Fin N) (v : Vec K) :
    HasDerivAt (fun t : ℝ => potential M b (Function.update r i (r i + t • v)))
      (⟪∇ M.C (b⁻¹ • ∑ j, r j), v⟫ - ⟪∇ M.T (M.θ i - M.a i • r i), v⟫) 0 := by
  have h1 : (fun t : ℝ => potential M b (Function.update r i (r i + t • v))) = fun t : ℝ =>
      (∑ j ∈ univ.erase i, (M.a j)⁻¹ * M.T (M.θ j - M.a j • r j)) +
      (M.a i)⁻¹ * M.T ((M.θ i - M.a i • r i) + t • (-(M.a i • v))) +
      b * M.C (b⁻¹ • ∑ j, r j + t • (b⁻¹ • v)) := by
    funext t
    unfold potential
    rw [sum_update_add, ← Finset.add_sum_erase univ _ (mem_univ i)]
    have h2 : ∑ j ∈ univ.erase i, (M.a j)⁻¹ *
        M.T (M.θ j - M.a j • Function.update r i (r i + t • v) j) =
        ∑ j ∈ univ.erase i, (M.a j)⁻¹ * M.T (M.θ j - M.a j • r j) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [h2, Function.update_self]
    have h3 : M.θ i - M.a i • (r i + t • v) = (M.θ i - M.a i • r i) + t • (-(M.a i • v)) := by
      module
    have h4 : b⁻¹ • (∑ j, r j + t • v) = b⁻¹ • ∑ j, r j + t • (b⁻¹ • v) := by module
    rw [h3, h4]; ring
  rw [h1]
  have h5 := (((line_deriv hT (M.θ i - M.a i • r i) (-(M.a i • v)) 0).const_mul (M.a i)⁻¹).const_add
    (∑ j ∈ univ.erase i, (M.a j)⁻¹ * M.T (M.θ j - M.a j • r j))).add
    ((line_deriv hC (b⁻¹ • ∑ j, r j) (b⁻¹ • v) 0).const_mul b)
  refine h5.congr_deriv ?_
  have := (ha i).ne'
  simp only [zero_smul, add_zero, inner_neg_right, inner_smul_right]
  field_simp; ring

/-- At a best trade the price and the trader's own valuation of the security agree. -/
lemma first_order (M : Market N K) (b : ℝ) (hb : 0 < b) (ha : ∀ i, 0 < M.a i)
    (hT : Differentiable ℝ M.T) (hC : Differentiable ℝ M.C)
    (r : Fin N → Vec K) (i : Fin N) (v : Vec K)
    (hmin : ∀ t : ℝ, potential M b r ≤ potential M b (Function.update r i (r i + t • v))) :
    ⟪∇ M.C (b⁻¹ • ∑ j, r j), v⟫ = ⟪∇ M.T (M.θ i - M.a i • r i), v⟫ := by
  have h := potential_deriv M b hb ha hT hC r i v
  have h0 : IsLocalMin (fun t : ℝ => potential M b (Function.update r i (r i + t • v))) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using hmin t
  linarith [h0.hasDerivAt_eq_zero h]

section Process
variable {E X : Type*} [Fintype E]

/-- The state after `t` rounds, when round `j` brings the event `ω j`. -/
def state (Ψ : E → X → X) (r : X) (ω : ℕ → E) : ℕ → X
  | 0 => r
  | t + 1 => Ψ (ω t) (state Ψ r ω t)

/-- `r'` can be reached from `r` by finitely many rounds. -/
def Reachable (Ψ : E → X → X) : X → X → Prop :=
  Relation.ReflTransGen fun r r' => ∃ e, r' = Ψ e r

/-- The mean of `F` after `s` further rounds, given that the state is now `r`;
in each round every event of `E` is equally likely. -/
def meanAfter (Ψ : E → X → X) (F : X → ℝ) : ℕ → X → ℝ
  | 0, r => F r
  | s + 1, r => (Fintype.card E : ℝ)⁻¹ * ∑ e, meanAfter Ψ F s (Ψ e r)

variable [MeasurableSpace E]

/-- The law of the whole sequence of rounds: independent, each uniform on `E`. -/
def law (E : Type*) [Fintype E] [MeasurableSpace E] : Measure (ℕ → E) :=
  Measure.infinitePi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set E)

/-- Definition 6.1 of the paper: `γ` is an upper bound on the local convergence rate if, with
probability 1, a round `t0` is reached such that for some `c > 0` and all `t ≥ t0` the mean of
`F` at `t`, given the state at `t0`, exceeds the minimum by at most `c γ^(t - t0)`. -/
def IsUpperRate (Ψ : E → X → X) (F : X → ℝ) (Fmin : ℝ) (r0 : X) (γ : ℝ) : Prop :=
  ∀ᵐ ω ∂(law E), ∃ t0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ t, t0 ≤ t →
    meanAfter Ψ F (t - t0) (state Ψ r0 ω t0) - Fmin ≤ c * γ ^ (t - t0)

omit [MeasurableSpace E] [Fintype E] in
lemma state_reachable (Ψ : E → X → X) (r : X) (ω : ℕ → E) (t : ℕ) :
    Reachable Ψ r (state Ψ r ω t) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih => exact ih.tail ⟨ω t, rfl⟩

variable [Nonempty E]

omit [MeasurableSpace E] in
lemma meanAfter_ge (Ψ : E → X → X) (F : X → ℝ) (m : ℝ) (hm : ∀ r, m ≤ F r) (s : ℕ) :
    ∀ r, m ≤ meanAfter Ψ F s r := by
  have hn : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  induction s with
  | zero => exact hm
  | succ s ih =>
    intro r
    have : ∑ _e : E, m ≤ ∑ e, meanAfter Ψ F s (Ψ e r) := sum_le_sum fun e _ => ih _
    simp only [meanAfter]
    rw [← div_eq_inv_mul, le_div_iff₀ hn]
    simpa [mul_comm] using this

omit [MeasurableSpace E] in
/-- If the mean after `s` rounds is below a level, some path of `s` rounds ends below it, and it
carries at least the share `(card E)^(-s)` of all later means. -/
lemma exists_path (Ψ : E → X → X) (F : X → ℝ) (m lev : ℝ) (hm : ∀ r, m ≤ F r) (s : ℕ) :
    ∀ r, meanAfter Ψ F s r < lev → ∃ r', Reachable Ψ r r' ∧ F r' < lev ∧
      ∀ u, ((Fintype.card E : ℝ)⁻¹) ^ s * (meanAfter Ψ F u r' - m) ≤
        meanAfter Ψ F (s + u) r - m := by
  have hn : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  induction s with
  | zero =>
    intro r h
    exact ⟨r, Relation.ReflTransGen.refl, h, fun u => by simp⟩
  | succ s ih =>
    intro r h
    have h1 : ∃ e, meanAfter Ψ F s (Ψ e r) < lev := by
      by_contra hcon
      push Not at hcon
      have : ∑ _e : E, lev ≤ ∑ e, meanAfter Ψ F s (Ψ e r) := sum_le_sum fun e _ => hcon e
      simp only [meanAfter] at h
      rw [← div_eq_inv_mul, div_lt_iff₀ hn] at h
      simp [mul_comm] at this
      linarith
    obtain ⟨e, he⟩ := h1
    obtain ⟨r', hr, hF, hu⟩ := ih _ he
    refine ⟨r', (Relation.ReflTransGen.single ⟨e, rfl⟩).trans hr, hF, fun u => ?_⟩
    have h2 : meanAfter Ψ F (s + 1 + u) r - m =
        (Fintype.card E : ℝ)⁻¹ * ∑ e, (meanAfter Ψ F (s + u) (Ψ e r) - m) := by
      rw [show s + 1 + u = (s + u) + 1 by ring]
      simp only [meanAfter, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    have h3 : meanAfter Ψ F (s + u) (Ψ e r) - m ≤ ∑ e, (meanAfter Ψ F (s + u) (Ψ e r) - m) :=
      single_le_sum (f := fun e => meanAfter Ψ F (s + u) (Ψ e r) - m)
        (fun e _ => sub_nonneg.2 (meanAfter_ge Ψ F m hm _ _)) (mem_univ e)
    rw [h2, pow_succ', mul_assoc]
    gcongr
    exact (hu u).trans h3

omit [MeasurableSpace E] in
/-- Below the level the mean error falls no faster than `ρ` a round. -/
lemma mean_lower (Ψ : E → X → X) (F q : X → ℝ) (m lev cb ρ : ℝ) (hcb : 0 < cb) (hρ : 0 ≤ ρ)
    (hdown : ∀ e r, F (Ψ e r) ≤ F r)
    (hq : ∀ r, F r < lev → cb * q r ≤ F r - m)
    (hstep : ∀ r, F r < lev → ρ * q r ≤ (Fintype.card E : ℝ)⁻¹ * ∑ e, q (Ψ e r)) (u : ℕ) :
    ∀ r, F r < lev → cb * ρ ^ u * q r ≤ meanAfter Ψ F u r - m := by
  have hn : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  induction u with
  | zero => intro r h; simpa [meanAfter] using hq r h
  | succ u ih =>
    intro r h
    have h2 : meanAfter Ψ F (u + 1) r - m =
        (Fintype.card E : ℝ)⁻¹ * ∑ e, (meanAfter Ψ F u (Ψ e r) - m) := by
      simp only [meanAfter, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    rw [h2]
    calc cb * ρ ^ (u + 1) * q r = cb * ρ ^ u * (ρ * q r) := by ring
      _ ≤ cb * ρ ^ u * ((Fintype.card E : ℝ)⁻¹ * ∑ e, q (Ψ e r)) := by
          exact mul_le_mul_of_nonneg_left (hstep r h) (by positivity)
      _ = (Fintype.card E : ℝ)⁻¹ * ∑ e, cb * ρ ^ u * q (Ψ e r) := by rw [← mul_sum]; ring
      _ ≤ _ := by gcongr with e _; exact ih _ ((hdown e r).trans_lt h)

/-- Section 4 of the proof, for any process of this kind. -/
theorem rate_ge (Ψ : E → X → X) (F q : X → ℝ) (m lev cb ρ γ : ℝ) (r0 : X)
    (hm : ∀ r, m ≤ F r) (hlev : m < lev) (hcb : 0 < cb) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hdown : ∀ e r, F (Ψ e r) ≤ F r)
    (hq : ∀ r, F r < lev → cb * q r ≤ F r - m)
    (hq0 : ∀ r, F r < lev → F r ≠ m → 0 < q r)
    (hstep : ∀ r, F r < lev → ρ * q r ≤ (Fintype.card E : ℝ)⁻¹ * ∑ e, q (Ψ e r))
    (hnd : ∀ r, Reachable Ψ r0 r → F r ≠ m)
    (hγ : IsUpperRate Ψ F m r0 γ) : ρ ≤ γ := by
  have hn : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have : IsProbabilityMeasure (law E) := by unfold law; infer_instance
  obtain ⟨ω, t0, c, hc, h⟩ := hγ.exists
  set r1 := state Ψ r0 ω t0
  have h' : ∀ s, meanAfter Ψ F s r1 - m ≤ c * γ ^ s := fun s => by
    simpa using h (t0 + s) (by omega)
  by_contra hlt
  push Not at hlt
  have hγ0 : 0 ≤ γ := by
    by_contra hneg
    push Not at hneg
    have h1 := h' 1
    have h2 := meanAfter_ge Ψ F m hm 1 r1
    have : c * γ < 0 := mul_neg_of_pos_of_neg hc hneg
    rw [pow_one] at h1; linarith
  obtain ⟨s, hs⟩ : ∃ s, meanAfter Ψ F s r1 < lev := by
    have ht : Filter.Tendsto (fun s : ℕ => c * γ ^ s) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 (hlt.trans hρ1)).const_mul c
    obtain ⟨s, hs⟩ := (ht.eventually (gt_mem_nhds (sub_pos.2 hlev))).exists
    exact ⟨s, by linarith [h' s]⟩
  obtain ⟨r', hr, hF, hu⟩ := exists_path Ψ F m lev hm s r1 hs
  have hne := hnd r' ((state_reachable Ψ r0 ω t0).trans hr)
  have hqp := hq0 r' hF hne
  set d := ((Fintype.card E : ℝ)⁻¹) ^ s * (cb * q r') with hd
  have hdpos : 0 < d := by positivity
  have hall : ∀ u : ℕ, d ≤ c * γ ^ s * (γ / ρ) ^ u := fun u => by
    have h1 := mean_lower Ψ F q m lev cb ρ hcb hρ.le hdown hq hstep u r' hF
    have h2 : ((Fintype.card E : ℝ)⁻¹) ^ s * (cb * ρ ^ u * q r') ≤ c * γ ^ (s + u) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ((hu u).trans (h' _))
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc d * ρ ^ u = ((Fintype.card E : ℝ)⁻¹) ^ s * (cb * ρ ^ u * q r') := by rw [hd]; ring
      _ ≤ _ := h2
      _ = _ := by rw [pow_add]; ring
  have ht : Filter.Tendsto (fun u : ℕ => c * γ ^ s * (γ / ρ) ^ u) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hρ).2 hlt)).const_mul (c * γ ^ s)
  obtain ⟨u, hu'⟩ := (ht.eventually (gt_mem_nhds hdpos)).exists
  exact absurd (hall u) (not_le.2 hu')

end Process
/-! ## The market satisfies the conditions -/

lemma Bounds.mono {f : Vec K → ℝ} {z : Vec K} {c L c' L' : ℝ} (h : Bounds f z c L)
    (hc : c' ≤ c) (hL : L ≤ L') : Bounds f z c' L' := fun x y hx hy => by
  obtain ⟨h1, h2⟩ := h x y hx hy
  exact ⟨h1.trans (by gcongr), le_trans (by gcongr) h2⟩

lemma proj_proj {f g : Vec K → ℝ} (h : gradSpace f ≤ gradSpace g) (v : Vec K) :
    proj f (proj g v) = proj f v := by
  have := Submodule.starProjection_comp_starProjection_of_le h
  exact congrArg (fun A => A v) this

/-- What is assumed of the market. -/
structure Market.Regular (M : Market N K) : Prop where
  /-- at least two traders -/
  two : 2 ≤ N
  /-- at least one security -/
  one : 0 < K
  averse : ∀ i, 0 < M.a i
  convC : ConvexPlus M.C
  convT : ConvexPlus M.T
  /-- the market maker prices every bundle whose payoff the traders are unsure of -/
  space : gradSpace M.T ≤ gradSpace M.C
  /-- no security has a payoff that is certain -/
  unsure : ∀ k, proj M.T (unit k) ≠ 0
  /-- the market-clearing price is a price that the market maker can quote -/
  price : ∃ s, ∇ M.C s = ∇ M.T ((∑ i, (M.a i)⁻¹)⁻¹ • ∑ i, (M.a i)⁻¹ • M.θ i)

/-- The quantity `q` of Section 2 around the minimiser `rs`. -/
def lyap (M : Market N K) (ε : ℝ) (rs r : Fin N → Vec K) : ℝ :=
  spread (fun i => proj M.T (r i - rs i)) + ε * ‖proj M.C (∑ i, (r i - rs i))‖ ^ 2

lemma norm_sum_proj_le (M : Market N K) (hs : gradSpace M.T ≤ gradSpace M.C)
    (x : Fin N → Vec K) : ‖∑ i, proj M.T (x i)‖ ≤ ‖proj M.C (∑ i, x i)‖ := by
  rw [← map_sum, ← proj_proj hs]; exact norm_proj_le _ _

/-- For all small `b` at once: a level above the minimum below which everything stays in the
neighbourhoods where the bounds hold. -/
lemma exists_level (M : Market N K) (h : M.Regular) {τ s : Vec K} {c L : ℝ}
    (hτ : τ = (∑ i, (M.a i)⁻¹)⁻¹ • ∑ i, (M.a i)⁻¹ • M.θ i) (hs : ∇ M.C s = ∇ M.T τ)
    (hBT : Bounds M.T τ c L) (hBC : Bounds M.C s c L) (hc : 0 < c) (hL : 0 < L) :
    ∃ b0 : ℝ, 0 < b0 ∧ ∀ b, 0 < b → b < b0 → ∃ lev, (∃ r, potential M b r < lev) ∧
      ∀ r, potential M b r < lev → (∀ i, ‖proj M.T (M.θ i - M.a i • r i - τ)‖ ≤ 1) ∧
        ‖proj M.C (b⁻¹ • ∑ i, r i - s)‖ ≤ 1 := by
  have hdT : Differentiable ℝ M.T := h.convT.smooth.differentiable (by norm_num)
  have hdC : Differentiable ℝ M.C := h.convC.smooth.differentiable (by norm_num)
  have hN : 0 < N := by have := h.two; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set α := ∑ i, M.a i with hα
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hα0 : 0 < α := sum_pos (fun i _ => h.averse i) univ_nonempty
  have haα : ∀ i, M.a i ≤ α := fun i =>
    single_le_sum (fun j _ => (h.averse j).le) (mem_univ i)
  set D := 2 * L * α * ‖s‖ ^ 2 + c * α + α * ‖s‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min 1 (c / D) ⊓ (1 / D), by positivity, fun b hb hb0 => ?_⟩
  have hb1 : b * D < c := by
    have : b < c / D := lt_of_lt_of_le hb0 (inf_le_left.trans (min_le_right _ _))
    rwa [lt_div_iff₀ hD0] at this
  have hb2 : b * D < 1 := by
    have : b < 1 / D := lt_of_lt_of_le hb0 inf_le_right
    rwa [lt_div_iff₀ hD0] at this
  obtain ⟨κ0, hκ⟩ := potential_eq M b hb h.averse (fun _ => τ) s (∇ M.T τ) (fun _ => rfl) hs
  have hTn : ∀ i r, 0 ≤ (M.a i)⁻¹ * breg M.T τ (M.θ i - M.a i • r) := fun i r =>
    mul_nonneg (inv_nonneg.2 (h.averse i).le) (breg_nonneg hdT h.convT.convex _ _)
  refine ⟨κ0 + b * (c / 2), ?_, fun r hr => ?_⟩
  · refine ⟨fun i => (M.a i)⁻¹ • (M.θ i - τ) + (b / N) • s, ?_⟩
    rw [hκ]
    have hsum : b⁻¹ • ∑ i, ((M.a i)⁻¹ • (M.θ i - τ) + (b / N) • s) = s := by
      have hA : 0 < ∑ i, (M.a i)⁻¹ := sum_pos (fun i _ => inv_pos.2 (h.averse i)) univ_nonempty
      have h1 : ∑ i, (M.a i)⁻¹ • (M.θ i - τ) = 0 := by
        simp only [smul_sub, sum_sub_distrib]
        rw [← sum_smul, hτ, smul_smul, mul_inv_cancel₀ hA.ne', one_smul, sub_self]
      rw [sum_add_distrib, h1, zero_add, sum_const, card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      have : b⁻¹ * (N : ℝ) * (b / N) = 1 := by field_simp
      rw [this, one_smul]
    rw [hsum]
    have h0 : breg M.C s s = 0 := by unfold breg; simp
    rw [h0, mul_zero, add_zero]
    have h2 : ∀ i, (M.a i)⁻¹ * breg M.T τ
        (M.θ i - M.a i • ((M.a i)⁻¹ • (M.θ i - τ) + (b / N) • s)) ≤
          M.a i * (L * (b ^ 2 * ‖s‖ ^ 2)) := fun i => by
      have hai := h.averse i
      have h3 : M.θ i - M.a i • ((M.a i)⁻¹ • (M.θ i - τ) + (b / N) • s) =
          τ - (M.a i * (b / N)) • s := by
        rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hai.ne']; module
      have h4 : ‖proj M.T (τ - (M.a i * (b / N)) • s - τ)‖ ≤ M.a i * b * ‖s‖ := by
        rw [sub_sub_cancel_left, map_neg, norm_neg, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have h5 : b / N ≤ b := div_le_self hb.le hNr
        have := norm_proj_le M.T s
        gcongr
      have h5 : M.a i * b * ‖s‖ ≤ 1 := by
        have h6 : M.a i * b * ‖s‖ ≤ α * b * ‖s‖ := by gcongr; exact haα i
        have h7 : b * (α * ‖s‖) ≤ b * D := by
          gcongr; rw [hD]
          have : 0 ≤ 2 * L * α * ‖s‖ ^ 2 + c * α := by positivity
          linarith
        linarith
      rw [h3]
      have h6 := breg_le hBT hdT h.convT.convex τ _ (by simp) (h4.trans h5)
      calc _ ≤ (M.a i)⁻¹ * (L * (M.a i * b * ‖s‖) ^ 2) := by
            gcongr; exact h6.trans (by gcongr)
        _ = _ := by field_simp
    have h3 : ∑ i, (M.a i)⁻¹ * breg M.T τ
        (M.θ i - M.a i • ((M.a i)⁻¹ • (M.θ i - τ) + (b / N) • s)) ≤
          α * (L * (b ^ 2 * ‖s‖ ^ 2)) := by
      rw [hα, sum_mul]; exact sum_le_sum fun i _ => h2 i
    have h4 : b * (2 * L * α * ‖s‖ ^ 2) < c := by
      refine lt_of_le_of_lt ?_ hb1
      gcongr; rw [hD]
      have : 0 ≤ c * α + α * ‖s‖ := by positivity
      linarith
    have h5 : α * (L * (b ^ 2 * ‖s‖ ^ 2)) < b * (c / 2) := by nlinarith
    linarith
  · rw [hκ] at hr
    have hC0 := breg_nonneg hdC h.convC.convex s (b⁻¹ • ∑ i, r i)
    have hsT : 0 ≤ ∑ i, (M.a i)⁻¹ * breg M.T τ (M.θ i - M.a i • r i) :=
      sum_nonneg fun i _ => hTn i _
    constructor
    · intro i
      refine near_of_breg_lt hBT hdT h.convT.convex _ ?_
      have h1 : (M.a i)⁻¹ * breg M.T τ (M.θ i - M.a i • r i) ≤ _ :=
        single_le_sum (f := fun i => (M.a i)⁻¹ * breg M.T τ (M.θ i - M.a i • r i))
          (fun j _ => hTn j _) (mem_univ i)
      have h2 : (M.a i)⁻¹ * breg M.T τ (M.θ i - M.a i • r i) < b * (c / 2) := by
        have : 0 ≤ b * breg M.C s (b⁻¹ • ∑ i, r i) := by positivity
        linarith
      rw [inv_mul_lt_iff₀ (h.averse i)] at h2
      have h3 : M.a i * (b * (c / 2)) ≤ α * (b * (c / 2)) := by gcongr; exact haα i
      have h4 : b * α ≤ 1 := by
        -- b * D < c and b * D < 1 give b * α ≤ 1 through c * α or directly
        by_contra hcon
        push Not at hcon
        have h5 : c * 1 < c * (b * α) := by gcongr
        have h6 : b * (c * α) ≤ b * D := by
          gcongr; rw [hD]
          have : 0 ≤ 2 * L * α * ‖s‖ ^ 2 + α * ‖s‖ := by positivity
          linarith
        linarith
      nlinarith
    · refine near_of_breg_lt hBC hdC h.convC.convex _ ?_
      have : b * breg M.C s (b⁻¹ • ∑ i, r i) < b * (c / 2) := by linarith
      exact lt_of_mul_lt_mul_left this hb.le

lemma trade_sum (r : Fin N → Vec K) (i : Fin N) (k : Fin K) (δ : ℝ) :
    ∑ j, trade r i k δ j = ∑ j, r j + δ • unit k := sum_update_add r i _

/-- The proposition of Section 2, together with the comparison of `q` with the potential. -/
theorem market_core (M : Market N K) (h : M.Regular) :
    ∃ b0 κ : ℝ, 0 < b0 ∧ 0 < κ ∧ ∀ b, 0 < b → b < b0 → ∀ rs, (∀ r, potential M b rs ≤ potential M b r) →
      ∃ (lev cb : ℝ) (q : (Fin N → Vec K) → ℝ), potential M b rs < lev ∧ 0 < cb ∧
        (∀ r, potential M b r < lev → cb * q r ≤ potential M b r - potential M b rs) ∧
        (∀ r, potential M b r < lev → potential M b r ≠ potential M b rs → 0 < q r) ∧
        ∀ Ψ, IsSSD M b Ψ → ∀ r, potential M b r < lev →
          (1 - κ * b) * q r ≤ (Fintype.card (Fin N × Fin K) : ℝ)⁻¹ * ∑ e, q (Ψ e r) := by
  have hdT : Differentiable ℝ M.T := h.convT.smooth.differentiable (by norm_num)
  have hdC : Differentiable ℝ M.C := h.convC.smooth.differentiable (by norm_num)
  have hN : 0 < N := by have := h.two; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hKr : (0 : ℝ) < K := by exact_mod_cast h.one
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, h.one⟩⟩
  obtain ⟨s, hs⟩ := h.price
  set τ := (∑ i, (M.a i)⁻¹)⁻¹ • ∑ i, (M.a i)⁻¹ • M.θ i with hτ
  obtain ⟨c1, L1, hc1, hL1, hB1⟩ := local_bounds h.convT τ
  obtain ⟨c2, L2, hc2, hL2, hB2⟩ := local_bounds h.convC s
  set c := min c1 c2
  set L := max L1 L2
  have hc : 0 < c := lt_min hc1 hc2
  have hL : 0 < L := lt_max_of_lt_left hL1
  have hBT : Bounds M.T τ c L := Bounds.mono hB1 (min_le_left _ _) (le_max_left _ _)
  have hBC : Bounds M.C s c L := Bounds.mono hB2 (min_le_right _ _) (le_max_right _ _)
  obtain ⟨b1, hb1, hlevel⟩ := exists_level M h hτ hs hBT hBC hc hL
  -- the least visible part of a security
  obtain ⟨k0, -, hk0⟩ := exists_min_image univ (fun k => ‖proj M.T (unit k)‖ ^ 2) univ_nonempty
  set g := ‖proj M.T (unit k0)‖ ^ 2 with hgdef
  have hg : 0 < g := by have := norm_pos_iff.2 (h.unsure k0); positivity
  have hgT : ∀ k, g ≤ ‖proj M.T (unit k)‖ ^ 2 := fun k => hk0 k (mem_univ k)
  have hgC : ∀ k, g ≤ ‖proj M.C (unit k)‖ ^ 2 := fun k => (hgT k).trans (by
    gcongr; rw [← proj_proj h.space]; exact norm_proj_le _ _)
  set α := ∑ i, M.a i with hα
  have hα0 : 0 < α := sum_pos (fun i _ => h.averse i) univ_nonempty
  have haα : ∀ i, M.a i ≤ α := fun i =>
    single_le_sum (fun j _ => (h.averse j).le) (mem_univ i)
  set C3 := 2 * L * (α + 1) / (c * g) with hC3
  set C4 := L * α * (1 + C3) with hC4
  have hC30 : 0 < C3 := by positivity
  have hC40 : 0 < C4 := by positivity
  set A := 2 * C4 / (c * g) + 2 * L ^ 2 / c ^ 2 + 2 * K * C4 ^ 2 / c ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set ε := g / (2 * A) / (N * K) with hε
  have hε0 : 0 < ε := by positivity
  set C9 := 4 * N * K * A + N * g / 2 with hC9
  have hC90 : 0 < C9 := by positivity
  refine ⟨min b1 (min 1 (c * g / (2 * L * α))), C9 * (1 + 2 / ε) / (N * K), by positivity,
    by positivity, fun b hb hb0 rs hrs => ?_⟩
  have hbb1 : b < b1 := hb0.trans_le (min_le_left _ _)
  have hble : b ≤ 1 := (hb0.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hb2 : b * (2 * L * α) ≤ c * g := by
    have : b < c * g / (2 * L * α) := hb0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at this; exact this.le
  obtain ⟨lev, ⟨r1, hr1⟩, hbox⟩ := hlevel b hb hbb1
  have hrsl : potential M b rs < lev := (hrs r1).trans_lt hr1
  -- one common price at the minimiser
  set us := b⁻¹ • ∑ i, rs i with hus
  set m := ∇ M.C us with hm
  have hmT : ∀ i, ∇ M.T (M.θ i - M.a i • rs i) = m := fun i => by
    refine ext_inner_right ℝ fun v => ?_
    exact (first_order M b hb h.averse hdT hdC rs i v fun t => hrs _).symm
  obtain ⟨hysB, husB⟩ := hbox rs hrsl
  obtain ⟨κ0, hκ⟩ := potential_eq M b hb h.averse (fun i => M.θ i - M.a i • rs i) us m hmT rfl
  have hexc : ∀ r, potential M b r - potential M b rs =
      ∑ i, (M.a i)⁻¹ * breg M.T (M.θ i - M.a i • rs i) (M.θ i - M.a i • r i) +
        b * breg M.C us (b⁻¹ • ∑ i, r i) := fun r => by
    rw [hκ r, hκ rs]
    have h0 : ∀ (f : Vec K → ℝ) z, breg f z z = 0 := fun f z => by unfold breg; simp
    simp [h0, ← hus]
  have hyd : ∀ (r : Fin N → Vec K) i, M.θ i - M.a i • r i - (M.θ i - M.a i • rs i) =
      -(M.a i • (r i - rs i)) := fun r i => by module
  have hud : ∀ r : Fin N → Vec K, b⁻¹ • ∑ i, r i - us = b⁻¹ • ∑ i, (r i - rs i) := fun r => by
    rw [hus, ← smul_sub, sum_sub_distrib]
  have hnT : ∀ (r : Fin N → Vec K) i,
      ‖proj M.T (M.θ i - M.a i • r i - (M.θ i - M.a i • rs i))‖ ^ 2 =
        M.a i ^ 2 * ‖proj M.T (r i - rs i)‖ ^ 2 := fun r i => by
    rw [hyd, map_neg, norm_neg, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hnC : ∀ r : Fin N → Vec K, ‖proj M.C (b⁻¹ • ∑ i, r i - us)‖ ^ 2 =
      b⁻¹ ^ 2 * ‖proj M.C (∑ i, (r i - rs i))‖ ^ 2 := fun r => by
    rw [hud, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- the least risk aversion
  obtain ⟨i0, -, hi0⟩ := exists_min_image univ M.a univ_nonempty
  set al := M.a i0
  have hal : 0 < al := h.averse i0
  refine ⟨lev, min (al * (c / 2)) (b⁻¹ * (c / 2) / ε), lyap M ε rs, hrsl, by positivity,
    fun r hr => ?_, fun r hr hne => ?_, fun Ψ hΨ r hr => ?_⟩
  · -- the potential dominates `q`
    obtain ⟨hyB, huB⟩ := hbox r hr
    rw [hexc]
    have h1 : ∀ i, al * (c / 2) * ‖proj M.T (r i - rs i)‖ ^ 2 ≤
        (M.a i)⁻¹ * breg M.T (M.θ i - M.a i • rs i) (M.θ i - M.a i • r i) := fun i => by
      have hai := h.averse i
      have h2 := le_breg hBT hdT _ _ (hysB i) (hyB i)
      rw [hnT] at h2
      calc _ ≤ M.a i * (c / 2) * ‖proj M.T (r i - rs i)‖ ^ 2 := by
            gcongr; exact hi0 i (mem_univ i)
        _ = (M.a i)⁻¹ * (c / 2 * (M.a i ^ 2 * ‖proj M.T (r i - rs i)‖ ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    have h2 : b⁻¹ * (c / 2) * ‖proj M.C (∑ i, (r i - rs i))‖ ^ 2 ≤
        b * breg M.C us (b⁻¹ • ∑ i, r i) := by
      have h3 := le_breg hBC hdC _ _ husB huB
      rw [hnC] at h3
      calc _ = b * (c / 2 * (b⁻¹ ^ 2 * ‖proj M.C (∑ i, (r i - rs i))‖ ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
    rw [← mul_sum] at h3
    have h4 := spread_le fun i => proj M.T (r i - rs i)
    have h5 : 0 ≤ ∑ i, ‖proj M.T (r i - rs i)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold lyap
    rw [mul_add]
    refine add_le_add ?_ ?_
    · calc _ ≤ min (al * (c / 2)) (b⁻¹ * (c / 2) / ε) * ∑ i, ‖proj M.T (r i - rs i)‖ ^ 2 := by gcongr
        _ ≤ al * (c / 2) * ∑ i, ‖proj M.T (r i - rs i)‖ ^ 2 := by gcongr; exact min_le_left _ _
        _ ≤ _ := h3
    · calc _ ≤ b⁻¹ * (c / 2) / ε * (ε * ‖proj M.C (∑ i, (r i - rs i))‖ ^ 2) := by
            gcongr; exact min_le_right _ _
        _ = b⁻¹ * (c / 2) * ‖proj M.C (∑ i, (r i - rs i))‖ ^ 2 := by field_simp
        _ ≤ _ := h2
  · -- `q` is positive away from the minimisers
    obtain ⟨hyB, huB⟩ := hbox r hr
    have hle := le_spread (fun i => proj M.T (r i - rs i)) (proj M.C (∑ i, (r i - rs i))) hN
      (norm_sum_proj_le M h.space _)
    have hsp : 0 ≤ spread fun i => proj M.T (r i - rs i) := by
      unfold spread
      rw [sub_nonneg, div_le_iff₀ hNr]
      calc ‖∑ i, proj M.T (r i - rs i)‖ ^ 2 ≤ (∑ i, ‖proj M.T (r i - rs i)‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ ≤ _ := by
            have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N)))
              (f := fun i => ‖proj M.T (r i - rs i)‖)
            simpa [mul_comm] using this
    by_contra hcon
    push Not at hcon
    unfold lyap at hcon
    have hS0 : ‖proj M.C (∑ i, (r i - rs i))‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      by_contra hp
      push Not at hp
      have := mul_pos hε0 hp
      linarith
    rw [hS0, add_zero] at hle
    rw [hS0, mul_zero, add_zero] at hcon
    have hz : ∀ i, ‖proj M.T (r i - rs i)‖ ^ 2 = 0 := fun i => by
      have := single_le_sum (f := fun i => ‖proj M.T (r i - rs i)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      exact le_antisymm (by linarith) (sq_nonneg _)
    have h1 : potential M b r - potential M b rs ≤ 0 := by
      rw [hexc]
      have h2 : ∀ i, (M.a i)⁻¹ * breg M.T (M.θ i - M.a i • rs i) (M.θ i - M.a i • r i) ≤ 0 :=
        fun i => by
          have := breg_le hBT hdT h.convT.convex _ _ (hysB i) (hyB i)
          rw [hnT, hz, mul_zero, mul_zero] at this
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (h.averse i).le) this
      have h3 := breg_le hBC hdC h.convC.convex _ _ husB huB
      rw [hnC, hS0, mul_zero, mul_zero] at h3
      have := sum_nonpos fun i (_ : i ∈ univ) => h2 i
      have := mul_nonpos_of_nonneg_of_nonpos hb.le h3
      linarith
    exact hne (le_antisymm (by linarith) (hrs r))
  · -- one round
    obtain ⟨hyB, huB⟩ := hbox r hr
    choose δ hδ hδmin using fun i k => hΨ (i, k) r
    simp only at hδ hδmin
    have hstay : ∀ i k, potential M b (trade r i k (δ i k)) < lev := fun i k => by
      have := hδmin i k 0
      have h0 : trade r i k 0 = r := by unfold trade; simp
      rw [h0] at this; exact this.trans_lt hr
    have hself : ∀ i k t, trade r i k t i = r i + t • unit k := fun i k t => by
      unfold trade; simp
    have hy' : ∀ i k t, M.θ i - M.a i • trade r i k t i =
        M.θ i - M.a i • r i - (M.a i * t) • unit k := fun i k t => by rw [hself]; module
    have hu' : ∀ i k t, b⁻¹ • ∑ j, trade r i k t j =
        b⁻¹ • ∑ j, r j + (b⁻¹ * t) • unit k := fun i k t => by rw [trade_sum]; module
    set z : Fin N → Vec K := fun i => proj M.T (r i - rs i) with hz
    set S := proj M.C (∑ i, (r i - rs i)) with hS
    have hW0 : 0 ≤ ∑ i, ‖z i‖ ^ 2 + ‖S‖ ^ 2 :=
      add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    set W := Real.sqrt (∑ i, ‖z i‖ ^ 2 + ‖S‖ ^ 2) with hW
    have hWsq : W ^ 2 = ∑ i, ‖z i‖ ^ 2 + ‖S‖ ^ 2 := Real.sq_sqrt hW0
    have hWn : 0 ≤ W := Real.sqrt_nonneg _
    have hSW : ‖S‖ ≤ W := by
      refine Real.le_sqrt_of_sq_le ?_
      have : 0 ≤ ∑ i, ‖z i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hzW : ∀ i, ‖z i‖ ≤ W := fun i => by
      refine Real.le_sqrt_of_sq_le ?_
      have := single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      have h2 := sq_nonneg ‖S‖
      linarith
    have hfoc : ∀ i k, ⟪∇ M.C (b⁻¹ • ∑ j, r j + (b⁻¹ * δ i k) • unit k), unit k⟫ =
        ⟪∇ M.T (M.θ i - M.a i • r i - (M.a i * δ i k) • unit k), unit k⟫ := fun i k => by
      rw [← hu' i, ← hy']
      refine first_order M b hb h.averse hdT hdC _ i _ fun t => ?_
      have h1 : Function.update (trade r i k (δ i k)) i (trade r i k (δ i k) i + t • unit k) =
          trade r i k (δ i k + t) := by
        rw [hself]; unfold trade; rw [Function.update_idem, add_smul, add_assoc]
      rw [h1]; exact hδmin i k _
    obtain ⟨-, hdiff, hbuy⟩ := step_bounds hBT hBC hc hL hg hgC hα0 hb hble hb2 hWn M.a h.averse
      haα (fun i => r i - rs i) (fun i => M.θ i - M.a i • r i) (fun i => M.θ i - M.a i • rs i)
      (b⁻¹ • ∑ j, r j) us m (∑ i, (r i - rs i)) (hyd r) (hud r) hmT rfl hysB huB husB hzW hSW δ
      (fun i k => by rw [← hy']; exact (hbox _ (hstay i k)).1 i)
      (fun i k => by rw [← hu' i]; exact (hbox _ (hstay i k)).2) hfoc
    have hA1 : 2 * C4 / (c * g) ≤ A := by
      rw [hA]
      have : 0 ≤ 2 * L ^ 2 / c ^ 2 + 2 * K * C4 ^ 2 / c ^ 2 := by positivity
      linarith
    have hA2 : 2 * L ^ 2 / c ^ 2 ≤ A := by
      rw [hA]
      have : 0 ≤ 2 * C4 / (c * g) + 2 * K * C4 ^ 2 / c ^ 2 := by positivity
      linarith
    have hA3 : 2 * K * C4 ^ 2 / c ^ 2 ≤ A := by
      rw [hA]
      have : 0 ≤ 2 * C4 / (c * g) + 2 * L ^ 2 / c ^ 2 := by positivity
      linarith
    have hmain := sum_step z S δ (fun k => proj M.T (unit k)) A b W g h.two hA0 hb hble hWn hg hWsq
      (norm_sum_proj_le M h.space _)
      (fun k => (norm_proj_le _ _).trans (norm_unit k).le) hgT
      (fun i j k => (hdiff i j k).trans (by gcongr))
      (fun i => (hbuy i).trans (by
        have h1 : 0 ≤ ∑ k, δ i k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        exact le_of_le_of_eq (add_le_add (mul_le_mul_of_nonneg_right hA2 h1)
          (mul_le_mul_of_nonneg_right hA3 (by positivity))) (mul_add _ _ _).symm))
    -- the new values of `q`
    have hnew : ∀ i k, spread (Function.update z i (z i + δ i k • proj M.T (unit k))) ≤
        lyap M ε rs (Ψ (i, k) r) := fun i k => by
      have h1 : (fun j => proj M.T (Ψ (i, k) r j - rs j)) =
          Function.update z i (z i + δ i k • proj M.T (unit k)) := by
        funext j
        rw [hδ]
        by_cases hj : j = i
        · subst hj
          rw [hself, Function.update_self, hz, ← map_smul, ← map_add]
          congr 1; abel
        · unfold trade; rw [Function.update_of_ne hj, Function.update_of_ne hj]
      unfold lyap
      rw [h1]
      have : 0 ≤ ε * ‖proj M.C (∑ j, (Ψ (i, k) r j - rs j))‖ ^ 2 := by positivity
      linarith
    have hsum : ∑ i, ∑ k, spread (Function.update z i (z i + δ i k • proj M.T (unit k))) ≤
        ∑ e, lyap M ε rs (Ψ e r) := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun i _ => sum_le_sum fun k _ => hnew i k
    have hq : lyap M ε rs r = spread z + ε * ‖S‖ ^ 2 := rfl
    have hW2 : W ^ 2 ≤ (1 + 2 / ε) * lyap M ε rs r := by
      have h1 := le_spread z S hN (norm_sum_proj_le M h.space _)
      have h0 : 0 ≤ spread z := by
        unfold spread
        rw [sub_nonneg, div_le_iff₀ hNr]
        calc ‖∑ i, z i‖ ^ 2 ≤ (∑ i, ‖z i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
          _ ≤ _ := by
            have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := fun i => ‖z i‖)
            simpa [mul_comm] using this
      have h2 : (1 + 2 / ε) * (spread z + ε * ‖S‖ ^ 2) =
          spread z + 2 * ‖S‖ ^ 2 + (2 / ε * spread z + ε * ‖S‖ ^ 2) := by field_simp; ring
      have h3 : 0 ≤ 2 / ε * spread z + ε * ‖S‖ ^ 2 := by positivity
      rw [hq, h2, hWsq]; linarith
    have hεc : g / (2 * A) = N * K * ε := by rw [hε]; field_simp
    have hNK : (Fintype.card (Fin N × Fin K) : ℝ) = N * K := by simp
    rw [hNK, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have h1 : C9 * b * W ^ 2 ≤ C9 * b * ((1 + 2 / ε) * lyap M ε rs r) := by gcongr
    calc (1 - C9 * (1 + 2 / ε) / (N * K) * b) * lyap M ε rs r * (N * K)
        = N * K * lyap M ε rs r - C9 * b * ((1 + 2 / ε) * lyap M ε rs r) := by field_simp
      _ ≤ N * K * lyap M ε rs r - C9 * b * W ^ 2 := by linarith
      _ = N * K * spread z + g / (2 * A) * ‖S‖ ^ 2 - (4 * N * K * A + N * g / 2) * b * W ^ 2 := by
          rw [hq, hεc, hC9]; ring
      _ ≤ _ := hmain.trans hsum

/-- **The conjecture for the single-security dynamics.** For every regular market there are
`κ > 0` and `b0 > 0` such that for every liquidity `0 < b < b0`, every start `r0` from which no
exact minimiser can be reached in finitely many rounds, and every upper bound `γ` on the local
convergence rate (Definition 6.1), `γ ≥ 1 - κ b`: no linear rate better than `1 - Θ(b)`. -/
theorem single_security_rate (M : Market N K) (h : M.Regular) :
    ∃ b0 κ : ℝ, 0 < b0 ∧ 0 < κ ∧ ∀ b, 0 < b → b < b0 →
      ∀ rs, (∀ r, potential M b rs ≤ potential M b r) →
      ∀ Ψ, IsSSD M b Ψ → ∀ r0,
        (∀ r, Reachable Ψ r0 r → potential M b r ≠ potential M b rs) →
        ∀ γ, IsUpperRate Ψ (potential M b) (potential M b rs) r0 γ → 1 - κ * b ≤ γ := by
  obtain ⟨b0, κ, hb0, hκ, hcore⟩ := market_core M h
  have : Nonempty (Fin N) := ⟨⟨0, by have := h.two; omega⟩⟩
  have : Nonempty (Fin K) := ⟨⟨0, h.one⟩⟩
  refine ⟨min b0 (1 / κ), κ, by positivity, hκ, fun b hb hbb rs hrs Ψ hΨ r0 hnd γ hγ => ?_⟩
  obtain ⟨lev, cb, q, hlev, hcb, hq, hq0, hstep⟩ := hcore b hb (hbb.trans_le (min_le_left _ _)) rs hrs
  have hκb : κ * b < 1 := by
    have : b < 1 / κ := hbb.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hκ] at this; linarith
  refine rate_ge Ψ (potential M b) q _ lev cb (1 - κ * b) γ r0 hrs hlev hcb (by linarith)
    (by nlinarith) (fun e r => ?_) hq hq0 (hstep Ψ hΨ) hnd hγ
  obtain ⟨δ, h1, h2⟩ := hΨ e r
  have h3 : trade r e.1 e.2 0 = r := by unfold trade; simp
  rw [h1]; simpa [h3] using h2 0

end SingleSecurity

#print axioms SingleSecurity.single_security_rate
