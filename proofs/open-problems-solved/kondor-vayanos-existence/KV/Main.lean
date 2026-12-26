import KV.ExistX5
import KV.Ends
import KV.ADecreasing
import KV.ExistW2
import KV.NotMono3

/-!
# Kondor and Vayanos (2019), long-lived hedgers: the theorems

* `mainStatement`, `fullStatement`: a solution of (26), (27) exists for all parameters, with the
  printed limits, the printed bounds, `q` monotone, and `A` strictly decreasing for `γ ≤ 1`.
* `exists_and_not_monotone`: at some parameters such a solution exists and no solution has `A`
  nonincreasing, so the monotonicity of `A` stated for short-lived hedgers does not carry over.
-/

open Filter Topology Set

noncomputable section

namespace KV
namespace Params
variable {p : Params} {X w : ℝ → ℝ}

section
variable (hX : p.IsX X) (hw : p.IsW X w)
include hw

lemma A_gt {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (h : ∀ y, -(w y / c) < deriv w y) :
    c / v < p.A (p.qOf w) v := by
  have h1 := h (inv w v)
  have h2 := hw.w'_neg (inv w v)
  rw [w_inv hw hv] at h1
  rw [A_eq hw hv, div_lt_iff₀ hv, neg_div, ← div_neg, one_div_mul_eq_div,
    lt_div_iff₀ (neg_pos.mpr h2)]
  have h3 := mul_lt_mul_of_pos_left h1 hc
  have h4 : c * -(v / c) = -v := by field_simp
  linarith

lemma A_lt {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (h : ∀ y, deriv w y < -(w y / c)) :
    p.A (p.qOf w) v < c / v := by
  have h1 := h (inv w v)
  have h2 := hw.w'_neg (inv w v)
  rw [w_inv hw hv] at h1
  rw [A_eq hw hv, lt_div_iff₀ hv, neg_div, ← div_neg, one_div_mul_eq_div,
    div_lt_iff₀ (neg_pos.mpr h2)]
  have h3 := mul_lt_mul_of_pos_left h1 hc
  have h4 : c * -(v / c) = -v := by field_simp
  linarith

omit hw in
lemma q_pos' {v : ℝ} (hv : 0 < v) : 0 < p.qOf w v := p.qOf_pos (inv w) hv

include hX

lemma q_cont : ContinuousOn (p.qOf w) (Ioi 0) := (qOf_smooth hw hX).continuousOn

theorem monotone' (h : p.WSol X w (deriv w)) : p.Monotone' (p.qOf w) where
  A_anti := A_strictAnti hX hw
  lt_one hγ := by
    have a1 : ∀ v, 0 < v → p.γ / v < p.A (p.qOf w) v := fun v hv =>
      A_gt hw p.γ_pos hv (h.gt_of_lt_one hX hγ)
    refine ⟨fun v hv => ⟨a1 v hv, A_lt hw one_pos hv fun y => by
      rw [div_one]; exact h.lt_neg_of_lt_one hX hγ y⟩, ?_⟩
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (q_cont hX hw) fun v hv => ?_
    rw [interior_Ioi] at hv
    have h2 := a1 v hv
    unfold A at h2
    exact neg_of_div_neg_left (by linarith) (q_pos' hv).le
  gt_one hγ := by
    have a1 : ∀ v, 0 < v → p.A (p.qOf w) v < p.γ / v := fun v hv =>
      A_lt hw p.γ_pos hv (h.lt_of_one_lt hX hγ)
    refine ⟨fun v hv => ⟨A_gt hw one_pos hv fun y => by
      rw [div_one]; exact h.neg_lt_of_one_lt hX hγ y, a1 v hv⟩, ?_⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (q_cont hX hw) fun v hv => ?_
    rw [interior_Ioi] at hv
    have h2 := a1 v hv
    unfold A at h2
    exact (div_pos_iff_of_pos_right (q_pos' hv)).mp (by linarith)
  eq_one hγ v hv := by
    constructor
    · have h2 := q_eq_T hw hX (inv w v)
      rw [w_inv hw hv, gamma_one hX hw hγ, hγ, Real.rpow_one] at h2
      exact h2
    · rw [A_eq hw hv, gamma_one_w1 hX hw hγ, w_inv hw hv, neg_div_neg_eq]

end
end Params

/-- Existence, monotonicity and all limits, for all parameters. -/
theorem fullStatement : FullStatement := fun p => by
  obtain ⟨X, hX⟩ := p.exists_isX
  obtain ⟨w, hw, h, -⟩ := Params.exists_isW hX
  exact ⟨p.qOf w, p.FOf X w, Params.isSolution hw hX, Params.monotone' hX hw h,
    Params.limits hw hX, Params.derivLimits hw hX⟩

theorem mainStatement : MainStatement := fun p => by
  obtain ⟨q, F, h1, h2, h3, -⟩ := fullStatement p
  exact ⟨q, F, h1, h2, h3⟩

/-- The two halves together: at the parameters `nm` a solution with all the printed limits exists,
and no solution has `A` nonincreasing. -/
theorem exists_and_not_monotone : ∃ p : Params,
    (∃ q F : ℝ → ℝ, p.IsSolution q F ∧ p.Limits q F ∧ Params.DerivLimits F) ∧
      ∀ q F : ℝ → ℝ, p.IsSolution q F → ¬ AntitoneOn (p.A q) (Ioi 0) := by
  refine ⟨nm, ?_, fun q F hs hA => ?_⟩
  · obtain ⟨q, F, h1, -, h3, h4⟩ := fullStatement nm
    exact ⟨q, F, h1, h3, h4⟩
  · obtain ⟨w, u, du, lam, V, h⟩ := exists_NM hs hA
    exact h.contra

/-- The instance `fig1`: `r = 1/50, ρ = 1/25, α = 2, γ = 2, z = 9/4`. -/
theorem fig1_solution : ∃ q F : ℝ → ℝ, fig1.IsSolution q F ∧ StrictMonoOn q (Ioi 0) ∧
    fig1.Limits q F ∧ Params.DerivLimits F := by
  obtain ⟨q, F, h1, h2, h3, h4⟩ := fullStatement fig1
  exact ⟨q, F, h1, (h2.gt_one (by norm_num [fig1])).2, h3, h4⟩

end KV

#print axioms KV.fullStatement
#print axioms KV.mainStatement
#print axioms KV.notMonotoneStatement
#print axioms KV.exists_and_not_monotone
#print axioms KV.fig1_solution
