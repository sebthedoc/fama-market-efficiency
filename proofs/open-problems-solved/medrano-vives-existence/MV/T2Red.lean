import MV.T2Eq
import MV.T2Fun

/-!
T2.md, Step 1: from an equilibrium to one number `x`, and back.
-/

namespace MVT2

noncomputable def eOf (τθ τε : ℝ) : ℝ := τε/τθ
noncomputable def nOf (τθ τu τε ρ μ : ℝ) : ℝ := (1-μ)*(τε/ρ)*√(τu/τθ)

/-- The relations between the round data and `x`, `z` in one round.
`τ₀` is the precision before the round, `x` the share `lam * A`. -/
structure Round (τ₀ τ₁ lam a A x τu τε ρ : ℝ) : Prop where
  hτ₁ : τ₁ = τ₀/(1-x)
  hA : A = √(τ₀*x/((1-x)*τu))
  hlam : lam = τu*A/τ₁
  ha : a = (ρ*(τε⁻¹ + τ₀⁻¹ - τ₁⁻¹))⁻¹
  hx0 : 0 < x
  hx1 : x < 1
  hlamA : lam*A = x

lemma round_of {τ₀ τ₁ lam a A τu τε ρ : ℝ} (h0 : 0 < τ₀) (hu : 0 < τu) (hl : 0 < lam)
    (h1 : τ₁ = τ₀ + τu*A^2) (h2 : lam = τu*A/τ₁)
    (h3 : a = (ρ*(τε⁻¹ + τ₀⁻¹ - τ₁⁻¹))⁻¹) : Round τ₀ τ₁ lam a A (lam*A) τu τε ρ := by
  have t1 : 0 < τ₁ := by rw [h1]; positivity
  have hA : 0 < A := by
    by_contra h
    have : lam ≤ 0 := by
      rw [h2]; exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hu.le (not_lt.mp h)) t1.le
    linarith
  have hx : lam*A = τu*A^2/τ₁ := by rw [h2]; ring
  have hs : 1 - lam*A = τ₀/τ₁ := by rw [hx]; field_simp; linarith
  have hs0 : 0 < 1 - lam*A := by rw [hs]; positivity
  refine ⟨?_, ?_, h2, h3, by positivity, by linarith, rfl⟩
  · rw [hs]; field_simp
  · rw [hs, hx]
    have : τ₀*(τu*A^2/τ₁)/(τ₀/τ₁*τu) = A^2 := by field_simp
    rw [this, Real.sqrt_sq hA.le]

lemma round_mk {τ₀ x τu τε ρ : ℝ} (h0 : 0 < τ₀) (hu : 0 < τu) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ τ₁ lam a A, Round τ₀ τ₁ lam a A x τu τε ρ ∧ 0 < lam ∧ 0 < τ₁ ∧ τ₁ = τ₀ + τu*A^2 := by
  have hs : 0 < 1 - x := by linarith
  have hp : 0 < τ₀*x/((1-x)*τu) := by positivity
  have hA := Real.sqrt_pos.mpr hp
  have hA2 := Real.sq_sqrt hp.le
  refine ⟨τ₀/(1-x), τu*√(τ₀*x/((1-x)*τu))/(τ₀/(1-x)), _, _,
    ⟨rfl, rfl, rfl, rfl, hx0, hx1, ?_⟩, by positivity, by positivity, ?_⟩
  · calc _ = τu*(√(τ₀*x/((1-x)*τu)))^2/(τ₀/(1-x)) := by ring
      _ = x := by rw [hA2]; field_simp
  · rw [hA2]; field_simp; ring

/-- The trading share of the small traders in one round, with `σ = τθ/τ₀`. -/
lemma round_share {τθ τ₀ τ₁ lam a A x τu τε ρ μ : ℝ} (hθ : 0 < τθ) (h0 : 0 < τ₀) (hu : 0 < τu)
    (hε : 0 < τε) (hρ : 0 < ρ) (R : Round τ₀ τ₁ lam a A x τu τε ρ) :
    (1-μ)*lam*a = nOf τθ τu τε ρ μ*√(τθ/τ₀*(x*(1-x)))/(1+eOf τθ τε*(τθ/τ₀)*x) := by
  obtain ⟨h1, h2, h3, h4, hx0, hx1, h5⟩ := R
  have hs : 0 < 1 - x := by linarith
  have t1 : 0 < τ₁ := by rw [h1]; positivity
  have hp : 0 < τ₀*x/((1-x)*τu) := by positivity
  have hlam : lam = √(τu/τθ)*√(τθ/τ₀*(x*(1-x))) := by
    have hA := Real.sqrt_pos.mpr hp
    have hl : 0 < lam := by rw [h3, h2]; positivity
    rw [← Real.sqrt_mul (by positivity), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) hl.le]
    have hA2 := Real.sq_sqrt hp.le
    have : lam*lam = τu^2*(√(τ₀*x/((1-x)*τu)))^2/τ₁^2 := by rw [h3, h2]; ring
    rw [this, hA2, h1]; field_simp
  have ha : a = τε/ρ/(1+eOf τθ τε*(τθ/τ₀)*x) := by
    rw [h4, h1]; unfold eOf
    have e1 : ρ*(τε⁻¹+τ₀⁻¹-(τ₀/(1-x))⁻¹) = ρ*(1+τε/τθ*(τθ/τ₀)*x)/τε := by field_simp; ring
    rw [e1]; field_simp
  rw [ha, hlam]; unfold nOf; ring

end MVT2
