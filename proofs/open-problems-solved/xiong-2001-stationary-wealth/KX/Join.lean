import KX.Print
import KX.LawPhi
import KX.Step3

/-!
Steps 3 to 5 joined, for any solution of the printed equations with what Step 2 delivers. The
condition `1 ≤ A` and the boundary conditions do not occur: the print's class (Main.lean) and the
wide class both use this file, with their own `α` and `c`.
-/

open XW MeasureTheory

namespace KX

variable {P : Par}

/-- **The join.** The conditions on `γ`, `a2`, `m` are those of Step 3; none contains `ρ`. -/
theorem join (hP : P.Admissible) {XA XB : ℝ × ℝ → ℝ} (h : Sol P XA XB) {α c : ℝ} (hα : 0 ≤ α)
    (hc : 0 ≤ c) (bd : ∀ p ∈ pos, HH P XA XB p ≤ α*(p.1 - P.θbar)^2 + c)
    (zero : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → HH P XA XB p < ε)
    {γ a2 m : ℝ} (hγ : 0 < γ) (hγA : γ*P.kA ≤ P.σF^2) (hγB : γ*P.kB ≤ P.σF^2)
    (hm : 0 < m) (hm1 : P.σ^2 ≤ 2*P.r*m) (ha : 0 < a2)
    (h1 : 4*s2 P ≤ a2*γ^2) (h2 : 4*s0 P ≤ a2*γ^2*m) (h3 : 2*P.σ^2 ≤ 27*a2*γ*m^2)
    {μ : Measure (ℝ × ℝ)} (S : Stationary P XA XB μ) : P.ρ - P.r ≤ C1 P α c a2 m := by
  have K := h.core hP hα hc bd zero
  obtain ⟨i1, i2, i3⟩ := S.toInvariant hP h
  exact law_bound K ha.le hm.le (step3 K hγ hγA hγB hm hm1 ha h1 h2 h3) ⟨i1, i2, i3⟩

/-- Numbers `γ`, `a2`, `m` as `join` wants them exist, and they do not depend on `ρ`. -/
theorem exists_numbers {σF σ lam kA kB r : ℝ} (θbar θB : ℝ) (h1 : 0 < σF)
    (h2 : 0 < σ) (h4 : 0 < kA) (h5 : 0 < kB) (h6 : 0 < r) :
    ∃ γ a2 m : ℝ, ∀ ρ : ℝ, 0 < γ ∧ γ*kA ≤ σF^2 ∧ γ*kB ≤ σF^2 ∧ 0 < m ∧ σ^2 ≤ 2*r*m ∧ 0 < a2 ∧
      4*s2 ⟨σF, σ, lam, θbar, θB, kA, kB, r, ρ⟩ ≤ a2*γ^2 ∧
      4*s0 ⟨σF, σ, lam, θbar, θB, kA, kB, r, ρ⟩ ≤ a2*γ^2*m ∧ 2*σ^2 ≤ 27*a2*γ*m^2 := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = σF^2/(kA+kB) := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [hγ]; positivity
  have γe : γ*(kA+kB) = σF^2 := by rw [hγ]; field_simp
  obtain ⟨m, hm⟩ : ∃ m, m = σ^2/(2*r) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have me : 2*r*m = σ^2 := by rw [hm]; field_simp
  let P0 : Par := ⟨σF, σ, lam, θbar, θB, kA, kB, r, 0⟩
  have hs2 : 0 ≤ s2 P0 := by change 0 ≤ 2*kA*(lam+r)^2; positivity
  have hs0 : 0 ≤ s0 P0 := by change 0 ≤ 2*kA*r^2*θbar^2 + kB*r^2*θB^2; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = 4*s2 P0/γ^2 + 4*s0 P0/(γ^2*m) + 2*σ^2/(27*γ*m^2) := ⟨_, rfl⟩
  have x1 : 0 ≤ 4*s2 P0/γ^2 := by positivity
  have x2 : 0 ≤ 4*s0 P0/(γ^2*m) := by positivity
  have x3 : 0 < 2*σ^2/(27*γ*m^2) := by positivity
  have a0 : 0 < a := by rw [ha]; positivity
  have y1 : 4*s2 P0 ≤ a*γ^2 := by rw [← div_le_iff₀ (by positivity)]; linarith
  have y2 : 4*s0 P0 ≤ a*γ^2*m := by
    rw [mul_assoc, ← div_le_iff₀ (by positivity)]; linarith
  have y3 : 2*σ^2 ≤ 27*a*γ*m^2 := by
    have : 2*σ^2 ≤ a*(27*γ*m^2) := by rw [← div_le_iff₀ (by positivity)]; linarith
    linarith
  exact ⟨γ, a, m, fun _ => ⟨γ0, by linarith [mul_pos γ0 h5], by linarith [mul_pos γ0 h4], m0, me.ge,
    a0, y1, y2, y3⟩⟩

end KX
#print axioms KX.join
