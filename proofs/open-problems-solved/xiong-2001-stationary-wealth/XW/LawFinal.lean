import XW.Law
import XW.Step2

/-!
The join: an equilibrium with the bound of Step 3 satisfies `Bounds`, so a stationary law of
positive wealth gives `ρ - r ≤ C1`, where `C1` does not contain `ρ`.
-/

open MeasureTheory

namespace XW

variable {P : Par} {X : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)}

lemma Stationary.toInvariant (S : Stationary P X μ) : Invariant P X μ :=
  ⟨S.prob, S.positive, S.invariant⟩

/-- `Bounds` from Steps 1 to 3, with `c2 = c²` and `N0 = 2 a²`. -/
theorem law_bounds (hP : P.Admissible) (hX : Equilibrium P X) {a c : ℝ}
    (h2 : ∀ p ∈ pos, |X p| ≤ |p.1| + c)
    (h3 : ∀ p ∈ pos, |X p/p.2| ≤ a*(√(p.1^2+c^2)+c)) : Bounds P X (c^2) (2*a^2) where
  smooth p hp := hX.c2 hp
  amp_ne p hp := (hX.amp_pos p hp).ne'
  genX p hp := by rw [gen_X hP hX hp]; ring
  loadD p hp := sD_eq hP hX hp
  loady p hp := sy_eq hP hX hp
  bdX p hp := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (h2 p hp) 2
    rw [sq_abs] at h
    nlinarith [sq_abs p.1, sq_nonneg (|p.1| - c)]
  bdn p hp := by
    have hW : 0 < p.2 := hp
    have h := pow_le_pow_left₀ (abs_nonneg _) (h3 p hp) 2
    rw [sq_abs, mul_pow] at h
    have hs : √(p.1^2+c^2)^2 = p.1^2+c^2 := Real.sq_sqrt (by positivity)
    have h5 : (√(p.1^2+c^2)+c)^2 ≤ 2*(p.1^2+2*c^2) := by
      nlinarith [sq_nonneg (√(p.1^2+c^2) - c)]
    have h6 : (X p/p.2)^2 ≤ 2*a^2*(p.1^2+2*c^2) := by
      nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg a)]
    calc (X p)^2 = (X p/p.2)^2*p.2^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)

/-- With Step 3 as a hypothesis: no stationary law of positive wealth when `ρ - r > C1`. -/
theorem law_none (hP : P.Admissible) {m d a : ℝ} (hm : 0 < m)
    (hd : P.lam*m/2 + P.σy^2/(4*m) < P.r*d)
    (step3 : ∀ X, Equilibrium P X → (∀ p ∈ pos, |X p| ≤ |p.1| + (m/2+d)) →
      ∀ p ∈ pos, |X p/p.2| ≤ a*(√(p.1^2+(m/2+d)^2)+(m/2+d)))
    (hbig : C1 P ((m/2+d)^2) (2*a^2) < P.ρ - P.r) : NoStationaryWealth P := by
  rintro X hX ⟨μ, S⟩
  have h2 := step2 hP hX hm hd
  have B := law_bounds hP hX h2 (step3 X hX h2)
  exact absurd (Law.bound hP (sq_nonneg _) (by positivity) B S.toInvariant) (not_le.mpr hbig)

/-- `C1` does not depend on `ρ`. -/
lemma C1_rho (σF σy lam k r ρ ρ' c2 N0 : ℝ) :
    C1 ⟨σF, σy, lam, k, r, ρ⟩ c2 N0 = C1 ⟨σF, σy, lam, k, r, ρ'⟩ c2 N0 := rfl

/-- `σ_F = λ = k = r = 1`, `σ_y = 1/20`, `m = 7/200`, `d = 3/80`, so `c = 11/200`, `a = 4`. -/
theorem C1_example_step3 : C1 ⟨1, 1/20, 1, 1, 1, 2⟩ ((7/200/2+3/80)^2) (2*4^2) < 1 := by
  unfold C1 q0 M1 q2 M2 q4 KK; norm_num

end XW
#print axioms XW.law_none
#print axioms XW.C1_example_step3
