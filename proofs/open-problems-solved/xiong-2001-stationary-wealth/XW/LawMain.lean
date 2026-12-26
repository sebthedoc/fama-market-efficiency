import XW.LawFinal
import XW.Step3
import XW.PrintClass

/-!
No stationary distribution of positive wealth: one set of numbers, and every large `ρ`.
-/

namespace XW

/-- `σ_F = λ = k = r = 1`, `σ_y = 1/20`, `ρ = 2`. -/
theorem no_stationary_wealth : NoStationaryWealth ⟨1, 1/20, 1, 1, 1, 2⟩ := by
  have hP : Par.Admissible ⟨1, 1/20, 1, 1, 1, 2⟩ := by constructor <;> norm_num
  refine law_none hP (m := 7/200) (d := 3/80) (a := 4) (by norm_num) (by norm_num) ?_ ?_
  · intro X hX hb p hp
    have h := step3 hP hX (c := 7/200/2+3/80) (by norm_num) (by norm_num) (by norm_num) hb p hp
    norm_num at h ⊢
    exact h
  · have h := C1_example_step3
    norm_num at h ⊢
    exact h

/-- The same for the print's own class of equilibria. -/
theorem no_stationary_wealth_print : NoStationaryWealthPrint ⟨1, 1/20, 1, 1, 1, 2⟩ :=
  no_stationary_wealth.print

/-- For all other parameters with `k² σ_y² ≤ 2 σ_F²` there is a bound `ρ₀` such that no equilibrium
with `ρ > ρ₀` has a stationary distribution of positive wealth. -/
theorem no_stationary_wealth_large_rho {σF σy lam k r : ℝ} (h1 : 0 < σF) (h2 : 0 < σy)
    (h3 : 0 < lam) (h4 : 0 < k) (h5 : 0 < r) (hs : k^2*σy^2 ≤ 2*σF^2) :
    ∃ ρ₀, r ≤ ρ₀ ∧ ∀ ρ, ρ₀ < ρ → NoStationaryWealth ⟨σF, σy, lam, k, r, ρ⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, d = (lam*σy/2 + σy/4 + σy)/r := ⟨_, rfl⟩
  have hrd : r*d = lam*σy/2 + σy/4 + σy := by rw [hd]; field_simp
  have hd0 : 0 < d := by rw [hd]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = 2*k*(lam+r)/σF^2 := ⟨_, rfl⟩
  refine ⟨r + max 0 (C1 ⟨σF, σy, lam, k, r, 0⟩ ((σy/2+d)^2) (2*a^2)),
    by linarith [le_max_left 0 (C1 ⟨σF, σy, lam, k, r, 0⟩ ((σy/2+d)^2) (2*a^2))], fun ρ hρ => ?_⟩
  have m1 := le_max_left 0 (C1 ⟨σF, σy, lam, k, r, 0⟩ ((σy/2+d)^2) (2*a^2))
  have m2 := le_max_right 0 (C1 ⟨σF, σy, lam, k, r, 0⟩ ((σy/2+d)^2) (2*a^2))
  have hP : Par.Admissible ⟨σF, σy, lam, k, r, ρ⟩ := ⟨h1, h2, h3, h4, h5, by
    show r < ρ
    linarith⟩
  refine law_none hP (m := σy) (d := d) (a := a) h2 ?_ ?_ ?_
  · show lam*σy/2 + σy^2/(4*σy) < r*d
    have : σy^2/(4*σy) = σy/4 := by field_simp
    rw [this, hrd]; linarith
  · intro X hX hb
    rw [ha]
    refine step3 hP hX (c := σy/2+d) (by positivity) ?_ hs hb
    show σy^2 ≤ 4*r*(σy/2+d)^2
    have e : 4*r*(σy/2+d)^2 = r*σy^2 + 4*(r*d)*σy + 4*(r*d)*d := by ring
    rw [e, hrd]
    nlinarith [mul_pos h3 h2, mul_pos (mul_pos h3 h2) h2, mul_pos h2 h2, mul_pos h5 (mul_pos h2 h2),
      mul_pos hd0 h2, mul_pos (mul_pos h3 h2) hd0]
  · show C1 ⟨σF, σy, lam, k, r, 0⟩ ((σy/2+d)^2) (2*a^2) < ρ - r
    linarith

end XW
#print axioms XW.no_stationary_wealth
#print axioms XW.no_stationary_wealth_print
#print axioms XW.no_stationary_wealth_large_rho
