import KX.Join

/-!
Kyle and Xiong (2001): no equilibrium with the properties the paper describes has a stationary
distribution of positive wealth, for any positive parameters and any mean supplies, when `ρ` is large;
and one set of numbers.
-/

open XW

namespace KX

/-- **For any positive parameters and any mean supplies `θbar`, `θbar_B` there is `ρ₀ ≥ r` such that
for every `ρ > ρ₀` no equilibrium with the properties the paper describes has a stationary
distribution of positive wealth.** Nothing is said on whether such an equilibrium exists. -/
theorem no_stationary_wealth_large_rho {σF σ lam kA kB r : ℝ} (θbar θB : ℝ) (h1 : 0 < σF)
    (h2 : 0 < σ) (h3 : 0 < lam) (h4 : 0 < kA) (h5 : 0 < kB) (h6 : 0 < r) :
    ∃ ρ₀, r ≤ ρ₀ ∧ ∀ ρ, ρ₀ < ρ → NoStationaryWealth ⟨σF, σ, lam, θbar, θB, kA, kB, r, ρ⟩ := by
  obtain ⟨γ, a, m, k⟩ := exists_numbers (lam := lam) θbar θB h1 h2 h4 h5 h6
  obtain ⟨C, hC⟩ : ∃ C, C = C1 ⟨σF, σ, lam, θbar, θB, kA, kB, r, 0⟩ kA
    (kA*θbar^2 + kB*θB^2/2) a m := ⟨_, rfl⟩
  refine ⟨r + max 0 C, by linarith [le_max_left 0 C], fun ρ hρ => ?_⟩
  have m1 := le_max_left 0 C
  have m2 := le_max_right 0 C
  have hP : Par.Admissible ⟨σF, σ, lam, θbar, θB, kA, kB, r, ρ⟩ :=
    ⟨h1, h2, h3, h4, h5, h6, by change r < ρ; linarith⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k ρ
  rintro XA XB h ⟨μ, S⟩
  have b : ρ - r ≤ C1 ⟨σF, σ, lam, θbar, θB, kA, kB, r, 0⟩ kA (kA*θbar^2 + kB*θB^2/2) a m :=
    join hP h.toSol h4.le (by change 0 ≤ kA*θbar^2 + kB*θB^2/2; positivity)
      (fun _ hp => h.bd hP hp) h.zero k1 k2 k3 k4 k5 k6 k7 k8 k9 S
  rw [← hC] at b
  linarith

/-- `σ_F = λ = k_A = k_B = r = 1`, `σ = 1/20`, `θbar = 0`, `θbar_B = 1/10`, `ρ = 2`. -/
theorem no_stationary_wealth : NoStationaryWealth ⟨1, 1/20, 1, 0, 1/10, 1, 1, 1, 2⟩ := by
  have hP : Par.Admissible ⟨1, 1/20, 1, 0, 1/10, 1, 1, 1, 2⟩ := by constructor <;> norm_num
  rintro XA XB h ⟨μ, S⟩
  have b := join hP h.toSol hP.kA.le (by norm_num) (fun _ hp => h.bd hP hp) h.zero
    (γ := 1) (a2 := 32) (m := 1/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [s2]) (by norm_num [s0]) (by norm_num) S
  norm_num [C1, q0, M1, q2, M2, q4, KK, B0, s2, s0] at b

end KX
#print axioms KX.no_stationary_wealth
#print axioms KX.no_stationary_wealth_large_rho
