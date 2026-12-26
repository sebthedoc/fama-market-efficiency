import MV.TAllTwoEst

/-!
T3_ALL.md: with market orders and `T ≥ 3` rounds there are parameters with two different linear
equilibria, for every `T` (Medrano and Vives 2001, conjecture on p. 229, uniqueness half).
-/

open Set

noncomputable section

namespace MVT2

/-- `(1-γ^{k+1})/γ ≥ (1-γ)/γ`. -/
lemma coef_ge {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (k : ℕ) : (1-γ)/γ ≤ (1-γ^(k+1))/γ := by
  have : γ^(k+1) ≤ γ := pow_le_of_le_one h0.le h1.le (Nat.succ_ne_zero k)
  gcongr

/-- Step 4: the prior that belongs to `v` with `P_1 = U²`, `x_1 = 1/(1+U²)`. -/
lemma prior_high {U G γ v : ℝ} (hU : 10^4 ≤ U) (hG0 : 2*U ≤ G) (hG : G ≤ 201/100*U)
    (hγ : γ = 1/(1+G)) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hv : 1 ≤ v) (hP : nP v 0 = U^2)
    (hx : XX (U^2) (G*pR v 0) = 1/(1+U^2)) {T : ℕ} (hT : 3 ≤ T) :
    4/3*(1+U^2) < (st γ v T).1 := by
  have hU0 : 0 < U := by linarith [show (0:ℝ) < 10^4 by norm_num]
  have hG1 : 0 < G := by linarith
  have hg : (1-γ)/γ = G := by rw [hγ]; field_simp; ring
  have s1 : st γ v 1 = (U^2, G*pR v 0) := by
    change (nP v 0, (1-γ^(0+1))/γ * pR v 0) = _
    rw [hP, zero_add, pow_one, hg]
  have s2 : st γ v 2 = (1+U^2, (1+γ)*(G*pR (U^2) (G*pR v 0))) := by
    change (nP (st γ v 1).1 (st γ v 1).2, (1-γ^(1+1))/γ * pR (st γ v 1).1 (st γ v 1).2) = _
    rw [s1]
    have a : nP (U^2) (G*pR v 0) = 1+U^2 := by unfold nP; rw [hx]; field_simp; ring
    have b : (1-γ^(1+1))/γ = (1+γ)*G := by rw [← hg]; ring
    simp only [a, b, mul_assoc]
  have g2 := st_good hγ0 hγ1 hv 2
  have hj := est_jump hU hG0 hG hx
  rw [← hγ] at hj
  have hq := est_quarter g2.1 g2.2 (by rw [s2]; exact hj)
  obtain ⟨h0, h1, h2, h3, -⟩ := round_facts g2.1 g2.2
  have s3 : (st γ v 3).1 = nP (st γ v 2).1 (st γ v 2).2 := rfl
  have m : (st γ v 3).1 ≤ (st γ v T).1 := st_mono hγ0 hγ1 hv hT
  refine lt_of_lt_of_le ?_ m
  rw [s3]
  have e : (st γ v 2).1 = 1+U^2 := by rw [s2]
  have hV : 0 < U^2 := by positivity
  rw [e] at h2 h3 hq ⊢
  nlinarith

/-- Step 5: the prior that belongs to `v` with `P_1 = (5/4) U²`. -/
lemma prior_low {U G γ v : ℝ} (hU : 10^4 ≤ U) (hG0 : 2*U ≤ G) (hG : G ≤ 201/100*U)
    (hg : (1-γ)/γ = G) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hv : 1 ≤ v) (hP : nP v 0 = 5/4*U^2)
    {T : ℕ} (hT : 2 ≤ T) (hTV : 10^8*(T:ℝ) ≤ U^2) : (st γ v T).1 ≤ 5/4*U^2 + T := by
  have hU0 : 0 < U := by linarith [show (0:ℝ) < 10^4 by norm_num]
  have hV : (10^4)^2 ≤ U^2 := pow_le_pow_left₀ (by norm_num) hU 2
  norm_num at hV hTV
  have hG1 : 0 < G := by linarith
  have hp := est_p0 hv (by rw [hP]; norm_num; linarith)
  have s1 : st γ v 1 = (5/4*U^2, G*pR v 0) := by
    change (nP v 0, (1-γ^(0+1))/γ * pR v 0) = _
    rw [hP, zero_add, pow_one, hg]
  have hq0 : 1998/1000*U ≤ G*pR v 0 := by
    calc 1998/1000*U = (2*U)*(999/1000) := by ring
      _ ≤ _ := mul_le_mul hG0 hp.1 (by norm_num) hG1.le
  have hq1 : G*pR v 0 ≤ 201/100*U := (mul_le_of_le_one_right hG1.le hp.2).trans hG
  have hf := est_first hU hq0 hq1
  have key : ∀ k, 2 ≤ k → k ≤ T → U^2/113 ≤ (st γ v k).2 ∧ (st γ v k).1 ≤ 5/4*U^2 + k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      change U^2/113 ≤ (1-γ^(1+1))/γ * pR (st γ v 1).1 (st γ v 1).2 ∧
        nP (st γ v 1).1 (st γ v 1).2 ≤ _
      rw [s1]
      refine ⟨?_, by push_cast; exact hf.2⟩
      calc U^2/113 = (2*U)*(U/226) := by ring
        _ ≤ _ := mul_le_mul (hG0.trans (hg ▸ coef_ge hγ0 hγ1 1)) hf.1 (by positivity)
            (hG1.le.trans (hg ▸ coef_ge hγ0 hγ1 1))
    | succ k hk ih =>
      intro hkT
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hkT' : (k:ℝ) + 1 ≤ T := by exact_mod_cast hkT
      have hl := est_later hU (st_good hγ0 hγ1 hv k).1 (by linarith) i1
      change U^2/113 ≤ (1-γ^(k+1))/γ * pR (st γ v k).1 (st γ v k).2 ∧
        nP (st γ v k).1 (st γ v k).2 ≤ _
      refine ⟨?_, by push_cast; linarith [hl.2]⟩
      calc U^2/113 ≤ (2*U)*(U^2/454) := by nlinarith [sq_nonneg U, mul_pos hU0 (pow_pos hU0 2)]
        _ ≤ _ := mul_le_mul (hG0.trans (hg ▸ coef_ge hγ0 hγ1 k)) hl.1 (by positivity)
            (hG1.le.trans (hg ▸ coef_ge hγ0 hγ1 k))
  exact (key T hT le_rfl).2

/-- **Uniqueness fails for every `T ≥ 3`.** With `τ_u = τ_ε = 1`, `ρ = 1/4`, `μ = 1/2` there are a prior
precision and a `γ` for which two linear equilibria end at different precisions. -/
theorem two_equilibria {T : ℕ} (hT : 3 ≤ T) :
    ∃ τθ γ : ℝ, 0 < τθ ∧ 0 < γ ∧ γ < 1 ∧
      ∃ E F : LinearEquilibrium T τθ 1 1 (1/4) (1/2) γ, E.τ T ≠ F.τ T := by
  have hT' : (3:ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨v₁, hv₁⟩ : ∃ v : ℝ, v = 10^8*T := ⟨_, rfl⟩
  have h1 : 1 ≤ v₁ := by rw [hv₁]; norm_num; linarith
  obtain ⟨-, -, -, hV1, -, -, hp, -⟩ := round_facts h1 le_rfl
  obtain ⟨U, hUV, hU⟩ : ∃ U, nP v₁ 0 = U^2 ∧ 10^4 ≤ U := by
    refine ⟨√(nP v₁ 0), (Real.sq_sqrt (by linarith)).symm, Real.le_sqrt_of_sq_le ?_⟩
    refine le_trans ?_ hV1; rw [hv₁]; norm_num; linarith
  have hU0 : 0 < U := by linarith [show (0:ℝ) < 10^4 by norm_num]
  have hTV : 10^8*(T:ℝ) ≤ U^2 := by rw [← hUV, ← hv₁]; exact hV1
  have hV8 : 3*10^8 ≤ U^2 := by norm_num at hTV ⊢; linarith
  have hp0 := est_p0 h1 (by rw [hUV]; norm_num at hV8 ⊢; linarith)
  obtain ⟨g1, g2⟩ := est_G hU
  -- the choice of `γ`
  obtain ⟨G, hG⟩ : ∃ G, G = psi (U^2) (1/(1+U^2))/pR v₁ 0 := ⟨_, rfl⟩
  have hGp : G*pR v₁ 0 = psi (U^2) (1/(1+U^2)) := by rw [hG]; field_simp
  have hG0 : 2*U ≤ G := by
    rw [hG, le_div_iff₀ hp]; exact (mul_le_of_le_one_right (by positivity) hp0.2).trans g1
  have hG1 : G ≤ 201/100*U := by
    rw [hG, div_le_iff₀ hp]
    have := mul_le_mul_of_nonneg_left hp0.1 (show 0 ≤ 201/100*U by positivity)
    linarith
  have hG2 : 0 < G := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1/(1+G) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one (by positivity)]; linarith
  have hg : (1-γ)/γ = G := by rw [hγ]; field_simp; ring
  have hx : XX (U^2) (G*pR v₁ 0) = 1/(1+U^2) := by
    refine XX_eq (by linarith) (by positivity) ⟨by positivity, ?_⟩ hGp.symm
    rw [div_lt_one (by positivity)]; linarith
  have hi := prior_high hU hG0 hG1 hγ hγ0 hγ1 h1 hUV hx hT
  have cont := fun k => (st_cont hγ0 hγ1 k).1
  -- `v₂`
  have hv1V : v₁ ≤ 5/4*U^2 := by rw [hUV] at hV1; linarith
  obtain ⟨v₂, hv₂, e₂⟩ : ∃ v ∈ Icc v₁ (5/4*U^2), (st γ v 1).1 = 5/4*U^2 := by
    refine intermediate_value_Icc hv1V ((cont 1).mono fun x hx => h1.trans hx.1) ⟨?_, ?_⟩
    · change nP v₁ 0 ≤ _; rw [hUV]; linarith
    · exact st_mono hγ0 hγ1 (h1.trans hv1V) (Nat.zero_le 1)
  have h2 : 1 ≤ v₂ := h1.trans hv₂.1
  have hne : v₁ ≠ v₂ := by
    rintro rfl
    change nP v₁ 0 = _ at e₂
    rw [hUV] at e₂; linarith
  have lo := prior_low hU hG0 hG1 hg hγ0 hγ1 h2 e₂ (by omega : 2 ≤ T) hTV
  -- `v₃`
  obtain ⟨e, he⟩ : ∃ e, e = (st γ v₁ T).1 := ⟨_, rfl⟩
  rw [← he] at hi
  have hle : (st γ v₂ T).1 ≤ e := by norm_num at hTV; linarith
  have h2e : v₂ ≤ e := by linarith [hv₂.2]
  obtain ⟨v₃, hv₃, e₃⟩ : ∃ v ∈ Icc v₂ e, (st γ v T).1 = e :=
    intermediate_value_Icc h2e ((cont T).mono fun x hx => h2.trans hx.1)
      ⟨hle, st_mono hγ0 hγ1 (h2.trans h2e) (Nat.zero_le T)⟩
  have h13 : v₁ < v₃ := (lt_of_le_of_ne hv₂.1 hne).trans_le hv₃.1
  have mk : ∀ v, 1 ≤ v → (st γ v T).1 = e →
      ∃ E : LinearEquilibrium T (1/e) 1 1 (1/4) (1/2) γ, E.τ T = 1/v := by
    intro v hv h
    rw [← h]
    exact (st_chain hγ0 hγ1 hv).equilibrium hγ0 hγ1 (by omega)
  obtain ⟨E, hE⟩ := mk v₁ h1 he.symm
  obtain ⟨F, hF⟩ := mk v₃ (h1.trans h13.le) e₃
  refine ⟨1/e, γ, one_div_pos.mpr (by linarith), hγ0, hγ1, E, F, ?_⟩
  rw [hE, hF]
  exact (one_div_lt_one_div_of_lt (by linarith) h13).ne'

/-- **For every `T ≥ 3` there are admissible parameters with two different linear equilibria.** -/
theorem exists_parameters_two (T : ℕ) (hT : 3 ≤ T) :
    ∃ τθ τu τε ρ μ γ : ℝ, 0 < τθ ∧ 0 < τu ∧ 0 < τε ∧ 0 < ρ ∧ 0 < μ ∧ μ ≤ 1 ∧ 0 < γ ∧ γ < 1 ∧
      ∃ E F : LinearEquilibrium T τθ τu τε ρ μ γ, ¬ E.Same F := by
  obtain ⟨τθ, γ, h1, h2, h3, E, F, h⟩ := two_equilibria hT
  exact ⟨τθ, 1, 1, 1/4, 1/2, γ, h1, one_pos, one_pos, by norm_num, by norm_num, by norm_num, h2, h3,
    E, F, fun hs => h (hs.1 T le_rfl)⟩

end MVT2
#print axioms MVT2.two_equilibria
#print axioms MVT2.exists_parameters_two
