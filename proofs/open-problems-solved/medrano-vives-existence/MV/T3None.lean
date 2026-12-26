import MV.T3NoneChain
import MV.T3NoneStep

/-!
Theorem 1 of T3.md: for every number of rounds `T ≥ 2` there are parameters with no linear equilibrium
(market orders; Medrano and Vives 2001, conjecture on p. 229, existence half).
`N = (1-μ) (τ_ε/ρ) √(τ_u/τ_θ)`, `e = τ_ε/τ_θ`.
-/

noncomputable section

namespace MVT2

variable {T : ℕ} {τθ τu τε ρ μ γ : ℝ}

namespace LinearEquilibrium

lemma e_nonneg (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (htT : t ≤ T) : 0 ≤ eAt E t :=
  div_nonneg E.hτε.le (E.τ_pos (t-1) (by omega)).le

/-- `e_t` falls. -/
lemma e_le (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (htT : t ≤ T) : eAt E t ≤ τε / τθ := by
  have h := E.τ_mono (Nat.zero_le (t-1)) (by omega)
  rw [E.hτ0] at h
  exact div_le_div_of_nonneg_left E.hτε.le E.hτθ h

/-- `x_t ≤ (1 + c_t)/2` in every round. -/
lemma x_le (E : LinearEquilibrium T τθ τu τε ρ μ γ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    xOf E t ≤ (1 + cOf E t) / 2 := by
  rcases htT.eq_or_lt with h | h
  · subst h; exact E.x_T_eq.le
  · linarith [(E.q_eq_of_lt ht1 h).2]

/-- Step 1 (a) for the equilibrium: `N_t² x_t < 2.42` while `N_t² ≥ 100`. -/
lemma jump_small (E : LinearEquilibrium T τθ τu τε ρ μ γ) (hγ : γ ≤ 1/10) (he : τε / τθ ≤ 1/10)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) (hM : 100 ≤ MOf E t) : MOf E t * xOf E t < 242/100 := by
  have hx := E.x_mem_Ioo ht1 htT.le
  have hx' := E.x_mem_Ioo (t := t+1) (by omega) htT
  have hc' := E.chain_c (t := t+1) (by omega) htT
  rw [E.e_succ ht1 htT.le, E.M_succ ht1 htT.le] at hc'
  have hpow : γ ^ (T-t) ≤ γ := pow_le_of_le_one E.hγ_pos.le E.hγ_lt.le (by omega)
  exact none_small hM (E.e_nonneg htT.le) ((E.e_le htT.le).trans he) hx.1 hx.2
    (E.c_nonneg ht1 htT.le) (E.hSOC_c_lt ht1 htT.le) (E.chain_c ht1 htT.le) (E.q_eq_of_lt ht1 htT).2
    hx'.1 hx'.2 (E.x_le (by omega) htT) hc' E.hγ_pos hγ (by linarith) (E.chain_rec ht1 htT)

/-- Step 1 (b): `N_t²` stays large to the last round. -/
lemma M_large (E : LinearEquilibrium T τθ τu τε ρ μ γ) (hγ : γ ≤ 1/10) (he : τε / τθ ≤ 1/10)
    {K : ℝ} (hK : 100 ≤ K) (h1 : K + 3 * T ≤ MOf E 1) :
    ∀ t, 1 ≤ t → t ≤ T → K + 3 * ((T:ℝ) - t) ≤ MOf E t := by
  intro t ht1
  induction t, ht1 using Nat.le_induction with
  | base => intro _; push_cast; linarith
  | succ t ht1 ih =>
    intro htT
    have h := ih (by omega)
    have h2 : (t:ℝ) + 1 ≤ T := by exact_mod_cast htT
    have h3 := E.jump_small hγ he ht1 htT (by linarith)
    rw [E.M_succ ht1 (by omega)]
    push_cast
    linarith

end LinearEquilibrium

/-- **Theorem 1.** For `T ≥ 2`, `γ ≤ 1/10`, `e ≤ 1/10` and `N² ≥ 3T + 100 + 5/√γ` there is no linear
equilibrium. -/
theorem no_equilibrium (hT : 2 ≤ T) (hγ : γ ≤ 1/10) (he : τε / τθ ≤ 1/10)
    (hN : 3 * (T:ℝ) + 100 + 5 / √γ ≤ ((1 - μ) * (τε / ρ) * √(τu / τθ)) ^ 2) :
    ¬ Nonempty (LinearEquilibrium T τθ τu τε ρ μ γ) := by
  rintro ⟨E⟩
  have hθ := E.hτθ
  have hu := E.hτu
  have hρ := E.hρ
  have hγ0 := E.hγ_pos
  have hq0 : 0 < √γ := Real.sqrt_pos.mpr hγ0
  have hK0 : 0 < 5 / √γ := by positivity
  have hM1 : MOf E 1 = ((1 - μ) * (τε / ρ) * √(τu / τθ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    unfold MOf
    rw [Nat.sub_self, E.hτ0]
    field_simp
  have hbig := E.M_large hγ he (K := 100 + 5 / √γ) (by linarith) (by rw [hM1]; linarith)
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hP := hbig (n+1) (by omega) le_rfl
  have hQ := hbig n hn (by omega)
  push_cast at hP hQ
  have hx := E.x_mem_Ioo hn (by omega)
  have hx' := E.x_mem_Ioo (t := n+1) (by omega) le_rfl
  have hj := E.jump_small hγ he hn (by omega) (by linarith)
  have hP1 : MOf E (n+1) ≤ MOf E n := by
    rw [E.M_succ hn (by omega)]
    exact mul_le_of_le_one_right (by linarith) (by linarith [hx.1])
  have hlast := none_c (E.e_nonneg le_rfl) ((E.e_le le_rfl).trans he) hx'.1 hx'.2
    (E.c_nonneg (by omega) le_rfl) (E.hSOC_c_lt (by omega) le_rfl) (E.chain_c (by omega) le_rfl)
  have hpow : 0 < γ ^ (n+1-n) := pow_pos hγ0 _
  have hpow1 : γ ^ (n+1-n) ≤ 1 := pow_le_one₀ hγ0.le E.hγ_lt.le
  have hPγ : 25 ≤ γ * (MOf E (n+1)) ^ 2 := by
    have h1 : (5 / √γ) ^ 2 ≤ (MOf E (n+1)) ^ 2 := pow_le_pow_left₀ hK0.le (by linarith) 2
    rw [div_pow, Real.sq_sqrt hγ0.le, div_le_iff₀ hγ0] at h1
    linarith
  exact none_last (by linarith) hPγ hx.1 hx.2
    ((mul_le_mul_of_nonneg_right hP1 hx.1.le).trans_lt hj) (E.c_nonneg hn (by omega)) E.x_T_eq
    (E.c_nonneg (by omega) le_rfl) (E.hSOC_c_lt (by omega) le_rfl) hlast hγ0 (by linarith)
    (by linarith) (E.chain_rec hn (by omega))

/-- Explicit parameters for every `T ≥ 2`: `τ_θ = τ_u = 1`, `τ_ε = 1/10`, `ρ = 1/(200 T)`, `μ = 1/2`,
`γ = 1/10`; here `N = 10 T`. -/
theorem no_equilibrium_explicit (hT : 2 ≤ T) :
    ¬ Nonempty (LinearEquilibrium T 1 1 (1/10) (1/(200*(T:ℝ))) (1/2) (1/10)) := by
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  refine no_equilibrium hT le_rfl (by norm_num) ?_
  have h1 : (3/10:ℝ) ≤ √(1/10) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : 5 / √(1/10:ℝ) ≤ 5 / (3/10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have h3 : (1 - 1/2:ℝ) * (1/10 / (1/(200*(T:ℝ)))) * √(1/1) = 10 * T := by
    rw [div_one, Real.sqrt_one]; field_simp; norm_num
  rw [h3]
  nlinarith

/-- **For every `T ≥ 2` there are admissible parameters with no linear equilibrium.** -/
theorem exists_parameters_none (T : ℕ) (hT : 2 ≤ T) :
    ∃ τθ τu τε ρ μ γ : ℝ, 0 < τθ ∧ 0 < τu ∧ 0 < τε ∧ 0 < ρ ∧ 0 < μ ∧ μ ≤ 1 ∧ 0 < γ ∧ γ < 1 ∧
      ¬ Nonempty (LinearEquilibrium T τθ τu τε ρ μ γ) := by
  have : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  exact ⟨1, 1, 1/10, 1/(200*(T:ℝ)), 1/2, 1/10, by norm_num, by norm_num, by norm_num, by positivity,
    by norm_num, by norm_num, by norm_num, by norm_num, no_equilibrium_explicit hT⟩

end MVT2
#print axioms MVT2.no_equilibrium
#print axioms MVT2.no_equilibrium_explicit
#print axioms MVT2.exists_parameters_none
