import MV.T2Eq

/-! T3_ALL.md, Step 2: from a backward chain to a linear equilibrium with any number of rounds.
`τ_u = τ_ε = 1`, `μ = 1/2`, `ρ = 1/4`. Rounds are numbered from the end, `k = T - t`. -/

noncomputable section

namespace MVT2

/-- `c` of round `k`. -/
def cK (P x : ℕ → ℝ) (k : ℕ) : ℝ := 2*√(x k * P k)/(1 + x k * P (k+1))

/-- A backward chain. `P k = τ_ε/τ_{T-k}`. -/
structure BChain (γ : ℝ) (P x : ℕ → ℝ) : Prop where
  hP : ∀ k, 0 < P k
  hx0 : ∀ k, 0 < x k
  hx1 : ∀ k, x k < 1
  hS : ∀ k, P (k+1) * (1 - x k) = P k
  hc : ∀ k, cK P x k < 1
  h0 : 1 - 2*x 0 + cK P x 0 = 0
  hr : ∀ k, 1 - 2*x (k+1) + cK P x (k+1) =
    √(x (k+1)) * (1 - x (k+1)) * ((1-γ^(k+1))/γ * ((1 - cK P x k) * √((1 - x k)/x k)))

variable {γ : ℝ} {P x : ℕ → ℝ}

def lK (P x : ℕ → ℝ) (k : ℕ) : ℝ := √(x k * P k)
def AK (P x : ℕ → ℝ) (k : ℕ) : ℝ := x k / lK P x k
def aK (P x : ℕ → ℝ) (k : ℕ) : ℝ := 4/(1 + x k * P (k+1))
def hK (γ : ℝ) (P x : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ^k*(1 - 2*x k + cK P x k)/((1-γ^k)*(1 - x k)*lK P x k)

namespace BChain
variable (C : BChain γ P x)
include C

lemma l_pos (k : ℕ) : 0 < lK P x k := Real.sqrt_pos.mpr (mul_pos (C.hx0 k) (C.hP k))

lemma l_sq (k : ℕ) : lK P x k ^ 2 = x k * P k := Real.sq_sqrt (mul_pos (C.hx0 k) (C.hP k)).le

lemma lA (k : ℕ) : lK P x k * AK P x k = x k := by
  have := C.l_pos k; unfold AK; field_simp

omit C in
lemma la (k : ℕ) : 1/2 * lK P x k * aK P x k = cK P x k := by
  unfold aK cK lK; ring

lemma A_sq (k : ℕ) : AK P x k ^ 2 = x k / P k := by
  have h1 := C.hx0 k; have h2 := C.hP k
  unfold AK; rw [div_pow, C.l_sq]; field_simp

/-- `(1-γ^k) μ λ h = γ^k D/(2s)`; at `k = 0` both sides are 0. -/
lemma lh (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) :
    (1-γ^k)*(1/2)*lK P x k*hK γ P x k = γ^k*(1 - 2*x k + cK P x k)/(2*(1 - x k)) := by
  have hl := C.l_pos k
  have hs : 0 < 1 - x k := sub_pos.mpr (C.hx1 k)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [C.h0]; simp
  · have : 0 < 1-γ^k := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 hk.ne')
    unfold hK; field_simp

/-- The recursion for `h`. -/
lemma h_rec (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) :
    hK γ P x (k+1) = (1 - x k) *
      (γ^k*(2*AK P x k - aK P x k) + (1-γ^k)*hK γ P x k*(1 - x k)) := by
  have hl := C.l_pos k
  have hl' := C.l_pos (k+1)
  have hs : 0 < 1 - x k := sub_pos.mpr (C.hx1 k)
  have hs' : 0 < 1 - x (k+1) := sub_pos.mpr (C.hx1 (k+1))
  have hx := C.hx0 k
  have hx' := C.hx0 (k+1)
  have hP := C.hP k
  have hP' := C.hP (k+1)
  have hg : 0 < 1-γ^(k+1) := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (Nat.succ_ne_zero k))
  -- right side
  have r1 : (1 - x k) * (γ^k*(2*AK P x k - aK P x k) + (1-γ^k)*hK γ P x k*(1 - x k))
      = γ^k*(1 - x k)*(1 - cK P x k)/lK P x k := by
    rw [eq_div_iff hl.ne']
    have e1 := C.lh hγ0 hγ1 k
    rw [eq_div_iff (by positivity)] at e1
    linear_combination (1 - x k)*γ^k*2*C.lA k - (1 - x k)*γ^k*2*BChain.la (P := P) (x := x) k + (1 - x k)*e1
  -- `√x' √((1-x)/x) λ = λ' (1-x)`
  have r2 : √(x (k+1)) * √((1 - x k)/x k) * lK P x k = lK P x (k+1) * (1 - x k) := by
    have : (√(x (k+1)) * √((1 - x k)/x k) * lK P x k)^2 = (lK P x (k+1) * (1 - x k))^2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx'.le, Real.sq_sqrt (by positivity), C.l_sq,
        C.l_sq, ← C.hS k]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp this
  rw [r1]
  unfold hK
  rw [C.hr k, div_eq_div_iff (by positivity) hl.ne']
  have r3 : γ^(k+1) * ((1-γ^(k+1))/γ) = γ^k*(1-γ^(k+1)) := by
    rw [pow_succ]; field_simp
  linear_combination (√(x (k+1)) * (1 - x (k+1)) * ((1 - cK P x k) * √((1 - x k)/x k)) * lK P x k) * r3
    + (γ^k*(1-γ^(k+1)) * (1 - x (k+1)) * (1 - cK P x k)) * r2

/-- **The way back**, for every `T ≥ 1`: prior precision `1/P_T`, final precision `1/P_0`. -/
theorem equilibrium (hγ0 : 0 < γ) (hγ1 : γ < 1) {T : ℕ} (hT : 1 ≤ T) :
    ∃ E : LinearEquilibrium T (1/P T) 1 1 (1/4) (1/2) γ, E.τ T = 1/P 0 := by
  have hsub : ∀ t, 1 ≤ t → t ≤ T → T - (t-1) = (T-t)+1 := fun t h1 h2 => by omega
  refine ⟨{
    hT := hT
    hτθ := one_div_pos.mpr (C.hP T), hτu := one_pos, hτε := one_pos, hρ := by norm_num
    hμ_pos := by norm_num, hμ_le := by norm_num, hγ_pos := hγ0, hγ_lt := hγ1
    τ := fun t => 1/P (T-t)
    lam := fun t => lK P x (T-t)
    a := fun t => aK P x (T-t)
    α := fun t => 2*AK P x (T-t) - aK P x (T-t)
    A := fun t => AK P x (T-t)
    h := fun t => hK γ P x (T-t)
    hτ0 := by simp
    hA_eq := fun t _ _ => by ring
    hτ_rec := ?_, hlameq := ?_, ha_eq := ?_, hα_T := ?_, hα_lt := ?_
    hh_T := ?_
    hh_rec := ?_, hSOC := ?_ }, by simp⟩
  · intro t h1 h2
    rw [hsub t h1 h2, C.A_sq, ← C.hS (T-t)]
    have := C.hP (T-t+1)
    have hs : 0 < 1 - x (T-t) := sub_pos.mpr (C.hx1 _)
    field_simp; ring
  · intro t _ _
    have h1 := C.l_pos (T-t); have h2 := C.hP (T-t)
    have h3 := C.l_sq (T-t)
    unfold AK
    field_simp
    linarith
  · intro t h1 h2
    rw [hsub t h1 h2]
    have e : (1:ℝ)⁻¹ + (1/P (T-t+1))⁻¹ - (1/P (T-t))⁻¹ = 1 + x (T-t) * P (T-t+1) := by
      rw [one_div, one_div, inv_inv, inv_inv, inv_one]; linarith [C.hS (T-t)]
    rw [e]
    have := mul_pos (C.hx0 (T-t)) (C.hP (T-t+1))
    unfold aK; field_simp
  · simp only [Nat.sub_self]
    have := C.lA 0; have := BChain.la (P := P) (x := x) 0; have := C.h0
    linarith
  · intro t h1 h2
    generalize T-t = k
    have hl := C.l_pos k
    have hs : 0 < 1 - x k := sub_pos.mpr (C.hx1 k)
    have hc : 0 < 1 - cK P x k := sub_pos.mpr (C.hc k)
    have hG : 0 < γ^k := pow_pos hγ0 k
    have e := C.lh hγ0 hγ1 k
    have e1 : γ^k - (1-γ^k)*(1/2)*lK P x k*hK γ P x k = γ^k*(1 - cK P x k)/(2*(1 - x k)) := by
      rw [e]; field_simp; ring
    have e2 : γ^k - 2*(1-γ^k)*(1/2)*lK P x k*hK γ P x k = γ^k*(x k - cK P x k)/(1 - x k) := by
      have : 2*(1-γ^k)*(1/2)*lK P x k*hK γ P x k = 2*((1-γ^k)*(1/2)*lK P x k*hK γ P x k) := by ring
      rw [this, e]; field_simp; ring
    have e3 : (1 - (1 - 1/2)*lK P x k*aK P x k) = 1 - cK P x k := by rw [← BChain.la (P := P) (x := x) k]; ring
    have e4 : 2*AK P x k - aK P x k = 2*(x k - cK P x k)/lK P x k := by
      rw [eq_div_iff hl.ne']; linear_combination 2*C.lA k - 2*BChain.la (P := P) (x := x) k
    rw [e1, e2, e3, e4]
    field_simp
  · simp only [Nat.sub_self]
    unfold hK; simp
  · intro t h1 h2
    rw [hsub t (by omega) h2, C.h_rec hγ0 hγ1, C.lA]
  · intro t _ _
    generalize T-t = k
    have hl := C.l_pos k
    have hs : 0 < 1 - x k := sub_pos.mpr (C.hx1 k)
    have hc : 0 < 1 - cK P x k := sub_pos.mpr (C.hc k)
    have hG : 0 < γ^k := pow_pos hγ0 k
    have e1 : γ^k - (1-γ^k)*(1/2)*lK P x k*hK γ P x k = γ^k*(1 - cK P x k)/(2*(1 - x k)) := by
      rw [C.lh hγ0 hγ1 k]; field_simp; ring
    rw [e1]; positivity

end BChain
end MVT2
#print axioms MVT2.BChain.equilibrium
