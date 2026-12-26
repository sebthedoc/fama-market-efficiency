import Mathlib

/-! Theorem 1 of T3.md, part 2: the inequalities, in real numbers only. -/

namespace MVT2

/-- `N² x (1-x) < 1.21` from `c < 1`. -/
lemma none_c {M e x c : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1/10) (hx0 : 0 < x) (hx1 : x < 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hc : c^2*(1+e*x)^2 = M*(x*(1-x))) : M*(x*(1-x)) < 121/100 := by
  have h1 : 1+e*x ≤ 11/10 := by nlinarith
  have h0 : 0 < 1+e*x := by positivity
  have h2 : (1+e*x)^2 ≤ (11/10)^2 := pow_le_pow_left₀ h0.le h1 2
  have h3 : c^2 < 1 := pow_lt_one₀ hc0 hc1 two_ne_zero
  rw [← hc]
  have h4 := mul_pos (sub_pos.mpr h3) (pow_pos h0 2)
  linarith

/-- Step 1 (a): a jump is small while `N² ≥ 100`. `G = 1 - γ_t`. -/
lemma none_small {M e x c x' c' γ G : ℝ} (hM : 100 ≤ M) (he0 : 0 ≤ e) (he : e ≤ 1/10)
    (hx0 : 0 < x) (hx1 : x < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc : c^2*(1+e*x)^2 = M*(x*(1-x))) (hD : 0 < 1-2*x+c)
    (hx0' : 0 < x') (hx1' : x' < 1) (hx' : x' ≤ (1+c')/2)
    (hc' : c'^2*(1+e*(1-x)*x')^2 = M*(1-x)*(x'*(1-x')))
    (hγ0 : 0 < γ) (hγ : γ ≤ 1/10) (hG : 9/10 ≤ G)
    (hr : x*(1-x)^2*(1-x')*(1-c')^2*G^2 = γ^2*x'*(1-2*x+c)^2) : M*x < 242/100 := by
  have h1 := none_c he0 he hx0 hx1 hc0 hc1 hc
  have hs : 0 < 1-x := by linarith
  have hs' : 0 < 1-x' := by linarith
  by_contra hcon
  push Not at hcon
  have hx2 : 1/2 < x := by
    by_contra h; push Not at h
    have := mul_le_mul hcon (show 1/2 ≤ 1-x by linarith) (by norm_num) (by positivity)
    linarith
  have hM0 : M*(1-x) < 242/100 := by
    by_contra h; push Not at h
    have := mul_le_mul h hx2.le (by norm_num) (by positivity)
    linarith
  have hs1 : 1-x ≤ 242/10000 := by
    have := mul_le_mul_of_nonneg_right hM hs.le
    linarith
  have hMs : M*(1-x) ≤ 1241/1000 := by
    by_contra h; push Not at h
    have := mul_le_mul h.le (show 9758/10000 ≤ x by linarith) (by norm_num) (by positivity)
    linarith
  have hc2 : c'^2 ≤ 31025/100000 := by
    have a1 : 1 ≤ (1+e*(1-x)*x')^2 := one_le_pow₀ (by
      have : 0 ≤ e*(1-x)*x' := by positivity
      linarith)
    have a2 : c'^2 ≤ c'^2*(1+e*(1-x)*x')^2 := le_mul_of_one_le_right (sq_nonneg _) a1
    have a3 : x'*(1-x') ≤ 1/4 := by nlinarith [sq_nonneg (2*x'-1)]
    have a4 := mul_le_mul hMs a3 (by positivity) (by norm_num)
    linarith
  have hc3 : c' ≤ 5571/10000 := abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  have hD2 : (1-2*x+c)^2 ≤ (2*(1-x))^2 := pow_le_pow_left₀ hD.le (by linarith) 2
  have b1 : x*(1-x')*(1-c')^2*G^2 ≤ 4*γ^2*x' := by
    refine le_of_mul_le_mul_left ?_ (show 0 < (1-x)^2 by positivity)
    have := mul_le_mul_of_nonneg_left hD2 (show 0 ≤ γ^2*x' by positivity)
    linarith
  have b2 : (9757/10000:ℝ)*(2214/10000)*(4429/10000)^2*(9/10)^2 ≤ x*(1-x')*(1-c')^2*G^2 := by
    gcongr <;> linarith
  have b3 : 4*γ^2*x' ≤ 4*(1/10)^2*(7786/10000) := by
    gcongr; linarith
  norm_num at b2 b3
  linarith

/-- Step 1 (c), (d), (e): the last two rounds. `P = N_T²`. -/
lemma none_last {P x c x' c' γ G : ℝ} (hP : 100 ≤ P) (hPγ : 25 ≤ γ*P^2)
    (hx0 : 0 < x) (hx1 : x < 1) (hx : P*x < 242/100) (hc0 : 0 ≤ c)
    (hx' : x' = (1+c')/2) (hc0' : 0 ≤ c') (hc1' : c' < 1) (hs : P*(x'*(1-x')) < 121/100)
    (hγ0 : 0 < γ) (hG0 : 0 ≤ G) (hG : G ≤ 1)
    (hr : x*(1-x)^2*(1-x')*(1-c')^2*G^2 = γ^2*x'*(1-2*x+c)^2) : False := by
  have hP0 : 0 < P := by linarith
  have hd : 1-c' = 2*(1-x') := by linarith
  have hd0 : 0 < 1-x' := by linarith
  have hx2 : 1/2 ≤ x' := by linarith
  have hx3 : x < 242/10000 := by nlinarith
  have hs2 : P*(1-x') ≤ 242/100 := by nlinarith [mul_pos hP0 hd0]
  have h1 : γ^2*(1/2)*(9516/10000)^2 ≤ γ^2*x'*(1-2*x+c)^2 := by
    gcongr; linarith
  have h2 : x*(1-x)^2*(1-x')*(1-c')^2*G^2 ≤ 4*(x*(1-x')^3) := by
    rw [hd]
    have a1 : (1-x)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have a2 : G^2 ≤ 1 := pow_le_one₀ hG0 hG
    have a3 : (1-x)^2*G^2 ≤ 1 := by
      have := mul_le_mul a1 a2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      linarith
    have := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 4*(x*(1-x')^3) by positivity)
    linarith
  have h3 : (P*x)*(P*(1-x'))^3 ≤ (242/100)*(242/100)^3 := by gcongr
  have h4 : (25:ℝ)^2 ≤ (γ*P^2)^2 := pow_le_pow_left₀ (by norm_num) hPγ 2
  have h5 : γ^2*(1/2)*(9516/10000)^2 ≤ 4*(x*(1-x')^3) := by linarith
  have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ P^4 by positivity)
  norm_num at h3 h4 h6
  linarith

end MVT2
#print axioms MVT2.none_small
#print axioms MVT2.none_last
