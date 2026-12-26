import MV.T2

/-!
Bounds for `c`, `z`, `H` and `Phi` by rational numbers.
-/

namespace MVT2

variable {N e y : ℝ}

lemma cc_le_of (hN : 0 ≤ N) (he : 0 < e) (hy0 : 0 < y) (hy1 : y < 1) {b : ℝ} (hb : 0 ≤ b)
    (h : N^2*(y*(1-y)) ≤ b^2*(1+e*y)^2) : cc N e y ≤ b := by
  have h1 := cc_sq (N := N) he hy0 hy1
  have h3 : 0 < (1+e*y)^2 := by positivity
  rw [← h1] at h
  exact (pow_le_pow_iff_left₀ (cc_nonneg hN he hy0) hb two_ne_zero).mp (le_of_mul_le_mul_right h h3)

lemma le_cc_of (hN : 0 ≤ N) (he : 0 < e) (hy0 : 0 < y) (hy1 : y < 1) {b : ℝ} (hb : 0 ≤ b)
    (h : b^2*(1+e*y)^2 ≤ N^2*(y*(1-y))) : b ≤ cc N e y := by
  have h1 := cc_sq (N := N) he hy0 hy1
  have h3 : 0 < (1+e*y)^2 := by positivity
  rw [← h1] at h
  exact (pow_le_pow_iff_left₀ hb (cc_nonneg hN he hy0) two_ne_zero).mp (le_of_mul_le_mul_right h h3)

lemma zz_le_of (hN : 0 ≤ N) (he : 0 < e) (hy1 : y < 1) {z : ℝ} (hz0 : 1/2 ≤ z) (hz1 : z ≤ 1)
    (h : N^2*((1-y)*(z*(1-z))) ≤ ((2*z-1)*(1+e*(1-y)*z))^2) : zz N e y ≤ z := by
  obtain ⟨h1, h2, h3⟩ := zz_spec hN he hy1
  have hs : 0 < 1-y := by linarith
  have hW : 0 ≤ (1-y)*(z*(1-z)) :=
    mul_nonneg hs.le (mul_nonneg (by linarith) (by linarith))
  have hz : 0 < z := by linarith
  have hp : 0 ≤ (2*z-1)*(1+e*(1-y)*z) := mul_nonneg (by linarith) (by positivity)
  have : 0 ≤ ff N e y z := by
    unfold ff
    have : N*√((1-y)*(z*(1-z))) ≤ (2*z-1)*(1+e*(1-y)*z) := by
      apply (pow_le_pow_iff_left₀ (by positivity) hp two_ne_zero).mp
      rw [mul_pow, Real.sq_sqrt hW]; exact h
    linarith
  by_contra hh
  have := ff_strictMono hN he hy1 hz0 (not_le.mp hh) h2.le
  linarith

lemma le_zz_of (hN : 0 ≤ N) (he : 0 < e) (hy1 : y < 1) {z : ℝ} (hz0 : 1/2 ≤ z) (hz1 : z ≤ 1)
    (h : ((2*z-1)*(1+e*(1-y)*z))^2 ≤ N^2*((1-y)*(z*(1-z)))) : z ≤ zz N e y := by
  obtain ⟨h1, h2, h3⟩ := zz_spec hN he hy1
  have hs : 0 < 1-y := by linarith
  have hW : 0 ≤ (1-y)*(z*(1-z)) :=
    mul_nonneg hs.le (mul_nonneg (by linarith) (by linarith))
  have hz : 0 < z := by linarith
  have hp : 0 ≤ (2*z-1)*(1+e*(1-y)*z) := mul_nonneg (by linarith) (by positivity)
  have : ff N e y z ≤ 0 := by
    unfold ff
    have : (2*z-1)*(1+e*(1-y)*z) ≤ N*√((1-y)*(z*(1-z))) := by
      apply (pow_le_pow_iff_left₀ hp (by positivity) two_ne_zero).mp
      rw [mul_pow N, Real.sq_sqrt hW]; exact h
    linarith
  by_contra hh
  have := ff_strictMono hN he hy1 h1 (not_le.mp hh) hz1
  linarith

/-- `Phi > 0` from a lower bound `c₀` of `c`, a lower bound `z₀` of `z`, an upper bound `H₀`
of `H`. -/
lemma Phi_pos_of (hN : 0 ≤ N) (he : 0 < e) (hy0 : 0 < y) (hy1 : y < 1) {g c₀ z₀ H₀ : ℝ}
    (hg : 0 < g) (hc0 : 0 ≤ c₀) (hz0 : 1/2 ≤ z₀) (hz1 : z₀ ≤ 1) (hH0 : 0 ≤ H₀)
    (h1 : c₀^2*(1+e*y)^2 ≤ N^2*(y*(1-y)))
    (h2 : ((2*z₀-1)*(1+e*(1-y)*z₀))^2 ≤ N^2*((1-y)*(z₀*(1-z₀))))
    (h3 : y*(1-z₀)^3 ≤ H₀^2*z₀)
    (h4 : 2*(1-y)*H₀ < g*(1+c₀-2*y)) : 0 < Phi N e g y := by
  have a1 := le_cc_of hN he hy0 hy1 hc0 h1
  have a2 := le_zz_of hN he hy1 hz0 hz1 h2
  obtain ⟨b1, b2, -⟩ := zz_spec hN he hy1
  have a3 : HH N e y ≤ H₀ := by
    unfold HH
    rw [Real.sqrt_le_left hH0, div_le_iff₀ (by linarith)]
    calc y*(1-zz N e y)^3 ≤ y*(1-z₀)^3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) hy0.le
      _ ≤ H₀^2*z₀ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
  have a4 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ 2*(1-y))
  have a5 := mul_le_mul_of_nonneg_left (by linarith : 1+c₀-2*y ≤ 1+cc N e y-2*y) hg.le
  unfold Phi; linarith

lemma Phi_neg_of (hN : 0 ≤ N) (he : 0 < e) (hy0 : 0 < y) (hy1 : y < 1) {g c₀ z₀ H₀ : ℝ}
    (hg : 0 < g) (hc0 : 0 ≤ c₀) (hz0 : 1/2 ≤ z₀) (hz1 : z₀ ≤ 1) (_hH0 : 0 ≤ H₀)
    (h1 : N^2*(y*(1-y)) ≤ c₀^2*(1+e*y)^2)
    (h2 : N^2*((1-y)*(z₀*(1-z₀))) ≤ ((2*z₀-1)*(1+e*(1-y)*z₀))^2)
    (h3 : H₀^2*z₀ ≤ y*(1-z₀)^3)
    (h4 : g*(1+c₀-2*y) < 2*(1-y)*H₀) : Phi N e g y < 0 := by
  have a1 := cc_le_of hN he hy0 hy1 hc0 h1
  have a2 := zz_le_of hN he hy1 hz0 hz1 h2
  obtain ⟨b1, b2, -⟩ := zz_spec hN he hy1
  have a3 : H₀ ≤ HH N e y := by
    unfold HH
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by linarith)]
    calc H₀^2*zz N e y ≤ H₀^2*z₀ := mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
      _ ≤ y*(1-z₀)^3 := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) hy0.le
  have a4 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ 2*(1-y))
  have a5 := mul_le_mul_of_nonneg_left (by linarith : 1+cc N e y-2*y ≤ 1+c₀-2*y) hg.le
  unfold Phi; linarith

end MVT2
