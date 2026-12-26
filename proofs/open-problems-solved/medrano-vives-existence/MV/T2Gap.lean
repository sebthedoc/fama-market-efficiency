import Mathlib

/-! Step 4 of T2.md: at the two points where `c = 1`, `H² = x (1-z)³/z` is smaller at the first. -/

namespace MVT2

/-- The two roots of `c = 1`: `w = K x/(1-x)` at one is the inverse of `w` at the other. -/
lemma gap_roots {N e xa xb : ℝ} (hN : 0 < N) (hab : xa < xb)
    (hca : (1+e*xa)^2 = N^2 * (xa*(1-xa))) (hcb : (1+e*xb)^2 = N^2 * (xb*(1-xb))) :
    (1+e)^2 * (xa*xb) = (1-xa)*(1-xb) := by
  have h : N^2 * ((xb-xa) * ((1+e)^2 * (xa*xb) - (1-xa)*(1-xb))) = 0 := by
    linear_combination (-(1+e*xb)^2) * hca + (1+e*xa)^2 * hcb
  have h1 := (mul_eq_zero.mp h).resolve_left (by positivity)
  linarith [(mul_eq_zero.mp h1).resolve_left (by linarith)]

lemma gap_identity (K v : ℝ) :
    (K+v)^2*(1+K^2*v) - (1+K*v)^2*(K^2+v) = v*(1-v)*(K-1)^3*(K+1) := by ring

lemma gap_poly {K v : ℝ} (hK : 1 < K) (hv0 : 0 < v) (hv1 : v < 1) :
    v^4*(K^2+v)^6*(1+K*v)^4 ≤ (1+K^2*v)^6*(K+v)^4 := by
  have hK0 : 0 < K := by linarith
  have h1 : v*(K^2+v) ≤ 1+K^2*v := by nlinarith
  have h2 : (1+K*v)^2*(K^2+v) ≤ (K+v)^2*(1+K^2*v) := by
    have : 0 ≤ v*(1-v)*(K-1)^3*(K+1) := by
      have := sub_pos.mpr hv1; have := sub_pos.mpr hK; positivity
    linarith [gap_identity K v]
  have h3 : (v*(K^2+v))^2 ≤ (1+K^2*v)^2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 := mul_le_mul h3 h2 (by positivity) (by positivity)
  calc v^4*(K^2+v)^6*(1+K*v)^4 = ((v*(K^2+v))^2*((1+K*v)^2*(K^2+v)))^2 := by ring
    _ ≤ ((1+K^2*v)^2*((K+v)^2*(1+K^2*v)))^2 := pow_le_pow_left₀ (by positivity) h4 2
    _ = _ := by ring

/-- `x (1+es)⁶/s³` at the two roots. -/
lemma gap_ends {e xa xb : ℝ} (he : 0 < e) (hxa0 : 0 < xa) (hab : xa < xb) (hxb1 : xb < 1)
    (h : (1+e)^2 * (xa*xb) = (1-xa)*(1-xb)) :
    xa*(1+e*(1-xa))^6*(1-xb)^3 ≤ xb*(1+e*(1-xb))^6*(1-xa)^3 := by
  obtain ⟨K, rfl⟩ : ∃ K, e = K - 1 := ⟨1+e, by ring⟩
  have hK : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hsa : 0 < 1 - xa := by linarith
  have hsb : 0 < 1 - xb := by linarith
  have hxb0 : 0 < xb := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = K*xa/(1-xa) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have e1 : v*(1-xa) = K*xa := by rw [hv]; field_simp
  have ea : xa = v/(K+v) := by rw [eq_div_iff (by positivity)]; linarith
  have eb : xb = 1/(1+K*v) := by
    rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ hsa.ne'
    linear_combination (K*xb) * e1 + h
  have hv1 : v < 1 := by
    rw [ea, eb, div_lt_div_iff₀ (by positivity) (by positivity)] at hab
    have : K*(v^2-1) < 0 := by linarith
    nlinarith [neg_of_mul_neg_right this hK0.le]
  have hp := gap_poly hK hv0 hv1
  have l : xa*(1+(K-1)*(1-xa))^6*(1-xb)^3
      = K^3*v^4*(K^2+v)^6 / ((K+v)^7*(1+K*v)^3) := by
    rw [ea, eb]; field_simp; ring
  have r : xb*(1+(K-1)*(1-xb))^6*(1-xa)^3
      = K^3*(1+K^2*v)^6 / ((K+v)^3*(1+K*v)^7) := by
    rw [ea, eb]; field_simp; ring
  rw [l, r, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ K^3*(K+v)^3*(1+K*v)^3 by positivity)
  linarith

/-- The three comparisons put together: `A = (m_a³ z_b²)²`, `B = (m_b³ z_a²)²`. -/
lemma gap_product {xa xb sa sb pa pb Xa Xb A B : ℝ} (hxb : 0 < xb) (hsa : 0 < sa)
    (hsb : 0 < sb) (hxa : 0 < xa) (hpa : 0 < pa) (hpb : 0 < pb) (hXa : 0 < Xa) (hXb : 0 < Xb)
    (hA : 0 ≤ A) (h1 : pa*Xb ≤ Xa*pb) (h2 : A < B)
    (h3 : xa*Xa^6*sb^3 ≤ xb*Xb^6*sa^3) :
    xa*pa^6*sb^3*A < xb*pb^6*sa^3*B := by
  have h1' := pow_le_pow_left₀ (by positivity) h1 6
  have c1 : xa*pa^6*sb^3 ≤ xb*pb^6*sa^3 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < Xa^6*Xb^6 by positivity)
    calc xa*pa^6*sb^3*(Xa^6*Xb^6) = (pa*Xb)^6*(xa*Xa^6*sb^3) := by ring
      _ ≤ (Xa*pb)^6*(xb*Xb^6*sa^3) := mul_le_mul h1' h3 (by positivity) (by positivity)
      _ = _ := by ring
  exact mul_lt_mul' c1 h2 hA (by positivity)

/-- `x d³/z` through the equation for `z`. -/
lemma gap_subst {M x s s' p m z z' d : ℝ} (h : m^2*p^2 = M*(s*(z*d))) :
    x*d^3*z'*(M^3*s^3*s'^3*z^3*z'^3) = x*p^6*s'^3*(m^3*z'^2)^2 := by
  calc _ = x*s'^3*z'^4*(M*(s*(z*d)))^3 := by ring
    _ = _ := by rw [← h]; ring

theorem gap_lt {N e xa xb za zb : ℝ} (hN : 0 < N) (he : 0 < e)
    (hxa0 : 0 < xa) (hab : xa < xb) (hxb1 : xb < 1)
    (hza0 : 1/2 ≤ za) (hza1 : za < 1) (hzb0 : 1/2 ≤ zb) (hzb1 : zb < 1)
    (hca : (1+e*xa)^2 = N^2 * (xa*(1-xa)))
    (hcb : (1+e*xb)^2 = N^2 * (xb*(1-xb)))
    (hza : (2*za-1)^2 * (1+e*(1-xa)*za)^2 = N^2 * ((1-xa)*(za*(1-za))))
    (hzb : (2*zb-1)^2 * (1+e*(1-xb)*zb)^2 = N^2 * ((1-xb)*(zb*(1-zb)))) :
    xa*(1-za)^3/za < xb*(1-zb)^3/zb := by
  have hsa : 0 < 1 - xa := by linarith
  have hsb : 0 < 1 - xb := by linarith
  have hxb0 : 0 < xb := by linarith
  have hda : 0 < 1 - za := by linarith
  have hdb : 0 < 1 - zb := by linarith
  have za0 : 0 < za := by linarith
  have zb0 : 0 < zb := by linarith
  rw [div_lt_div_iff₀ za0 zb0]
  rcases le_or_gt zb za with hz | hz
  · have h1 : (1-za)^3 ≤ (1-zb)^3 := pow_le_pow_left₀ hda.le (by linarith) 3
    have h2 : (1-za)^3*zb ≤ (1-zb)^3*za := mul_le_mul h1 hz zb0.le (by positivity)
    calc xa*(1-za)^3*zb = xa*((1-za)^3*zb) := by ring
      _ < xb*((1-za)^3*zb) := mul_lt_mul_of_pos_right hab (by positivity)
      _ ≤ xb*((1-zb)^3*za) := mul_le_mul_of_nonneg_left h2 hxb0.le
      _ = _ := by ring
  have hends := gap_ends he hxa0 hab hxb1 (gap_roots hN hab hca hcb)
  have hma : 0 ≤ 2*za-1 := by linarith
  have hmb : 0 < 2*zb-1 := by linarith
  -- `(1 + e s_a z_a)(1 + e s_b) ≤ (1 + e s_a)(1 + e s_b z_b)`
  have h1 : (1+e*(1-xa)*za)*(1+e*(1-xb)) ≤ (1+e*(1-xa))*(1+e*(1-xb)*zb) := by
    have a1 : 0 ≤ e*(1-xa)*(zb-za)*(1+e*(1-xb)) := by
      have := sub_pos.mpr hz; positivity
    have a2 : 0 ≤ e*((xb-xa)*(1-zb)) := by
      have := sub_pos.mpr hab; positivity
    linarith
  -- `m³/z²` increases
  have h2 : (2*za-1)^3*zb^2 < (2*zb-1)^3*za^2 := by
    have b1 : (2*za-1)*zb ≤ (2*zb-1)*za := by linarith
    have b2 := pow_le_pow_left₀ (by positivity) b1 2
    have b3 : 0 < ((2*zb-1)*za)^2 := by positivity
    calc (2*za-1)^3*zb^2 = (2*za-1)*((2*za-1)*zb)^2 := by ring
      _ ≤ (2*za-1)*((2*zb-1)*za)^2 := mul_le_mul_of_nonneg_left b2 hma
      _ < (2*zb-1)*((2*zb-1)*za)^2 := mul_lt_mul_of_pos_right (by linarith) b3
      _ = _ := by ring
  have h2' := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
  have c := gap_product hxb0 hsa hsb hxa0 (show 0 < 1+e*(1-xa)*za by positivity)
    (show 0 < 1+e*(1-xb)*zb by positivity) (show 0 < 1+e*(1-xa) by positivity)
    (show 0 < 1+e*(1-xb) by positivity) (sq_nonneg _) h1 h2' hends
  rw [← gap_subst hza, ← gap_subst hzb] at c
  have k : 0 < (N^2)^3*(1-xa)^3*(1-xb)^3*za^3*zb^3 := by positivity
  refine lt_of_mul_lt_mul_right (lt_of_lt_of_eq c ?_) k.le
  ac_rfl

end MVT2
#print axioms MVT2.gap_lt
