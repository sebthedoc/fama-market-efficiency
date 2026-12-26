import Mathlib

/-! Step 3 of T2.md: the inequality `Q > 0`, with its Lemma. -/

namespace MVT2

/-- `r` of T2.md, Step 3, with `m = 2z - 1` and `u = e (1-x) z`. -/
noncomputable def rr (e x z : ℝ) : ℝ :=
  (2*z-1)*(2*z+1) / (1 + (2*z-1)*(2-2*z)*(e*(1-x)*z/(1+e*(1-x)*z)))

/-- `T = (u-1)/(u+1)` of T2.md, Step 3. -/
noncomputable def TT (e x z : ℝ) : ℝ := (e*(1-x)*z-1)/(e*(1-x)*z+1)

/-- `Q` of T2.md, Step 3. -/
noncomputable def QQ (e x z c : ℝ) : ℝ :=
  1 - x + 2*x^2 - c*x + 2*(e*x/(1+e*x))*c*(1-x) - x * rr e x z * TT e x z * (1+c-2*x)

/-- The case `c = 1`, `u > 1`. -/
lemma mono_one {x a r T u : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hu : 1 < u) (hr0 : 0 ≤ r)
    (hr3 : r ≤ 3) (ha : u*x ≤ a*(u*x+(1-x))) (hT : T*(u+1) = u-1)
    (hr : 1/2 ≤ x → x ≤ 3/4 → r ≤ 27/10) :
    0 < 1 - 2*x*(1-x) + 2*a*(1-x) - 2*x*(1-x)*r*T := by
  have hs : 0 < 1 - x := by linarith
  have hT0 : 0 < T := pos_of_mul_pos_left (by rw [hT]; linarith) (by linarith : 0 ≤ u+1)
  have hT1 : T < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hxs : 0 < 1 - 2*x*(1-x) := by nlinarith [sq_nonneg (2*x-1)]
  have hux : 0 < u*x := by positivity
  have ha0 : 0 < a := pos_of_mul_pos_left (hux.trans_le ha) (by positivity)
  rcases lt_or_ge x (1/3) with h3 | h3
  · have h1 : 3*x*T ≤ a := by
      have b1 : u*x + (1-x) ≤ (u+2)/3 := by nlinarith
      have b2 : u*x ≤ a*((u+2)/3) := ha.trans (mul_le_mul_of_nonneg_left b1 ha0.le)
      have b3 : T*(u+2) ≤ u := by nlinarith
      have b4 := mul_le_mul_of_nonneg_left b3 hx0.le
      refine le_of_mul_le_mul_right ?_ (show 0 < u+2 by linarith)
      linarith
    have h2 : x*T*r ≤ x*T*3 := mul_le_mul_of_nonneg_left hr3 (by positivity)
    have h4 : 0 ≤ (1-x)*(a - x*T*r) := mul_nonneg hs.le (by linarith)
    linarith
  · have h1 : T ≤ a := by
      refine le_of_mul_le_mul_right ?_ (show 0 < u*x+(1-x) by positivity)
      refine le_trans ?_ ha
      refine le_of_mul_le_mul_right ?_ (show 0 < u+1 by linarith)
      have e : T*(u*x+(1-x))*(u+1) = (u-1)*(u*x+(1-x)) := by
        linear_combination (u*x+(1-x)) * hT
      rw [e]
      nlinarith
    have hV : 0 ≤ 1 + 2*(1-x) - 2*x*(1-x)*(1+r) := by
      have p : 0 < x*(1-x) := by positivity
      by_cases h : 1/2 ≤ x ∧ x ≤ 3/4
      · have := mul_le_mul_of_nonneg_left (hr h.1 h.2) p.le
        nlinarith [sq_nonneg (x - 47/74)]
      · have h5 := mul_le_mul_of_nonneg_left hr3 p.le
        have h6 : 0 ≤ (2*x-1)*(4*x-3) := by
          rcases lt_or_ge x (1/2) with h7 | h7
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · have : 3/4 < x := by by_contra h8; exact h ⟨h7, not_lt.mp h8⟩
            exact mul_nonneg (by linarith) (by linarith)
        nlinarith
    have h2 := mul_nonneg hs.le (sub_nonneg.mpr h1)
    have h4 := mul_pos (sub_pos.mpr hT1) hxs
    have h5 := mul_nonneg hT0.le hV
    linarith

/-- The case `c = 0`, `u > 1`. -/
lemma mono_zero {x r T : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hr0 : 0 ≤ r) (hr3 : r ≤ 3)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) : 0 < 1 - x + 2*x^2 - x*r*T*(1-2*x) := by
  have h1 : r*T ≤ 3 := by nlinarith
  have h0 : 0 ≤ r*T := by positivity
  rcases lt_or_ge x (1/2) with h | h
  · have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x*(1-2*x) from mul_nonneg hx0.le (by linarith))
    nlinarith [sq_nonneg (4*x-1)]
  · have : 0 ≤ x*(r*T)*(2*x-1) := mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg x]

/-- The Lemma, first half: `m < 0.94`. -/
lemma mono_m {N e x z c : ℝ} (he : 0 < e) (hx0 : 1/2 ≤ x) (hx1 : x ≤ 3/4)
    (hz0 : 1/2 ≤ z) (hz1 : z < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : c^2 * (1+e*x)^2 = N^2 * (x*(1-x)))
    (hz : (2*z-1)^2 * (1+e*(1-x)*z)^2 = N^2 * ((1-x)*(z*(1-z)))) : 2*z-1 < 47/50 := by
  have hs : 0 < 1 - x := by linarith
  have hx : 0 < x := by linarith
  have hz' : 0 < z := by linarith
  have hd : 0 < 1 - z := by linarith
  -- `m² (1+u)² x = c² (1+ex)² z d ≤ (1+ex)² z d`
  have h1 : (2*z-1)^2 * (1+e*(1-x)*z)^2 * x ≤ (1+e*x)^2 * (z*(1-z)) := by
    have e1 : (2*z-1)^2 * (1+e*(1-x)*z)^2 * x = c^2 * ((1+e*x)^2 * (z*(1-z))) := by
      linear_combination x * hz - (z*(1-z)) * hc
    rw [e1]
    have : c^2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (by positivity) this
  -- `(1+u) x ≥ s z (1+ex)`
  have h2 : (1-x)*z*(1+e*x) ≤ (1+e*(1-x)*z)*x := by nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (2*z-1)^2*((1-x)*z)^2 ≤ x*(z*(1-z)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (1+e*x)^2 by positivity)
    have a1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (2*z-1))
    have a2 := mul_le_mul_of_nonneg_left h1 hx.le
    linarith
  have h5 : (2*z-1)^2*(1-x)^2*z ≤ x*(1-z) := by
    refine le_of_mul_le_mul_right ?_ hz'
    linarith
  have h6 : x ≤ 12*(1-x)^2 := by nlinarith
  have h7 : (2*z-1)^2*z ≤ 12*(1-z) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (1-x)^2 by positivity)
    have := mul_le_mul_of_nonneg_right h6 hd.le
    linarith
  by_contra hcon
  push Not at hcon
  have h8 : (47/50:ℝ)^2 ≤ (2*z-1)^2 := pow_le_pow_left₀ (by norm_num) hcon 2
  have h9 := mul_le_mul_of_nonneg_right h8 hz'.le
  linarith

theorem Q_pos {N e x z c : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx0 : 0 < x) (hx1 : x < 1)
    (hz0 : 1/2 ≤ z) (hz1 : z < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hdom : 0 < 1 + c - 2*x)
    (hc : c^2 * (1+e*x)^2 = N^2 * (x*(1-x)))
    (hz : (2*z-1)^2 * (1+e*(1-x)*z)^2 = N^2 * ((1-x)*(z*(1-z)))) :
    0 < QQ e x z c := by
  have hs : 0 < 1 - x := by linarith
  have hz' : 0 < z := by linarith
  have hd : 0 < 1 - z := by linarith
  have hm : 0 ≤ 2*z-1 := by linarith
  have hmd : 0 ≤ (2*z-1)*(2-2*z) := mul_nonneg hm (by linarith)
  have hu0 : 0 < e*(1-x)*z := by positivity
  have hT : TT e x z * (e*(1-x)*z+1) = e*(1-x)*z-1 := by unfold TT; field_simp
  have hf0 : 0 < e*(1-x)*z/(1+e*(1-x)*z) := by positivity
  have hden : 1 ≤ 1 + (2*z-1)*(2-2*z)*(e*(1-x)*z/(1+e*(1-x)*z)) := by
    have := mul_nonneg hmd hf0.le
    linarith
  have hr0 : 0 ≤ rr e x z := by
    unfold rr
    exact div_nonneg (mul_nonneg hm (by linarith)) (by linarith)
  have hr3 : rr e x z ≤ 3 := by
    unfold rr
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have ha0 : 0 < e*x/(1+e*x) := by positivity
  have ha : e*(1-x)*z*x ≤ e*x/(1+e*x)*(e*(1-x)*z*x+(1-x)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : 0 ≤ e*x*(1-x)*(1-z) := by positivity
    linarith
  rcases le_or_gt (e*(1-x)*z) 1 with hu | hu
  · have hT0 : TT e x z ≤ 0 := by
      unfold TT; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h1 : 0 ≤ x * rr e x z * (-TT e x z) * (1+c-2*x) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hdom.le
    have h2 : 0 ≤ 2*(e*x/(1+e*x))*c*(1-x) := by positivity
    have h3 : c*x ≤ x := mul_le_of_le_one_left hx0.le hc1
    unfold QQ
    nlinarith [sq_nonneg (2*x-1)]
  · have hT0 : 0 ≤ TT e x z := by
      unfold TT; exact div_nonneg (by linarith) (by linarith)
    have hT1 : TT e x z ≤ 1 := by
      unfold TT; rw [div_le_one (by linarith)]; linarith
    have q0 := mono_zero hx0 hx1 hr0 hr3 hT0 hT1
    have q1 := mono_one hx0 hx1 hu hr0 hr3 ha hT (fun h1 h2 => by
      have h := mono_m he h1 h2 hz0 hz1 hc0 hc1 hc hz
      have hf : 1/2 ≤ e*(1-x)*z/(1+e*(1-x)*z) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have := mul_le_mul_of_nonneg_left hf hmd
      unfold rr
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
    have e1 : QQ e x z c = (1-c)*(1 - x + 2*x^2 - x*rr e x z*TT e x z*(1-2*x))
        + c*(1 - 2*x*(1-x) + 2*(e*x/(1+e*x))*(1-x) - 2*x*(1-x)*rr e x z*TT e x z) := by
      unfold QQ; ring
    rw [e1]
    rcases hc1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) q0) (mul_nonneg hc0 q1.le)
    · rw [h]; linarith

end MVT2
#print axioms MVT2.Q_pos
