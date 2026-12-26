import MV.TAllTwoChain

/-! T3_ALL.md, Steps 3 to 5: the estimates. `V = U²`, `U ≥ 10⁴`. -/

noncomputable section

namespace MVT2

/-- `p_0` is close to 1. -/
lemma est_p0 {v : ℝ} (hv : 1 ≤ v) (hP : 10^8 ≤ nP v 0) :
    999/1000 ≤ pR v 0 ∧ pR v 0 ≤ 1 := by
  obtain ⟨h0, h1, h2, h3, hc0, hc1, -, hD⟩ := round_facts hv le_rfl
  rw [mul_zero] at hD
  set x := XX v 0
  set c := cR v 0 with hc
  set n := nP v 0
  have hs : 0 < 1-x := by linarith
  have hx : 1/2 ≤ x := by linarith
  have hw : 0 < x*n := by positivity
  have e1 : c*(1+x*n) = 2*√(x*v) := by
    change 2*√(x*v)/(1+x*n)*(1+x*n) = _
    field_simp
  have e2 : (c*(1+x*n))^2 = 4*(x*v) := by rw [e1, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have e3 : c^2*(x*n)^2 ≤ 4*(x*n) := by
    calc c^2*(x*n)^2 = (c*(x*n))^2 := by ring
      _ ≤ (c*(1+x*n))^2 := pow_le_pow_left₀ (by positivity) (by gcongr; linarith) 2
      _ = 4*(x*v) := e2
      _ ≤ 4*(x*n) := by gcongr
  have e4 : c^2*(x*n) ≤ 4 := by
    refine le_of_mul_le_mul_right ?_ hw
    linarith
  have e5 : 1/2*10^8 ≤ x*n := by gcongr
  have e6 : c^2 ≤ (3/10^4)^2 := by
    have := mul_le_mul_of_nonneg_left e5 (sq_nonneg c)
    norm_num at this ⊢; linarith
  have e7 : c ≤ 3/10^4 := (abs_le_of_sq_le_sq' e6 (by norm_num)).2
  have hr : (1-x)/x ≤ 1 := by rw [div_le_one h0]; linarith
  have hr2 : (1-c)^2 ≤ (1-x)/x := by
    rw [le_div_iff₀ h0]
    have : 1-x = (1-c)/2 := by linarith
    have hx' : x = (1+c)/2 := by linarith
    rw [this, hx']
    nlinarith [mul_nonneg (mul_nonneg hc0 hc0) (sub_nonneg.mpr hc1.le)]
  have s1 : √((1-x)/x) ≤ 1 := Real.sqrt_le_one.mpr hr
  have s2 : 1-c ≤ √((1-x)/x) := Real.le_sqrt_of_sq_le hr2
  have s0 := Real.sqrt_nonneg ((1-x)/x)
  constructor
  · change 999/1000 ≤ (1-c)*√((1-x)/x)
    calc (999/1000:ℝ) ≤ (1-3/10^4)*(1-3/10^4) := by norm_num
      _ ≤ (1-c)*(1-c) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left s2 (by linarith)
  · change (1-c)*√((1-x)/x) ≤ 1
    have := mul_le_mul (show 1-c ≤ 1 by linarith) s1 s0 (by norm_num)
    linarith

/-- `ψ(1/(1+V); V)` is about `2U`. -/
lemma est_G {U : ℝ} (hU : 10^4 ≤ U) :
    2*U ≤ psi (U^2) (1/(1+U^2)) ∧ psi (U^2) (1/(1+U^2)) ≤ 2001/1000*U := by
  have hU0 : 0 < U := by linarith [show (0:ℝ) < 10^4 by norm_num]
  have hV : 0 < 1+U^2 := by positivity
  set R := √(1+U^2) with hR
  have hR0 : 0 < R := Real.sqrt_pos.mpr hV
  have hR2 : R^2 = 1+U^2 := Real.sq_sqrt hV.le
  have r1 : U ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : R ≤ U + 1/10^4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : 1 ≤ 2*U*(1/10^4) := by linarith
    nlinarith
  have e : psi (U^2) (1/(1+U^2)) = R - R/U^2 + (1+U^2)/U := by
    unfold psi
    rw [Real.sqrt_div' _ hV.le, Real.sqrt_one, Real.sqrt_sq hU0.le, ← hR]
    have a1 : 1/(1/R) = R := by field_simp
    have a2 : 1/R/(1-1/(1+U^2)) = R/U^2 := by
      rw [← hR2]
      have : R^2-1 = U^2 := by linarith
      have h3 : 1-1/R^2 = U^2/R^2 := by rw [← this]; field_simp
      rw [h3]; field_simp
    have a3 : 2*U/(1+(U^2-1)*(1/(1+U^2))) = (1+U^2)/U := by
      have : 1+(U^2-1)*(1/(1+U^2)) = 2*U^2/(1+U^2) := by field_simp; ring
      rw [this]; field_simp
    rw [a1, a2, a3]
  have b1 : (1+U^2)/U = U + 1/U := by field_simp; ring
  have b2 : 1/U ≤ 1/10^4 := one_div_le_one_div_of_le (by norm_num) hU
  have b3 : R/U^2 ≤ 1/U + (R-U) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1/U+(R-U))*U^2 = U+(R-U)*U^2 := by field_simp
    rw [this]
    have : 1 ≤ U^2 := one_le_pow₀ (by linarith [show (1:ℝ) ≤ 10^4 by norm_num])
    nlinarith [sub_nonneg.mpr r1]
  have b4 : 0 ≤ R/U^2 := by positivity
  rw [e, b1]
  constructor <;> linarith

/-- Step 4: the jump of round 2 at `v_1`. -/
lemma est_jump {U G : ℝ} (hU : 10^4 ≤ U) (hG0 : 2*U ≤ G) (hG : G ≤ 201/100*U) {q : ℝ}
    (hx : XX (U^2) q = 1/(1+U^2)) :
    (1 + 1/(1+G))*(G*pR (U^2) q) < 4/3 := by
  have hU0 : 0 < U := by linarith [show (0:ℝ) < 10^4 by norm_num]
  have hV : 0 < 1+U^2 := by positivity
  have hn : nP (U^2) q = 1+U^2 := by unfold nP; rw [hx]; field_simp; ring
  have hc : cR (U^2) q = √(U^2/(1+U^2)) := by
    unfold cR; rw [hn, hx]
    have : 1/(1+U^2)*U^2 = U^2/(1+U^2) := by ring
    rw [this]; field_simp; norm_num
  have c1 : 2*U^2/(1+2*U^2) ≤ cR (U^2) q := by
    rw [hc]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hV]
    nlinarith [sq_nonneg U]
  have c2 : 1 - cR (U^2) q ≤ 1/(1+2*U^2) := by
    have : 1/(1+2*U^2) = 1 - 2*U^2/(1+2*U^2) := by field_simp; ring
    linarith
  have hr : √((1-XX (U^2) q)/XX (U^2) q) = U := by
    rw [hx]
    have : (1-1/(1+U^2))/(1/(1+U^2)) = U^2 := by field_simp; ring
    rw [this, Real.sqrt_sq hU0.le]
  have hp : pR (U^2) q ≤ 1/(2*U) := by
    unfold pR; rw [hr]
    calc _ ≤ 1/(1+2*U^2)*U := by gcongr
      _ ≤ 1/(2*U) := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hG1 : 0 < G := by linarith
  have h1 : G*pR (U^2) q ≤ 201/200 := by
    calc G*pR (U^2) q ≤ (201/100*U)*(1/(2*U)) := by
          have := mul_le_mul_of_nonneg_left hp hG1.le
          exact this.trans (by gcongr)
      _ = _ := by field_simp; norm_num
  have h2 : 1/(1+G) ≤ 1/10^4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 0 ≤ 1/(1+G) := by positivity
  calc (1 + 1/(1+G))*(G*pR (U^2) q) ≤ (1+1/(1+G))*(201/200) := by gcongr
    _ ≤ (1+1/10^4)*(201/200) := by gcongr
    _ < _ := by norm_num

lemma est_quarter {P q : ℝ} (hP : 1 ≤ P) (hq : 0 ≤ q) (h : q < 4/3) : 1/4 < XX P q := by
  refine (lt_XX hP hq ⟨by norm_num, by norm_num⟩).mpr (h.trans_le ?_)
  have hP' : 0 ≤ P-1 := by linarith
  have s : √(1/4:ℝ) = 1/2 := by
    rw [show (1/4:ℝ) = (1/2)^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have : 0 ≤ 2*√P/(1+(P-1)*(1/4)) := by positivity
  unfold psi; rw [s]; norm_num at this ⊢; linarith

/-- Step 5, round 1 at `v_2`: `P_1 = (5/4) V`. -/
lemma est_first {U q : ℝ} (hU : 10^4 ≤ U) (hq0 : 1998/1000*U ≤ q) (hq : q ≤ 201/100*U) :
    U/226 ≤ pR (5/4*U^2) q ∧ nP (5/4*U^2) q ≤ 5/4*U^2 + 2 := by
  have hU0 : 0 < U := by linarith [show (0:ℝ) < 10^4 by norm_num]
  have hV : (10^4)^2 ≤ U^2 := pow_le_pow_left₀ (by norm_num) hU 2
  norm_num at hV
  set V2 := 5/4*U^2 with hV2
  have hP : 1 ≤ V2 := by linarith
  have hqn : 0 ≤ q := by linarith
  obtain ⟨h0, h1, h2, h3, hc0, hc1, -, -⟩ := round_facts hP hqn
  have hsm := round_small hP hqn
  set W := √V2 with hW
  have hW2 : W^2 = V2 := Real.sq_sqrt (by linarith)
  have hWU : 1118/1000*U ≤ W := Real.le_sqrt_of_sq_le (by rw [hV2]; nlinarith [sq_nonneg U])
  have hW0 : 0 < W := by linarith
  -- from below
  have hy : 121/100/V2 < XX V2 q := by
    have y1 : 121/100/V2 ≤ 1/1000 := by rw [div_le_iff₀ (by linarith)]; linarith
    have y0 : 0 < 121/100/V2 := by positivity
    refine (lt_XX hP hqn ⟨y0, by linarith⟩).mpr ?_
    have s : √(121/100/V2) = 11/10/W := by
      rw [← hW2, show 121/100/W^2 = (11/10/W)^2 by ring]; exact Real.sqrt_sq (by positivity)
    have t1 : 1/√(121/100/V2) = 10/11*W := by rw [s]; field_simp
    have t2 : √(121/100/V2)/(1-121/100/V2) ≤ 1/100 := by
      rw [div_le_iff₀ (by linarith), s, div_le_iff₀ hW0]
      nlinarith
    have t3 : 200/221*W ≤ 2*W/(1+(V2-1)*(121/100/V2)) := by
      have d : (V2-1)*(121/100/V2) ≤ 121/100 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      have d0 : 0 ≤ (V2-1)*(121/100/V2) := mul_nonneg (by linarith) y0.le
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    unfold psi
    rw [t1, ← hW]
    linarith
  have hxV : XX V2 q * U^2 ≤ 101/100 := by
    have a := pow_le_pow_left₀ (by positivity) hq0 2
    have := mul_le_mul_of_nonneg_right a h0.le
    nlinarith [mul_pos h0 (pow_pos hU0 2)]
  set x := XX V2 q
  set n := nP V2 q
  have hx2 : x ≤ 1/10^6 := by
    have := mul_le_mul_of_nonneg_left hV h0.le
    norm_num; linarith
  -- `c ≤ 220/221`
  have hw : 121/100 ≤ x*n := by
    have := (div_lt_iff₀ (by linarith)).mp hy
    have := mul_le_mul_of_nonneg_left h3 h0.le
    linarith
  have hc : cR V2 q ≤ 220/221 := by
    have r1 : √(x*V2) ≤ √(x*n) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 h0.le)
    have r2 : 11/10 ≤ √(x*n) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have r3 := Real.sq_sqrt (show 0 ≤ x*n by linarith)
    change 2*√(x*V2)/(1+x*n) ≤ _
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr r2) (show 0 ≤ 220*√(x*n)-200 by linarith)]
  constructor
  · have r : 98/100*U ≤ √((1-x)/x) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ h0]
      nlinarith
    change _ ≤ (1 - cR V2 q)*√((1-x)/x)
    calc U/226 ≤ (1/221)*(98/100*U) := by linarith
      _ ≤ _ := by gcongr; linarith
  · have hs : 0 < 1-x := by linarith
    refine le_of_mul_le_mul_right ?_ hs
    rw [h2, hV2]
    nlinarith

/-- Step 5, a round `k ≥ 2` at `v_2`. -/
lemma est_later {U P q : ℝ} (hU : 10^4 ≤ U) (hP : 1 ≤ P) (hP2 : P + 1 ≤ 13/10*U^2)
    (hq : U^2/113 ≤ q) : U^2/454 ≤ pR P q ∧ nP P q ≤ P + 1 := by
  have hU0 : 0 < U := by linarith [show (0:ℝ) < 10^4 by norm_num]
  have hV : (10^4)^2 ≤ U^2 := pow_le_pow_left₀ (by norm_num) hU 2
  norm_num at hV
  have hqn : 0 ≤ q := le_trans (by positivity) hq
  obtain ⟨h0, h1, h2, h3, hc0, hc1, -, -⟩ := round_facts hP hqn
  have hsm := round_small hP hqn
  set x := XX P q
  set n := nP P q
  set V := U^2
  have hxV : x*V^2 ≤ 51076 := by
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2) h0.le
    have : (V/113)^2*x = x*V^2/12769 := by ring
    linarith
  have hxV1 : x*V ≤ 51076/10^8 := by
    have := mul_le_mul_of_nonneg_left hV (show 0 ≤ x*V by positivity)
    norm_num; linarith
  have hx1 : x ≤ 1/1000 := by
    have := mul_le_mul_of_nonneg_left hV h0.le
    norm_num at hxV1 ⊢; linarith
  have hxP : x*(P+1) ≤ 1/16 := by
    have := mul_le_mul_of_nonneg_left hP2 h0.le
    norm_num at hxV1; linarith
  constructor
  · have hc : cR P q ≤ 1/2 := by
      have r : √(x*P) ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have hd : 0 ≤ x*n := mul_nonneg h0.le (by linarith)
      change 2*√(x*P)/(1+x*n) ≤ _
      rw [div_le_iff₀ (by linarith)]
      linarith
    have r : V/227 ≤ √((1-x)/x) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ h0]
      have : (V/227)^2*x = x*V^2/51529 := by ring
      linarith
    change _ ≤ (1 - cR P q)*√((1-x)/x)
    calc V/454 = (1/2)*(V/227) := by ring
      _ ≤ _ := by gcongr; linarith
  · have hs : 0 < 1-x := by linarith
    refine le_of_mul_le_mul_right ?_ hs
    rw [h2]
    linarith

end MVT2
#print axioms MVT2.est_first
#print axioms MVT2.est_later
#print axioms MVT2.est_jump
#print axioms MVT2.est_p0
