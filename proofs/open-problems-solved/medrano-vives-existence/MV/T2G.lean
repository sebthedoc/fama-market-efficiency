import MV.T2Fun
import MV.T2Mono

/-!
T2.md, Steps 2 and 3: the function `G` rises strictly wherever `c ≤ 1` and `1 + c - 2x > 0`.
-/

open Set Filter Topology

namespace MVT2

/-- `c(x)`, equation (1) of T2.md. -/
noncomputable def cc (N e x : ℝ) : ℝ := N*√(x*(1-x))/(1+e*x)

/-- `H(x)`, equation (3) of T2.md. -/
noncomputable def HH (N e x : ℝ) : ℝ := √(x*(1-zz N e x)^3/zz N e x)

/-- `G(x)`, equation (5) of T2.md. -/
noncomputable def GG (N e x : ℝ) : ℝ := 2*(1-x)*HH N e x/(1+cc N e x-2*x)

lemma cc_nonneg {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx0 : 0 < x) : 0 ≤ cc N e x := by
  unfold cc; positivity

lemma cc_sq {N e x : ℝ} (he : 0 < e) (hx0 : 0 < x) (hx1 : x < 1) :
    (cc N e x)^2*(1+e*x)^2 = N^2*(x*(1-x)) := by
  have h1 : 0 ≤ x*(1-x) := mul_nonneg hx0.le (by linarith)
  have h2 : 0 < 1+e*x := by positivity
  unfold cc
  rw [div_pow, div_mul_cancel₀ _ (by positivity), mul_pow, Real.sq_sqrt h1]

lemma zz_sq {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx1 : x < 1) :
    (2*zz N e x-1)^2*(1+e*(1-x)*zz N e x)^2 =
      N^2*((1-x)*(zz N e x*(1-zz N e x))) := by
  obtain ⟨h1, h2, h3⟩ := zz_spec hN he hx1
  have h4 : 0 ≤ (1-x)*(zz N e x*(1-zz N e x)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  unfold ff at h3
  rw [← mul_pow, sub_eq_zero.mp h3, mul_pow, Real.sq_sqrt h4]

lemma HH_pos {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < HH N e x := by
  obtain ⟨h1, h2, -⟩ := zz_spec hN he hx1
  have h3 : 0 < 1 - zz N e x := by linarith
  have h4 : 0 < zz N e x := by linarith
  unfold HH; positivity

lemma HH_le {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx0 : 0 < x) (hx1 : x < 1) :
    HH N e x ≤ √x := by
  obtain ⟨h1, h2, -⟩ := zz_spec hN he hx1
  have h4 : 0 < zz N e x := by linarith
  have h3 : 0 ≤ 1 - zz N e x := by linarith
  unfold HH
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ h4]
  have : (1-zz N e x)^3 ≤ zz N e x := by
    have : (1-zz N e x)^3 ≤ (1-zz N e x) := by
      have := pow_le_pow_of_le_one h3 (by linarith : 1 - zz N e x ≤ 1) (by norm_num : 1 ≤ 3)
      simpa using this
    linarith
  exact mul_le_mul_of_nonneg_left this hx0.le

lemma cc_hasDerivAt {N e x : ℝ} (he : 0 < e) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (cc N e) (cc N e x*((1-2*x)/(2*(x*(1-x))) - e/(1+e*x))) x := by
  have hs : 0 < 1 - x := by linarith
  have hW : 0 < x*(1-x) := by positivity
  have hD : 0 < 1+e*x := by positivity
  have i := hasDerivAt_id x
  have a := (((i.mul (i.const_sub 1)).sqrt hW.ne').const_mul N).div
    ((i.const_mul e).const_add 1) hD.ne'
  unfold cc
  refine HasDerivAt.congr_deriv a ?_
  simp only [id]
  have hS := Real.sqrt_pos.mpr hW
  have hSS := Real.sq_sqrt hW.le
  simp only [Pi.mul_apply, id]
  set S := √(x*(1-x))
  rw [show x*(1-x) = S^2 from hSS.symm]
  field_simp
  ring

lemma zz_key {e x z : ℝ} (he : 0 < e) (hx1 : x < 1) (hz0 : 1/2 ≤ z) (hz1 : z < 1) :
    ((2*z-1)*(e*(1-x)*z-1)/(2*(1-x)*
        (2*(1+e*(1-x)*z) + (2*z-1)*(e*(1-x)) + (2*z-1)^2*(1+e*(1-x)*z)/(2*(z*(1-z))))))
      * (3/(1-z)+1/z) = rr e x z * TT e x z/(1-x) := by
  have hs : 0 < 1 - x := by linarith
  have hz : 0 < z := by linarith
  have hd : 0 < 1 - z := by linarith
  have hm : 0 ≤ 2*z-1 := by linarith
  have hd2 : 0 < 2-2*z := by linarith
  have h1 : 0 < 2*(1+e*(1-x)*z) + (2*z-1)*(e*(1-x)) +
      (2*z-1)^2*(1+e*(1-x)*z)/(2*(z*(1-z))) := by positivity
  have h2 : 0 < 1 + (2*z-1)*(2-2*z)*(e*(1-x)*z/(1+e*(1-x)*z)) := by positivity
  have h3 : 0 < 1+e*(1-x)*z := by positivity
  have h4 : 0 < e*(1-x)*z+1 := by positivity
  unfold rr TT
  have e1 : 2*(1+e*(1-x)*z) + (2*z-1)*(e*(1-x)) + (2*z-1)^2*(1+e*(1-x)*z)/(2*(z*(1-z)))
      = (1+e*(1-x)*z)*(1 + (2*z-1)*(2-2*z)*(e*(1-x)*z/(1+e*(1-x)*z)))/(2*(z*(1-z))) := by
    field_simp; ring
  rw [e1]
  generalize 1 + (2*z-1)*(2-2*z)*(e*(1-x)*z/(1+e*(1-x)*z)) = R at h2
  field_simp
  ring

/-- `log (G/2)`. -/
noncomputable def LL (N e x : ℝ) : ℝ :=
  Real.log (1-x) + (Real.log x + 3*Real.log (1-zz N e x) - Real.log (zz N e x))/2
    - Real.log (1+cc N e x-2*x)

lemma GG_eq {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx0 : 0 < x) (hx1 : x < 1)
    (hdom : 0 < 1+cc N e x-2*x) : GG N e x = 2*Real.exp (LL N e x) := by
  obtain ⟨h1, h2, -⟩ := zz_spec hN he hx1
  have h3 : 0 < 1 - zz N e x := by linarith
  have h4 : 0 < zz N e x := by linarith
  have hs : 0 < 1 - x := by linarith
  have h5 : LL N e x = Real.log ((1-x)*HH N e x/(1+cc N e x-2*x)) := by
    have := HH_pos hN he hx0 hx1
    rw [Real.log_div (by positivity) hdom.ne', Real.log_mul hs.ne' this.ne']
    unfold HH LL
    rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) h4.ne',
      Real.log_mul hx0.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have := HH_pos hN he hx0 hx1
  rw [h5, Real.exp_log (by positivity)]
  unfold GG; ring

lemma LL_hasDerivAt {N e x : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx0 : 0 < x) (hx1 : x < 1)
    (hdom : 0 < 1+cc N e x-2*x) :
    HasDerivAt (LL N e)
      (QQ e x (zz N e x) (cc N e x)/(2*x*(1-x)*(1+cc N e x-2*x))) x := by
  obtain ⟨h1, h2, -⟩ := zz_spec hN he hx1
  have h3 : 0 < 1 - zz N e x := by linarith
  have h4 : 0 < zz N e x := by linarith
  have hs : 0 < 1 - x := by linarith
  have hD : 0 < 1+e*x := by positivity
  have i := hasDerivAt_id x
  have dz := zz_hasDerivAt hN he hx1 rfl
  have key := zz_key he hx1 h1 h2
  have dc := cc_hasDerivAt (N := N) he hx0 hx1
  set z' := ((2*zz N e x-1)*(e*(1-x)*zz N e x-1)/(2*(1-x)*
        (2*(1+e*(1-x)*zz N e x) + (2*zz N e x-1)*(e*(1-x)) +
          (2*zz N e x-1)^2*(1+e*(1-x)*zz N e x)/(2*(zz N e x*(1-zz N e x))))))
  have a := ((((i.const_sub 1).log hs.ne').add
    ((((i.log hx0.ne').add (((dz.const_sub 1).log h3.ne').const_mul 3)).sub
      (dz.log h4.ne')).div_const 2)).sub
    (((dc.const_add 1).sub (i.const_mul 2)).log hdom.ne'))
  unfold LL
  refine HasDerivAt.congr_deriv a ?_
  have e1 : (1/id x + 3*(-z'/(1-zz N e x)) - z'/zz N e x) =
      1/x - rr e x (zz N e x)*TT e x (zz N e x)/(1-x) := by
    rw [← key]; simp only [id]; ring
  rw [e1]
  unfold QQ
  simp only [id, Pi.sub_apply]
  generalize rr e x (zz N e x) = r
  generalize TT e x (zz N e x) = T
  generalize cc N e x = c at hdom
  obtain ⟨D, rfl⟩ : ∃ D, c = D - 1 + 2*x := ⟨1+c-2*x, by ring⟩
  have hDD : 1 + (D - 1 + 2*x) - 2*x = D := by ring
  rw [hDD] at hdom ⊢
  field_simp
  ring

/-- `G` rises strictly between two points if `c ≤ 1` between them. -/
theorem GG_lt {N e x y : ℝ} (hN : 0 ≤ N) (he : 0 < e) (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1)
    (hdom : ∀ t ∈ Icc x y, 0 < 1+cc N e t-2*t) (hc : ∀ t ∈ Icc x y, cc N e t ≤ 1) :
    GG N e x < GG N e y := by
  have hd : ∀ t ∈ Icc x y, HasDerivAt (LL N e)
      (QQ e t (zz N e t) (cc N e t)/(2*t*(1-t)*(1+cc N e t-2*t))) t := fun t ht =>
    LL_hasDerivAt hN he (hx0.trans_le ht.1) (ht.2.trans_lt hy1) (hdom t ht)
  have hL : StrictMonoOn (LL N e) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have t0 := hx0.trans_le ht'.1
      have t1 := ht'.2.trans_lt hy1
      have t2 : 0 < 1 - t := by linarith
      have t3 := hdom t ht'
      obtain ⟨h1, h2, -⟩ := zz_spec hN he t1
      rw [(hd t ht').deriv]
      have := Q_pos hN he t0 t1 h1 h2 (cc_nonneg hN he t0) (hc t ht') t3
        (cc_sq he t0 t1) (zz_sq hN he t1)
      positivity
  have hx := left_mem_Icc.mpr hxy.le
  have hy := right_mem_Icc.mpr hxy.le
  rw [GG_eq hN he hx0 (hxy.trans hy1) (hdom x hx),
    GG_eq hN he (hx0.trans hxy) hy1 (hdom y hy)]
  have := Real.exp_lt_exp.mpr (hL hx hy hxy)
  linarith

end MVT2
