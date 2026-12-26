import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology Real
namespace UncertainInsiders

/-! ## The equation of Çetin and Lin (2026), Theorem 4.3, (4.1)

`N` is the number of informed traders under the probability `P`; `ψ` stands for `Ψ⁺ₓ(M)` in (4.1) and for `Ψ⁻ₓ(m)` in (4.2). -/
section defs
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℕ)

/-- k = ψ/(1-ψ) -/
noncomputable def kk (ψ : ℝ) : ℝ := ψ/(1-ψ)
/-- the map T of (4.1) and (4.2) -/
noncomputable def T (ψ x : ℝ) : ℝ :=
  ψ/(1 - P.real {ω | N ω = 0}) *
    ((∫ ω, (if N ω ≠ 0 then (N ω : ℝ)^(-(kk ψ + 1)*x) else 0) ∂P) / (∫ ω, (if N ω ≠ 0 then (N ω : ℝ)^(-(kk ψ)*x) else 0) ∂P)) *
    (∫ ω, (if N ω ≠ 0 then x*(N ω : ℝ)^(x-1) + (N ω : ℝ)^x else 0) ∂P) - 1
end defs

/-! ## The pointwise inequality -/
lemma pointwise {a u y : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hy : 0 < y) (hy1 : y < 1) :
    a - u + u*y*exp (-a) - (1 - exp (-a))/(1-y) ≤ (1-y)*(a-u)*exp (2*y*(a-u)) := by
  have h1 : 0 < 1-y := by linarith
  have e0 : 0 < exp (-a) := exp_pos _
  have e1 : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e2 : a*exp (-a) ≤ 1 - exp (-a) := by
    have h := add_one_le_exp a
    have : exp a*exp (-a) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_right h e0.le]
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - exp (-a) := ⟨_, rfl⟩
  have hE : exp (-a) = 1 - q := by linarith
  have q0 : 0 ≤ q := by linarith
  have q1 : q ≤ 1 := by linarith
  have i1 : 1 + y ≤ 1/(1-y) := by rw [le_div_iff₀ h1]; nlinarith
  have i2 : q*(1+y) ≤ q/(1-y) := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left i1 q0
  rw [hE] at e2 ⊢
  have e3 : 1 - (1-q) = q := by ring
  rw [e3]
  rcases le_total a u with h | h
  · have : exp (2*y*(a-u)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have h2 : (1-y)*(a-u) ≤ (1-y)*(a-u)*exp (2*y*(a-u)) := by
      nlinarith [mul_nonneg (mul_nonneg h1.le (sub_nonneg.mpr h)) (sub_nonneg.mpr this)]
    refine le_trans ?_ h2
    nlinarith [mul_nonneg hy.le (mul_nonneg q0 (sub_nonneg.mpr h)), mul_le_mul_of_nonneg_left e2 hy.le]
  · have h3 := add_one_le_exp (2*y*(a-u))
    have v0 : 0 ≤ a-u := by linarith
    have h2 : (1-y)*(a-u)*(2*y*(a-u)+1) ≤ (1-y)*(a-u)*exp (2*y*(a-u)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    refine le_trans ?_ h2
    obtain ⟨v, hv⟩ : ∃ v, v = a-u := ⟨_, rfl⟩
    have : u = a - v := by linarith
    subst this
    have i3 : q/(1-y) = q*(1/(1-y)) := by ring
    obtain ⟨r, hr⟩ : ∃ r, r = 1/(1-y) := ⟨_, rfl⟩
    have r1 : r*(1-y) = 1 := by rw [hr]; field_simp
    have key : y*(v*q) ≤ q*(r - y) + 2*y*(1-y)*v^2 := by
      have ry : 0 < r - y := by rw [hr]; linarith
      have s1 : q^2*(r-y) ≤ q*(r-y) := by nlinarith [mul_nonneg (mul_nonneg q0 (sub_nonneg.mpr q1)) ry.le]
      have s2 : (1-y)*(r-y) = 1 - y + y^2 := by linear_combination r1
      -- 4 (r-y) 2y(1-y) >= y^2
      have s3 : 0 ≤ (1-y)*(q^2*(r-y) + 2*y*(1-y)*v^2 - y*(v*q)) := by
        have : (1-y)*(q^2*(r-y) + 2*y*(1-y)*v^2 - y*(v*q)) = q^2*(1-y+y^2) + 2*y*((1-y)*v)^2 - y*q*((1-y)*v) := by
          linear_combination q^2*s2
        rw [this]
        nlinarith [sq_nonneg (q - 2*((1-y)*v)), sq_nonneg (q*(1-2*y)), sq_nonneg ((1-y)*v), mul_nonneg hy.le (sq_nonneg (q - 2*((1-y)*v))), mul_nonneg hy.le (sq_nonneg ((1-y)*v))]
      have := nonneg_of_mul_nonneg_right s3 h1
      linarith
    rw [i3, ← hr]
    nlinarith [mul_le_mul_of_nonneg_left e2 hy.le]

/-! ## Chain rules for an arbitrary function -/
lemma dmul {f : ℝ → ℝ} {f' c y : ℝ} (h : HasDerivAt f f' (c*y)) : HasDerivAt (fun y => f (c*y)) (f'*c) y := by
  exact (HasDerivAt.comp y h ((hasDerivAt_id' y).const_mul c)).congr_deriv (by ring)
lemma dneg {f : ℝ → ℝ} {f' y : ℝ} (h : HasDerivAt f f' (-y)) : HasDerivAt (fun y => f (-y)) (-f') y := by
  exact (HasDerivAt.comp y h (hasDerivAt_id' y).neg).congr_deriv (by ring)
lemma dneg1 {f : ℝ → ℝ} {f' y : ℝ} (h : HasDerivAt f f' (-y-1)) : HasDerivAt (fun y => f (-y-1)) (-f') y := by
  exact (HasDerivAt.comp (h₂ := f) (h := fun y : ℝ => -y-1) y h ((hasDerivAt_id' y).neg.sub_const 1)).congr_deriv (by ring)
lemma dBf {f : ℝ → ℝ} {a b y : ℝ} (h : HasDerivAt f a (-y)) (h' : HasDerivAt f b (-y-1)) :
    HasDerivAt (fun y => f (-y) - y*f (-y-1)) (y*b - a - f (-y-1)) y :=
  ((dneg h).sub ((hasDerivAt_id' y).mul (dneg1 h'))).congr_deriv (by ring)
lemma dFf {f g h : ℝ → ℝ} {a b c y : ℝ} (hf : HasDerivAt f a y) (hg : HasDerivAt g b y) (hh : HasDerivAt h c y)
    (pf : 0 < f y) (pg : 0 < g y) (ph : 0 < h y) (hy : y < 1) :
    HasDerivAt (fun y => log (f y) - log (g y) + log (h y) - log (1-y)) (a/f y - b/g y + c/h y + 1/(1-y)) y :=
  ((((hf.log pf.ne').sub (hg.log pg.ne')).add (hh.log ph.ne')).sub (((hasDerivAt_id' y).const_sub 1).log (sub_pos.mpr hy).ne')).congr_deriv (by ring)

/-! ## Moments of a nonnegative variable -/
section core
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {A : Ω → ℝ} {k : ℝ}

/-- first moment under the exponential weight -/
noncomputable def M1 (A : Ω → ℝ) (ν : Measure Ω) (s : ℝ) : ℝ := ∫ ω, A ω*exp (s*A ω) ∂ν

lemma int_exp (hA : Measurable A) (h0 : ∀ᵐ ω ∂ν, 0 ≤ A ω) (hk : Integrable (fun ω => exp ((k+1)*A ω)) ν) {s : ℝ} (hs : s ≤ k+1) :
    Integrable (fun ω => exp (s*A ω)) ν := by
  refine hk.mono' (by fun_prop) ?_
  filter_upwards [h0] with ω h
  rw [norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs h)

lemma mem_int (hA : Measurable A) (h0 : ∀ᵐ ω ∂ν, 0 ≤ A ω) (hk : Integrable (fun ω => exp ((k+1)*A ω)) ν) {s : ℝ} (hs : s < k+1) :
    s ∈ interior (integrableExpSet A ν) :=
  mem_interior.mpr ⟨Set.Iio (k+1), fun _ ht => int_exp hA h0 hk (le_of_lt ht), isOpen_Iio, hs⟩

variable (hA : Measurable A) (h0 : ∀ᵐ ω ∂ν, 0 ≤ A ω) (hk : Integrable (fun ω => exp ((k+1)*A ω)) ν)
include hA h0 hk

lemma int_M1 {s : ℝ} (hs : s < k+1) : Integrable (fun ω => A ω*exp (s*A ω)) ν := by
  have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (mem_int hA h0 hk hs) 1
  simpa using this

lemma deriv_mgf' {s : ℝ} (hs : s < k+1) : HasDerivAt (mgf A ν) (M1 A ν s) s := hasDerivAt_mgf (mem_int hA h0 hk hs)

lemma mgf_pos' {s : ℝ} (hs : s ≤ k+1) : 0 < mgf A ν s := mgf_pos (int_exp hA h0 hk hs)

lemma mean_mono {s t : ℝ} (hst : s ≤ t) (ht : t < k+1) : M1 A ν s/mgf A ν s ≤ M1 A ν t/mgf A ν t := by
  have ps := mgf_pos' hA h0 hk (hst.trans ht.le)
  have pt := mgf_pos' hA h0 hk ht.le
  obtain ⟨u, hu⟩ : ∃ u, u = M1 A ν s/mgf A ν s := ⟨_, rfl⟩
  have e : M1 A ν s = u*mgf A ν s := by rw [hu]; field_simp
  rw [← hu, le_div_iff₀ pt]
  have is := int_M1 hA h0 hk (hst.trans_lt ht); have it := int_M1 hA h0 hk ht
  have js := int_exp hA h0 hk (hst.trans ht.le); have jt := int_exp hA h0 hk ht.le
  have h : ∫ ω, exp ((t-s)*u)*(A ω*exp (s*A ω) - u*exp (s*A ω)) ∂ν ≤ ∫ ω, (A ω*exp (t*A ω) - u*exp (t*A ω)) ∂ν := by
    refine integral_mono ((is.sub (js.const_mul u)).const_mul _) (it.sub (jt.const_mul u)) fun ω => ?_
    have e1 : exp (t*A ω) = exp ((t-s)*A ω)*exp (s*A ω) := by rw [← exp_add]; congr 1; ring
    have : 0 ≤ (A ω - u)*(exp ((t-s)*A ω) - exp ((t-s)*u)) := by
      rcases le_total u (A ω) with h | h
      · exact mul_nonneg (by linarith) (sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by linarith))))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by linarith))))
    show exp ((t-s)*u)*(A ω*exp (s*A ω) - u*exp (s*A ω)) ≤ A ω*exp (t*A ω) - u*exp (t*A ω)
    rw [e1]; nlinarith [mul_nonneg this (exp_pos (s*A ω)).le]
  rw [integral_const_mul, integral_sub is (js.const_mul u), integral_sub it (jt.const_mul u), integral_const_mul, integral_const_mul] at h
  change exp ((t-s)*u)*(M1 A ν s - u*mgf A ν s) ≤ M1 A ν t - u*mgf A ν t at h
  rw [e, sub_self, mul_zero] at h; linarith

lemma M1_nonneg (s : ℝ) : 0 ≤ M1 A ν s :=
  integral_nonneg_of_ae (h0.mono fun ω h => mul_nonneg h (exp_pos _).le)

/-- the third factor of T at x = -y -/
noncomputable def B (A : Ω → ℝ) (ν : Measure Ω) (y : ℝ) : ℝ := mgf A ν (-y) - y*mgf A ν (-y-1)

lemma mgf_drop (k0 : 0 ≤ k) {y : ℝ} (hy : 0 ≤ y) : mgf A ν (-y-1) ≤ mgf A ν (-y) := by
  refine integral_mono_ae (int_exp hA h0 hk (by linarith)) (int_exp hA h0 hk (by linarith)) ?_
  filter_upwards [h0] with ω h
  exact exp_le_exp.mpr (by nlinarith)

lemma B_pos (k0 : 0 ≤ k) {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) : 0 < B A ν y := by
  have a := mgf_drop hA h0 hk k0 hy
  have b := mgf_pos' (ν := ν) hA h0 hk (s := -y) (by linarith)
  have c := mgf_pos' (ν := ν) hA h0 hk (s := -y-1) (by linarith)
  unfold B; nlinarith

/-- the integrated inequality -/
lemma mean_bound (k0 : 0 < k) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    M1 A ν (-y) ≤ M1 A ν y/mgf A ν y*B A ν y + (mgf A ν (-y) - mgf A ν (-y-1))/(1-y) := by
  have py := mgf_pos' (ν := ν) hA h0 hk (s := y) (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = M1 A ν y/mgf A ν y := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; exact div_nonneg (M1_nonneg hA h0 hk y) py.le
  have e : M1 A ν y = u*mgf A ν y := by rw [hu]; field_simp
  rw [← hu]
  have i1 := int_M1 hA h0 hk (s := -y) (by linarith)
  have i2 := int_exp hA h0 hk (s := -y) (by linarith)
  have i3 := int_exp hA h0 hk (s := -y-1) (by linarith)
  have i4 := int_M1 hA h0 hk (s := y) (by linarith)
  have i5 := int_exp hA h0 hk (s := y) (by linarith)
  have l1 := (i1.sub (i2.const_mul (u + 1/(1-y)))).add (i3.const_mul (u*y + 1/(1-y)))
  have l2 := (i4.sub (i5.const_mul u)).const_mul ((1-y)*exp (-(2*y*u)))
  have h : ∫ ω, ((A ω*exp (-y*A ω) - (u + 1/(1-y))*exp (-y*A ω)) + (u*y + 1/(1-y))*exp ((-y-1)*A ω)) ∂ν
      ≤ ∫ ω, (1-y)*exp (-(2*y*u))*(A ω*exp (y*A ω) - u*exp (y*A ω)) ∂ν := by
    refine integral_mono_ae l1 l2 ?_
    filter_upwards [h0] with ω h
    have p := mul_le_mul_of_nonneg_right (pointwise h u0 hy hy1) (exp_pos (-y*A ω)).le
    have e1 : exp ((-y-1)*A ω) = exp (-A ω)*exp (-y*A ω) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (2*y*(A ω-u))*exp (-y*A ω) = exp (-(2*y*u))*exp (y*A ω) := by rw [← exp_add, ← exp_add]; congr 1; ring
    show (A ω*exp (-y*A ω) - (u + 1/(1-y))*exp (-y*A ω)) + (u*y + 1/(1-y))*exp ((-y-1)*A ω)
      ≤ (1-y)*exp (-(2*y*u))*(A ω*exp (y*A ω) - u*exp (y*A ω))
    rw [e1]
    calc _ = (A ω - u + u*y*exp (-A ω) - (1 - exp (-A ω))/(1-y))*exp (-y*A ω) := by ring
      _ ≤ _ := p
      _ = (1-y)*(A ω-u)*(exp (2*y*(A ω-u))*exp (-y*A ω)) := by ring
      _ = _ := by rw [e2]; ring
  have s1 : ∫ ω, ((A ω*exp (-y*A ω) - (u + 1/(1-y))*exp (-y*A ω)) + (u*y + 1/(1-y))*exp ((-y-1)*A ω)) ∂ν
      = M1 A ν (-y) - (u + 1/(1-y))*mgf A ν (-y) + (u*y + 1/(1-y))*mgf A ν (-y-1) := by
    have i12 : Integrable (fun ω => A ω*exp (-y*A ω) - (u + 1/(1-y))*exp (-y*A ω)) ν := i1.sub (i2.const_mul _)
    rw [integral_add i12 (i3.const_mul _), integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  have s2 : ∫ ω, (1-y)*exp (-(2*y*u))*(A ω*exp (y*A ω) - u*exp (y*A ω)) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub i4 (i5.const_mul u), integral_const_mul]
    change _*(M1 A ν y - u*mgf A ν y) = 0
    rw [e]; ring
  rw [s1, s2] at h
  unfold B
  have : (mgf A ν (-y) - mgf A ν (-y-1))/(1-y) = 1/(1-y)*mgf A ν (-y) - 1/(1-y)*mgf A ν (-y-1) := by ring
  rw [this]; linarith

noncomputable def F (A : Ω → ℝ) (ν : Measure Ω) (k y : ℝ) : ℝ :=
  log (mgf A ν ((k+1)*y)) - log (mgf A ν (k*y)) + log (B A ν y) - log (1-y)

omit hA h0 hk [IsProbabilityMeasure ν] in
lemma alg {k u u0 u1 b h1 mm c M y : ℝ} (k0 : 0 < k) (hy : 0 < y) (hy1 : y < 1) (pB : 0 < b) (hb : b = mm - y*h1)
    (m1 : u0 ≤ u1) (m2 : u ≤ u1) (mb : M ≤ u*b + (mm-h1)/(1-y)) (hc : 0 < c) :
    0 < (k+1)*u1 - k*u0 + (y*c - M - h1)/b + 1/(1-y) := by
  have h1y : 0 < 1-y := by linarith
  have e : (y*c - M - h1)/b + 1/(1-y) - (-u + y*c/b) = (u*b + (mm-h1)/(1-y) - M)/b := by
    rw [hb] at pB ⊢; field_simp; ring
  have := div_nonneg (sub_nonneg.mpr mb) pB.le
  have b2 : 0 < y*c/b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left m1 k0.le]

lemma F_deriv (k0 : 0 < k) (hpos : 0 < ν {ω | 0 < A ω}) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ∃ d, 0 < d ∧ HasDerivAt (F A ν k) d y := by
  have h1y : 0 < 1-y := by linarith
  have t1 : (k+1)*y < k+1 := by nlinarith
  have t0 : k*y < k+1 := by nlinarith
  have p1 := mgf_pos' (ν := ν) hA h0 hk t1.le
  have p0 := mgf_pos' (ν := ν) hA h0 hk t0.le
  have pB := B_pos (ν := ν) hA h0 hk k0.le hy.le hy1
  have d1 := dmul (deriv_mgf' hA h0 hk t1)
  have d0 := dmul (deriv_mgf' hA h0 hk t0)
  have dB : HasDerivAt (B A ν) (y*M1 A ν (-y-1) - M1 A ν (-y) - mgf A ν (-y-1)) y :=
    dBf (deriv_mgf' hA h0 hk (s := -y) (by linarith)) (deriv_mgf' hA h0 hk (s := -y-1) (by linarith))
  have pos : 0 < M1 A ν (-y-1) := by
    refine (integral_pos_iff_support_of_nonneg_ae (h0.mono fun ω h => mul_nonneg h (exp_pos _).le) (int_M1 hA h0 hk (by linarith))).mpr ?_
    refine hpos.trans_le (measure_mono fun ω h => ?_)
    exact (mul_pos h (exp_pos _)).ne'
  have m1 := mean_mono (ν := ν) hA h0 hk (s := k*y) (t := (k+1)*y) (by nlinarith) t1
  have m2 := mean_mono (ν := ν) hA h0 hk (s := y) (t := (k+1)*y) (by nlinarith [mul_pos k0 hy]) t1
  have mb := mean_bound (ν := ν) hA h0 hk k0 hy hy1
  have dF : HasDerivAt (F A ν k) _ y := dFf d1 d0 dB p1 p0 pB hy1
  refine ⟨_, ?_, dF⟩
  have := alg k0 hy hy1 pB rfl m1 m2 mb pos
  have e1 : M1 A ν ((k+1)*y)*(k+1)/mgf A ν ((k+1)*y) = (k+1)*(M1 A ν ((k+1)*y)/mgf A ν ((k+1)*y)) := by ring
  have e0 : M1 A ν (k*y)*k/mgf A ν (k*y) = k*(M1 A ν (k*y)/mgf A ν (k*y)) := by ring
  rw [e1, e0]; exact this

lemma F_mono (k0 : 0 < k) (hpos : 0 < ν {ω | 0 < A ω}) : StrictMonoOn (F A ν k) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨d, -, h⟩ := F_deriv (ν := ν) hA h0 hk k0 hpos hy.1 hy.2
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioo] at hy
    obtain ⟨d, h, h'⟩ := F_deriv (ν := ν) hA h0 hk k0 hpos hy.1 hy.2
    rw [h'.deriv]; exact h

omit hA h0 hk [IsProbabilityMeasure ν] in
lemma F_eq {ψ y : ℝ} (hψ : 0 < ψ) (hy1 : y < 1) (p1 : 0 < mgf A ν ((k+1)*y)) (p0 : 0 < mgf A ν (k*y)) (pB : 0 < B A ν y)
    (h : ψ*(mgf A ν ((k+1)*y)/mgf A ν (k*y))*B A ν y - 1 = -y) : F A ν k y = -log ψ := by
  have h2 : ψ*(mgf A ν ((k+1)*y)/mgf A ν (k*y))*B A ν y = 1-y := by linarith
  have := congrArg log h2
  rw [log_mul (by positivity) pB.ne', log_mul hψ.ne' (by positivity), log_div p1.ne' p0.ne'] at this
  unfold F; linarith

lemma exists_sol (k0 : 0 < k) (hpos : 0 < ν {ω | 0 < A ω}) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, ψ*(mgf A ν ((k+1)*y)/mgf A ν (k*y))*B A ν y - 1 = -y := by
  have cB : ∀ y, 0 ≤ y → ContinuousAt (B A ν) y := fun y hy =>
    (dBf (deriv_mgf' hA h0 hk (s := -y) (by linarith)) (deriv_mgf' hA h0 hk (s := -y-1) (by linarith))).continuousAt
  have B1 : 0 < B A ν 1 := by
    have i1 := int_exp hA h0 hk (s := -1) (by linarith)
    have i2 := int_exp hA h0 hk (s := -1-1) (by linarith)
    have e : B A ν 1 = ∫ ω, (exp (-1*A ω) - exp ((-1-1)*A ω)) ∂ν := by
      rw [integral_sub i1 i2]; unfold B mgf; ring
    rw [e]
    refine (integral_pos_iff_support_of_nonneg_ae (h0.mono fun ω h => ?_) (i1.sub i2)).mpr ?_
    · exact sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
    · refine hpos.trans_le (measure_mono fun ω h => ?_)
      have h : 0 < A ω := h
      exact (sub_pos.mpr (exp_lt_exp.mpr (by linarith))).ne'
  obtain ⟨z, z0, z1, hz⟩ : ∃ z, 0 < z ∧ z < 1 ∧ 1 - z < ψ*B A ν z := by
    have c : ContinuousAt (fun y => ψ*B A ν y - (1-y)) 1 := ((cB 1 (by norm_num)).const_mul ψ).sub (by fun_prop)
    have ev := c.eventually (lt_mem_nhds (show (0:ℝ) < ψ*B A ν 1 - (1-1) by simpa using mul_pos hψ B1))
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.mp ev
    have hm : 0 < min (e/2) (1/2) := by positivity
    refine ⟨1 - min (e/2) (1/2), by linarith [min_le_right (e/2) (1/2)], by linarith, ?_⟩
    have := h (y := 1 - min (e/2) (1/2)) (by
      rw [Real.dist_eq, show 1 - min (e/2) (1/2) - 1 = -(min (e/2) (1/2)) by ring, abs_neg, abs_of_pos hm]
      linarith [min_le_left (e/2) (1/2)])
    linarith
  let G : ℝ → ℝ := fun y => ψ*mgf A ν ((k+1)*y)*B A ν y - (1-y)*mgf A ν (k*y)
  have cG : ContinuousOn G (Set.Icc 0 z) := fun y hy => by
    have hy1 : y < 1 := hy.2.trans_lt z1
    have c1 : ContinuousAt (fun y => mgf A ν ((k+1)*y)) y := (dmul (deriv_mgf' hA h0 hk (by nlinarith))).continuousAt
    have c2 : ContinuousAt (fun y => mgf A ν (k*y)) y := (dmul (deriv_mgf' hA h0 hk (by nlinarith [hy.1]))).continuousAt
    exact (((c1.const_mul ψ).mul (cB y hy.1)).sub ((by fun_prop : ContinuousAt (fun y : ℝ => 1-y) y).mul c2)).continuousWithinAt
  have G0 : G 0 < 0 := by simp [G, B]; linarith
  have Gz : 0 < G z := by
    have pk := mgf_pos' (ν := ν) hA h0 hk (s := k*z) (by nlinarith)
    have : mgf A ν (k*z) ≤ mgf A ν ((k+1)*z) := by
      refine integral_mono_ae (int_exp hA h0 hk (by nlinarith)) (int_exp hA h0 hk (by nlinarith)) ?_
      filter_upwards [h0] with ω h
      exact exp_le_exp.mpr (by nlinarith [mul_nonneg z0.le h])
    have pB := B_pos (ν := ν) hA h0 hk k0.le z0.le z1
    have a1 := mul_le_mul_of_nonneg_left this (mul_pos hψ pB).le
    have a2 := mul_lt_mul_of_pos_right hz pk
    simp only [G]; nlinarith
  obtain ⟨y, ⟨y0, yz⟩, hy⟩ := intermediate_value_Ioo z0.le cG ⟨G0, Gz⟩
  refine ⟨y, ⟨y0, yz.trans z1⟩, ?_⟩
  have pk := mgf_pos' (ν := ν) hA h0 hk (s := k*y) (by nlinarith [yz.trans z1])
  simp only [G] at hy
  field_simp
  linarith
end core

/-! ## The theorems on the printed map -/
section main
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ}

noncomputable def lg (N : Ω → ℕ) (ω : Ω) : ℝ := log (N ω)

omit [MeasurableSpace Ω] in
lemma lg_nonneg (ω : Ω) : 0 ≤ lg N ω := log_natCast_nonneg _

lemma cond_int (hN : Measurable N) (hp : P {ω | N ω ≠ 0} ≠ 0) (f : Ω → ℝ) :
    ∫ ω, (if N ω ≠ 0 then f ω else 0) ∂P = P.real {ω | N ω ≠ 0} * ∫ ω, f ω ∂(P[|{ω | N ω ≠ 0}]) := by
  have hS : MeasurableSet {ω | N ω ≠ 0} := (hN (measurableSet_singleton 0)).compl
  have e : (fun ω => if N ω ≠ 0 then f ω else 0) = {ω | N ω ≠ 0}.indicator f := by
    ext ω; simp [Set.indicator]
  rw [e, integral_indicator hS, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  have : (P {ω | N ω ≠ 0}).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp, measure_ne_top _ _⟩
  rw [Measure.real, mul_inv_cancel_left₀ this]

lemma cond_pow (hN : Measurable N) (hp : P {ω | N ω ≠ 0} ≠ 0) (s : ℝ) :
    ∫ ω, (if N ω ≠ 0 then (N ω : ℝ)^s else 0) ∂P = P.real {ω | N ω ≠ 0} * mgf (lg N) (P[|{ω | N ω ≠ 0}]) s := by
  unfold mgf; rw [← cond_int hN hp]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : N ω = 0
  · simp [h]
  · have : (0:ℝ) < N ω := by positivity
    simp only [ne_eq, h, not_false_eq_true, ite_true]; rw [rpow_def_of_pos this]; unfold lg; ring_nf

lemma cond_integrable (hN : Measurable N) (hp : P {ω | N ω ≠ 0} ≠ 0) {k : ℝ} (hm : Integrable (fun ω => (N ω : ℝ)^(1+k)) P) :
    Integrable (fun ω => exp ((k+1)*lg N ω)) (P[|{ω | N ω ≠ 0}]) := by
  have hS : MeasurableSet {ω | N ω ≠ 0} := (hN (measurableSet_singleton 0)).compl
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr hp)
  refine (hm.restrict (s := {ω | N ω ≠ 0})).congr ?_
  filter_upwards [ae_restrict_mem hS] with ω h
  have : (0:ℝ) < N ω := by have : N ω ≠ 0 := h; positivity
  rw [rpow_def_of_pos this]; unfold lg; ring_nf

lemma T_eq (hN : Measurable N) (hp : P {ω | N ω ≠ 0} ≠ 0) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hm : Integrable (fun ω => (N ω : ℝ)^(1 + kk ψ)) P) {y : ℝ} (hy : 0 < y) :
    T P N ψ (-y) = ψ*(mgf (lg N) (P[|{ω | N ω ≠ 0}]) ((kk ψ+1)*y)/mgf (lg N) (P[|{ω | N ω ≠ 0}]) (kk ψ*y))
      *B (lg N) (P[|{ω | N ω ≠ 0}]) y - 1 := by
  have hS : MeasurableSet {ω | N ω = 0} := hN (measurableSet_singleton 0)
  have := cond_isProbabilityMeasure hp
  have hA : Measurable (lg N) := by unfold lg; fun_prop
  have k0 : 0 < kk ψ := div_pos hψ (by linarith)
  have hk := cond_integrable hN hp hm
  have h0 : ∀ᵐ ω ∂(P[|{ω | N ω ≠ 0}]), 0 ≤ lg N ω := ae_of_all _ lg_nonneg
  have c : 1 - P.real {ω | N ω = 0} = P.real {ω | N ω ≠ 0} := (probReal_compl_eq_one_sub hS).symm
  have c0 : P.real {ω | N ω ≠ 0} ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hp, measure_ne_top _ _⟩
  have i1 := int_exp hA h0 hk (s := -y) (by linarith)
  have i2 := int_exp hA h0 hk (s := -y-1) (by linarith)
  have third : ∫ ω, (if N ω ≠ 0 then -y*(N ω : ℝ)^(-y-1) + (N ω : ℝ)^(-y) else 0) ∂P
      = P.real {ω | N ω ≠ 0} * B (lg N) (P[|{ω | N ω ≠ 0}]) y := by
    have e : B (lg N) (P[|{ω | N ω ≠ 0}]) y = ∫ ω, (exp (-y*lg N ω) - y*exp ((-y-1)*lg N ω)) ∂(P[|{ω | N ω ≠ 0}]) := by
      rw [integral_sub i1 (i2.const_mul y), integral_const_mul]; rfl
    rw [e, ← cond_int hN hp]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : N ω = 0
    · simp [h]
    · have : (0:ℝ) < N ω := by positivity
      simp only [ne_eq, h, not_false_eq_true, ite_true]; rw [rpow_def_of_pos this, rpow_def_of_pos this]; unfold lg
      rw [mul_comm (log _) (-y), mul_comm (log _) (-y-1)]; ring
  unfold T
  rw [c, third, show -(kk ψ+1)*(-y) = (kk ψ+1)*y by ring, show -(kk ψ)*(-y) = kk ψ*y by ring, cond_pow hN hp, cond_pow hN hp,
    mul_div_mul_left _ _ c0]
  field_simp

/-- **Uniqueness.** For every law of the number `N` of informed traders with `P(N ≠ 0) > 0` and `E[N^(1+k)] < ∞` and
every `ψ` in (0,1), the equation T(ρ) = ρ has at most one solution in (-1,0). -/
theorem at_most_one (hN : Measurable N) (hp : P {ω | N ω ≠ 0} ≠ 0) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hm : Integrable (fun ω => (N ω : ℝ)^(1 + kk ψ)) P) {r s : ℝ} (hr : r ∈ Set.Ioo (-1:ℝ) 0) (hs : s ∈ Set.Ioo (-1:ℝ) 0)
    (er : T P N ψ r = r) (es : T P N ψ s = s) : r = s := by
  have := cond_isProbabilityMeasure hp
  have hA : Measurable (lg N) := by unfold lg; fun_prop
  have k0 : 0 < kk ψ := div_pos hψ (by linarith)
  have hk := cond_integrable hN hp hm
  have h0 : ∀ᵐ ω ∂(P[|{ω | N ω ≠ 0}]), 0 ≤ lg N ω := ae_of_all _ lg_nonneg
  have key : ∀ r ∈ Set.Ioo (-1:ℝ) 0, T P N ψ r = r →
      ψ*(mgf (lg N) (P[|{ω | N ω ≠ 0}]) ((kk ψ+1)*(-r))/mgf (lg N) (P[|{ω | N ω ≠ 0}]) (kk ψ*(-r)))
        *B (lg N) (P[|{ω | N ω ≠ 0}]) (-r) - 1 = -(-r) := fun r hr h => by
    have := T_eq hN hp hψ hψ1 hm (y := -r) (by linarith [hr.2])
    rw [← this, neg_neg]; exact h
  rcases eq_or_ne ((P[|{ω | N ω ≠ 0}]) {ω | 0 < lg N ω}) 0 with hz | hz
  · exfalso
    have az : ∀ᵐ ω ∂(P[|{ω | N ω ≠ 0}]), lg N ω = 0 := by
      have : ∀ᵐ ω ∂(P[|{ω | N ω ≠ 0}]), ¬ 0 < lg N ω := by rw [ae_iff]; simpa using hz
      filter_upwards [this] with ω h using le_antisymm (not_lt.mp h) (lg_nonneg ω)
    have mz : ∀ t, mgf (lg N) (P[|{ω | N ω ≠ 0}]) t = 1 := fun t => by
      unfold mgf
      rw [integral_congr_ae (g := fun _ => (1:ℝ)) (by filter_upwards [az] with ω h; simp [h])]; simp
    have := key r hr er
    unfold B at this; simp only [mz] at this
    nlinarith [hr.1, hr.2]
  · have hpos := pos_iff_ne_zero.mpr hz
    have f : ∀ r ∈ Set.Ioo (-1:ℝ) 0, T P N ψ r = r → F (lg N) (P[|{ω | N ω ≠ 0}]) (kk ψ) (-r) = -log ψ := fun r hr h =>
      F_eq hψ (by linarith [hr.1]) (mgf_pos' hA h0 hk (by nlinarith [hr.1])) (mgf_pos' hA h0 hk (by nlinarith [hr.1]))
        (B_pos hA h0 hk k0.le (by linarith [hr.2]) (by linarith [hr.1])) (key r hr h)
    have := (F_mono hA h0 hk k0 hpos).injOn (x₁ := -r) (x₂ := -s) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ ((f r hr er).trans (f s hs es).symm)
    linarith

/-- If more than one informed trader is possible, there is exactly one solution. -/
theorem exactly_one (hN : Measurable N) (hp : P {ω | 2 ≤ N ω} ≠ 0) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (hm : Integrable (fun ω => (N ω : ℝ)^(1 + kk ψ)) P) : ∃! r, r ∈ Set.Ioo (-1:ℝ) 0 ∧ T P N ψ r = r := by
  have hp' : P {ω | N ω ≠ 0} ≠ 0 := fun h => hp (measure_mono_null (fun ω (hω : 2 ≤ N ω) => show N ω ≠ 0 by omega) h)
  have := cond_isProbabilityMeasure hp'
  have hA : Measurable (lg N) := by unfold lg; fun_prop
  have k0 : 0 < kk ψ := div_pos hψ (by linarith)
  have hk := cond_integrable hN hp' hm
  have h0 : ∀ᵐ ω ∂(P[|{ω | N ω ≠ 0}]), 0 ≤ lg N ω := ae_of_all _ lg_nonneg
  have hpos : 0 < (P[|{ω | N ω ≠ 0}]) {ω | 0 < lg N ω} := by
    have hS : MeasurableSet {ω | N ω ≠ 0} := (hN (measurableSet_singleton 0)).compl
    rw [cond_apply hS]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) fun h => hp (measure_mono_null (fun ω (hω : 2 ≤ N ω) => ?_) h)
    exact ⟨show N ω ≠ 0 by omega, log_pos (by exact_mod_cast (by omega : 1 < N ω))⟩
  obtain ⟨y, hy, h⟩ := exists_sol hA h0 hk k0 hpos hψ hψ1
  have hr : -y ∈ Set.Ioo (-1:ℝ) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have e : T P N ψ (-y) = -y := by rw [T_eq hN hp' hψ hψ1 hm hy.1]; exact h
  exact ⟨-y, ⟨hr, e⟩, fun s hs => at_most_one hN hp' hψ hψ1 hm hs.1 hr hs.2 e⟩
end main
end UncertainInsiders
#print axioms UncertainInsiders.at_most_one
#print axioms UncertainInsiders.exactly_one
