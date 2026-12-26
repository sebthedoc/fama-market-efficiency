import Mathlib

/-! # Part A -/
section
open MeasureTheory Set Filter Topology Real
noncomputable section PartA
namespace CW

/-- standard normal density -/
def q (z : ℝ) : ℝ := (√(2*π))⁻¹ * exp (-z^2/2)
/-- standard normal upper tail -/
def Q (u : ℝ) : ℝ := ∫ t in Ioi u, q t

lemma q_eq (z : ℝ) : q z = ProbabilityTheory.gaussianPDFReal 0 1 z := by
  simp [q, ProbabilityTheory.gaussianPDFReal]
lemma q_pos (z : ℝ) : 0 < q z := by unfold q; positivity
lemma q_cont : Continuous q := by unfold q; fun_prop
lemma q_even (z : ℝ) : q (-z) = q z := by simp [q]
lemma q_int : Integrable q := by
  have := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  exact this.congr (ae_of_all _ fun z => (q_eq z).symm)
lemma q_one : ∫ z, q z = 1 := by
  rw [← ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero]
  exact integral_congr_ae (ae_of_all _ q_eq)
lemma q_tilt (a z : ℝ) : exp (a*z) * q z = exp (a^2/2) * q (z-a) := by
  unfold q
  rw [mul_left_comm, ← Real.exp_add, mul_left_comm, ← Real.exp_add]; congr 2; ring
lemma q_exp_int (a : ℝ) : Integrable fun z => exp (a*z) * q z := by
  simp_rw [q_tilt]; exact (q_int.comp_sub_right a).const_mul _
lemma q_exp (a : ℝ) : ∫ z, exp (a*z) * q z = exp (a^2/2) := by
  simp_rw [q_tilt]; rw [integral_const_mul, integral_sub_right_eq_self q a, q_one, mul_one]
lemma q_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : q (x+y) ≤ q (x-y) := by
  unfold q
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_nonneg hx hy]

/-- convolution form -/
lemma conv_exp_int (a x : ℝ) : Integrable fun y => q (x-y) * exp (a*y) := by
  have := ((q_exp_int (-a)).comp_sub_left x).const_mul (exp (a*x))
  refine this.congr (ae_of_all _ fun y => ?_)
  show exp (a*x) * (exp (-a*(x-y)) * q (x-y)) = _
  rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
lemma conv_exp (a x : ℝ) : ∫ y, q (x-y) * exp (a*y) = exp (a*x + a^2/2) := by
  have h : ∀ y, q (x-y) * exp (a*y) = exp (a*x) * (exp (-a*(x-y)) * q (x-y)) := fun y => by
    rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => exp (-a*z) * q z) volume x, q_exp,
    ← Real.exp_add]; congr 1; ring

lemma Q_nonneg (u : ℝ) : 0 ≤ Q u := setIntegral_nonneg measurableSet_Ioi fun z _ => (q_pos z).le
lemma Q_le_one (u : ℝ) : Q u ≤ 1 := by
  rw [← q_one]; exact setIntegral_le_integral q_int (ae_of_all _ fun z => (q_pos z).le)
lemma Q_anti : Antitone Q := fun _ _ h =>
  setIntegral_mono_set q_int.integrableOn (ae_of_all _ fun z => (q_pos z).le) (ae_of_all _ fun _ hz => Ioi_subset_Ioi h hz)
lemma Q_compl (u : ℝ) : Q u = 1 - ∫ t in Iic u, q t := by
  have := intervalIntegral.integral_Iic_add_Ioi (b := u) q_int.integrableOn q_int.integrableOn
  rw [q_one] at this; unfold Q; linarith
lemma Q_add_neg (u : ℝ) : Q u + Q (-u) = 1 := by
  have h : ∫ t in Iic u, q t = Q (-u) := by
    have := integral_comp_neg_Ioi (-u) q
    simp_rw [neg_neg, q_even] at this; exact this.symm
  rw [Q_compl u, h]; ring
lemma Q_hasDeriv (u : ℝ) : HasDerivAt Q (-q u) u := by
  have h : ∀ v, Q v = 1 - ((∫ t in Iic (0:ℝ), q t) + ∫ t in (0:ℝ)..v, q t) := fun v => by
    rw [Q_compl, ← intervalIntegral.integral_Iic_sub_Iic q_int.integrableOn q_int.integrableOn]; ring
  have h2 := (intervalIntegral.integral_hasDerivAt_right (q_cont.intervalIntegrable 0 u)
    q_cont.stronglyMeasurable.stronglyMeasurableAtFilter q_cont.continuousAt)
  have := (h2.const_add (∫ t in Iic (0:ℝ), q t)).const_sub 1
  rw [funext h]; exact this
lemma Q_cont : Continuous Q := continuous_iff_continuousAt.mpr fun u => (Q_hasDeriv u).continuousAt
lemma Q_pos (u : ℝ) : 0 < Q u := by
  unfold Q
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => (q_pos z).le) q_int.integrableOn]
  have : Function.support q = univ := by ext z; simp [(q_pos z).ne']
  rw [this, univ_inter]; simp
lemma Q_half {u : ℝ} (h : u ≤ 0) : 1/2 ≤ Q u := by
  have := Q_add_neg u; have := Q_anti (show u ≤ -u by linarith); linarith
lemma Q_chernoff {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : Q u ≤ exp (-r*u + r^2/2) := by
  have h : ∫ t, exp (-r*u) * (exp (r*t) * q t) = exp (-r*u + r^2/2) := by
    rw [integral_const_mul, q_exp, ← Real.exp_add]
  rw [← h]
  have hi := (q_exp_int r).const_mul (exp (-r*u))
  refine le_trans (setIntegral_mono_on q_int.integrableOn hi.integrableOn measurableSet_Ioi fun t ht => ?_)
    (setIntegral_le_integral hi (ae_of_all _ fun t => by have := q_pos t; positivity))
  rw [← mul_assoc, ← Real.exp_add]
  have : 1 ≤ exp (-r*u + r*t) := Real.one_le_exp (by nlinarith [mem_Ioi.mp ht])
  nlinarith [q_pos t]

/-- `∫ e^{κu} Q(u) du = e^{κ²/2}/κ` -/
lemma expQ_int {κ : ℝ} (hκ : 0 < κ) : Integrable fun u => exp (κ*u) * Q u := by
  have hc : Continuous fun u => exp (κ*u) * Q u := by have := Q_cont; fun_prop
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (integrableOn_exp_mul_Iic hκ 0) hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (Q_nonneg u))]
    exact mul_le_of_le_one_right (exp_pos _).le (Q_le_one u)
  · have h1 : IntegrableOn (fun u : ℝ => exp ((κ+1)^2/2) * exp (-1*u)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
    refine Integrable.mono' h1 hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (Q_nonneg u))]
    have := Q_chernoff (show 0 ≤ κ+1 by linarith) u
    calc exp (κ*u) * Q u ≤ exp (κ*u) * exp (-(κ+1)*u + (κ+1)^2/2) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma expQ {κ : ℝ} (hκ : 0 < κ) : ∫ u, exp (κ*u) * Q u = exp (κ^2/2)/κ := by
  have hd : ∀ u, HasDerivAt (fun u => exp (κ*u) * Q u) (κ*(exp (κ*u) * Q u) - exp (κ*u) * q u) u := fun u => by
    have h1 : HasDerivAt (fun u => exp (κ*u)) (exp (κ*u) * κ) u := by
      simpa using ((hasDerivAt_id u).const_mul κ).exp
    convert h1.mul (Q_hasDeriv u) using 1; ring
  have h0 : Tendsto (fun u => exp (κ*u) * Q u) atBot (𝓝 0) := by
    have : Tendsto (fun u => exp (κ*u)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hκ)
    exact squeeze_zero (fun u => mul_nonneg (exp_pos _).le (Q_nonneg u))
      (fun u => mul_le_of_le_one_right (exp_pos _).le (Q_le_one u)) this
  have h1 : Tendsto (fun u => exp (κ*u) * Q u) atTop (𝓝 0) := by
    have : Tendsto (fun u : ℝ => exp ((κ+1)^2/2) * exp (-u)) atTop (𝓝 (exp ((κ+1)^2/2) * 0)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _
    rw [mul_zero] at this
    refine squeeze_zero (fun u => mul_nonneg (exp_pos _).le (Q_nonneg u)) (fun u => ?_) this
    have := Q_chernoff (show 0 ≤ κ+1 by linarith) u
    calc exp (κ*u) * Q u ≤ exp (κ*u) * exp (-(κ+1)*u + (κ+1)^2/2) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have := integral_of_hasDerivAt_of_tendsto hd (((expQ_int hκ).const_mul κ).sub (q_exp_int κ)) h0 h1
  rw [integral_sub ((expQ_int hκ).const_mul κ) (q_exp_int κ), integral_const_mul, q_exp] at this
  field_simp; linarith

lemma wQ_int {κ : ℝ} (hκ : 0 < κ) (y : ℝ) : Integrable fun s => exp (-κ*s) * Q (y-s) := by
  refine (((expQ_int hκ).comp_sub_left y).const_mul (exp (-κ*y))).congr (ae_of_all _ fun s => ?_)
  show exp (-κ*y) * (exp (κ*(y-s)) * Q (y-s)) = _
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
lemma wQ {κ : ℝ} (hκ : 0 < κ) (y : ℝ) : ∫ s, exp (-κ*s) * Q (y-s) = exp (-κ*y) * (exp (κ^2/2)/κ) := by
  have h : ∀ s, exp (-κ*s) * Q (y-s) = exp (-κ*y) * (exp (κ*(y-s)) * Q (y-s)) := fun s => by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => exp (κ*z) * Q z) volume y, expQ hκ]

/-- folding an integral over the line -/
lemma fold {f : ℝ → ℝ} (hf : Integrable f) : ∫ s, f s = (∫ s in Ioi 0, f s) + ∫ s in Ioi 0, f (-s) := by
  have h := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ)) hf.integrableOn hf.integrableOn
  have h2 := integral_comp_neg_Ioi (0:ℝ) f
  rw [neg_zero] at h2; rw [h2, ← h, add_comm]
lemma fold_int {f : ℝ → ℝ} (hf : Integrable f) : IntegrableOn (fun s => f (-s)) (Ioi 0) :=
  (hf.comp_neg).integrableOn
end CW

end PartA
end

/-! # Part B -/
section
open MeasureTheory Set Filter Topology Real
noncomputable section PartB
namespace CW

/-- constant `e^{κ²/2}/κ` -/
def cc (κ : ℝ) : ℝ := exp (κ^2/2)/κ
/-- `2λ P(X+Z ≥ y)·(1/λ)` for the two-sided exponential law, without the factor λ/2 -/
def D (lam y : ℝ) : ℝ := ∫ s in Ioi 0, exp (-lam*s) * (Q (y-s) + Q (y+s))
def A (lam : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in Ioi 0, exp (-lam*s) * (Q (y-s) - Q (y+s)) * f s
def J (lam : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := A lam f y / D lam y
def S (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi 0, (q (x-y) - q (x+y)) * g y

/-- functions of at most the growth `e^{ks}` on the half-line -/
def Good (k : ℝ) (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C, 0 ≤ C ∧ ∀ s, 0 < s → |f s| ≤ C * exp (k*s)

lemma cc_pos {κ : ℝ} (h : 0 < κ) : 0 < cc κ := by unfold cc; positivity

variable {lam k : ℝ}

lemma eQ_int (hl : 0 < lam) (y : ℝ) : IntegrableOn (fun s => exp (lam*s) * Q (y+s)) (Ioi 0) := by
  have h := ((expQ_int hl).comp_add_left y).const_mul (exp (-lam*y))
  refine (h.congr (ae_of_all _ fun s => ?_)).integrableOn
  show exp (-lam*y) * (exp (lam*(y+s)) * Q (y+s)) = _
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
lemma eQ_nonneg (y : ℝ) : 0 ≤ ∫ s in Ioi 0, exp (lam*s) * Q (y+s) :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => mul_nonneg (exp_pos _).le (Q_nonneg _)
lemma eQ_le (hl : 0 < lam) (y : ℝ) :
    ∫ s in Ioi 0, exp (lam*s) * Q (y+s) ≤ exp (-(2*lam)*y) * (exp (2*lam^2)/lam) := by
  have h1 : IntegrableOn (fun s : ℝ => exp (-(2*lam)*y + 2*lam^2) * exp (-lam*s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  calc ∫ s in Ioi 0, exp (lam*s) * Q (y+s)
      ≤ ∫ s in Ioi 0, exp (-(2*lam)*y + 2*lam^2) * exp (-lam*s) := by
        refine setIntegral_mono_on (eQ_int hl y) h1 measurableSet_Ioi fun s _ => ?_
        have := Q_chernoff (show 0 ≤ 2*lam by linarith) (y+s)
        calc exp (lam*s) * Q (y+s) ≤ exp (lam*s) * exp (-(2*lam)*(y+s) + (2*lam)^2/2) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, Real.exp_add]
        simp; field_simp

lemma neg_int (hl : 0 < lam) (y : ℝ) {κ : ℝ} (hκ : -lam ≤ κ) :
    IntegrableOn (fun s => exp (-κ*s) * Q (y+s)) (Ioi 0) := by
  have hc : Continuous fun s => exp (-κ*s) * Q (y+s) := by have := Q_cont; fun_prop
  refine Integrable.mono' (eQ_int hl y) hc.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (Q_nonneg _))]
  have := mem_Ioi.mp hs
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Q_nonneg _)
lemma neg_le (hl : 0 < lam) (y : ℝ) {κ : ℝ} (hκ : -lam ≤ κ) :
    ∫ s in Ioi 0, exp (-κ*s) * Q (y+s) ≤ ∫ s in Ioi 0, exp (lam*s) * Q (y+s) := by
  refine setIntegral_mono_on (neg_int hl y hκ) (eQ_int hl y) measurableSet_Ioi fun s hs => ?_
  have := mem_Ioi.mp hs
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Q_nonneg _)
lemma neg_nonneg' (y κ : ℝ) : 0 ≤ ∫ s in Ioi 0, exp (-κ*s) * Q (y+s) :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => mul_nonneg (exp_pos _).le (Q_nonneg _)

/-- the positive half of `wQ` -/
lemma half {κ : ℝ} (hκ : 0 < κ) (y : ℝ) : ∫ s in Ioi 0, exp (-κ*s) * Q (y-s)
    = exp (-κ*y) * cc κ - ∫ s in Ioi 0, exp (κ*s) * Q (y+s) := by
  have h := fold (wQ_int hκ y)
  rw [wQ hκ] at h
  have e : ∫ s in Ioi (0:ℝ), exp (-κ*(-s)) * Q (y-(-s)) = ∫ s in Ioi 0, exp (κ*s) * Q (y+s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp
  rw [e] at h; unfold cc; linarith

lemma D_eq (hl : 0 < lam) (y : ℝ) : D lam y =
    exp (-lam*y) * cc lam - (∫ s in Ioi 0, exp (lam*s) * Q (y+s)) + ∫ s in Ioi 0, exp (-lam*s) * Q (y+s) := by
  unfold D; simp_rw [mul_add]
  rw [integral_add (wQ_int hl y).integrableOn (neg_int hl y (by linarith)), half hl]
lemma D_le (hl : 0 < lam) (y : ℝ) : D lam y ≤ exp (-lam*y) * cc lam := by
  have := neg_le hl y (show -lam ≤ lam by linarith); rw [D_eq hl]; linarith
lemma D_ge (hl : 0 < lam) (y : ℝ) :
    exp (-lam*y) * cc lam - exp (-(2*lam)*y) * (exp (2*lam^2)/lam) ≤ D lam y := by
  have := eQ_le hl y; have := neg_nonneg' y lam; rw [D_eq hl]; linarith
lemma D_int (hl : 0 < lam) (y : ℝ) : IntegrableOn (fun s => exp (-lam*s) * (Q (y-s) + Q (y+s))) (Ioi 0) := by
  simp_rw [mul_add]; exact (wQ_int hl y).integrableOn.add (neg_int hl y (by linarith))
lemma D_ge' (hl : 0 < lam) {y : ℝ} (hy : 0 ≤ y) : exp (-lam*y)/(2*lam) ≤ D lam y := by
  have h1 : IntegrableOn (fun s : ℝ => exp (-lam*s) * (1/2)) (Ioi y) :=
    (integrableOn_exp_mul_Ioi (by linarith) y).mul_const _
  have h2 : ∫ s in Ioi y, exp (-lam*s) * (1/2) = exp (-lam*y)/(2*lam) := by
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) y]; field_simp
  rw [← h2]
  have hs : Ioi y ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hy
  refine (setIntegral_mono_on h1 ((D_int hl y).mono_set hs) measurableSet_Ioi fun s hs => ?_).trans
    (setIntegral_mono_set (D_int hl y) (ae_of_all _ fun s => ?_) (ae_of_all _ fun _ hz => hs hz))
  · have := Q_half (show y - s ≤ 0 by linarith [mem_Ioi.mp hs]); have := Q_nonneg (y+s)
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  · exact mul_nonneg (exp_pos _).le (add_nonneg (Q_nonneg _) (Q_nonneg _))
lemma D_pos (hl : 0 < lam) {y : ℝ} (hy : 0 ≤ y) : 0 < D lam y :=
  lt_of_lt_of_le (by positivity) (D_ge' hl hy)

lemma k2_nonneg {y s : ℝ} (hs : 0 < s) : 0 ≤ exp (-lam*s) * (Q (y-s) - Q (y+s)) :=
  mul_nonneg (exp_pos _).le (sub_nonneg.mpr (Q_anti (by linarith)))
lemma k1_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ q (x-y) - q (x+y) :=
  sub_nonneg.mpr (q_le hx hy.le)

/-- the integrand of `A` is integrable for functions of growth `k < λ` -/
lemma A_int (hk : k < lam) {f : ℝ → ℝ} (hf : Good k f) (y : ℝ) :
    IntegrableOn (fun s => exp (-lam*s) * (Q (y-s) - Q (y+s)) * f s) (Ioi 0) := by
  obtain ⟨hm, C, hC, hb⟩ := hf
  have h1 : IntegrableOn (fun s : ℝ => C * exp ((k-lam)*s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hc : Measurable fun s => exp (-lam*s) * (Q (y-s) - Q (y+s)) := by
    have := Q_cont; exact Continuous.measurable (by fun_prop)
  refine Integrable.mono' h1 (hc.mul hm).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
  have hs := mem_Ioi.mp hs
  rw [norm_mul, Real.norm_of_nonneg (k2_nonneg hs), Real.norm_eq_abs]
  have h3 : Q (y-s) - Q (y+s) ≤ 1 := by linarith [Q_le_one (y-s), Q_nonneg (y+s)]
  calc exp (-lam*s) * (Q (y-s) - Q (y+s)) * |f s| ≤ exp (-lam*s) * 1 * (C * exp (k*s)) := by
        have := hb s hs; gcongr
    _ = _ := by rw [mul_one, mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma A_mono (hk : k < lam) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g) (h : ∀ s, 0 < s → f s ≤ g s) (y : ℝ) :
    A lam f y ≤ A lam g y :=
  setIntegral_mono_on (A_int hk hf y) (A_int hk hg y) measurableSet_Ioi fun s hs =>
    mul_le_mul_of_nonneg_left (h s hs) (k2_nonneg hs)
lemma A_nonneg {f : ℝ → ℝ} (h : ∀ s, 0 < s → 0 ≤ f s) (y : ℝ) : 0 ≤ A lam f y :=
  setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (k2_nonneg hs) (h s hs)

lemma good_exp (hk : 0 ≤ k) {th : ℝ} (h : th ≤ k) : Good k fun s => exp (th*s) :=
  ⟨by fun_prop, 1, zero_le_one, fun s hs => by
    rw [abs_of_pos (exp_pos _), one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)⟩

/-- the constant in the bounds -/
def CJ (lam th : ℝ) : ℝ := cc (lam-th) * (2*exp (2*lam^2))/cc lam

lemma A_exp_le {th : ℝ} (h1 : th < lam) (h0 : 0 ≤ th) (y : ℝ) :
    A lam (fun s => exp (th*s)) y ≤ exp (-(lam-th)*y) * cc (lam-th) := by
  have hκ : 0 < lam - th := by linarith
  have hh := half hκ y
  have h3 := (neg_nonneg' (-(0:ℝ)) 0)
  have hle : A lam (fun s => exp (th*s)) y ≤ ∫ s in Ioi 0, exp (-(lam-th)*s) * Q (y-s) := by
    refine setIntegral_mono_on (A_int h1 (good_exp h0 le_rfl) y) (wQ_int hκ y).integrableOn measurableSet_Ioi
      fun s _ => ?_
    have e : exp (-lam*s) * (Q (y-s) - Q (y+s)) * exp (th*s) = exp (-(lam-th)*s) * (Q (y-s) - Q (y+s)) := by
      rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith [Q_nonneg (y+s)]) (exp_pos _).le
  have := eQ_nonneg (lam := lam-th) y; linarith

lemma J_exp_le (hl : 0 < lam) {th : ℝ} (h1 : th < lam) (h0 : 0 ≤ th) {y : ℝ} (hy : 0 ≤ y) :
    J lam (fun s => exp (th*s)) y ≤ cc (lam-th)/cc lam * exp (th*y) + CJ lam th := by
  have hκ : 0 < lam - th := by linarith
  have hD := D_pos hl hy
  have c1 := cc_pos hκ; have c2 := cc_pos hl
  have hA := A_exp_le h1 h0 y
  unfold J; rw [div_le_iff₀ hD]
  refine hA.trans ?_
  have d1 := D_ge hl y; have d2 := D_ge' hl hy
  -- D ≥ e^{-λy} c_λ - ε and D ≥ e^{-λy}/(2λ)
  have e1 : exp (-(lam-th)*y) = exp (th*y) * exp (-lam*y) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : exp (th*y) * exp (-(2*lam)*y) ≤ exp (-lam*y) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have s1 : cc (lam-th)/cc lam * exp (th*y) * (exp (-lam*y) * cc lam - exp (-(2*lam)*y) * (exp (2*lam^2)/lam))
      ≤ cc (lam-th)/cc lam * exp (th*y) * D lam y := mul_le_mul_of_nonneg_left d1 (by positivity)
  have s2 : CJ lam th * (exp (-lam*y)/(2*lam)) ≤ CJ lam th * D lam y :=
    mul_le_mul_of_nonneg_left d2 (by unfold CJ; positivity)
  have s3 : cc (lam-th)/cc lam * (exp (2*lam^2)/lam) * (exp (th*y) * exp (-(2*lam)*y))
      ≤ cc (lam-th)/cc lam * (exp (2*lam^2)/lam) * exp (-lam*y) := mul_le_mul_of_nonneg_left e2 (by positivity)
  have e3 : CJ lam th * (exp (-lam*y)/(2*lam)) = cc (lam-th)/cc lam * (exp (2*lam^2)/lam) * exp (-lam*y) := by
    unfold CJ; field_simp
  have e4 : cc (lam-th)/cc lam * exp (th*y) * (exp (-lam*y) * cc lam) = exp (th*y) * exp (-lam*y) * cc (lam-th) := by
    field_simp
  rw [e1, add_mul]
  rw [e3] at s2; rw [mul_sub, e4] at s1
  linarith

lemma J_exp_ge (hl : 0 < lam) {th : ℝ} (h1 : th < lam) (h0 : 0 ≤ th) {y : ℝ} (hy : 0 ≤ y) :
    cc (lam-th)/cc lam * exp (th*y) - 2*exp (2*lam^2)/(lam*cc lam) ≤ J lam (fun s => exp (th*s)) y := by
  have hκ : 0 < lam - th := by linarith
  have hD := D_pos hl hy
  have c1 := cc_pos hκ; have c2 := cc_pos hl
  have hA0 : 0 ≤ A lam (fun s => exp (th*s)) y := A_nonneg (fun s _ => (exp_pos _).le) y
  have hA : exp (-(lam-th)*y) * cc (lam-th) - 2*(exp (-(2*lam)*y) * (exp (2*lam^2)/lam))
      ≤ A lam (fun s => exp (th*s)) y := by
    have e : A lam (fun s => exp (th*s)) y = (∫ s in Ioi 0, exp (-(lam-th)*s) * Q (y-s))
        - ∫ s in Ioi 0, exp (-(lam-th)*s) * Q (y+s) := by
      rw [← integral_sub (wQ_int hκ y).integrableOn (neg_int hl y (by linarith))]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      show exp (-lam*s) * (Q (y-s) - Q (y+s)) * exp (th*s) = _
      rw [mul_right_comm, ← Real.exp_add, ← mul_sub]; congr 2; ring
    have a1 := neg_le hl y (show -lam ≤ lam-th by linarith)
    have a2 := neg_le hl y (show -lam ≤ -(lam-th) by linarith)
    simp only [neg_neg] at a2
    have a3 := eQ_le hl y
    rw [e, half hκ]; linarith
  have b1 : A lam (fun s => exp (th*s)) y / (exp (-lam*y) * cc lam) ≤ J lam (fun s => exp (th*s)) y :=
    div_le_div_of_nonneg_left hA0 hD (D_le hl y)
  refine le_trans ?_ b1
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hA
  have e1 : exp (-(lam-th)*y) = exp (th*y) * exp (-lam*y) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : exp (-(2*lam)*y) ≤ exp (-lam*y) := Real.exp_le_exp.mpr (by nlinarith)
  have e3 : exp (-(2*lam)*y) * (exp (2*lam^2)/lam) ≤ exp (-lam*y) * (exp (2*lam^2)/lam) := by gcongr
  have e4 : (cc (lam-th)/cc lam * exp (th*y) - 2*exp (2*lam^2)/(lam*cc lam)) * (exp (-lam*y) * cc lam)
      = exp (th*y) * exp (-lam*y) * cc (lam-th) - 2*(exp (-lam*y) * (exp (2*lam^2)/lam)) := by field_simp
  rw [e4, e1]; linarith

lemma J_one_le (hl : 0 < lam) {y : ℝ} (hy : 0 ≤ y) : J lam (fun _ => 1) y ≤ 1 := by
  have hD := D_pos hl hy
  unfold J; rw [div_le_one hD]
  have hg : Good (0:ℝ) fun _ : ℝ => (1:ℝ) := ⟨by fun_prop, 1, zero_le_one, fun s _ => by simp⟩
  refine setIntegral_mono_on (A_int hl hg y) (D_int hl y) measurableSet_Ioi fun s _ => ?_
  rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith [Q_nonneg (y+s)]) (exp_pos _).le
end CW

end PartB
end

/-! # Part C -/
section
open MeasureTheory Set Filter Topology Real
noncomputable section PartC
namespace CW
variable {lam k : ℝ}

lemma A_meas {f : ℝ → ℝ} (hf : Measurable f) : Measurable (A lam f) := by
  have hQ := Q_cont.measurable
  have : StronglyMeasurable fun p : ℝ × ℝ => exp (-lam*p.2) * (Q (p.1-p.2) - Q (p.1+p.2)) * f p.2 := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (this.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
lemma D_meas : Measurable (D lam) := by
  have hQ := Q_cont.measurable
  have : StronglyMeasurable fun p : ℝ × ℝ => exp (-lam*p.2) * (Q (p.1-p.2) + Q (p.1+p.2)) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (this.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
lemma J_meas {f : ℝ → ℝ} (hf : Measurable f) : Measurable (J lam f) := (A_meas hf).div D_meas

lemma A_lin (hk : k < lam) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g) (c y : ℝ) :
    A lam (fun s => f s + c * g s) y = A lam f y + c * A lam g y := by
  unfold A
  rw [← integral_const_mul, ← integral_add (A_int hk hf y) ((A_int hk hg y).const_mul c)]
  congr 1; ext s; ring
lemma J_lin (hk : k < lam) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g) (c y : ℝ) :
    J lam (fun s => f s + c * g s) y = J lam f y + c * J lam g y := by
  unfold J; rw [A_lin hk hf hg]; ring
lemma J_mono (hl : 0 < lam) (hk : k < lam) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g)
    (h : ∀ s, 0 < s → f s ≤ g s) {y : ℝ} (hy : 0 ≤ y) : J lam f y ≤ J lam g y :=
  div_le_div_of_nonneg_right (A_mono hk hf hg h y) (D_pos hl hy).le
lemma J_nonneg (hl : 0 < lam) {f : ℝ → ℝ} (h : ∀ s, 0 < s → 0 ≤ f s) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ J lam f y :=
  div_nonneg (A_nonneg h y) (D_pos hl hy).le

lemma good_lin {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g) (c : ℝ) : Good k fun s => f s + c * g s := by
  obtain ⟨m1, C1, h1, b1⟩ := hf; obtain ⟨m2, C2, h2, b2⟩ := hg
  refine ⟨m1.add (m2.const_mul c), C1 + |c| * C2, by positivity, fun s hs => ?_⟩
  calc |f s + c * g s| ≤ |f s| + |c * g s| := abs_add_le _ _
    _ ≤ C1*exp (k*s) + |c| * (C2*exp (k*s)) := by
        rw [abs_mul]; have := b1 s hs; have := b2 s hs; gcongr
    _ = _ := by ring
lemma good_one (hk : 0 ≤ k) : Good k fun _ => (1:ℝ) := by
  have := good_exp hk (show (0:ℝ) ≤ k from hk); simpa using this

lemma J_good (hl : 0 < lam) (hk0 : 0 ≤ k) (hk : k < lam) {f : ℝ → ℝ} (hf : Good k f) : Good k (J lam f) := by
  have hf' := hf
  obtain ⟨m, C, hC, hb⟩ := hf
  have hκ := cc_pos (show 0 < lam-k by linarith); have hc := cc_pos hl
  have hCJ : 0 ≤ CJ lam k := by unfold CJ; positivity
  refine ⟨J_meas m, C*(cc (lam-k)/cc lam + CJ lam k), by positivity, fun y hy => ?_⟩
  have hE := good_exp hk0 (le_refl k)
  have hCE : Good k fun s => (0:ℝ) + C * exp (k*s) :=
    good_lin (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good k fun _ => (0:ℝ)) hE C
  have hCE' : Good k fun s => (0:ℝ) + (-C) * exp (k*s) :=
    good_lin (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good k fun _ => (0:ℝ)) hE (-C)
  have h0 : J lam (fun _ => (0:ℝ)) y = 0 := by simp [J, A]
  have e1 := J_lin hk (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good k fun _ => (0:ℝ)) hE C y
  have e2 := J_lin hk (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good k fun _ => (0:ℝ)) hE (-C) y
  have u1 := J_mono hl hk hf' hCE (fun s hs => by have := (abs_le.mp (hb s hs)).2; linarith) hy.le
  have u2 := J_mono hl hk hCE' hf' (fun s hs => by have := (abs_le.mp (hb s hs)).1; linarith) hy.le
  rw [e1, h0] at u1; rw [e2, h0] at u2
  have u3 := J_exp_le hl hk hk0 hy.le
  have u4 : CJ lam k ≤ CJ lam k * exp (k*y) := le_mul_of_one_le_right hCJ (Real.one_le_exp (by positivity))
  have u5 : C * J lam (fun s => exp (k*s)) y ≤ C*(cc (lam-k)/cc lam + CJ lam k) * exp (k*y) := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC
    rw [add_mul]; linarith
  rw [abs_le]; constructor <;> linarith

/-! ### the kernel S -/
lemma S_int {x : ℝ} (hx : 0 ≤ x) {g : ℝ → ℝ} (hg : Good k g) :
    IntegrableOn (fun y => (q (x-y) - q (x+y)) * g y) (Ioi 0) := by
  obtain ⟨m, C, hC, hb⟩ := hg
  have h1 := ((conv_exp_int k x).const_mul C).integrableOn (s := Ioi 0)
  have hq := q_cont.measurable
  refine Integrable.mono' h1 (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_))
  have hy := mem_Ioi.mp hy
  rw [norm_mul, Real.norm_of_nonneg (k1_nonneg hx hy), Real.norm_eq_abs]
  have h3 : q (x-y) - q (x+y) ≤ q (x-y) := by linarith [q_pos (x+y)]
  calc (q (x-y) - q (x+y)) * |g y| ≤ q (x-y) * (C * exp (k*y)) :=
        mul_le_mul h3 (hb y hy) (abs_nonneg _) (q_pos _).le
    _ = _ := by ring
lemma S_mono {x : ℝ} (hx : 0 ≤ x) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g)
    (h : ∀ y, 0 < y → f y ≤ g y) : S f x ≤ S g x :=
  setIntegral_mono_on (S_int hx hf) (S_int hx hg) measurableSet_Ioi fun y hy =>
    mul_le_mul_of_nonneg_left (h y hy) (k1_nonneg hx hy)
lemma S_nonneg {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (h : ∀ y, 0 < y → 0 ≤ f y) : 0 ≤ S f x :=
  setIntegral_nonneg measurableSet_Ioi fun y hy => mul_nonneg (k1_nonneg hx hy) (h y hy)
lemma S_lin {x : ℝ} (hx : 0 ≤ x) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g) (c : ℝ) :
    S (fun s => f s + c * g s) x = S f x + c * S g x := by
  unfold S
  rw [← integral_const_mul, ← integral_add (S_int hx hf) ((S_int hx hg).const_mul c)]
  congr 1; ext s; ring
lemma S_meas {g : ℝ → ℝ} (hg : Measurable g) : Measurable (S g) := by
  have hq := q_cont.measurable
  have : StronglyMeasurable fun p : ℝ × ℝ => (q (p.1-p.2) - q (p.1+p.2)) * g p.2 := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (this.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma q_tail (x : ℝ) : ∫ s in Ioi 0, q (x+s) = Q x := by
  have h := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) q (Ioi x)
  have e : (fun s => x + s) ⁻¹' Ioi x = Ioi 0 := by ext s; simp
  rw [e] at h; exact h
lemma q_head (x : ℝ) : ∫ s in Ioi 0, q (x-s) = 1 - Q x := by
  have h := fold (q_int.comp_sub_left x)
  rw [integral_sub_left_eq_self q volume x, q_one] at h
  simp only [sub_neg_eq_add] at h
  rw [q_tail] at h; linarith

lemma S_one_le {x : ℝ} : S (fun _ => 1) x ≤ 1 - Q x := by
  unfold S; simp only [mul_one]
  rw [integral_sub (q_int.comp_sub_left x).integrableOn (q_int.comp_add_left x).integrableOn, q_head, q_tail]
  linarith [Q_nonneg x]

lemma S_exp_le {x : ℝ} (hx : 0 ≤ x) {th : ℝ} : S (fun s => exp (th*s)) x ≤ exp (th^2/2) * exp (th*x) := by
  have h := conv_exp th x
  have h1 : exp (th^2/2) * exp (th*x) = ∫ y, q (x-y) * exp (th*y) := by
    rw [h, ← Real.exp_add]; congr 1; ring
  rw [h1]
  have hi := conv_exp_int th x
  have hg : Good |th| fun s => exp (th*s) := good_exp (abs_nonneg _) (le_abs_self _)
  refine le_trans (setIntegral_mono_on (S_int hx hg) hi.integrableOn measurableSet_Ioi fun y _ => ?_)
    (setIntegral_le_integral hi (ae_of_all _ fun y => mul_nonneg (q_pos _).le (exp_pos _).le))
  exact mul_le_mul_of_nonneg_right (by linarith [q_pos (x+y)]) (exp_pos _).le

lemma S_exp_ge {x : ℝ} (hx : 0 ≤ x) {th : ℝ} (hth : 0 ≤ th) :
    exp (th^2/2) * exp (th*x) - (1 + exp (th^2/2)) ≤ S (fun s => exp (th*s)) x := by
  have h1 : exp (th^2/2) * exp (th*x) = ∫ y, q (x-y) * exp (th*y) := by
    rw [conv_exp th x, ← Real.exp_add]; congr 1; ring
  have hi := conv_exp_int th x
  have hf := fold hi
  have hn := fold_int hi
  simp only [sub_neg_eq_add] at hf hn
  have a1 : ∫ s in Ioi 0, q (x+s) * exp (th * -s) ≤ 1 := by
    refine le_trans (setIntegral_mono_on hn (q_int.comp_add_left x).integrableOn measurableSet_Ioi fun s hs => ?_)
      ((q_tail x).le.trans (Q_le_one x))
    exact mul_le_of_le_one_right (q_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs]))
  have hi2 : Integrable fun s => q (x+s) * exp (th*s) := by
    have := ((q_exp_int th).comp_add_left x).const_mul (exp (-th*x))
    refine this.congr (ae_of_all _ fun s => ?_)
    show exp (-th*x) * (exp (th*(x+s)) * q (x+s)) = _
    rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
  have a2 : ∫ s in Ioi 0, q (x+s) * exp (th*s) ≤ exp (th^2/2) := by
    have hi3 := (q_exp_int th).comp_add_left x
    refine le_trans (setIntegral_mono_on hi2.integrableOn hi3.integrableOn measurableSet_Ioi fun s _ => ?_)
      ((setIntegral_le_integral hi3 (ae_of_all _ fun s => mul_nonneg (exp_pos _).le (q_pos _).le)).trans ?_)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (q_pos _).le
    · rw [integral_add_left_eq_self (fun z => exp (th*z) * q z) x, q_exp]
  have e : S (fun s => exp (th*s)) x = (∫ s in Ioi 0, q (x-s) * exp (th*s)) - ∫ s in Ioi 0, q (x+s) * exp (th*s) := by
    unfold S; rw [← integral_sub hi.integrableOn hi2.integrableOn]; congr 1; ext s; ring
  rw [e, h1, hf]; linarith

/-! ### the operator T = S ∘ J -/
def T (lam : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := S (J lam f)
/-- factor by which T multiplies `e^{θx}` far out -/
def rho (lam th : ℝ) : ℝ := cc (lam-th)/cc lam * exp (th^2/2)

lemma T_mono (hl : 0 < lam) (hk0 : 0 ≤ k) (hk : k < lam) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g)
    (h : ∀ s, 0 < s → f s ≤ g s) {x : ℝ} (hx : 0 ≤ x) : T lam f x ≤ T lam g x :=
  S_mono hx (J_good hl hk0 hk hf) (J_good hl hk0 hk hg) fun _ hy => J_mono hl hk hf hg h hy.le
lemma T_nonneg (hl : 0 < lam) {f : ℝ → ℝ} (h : ∀ s, 0 < s → 0 ≤ f s) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T lam f x :=
  S_nonneg hx fun _ hy => J_nonneg hl h hy.le
lemma T_lin (hl : 0 < lam) (hk0 : 0 ≤ k) (hk : k < lam) {f g : ℝ → ℝ} (hf : Good k f) (hg : Good k g) (c : ℝ)
    {x : ℝ} (hx : 0 ≤ x) : T lam (fun s => f s + c * g s) x = T lam f x + c * T lam g x := by
  unfold T
  rw [← S_lin hx (J_good hl hk0 hk hf) (J_good hl hk0 hk hg) c]
  congr 1; ext y; exact J_lin hk hf hg c y

lemma T_exp_le (hl : 0 < lam) {th : ℝ} (h1 : th < lam) (h0 : 0 ≤ th) {x : ℝ} (hx : 0 ≤ x) :
    T lam (fun s => exp (th*s)) x ≤ rho lam th * exp (th*x) + CJ lam th := by
  have hE := good_exp h0 (le_refl th)
  have c1 := cc_pos (show 0 < lam-th by linarith); have c2 := cc_pos hl
  have hCJ : 0 ≤ CJ lam th := by unfold CJ; positivity
  have g1 : Good th fun s => (0:ℝ) + (cc (lam-th)/cc lam) * exp (th*s) :=
    good_lin (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good th fun _ => (0:ℝ)) hE _
  have g2 := good_lin g1 (good_one h0) (CJ lam th)
  have s0 : S (fun _ => (0:ℝ)) x = 0 := by simp [S]
  calc T lam (fun s => exp (th*s)) x
      ≤ S (fun s => ((0:ℝ) + (cc (lam-th)/cc lam) * exp (th*s)) + CJ lam th * 1) x :=
        S_mono hx (J_good hl h0 h1 hE) g2 fun y hy => by have := J_exp_le hl h1 h0 hy.le; linarith
    _ = cc (lam-th)/cc lam * S (fun s => exp (th*s)) x + CJ lam th * S (fun _ => 1) x := by
        rw [S_lin hx g1 (good_one h0), S_lin hx (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good th fun _ => (0:ℝ)) hE, s0, zero_add]
    _ ≤ cc (lam-th)/cc lam * (exp (th^2/2) * exp (th*x)) + CJ lam th * 1 := by
        have := S_exp_le hx (th := th); have := S_one_le (x := x); have := Q_nonneg x
        gcongr; linarith
    _ = _ := by unfold rho; ring

def CT (lam th : ℝ) : ℝ := cc (lam-th)/cc lam * (1 + exp (th^2/2)) + 2*exp (2*lam^2)/(lam*cc lam)
lemma T_exp_ge (hl : 0 < lam) {th : ℝ} (h1 : th < lam) (h0 : 0 ≤ th) {x : ℝ} (hx : 0 ≤ x) :
    rho lam th * exp (th*x) - CT lam th ≤ T lam (fun s => exp (th*s)) x := by
  have hE := good_exp h0 (le_refl th)
  have c1 := cc_pos (show 0 < lam-th by linarith); have c2 := cc_pos hl
  set C0 := 2*exp (2*lam^2)/(lam*cc lam) with hC0
  have hC : 0 ≤ C0 := by rw [hC0]; positivity
  have g1 : Good th fun s => (0:ℝ) + (cc (lam-th)/cc lam) * exp (th*s) :=
    good_lin (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good th fun _ => (0:ℝ)) hE _
  have g2 := good_lin g1 (good_one h0) (-C0)
  have s0 : S (fun _ => (0:ℝ)) x = 0 := by simp [S]
  have e : S (fun s => ((0:ℝ) + (cc (lam-th)/cc lam) * exp (th*s)) + (-C0) * 1) x
      = cc (lam-th)/cc lam * S (fun s => exp (th*s)) x + (-C0) * S (fun _ => 1) x := by
    rw [S_lin hx g1 (good_one h0), S_lin hx (⟨measurable_const, 0, le_rfl, fun s _ => by simp⟩ : Good th fun _ => (0:ℝ)) hE, s0, zero_add]
  have h2 : S (fun s => ((0:ℝ) + (cc (lam-th)/cc lam) * exp (th*s)) + (-C0) * 1) x ≤ T lam (fun s => exp (th*s)) x :=
    S_mono hx g2 (J_good hl h0 h1 hE) fun y hy => by
      have := J_exp_ge hl h1 h0 hy.le; rw [← hC0] at this; linarith
  rw [e] at h2
  have a1 := mul_le_mul_of_nonneg_left (S_exp_ge hx h0) (show 0 ≤ cc (lam-th)/cc lam by positivity)
  have a2 : C0 * S (fun _ => 1) x ≤ C0 * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [S_one_le (x := x), Q_nonneg x]) hC
  have e3 : rho lam th * exp (th*x) - CT lam th
      = cc (lam-th)/cc lam * (exp (th^2/2) * exp (th*x) - (1 + exp (th^2/2))) - C0 := by unfold rho CT; rw [← hC0]; ring
  rw [e3]; linarith
end CW

end PartC
end

/-! # Part E -/
section
open MeasureTheory Set Filter Topology Real
noncomputable section PartE
namespace CW
variable {lam k : ℝ}

/-- `Q(u+δ)/Q(u)` is nonincreasing in u -/
lemma Q_ratio {u u' d : ℝ} (hu : u ≤ u') (hd : 0 ≤ d) : Q (u'+d) * Q u ≤ Q (u+d) * Q u' := by
  have sh : ∀ v, Q (v+d) = ∫ t in Ioi v, q (t+d) := fun v => by
    have h := (measurePreserving_add_right volume d).setIntegral_preimage_emb
      (measurableEmbedding_addRight d) q (Ioi (v+d))
    have e : (fun s => s + d) ⁻¹' Ioi (v+d) = Ioi v := by ext s; simp
    rw [e] at h; exact h.symm
  have hi : Integrable fun t => q (t+d) := q_int.comp_add_right d
  set g := exp (-d*u' - d^2/2) with hg
  have qd : ∀ t, q (t+d) = exp (-d*t - d^2/2) * q t := fun t => by
    unfold q; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have split : ∀ {f : ℝ → ℝ}, Integrable f → ∫ t in Ioi u, f t = (∫ t in Ioc u u', f t) + ∫ t in Ioi u', f t := by
    intro f hf
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
      Ioc_union_Ioi_eq_Ioi hu]
  have s1 := split hi
  have s2 := split q_int
  have a1 : ∫ t in Ioi u', q (t+d) ≤ g * Q u' := by
    unfold Q; rw [← integral_const_mul]
    refine setIntegral_mono_on hi.integrableOn (q_int.const_mul g).integrableOn measurableSet_Ioi fun t ht => ?_
    rw [qd]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp ht])) (q_pos t).le
  have a2 : g * (∫ t in Ioc u u', q t) ≤ ∫ t in Ioc u u', q (t+d) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (q_int.const_mul g).integrableOn hi.integrableOn measurableSet_Ioc fun t ht => ?_
    rw [qd]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (q_pos t).le
  have e1 : Q u = (∫ t in Ioc u u', q t) + Q u' := s2
  have e2 : Q (u+d) = (∫ t in Ioc u u', q (t+d)) + ∫ t in Ioi u', q (t+d) := by rw [sh]; exact s1
  have p1 := Q_nonneg u'
  have p2 : 0 ≤ ∫ t in Ioc u u', q t := setIntegral_nonneg measurableSet_Ioc fun t _ => (q_pos t).le
  rw [e2, sh u', e1]
  set X := ∫ t in Ioi u', q (t+d); set Y := ∫ t in Ioc u u', q (t+d); set W := ∫ t in Ioc u u', q t
  have b1 := mul_le_mul_of_nonneg_right a1 p2
  have b2 := mul_le_mul_of_nonneg_right a2 p1
  nlinarith

/-- odd extension of the values on the positive half-line -/
def oddx (f : ℝ → ℝ) (s : ℝ) : ℝ := if 0 < s then f s else if s < 0 then - f (-s) else 0
lemma oddx_pos {f : ℝ → ℝ} {s : ℝ} (h : 0 < s) : oddx f s = f s := by simp [oddx, h]
lemma oddx_neg (f : ℝ → ℝ) (s : ℝ) : oddx f (-s) = - oddx f s := by
  unfold oddx; rcases lt_trichotomy s 0 with h | h | h
  · simp [h, h.le, h.not_gt]
  · simp [h]
  · simp [h, h.le, h.not_gt]
lemma oddx_meas {f : ℝ → ℝ} (h : Measurable f) : Measurable (oddx f) :=
  Measurable.ite measurableSet_Ioi h (Measurable.ite measurableSet_Iio (h.comp measurable_neg).neg measurable_const)
lemma oddx_nonneg {f : ℝ → ℝ} (h : ∀ s, 0 < s → 0 ≤ f s) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ oddx f s := by
  rcases hs.eq_or_lt with h0 | h0
  · simp [oddx, ← h0]
  · rw [oddx_pos h0]; exact h s h0
lemma oddx_mono {f : ℝ → ℝ} (h0 : ∀ s, 0 < s → 0 ≤ f s) (hm : MonotoneOn f (Ioi 0)) : Monotone (oddx f) := by
  have key : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → oddx f s ≤ oddx f t := fun {s t} hs hst => by
    rcases hs.eq_or_lt with h | h
    · rw [← h]; have := oddx_nonneg h0 (hs.trans hst); simpa [oddx] using this
    · rw [oddx_pos h, oddx_pos (h.trans_le hst)]; exact hm h (h.trans_le hst) hst
  intro s t hst
  rcases le_total 0 s with hs | hs
  · exact key hs hst
  · have e : oddx f s = - oddx f (-s) := by rw [oddx_neg, neg_neg]
    rcases le_total 0 t with ht | ht
    · have a := oddx_nonneg h0 ht; have b := oddx_nonneg h0 (neg_nonneg.mpr hs); rw [e]; linarith
    · have e' : oddx f t = - oddx f (-t) := by rw [oddx_neg, neg_neg]
      rw [e, e']; exact neg_le_neg (key (neg_nonneg.mpr ht) (neg_le_neg hst))

/-- J keeps monotone functions monotone. -/
lemma J_monotone (hl : 0 < lam) (hk : k < lam) {f : ℝ → ℝ} (hf : Good k f) (h0 : ∀ s, 0 < s → 0 ≤ f s)
    (hm : MonotoneOn f (Ioi 0)) {y y' : ℝ} (hy : 0 ≤ y) (hyy : y ≤ y') : J lam f y ≤ J lam f y' := by
  have hF := oddx_mono h0 hm
  have hD := D_pos hl hy; have hD' := D_pos hl (hy.trans hyy)
  set m := J lam f y with hmd
  have hA : A lam f y = m * D lam y := by rw [hmd]; unfold J; field_simp
  set r : ℝ → ℝ := fun s => Q (y'-s)/Q (y-s) with hr
  have r0 : ∀ s, 0 ≤ r s := fun s => div_nonneg (Q_nonneg _) (Q_nonneg _)
  have r1 : ∀ s, r s ≤ 1 := fun s => (div_le_one (Q_pos _)).mpr (Q_anti (by linarith))
  have rm : ∀ {s t}, s ≤ t → r s ≤ r t := fun {s t} hst => by
    simp only [hr]; rw [div_le_div_iff₀ (Q_pos _) (Q_pos _)]
    have := Q_ratio (show y - t ≤ y - s by linarith) (show 0 ≤ y'-y by linarith)
    have e1 : y - s + (y'-y) = y'-s := by ring
    have e2 : y - t + (y'-y) = y'-t := by ring
    rw [e1, e2] at this; exact this
  set c := sSup (r '' {s | oddx f s ≤ m}) with hc
  have bdd : BddAbove (r '' {s | oddx f s ≤ m}) := ⟨1, by rintro _ ⟨s, -, rfl⟩; exact r1 s⟩
  have cross : ∀ s, 0 ≤ (oddx f s - m) * (r s - c) := fun s => by
    rcases le_or_gt (oddx f s) m with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (le_csSup bdd ⟨s, h, rfl⟩))
    · refine mul_nonneg (by linarith) (sub_nonneg.mpr (Real.sSup_le ?_ (r0 s)))
      rintro _ ⟨t, ht, rfl⟩
      exact rm (le_of_not_gt fun hts => absurd (hF hts.le) (not_le.mpr (lt_of_le_of_lt ht h)))
  have crossQ : ∀ s, 0 ≤ (oddx f s - m) * (Q (y'-s) - c * Q (y-s)) := fun s => by
    have : Q (y'-s) - c * Q (y-s) = (r s - c) * Q (y-s) := by
      simp only [hr]; have := (Q_pos (y-s)).ne'; field_simp
    rw [this, ← mul_assoc]; exact mul_nonneg (cross s) (Q_nonneg _)
  have int : ∀ z, IntegrableOn (fun s => exp (-lam*s) * (Q (z-s) - Q (z+s)) * f s
      - m * (exp (-lam*s) * (Q (z-s) + Q (z+s)))) (Ioi 0) := fun z =>
    (A_int hk hf z).sub ((D_int hl z).const_mul m)
  have val : ∀ z, ∫ s in Ioi 0, (exp (-lam*s) * (Q (z-s) - Q (z+s)) * f s
      - m * (exp (-lam*s) * (Q (z-s) + Q (z+s)))) = A lam f z - m * D lam z := fun z => by
    rw [integral_sub (A_int hk hf z) ((D_int hl z).const_mul m), integral_const_mul]; rfl
  have main : 0 ≤ (A lam f y' - m * D lam y') - c * (A lam f y - m * D lam y) := by
    rw [← val y', ← val y, ← integral_const_mul, ← integral_sub (int y') ((int y).const_mul c)]
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    have a1 := crossQ s; have a2 := crossQ (-s)
    rw [oddx_neg, oddx_pos hs, sub_neg_eq_add, sub_neg_eq_add] at a2
    rw [oddx_pos hs] at a1
    have := mul_nonneg (exp_pos (-lam*s)).le (add_nonneg a1 a2)
    refine this.trans_eq ?_; ring
  rw [hA, sub_self, mul_zero, sub_zero] at main
  unfold J; rw [le_div_iff₀ hD']; linarith

/-! ### S as a convolution on the line -/
lemma oddx_bound {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ s, 0 < s → |g s| ≤ C * exp (k*s)) (s : ℝ) :
    |oddx g s| ≤ C * (exp (k*s) + exp (-k*s)) := by
  have p1 := mul_nonneg hC (exp_pos (k*s)).le; have p2 := mul_nonneg hC (exp_pos (-k*s)).le
  unfold oddx; split_ifs with h h'
  · have := hb s h; linarith
  · rw [abs_neg]; have := hb (-s) (by linarith)
    have e : k * -s = -k*s := by ring
    rw [e] at this; linarith
  · rw [abs_zero]; linarith
lemma conv_int {g : ℝ → ℝ} (hg : Good k g) (x : ℝ) : Integrable fun y => q (x-y) * oddx g y := by
  obtain ⟨m, C, hC, hb⟩ := hg
  have h1 := ((conv_exp_int k x).add (conv_exp_int (-k) x)).const_mul C
  have hq := q_cont.measurable; have ho := oddx_meas m
  refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (q_pos _).le, Real.norm_eq_abs]
  calc q (x-y) * |oddx g y| ≤ q (x-y) * (C * (exp (k*y) + exp (-k*y))) :=
        mul_le_mul_of_nonneg_left (oddx_bound hC hb y) (q_pos _).le
    _ = _ := by simp only [Pi.add_apply]; ring
lemma S_conv {g : ℝ → ℝ} (hg : Good k g) (x : ℝ) (h : IntegrableOn (fun y => (q (x-y) - q (x+y)) * g y) (Ioi 0)) :
    S g x = ∫ y, q (x-y) * oddx g y := by
  rw [fold (conv_int hg x), ← integral_add (conv_int hg x).integrableOn (fold_int (conv_int hg x))]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  show _ = q (x-y) * oddx g y + q (x - -y) * oddx g (-y)
  rw [oddx_neg, oddx_pos hy, sub_neg_eq_add]; ring
lemma conv_shift (g : ℝ → ℝ) (x : ℝ) : ∫ y, q (x-y) * oddx g y = ∫ z, q z * oddx g (x-z) := by
  rw [← integral_sub_left_eq_self (fun z => q z * oddx g (x-z)) volume x]
  simp
lemma conv_int' {g : ℝ → ℝ} (hg : Good k g) (x : ℝ) : Integrable fun z => q z * oddx g (x-z) := by
  have := (conv_int hg x).comp_sub_left x
  simpa using this
lemma conv_mono {g : ℝ → ℝ} (hg : Good k g) (h0 : ∀ s, 0 < s → 0 ≤ g s) (hm : MonotoneOn g (Ioi 0)) :
    Monotone fun x => ∫ y, q (x-y) * oddx g y := fun x x' h => by
  simp only [conv_shift]
  exact integral_mono (conv_int' hg x) (conv_int' hg x') fun z =>
    mul_le_mul_of_nonneg_left (oddx_mono h0 hm (by linarith)) (q_pos z).le
end CW

end PartE
end

/-! # Part D -/
section
open MeasureTheory Set Filter Topology Real
noncomputable section PartD
namespace CW
variable {lam k : ℝ}

lemma rho_eq {th : ℝ} (hl : 0 < lam) (h : th < lam) : rho lam th = lam/(lam-th) * exp (th^2 - lam*th) := by
  have h1 : lam - th ≠ 0 := by linarith
  have e : exp ((lam-th)^2/2) * exp (th^2/2) = exp (th^2 - lam*th) * exp (lam^2/2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e0 := (exp_pos (lam^2/2)).ne'
  unfold rho cc
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_iff e0, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_right_comm, e]
  field_simp

/-- Parameters: for every t in (0,1) there is λ with factor 1 at k = tλ and factor below 1 at k/2. -/
lemma params {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ lam, 0 < lam ∧ rho lam (t*lam) = 1 ∧ rho lam (t*lam/2) < 1 := by
  have h1' : 0 < 1 - t := by linarith
  set L := -Real.log (1-t) with hL
  have hL0 : 0 < L := by rw [hL]; have := Real.log_neg h1' (by linarith); linarith
  have he : exp (-L) = 1 - t := by rw [hL, neg_neg, Real.exp_log h1']
  set lam := √(L/(t*(1-t))) with hlam
  have hl : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hl2 : lam^2 = L/(t*(1-t)) := Real.sq_sqrt (by positivity)
  have hl3 : lam^2*(t*(1-t)) = L := by rw [hl2]; field_simp
  refine ⟨lam, hl, ?_, ?_⟩
  · rw [rho_eq hl (by nlinarith)]
    have e1 : (t*lam)^2 - lam*(t*lam) = -L := by rw [← hl3]; ring
    rw [e1, he]; have : lam - t*lam ≠ 0 := by have : 0 < lam*(1-t) := by positivity
                                              linarith
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq this]; ring
  · rw [rho_eq hl (by nlinarith)]
    have e1 : (t*lam/2)^2 - lam*(t*lam/2) ≤ -L/2 := by
      have : 0 ≤ lam^2*t^2 := by positivity
      rw [← hl3]; nlinarith
    have e2 : exp (-L/2) < 1 - t/2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
      rw [← Real.exp_nat_mul]
      have : ((2:ℕ):ℝ) * (-L/2) = -L := by push_cast; ring
      rw [this, he]; nlinarith [sq_pos_of_pos h0]
    have e3 : lam/(lam - t*lam/2) = 1/(1-t/2) := by
      have : (1 - t/2) ≠ 0 := by linarith
      have h5 : lam - t*lam/2 = lam*(1-t/2) := by ring
      rw [h5]; field_simp
    rw [e3, one_div, inv_mul_lt_iff₀ (by linarith), mul_one]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr e1) e2

/-- what the construction delivers -/
structure Sol (lam k : ℝ) (f : ℝ → ℝ) : Prop where
  good : Good k f
  mono : Monotone f
  zero : ∀ s, s ≤ 0 → f s = 0
  fix : ∀ x, 0 < x → T lam f x = f x
  tail : ∃ C, 0 ≤ C ∧ ∀ x, 0 < x → |f x - exp (k*x)| ≤ C * exp (k/2*x)

lemma T_monoOn (hl : 0 < lam) (hk0 : 0 ≤ k) (hk : k < lam) {f : ℝ → ℝ} (hf : Good k f)
    (h0 : ∀ s, 0 < s → 0 ≤ f s) (hm : MonotoneOn f (Ioi 0)) {x x' : ℝ} (hx : 0 ≤ x) (h : x ≤ x') :
    T lam f x ≤ T lam f x' := by
  have g := J_good hl hk0 hk hf
  unfold T
  rw [S_conv g x (S_int hx g), S_conv g x' (S_int (hx.trans h) g)]
  exact conv_mono g (fun s hs => J_nonneg hl h0 hs.le)
    (fun a ha b _ hab => J_monotone hl hk hf h0 hm (le_of_lt ha) hab) h

theorem exists_sol (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) (r1 : rho lam k = 1) (r2 : rho lam (k/2) < 1) :
    ∃ f, Sol lam k f := by
  have c1 := cc_pos (show 0 < lam-k by linarith); have c2 := cc_pos hl
  have c3 := cc_pos (show 0 < lam-k/2 by linarith)
  set r := rho lam (k/2) with hr
  have hr0 : 0 < 1 - r := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = CT lam k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = CJ lam (k/2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = CJ lam k := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; unfold CT; positivity
  have b0 : 0 ≤ b := by rw [hb]; unfold CJ; positivity
  have c0 : 0 ≤ c := by rw [hc]; unfold CJ; positivity
  have G1 : Good k fun s => exp (k*s) := good_exp hk0.le le_rfl
  have G2 : Good k fun s => exp (k/2*s) := good_exp hk0.le (by linarith)
  have G3 : Good k fun _ => (1:ℝ) := good_one hk0.le
  have sq : ∀ s, exp (k*s) = exp (k/2*s) * exp (k/2*s) := fun s => by rw [← Real.exp_add]; congr 1; ring
  -- subsolution
  obtain ⟨M, hM⟩ : ∃ M, M = (a+b)/(1-r) + 1 := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM]; have : 0 ≤ (a+b)/(1-r) := by positivity
                        linarith
  have M2 : a + b ≤ M*(1-r) := by rw [hM, add_mul, div_mul_cancel₀ _ hr0.ne']; linarith
  set l : ℝ → ℝ := fun s => max (exp (k*s) + (-M) * exp (k/2*s)) 0 with hldef
  have Glin := good_lin G1 G2 (-M)
  have l0 : ∀ s, 0 ≤ l s := fun s => le_max_right _ _
  have lz : ∀ s, s ≤ 0 → l s = 0 := fun s hs => by
    refine max_eq_right ?_
    have : exp (k/2*s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [sq]; nlinarith [exp_pos (k/2*s)]
  have lm : Monotone l := fun s t hst => by
    have e : exp (k/2*s) ≤ exp (k/2*t) := Real.exp_le_exp.mpr (by nlinarith)
    refine max_le ?_ (l0 t)
    rcases le_total (exp (k/2*s)) M with h | h
    · refine le_trans ?_ (l0 t); rw [sq]; nlinarith [exp_pos (k/2*s)]
    · refine le_trans ?_ (le_max_left _ _); rw [sq, sq]
      have := mul_le_mul e (sub_le_sub_right e M) (by linarith) (exp_pos _).le
      nlinarith
  have Gl : Good k l := by
    refine ⟨Glin.1.max measurable_const, 1, zero_le_one, fun s _ => ?_⟩
    rw [abs_of_nonneg (l0 s), one_mul]
    exact max_le (by nlinarith [exp_pos (k/2*s)]) (exp_pos _).le
  have lsub : ∀ x, 0 < x → l x ≤ T lam l x := fun x hx => by
    refine max_le ?_ (T_nonneg hl (fun s _ => l0 s) hx.le)
    rcases le_total (exp (k/2*x)) M with h | h
    · refine le_trans ?_ (T_nonneg hl (fun s _ => l0 s) hx.le); rw [sq]; nlinarith [exp_pos (k/2*x)]
    · have h1 := T_mono hl hk0.le hk Glin Gl (fun s _ => le_max_left _ _) hx.le
      rw [T_lin hl hk0.le hk G1 G2 (-M) hx.le] at h1
      have h2 := T_exp_ge hl hk hk0.le hx.le
      have h3 := T_exp_le hl (show k/2 < lam by linarith) (by linarith) hx.le
      rw [r1, one_mul, ← ha] at h2; rw [← hr, ← hb] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ M by linarith)
      have h5 : M*(1-r)*M ≤ M*(1-r)*exp (k/2*x) := mul_le_mul_of_nonneg_left h (by positivity)
      have h6 : (a+b)*M ≤ M*(1-r)*M := mul_le_mul_of_nonneg_right M2 (by linarith)
      have h7 : a ≤ a*M := le_mul_of_one_le_right a0 M1
      nlinarith
  -- supersolution
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = 2/k*((c+b)/(1-r)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (c+b)/Q x0 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; have := Q_pos x0; positivity
  have Gu0 := good_lin G1 G2 1
  have Gu := good_lin Gu0 G3 B
  set u : ℝ → ℝ := fun s => exp (k*s) + 1*exp (k/2*s) + B*1 with hu
  have usup : ∀ x, 0 < x → T lam u x ≤ u x := fun x hx => by
    have e : T lam u x = T lam (fun s => exp (k*s)) x + 1*T lam (fun s => exp (k/2*s)) x + B*T lam (fun _ => 1) x := by
      rw [hu, T_lin hl hk0.le hk Gu0 G3 B hx.le, T_lin hl hk0.le hk G1 G2 1 hx.le]
    have h1 := T_exp_le hl hk hk0.le hx.le
    have h2 := T_exp_le hl (show k/2 < lam by linarith) (by linarith) hx.le
    rw [r1, ← hc] at h1; rw [← hr, ← hb] at h2
    have h3 : T lam (fun _ => 1) x ≤ 1 - Q x := by
      refine le_trans (S_mono hx.le (J_good hl hk0.le hk G3) G3 fun y hy => J_one_le hl hy.le) S_one_le
    have h4 := mul_le_mul_of_nonneg_left h3 B0
    have h5 : c + b ≤ (1-r)*exp (k/2*x) + B*Q x := by
      have p1 : 0 ≤ (1-r)*exp (k/2*x) := by positivity
      have p2 : 0 ≤ B*Q x := mul_nonneg B0 (Q_nonneg x)
      rcases le_total x x0 with h | h
      · have : B*Q x0 ≤ B*Q x := mul_le_mul_of_nonneg_left (Q_anti h) B0
        have e2 : B*Q x0 = c+b := by rw [hB]; exact div_mul_cancel₀ _ (Q_pos x0).ne'
        linarith
      · have q1 : (c+b)/(1-r) ≤ k/2*x := by
          have : k/2*x0 = (c+b)/(1-r) := by rw [hx0]; field_simp
          rw [← this]; exact mul_le_mul_of_nonneg_left h (by linarith)
        have q2 : (c+b)/(1-r) ≤ exp (k/2*x) := q1.trans (by have := Real.add_one_le_exp (k/2*x); linarith)
        have q3 := (div_le_iff₀ hr0).mp q2
        linarith
    rw [e, hu]; simp only; nlinarith
  have lu : ∀ s, 0 < s → l s ≤ u s := fun s _ => by
    have := exp_pos (k*s); have := exp_pos (k/2*s)
    refine max_le ?_ (by simp only [hu]; linarith)
    simp only [hu]; nlinarith
  -- iteration
  set Tp : (ℝ → ℝ) → ℝ → ℝ := fun f x => if 0 < x then T lam f x else 0 with hTp
  set F : ℕ → ℝ → ℝ := fun n => Tp^[n] l with hF
  have Fs : ∀ n, F (n+1) = Tp (F n) := fun n => Function.iterate_succ_apply' _ _ _
  have sandwich : ∀ {f : ℝ → ℝ}, Measurable f → (∀ s, 0 < s → l s ≤ f s ∧ f s ≤ u s) → Good k f := by
    intro f hm h
    obtain ⟨-, C, hC, hbd⟩ := Gu
    refine ⟨hm, C, hC, fun s hs => ?_⟩
    rw [abs_of_nonneg ((l0 s).trans (h s hs).1)]
    exact (h s hs).2.trans ((le_abs_self _).trans (hbd s hs))
  have inv : ∀ n, Measurable (F n) ∧ (∀ s, 0 < s → l s ≤ F n s ∧ F n s ≤ u s) ∧ Monotone (F n) ∧ ∀ s, s ≤ 0 → F n s = 0 := by
    intro n
    induction n with
    | zero => exact ⟨Gl.1, fun s hs => ⟨le_rfl, lu s hs⟩, lm, lz⟩
    | succ n ih =>
      obtain ⟨hm, hs, hmo, hz⟩ := ih
      have gF := sandwich hm hs
      have pos : ∀ s, 0 < s → 0 ≤ F n s := fun s h => (l0 s).trans (hs s h).1
      rw [Fs]
      refine ⟨Measurable.ite measurableSet_Ioi (S_meas (J_meas hm)) measurable_const, fun s h => ?_, ?_, fun s h => ?_⟩
      · simp only [hTp, if_pos h]
        exact ⟨(lsub s h).trans (T_mono hl hk0.le hk Gl gF (fun s h => (hs s h).1) h.le),
          (T_mono hl hk0.le hk gF Gu (fun s h => (hs s h).2) h.le).trans (usup s h)⟩
      · intro x x' h
        simp only [hTp]
        by_cases hx : 0 < x
        · rw [if_pos hx, if_pos (hx.trans_le h)]
          exact T_monoOn hl hk0.le hk gF pos (hmo.monotoneOn _) hx.le h
        · rw [if_neg hx]; split_ifs with h2
          · exact T_nonneg hl pos h2.le
          · exact le_rfl
      · simp only [hTp, if_neg (not_lt.mpr h)]
  have gF : ∀ n, Good k (F n) := fun n => sandwich (inv n).1 (inv n).2.1
  have up : ∀ n s, 0 < s → F n s ≤ F (n+1) s := by
    intro n
    induction n with
    | zero => intro s hs; rw [Fs]; simp only [hTp, if_pos hs]; exact lsub s hs
    | succ n ih =>
      intro s hs
      rw [Fs, Fs (n+1)]; simp only [hTp, if_pos hs]
      exact T_mono hl hk0.le hk (gF n) (gF (n+1)) ih hs.le
  have up' : ∀ s, Monotone fun n => F n s := fun s => monotone_nat_of_le_succ fun n => by
    rcases le_or_gt s 0 with h | h
    · rw [(inv n).2.2.2 s h, (inv (n+1)).2.2.2 s h]
    · exact up n s h
  have lim : ∀ s, ∃ v, Tendsto (fun n => F n s) atTop (𝓝 v) := fun s => by
    refine ⟨_, tendsto_atTop_ciSup (up' s) ⟨max (u s) 0, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    rcases le_or_gt s 0 with h | h
    · simp only [(inv n).2.2.2 s h]; exact le_max_right _ _
    · exact ((inv n).2.1 s h).2.trans (le_max_left _ _)
  choose f hf using lim
  have fm : Measurable f := measurable_of_tendsto_metrizable (fun n => (inv n).1) (tendsto_pi_nhds.mpr hf)
  have fs : ∀ s, 0 < s → l s ≤ f s ∧ f s ≤ u s := fun s hs =>
    ⟨ge_of_tendsto' (hf s) fun n => ((inv n).2.1 s hs).1, le_of_tendsto' (hf s) fun n => ((inv n).2.1 s hs).2⟩
  have Gf := sandwich fm fs
  have fpos : ∀ s, 0 < s → 0 ≤ f s := fun s hs => (l0 s).trans (fs s hs).1
  -- passage to the limit
  have limA : ∀ y, Tendsto (fun n => A lam (F n) y) atTop (𝓝 (A lam f y)) := fun y => by
    refine tendsto_integral_of_dominated_convergence (fun s => exp (-lam*s) * (Q (y-s) - Q (y+s)) * u s)
      (fun n => (A_int hk (gF n) y).aestronglyMeasurable) (A_int hk Gu y) (fun n => ?_)
      (ae_of_all _ fun s => (hf s).const_mul _)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    have hs := mem_Ioi.mp hs
    have i := (inv n).2.1 s hs
    rw [norm_mul, Real.norm_of_nonneg (k2_nonneg hs), Real.norm_of_nonneg ((l0 s).trans i.1)]
    exact mul_le_mul_of_nonneg_left i.2 (k2_nonneg hs)
  have limT : ∀ x, 0 < x → Tendsto (fun n => T lam (F n) x) atTop (𝓝 (T lam f x)) := fun x hx => by
    refine tendsto_integral_of_dominated_convergence (fun y => (q (x-y) - q (x+y)) * J lam u y)
      (fun n => (S_int hx.le (J_good hl hk0.le hk (gF n))).aestronglyMeasurable)
      (S_int hx.le (J_good hl hk0.le hk Gu)) (fun n => ?_)
      (ae_of_all _ fun y => ((limA y).div_const _).const_mul _)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    have hy := mem_Ioi.mp hy
    rw [norm_mul, Real.norm_of_nonneg (k1_nonneg hx.le hy),
      Real.norm_of_nonneg (J_nonneg hl (fun s hs => (l0 s).trans ((inv n).2.1 s hs).1) hy.le)]
    exact mul_le_mul_of_nonneg_left (J_mono hl hk (gF n) Gu (fun s hs => ((inv n).2.1 s hs).2) hy.le)
      (k1_nonneg hx.le hy)
  refine ⟨f, Gf, fun s t h => le_of_tendsto_of_tendsto' (hf s) (hf t) fun n => (inv n).2.2.1 h,
    fun s hs => tendsto_nhds_unique (hf s) (by simp only [(inv _).2.2.2 s hs]; exact tendsto_const_nhds),
    fun x hx => ?_, M + 1 + B, by positivity, fun x hx => ?_⟩
  · refine tendsto_nhds_unique (limT x hx) ?_
    have := (tendsto_add_atTop_iff_nat 1).mpr (hf x)
    refine this.congr fun n => ?_
    rw [Fs]; simp only [hTp, if_pos hx]
  · have h1 := (le_max_left _ _).trans (fs x hx).1
    have h2 := (fs x hx).2; simp only [hu] at h2
    have h3 : 1 ≤ exp (k/2*x) := Real.one_le_exp (by positivity)
    have h4 : B ≤ B*exp (k/2*x) := le_mul_of_one_le_right B0 h3
    have h5 : 0 ≤ M*exp (k/2*x) := by positivity
    rw [abs_le]; constructor <;> nlinarith
end CW

end PartD
end

/-! # Part F -/
section
open MeasureTheory Set Filter Topology Real
noncomputable section PartF
namespace CW
variable {lam k : ℝ} {f : ℝ → ℝ}

lemma Sol.nonneg (hf : Sol lam k f) (s : ℝ) : 0 ≤ f s := by
  rcases le_total s 0 with h | h
  · rw [hf.zero s h]
  · rw [← hf.zero 0 le_rfl]; exact hf.mono h

/-- the book in units of σ -/
def H (lam : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := oddx (J lam f)

lemma Sol.J_pos (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) {y : ℝ} (hy : 0 < y) : 0 < J lam f y := by
  refine div_pos ?_ (D_pos hl hy.le)
  obtain ⟨C, hC, hb⟩ := hf.tail
  have hs1 : ∀ s, 2*C/k < s → 0 < f s := fun s hs => by
    have h0 : 0 ≤ 2*C/k := by positivity
    have := (abs_le.mp (hb s (by linarith))).1
    have h1 : C < k/2*s := by rw [div_lt_iff₀ hk0] at hs; linarith
    have h2 := Real.add_one_le_exp (k/2*s)
    have sq : exp (k*s) = exp (k/2*s) * exp (k/2*s) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith [exp_pos (k/2*s)]
  have hQ : ∀ s, 0 < s → 0 < Q (y-s) - Q (y+s) := fun s hs => by
    have : StrictAnti Q := strictAnti_of_hasDerivAt_neg Q_hasDeriv fun x => by linarith [q_pos x]
    linarith [this (show y - s < y + s by linarith)]
  unfold A
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
    (ae_of_all _ fun s hs => mul_nonneg (k2_nonneg hs) (hf.nonneg s))) (A_int hk hf.good y)]
  have h0 : 0 ≤ 2*C/k := by positivity
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioi (2*C/k) ⊆ _ from fun s hs => ?_))
  · simp
  · have hs := mem_Ioi.mp hs
    exact ⟨(mul_pos (mul_pos (exp_pos _) (hQ s (by linarith))) (hs1 s hs)).ne', mem_Ioi.mpr (by linarith)⟩

lemma Sol.H_mono (hf : Sol lam k f) (hl : 0 < lam) (hk : k < lam) : Monotone (H lam f) :=
  oddx_mono (fun _ hs => J_nonneg hl (fun s _ => hf.nonneg s) hs.le)
    (fun _ ha _ _ hab => J_monotone hl hk hf.good (fun s _ => hf.nonneg s) (hf.mono.monotoneOn _) (le_of_lt ha) hab)

/-- the fixed point on the whole line -/
lemma Sol.conv (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) (x : ℝ) :
    oddx f x = ∫ y, q (x-y) * H lam f y := by
  have g := J_good hl hk0.le hk hf.good
  have pos : ∀ x, 0 < x → oddx f x = ∫ y, q (x-y) * H lam f y := fun x hx => by
    rw [oddx_pos hx, ← hf.fix x hx]; exact S_conv g x (S_int hx.le g)
  have odd : ∀ x, ∫ y, q (-x-y) * H lam f y = - ∫ y, q (x-y) * H lam f y := fun x => by
    rw [← integral_neg, ← integral_neg_eq_self (fun y => q (-x-y) * H lam f y)]
    congr 1; ext y
    have : -x - -y = -(x-y) := by ring
    rw [this, q_even]; unfold H; rw [oddx_neg]; ring
  rcases lt_trichotomy x 0 with h | h | h
  · have := pos (-x) (by linarith); rw [oddx_neg, odd] at this; linarith
  · subst h; have := odd 0; rw [neg_zero] at this
    have e : ∫ y, q (0-y) * H lam f y = 0 := by linarith
    rw [e]; simp [oddx]
  · exact pos x h
lemma Sol.H_int (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) (x : ℝ) :
    Integrable fun z => q z * H lam f (z+x) := by
  have := (conv_int (J_good hl hk0.le hk hf.good) x).comp_add_right x
  refine this.congr (ae_of_all _ fun z => ?_)
  show q (x-(z+x)) * oddx (J lam f) (z+x) = _
  have : x-(z+x) = -z := by ring
  rw [this, q_even]; rfl
lemma Sol.conv' (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) (x : ℝ) :
    oddx f x = ∫ z, q z * H lam f (z+x) := by
  rw [hf.conv hl hk0 hk, ← integral_add_right_eq_self (fun y => q (x-y) * H lam f y) x]
  congr 1; ext z
  have : x-(z+x) = -z := by ring
  rw [this, q_even]

lemma Sol.strict (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) : StrictMono (oddx f) := by
  intro x x' h
  rw [hf.conv' hl hk0 hk x, hf.conv' hl hk0 hk x', ← sub_pos, ← integral_sub (hf.H_int hl hk0 hk x') (hf.H_int hl hk0 hk x)]
  have hm := hf.H_mono hl hk
  rw [integral_pos_iff_support_of_nonneg]
  · refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (-x') (-x) ⊆ _ from fun z hz => ?_))
    · simp [h]
    · have h1 : 0 < H lam f (z+x') := by
        have p : 0 < z+x' := by linarith [hz.1]
        unfold H; rw [oddx_pos p]; exact hf.J_pos hl hk0 hk p
      have h2 : H lam f (z+x) < 0 := by
        have p : 0 < -(z+x) := by linarith [hz.2]
        have := hf.J_pos hl hk0 hk p
        have e : H lam f (z+x) = - oddx (J lam f) (-(z+x)) := by unfold H; rw [oddx_neg, neg_neg]
        rw [e, oddx_pos p]; linarith
      have := q_pos z
      show q z * H lam f (z+x') - q z * H lam f (z+x) ≠ 0
      have : 0 < q z * (H lam f (z+x') - H lam f (z+x)) := mul_pos this (by linarith)
      linarith
  · intro z
    show 0 ≤ q z * H lam f (z+x') - q z * H lam f (z+x)
    have := mul_nonneg (q_pos z).le (sub_nonneg.mpr (hm (show z+x ≤ z+x' by linarith)))
    linarith
  · exact (hf.H_int hl hk0 hk x').sub (hf.H_int hl hk0 hk x)

lemma q_hasDeriv (z : ℝ) : HasDerivAt q (-(z*q z)) z := by
  have h : HasDerivAt (fun z : ℝ => -z^2/2) (-z) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const 2
    convert this using 1; push_cast; ring
  exact (h.exp.const_mul (√(2*π))⁻¹).congr_deriv (by unfold q; ring)

lemma abs_le_exp (z : ℝ) : |z| ≤ exp z + exp (-z) := by
  have h1 := Real.add_one_le_exp z; have h2 := Real.add_one_le_exp (-z)
  have := exp_pos z; have := exp_pos (-z)
  rw [abs_le]; constructor <;> linarith
lemma exp_abs_le (a y : ℝ) : exp (a*|y|) ≤ exp (a*y) + exp (-a*y) := by
  have := exp_pos (a*y); have := exp_pos (-a*y)
  rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith
  · have : a * -y = -a*y := by ring
    rw [this]; linarith

/-- derivative of the marginal cost -/
def F' (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z, z * q z * H lam f (z+x)
lemma Sol.deriv (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) (x : ℝ) :
    HasDerivAt (oddx f) (F' lam f x) x := by
  have g := J_good hl hk0.le hk hf.good
  have hHm : Measurable (H lam f) := oddx_meas g.1
  obtain ⟨m, C, hC, hb⟩ := id g
  set R := |x| + 1 with hR
  have hR0 : 0 < R := by positivity
  set a := R + 1 + k with ha
  have hq := q_cont.measurable
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x)
    (F := fun x' y => q (x'-y) * H lam f y) (F' := fun x' y => -((x'-y)*q (x'-y)) * H lam f y)
    (bound := fun y => (2*C*exp R) * (exp (a*y) * q y + exp (-a*y) * q y)) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' => Measurable.aestronglyMeasurable (by fun_prop))
    (conv_int g x) (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun y x' hx' => ?_) (((q_exp_int a).add (q_exp_int (-a))).const_mul _)
    (ae_of_all _ fun y x' _ => ?_)).2
  · have e : (fun x' => ∫ y, q (x'-y) * H lam f y) = oddx f := by ext x'; exact (hf.conv hl hk0 hk x').symm
    rw [e] at key
    have e2 : ∫ y, -((x-y)*q (x-y)) * H lam f y = F' lam f x := by
      unfold F'
      rw [← integral_add_right_eq_self (fun y => -((x-y)*q (x-y)) * H lam f y) x]
      congr 1; ext z
      have : x-(z+x) = -z := by ring
      rw [this, q_even]; ring
    rw [e2] at key; exact key
  · have hx2 : |x'| ≤ R := by
      have h1 : |x'-x| < 1 := by simpa [Real.dist_eq] using hx'
      have h2 := abs_add_le (x'-x) x
      have e : x' - x + x = x' := by ring
      rw [e] at h2; linarith
    have b1 : |x'-y| ≤ exp (R+|y|) := by
      have := abs_sub x' y; have := Real.add_one_le_exp (R+|y|); linarith
    have b2 : q (x'-y) ≤ exp (R*|y|) * q y := by
      unfold q; rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : x'*y ≤ |x'| * |y| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : |x'| * |y| ≤ R*|y| := mul_le_mul_of_nonneg_right hx2 (abs_nonneg y)
      nlinarith [sq_nonneg x']
    have b3 : |H lam f y| ≤ 2*C*exp (k*|y|) := by
      refine (oddx_bound hC hb y).trans ?_
      have h1 : exp (k*y) ≤ exp (k*|y|) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self y) hk0.le)
      have h2 : exp (-k*y) ≤ exp (k*|y|) := Real.exp_le_exp.mpr (by nlinarith [neg_abs_le y])
      nlinarith
    rw [norm_mul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (q_pos _)]
    calc |x'-y| * q (x'-y) * |H lam f y| ≤ exp (R+|y|) * (exp (R*|y|) * q y) * (2*C*exp (k*|y|)) := by
          have := q_pos (x'-y); have := q_pos y; gcongr
      _ = (2*C*exp R) * (exp (a*|y|) * q y) := by
          have : exp (a*|y|) = exp |y| * exp (R*|y|) * exp (k*|y|) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [ha]; ring
          rw [this, Real.exp_add]; ring
      _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (exp_abs_le a y) (q_pos y).le) (by positivity)
  · have h1 : HasDerivAt (fun x' => x'-y) 1 x' := (hasDerivAt_id x').sub_const y
    have := ((q_hasDeriv (x'-y)).comp x' h1).mul_const (H lam f y)
    simpa using this

lemma mom_int (a : ℝ) : Integrable fun z => z * (exp (a*z) * q z) := by
  have h := (q_exp_int (1+a)).add (q_exp_int (-1+a))
  have hq := q_cont.measurable
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
  have p : 0 < exp (a*z) * q z := mul_pos (exp_pos _) (q_pos z)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg p.le]
  refine (mul_le_mul_of_nonneg_right (abs_le_exp z) p.le).trans_eq ?_
  simp only [Pi.add_apply]
  have e1 : exp ((1+a)*z) = exp z * exp (a*z) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : exp ((-1+a)*z) = exp (-z) * exp (a*z) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring
lemma mom (a : ℝ) : ∫ z, z * (exp (a*z) * q z) = a * exp (a^2/2) := by
  have hd : ∀ z, HasDerivAt (fun z => exp (a*z) * q z) (a*(exp (a*z) * q z) - z*(exp (a*z) * q z)) z := fun z => by
    have h1 : HasDerivAt (fun u => exp (a*u)) (exp (a*z) * a) z := by
      simpa using ((hasDerivAt_id z).const_mul a).exp
    convert h1.mul (q_hasDeriv z) using 1; ring
  have := integral_eq_zero_of_hasDerivAt_of_integrable hd (((q_exp_int a).const_mul a).sub (mom_int a)) (q_exp_int a)
  rw [integral_sub ((q_exp_int a).const_mul a) (mom_int a), integral_const_mul, q_exp] at this
  linarith

/-- the book far out -/
lemma Sol.H_tail (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) :
    ∃ C, 0 ≤ C ∧ ∀ y, |H lam f y - cc (lam-k)/cc lam * exp (k*y)| ≤ C * (exp (k/2*y) + exp (-k*y)) := by
  obtain ⟨C, hC, hb⟩ := hf.tail
  have c1 := cc_pos (show 0 < lam-k by linarith); have c2 := cc_pos hl; have c3 := cc_pos (show 0 < lam-k/2 by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = cc (lam-k)/cc lam := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = cc (lam-k/2)/cc lam := ⟨_, rfl⟩
  obtain ⟨b, hb1⟩ : ∃ a, a = CJ lam k := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ a, a = CJ lam (k/2) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, a = 2*exp (2*lam^2)/(lam*cc lam) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have a20 : 0 ≤ a2 := by rw [ha2]; positivity
  have b0 : 0 ≤ b := by rw [hb1]; unfold CJ; positivity
  have b20 : 0 ≤ b2 := by rw [hb2]; unfold CJ; positivity
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have G1 : Good k fun s => exp (k*s) := good_exp hk0.le le_rfl
  have G2 : Good k fun s => exp (k/2*s) := good_exp hk0.le (by linarith)
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = b + d + C*(a2+b2) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  have pos : ∀ y, 0 < y → |J lam f y - a * exp (k*y)| ≤ C1 * exp (k/2*y) := fun y hy => by
    have u := J_mono hl hk hf.good (good_lin G1 G2 C) (fun s hs => by have := (abs_le.mp (hb s hs)).2; linarith) hy.le
    have l := J_mono hl hk (good_lin G1 G2 (-C)) hf.good (fun s hs => by have := (abs_le.mp (hb s hs)).1; linarith) hy.le
    rw [J_lin hk G1 G2] at u l
    have h1 := J_exp_le hl hk hk0.le hy.le
    have h2 := J_exp_le hl (show k/2 < lam by linarith) (by linarith) hy.le
    have h3 := J_exp_ge hl hk hk0.le hy.le
    rw [← ha, ← hb1] at h1; rw [← ha2, ← hb2] at h2; rw [← ha, ← hd] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hC
    have e1 : 1 ≤ exp (k/2*y) := Real.one_le_exp (by positivity)
    have e2 : b ≤ b*exp (k/2*y) := le_mul_of_one_le_right b0 e1
    have e3 : d ≤ d*exp (k/2*y) := le_mul_of_one_le_right d0 e1
    have e4 : C*b2 ≤ C*b2*exp (k/2*y) := le_mul_of_one_le_right (by positivity) e1
    have e5 : C1*exp (k/2*y) = b*exp (k/2*y) + d*exp (k/2*y) + C*a2*exp (k/2*y) + C*b2*exp (k/2*y) := by rw [hC1]; ring
    have e6 : 0 ≤ b*exp (k/2*y) := by positivity
    have e7 : 0 ≤ d*exp (k/2*y) := by positivity
    rw [e5, abs_le]; constructor <;> nlinarith
  obtain ⟨m, C2, hC2, hb'⟩ := J_good hl hk0.le hk hf.good
  refine ⟨C1 + C2 + a, by positivity, fun y => ?_⟩
  rw [← ha]
  have p1 := exp_pos (k/2*y); have p2 := exp_pos (-k*y)
  have mm : 0 ≤ (C2+a)*exp (k/2*y) := by positivity
  have mm2 : 0 ≤ (C1+C2+a)*exp (-k*y) := by positivity
  rcases lt_or_ge 0 y with h | h
  · unfold H; rw [oddx_pos h]; have := pos y h; nlinarith
  · have e1 : exp (k*y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have e2 : 1 ≤ exp (-k*y) := Real.one_le_exp (by nlinarith)
    have hH : |H lam f y| ≤ C2 * exp (-k*y) := by
      unfold H oddx; rw [if_neg (not_lt.mpr h)]; split_ifs with h'
      · rw [abs_neg]; have := hb' (-y) (by linarith)
        have e : k * -y = -k*y := by ring
        rw [e] at this; exact this
      · rw [abs_zero]; positivity
    have t := abs_sub (H lam f y) (a*exp (k*y))
    rw [abs_of_nonneg (show 0 ≤ a*exp (k*y) by positivity)] at t
    have e3 : a*exp (k*y) ≤ a*exp (-k*y) := mul_le_mul_of_nonneg_left (e1.trans e2) a0
    have e4 : 0 ≤ C1*exp (-k*y) := by positivity
    have e5 : 0 ≤ (C1+C2+a)*exp (k/2*y) := by positivity
    nlinarith

lemma Sol.F'_tail (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) (r1 : rho lam k = 1) :
    ∃ C, 0 ≤ C ∧ ∀ x, 0 < x → |F' lam f x - k*exp (k*x)| ≤ C * exp (k/2*x) := by
  obtain ⟨C, hC, hb⟩ := hf.H_tail hl hk0 hk
  set a := cc (lam-k)/cc lam with ha
  have har : a * exp (k^2/2) = 1 := r1
  set w : ℝ → ℝ := fun z => (exp ((1+k/2)*z) * q z + exp ((-1+k/2)*z) * q z) + (exp ((1+(-k))*z) * q z + exp ((-1+(-k))*z) * q z) with hw
  have wi : Integrable w := ((q_exp_int _).add (q_exp_int _)).add ((q_exp_int _).add (q_exp_int _))
  have w0 : ∀ z, 0 ≤ w z := fun z => by have := q_pos z; simp only [hw]; positivity
  refine ⟨C * ∫ z, w z, mul_nonneg hC (integral_nonneg w0), fun x hx => ?_⟩
  have hHm : Measurable (H lam f) := oddx_meas (J_good hl hk0.le hk hf.good).1
  have hq := q_cont.measurable
  have i2 : Integrable fun z => (a*exp (k*x)) * (z*(exp (k*z) * q z)) := (mom_int k).const_mul _
  have bd : ∀ z, ‖z * q z * H lam f (z+x) - (a*exp (k*x)) * (z*(exp (k*z) * q z))‖ ≤ (C*exp (k/2*x)) * w z := fun z => by
    have e0 : z * q z * H lam f (z+x) - (a*exp (k*x)) * (z*(exp (k*z) * q z))
        = z * q z * (H lam f (z+x) - a*exp (k*(z+x))) := by
      have : exp (k*(z+x)) = exp (k*z) * exp (k*x) := by rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [e0, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (q_pos z)]
    have h1 := hb (z+x)
    have e1 : exp (k/2*(z+x)) = exp (k/2*x) * exp (k/2*z) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : exp (-k*(z+x)) ≤ exp (k/2*x) * exp (-k*z) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hk0 hx])
    have h2 : |H lam f (z+x) - a*exp (k*(z+x))| ≤ C*(exp (k/2*x) * (exp (k/2*z) + exp (-k*z))) := by
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC); rw [e1]; linarith
    calc |z| * q z * |H lam f (z+x) - a*exp (k*(z+x))|
        ≤ (exp z + exp (-z)) * q z * (C*(exp (k/2*x) * (exp (k/2*z) + exp (-k*z)))) := by
          have := q_pos z; have := abs_le_exp z; gcongr
      _ = _ := by
          have s1 : exp ((1+k/2)*z) = exp z * exp (k/2*z) := by rw [← Real.exp_add]; congr 1; ring
          have s2 : exp ((-1+k/2)*z) = exp (-z) * exp (k/2*z) := by rw [← Real.exp_add]; congr 1; ring
          have s3 : exp ((1+(-k))*z) = exp z * exp (-k*z) := by rw [← Real.exp_add]; congr 1; ring
          have s4 : exp ((-1+(-k))*z) = exp (-z) * exp (-k*z) := by rw [← Real.exp_add]; congr 1; ring
          simp only [hw]; rw [s1, s2, s3, s4]; ring
  have i3 : Integrable fun z => z * q z * H lam f (z+x) - (a*exp (k*x)) * (z*(exp (k*z) * q z)) :=
    (wi.const_mul (C*exp (k/2*x))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ bd)
  have i1 : Integrable fun z => z * q z * H lam f (z+x) := by
    refine (i3.add i2).congr (ae_of_all _ fun z => ?_); simp
  have e : F' lam f x - k*exp (k*x) = ∫ z, (z * q z * H lam f (z+x) - (a*exp (k*x)) * (z*(exp (k*z) * q z))) := by
    rw [integral_sub i1 i2, integral_const_mul, mom]
    have : a*exp (k*x) * (k*exp (k^2/2)) = k*exp (k*x)*(a*exp (k^2/2)) := by ring
    rw [this, har, mul_one]; rfl
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (wi.const_mul (C*exp (k/2*x))) (ae_of_all _ bd)).trans_eq ?_
  rw [integral_const_mul]; ring

/-- from a bound to a limit -/
lemma lim_of_bound (hk0 : 0 < k) {g : ℝ → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, 0 < x → |g x - a*exp (k*x)| ≤ C * exp (k/2*x)) :
    Tendsto (fun x => g x / exp (k*x)) atTop (𝓝 a) := by
  have h1 : Tendsto (fun x : ℝ => C * exp (-(k/2*x))) atTop (𝓝 (C*0)) :=
    ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp (tendsto_id.const_mul_atTop (by positivity))).const_mul C
  rw [mul_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with x hx
  have p := exp_pos (k*x)
  have e : g x / exp (k*x) - a = (g x - a*exp (k*x)) / exp (k*x) := by field_simp
  rw [e, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg p.le, div_le_iff₀ p]
  refine (h x hx).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- mean of the value above `F x`, as a function of x -/
def U (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := lam * exp (lam*x) * ∫ s in Ioi x, f s * exp (-lam*s)
lemma U_int (hk : k < lam) (hf : Good k f) {x : ℝ} (hx : 0 ≤ x) : IntegrableOn (fun s => f s * exp (-lam*s)) (Ioi x) := by
  obtain ⟨m, C, hC, hb⟩ := hf
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (show k-lam < 0 by linarith) x).const_mul C)
    (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
  have hs : 0 < s := lt_of_le_of_lt hx hs
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right (hb s hs) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
lemma U_exp {th : ℝ} (hk : th < lam) (x : ℝ) :
    lam * exp (lam*x) * ∫ s in Ioi x, exp (th*s) * exp (-lam*s) = lam/(lam-th) * exp (th*x) := by
  have e : ∀ s, exp (th*s) * exp (-lam*s) = exp ((th-lam)*s) := fun s => by rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_exp_mul_Ioi (by linarith) x]
  have h1 : th - lam ≠ 0 := by linarith
  have h2 : lam - th ≠ 0 := by linarith
  have h3 : exp (lam*x) * exp ((th-lam)*x) = exp (th*x) := by rw [← Real.exp_add]; congr 1; ring
  rw [← h3]; field_simp; ring
lemma Sol.U_tail (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) :
    ∃ C, 0 ≤ C ∧ ∀ x, 0 < x → |U lam f x - lam/(lam-k)*exp (k*x)| ≤ C * exp (k/2*x) := by
  obtain ⟨C, hC, hb⟩ := hf.tail
  have h3 : 0 < lam - k/2 := by linarith
  refine ⟨C*(lam/(lam-k/2)), by positivity, fun x hx => ?_⟩
  have G1 : Good k fun s => exp (k*s) := good_exp hk0.le le_rfl
  have G2 : Good k fun s => exp (k/2*s) := good_exp hk0.le (by linarith)
  have i1 := U_int hk hf.good hx.le; have i2 := U_int hk G1 hx.le; have i3 := U_int hk G2 hx.le
  have p : 0 < lam*exp (lam*x) := by positivity
  rw [← U_exp hk x, U, ← mul_sub, ← integral_sub i1 i2, abs_mul, abs_of_pos p, mul_assoc C, ← U_exp (show k/2 < lam by linarith) x, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ p.le
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i3.const_mul C) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_))
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb s (hx.trans hs)) (exp_pos _).le
lemma Sol.U_deriv (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (U lam f) (lam*(U lam f x - f x)) x := by
  have hc : ContinuousOn f (Ioi 0) := fun y hy => by
    have h1 := (hf.deriv hl hk0 hk y).continuousAt
    have h2 : oddx f =ᶠ[𝓝 y] f := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hy)] with z hz using oddx_pos hz
    exact (h1.congr h2).continuousWithinAt
  have hg : ContinuousOn (fun s => f s * exp (-lam*s)) (Ioi 0) := hc.mul (by fun_prop)
  have i0 := U_int hk hf.good (le_refl (0:ℝ))
  have e : ∀ y, 0 < y → ∫ s in Ioi y, f s * exp (-lam*s) = (∫ s in Ioi 0, f s * exp (-lam*s)) - ∫ s in (0:ℝ)..y, f s * exp (-lam*s) := fun y hy => by
    rw [intervalIntegral.integral_of_le hy.le, ← Ioc_union_Ioi_eq_Ioi hy.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (i0.mono_set Ioc_subset_Ioi_self) (i0.mono_set (Ioi_subset_Ioi hy.le))]
    ring
  have d1 : HasDerivAt (fun y => ∫ s in (0:ℝ)..y, f s * exp (-lam*s)) (f x * exp (-lam*x)) x := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hg.continuousAt (Ioi_mem_nhds hx))
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]; exact i0.mono_set Ioc_subset_Ioi_self
    · exact hg.stronglyMeasurableAtFilter isOpen_Ioi x hx
  have d2 : HasDerivAt (fun y => ∫ s in Ioi y, f s * exp (-lam*s)) (-(f x * exp (-lam*x))) x := by
    refine (d1.const_sub (∫ s in Ioi 0, f s * exp (-lam*s))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using e y hy
  have d3 : HasDerivAt (fun y => lam*exp (lam*y)) (lam*(exp (lam*x)*lam)) x := by
    simpa using (((hasDerivAt_id x).const_mul lam).exp).const_mul lam
  have := d3.mul d2
  refine this.congr_deriv ?_
  have h3 : exp (lam*x) * exp (-lam*x) = 1 := by rw [← Real.exp_add]; simp
  simp only [U]
  linear_combination (-(lam*f x))*h3
end CW

end PartF
end

/-! # Part G -/
section
open MeasureTheory Set Filter Topology Real ProbabilityTheory
noncomputable section PartG
namespace CW

/-! ## The model of Çetin and Waelbroeck (2023), Section 2 -/

/-- Law of the pair (V, Z): the value has law ν, the noise trade is N(0,σ²), independent of V. -/
def joint (ν : Measure ℝ) (σ : NNReal) : Measure (ℝ × ℝ) := ν.prod (gaussianReal 0 (σ^2))

/-- (2.4), the marginal cost of the insiders for the limit prices `h`; at 0 it is E[h(Z)]. -/
def margCost (σ : NNReal) (N : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then ∫ z, h z ∂(gaussianReal 0 (σ^2)) else
  ∫ z, (h (z+x)/N + (N-1)/(N*x) * ∫ u in (0:ℝ)..x, h (z+u)) ∂(gaussianReal 0 (σ^2))

/-- Definition 2.1: `h` the limit prices, `X v` the total demand of the N insiders at value v. -/
structure IsEquilibrium (ν : Measure ℝ) (σ : NNReal) (N : ℕ) (h X : ℝ → ℝ) : Prop where
  mono : Monotone h
  nonconst : ∃ a b, h a ≠ h b
  meas : Measurable X
  /-- (2.5): E[V | X+Z ≥ y] for y > 0 -/
  ask : ∀ y, 0 < y → 0 < (joint ν σ).real {p | y ≤ X p.1 + p.2} ∧
    h y = (∫ p in {p | y ≤ X p.1 + p.2}, p.1 ∂(joint ν σ)) / (joint ν σ).real {p | y ≤ X p.1 + p.2}
  /-- (2.5): E[V | X+Z ≤ y] for y < 0 -/
  bid : ∀ y, y < 0 → 0 < (joint ν σ).real {p | X p.1 + p.2 ≤ y} ∧
    h y = (∫ p in {p | X p.1 + p.2 ≤ y}, p.1 ∂(joint ν σ)) / (joint ν σ).real {p | X p.1 + p.2 ≤ y}
  /-- V = F(X), F of (2.4) -/
  foc : ∀ v, v = margCost σ N h (X v)

/-- (3.18): Ψ⁺(y) = E[V | V > y] -/
def PsiPlus (ν : Measure ℝ) (y : ℝ) : ℝ := (∫ v in Ioi y, v ∂ν) / ν.real (Ioi y)

/-! ## The value: V = F(ξ), ξ two-sided exponential -/
variable {lam k : ℝ} {f : ℝ → ℝ}

def dens (lam s : ℝ) : ℝ := lam/2 * exp (-lam*|s|)
def lap (lam : ℝ) : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (dens lam s)
lemma dens_nonneg (hl : 0 < lam) (s : ℝ) : 0 ≤ dens lam s := by unfold dens; positivity
lemma dens_cont : Continuous (dens lam) := by unfold dens; fun_prop
lemma lap_integral (hl : 0 < lam) (g : ℝ → ℝ) : ∫ s, g s ∂(lap lam) = ∫ s, dens lam s * g s := by
  unfold lap
  rw [integral_withDensity_eq_integral_toReal_smul (by have := dens_cont (lam := lam); fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; ext s; rw [ENNReal.toReal_ofReal (dens_nonneg hl s)]; rfl
lemma lap_integrable (hl : 0 < lam) {g : ℝ → ℝ} : Integrable g (lap lam) ↔ Integrable fun s => dens lam s * g s := by
  unfold lap
  rw [integrable_withDensity_iff_integrable_smul' (by have := dens_cont (lam := lam); fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun s => ?_)
  show (ENNReal.ofReal (dens lam s)).toReal • g s = _
  rw [ENNReal.toReal_ofReal (dens_nonneg hl s)]; rfl

/-- an integral over the line from its two halves -/
lemma glue {g : ℝ → ℝ} (h1 : IntegrableOn g (Ioi 0)) (h2 : IntegrableOn (fun s => g (-s)) (Ioi 0)) : Integrable g := by
  have a := (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have b := ((integrable_indicator_iff measurableSet_Ioi).mpr h2).comp_neg
  refine (a.add b).congr ?_
  have : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with s hs
  simp only [Pi.add_apply, indicator, mem_Ioi, neg_neg]
  rcases lt_or_gt_of_ne hs with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

lemma dens_int (hl : 0 < lam) : Integrable (dens lam) := by
  have h := (integrableOn_exp_mul_Ioi (show -lam < 0 by linarith) 0).const_mul (lam/2)
  refine glue (h.congr ?_) (h.congr ?_) <;>
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp [dens, abs_of_pos (mem_Ioi.mp hs)]
lemma dens_one (hl : 0 < lam) : ∫ s, dens lam s = 1 := by
  have h := integral_exp_mul_Ioi (show -lam < 0 by linarith) 0
  have e : ∫ s in Ioi 0, dens lam s = 1/2 := by
    have : ∫ s in Ioi 0, dens lam s = ∫ s in Ioi 0, lam/2 * exp (-lam*s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs => by simp only [dens, abs_of_pos (mem_Ioi.mp hs)]
    rw [this, integral_const_mul, h]; simp; field_simp
  have e2 : ∫ s in Ioi 0, dens lam (-s) = 1/2 := by rw [← e]; congr 1; ext s; simp [dens]
  rw [fold (dens_int hl), e, e2]; norm_num
lemma lap_prob (hl : 0 < lam) : IsProbabilityMeasure (lap lam) := by
  constructor
  unfold lap
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (dens_int hl) (ae_of_all _ (dens_nonneg hl)), dens_one hl, ENNReal.ofReal_one]
lemma lap_neg : (lap lam).map (fun s => -s) = lap lam := by
  ext A hA
  rw [Measure.map_apply measurable_neg hA]
  unfold lap
  rw [withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s => ENNReal.ofReal (dens lam s)) A
  rw [← h]
  refine lintegral_congr fun s => ?_
  simp [dens]

/-! ### the noise -/
lemma gauss_scale {σ : NNReal} : (gaussianReal 0 1).map (fun z => (σ:ℝ)*z) = gaussianReal 0 (σ^2) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp
lemma gauss_integral {σ : NNReal} {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂(gaussianReal 0 (σ^2)) = ∫ z, q z * g (σ*z) := by
  rw [← gauss_scale, integral_map (by fun_prop) hg.aestronglyMeasurable, integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul, q_eq])
lemma gauss_integrable {σ : NNReal} {g : ℝ → ℝ} (hg : Measurable g) (h : Integrable fun z => q z * g (σ*z)) :
    Integrable g (gaussianReal 0 (σ^2)) := by
  rw [← gauss_scale, integrable_map_measure hg.aestronglyMeasurable (by fun_prop), gaussianReal_of_var_ne_zero _ one_ne_zero]
  show Integrable _ (volume.withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x))
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine h.congr (ae_of_all _ fun z => ?_)
  show _ = (ENNReal.ofReal (gaussianPDFReal 0 1 z)).toReal • g (σ*z)
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), ← q_eq]; rfl
lemma gauss_set {σ : NNReal} {A : Set ℝ} (hA : MeasurableSet A) :
    (gaussianReal 0 (σ^2)).real A = ∫ z in (fun z => (σ:ℝ)*z) ⁻¹' A, q z := by
  have hm : Measurable fun z : ℝ => (σ:ℝ)*z := by fun_prop
  rw [← gauss_scale, map_measureReal_apply hm hA, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg (hm hA) fun z _ => gaussianPDFReal_nonneg _ _ _)]
  exact setIntegral_congr_fun (hm hA) fun z _ => (q_eq z).symm
lemma gauss_up {σ : NNReal} (hσ : 0 < σ) (y s : ℝ) :
    (gaussianReal 0 (σ^2)).real {z | y ≤ σ*s + z} = Q (y/σ - s) := by
  have hσ' : (0:ℝ) < σ := by exact_mod_cast hσ
  rw [gauss_set (measurableSet_le measurable_const (by fun_prop))]
  have : (fun z => (σ:ℝ)*z) ⁻¹' {z | y ≤ σ*s + z} = Ici (y/σ - s) := by
    ext z; simp only [mem_preimage, mem_ofPred_eq, mem_Ici]
    rw [sub_le_iff_le_add, div_le_iff₀ hσ']; constructor <;> intro h <;> linarith
  rw [this, integral_Ici_eq_integral_Ioi]; rfl
lemma gauss_down {σ : NNReal} (hσ : 0 < σ) (y s : ℝ) :
    (gaussianReal 0 (σ^2)).real {z | σ*s + z ≤ y} = Q (-(y/σ) + s) := by
  have hσ' : (0:ℝ) < σ := by exact_mod_cast hσ
  rw [gauss_set (measurableSet_le (by fun_prop) measurable_const)]
  have : (fun z => (σ:ℝ)*z) ⁻¹' {z | σ*s + z ≤ y} = Iic (y/σ - s) := by
    ext z; simp only [mem_preimage, mem_ofPred_eq, mem_Iic]
    rw [le_sub_iff_add_le, le_div_iff₀ hσ']; constructor <;> intro h <;> linarith
  rw [this]
  have a := Q_compl (y/σ - s); have b := Q_add_neg (y/σ - s)
  have e : -(y/σ) + s = -(y/σ - s) := by ring
  rw [e]; linarith

/-! ### the value -/
section value
variable (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam)
include hf hl hk0 hk

lemma Sol.cont : Continuous (oddx f) := continuous_iff_continuousAt.mpr fun x => (hf.deriv hl hk0 hk x).continuousAt
lemma Sol.top : Tendsto (oddx f) atTop atTop := by
  obtain ⟨C, hC, hb⟩ := hf.tail
  have h1 : Tendsto (fun x : ℝ => k/2*x + 1 - C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity)))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop (2*C/k)] with x hx
  have h0 : 0 ≤ 2*C/k := by positivity
  have hx0 : 0 < x := by linarith
  rw [oddx_pos hx0]
  have := (abs_le.mp (hb x hx0)).1
  have h2 : C < k/2*x := by rw [div_lt_iff₀ hk0] at hx; linarith
  have h3 := Real.add_one_le_exp (k/2*x)
  have sq : exp (k*x) = exp (k/2*x) * exp (k/2*x) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : 1 ≤ exp (k/2*x) := Real.one_le_exp (by positivity)
  nlinarith
lemma Sol.surj : Function.Surjective (oddx f) := by
  refine (hf.cont hl hk0 hk).surjective (hf.top hl hk0 hk) ?_
  have : oddx f = fun x => - oddx f (-x) := by ext x; rw [oddx_neg, neg_neg]
  rw [this]
  exact tendsto_neg_atTop_atBot.comp ((hf.top hl hk0 hk).comp tendsto_neg_atBot_atTop)

/-- F as an order isomorphism of the line -/
def Sol.iso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ (hf.strict hl hk0 hk) (hf.surj hl hk0 hk)
lemma Sol.iso_apply (s : ℝ) : hf.iso hl hk0 hk s = oddx f s := rfl
omit hl hk0 in
lemma dF_int (hl : 0 < lam) : Integrable fun s => dens lam s * oddx f s := by
  have h := (U_int hk hf.good le_rfl).const_mul (lam/2)
  refine glue (h.congr ?_) (h.neg.congr ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [oddx_pos hs]; simp only [dens, abs_of_pos (mem_Ioi.mp hs)]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [Pi.neg_apply]
    rw [oddx_neg, oddx_pos hs]; simp only [dens, abs_neg, abs_of_pos (mem_Ioi.mp hs)]; ring
omit hf hk0 hk in
lemma mulQ {g : ℝ → ℝ} (hg : Integrable g) (y : ℝ) : Integrable fun s => g s * Q (y-s) := by
  have hQ := Q_cont
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun s => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Q_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Q_le_one _)
omit hk0 in
lemma val_A (y : ℝ) : ∫ s, dens lam s * (oddx f s * Q (y-s)) = lam/2 * A lam f y := by
  have i := mulQ hl (dF_int hf hk hl) y
  simp_rw [← mul_assoc]
  rw [fold i, ← integral_add i.integrableOn (fold_int i)]
  unfold A; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  show dens lam s * oddx f s * Q (y-s) + dens lam (-s) * oddx f (-s) * Q (y - -s) = _
  rw [oddx_neg, oddx_pos hs]; simp only [dens, abs_neg, abs_of_pos (mem_Ioi.mp hs), sub_neg_eq_add]; ring
omit hf hk0 hk in
lemma val_D (y : ℝ) : ∫ s, dens lam s * (1 * Q (y-s)) = lam/2 * D lam y := by
  have i := mulQ hl (dens_int hl) y
  simp_rw [one_mul]
  rw [fold i, ← integral_add i.integrableOn (fold_int i)]
  unfold D; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  show dens lam s * Q (y-s) + dens lam (-s) * Q (y - -s) = _
  simp only [dens, abs_neg, abs_of_pos (mem_Ioi.mp hs), sub_neg_eq_add]; ring
end value

/-- law of the value -/
def law (lam : ℝ) (f : ℝ → ℝ) : Measure ℝ := (lap lam).map (oddx f)

section final
variable (hf : Sol lam k f) (hl : 0 < lam) (hk0 : 0 < k) (hk : k < lam)
include hf hl hk0 hk

lemma law_prob : IsProbabilityMeasure (law lam f) := by
  have := lap_prob hl
  constructor
  unfold law
  rw [Measure.map_apply (hf.cont hl hk0 hk).measurable MeasurableSet.univ, preimage_univ, measure_univ]
omit hk0 hk in
lemma law_integrable_iff (hc : Continuous (oddx f)) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (law lam f) ↔ Integrable fun s => dens lam s * g (oddx f s) := by
  unfold law
  rw [integrable_map_measure hg.aestronglyMeasurable hc.measurable.aemeasurable]
  exact lap_integrable hl
/-- integrals over a set of pairs (value, noise) -/
lemma joint_integral {σ : NNReal} {g K : ℝ → ℝ} (hg : Measurable g) (hgi : Integrable g (law lam f))
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    (hK : ∀ s, (gaussianReal 0 (σ^2)).real {z | (oddx f s, z) ∈ A} = K s) :
    ∫ p in A, g p.1 ∂(joint (law lam f) σ) = ∫ s, dens lam s * (g (oddx f s) * K s) := by
  have := law_prob hf hl hk0 hk
  have hc := hf.cont hl hk0 hk
  unfold joint
  have hi : Integrable (A.indicator fun p : ℝ × ℝ => g p.1) ((law lam f).prod (gaussianReal 0 (σ^2))) :=
    (hgi.comp_fst _).indicator hA
  rw [← integral_indicator hA, integral_prod _ hi]
  have inner : ∀ v, ∫ z, A.indicator (fun p : ℝ × ℝ => g p.1) (v, z) ∂(gaussianReal 0 (σ^2))
      = g v * (gaussianReal 0 (σ^2)).real {z | (v,z) ∈ A} := fun v => by
    have hm : MeasurableSet {z | (v,z) ∈ A} := measurable_prodMk_left hA
    have e : (fun z => A.indicator (fun p : ℝ × ℝ => g p.1) (v, z)) = {z | (v,z) ∈ A}.indicator fun _ => g v := by
      ext z; simp [indicator]
    rw [e, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
  simp_rw [inner]
  have hm2 : Measurable fun v => g v * (gaussianReal 0 (σ^2)).real {z | (v,z) ∈ A} :=
    hg.mul (measurable_measure_prodMk_left hA).ennreal_toReal
  unfold law
  rw [integral_map hc.measurable.aemeasurable hm2.aestronglyMeasurable, lap_integral hl]
  congr 1; ext s; rw [hK]
lemma law_id : Integrable (fun v : ℝ => v) (law lam f) :=
  (law_integrable_iff hf hl (hf.cont hl hk0 hk) measurable_id).mpr (dF_int hf hk hl)

lemma law_sym : (law lam f).map (fun v => -v) = law lam f := by
  have hm := (hf.cont hl hk0 hk).measurable
  unfold law
  rw [Measure.map_map measurable_neg hm]
  have : (fun v => -v) ∘ oddx f = oddx f ∘ fun s => -s := by ext s; simp [oddx_neg]
  rw [this, ← Measure.map_map hm measurable_neg, lap_neg]

lemma law_set {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) :
    ∫ v in Ioi (oddx f x), g v ∂(law lam f) = ∫ s in Ioi x, dens lam s * g (oddx f s) := by
  have hm := (hf.cont hl hk0 hk).measurable
  unfold law
  rw [setIntegral_map measurableSet_Ioi hg.aestronglyMeasurable hm.aemeasurable]
  have : oddx f ⁻¹' Ioi (oddx f x) = Ioi x := by ext s; exact (hf.strict hl hk0 hk).lt_iff_lt
  rw [this, ← integral_indicator measurableSet_Ioi, lap_integral hl, ← integral_indicator measurableSet_Ioi]
  congr 1; ext s; simp only [indicator]; split_ifs <;> simp
lemma law_tail {x : ℝ} (hx : 0 < x) : (law lam f).real (Ioi (oddx f x)) = exp (-lam*x)/2 := by
  have := law_prob hf hl hk0 hk
  have h := law_set hf hl hk0 hk (g := fun _ => 1) measurable_const x
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  have : ∫ s in Ioi x, dens lam s * 1 = ∫ s in Ioi x, lam/2 * exp (-lam*s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp only [dens, abs_of_pos (hx.trans (mem_Ioi.mp hs)), mul_one]
  rw [this, integral_const_mul, integral_exp_mul_Ioi (by linarith) x]; field_simp
lemma psi_eq {x : ℝ} (hx : 0 < x) : PsiPlus (law lam f) (oddx f x) = U lam f x := by
  unfold PsiPlus
  rw [law_tail hf hl hk0 hk hx, law_set hf hl hk0 hk (g := fun v => v) measurable_id x]
  have : ∫ s in Ioi x, dens lam s * oddx f s = lam/2 * ∫ s in Ioi x, f s * exp (-lam*s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs := hx.trans (mem_Ioi.mp hs)
    simp only [dens, abs_of_pos hs, oddx_pos hs]; ring
  rw [this]; unfold U
  have e : exp (-lam*x) = (exp (lam*x))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [e]; field_simp
lemma law_unbounded (v : ℝ) : 0 < (law lam f) (Ioi v) := by
  have := law_prob hf hl hk0 hk
  obtain ⟨x, hx⟩ := hf.surj hl hk0 hk v
  have h1 : (0:ℝ) < max x 1 := lt_max_of_lt_right one_pos
  have h2 := law_tail hf hl hk0 hk h1
  have h3 : 0 < (law lam f).real (Ioi (oddx f (max x 1))) := by rw [h2]; positivity
  have h4 : 0 < (law lam f) (Ioi (oddx f (max x 1))) := by
    rw [measureReal_def] at h3; exact (ENNReal.toReal_pos_iff.mp h3).1
  refine h4.trans_le (measure_mono (Ioi_subset_Ioi ?_))
  rw [← hx]; exact (hf.strict hl hk0 hk).monotone (le_max_left _ _)

lemma psi_deriv (r1 : rho lam k = 1) : Tendsto (deriv (PsiPlus (law lam f))) atTop (𝓝 (lam/(lam-k))) := by
  obtain ⟨C1, h1, b1⟩ := hf.tail
  obtain ⟨C2, h2, b2⟩ := hf.F'_tail hl hk0 hk r1
  obtain ⟨C3, h3, b3⟩ := hf.U_tail hl hk0 hk
  have l1 := lim_of_bound hk0 h1 (fun x hx => by have := b1 x hx; rwa [one_mul]) (a := 1) (g := f)
  have l2 := lim_of_bound hk0 h2 b2
  have l3 := lim_of_bound hk0 h3 b3
  have l4 : Tendsto (fun x => lam*(U lam f x - f x)/F' lam f x) atTop (𝓝 (lam*(lam/(lam-k) - 1)/k)) := by
    refine (((l3.sub l1).const_mul lam).div l2 hk0.ne').congr fun x => ?_
    have := (exp_pos (k*x)).ne'
    simp only [Pi.div_apply]
    rw [← sub_div, ← mul_div_assoc, div_div_div_cancel_right₀ this]
  have e0 : lam*(lam/(lam-k) - 1)/k = lam/(lam-k) := by
    have : lam - k ≠ 0 := by linarith
    field_simp; ring
  rw [e0] at l4
  let e := hf.iso hl hk0 hk
  have ht : Tendsto (fun v => e.symm v) atTop atTop := e.symm.tendsto_atTop
  have ev : ∀ᶠ x in atTop, 0 < F' lam f x := by
    have := l2.eventually (lt_mem_nhds hk0)
    filter_upwards [this] with x hx
    exact (div_pos_iff_of_pos_right (exp_pos _)).mp hx
  refine (l4.comp ht).congr' ?_
  filter_upwards [ht.eventually ev, ht.eventually (eventually_gt_atTop 0)] with v hv hx
  set x := e.symm v with hxd
  have hvx : oddx f x = v := e.apply_symm_apply v
  have d1 : HasDerivAt (fun v => e.symm v) (F' lam f x)⁻¹ v :=
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hf.deriv hl hk0 hk x) hv.ne'
      (Eventually.of_forall fun w => e.apply_symm_apply w)
  have d2 : HasDerivAt (fun v => U lam f (e.symm v)) (lam*(U lam f x - f x) * (F' lam f x)⁻¹) v :=
    HasDerivAt.comp (h₂ := U lam f) v (hf.U_deriv hl hk0 hk hx) d1
  have d3 : HasDerivAt (PsiPlus (law lam f)) (lam*(U lam f x - f x) * (F' lam f x)⁻¹) v := by
    refine d2.congr_of_eventuallyEq ?_
    have : ∀ᶠ w in 𝓝 v, 0 < e.symm w := e.symm.continuous.continuousAt.eventually (lt_mem_nhds hx)
    filter_upwards [this] with w hw
    rw [← psi_eq hf hl hk0 hk hw]
    congr 1; exact (e.apply_symm_apply w).symm
  rw [d3.deriv]; rfl

/-- the limit prices for noise σ -/
def book (lam : ℝ) (f : ℝ → ℝ) (σ : NNReal) (y : ℝ) : ℝ := H lam f (y/σ)

lemma book_meas (σ : NNReal) : Measurable (book lam f σ) := by
  have := hf.H_mono hl hk
  exact this.measurable.comp (by fun_prop)
lemma book_shift {σ : NNReal} (hσ : 0 < σ) (s : ℝ) :
    Integrable (fun z => book lam f σ (z + σ*s)) (gaussianReal 0 (σ^2)) ∧
    ∫ z, book lam f σ (z + σ*s) ∂(gaussianReal 0 (σ^2)) = oddx f s := by
  have hσ' : (σ:ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hm : Measurable fun z => book lam f σ (z + σ*s) := (book_meas hf hl hk0 hk σ).comp (by fun_prop)
  have e : ∀ z : ℝ, book lam f σ (σ*z + σ*s) = H lam f (z+s) := fun z => by
    unfold book; congr 1; field_simp
  constructor
  · refine gauss_integrable hm ?_
    simp_rw [e]; exact hf.H_int hl hk0 hk s
  · rw [gauss_integral hm]; simp_rw [e]; exact (hf.conv' hl hk0 hk s).symm

theorem equilibrium {σ : NNReal} (hσ : 0 < σ) :
    IsEquilibrium (law lam f) σ 1 (book lam f σ) (fun v => σ * (hf.iso hl hk0 hk).symm v) := by
  have hσ' : (0:ℝ) < σ := by exact_mod_cast hσ
  have hP := law_prob hf hl hk0 hk
  have hc := hf.cont hl hk0 hk
  let e := hf.iso hl hk0 hk
  have hes : ∀ s, e.symm (oddx f s) = s := fun s => e.symm_apply_apply s
  have hem : Measurable fun v => (σ:ℝ) * e.symm v := (e.symm.continuous.measurable).const_mul _
  have hmH := hf.H_mono hl hk
  have g1 : Integrable (fun _ => (1:ℝ)) (law lam f) := integrable_const _
  have hprob : IsProbabilityMeasure (joint (law lam f) σ) := by unfold joint; infer_instance
  have sum : Measurable fun p : ℝ × ℝ => (σ:ℝ) * e.symm p.1 + p.2 := (hem.comp measurable_fst).add measurable_snd
  have cancel : ∀ {a b : ℝ}, 0 < b → lam/2 * a / (lam/2 * b) = a/b := fun hb =>
    mul_div_mul_left _ _ (by positivity)
  refine ⟨fun a b h => hmH (div_le_div_of_nonneg_right h hσ'.le), ⟨σ, -σ, ?_⟩, hem, fun y hy => ?_, fun y hy => ?_, fun v => ?_⟩
  · have h1 := hf.J_pos hl hk0 hk one_pos
    have e1 : book lam f σ σ = J lam f 1 := by unfold book H; rw [div_self hσ'.ne', oddx_pos one_pos]
    have e2 : book lam f σ (-σ) = - J lam f 1 := by
      unfold book H; rw [neg_div, div_self hσ'.ne', oddx_neg, oddx_pos one_pos]
    rw [e1, e2]; linarith
  · have hA : MeasurableSet {p : ℝ × ℝ | y ≤ σ * e.symm p.1 + p.2} := measurableSet_le measurable_const sum
    have hK : ∀ s, (gaussianReal 0 (σ^2)).real {z | (oddx f s, z) ∈ {p : ℝ × ℝ | y ≤ σ * e.symm p.1 + p.2}} = Q (y/σ - s) := fun s => by
      simp only [mem_ofPred_eq, hes]; exact gauss_up hσ y s
    have i1 := joint_integral hf hl hk0 hk (g := fun _ => 1) measurable_const g1 hA hK
    have i2 := joint_integral hf hl hk0 hk (g := fun v => v) measurable_id (law_id hf hl hk0 hk) hA hK
    rw [setIntegral_const, smul_eq_mul, mul_one, val_D hl] at i1
    rw [val_A hf hl hk] at i2
    have hy' : 0 < y/σ := by positivity
    have hD := D_pos hl hy'.le
    refine ⟨by rw [i1]; positivity, ?_⟩
    rw [i1, i2, cancel hD]; unfold book H; rw [oddx_pos hy']; rfl
  · have hA : MeasurableSet {p : ℝ × ℝ | σ * e.symm p.1 + p.2 ≤ y} := measurableSet_le sum measurable_const
    have hK : ∀ s, (gaussianReal 0 (σ^2)).real {z | (oddx f s, z) ∈ {p : ℝ × ℝ | σ * e.symm p.1 + p.2 ≤ y}} = Q (-(y/σ) + s) := fun s => by
      simp only [mem_ofPred_eq, hes]; exact gauss_down hσ y s
    have i1 := joint_integral hf hl hk0 hk (g := fun _ => 1) measurable_const g1 hA hK
    have i2 := joint_integral hf hl hk0 hk (g := fun v => v) measurable_id (law_id hf hl hk0 hk) hA hK
    have dn : ∀ s, dens lam (-s) = dens lam s := fun s => by simp [dens]
    rw [setIntegral_const, smul_eq_mul, mul_one, ← integral_neg_eq_self (fun s => dens lam s * (1 * Q (-(y/σ) + s)))] at i1
    rw [← integral_neg_eq_self (fun s => dens lam s * (oddx f s * Q (-(y/σ) + s)))] at i2
    simp only [dn, ← sub_eq_add_neg] at i1 i2
    rw [val_D hl] at i1
    have i3 : ∫ s, dens lam s * (oddx f (-s) * Q (-(y/σ) - s)) = -(lam/2 * A lam f (-(y/σ))) := by
      rw [← val_A hf hl hk, ← integral_neg]; congr 1; ext s; rw [oddx_neg]; ring
    rw [i3] at i2
    have hy' : 0 < -(y/σ) := by rw [neg_pos]; exact div_neg_of_neg_of_pos hy hσ'
    have hD := D_pos hl hy'.le
    refine ⟨by rw [i1]; positivity, ?_⟩
    rw [i1, i2, neg_div, cancel hD]
    have e1 : book lam f σ y = - oddx (J lam f) (-(y/σ)) := by unfold book H; rw [oddx_neg, neg_neg]
    rw [e1, oddx_pos hy']; rfl
  · have hb := (book_shift hf hl hk0 hk hσ (e.symm v)).2
    have hv : oddx f (e.symm v) = v := e.apply_symm_apply v
    rw [hv] at hb
    show v = margCost σ 1 (book lam f σ) (σ * e.symm v)
    unfold margCost
    split_ifs with h0
    · rw [h0] at hb; simpa using hb.symm
    · simpa using hb.symm

/-! ### the insider's order is the best one, not only a stationary point -/
end final

/-- expected profit of a single insider with value v and order x -/
def profit (σ : NNReal) (h : ℝ → ℝ) (v x : ℝ) : ℝ :=
  ∫ z, (v*x - ∫ u in (0:ℝ)..x, h (z+u)) ∂(gaussianReal 0 (σ^2))

lemma profit_max' {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hm : Monotone h)
    (hi : ∀ x, Integrable (fun z => h (z+x)) μ) {v x0 : ℝ}
    (hv : ∫ z, h (z+x0) ∂μ = v) (x : ℝ) :
    ∫ z, (v*x - ∫ u in (0:ℝ)..x, h (z+u)) ∂μ ≤ ∫ z, (v*x0 - ∫ u in (0:ℝ)..x0, h (z+u)) ∂μ := by
  have ii : ∀ z a b, IntervalIntegrable (fun u => h (z+u)) volume a b := fun z a b =>
    Monotone.intervalIntegrable fun s t hst => hm (by linarith)
  have hG : ∀ a, Continuous fun z => ∫ u in (0:ℝ)..(z+a), h u := fun a =>
    (intervalIntegral.continuous_primitive (fun a b => hm.intervalIntegrable) 0).comp (by fun_prop)
  have hmeas : ∀ a, Continuous fun z => ∫ u in (0:ℝ)..a, h (z+u) := fun a => by
    have e : (fun z => ∫ u in (0:ℝ)..a, h (z+u)) = fun z => (∫ u in (0:ℝ)..(z+a), h u) - ∫ u in (0:ℝ)..(z+0), h u := by
      ext z
      rw [intervalIntegral.integral_comp_add_left (fun u => h u) z,
        intervalIntegral.integral_interval_sub_left hm.intervalIntegrable hm.intervalIntegrable]
    rw [e]; exact (hG a).sub (hG 0)
  -- slope inequality
  have slope : ∀ z a b, (∫ u in (0:ℝ)..a, h (z+u)) - (∫ u in (0:ℝ)..b, h (z+u)) ≤ (a-b) * h (z+a) := fun z a b => by
    rw [intervalIntegral.integral_interval_sub_left (ii z 0 a) (ii z 0 b)]
    rcases le_total b a with hab | hab
    · refine (intervalIntegral.integral_mono_on hab (ii z b a) intervalIntegrable_const
        fun u hu => hm (show z+u ≤ z+a by linarith [hu.2])).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
    · rw [intervalIntegral.integral_symm]
      have := intervalIntegral.integral_mono_on hab intervalIntegrable_const (ii z a b)
        fun u hu => hm (show z+a ≤ z+u by linarith [hu.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
  have int : ∀ a, Integrable (fun z => ∫ u in (0:ℝ)..a, h (z+u)) μ := fun a => by
    refine Integrable.mono' (((hi a).norm.const_mul |a|).add ((hi 0).norm.const_mul |a|)) (hmeas a).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have s1 := slope z a 0; have s2 := slope z 0 a
    simp only [intervalIntegral.integral_same, sub_zero, zero_sub] at s1 s2
    have t1 := le_abs_self (a * h (z+a)); have t2 := neg_abs_le (a * h (z+0))
    rw [abs_mul] at t1 t2
    have p1 : 0 ≤ |a| * |h (z+a)| := by positivity
    have p2 : 0 ≤ |a| * |h (z+0)| := by positivity
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith
  have p : ∀ a, Integrable (fun z => v*a - ∫ u in (0:ℝ)..a, h (z+u)) μ := fun a =>
    (integrable_const _).sub (int a)
  rw [← sub_nonneg, ← integral_sub (p x0) (p x)]
  have key : ∫ z, (x0-x) * (v - h (z+x0)) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub (integrable_const _) (hi x0), hv]; simp
  refine key.symm.le.trans ?_
  refine integral_mono (((integrable_const v).sub (hi x0)).const_mul _)
    ((p x0).sub (p x)) fun z => ?_
  have := slope z x0 x
  show (x0-x) * (v - h (z+x0)) ≤ (v*x0 - ∫ u in (0:ℝ)..x0, h (z+u)) - (v*x - ∫ u in (0:ℝ)..x, h (z+u))
  linarith

lemma profit_max {σ : NNReal} {h : ℝ → ℝ} (hm : Monotone h)
    (hi : ∀ x, Integrable (fun z => h (z+x)) (gaussianReal 0 (σ^2))) {v x0 : ℝ}
    (hv : ∫ z, h (z+x0) ∂(gaussianReal 0 (σ^2)) = v) (x : ℝ) : profit σ h v x ≤ profit σ h v x0 :=
  profit_max' hm hi hv x

/-- **For every c > 1 there is a value with fat tails, Ψ⁺ₓ(∞) = c, for which the market with a single
insider has an equilibrium**, whatever the size of the noise. The law of the value is symmetric, has a
mean and is unbounded; the insider's order maximises the expected profit among all orders. -/
theorem single_insider_equilibrium {c : ℝ} (hc : 1 < c) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.map (fun v => -v) = ν ∧ Integrable (fun v => v) ν ∧
      (∀ v, 0 < ν (Ioi v)) ∧ Tendsto (deriv (PsiPlus ν)) atTop (𝓝 c) ∧
      ∀ σ : NNReal, 0 < σ → ∃ h X : ℝ → ℝ, IsEquilibrium ν σ 1 h X ∧
        ∀ v x, profit σ h v x ≤ profit σ h v (X v) := by
  have hc0 : 0 < c := by linarith
  have t0 : 0 < 1 - 1/c := by have : 1/c < 1 := by rw [div_lt_one hc0]; exact hc
                              linarith
  have t1 : 1 - 1/c < 1 := by have : 0 < 1/c := by positivity
                              linarith
  obtain ⟨lam, hl, r1, r2⟩ := params t0 t1
  set k := (1-1/c)*lam with hkd
  have hk0 : 0 < k := mul_pos t0 hl
  have hk : k < lam := by rw [hkd]; nlinarith
  obtain ⟨f, hf⟩ := exists_sol hl hk0 hk r1 r2
  refine ⟨law lam f, law_prob hf hl hk0 hk, law_sym hf hl hk0 hk, law_id hf hl hk0 hk,
    law_unbounded hf hl hk0 hk, ?_, fun σ hσ => ⟨_, _, equilibrium hf hl hk0 hk hσ, fun v x => ?_⟩⟩
  · have := psi_deriv hf hl hk0 hk r1
    have e : lam/(lam-k) = c := by
      have : lam - k = lam/c := by rw [hkd]; field_simp; ring
      rw [this]; field_simp
    rwa [e] at this
  · have hσ' : (σ:ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hm := (equilibrium hf hl hk0 hk hσ).mono
    refine profit_max hm (fun x => ?_) ?_ x
    · have := (book_shift hf hl hk0 hk hσ (x/σ)).1
      have e : (σ:ℝ)*(x/σ) = x := by field_simp
      rwa [e] at this
    · rw [(book_shift hf hl hk0 hk hσ _).2]
      exact (hf.iso hl hk0 hk).apply_symm_apply v

/-- **The conjectured necessary condition (7.33) fails**: "N > Ψ⁺ₓ(∞) unless Ψ⁺ₓ(∞) = 1" is not necessary for
the existence of equilibrium when M = ∞. -/
theorem condition_7_33_not_necessary :
    ¬ ∀ (ν : Measure ℝ) (σ : NNReal) (N : ℕ) (c : ℝ), IsProbabilityMeasure ν → 0 < σ → 1 ≤ N →
      Integrable (fun v => v) ν → (∀ v, 0 < ν (Ioi v)) → Tendsto (deriv (PsiPlus ν)) atTop (𝓝 c) → c ≠ 1 →
      (∃ h X, IsEquilibrium ν σ N h X) → c < N := by
  intro H
  obtain ⟨ν, h1, -, h2, h3, h4, h5⟩ := single_insider_equilibrium (show (1:ℝ) < 2 by norm_num)
  obtain ⟨h, X, he, -⟩ := h5 1 one_pos
  have := H ν 1 1 2 h1 one_pos le_rfl h2 h3 h4 (by norm_num) ⟨h, X, he⟩
  norm_num at this
end CW
end PartG
end
#print axioms CW.single_insider_equilibrium
#print axioms CW.condition_7_33_not_necessary
