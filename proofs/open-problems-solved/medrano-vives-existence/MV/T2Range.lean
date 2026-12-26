import MV.T2G
import MV.T2Gap

/-!
T2.md, Steps 2 and 5: which values `G` takes, and where.
-/

open Set

namespace MVT2

variable {N e : ℝ}

lemma cc_contOn (he : 0 < e) : ContinuousOn (cc N e) (Icc 0 1) := by
  have h1 : Continuous (fun x : ℝ => N*√(x*(1-x))) := by fun_prop
  have h2 : Continuous (fun x : ℝ => 1+e*x) := by fun_prop
  intro x hx
  have h3 : 1+e*x ≠ 0 := by have := mul_nonneg he.le hx.1; positivity
  exact (h1.continuousAt.div h2.continuousAt h3).continuousWithinAt

lemma HH_contAt (hN : 0 ≤ N) (he : 0 < e) {x : ℝ} (hx1 : x < 1) :
    ContinuousAt (HH N e) x := by
  have h := (zz_hasDerivAt hN he hx1 rfl).continuousAt
  have hz : zz N e x ≠ 0 := by linarith [(zz_spec hN he hx1).1]
  unfold HH
  exact (((continuousAt_id.mul ((continuousAt_const.sub h).pow 3)).div h hz)).sqrt

/-- `1 + c - 2x > 0` holds to the left of a point where it holds. -/
lemma dom_left (hN : 0 ≤ N) (he : 0 < e) {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y)
    (hy : 0 < 1+cc N e y-2*y) : 0 < 1+cc N e x-2*x := by
  have hc := cc_nonneg hN he hx0
  rcases lt_or_ge x (1/2) with h | h
  · linarith
  · have hle : cc N e y ≤ cc N e x := by
      unfold cc
      have h1 : √(y*(1-y)) ≤ √(x*(1-x)) := Real.sqrt_le_sqrt (by nlinarith)
      have h2 : 1+e*x ≤ 1+e*y := by have := mul_le_mul_of_nonneg_left hxy he.le; linarith
      have h3 : 0 < 1+e*x := by positivity
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hN) h3 h2
    linarith

/-- The right end `E` of the domain. -/
lemma exists_end (hN : 0 ≤ N) (he : 0 < e) : ∃ E, 0 < E ∧ E < 1 ∧ 1+cc N e E-2*E = 0 := by
  have hc : ContinuousOn (fun x => 1+cc N e x-2*x) (Icc (1/2) 1) :=
    ((continuousOn_const.add (cc_contOn he)).sub (by fun_prop)).mono
      (Icc_subset_Icc (by norm_num) le_rfl)
  have h0 := cc_nonneg (N := N) (x := 1/2) hN he (by norm_num)
  have h1 : cc N e 1 = 0 := by unfold cc; simp
  obtain ⟨E, hE, hE0⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0:ℝ) ∈ Icc (1+cc N e 1-2*1) (1+cc N e (1/2)-2*(1/2)) from
      ⟨by rw [h1]; norm_num, by linarith⟩)
  refine ⟨E, by linarith [hE.1], lt_of_le_of_ne hE.2 ?_, hE0⟩
  rintro rfl
  simp only [h1] at hE0
  norm_num at hE0

/-- The difference whose zeros are the points with `G(x) = g`. -/
noncomputable def Phi (N e g x : ℝ) : ℝ := g*(1+cc N e x-2*x) - 2*(1-x)*HH N e x

lemma Phi_zero (hN : 0 ≤ N) (he : 0 < e) {g x : ℝ} (hg : 0 < g) (hx0 : 0 < x) (hx1 : x < 1)
    (h : Phi N e g x = 0) : 0 < 1+cc N e x-2*x ∧ GG N e x = g := by
  have hH := HH_pos hN he hx0 hx1
  have hs : 0 < 1-x := by linarith
  have h1 : g*(1+cc N e x-2*x) = 2*(1-x)*HH N e x := by unfold Phi at h; linarith
  have h2 : 0 < 1+cc N e x-2*x := by
    have : 0 < g*(1+cc N e x-2*x) := by rw [h1]; positivity
    exact (pos_iff_pos_of_mul_pos this).mp hg
  exact ⟨h2, by unfold GG; rw [← h1]; field_simp⟩

lemma Phi_root (hN : 0 ≤ N) (he : 0 < e) {g p q : ℝ} (hg : 0 < g) (hp0 : 0 < p) (hpq : p < q)
    (hq1 : q < 1) (hp : 0 < Phi N e g p) (hq : Phi N e g q < 0) :
    ∃ x, p < x ∧ x < q ∧ 0 < 1+cc N e x-2*x ∧ GG N e x = g := by
  have hc : ContinuousOn (Phi N e g) (Icc p q) := by
    have h1 : ContinuousOn (cc N e) (Icc p q) :=
      (cc_contOn he).mono (Icc_subset_Icc hp0.le hq1.le)
    have h2 : ContinuousOn (HH N e) (Icc p q) := fun x hx =>
      (HH_contAt hN he (hx.2.trans_lt hq1)).continuousWithinAt
    unfold Phi
    fun_prop
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hpq.le hc ⟨hq.le, hp.le⟩
  have h1 : p ≠ x := by rintro rfl; linarith
  have h2 : x ≠ q := by rintro rfl; linarith
  have h3 := lt_of_le_of_ne hx.1 h1
  have h4 := lt_of_le_of_ne hx.2 h2
  exact ⟨x, h3, h4, Phi_zero hN he hg (hp0.trans h3) (h4.trans hq1) hx0⟩

lemma Phi_small (hN : 0 ≤ N) (he : 0 < e) {g δ : ℝ} (hg : 0 < g) (hδ : 0 < δ) :
    ∃ p, 0 < p ∧ p < δ ∧ 0 < Phi N e g p := by
  set p := min (δ/2) (min (1/4) ((g/8)^2)) with hp
  have p0 : 0 < p := by rw [hp]; positivity
  have p1 : p ≤ δ/2 := min_le_left _ _
  have p2 : p ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have p3 : p ≤ (g/8)^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨p, p0, by linarith, ?_⟩
  have h1 := HH_le hN he p0 (by linarith : p < 1)
  have h2 : √p ≤ g/8 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ g/8)]; exact Real.sqrt_le_sqrt p3
  have h3 := cc_nonneg hN he p0
  have h4 := HH_pos hN he p0 (by linarith : p < 1)
  have h5 : g*(1/2) ≤ g*(1+cc N e p-2*p) := mul_le_mul_of_nonneg_left (by linarith) hg.le
  have h6 : 2*(1-p)*HH N e p ≤ 2*(g/8) := by
    have : (1-p)*HH N e p ≤ 1*(g/8) :=
      mul_le_mul (by linarith) (h1.trans h2) h4.le (by norm_num)
    linarith
  unfold Phi; linarith

lemma Phi_end (hN : 0 ≤ N) (he : 0 < e) {g E : ℝ} (hE0 : 0 < E) (hE1 : E < 1)
    (hE : 1+cc N e E-2*E = 0) : Phi N e g E < 0 := by
  have := HH_pos hN he hE0 hE1
  have h : 0 < 1 - E := by linarith
  have : 0 < 2*(1-E)*HH N e E := by positivity
  unfold Phi; rw [hE]; linarith

/-- Every `g > 0` is a value of `G`, if the condition `c < 1` is left aside. -/
lemma exists_any (hN : 0 ≤ N) (he : 0 < e) {g : ℝ} (hg : 0 < g) :
    ∃ x, 0 < x ∧ x < 1 ∧ 0 < 1+cc N e x-2*x ∧ GG N e x = g := by
  obtain ⟨E, E0, E1, hE⟩ := exists_end hN he
  obtain ⟨p, p0, pE, hp⟩ := Phi_small hN he hg E0
  obtain ⟨x, h1, h2, h3⟩ := Phi_root hN he hg p0 pE E1 hp (Phi_end hN he E0 E1 hE)
  exact ⟨x, p0.trans h1, h2.trans E1, h3⟩

lemma GG_at_one {x : ℝ} (hx1 : x < 1) (hc : cc N e x = 1) : GG N e x = HH N e x := by
  have : 0 < 1 - x := by linarith
  unfold GG; rw [hc]
  have h : (1:ℝ)+1-2*x = 2*(1-x) := by ring
  rw [h]; field_simp

lemma Phi_at_one {g x : ℝ} (hc : cc N e x = 1) : Phi N e g x = 2*(1-x)*(g-HH N e x) := by
  unfold Phi; rw [hc]; ring

/-- Values below `H(x_a)` are taken to the left of `x_a`. -/
lemma exists_left (hN : 0 ≤ N) (he : 0 < e) {g a : ℝ} (hg : 0 < g) (ha0 : 0 < a) (ha1 : a < 1)
    (hc : cc N e a = 1) (h : g < HH N e a) :
    ∃ x, 0 < x ∧ x < a ∧ 0 < 1+cc N e x-2*x ∧ GG N e x = g := by
  obtain ⟨p, p0, pa, hp⟩ := Phi_small hN he hg ha0
  have hq : Phi N e g a < 0 := by
    rw [Phi_at_one hc]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  obtain ⟨x, h1, h2, h3⟩ := Phi_root hN he hg p0 pa ha1 hp hq
  exact ⟨x, p0.trans h1, h2, h3⟩

/-- Values above `H(x_b)` are taken to the right of `x_b`. -/
lemma exists_right (hN : 0 ≤ N) (he : 0 < e) {g b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hc : cc N e b = 1) (h : HH N e b < g) :
    ∃ x, b < x ∧ x < 1 ∧ 0 < 1+cc N e x-2*x ∧ GG N e x = g := by
  have hg := (HH_pos hN he hb0 hb1).trans h
  obtain ⟨E, E0, E1, hE⟩ := exists_end hN he
  have hbE : b < E := by
    by_contra hh
    have := dom_left hN he E0 (not_lt.mp hh) (by rw [hc]; linarith)
    linarith
  have hp : 0 < Phi N e g b := by
    rw [Phi_at_one hc]; exact mul_pos (by linarith) (by linarith)
  obtain ⟨x, h1, h2, h3⟩ := Phi_root hN he hg hb0 hbE E1 hp (Phi_end hN he E0 E1 hE)
  exact ⟨x, h1, h2.trans E1, h3⟩

/-- `c ≤ 1` and `c = 1` as statements about a quadratic. -/
lemma cc_lt_one (hN : 0 ≤ N) (he : 0 < e) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    cc N e x < 1 ↔ N^2*(x*(1-x)) < (1+e*x)^2 := by
  have h1 := cc_sq (N := N) he hx0 hx1
  have h2 := cc_nonneg hN he hx0
  have h3 : 0 < (1+e*x)^2 := by positivity
  rw [← h1]
  constructor
  · intro h; have : (cc N e x)^2 < 1 := by nlinarith
    exact mul_lt_of_lt_one_left h3 this
  · intro h
    have : (cc N e x)^2 < 1 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.mp hh) h3.le
      linarith
    nlinarith

lemma cc_eq_one (hN : 0 ≤ N) (he : 0 < e) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    cc N e x = 1 ↔ N^2*(x*(1-x)) = (1+e*x)^2 := by
  have h1 := cc_sq (N := N) he hx0 hx1
  have h2 := cc_nonneg hN he hx0
  have h3 : 0 < (1+e*x)^2 := by positivity
  rw [← h1]
  constructor
  · intro h; rw [h]; ring
  · intro h
    have : (cc N e x)^2 = 1 := by
      have : ((cc N e x)^2-1)*(1+e*x)^2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h h3.ne'
    nlinarith

/-- The two roots of `c = 1`, that is of `(N²+e²)x² - (N²-2e)x + 1 = 0`. -/
noncomputable def xLow (N e : ℝ) : ℝ := (N^2-2*e-N*√(N^2-4*(1+e)))/(2*(N^2+e^2))
noncomputable def xHigh (N e : ℝ) : ℝ := (N^2-2*e+N*√(N^2-4*(1+e)))/(2*(N^2+e^2))

lemma roots_factor (hN : 0 < N) (hD : 0 ≤ N^2-4*(1+e)) (x : ℝ) :
    (1+e*x)^2 - N^2*(x*(1-x)) = (N^2+e^2)*((x-xLow N e)*(x-xHigh N e)) := by
  have h := Real.sq_sqrt hD
  unfold xLow xHigh
  set S := √(N^2-4*(1+e))
  have h1 : (0:ℝ) < N^2+e^2 := by positivity
  have h2 : (x-(N^2-2*e-N*S)/(2*(N^2+e^2)))*(x-(N^2-2*e+N*S)/(2*(N^2+e^2))) =
      ((2*(N^2+e^2)*x-(N^2-2*e))^2-N^2*S^2)/(4*(N^2+e^2)^2) := by field_simp; ring
  rw [h2, h]; field_simp; ring

lemma roots_order (hN : 0 < N) (he : 0 < e) (hD : 0 < N^2-4*(1+e)) :
    0 < xLow N e ∧ xLow N e < xHigh N e ∧ xHigh N e < 1 := by
  have h := Real.sq_sqrt hD.le
  have h0 := Real.sqrt_pos.mpr hD
  have h1 : (0:ℝ) < 2*(N^2+e^2) := by positivity
  unfold xLow xHigh
  set S := √(N^2-4*(1+e))
  have hNS := mul_pos hN h0
  refine ⟨div_pos ?_ h1, div_lt_div_of_pos_right (by linarith) h1, ?_⟩
  · have : (N*S)^2 < (N^2-2*e)^2 := by rw [mul_pow, h]; nlinarith [sq_nonneg N, sq_nonneg e]
    have := lt_of_pow_lt_pow_left₀ 2 (by linarith) this
    linarith
  · rw [div_lt_one h1]
    have : S < N := lt_of_pow_lt_pow_left₀ 2 hN.le (by rw [h]; linarith)
    nlinarith [mul_lt_mul_of_pos_left this hN, sq_nonneg e]

end MVT2
