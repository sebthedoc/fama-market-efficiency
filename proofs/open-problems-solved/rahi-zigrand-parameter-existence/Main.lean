import Mathlib
open Finset Real
namespace RZ

/-! ## The economy (Rahi and Zigrand 2018, Sections 2, 5, 6; the class 𝓔) -/

/-- A symmetric economy with common correlation `rho`: `N ≥ 2` types, risk aversion `r`, variances of θ and
η (for differentially informed types `se` is the variance of the signal error), costs `c`. -/
structure Economy (N : ℕ) where
  r : ℝ
  st : ℝ
  se : ℝ
  rho : ℝ
  c : Fin N → ℝ
  hN : 2 ≤ N
  hr : 0 < r
  hst : 0 < st
  hse : 0 < se
  /-- Lemma 6.5: the correlation matrix is positive definite -/
  hrho : -1/((N:ℝ)-1) < rho
  hrho1 : rho < 1
  hc : ∀ i, 0 < c i
  /-- Assumption A4 -/
  hA4 : ∀ i, c i < 1/(2*r) * log (1 + st/se)

variable {N : ℕ} (E : Economy N)

/-- the correlation matrix -/
def Economy.R (i j : Fin N) : ℝ := if i = j then 1 else E.rho
/-- (9): price informativeness of type i -/
noncomputable def Economy.V (l : Fin N → ℝ) (i : Fin N) : ℝ :=
  (∑ j, E.R i j * l j)^2 / ∑ i, ∑ j, l i * E.R i j * l j
/-- (13): utility of the informed over utility of the uninformed -/
noncomputable def Economy.ratio (l : Fin N → ℝ) (i : Fin N) : ℝ :=
  exp (-2*E.r*E.c i) * (1 + E.st/E.se * (1 - E.V l i))
/-- (12): nobody wants to change the decision on information -/
def Economy.IsEquilibrium (l : Fin N → ℝ) : Prop :=
  ∀ i, 0 ≤ l i ∧ l i ≤ 1 ∧ (l i = 1 → 1 ≤ E.ratio l i) ∧ (0 < l i → l i < 1 → E.ratio l i = 1) ∧
    (l i = 0 → E.ratio l i ≤ 1)
/-- (14) -/
noncomputable def Economy.al (i : Fin N) : ℝ := 1 - (exp (2*E.r*E.c i) - 1) * (E.se/E.st)
/-- Section 6: ∂V_i/∂λ_i ≥ 0 for every type with V_i = α_i -/
def Economy.IsStable (l : Fin N → ℝ) : Prop :=
  ∀ i, E.V l i = E.al i → DifferentiableAt ℝ (fun x => E.V (Function.update l i x) i) (l i) ∧
    0 ≤ deriv (fun x => E.V (Function.update l i x) i) (l i)

/-! ## The quadratic form -/
def B (r : ℝ) (x y : Fin N → ℝ) : ℝ := (1-r) * ∑ i, x i * y i + r * (∑ i, x i) * ∑ i, y i
def b (r : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ := (1-r) * x i + r * ∑ j, x j

lemma R_sum (l : Fin N → ℝ) (i : Fin N) : ∑ j, E.R i j * l j = b E.rho l i := by
  have : ∀ j, E.R i j * l j = (if i = j then (1-E.rho) * l j else 0) + E.rho * l j := fun j => by
    unfold Economy.R; split_ifs <;> ring
  simp_rw [this, sum_add_distrib, ← mul_sum]
  simp [b]
lemma B_eq (r : ℝ) (x y : Fin N → ℝ) : B r x y = ∑ i, x i * b r y i := by
  unfold B b
  have : ∀ i, x i * ((1-r) * y i + r * ∑ j, y j) = (1-r)*(x i * y i) + x i * (r * ∑ j, y j) := fun i => by ring
  simp_rw [this, sum_add_distrib, ← mul_sum, ← sum_mul]; ring
lemma RR_sum (l : Fin N → ℝ) : ∑ i, ∑ j, l i * E.R i j * l j = B E.rho l l := by
  rw [B_eq]; refine sum_congr rfl fun i _ => ?_
  rw [← R_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
lemma V_eq (l : Fin N → ℝ) (i : Fin N) : E.V l i = b E.rho l i ^ 2 / B E.rho l l := by
  unfold Economy.V; rw [R_sum, RR_sum]

lemma rho_low : 0 < 1 + ((N:ℝ)-1)*E.rho := by
  have h := E.hrho
  have hN : (0:ℝ) < (N:ℝ)-1 := by have : (2:ℝ) ≤ N := by exact_mod_cast E.hN
                                  linarith
  rw [div_lt_iff₀ hN] at h; linarith
lemma B_pos {x : Fin N → ℝ} (hx : x ≠ 0) : 0 < B E.rho x x := by
  have h1 := rho_low E; have h2 := E.hrho1
  have hs : 0 < ∑ i, x i * x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, mem_univ _, mul_self_pos.mpr hi⟩
  have cs : (∑ i, x i)^2 ≤ N * ∑ i, x i * x i := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := x)
    simpa [sq] using this
  unfold B
  rcases le_or_gt 0 E.rho with h | h
  · have : 0 < (1-E.rho) * ∑ i, x i * x i := mul_pos (by linarith) hs
    nlinarith [mul_nonneg h (sq_nonneg (∑ i, x i))]
  · have a1 := mul_le_mul_of_nonpos_left cs h.le
    have a2 := mul_pos h1 hs
    nlinarith
lemma B_nonneg (x : Fin N → ℝ) : 0 ≤ B E.rho x x := by
  by_cases h : x = 0
  · simp [h, B]
  · exact (B_pos E h).le
lemma B_comb (r s t : ℝ) (x y : Fin N → ℝ) :
    B r (fun i => s * x i + t * y i) (fun i => s * x i + t * y i) = s^2 * B r x x + 2*s*t*B r x y + t^2 * B r y y := by
  unfold B
  have e1 : ∀ i, (s * x i + t * y i)*(s * x i + t * y i) = s^2*(x i * x i) + 2*s*t*(x i * y i) + t^2*(y i * y i) :=
    fun i => by ring
  simp_rw [e1, sum_add_distrib, ← mul_sum]; ring
lemma cauchy (x y : Fin N → ℝ) : (B E.rho x y)^2 ≤ B E.rho x x * B E.rho y y := by
  by_cases h : x = 0
  · have : B E.rho x y = 0 := by simp [h, B]
    rw [this]; have := mul_nonneg (B_nonneg E x) (B_nonneg E y); simpa using this
  · have p := B_pos E h
    have q := B_nonneg E (fun i => (-B E.rho x y) * x i + (B E.rho x x) * y i)
    rw [B_comb] at q
    have : 0 ≤ B E.rho x x * (B E.rho x x * B E.rho y y - (B E.rho x y)^2) := by nlinarith
    have := (mul_nonneg_iff_of_pos_left p).mp this; linarith

lemma B_update (r : ℝ) (l : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    B r (Function.update l i x) (Function.update l i x) = B r l l + 2*(x - l i)*b r l i + (x - l i)^2 := by
  have e : Function.update l i x = fun j => 1 * l j + (x - l i) * (Pi.single i 1 : Fin N → ℝ) j := by
    ext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [e, B_comb]
  have h1 : B r l (Pi.single i 1) = b r l i := by simp [B, b, Pi.single_apply]
  have h2 : B r (Pi.single i 1 : Fin N → ℝ) (Pi.single i 1) = 1 := by simp [B, Pi.single_apply]
  rw [h1, h2]; ring
lemma b_update (r : ℝ) (l : Fin N → ℝ) (i : Fin N) (x : ℝ) :
    b r (Function.update l i x) i = b r l i + (x - l i) := by
  unfold b
  rw [sum_update_of_mem (mem_univ i), ← add_sum_erase univ l (mem_univ i), sdiff_singleton_eq_erase]
  simp; ring

/-! ## The indifference level -/
lemma al_lt (i : Fin N) : E.al i < 1 := by
  unfold Economy.al
  have h1 : 1 < exp (2*E.r*E.c i) := Real.one_lt_exp_iff.mpr (by have := E.hr; have := E.hc i; positivity)
  have := mul_pos (sub_pos.mpr h1) (div_pos E.hse E.hst); linarith
lemma al_pos (i : Fin N) : 0 < E.al i := by
  have hr := E.hr; have hs := E.hst; have he := E.hse
  have h := E.hA4 i
  have h1 : 2*E.r*E.c i < log (1 + E.st/E.se) := by
    have := mul_lt_mul_of_pos_left h (show 0 < 2*E.r by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have h2 : exp (2*E.r*E.c i) < 1 + E.st/E.se := by
    rw [← Real.exp_log (show 0 < 1 + E.st/E.se by positivity)]; exact Real.exp_lt_exp.mpr h1
  unfold Economy.al
  have h3 : (exp (2*E.r*E.c i) - 1) * (E.se/E.st) < E.st/E.se * (E.se/E.st) :=
    mul_lt_mul_of_pos_right (by linarith) (div_pos he hs)
  have h4 : E.st/E.se * (E.se/E.st) = 1 := by field_simp
  linarith
/-- the ratio against one is α against V -/
lemma ratio_sub (l : Fin N → ℝ) (i : Fin N) :
    E.ratio l i - 1 = exp (-2*E.r*E.c i) * (E.st/E.se) * (E.al i - E.V l i) := by
  have hs := E.hst.ne'; have he := E.hse.ne'
  have h : exp (-2*E.r*E.c i) * exp (2*E.r*E.c i) = 1 := by rw [← Real.exp_add]; simp
  have h4 : E.st/E.se * (E.se/E.st) = 1 := by field_simp
  unfold Economy.ratio Economy.al
  linear_combination (1:ℝ) * h + (exp (-2*E.r*E.c i) * (exp (2*E.r*E.c i) - 1)) * h4
lemma ratio_pos (i : Fin N) : 0 < exp (-2*E.r*E.c i) * (E.st/E.se) := by
  have := E.hst; have := E.hse; positivity
lemma ratio_ge {l : Fin N → ℝ} {i : Fin N} : 1 ≤ E.ratio l i ↔ E.V l i ≤ E.al i := by
  rw [← sub_nonneg, ratio_sub, mul_nonneg_iff_of_pos_left (ratio_pos E i), sub_nonneg]
lemma ratio_eq {l : Fin N → ℝ} {i : Fin N} : E.ratio l i = 1 ↔ E.V l i = E.al i := by
  rw [← sub_eq_zero, ratio_sub, mul_eq_zero_iff_left (ratio_pos E i).ne', sub_eq_zero]; exact eq_comm
lemma ratio_le {l : Fin N → ℝ} {i : Fin N} : E.ratio l i ≤ 1 ↔ E.al i ≤ E.V l i := by
  rw [← sub_nonpos, ratio_sub]
  constructor <;> intro h
  · by_contra h'; push_neg at h'
    exact absurd h (not_le.mpr (mul_pos (ratio_pos E i) (sub_pos.mpr h')))
  · exact mul_nonpos_of_nonneg_of_nonpos (ratio_pos E i).le (sub_nonpos.mpr h)

/-! ## The test: some mixture of types λ with λ'Rλ ≤ (Σ √α_i λ_i)² -/
noncomputable def Economy.a (i : Fin N) : ℝ := √(E.al i)
lemma a_pos (i : Fin N) : 0 < E.a i := Real.sqrt_pos.mpr (al_pos E i)
lemma a_sq (i : Fin N) : E.a i ^ 2 = E.al i := Real.sq_sqrt (al_pos E i).le

def Economy.Test (l : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ l i ∧ l i ≤ 1) ∧ l ≠ 0 ∧ B E.rho l l ≤ (∑ i, E.a i * l i)^2

lemma test_of_equilibrium {l : Fin N → ℝ} (h : E.IsEquilibrium l) : E.Test l := by
  have h0 : l ≠ 0 := by
    rintro rfl
    have hN : 0 < N := by have := E.hN; omega
    have := (ratio_le E).mp ((h ⟨0, hN⟩).2.2.2.2 rfl)
    have h2 : E.V 0 ⟨0, hN⟩ = 0 := by rw [V_eq]; simp [b]
    rw [h2] at this; exact absurd this (not_le.mpr (al_pos E _))
  refine ⟨fun i => ⟨(h i).1, (h i).2.1⟩, h0, ?_⟩
  have hD := B_pos E h0
  set s := √(B E.rho l l) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hD
  have hss : s^2 = B E.rho l l := Real.sq_sqrt hD.le
  have key : ∀ i, l i * b E.rho l i ≤ l i * (E.a i * s) := fun i => by
    obtain ⟨p0, p1, p2, p3, -⟩ := h i
    rcases p0.eq_or_lt with e | p
    · rw [← e]; simp
    · have hV : E.V l i ≤ E.al i := by
        rcases p1.eq_or_lt with e | q
        · exact (ratio_ge E).mp (p2 e)
        · exact ((ratio_eq E).mp (p3 p q)).le
      rw [V_eq, div_le_iff₀ hD, ← a_sq, ← hss, ← mul_pow] at hV
      exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq hV (mul_pos (a_pos E i) hs0).le) p0
  have h1 : s^2 ≤ s * ∑ i, E.a i * l i := by
    rw [hss, B_eq, mul_sum]
    refine (sum_le_sum fun i _ => key i).trans_eq (sum_congr rfl fun i _ => by ring)
  have h2 : s ≤ ∑ i, E.a i * l i := by
    rw [sq] at h1; exact le_of_mul_le_mul_left h1 hs0
  rw [← hss]; exact pow_le_pow_left₀ hs0.le h2 2

/-- the function whose maximum over the cube is the equilibrium -/
noncomputable def Economy.g (l : Fin N → ℝ) : ℝ := ∑ i, E.a i * l i - √(B E.rho l l)
lemma g_cont : Continuous E.g := by unfold Economy.g B; fun_prop

lemma equilibrium_of_test {l0 : Fin N → ℝ} (h : E.Test l0) : ∃ l, E.IsEquilibrium l ∧ E.IsStable l := by
  obtain ⟨hb, hn, ht⟩ := h
  have hmem : ∀ l : Fin N → ℝ, l ∈ Set.Icc (0 : Fin N → ℝ) 1 ↔ ∀ i, 0 ≤ l i ∧ l i ≤ 1 := fun l => by
    simp [Set.mem_Icc, Pi.le_def, forall_and]
  have g0 : 0 ≤ E.g l0 := by
    unfold Economy.g; rw [sub_nonneg]
    exact Real.sqrt_le_iff.mpr ⟨sum_nonneg fun i _ => mul_nonneg (a_pos E i).le (hb i).1, ht⟩
  obtain ⟨l, hl, hmax, hl0⟩ : ∃ l ∈ Set.Icc (0 : Fin N → ℝ) 1, (∀ x ∈ Set.Icc (0 : Fin N → ℝ) 1, E.g x ≤ E.g l) ∧ l ≠ 0 := by
    obtain ⟨l, hl, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨l0, (hmem l0).mpr hb⟩ (g_cont E).continuousOn
    by_cases e : l = 0
    · refine ⟨l0, (hmem l0).mpr hb, fun x hx => (hm hx).trans ?_, hn⟩
      have : E.g l = 0 := by subst e; simp [Economy.g, B]
      change E.g l ≤ _; rw [this]; exact g0
    · exact ⟨l, hl, fun x hx => hm hx, e⟩
  rw [hmem] at hl
  have hD := B_pos E hl0
  set D := B E.rho l l with hDd
  set s := √D with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hD
  have hss : s^2 = D := Real.sq_sqrt hD.le
  -- the change along one coordinate
  have step : ∀ i t, 0 ≤ l i + t → l i + t ≤ 1 → 2*s*(E.a i * t) ≤ 2*t*b E.rho l i + t^2 := fun i t h0 h1 => by
    have hx : Function.update l i (l i + t) ∈ Set.Icc (0 : Fin N → ℝ) 1 := by
      rw [hmem]; intro j; by_cases hj : j = i
      · subst hj; simp [h0, h1]
      · simp [hj, hl j]
    have hm := hmax _ hx
    unfold Economy.g at hm
    have e1 : ∑ j, E.a j * Function.update l i (l i + t) j = ∑ j, E.a j * l j + E.a i * t := by
      have : ∀ j, E.a j * Function.update l i (l i + t) j = E.a j * l j + if j = i then E.a i * t else 0 := fun j => by
        by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]
      simp_rw [this, sum_add_distrib]; simp
    rw [e1, B_update, add_sub_cancel_left, ← hDd, ← hs] at hm
    have hn : 0 ≤ D + 2*t*b E.rho l i + t^2 := by
      have := B_nonneg E (Function.update l i (l i + t)); rwa [B_update, add_sub_cancel_left] at this
    have h2 := Real.sq_sqrt hn
    have h3 := sq_nonneg (√(D + 2*t*b E.rho l i + t^2) - s)
    have h4 : s * (s + E.a i * t) ≤ s * √(D + 2*t*b E.rho l i + t^2) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
    nlinarith
  have up : ∀ i, l i < 1 → E.a i * s ≤ b E.rho l i := fun i hi => by
    by_contra hc; push_neg at hc
    set d := E.a i * s - b E.rho l i with hd
    have hd0 : 0 < d := sub_pos.mpr hc
    have ht0 : 0 < min (1 - l i) d := lt_min (by linarith) hd0
    have := step i (min (1 - l i) d) (by linarith [(hl i).1]) (by linarith [min_le_left (1 - l i) d])
    have h5 := min_le_right (1 - l i) d
    have h6 : 2 * d ≤ min (1 - l i) d := by
      refine le_of_mul_le_mul_left ?_ ht0; nlinarith
    linarith
  have dn : ∀ i, 0 < l i → b E.rho l i ≤ E.a i * s := fun i hi => by
    by_contra hc; push_neg at hc
    set d := b E.rho l i - E.a i * s with hd
    have hd0 : 0 < d := sub_pos.mpr hc
    have ht0 : 0 < min (l i) d := lt_min hi hd0
    have := step i (-min (l i) d) (by linarith [min_le_left (l i) d]) (by linarith [(hl i).2])
    have h5 := min_le_right (l i) d
    have h6 : 2 * d ≤ min (l i) d := by
      refine le_of_mul_le_mul_left ?_ ht0; nlinarith
    linarith
  -- at the cap the covariance with the price is positive
  have bpos : ∀ i, 0 < b E.rho l i := fun i => by
    rcases (hl i).2.eq_or_lt with e | hi
    · have h1 := rho_low E; have h2 := E.hrho1
      have s0 : 0 ≤ ∑ j, l j := sum_nonneg fun j _ => (hl j).1
      have s1 : ∑ j, l j ≤ N := by
        have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin N))) => (hl j).2; simpa using this
      unfold b; rw [e]
      rcases le_or_gt 0 E.rho with h | h
      · have := mul_nonneg h s0; linarith
      · have := mul_le_mul_of_nonpos_left s1 h.le; linarith
    · exact (mul_pos (a_pos E i) hs0).trans_le (up i hi)
  have Vle : ∀ i, 0 < l i → E.V l i ≤ E.al i := fun i hi => by
    rw [V_eq, div_le_iff₀ hD, ← a_sq, ← hss, ← mul_pow]
    exact pow_le_pow_left₀ (bpos i).le (dn i hi) 2
  have Vge : ∀ i, l i < 1 → E.al i ≤ E.V l i := fun i hi => by
    rw [V_eq, le_div_iff₀ hD, ← a_sq, ← hss, ← mul_pow]
    exact pow_le_pow_left₀ (mul_pos (a_pos E i) hs0).le (up i hi) 2
  refine ⟨l, fun i => ⟨(hl i).1, (hl i).2, fun e => (ratio_ge E).mpr (Vle i (by rw [e]; exact one_pos)),
    fun h0 h1 => (ratio_eq E).mpr (le_antisymm (Vle i h0) (Vge i h1)),
    fun e => (ratio_le E).mpr (Vge i (by rw [e]; exact one_pos))⟩, fun i hV => ?_⟩
  have e : (fun x => E.V (Function.update l i x) i) =
      fun x => (b E.rho l i + (x - l i))^2 / (D + 2*(x - l i)*b E.rho l i + (x - l i)^2) := by
    ext x; rw [V_eq, B_update, b_update]
  have hbD : b E.rho l i ^ 2 ≤ D := by
    have h1 := al_lt E i; rw [← hV, V_eq, div_lt_one hD] at h1; exact h1.le
  have d0 : HasDerivAt (fun x => x - l i) 1 (l i) := (hasDerivAt_id _).sub_const _
  have d1 : HasDerivAt (fun x => (b E.rho l i + (x - l i))^2) (2*b E.rho l i) (l i) := by
    refine ((d0.const_add (b E.rho l i)).pow 2).congr_deriv ?_; simp
  have d2 : HasDerivAt (fun x => D + 2*(x - l i)*b E.rho l i + (x - l i)^2) (2*b E.rho l i) (l i) := by
    refine ((((d0.const_mul 2).mul_const (b E.rho l i)).const_add D).add (d0.pow 2)).congr_deriv ?_; simp
  have d3 := d1.div d2 (by simpa using hD.ne')
  rw [e]
  refine ⟨d3.differentiableAt, ?_⟩
  have d4 := d3.deriv
  have e5 : (fun x => (b E.rho l i + (x - l i))^2 / (D + 2*(x - l i)*b E.rho l i + (x - l i)^2)) =
    (fun x => (b E.rho l i + (x - l i))^2) / (fun x => D + 2*(x - l i)*b E.rho l i + (x - l i)^2) := rfl
  rw [e5, d4]
  apply div_nonneg _ (sq_nonneg _)
  simp only [sub_self, add_zero, mul_zero, zero_mul]
  have := mul_nonneg (bpos i).le (sub_nonneg.mpr hbD)
  nlinarith

/-- **Existence of equilibrium, the general test.** -/
theorem exists_iff_test : (∃ l, E.IsEquilibrium l ∧ E.IsStable l) ↔ ∃ l, E.Test l :=
  ⟨fun ⟨l, h, _⟩ => ⟨l, test_of_equilibrium E h⟩, fun ⟨_, h⟩ => equilibrium_of_test E h⟩

/-! ## The parameters in closed form -/

/-- The first k+1 types (the cheapest) carry an equilibrium. -/
def Economy.Closed (k : Fin N) : Prop :=
  E.rho * ∑ i ∈ Iic k, E.a i ≤ E.a k * (1 + k*E.rho) ∧
  E.rho * (∑ i ∈ Iic k, E.a i)^2 ≤ (1 + k*E.rho) * (∑ i ∈ Iic k, E.al i - (1 - E.rho))

lemma one_k (k : Fin N) : 0 < 1 + (k:ℝ)*E.rho := by
  have h1 := rho_low E
  have hk : (k:ℝ) ≤ (N:ℝ) - 1 := by have : (k:ℕ) + 1 ≤ N := k.2
                                    have : ((k:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast this
                                    linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt 0 E.rho with h | h
  · positivity
  · have := mul_le_mul_of_nonpos_right hk h.le; linarith

/-- the mixture on the first k+1 types -/
noncomputable def Economy.mu (k i : Fin N) : ℝ :=
  if i ∈ Iic k then E.a i * (1 + k*E.rho) - E.rho * ∑ j ∈ Iic k, E.a j else 0
lemma mu_sum (k : Fin N) : ∑ i, E.mu k i = (1-E.rho) * ∑ j ∈ Iic k, E.a j := by
  unfold Economy.mu
  rw [sum_ite_mem, univ_inter, sum_sub_distrib, ← sum_mul, sum_const, Fin.card_Iic, nsmul_eq_mul]
  push_cast; ring
lemma mu_dot (k : Fin N) : ∑ i, E.a i * E.mu k i = (1 + k*E.rho) * ∑ i ∈ Iic k, E.al i - E.rho * (∑ i ∈ Iic k, E.a i)^2 := by
  unfold Economy.mu
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_mem, univ_inter]
  have : ∀ i, E.a i * (E.a i * (1 + k*E.rho) - E.rho * ∑ j ∈ Iic k, E.a j) =
    (1 + k*E.rho) * E.al i - E.a i * (E.rho * ∑ j ∈ Iic k, E.a j) := fun i => by rw [← a_sq]; ring
  simp_rw [this, sum_sub_distrib, ← mul_sum, ← sum_mul]; ring
lemma mu_b_in {k i : Fin N} (h : i ∈ Iic k) : b E.rho (E.mu k) i = (1-E.rho)*(1 + k*E.rho) * E.a i := by
  unfold b; rw [mu_sum]; unfold Economy.mu; rw [if_pos h]; ring
lemma mu_b_out {k i : Fin N} (h : i ∉ Iic k) : b E.rho (E.mu k) i = E.rho * ((1-E.rho) * ∑ j ∈ Iic k, E.a j) := by
  unfold b; rw [mu_sum]; unfold Economy.mu; rw [if_neg h]; ring
lemma mu_B (k : Fin N) : B E.rho (E.mu k) (E.mu k) = (1-E.rho)*(1 + k*E.rho) * ∑ i, E.a i * E.mu k i := by
  rw [B_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ Iic k
  · rw [mu_b_in E h]; ring
  · have : E.mu k i = 0 := by unfold Economy.mu; rw [if_neg h]
    rw [this]; ring

/-- costs in ascending order, as in the paper: α, and so a, descends -/
lemma a_anti (hc : Monotone E.c) : Antitone E.a := fun i j h => by
  refine Real.sqrt_le_sqrt ?_
  unfold Economy.al
  have h1 : exp (2*E.r*E.c i) ≤ exp (2*E.r*E.c j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc h) (by have := E.hr; positivity))
  have := mul_le_mul_of_nonneg_right (sub_le_sub_right h1 1) (div_pos E.hse E.hst).le
  linarith

lemma test_of_closed (hc : Monotone E.c) {k : Fin N} (h : E.Closed k) : ∃ l, E.Test l := by
  have hk := one_k E k; have h1 : 0 < 1 - E.rho := sub_pos.mpr E.hrho1
  set T := ∑ i, E.a i * E.mu k i with hT
  have hTc : (1-E.rho)*(1 + k*E.rho) ≤ T := by rw [hT, mu_dot]; linarith [h.2]
  have hT0 : 0 < T := (mul_pos h1 hk).trans_le hTc
  have m0 : ∀ i, 0 ≤ E.mu k i := fun i => by
    unfold Economy.mu; split_ifs with hi
    · have := mul_le_mul_of_nonneg_right (a_anti E hc (mem_Iic.mp hi)) hk.le; linarith [h.1]
    · exact le_rfl
  have hne : E.mu k ≠ 0 := fun e => by
    rw [hT, e] at hT0; simp at hT0
  have hS : 0 < ∑ i, E.mu k i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact sum_pos' (fun j _ => m0 j) ⟨i, mem_univ _, lt_of_le_of_ne (m0 i) (Ne.symm hi)⟩
  set S := ∑ i, E.mu k i with hSd
  refine ⟨fun i => S⁻¹ * E.mu k i + 0 * E.mu k i, fun i => ⟨?_, ?_⟩, fun e => hne ?_, ?_⟩
  · have := m0 i; positivity
  · beta_reduce; rw [zero_mul, add_zero, inv_mul_le_iff₀ hS, mul_one]
    exact single_le_sum (fun j _ => m0 j) (mem_univ i)
  · ext i; have := congrFun e i
    simp only [zero_mul, add_zero, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at this
    exact this.resolve_left hS.ne'
  · rw [B_comb, mu_B, ← hT]
    have : ∑ i, E.a i * (S⁻¹ * E.mu k i + 0 * E.mu k i) = S⁻¹ * T := by
      rw [hT, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this, mul_pow]
    have h3 : (1-E.rho)*(1 + k*E.rho)*T ≤ T^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hTc hT0.le
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg S⁻¹)
    linarith

lemma closed_of_test (hc : Monotone E.c) {l : Fin N → ℝ} (h : E.Test l) : ∃ k, E.Closed k := by
  obtain ⟨hb, hn, ht⟩ := h
  have hN : 0 < N := by have := E.hN; omega
  have h1 : 0 < 1 - E.rho := sub_pos.mpr E.hrho1
  let P : Fin N → Prop := fun k => E.rho * ∑ i ∈ Iic k, E.a i ≤ E.a k * (1 + k*E.rho)
  classical
  have hP0 : P ⟨0, hN⟩ := by
    have e : Iic (⟨0, hN⟩ : Fin N) = {⟨0, hN⟩} := by ext i; simp [Fin.le_def, Fin.ext_iff]
    show E.rho * ∑ i ∈ Iic _, E.a i ≤ _
    rw [e]; simp only [sum_singleton, Nat.cast_zero, zero_mul, add_zero, mul_one]
    have := mul_pos h1 (a_pos E ⟨0, hN⟩); linarith
  obtain ⟨k, hk, hkm⟩ := (univ.filter P).exists_max_image id ⟨⟨0, hN⟩, by simp [hP0]⟩
  have hPk : P k := (mem_filter.mp hk).2
  refine ⟨k, hPk, ?_⟩
  have hk1 := one_k E k
  -- types beyond k
  have out : ∀ i, i ∉ Iic k → E.a i * (1 + k*E.rho) ≤ E.rho * ∑ j ∈ Iic k, E.a j := fun i hi => by
    have hki : k < i := not_le.mp fun h => hi (mem_Iic.mpr h)
    let n : Fin N := ⟨k+1, lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hki)) i.2⟩
    have hkn : k < n := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have hn : ¬ P n := fun hp => absurd (hkm n (by simp [hp])) (not_le.mpr hkn)
    have e : Iic n = insert n (Iic k) := by
      ext j; simp only [mem_insert, mem_Iic, Fin.le_def, Fin.ext_iff]; show (j:ℕ) ≤ k+1 ↔ (j:ℕ) = k+1 ∨ _; omega
    have hnk : n ∉ Iic k := by simpa using hkn
    have hn' : E.a n * (1 + (n:ℕ)*E.rho) < E.rho * ∑ i ∈ Iic n, E.a i := not_le.mp hn
    rw [e, sum_insert hnk] at hn'
    have hc1 : ((n:ℕ):ℝ) = k + 1 := by show (((k:ℕ)+1 : ℕ):ℝ) = _; push_cast; rfl
    rw [hc1] at hn'
    have hin : E.a i ≤ E.a n := a_anti E hc (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hki)))
    have := mul_le_mul_of_nonneg_right hin hk1.le
    linarith
  set C := (1-E.rho)*(1 + k*E.rho) with hC
  have hC0 : 0 < C := mul_pos h1 hk1
  have dom : ∀ i, C * E.a i ≤ b E.rho (E.mu k) i := fun i => by
    by_cases hi : i ∈ Iic k
    · rw [mu_b_in E hi]
    · rw [mu_b_out E hi]; have := mul_le_mul_of_nonneg_left (out i hi) h1.le; rw [hC]; linarith
  have hD := B_pos E hn
  set A := ∑ i, E.a i * l i with hA
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (a_pos E i).le (hb i).1
  have hA2 : 0 < A^2 := hD.trans_le ht
  have i1 : C * A ≤ B E.rho l (E.mu k) := by
    rw [B_eq, hA, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (dom i) (hb i).1; linarith
  have i2 := cauchy E l (E.mu k)
  rw [mu_B, ← hC] at i2
  set T := ∑ i, E.a i * E.mu k i with hT
  have i3 : (C*A)^2 ≤ (B E.rho l (E.mu k))^2 := pow_le_pow_left₀ (mul_nonneg hC0.le hA0) i1 2
  have i4 : 0 ≤ C * T := by rw [hC, hT, ← mu_B]; exact B_nonneg E _
  have i5 := mul_le_mul_of_nonneg_right ht i4
  have i6 : (C * A^2) * C ≤ (C * A^2) * T := by nlinarith
  have i7 : C ≤ T := le_of_mul_le_mul_left i6 (mul_pos hC0 hA2)
  rw [hT, mu_dot, hC] at i7; linarith

/-- **For which parameters does an equilibrium exist?** Costs ascending. An equilibrium exists if and only if, for
some k, the k+1 types with the lowest costs satisfy two explicit inequalities. -/
theorem equilibrium_exists_iff (hc : Monotone E.c) :
    (∃ l, E.IsEquilibrium l ∧ E.IsStable l) ↔
    ∃ k : Fin N, E.rho * ∑ i ∈ Iic k, √(E.al i) ≤ √(E.al k) * (1 + k*E.rho) ∧
      E.rho * (∑ i ∈ Iic k, √(E.al i))^2 ≤ (1 + k*E.rho) * (∑ i ∈ Iic k, E.al i - (1 - E.rho)) := by
  rw [exists_iff_test]
  exact ⟨fun ⟨_, h⟩ => closed_of_test E hc h, fun ⟨_, h⟩ => test_of_closed E hc h⟩

/-- Stability does not change the answer. -/
theorem exists_iff_without_stability : (∃ l, E.IsEquilibrium l) ↔ ∃ l, E.IsEquilibrium l ∧ E.IsStable l :=
  ⟨fun ⟨_, h⟩ => equilibrium_of_test E (test_of_equilibrium E h), fun ⟨l, h, _⟩ => ⟨l, h⟩⟩
end RZ
#print axioms RZ.exists_iff_test
#print axioms RZ.equilibrium_exists_iff
#print axioms RZ.exists_iff_without_stability
