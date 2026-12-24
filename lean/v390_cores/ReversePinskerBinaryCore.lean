/-
ReversePinskerBinaryCore: two finite inequalities of Edition v38.0.

1. Two states (`ld:thm:log`(iii), `lv:lem:two`): with prior `(q, 1-q)` and posterior
   `(p, 1-p)`, `KL(P‖q) <= L(q_min) χ²(P‖q)`, attained by the posterior that excludes
   the less likely state. Here `L(x) = -(1-x) log(1-x) / x`.
2. Symmetric binary report (`lv:prop:bin`): prior `(1/2, 1/2)`, posteriors `1/2 ± d`,
   `τ (1 - exp(-I d)) <= 2 τ d²` for `d` in `(0, 1/2]`, with equality only at `d = 1/2`.
   `I d` is the closed form of the Kullback-Leibler divergence; the power series of the
   text is not used.

`Real.log 0 = 0` in Mathlib, which agrees with the convention `0 log 0 = 0`.
The finite state case with three or more states is not formalized here.
-/
import Mathlib

open Real Set

namespace FamaV390.ReversePinsker

/-! ### Two states -/

/-- Kullback-Leibler divergence of `(p, 1-p)` from `(q, 1-q)`. -/
noncomputable def kl (q p : ℝ) : ℝ := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

/-- Chi-square divergence of `(p, 1-p)` from `(q, 1-q)`. -/
noncomputable def chi2 (q p : ℝ) : ℝ := (p - q) ^ 2 / q + (p - q) ^ 2 / (1 - q)

/-- The constant `L(x) = -(1-x) log(1-x) / x`. -/
noncomputable def L (x : ℝ) : ℝ := -(1 - x) * log (1 - x) / x

/-- The gap `C (p-q)² - KL` written with `p log p`, so that it is continuous on `[0,1]`. -/
private noncomputable def gapFn (C q p : ℝ) : ℝ :=
  C * (p - q) ^ 2 -
    (p * log p + (1 - p) * log (1 - p) - p * log q - (1 - p) * log (1 - q))

private noncomputable def gapD (C q p : ℝ) : ℝ :=
  2 * C * (p - q) - (log p - log (1 - p) - log q + log (1 - q))

private theorem continuous_gapFn (C q : ℝ) : Continuous (gapFn C q) := by
  have h1 : Continuous fun p : ℝ => p * log p := Real.continuous_mul_log
  have h2 : Continuous fun p : ℝ => (1 - p) * log (1 - p) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  unfold gapFn
  fun_prop

private theorem hasDerivAt_gapFn (C q : ℝ) {p : ℝ} (h0 : p ≠ 0) (h1 : 1 - p ≠ 0) :
    HasDerivAt (gapFn C q) (gapD C q p) p := by
  have a : HasDerivAt (fun x : ℝ => x * log x) (log p + 1) p := Real.hasDerivAt_mul_log h0
  have s : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub 1
  have b : HasDerivAt (fun x : ℝ => (1 - x) * log (1 - x)) ((log (1 - p) + 1) * -1) p :=
    (Real.hasDerivAt_mul_log h1).comp p s
  have c : HasDerivAt (fun x : ℝ => C * (x - q) ^ 2) (C * (2 * (p - q))) p := by
    have := (((hasDerivAt_id p).sub_const q).pow 2).const_mul C
    simpa using this
  have d : HasDerivAt (fun x : ℝ => x * log q) (log q) p := by
    simpa using (hasDerivAt_id p).mul_const (log q)
  have e := s.mul_const (log (1 - q))
  have := c.sub (((a.add b).sub d).sub e)
  refine this.congr_deriv ?_
  unfold gapD
  ring

private theorem hasDerivAt_gapD (C q : ℝ) {p : ℝ} (h0 : p ≠ 0) (h1 : 1 - p ≠ 0) :
    HasDerivAt (gapD C q) (2 * C - 1 / (p * (1 - p))) p := by
  have s : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub 1
  have a : HasDerivAt log p⁻¹ p := Real.hasDerivAt_log h0
  have b : HasDerivAt (fun x : ℝ => log (1 - x)) (-1 / (1 - p)) p := s.log h1
  have c : HasDerivAt (fun x : ℝ => 2 * C * (x - q)) (2 * C) p := by
    simpa using ((hasDerivAt_id p).sub_const q).const_mul (2 * C)
  have := c.sub (((a.sub b).sub_const (log q)).add_const (log (1 - q)))
  refine this.congr_deriv ?_
  field_simp
  ring

/-- A concave piece: if the second derivative is nonpositive inside `[a,b]` and the gap is
nonnegative at both ends, it is nonnegative on `[a,b]`. -/
private theorem gap_nonneg_concave {C q a b p : ℝ} (hab : Icc a b ⊆ Icc (0:ℝ) 1)
    (hD : ∀ t ∈ Ioo a b, 2 * C - 1 / (t * (1 - t)) ≤ 0)
    (ha : 0 ≤ gapFn C q a) (hb : 0 ≤ gapFn C q b) (hp : p ∈ Icc a b) :
    0 ≤ gapFn C q p := by
  have hab' : a ≤ b := hp.1.trans hp.2
  have ha0 : (0:ℝ) ≤ a := (hab ⟨le_rfl, hab'⟩).1
  have hb1 : b ≤ 1 := (hab ⟨hab', le_rfl⟩).2
  have inner : ∀ t ∈ interior (Icc a b), t ≠ 0 ∧ 1 - t ≠ 0 := by
    intro t ht
    rw [interior_Icc] at ht
    exact ⟨(lt_of_le_of_lt ha0 ht.1).ne',
      (sub_pos.mpr (lt_of_lt_of_le ht.2 hb1)).ne'⟩
  have conc : ConcaveOn ℝ (Icc a b) (gapFn C q) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := gapD C q)
      (f'' := fun t => 2 * C - 1 / (t * (1 - t))) (convex_Icc a b)
      (continuous_gapFn C q).continuousOn
      (fun t ht => (hasDerivAt_gapFn C q (inner t ht).1 (inner t ht).2).hasDerivWithinAt)
      (fun t ht => (hasDerivAt_gapD C q (inner t ht).1 (inner t ht).2).hasDerivWithinAt)
      (fun t ht => hD t (by rwa [interior_Icc] at ht))
  have := conc.min_le_of_mem_Icc ⟨le_rfl, hab'⟩ ⟨hab', le_rfl⟩ hp
  exact le_trans (le_min ha hb) this

/-- `q² log q >= (1-q)² log(1-q)` on `(0, 1/2]`; this is `L(1-q) <= L(q)`. -/
private theorem sq_log_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    (1 - q) ^ 2 * log (1 - q) ≤ q ^ 2 * log q := by
  set g : ℝ → ℝ := fun t => t * (t * log t) - (1 - t) * ((1 - t) * log (1 - t)) with hg
  set g' : ℝ → ℝ := fun t => 1 + 2 * (t * log t + (1 - t) * log (1 - t)) with hg'
  have cont : Continuous g := by
    have h1 : Continuous fun t : ℝ => t * log t := Real.continuous_mul_log
    have h2 : Continuous fun t : ℝ => (1 - t) * log (1 - t) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    rw [hg]; fun_prop
  have inner : ∀ t ∈ interior (Icc (0:ℝ) (1/2)), 0 < t ∧ 0 < 1 - t ∧ t ≤ 1 - t := by
    intro t ht
    rw [interior_Icc] at ht
    exact ⟨ht.1, by linarith [ht.2], by linarith [ht.2]⟩
  have d1 : ∀ t ∈ interior (Icc (0:ℝ) (1/2)), HasDerivAt g (g' t) t := by
    intro t ht
    obtain ⟨h0, h1, _⟩ := inner t ht
    have s : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have a := (hasDerivAt_id t).mul (Real.hasDerivAt_mul_log h0.ne')
    have b := s.mul ((Real.hasDerivAt_mul_log h1.ne').comp t s)
    refine (a.sub b).congr_deriv ?_
    simp only [hg', id_eq, Function.comp_apply]
    ring
  have d2 : ∀ t ∈ interior (Icc (0:ℝ) (1/2)),
      HasDerivAt g' (2 * (log t - log (1 - t))) t := by
    intro t ht
    obtain ⟨h0, h1, _⟩ := inner t ht
    have s : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have a := Real.hasDerivAt_mul_log h0.ne'
    have b := (Real.hasDerivAt_mul_log h1.ne').comp t s
    refine (((a.add b).const_mul 2).const_add 1).congr_deriv ?_
    ring
  have conc : ConcaveOn ℝ (Icc (0:ℝ) (1/2)) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) cont.continuousOn
      (fun t ht => (d1 t ht).hasDerivWithinAt)
      (fun t ht => (d2 t ht).hasDerivWithinAt)
      (fun t ht => by
        obtain ⟨h0, _, h2⟩ := inner t ht
        have := log_le_log h0 h2
        linarith)
  have h0 : g 0 = 0 := by simp [hg]
  have hh : g (1/2) = 0 := by
    have : (1:ℝ) - 1/2 = 1/2 := by norm_num
    simp only [hg, this, sub_self]
  have := conc.min_le_of_mem_Icc (x := 0) (y := 1/2) (z := q)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ⟨hq0, hq⟩
  rw [h0, hh, min_self] at this
  have e : g q = q ^ 2 * log q - (1 - q) ^ 2 * log (1 - q) := by
    simp only [hg]; ring
  linarith

/-- The two-state bound when the first state is the less likely one. -/
private theorem gap_nonneg {q p : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) (hp : p ∈ Icc (0:ℝ) 1) :
    0 ≤ gapFn (-log (1 - q) / q ^ 2) q p := by
  set C := -log (1 - q) / q ^ 2 with hC
  have h1q : 0 < 1 - q := by linarith
  have hlog : q ≤ -log (1 - q) := by
    have := log_le_sub_one_of_pos h1q
    linarith
  have hCq : 1 ≤ C * q := by
    have e : C * q = -log (1 - q) / q := by rw [hC]; field_simp
    rw [e, le_div_iff₀ hq0]
    linarith
  have hC2 : 2 ≤ C := by
    have : 0 ≤ C := by
      rw [hC]; exact div_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have hCpos : 0 < C := by linarith
  -- roots of the second derivative
  set s := sqrt (1 - 2 / C) with hs
  have h2C : 2 / C ≤ 1 := by rw [div_le_one hCpos]; exact hC2
  have h2Cpos : 0 < 2 / C := by positivity
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 2 / C := sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by
    have : s ^ 2 ≤ 1 := by rw [hs2]; linarith
    exact (sq_le_one_iff₀ hs0).mp this
  set r := (1 - s) / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hrh : r ≤ 1 / 2 := by rw [hr]; linarith
  have h2Cr : 2 * C * (r * (1 - r)) = 1 := by
    have e : r * (1 - r) = (1 - s ^ 2) / 4 := by rw [hr]; ring
    rw [e, hs2]
    field_simp
    ring
  -- `q` lies between the roots
  have hqr : r ≤ q := by
    by_contra hcon
    have hlt : q < r := lt_of_not_ge hcon
    have h1 : q * (1 - q) < r * (1 - r) := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 - q - r by linarith)]
    have h2 : 1 ≤ 2 * C * (q * (1 - q)) := by
      nlinarith [mul_le_mul_of_nonneg_right hCq h1q.le]
    nlinarith [mul_lt_mul_of_pos_left h1 (show 0 < 2 * C by linarith)]
  have hqr' : q ≤ 1 - r := by linarith
  -- middle piece: convex with a stationary zero at `q`
  have mid : ∀ t ∈ Icc r (1 - r), 0 ≤ gapFn C q t := by
    intro t ht
    have inner : ∀ u ∈ interior (Icc r (1 - r)),
        u ≠ 0 ∧ 1 - u ≠ 0 ∧ 0 ≤ 2 * C - 1 / (u * (1 - u)) := by
      intro u hu
      rw [interior_Icc] at hu
      have u0 : 0 < u := lt_of_le_of_lt hr0 hu.1
      have u1 : 0 < 1 - u := by linarith [hu.2]
      refine ⟨u0.ne', u1.ne', ?_⟩
      have h1 : r * (1 - r) ≤ u * (1 - u) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.1.le)
          (show 0 ≤ 1 - u - r by linarith [hu.2])]
      have h2 : 1 ≤ 2 * C * (u * (1 - u)) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C by linarith)]
      rw [sub_nonneg, div_le_iff₀ (mul_pos u0 u1)]
      exact h2
    have conv : ConvexOn ℝ (Icc r (1 - r)) (gapFn C q) :=
      convexOn_of_hasDerivWithinAt2_nonneg (f' := gapD C q)
        (f'' := fun u => 2 * C - 1 / (u * (1 - u))) (convex_Icc _ _)
        (continuous_gapFn C q).continuousOn
        (fun u hu => (hasDerivAt_gapFn C q (inner u hu).1 (inner u hu).2.1).hasDerivWithinAt)
        (fun u hu => (hasDerivAt_gapD C q (inner u hu).1 (inner u hu).2.1).hasDerivWithinAt)
        (fun u hu => (inner u hu).2.2)
    have hq1' : (1:ℝ) - q ≠ 0 := h1q.ne'
    have hg0 : gapFn C q q = 0 := by unfold gapFn; ring
    have hd0 : HasDerivAt (gapFn C q) 0 q := by
      have := hasDerivAt_gapFn C q hq0.ne' hq1'
      have e : gapD C q q = 0 := by unfold gapD; ring
      rwa [e] at this
    have hqmem : q ∈ Icc r (1 - r) := ⟨hqr, hqr'⟩
    rcases lt_trichotomy t q with h | h | h
    · have := conv.slope_le_of_hasDerivAt ht hqmem h hd0
      rw [slope_def_field, hg0, div_le_iff₀ (by linarith)] at this
      linarith
    · rw [h, hg0]
    · have := conv.le_slope_of_hasDerivAt hqmem ht h hd0
      rw [slope_def_field, hg0, le_div_iff₀ (by linarith)] at this
      linarith
  -- end points
  have g0 : gapFn C q 0 = 0 := by
    have e : C * q ^ 2 = -log (1 - q) := by rw [hC]; field_simp
    have e' : C * (0 - q) ^ 2 = C * q ^ 2 := by ring
    unfold gapFn
    rw [e', e]
    simp
  have g1 : 0 ≤ gapFn C q 1 := by
    have e : gapFn C q 1 = C * (1 - q) ^ 2 + log q := by simp [gapFn]
    have e2 : C * (1 - q) ^ 2 + log q =
        (q ^ 2 * log q - (1 - q) ^ 2 * log (1 - q)) / q ^ 2 := by
      rw [hC]; field_simp; ring
    rw [e, e2]
    exact div_nonneg (sub_nonneg.mpr (sq_log_le hq0.le hq)) (sq_nonneg _)
  -- outer pieces: concave
  have outerD : ∀ u : ℝ, 0 < u → u < 1 → (u ≤ r ∨ 1 - r ≤ u) →
      2 * C - 1 / (u * (1 - u)) ≤ 0 := by
    intro u u0 u1 hu
    have u1' : 0 < 1 - u := by linarith
    have h1 : u * (1 - u) ≤ r * (1 - r) := by
      rcases hu with h | h
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - u - r by linarith)]
      · nlinarith [mul_nonneg (show 0 ≤ u - (1 - r) by linarith)
          (show 0 ≤ u - r by linarith)]
    have h2 : 2 * C * (u * (1 - u)) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C by linarith)]
    rw [sub_nonpos, le_div_iff₀ (mul_pos u0 u1')]
    exact h2
  rcases le_total p r with hpr | hpr
  · refine gap_nonneg_concave (a := 0) (b := r)
      (Icc_subset_Icc le_rfl (by linarith)) (fun u hu => ?_) g0.ge
      (mid r ⟨le_rfl, by linarith⟩) ⟨hp.1, hpr⟩
    exact outerD u hu.1 (by linarith [hu.2]) (Or.inl hu.2.le)
  rcases le_total p (1 - r) with hpr' | hpr'
  · exact mid p ⟨hpr, hpr'⟩
  · refine gap_nonneg_concave (a := 1 - r) (b := 1)
      (Icc_subset_Icc (by linarith) le_rfl) (fun u hu => ?_)
      (mid (1 - r) ⟨by linarith, le_rfl⟩) g1 ⟨hpr', hp.2⟩
    exact outerD u (by linarith [hu.1]) hu.2 (Or.inr hu.1.le)

private theorem mul_log_div {a b : ℝ} (hb : b ≠ 0) :
    a * log (a / b) = a * log a - a * log b := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · rw [log_div h hb]; ring

private theorem kl_le_small {q p : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (hp : p ∈ Icc (0:ℝ) 1) : kl q p ≤ L q * chi2 q p := by
  have h := gap_nonneg hq0 hq hp
  have h1q : (1:ℝ) - q ≠ 0 := by
    have : 0 < 1 - q := by linarith
    exact this.ne'
  have ek : kl q p =
      p * log p + (1 - p) * log (1 - p) - p * log q - (1 - p) * log (1 - q) := by
    unfold kl
    rw [mul_log_div hq0.ne', mul_log_div h1q]
    ring
  have er : L q * chi2 q p = -log (1 - q) / q ^ 2 * (p - q) ^ 2 := by
    unfold L chi2
    field_simp
    ring
  unfold gapFn at h
  linarith

theorem kl_swap (q p : ℝ) : kl (1 - q) (1 - p) = kl q p := by
  unfold kl
  rw [sub_sub_cancel, sub_sub_cancel, add_comm]

theorem chi2_swap (q p : ℝ) : chi2 (1 - q) (1 - p) = chi2 q p := by
  unfold chi2
  rw [sub_sub_cancel, add_comm]
  congr 2 <;> ring

/-- **Two-state reverse Pinsker inequality**: `KL <= L(q_min) χ²`. -/
theorem kl_le_L_min_mul_chi2 {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp : p ∈ Icc (0:ℝ) 1) : kl q p ≤ L (min q (1 - q)) * chi2 q p := by
  rcases le_total q (1 / 2) with h | h
  · rw [min_eq_left (by linarith)]
    exact kl_le_small hq0 h hp
  · rw [min_eq_right (by linarith), ← kl_swap, ← chi2_swap]
    exact kl_le_small (by linarith) (by linarith)
      ⟨by linarith [hp.2], by linarith [hp.1]⟩

/-- The posterior that excludes the first state attains the constant `L q`. -/
theorem kl_eq_at_exclusion {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    kl q 0 = L q * chi2 q 0 := by
  have h1q : (1:ℝ) - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have e : kl q 0 = -log (1 - q) := by
    unfold kl
    simp [one_div, log_inv]
  rw [e]
  unfold L chi2
  have := hq0.ne'
  field_simp
  ring

theorem chi2_exclusion_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < chi2 q 0 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h2 : (0 - q) ^ 2 = q ^ 2 := by ring
  unfold chi2
  rw [h2]
  positivity

/-- `L(q_min)` is the smallest constant: any `K` that works for all posteriors is at least
`L(q_min)`. -/
theorem L_min_le_of_bound {q K : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hK : ∀ p ∈ Icc (0:ℝ) 1, kl q p ≤ K * chi2 q p) : L (min q (1 - q)) ≤ K := by
  have small : ∀ q : ℝ, 0 < q → q < 1 →
      (∀ p ∈ Icc (0:ℝ) 1, kl q p ≤ K * chi2 q p) → L q ≤ K := by
    intro q h0 h1 h
    have h' := h 0 ⟨le_rfl, zero_le_one⟩
    rw [kl_eq_at_exclusion h0 h1] at h'
    exact le_of_mul_le_mul_right h' (chi2_exclusion_pos h0 h1)
  rcases le_total q (1 / 2) with h | h
  · rw [min_eq_left (by linarith)]
    exact small q hq0 hq1 hK
  · rw [min_eq_right (by linarith)]
    refine small (1 - q) (by linarith) (by linarith) fun p hp => ?_
    have := hK (1 - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
    rwa [← kl_swap, ← chi2_swap, sub_sub_cancel] at this

/-! ### Symmetric binary report -/

/-- Information of the symmetric binary report with posteriors `1/2 ± d`. -/
noncomputable def I (d : ℝ) : ℝ :=
  (1 / 2 + d) * log (1 + 2 * d) + (1 / 2 - d) * log (1 - 2 * d)

/-- `I d` is the divergence of the posterior `1/2 + d` from the uniform prior. -/
theorem I_eq_kl (d : ℝ) : I d = kl (1 / 2) (1 / 2 + d) := by
  unfold I kl
  have h1 : (1 / 2 + d) / (1 / 2) = 1 + 2 * d := by ring
  have h2 : (1 - (1 / 2 + d)) / (1 - 1 / 2) = 1 - 2 * d := by ring
  have h3 : 1 - (1 / 2 + d) = 1 / 2 - d := by ring
  rw [h1, h2, h3]

private noncomputable def F (x : ℝ) : ℝ :=
  -log (1 - x ^ 2 / 2) - ((1 + x) * log (1 + x) + (1 - x) * log (1 - x)) / 2

private noncomputable def F' (x : ℝ) : ℝ :=
  x / (1 - x ^ 2 / 2) - (log (1 + x) - log (1 - x)) / 2

private theorem F_den {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < 1 - x ^ 2 / 2 := by
  nlinarith

private theorem continuousOn_F : ContinuousOn F (Icc (0:ℝ) 1) := by
  have h1 : Continuous fun x : ℝ => (1 + x) * log (1 + x) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous fun x : ℝ => (1 - x) * log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h3 : ContinuousOn (fun x : ℝ => log (1 - x ^ 2 / 2)) (Icc (0:ℝ) 1) :=
    ContinuousOn.log (by fun_prop) fun x hx => (F_den hx.1 hx.2).ne'
  exact h3.neg.sub ((h1.add h2).div_const 2).continuousOn

private theorem hasDerivAt_F {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : HasDerivAt F (F' x) x := by
  have a : 1 + x ≠ 0 := by
    have : 0 < 1 + x := by linarith
    exact this.ne'
  have b : 1 - x ≠ 0 := (sub_pos.mpr h1).ne'
  have c : 1 - x ^ 2 / 2 ≠ 0 := (F_den h0 h1.le).ne'
  have sa : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have sb : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have sc : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).congr_deriv ?_
    push_cast
    ring
  have A := (Real.hasDerivAt_mul_log a).comp x sa
  have B := (Real.hasDerivAt_mul_log b).comp x sb
  have C := sc.log c
  refine (C.neg.sub ((A.add B).div_const 2)).congr_deriv ?_
  unfold F'
  ring

private theorem hasDerivAt_F' {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt F' (x ^ 2 * (2 - 3 * x ^ 2) / (4 * (1 - x ^ 2 / 2) ^ 2 * (1 - x ^ 2))) x := by
  have a : 1 + x ≠ 0 := by
    have : 0 < 1 + x := by linarith
    exact this.ne'
  have b : 1 - x ≠ 0 := (sub_pos.mpr h1).ne'
  have c : 1 - x ^ 2 / 2 ≠ 0 := (F_den h0.le h1.le).ne'
  have e : 1 - x ^ 2 ≠ 0 := by
    have : 0 < 1 - x ^ 2 := by nlinarith
    exact this.ne'
  have sa : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have sb : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have sc : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).congr_deriv ?_
    push_cast
    ring
  have A := (hasDerivAt_id x).div sc c
  have B := ((sa.log a).sub (sb.log b)).div_const 2
  refine (A.sub B).congr_deriv ?_
  have c' : 2 - x ^ 2 ≠ 0 := by
    intro h
    apply c
    linarith
  simp only [id_eq]
  field_simp
  ring

private theorem F_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < F x := by
  have F0 : F 0 = 0 := by simp [F]
  have F1 : F 1 = 0 := by
    have e1 : (1:ℝ) - 1 ^ 2 / 2 = 2⁻¹ := by norm_num
    have e2 : (1:ℝ) + 1 = 2 := by norm_num
    unfold F
    rw [e1, e2, log_inv, sub_self, log_zero]
    ring
  have F'0 : F' 0 = 0 := by simp [F']
  -- `F''` changes sign at `c = sqrt (2/3)`
  set c : ℝ := sqrt (2 / 3) with hc
  have c0 : 0 < c := by rw [hc]; exact sqrt_pos.mpr (by norm_num)
  have c2 : c ^ 2 = 2 / 3 := by rw [hc]; exact sq_sqrt (by norm_num)
  have c1 : c < 1 := by
    have : c ^ 2 < 1 := by rw [c2]; norm_num
    exact (sq_lt_one_iff₀ c0.le).mp this
  have convexPart : ∀ t : ℝ, 0 < t → t ≤ c → 0 < F t := by
    intro t t0 tc
    have F'mono : StrictMonoOn F' (Icc (0:ℝ) c) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun u hu => ?_
      · have den : ∀ u ∈ Icc (0:ℝ) c, 1 - u ^ 2 / 2 ≠ 0 := fun u hu =>
          (F_den hu.1 (hu.2.trans c1.le)).ne'
        have pa : ∀ u ∈ Icc (0:ℝ) c, 1 + u ≠ 0 := fun u hu => by
          have : 0 < 1 + u := by linarith [hu.1]
          exact this.ne'
        have pb : ∀ u ∈ Icc (0:ℝ) c, 1 - u ≠ 0 := fun u hu =>
          (sub_pos.mpr (lt_of_le_of_lt hu.2 c1)).ne'
        unfold F'
        exact (continuousOn_id.div (by fun_prop) den).sub
          (((ContinuousOn.log (by fun_prop) pa).sub
            (ContinuousOn.log (by fun_prop) pb)).div_const 2)
      · rw [interior_Icc] at hu
        have u1 : u < 1 := hu.2.trans c1
        rw [(hasDerivAt_F' hu.1 u1).deriv]
        have h2 : u ^ 2 < 2 / 3 := by
          rw [← c2]; exact pow_lt_pow_left₀ hu.2 hu.1.le two_ne_zero
        have h3 : 0 < 1 - u ^ 2 := by linarith
        have h4 : 0 < 1 - u ^ 2 / 2 := by linarith
        have h5 : 0 < 2 - 3 * u ^ 2 := by linarith
        have h6 : 0 < u := hu.1
        positivity
    have Fmono : StrictMonoOn F (Icc (0:ℝ) c) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_F.mono (Icc_subset_Icc le_rfl c1.le)) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_F hu.1.le (hu.2.trans c1)).deriv, ← F'0]
      exact F'mono ⟨le_rfl, c0.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    rw [← F0]
    exact Fmono ⟨le_rfl, c0.le⟩ ⟨t0.le, tc⟩ t0
  rcases le_or_gt x c with hxc | hxc
  · exact convexPart x h0 hxc
  have conc : ConcaveOn ℝ (Icc c 1) F := by
    have inner : ∀ u ∈ interior (Icc c (1:ℝ)), 0 < u ∧ u < 1 ∧ 2 / 3 < u ^ 2 := by
      intro u hu
      rw [interior_Icc] at hu
      refine ⟨c0.trans hu.1, hu.2, ?_⟩
      rw [← c2]; exact pow_lt_pow_left₀ hu.1 c0.le two_ne_zero
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := F')
      (f'' := fun u => u ^ 2 * (2 - 3 * u ^ 2) / (4 * (1 - u ^ 2 / 2) ^ 2 * (1 - u ^ 2)))
      (convex_Icc _ _) (continuousOn_F.mono (Icc_subset_Icc c0.le le_rfl))
      (fun u hu => (hasDerivAt_F (inner u hu).1.le (inner u hu).2.1).hasDerivWithinAt)
      (fun u hu => (hasDerivAt_F' (inner u hu).1 (inner u hu).2.1).hasDerivWithinAt)
      (fun u hu => ?_)
    obtain ⟨u0, u1, u2⟩ := inner u hu
    have h3 : 0 ≤ 1 - u ^ 2 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h3)
  have c1' : 0 < 1 - c := sub_pos.mpr c1
  set a := (1 - x) / (1 - c) with ha
  set b := (x - c) / (1 - c) with hb
  have a0 : 0 < a := div_pos (sub_pos.mpr h1) c1'
  have b0 : 0 ≤ b := div_nonneg (by linarith) c1'.le
  have ab : a + b = 1 := by
    rw [ha, hb, ← add_div, div_eq_one_iff_eq c1'.ne']; ring
  have hx' : a • c + b • (1:ℝ) = x := by
    simp only [smul_eq_mul, ha, hb]
    field_simp
    ring
  have := conc.2 (left_mem_Icc.mpr c1.le) (right_mem_Icc.mpr c1.le) a0.le b0 ab
  rw [hx', F1, smul_zero, add_zero, smul_eq_mul] at this
  exact lt_of_lt_of_le (mul_pos a0 (convexPart c c0 le_rfl)) this

/-- `I d <= -log (1 - 2 d²)`, strictly inside `(0, 1/2)`. -/
theorem I_lt_neg_log {d : ℝ} (h0 : 0 < d) (h1 : d < 1 / 2) : I d < -log (1 - 2 * d ^ 2) := by
  have h := F_pos (x := 2 * d) (by linarith) (by linarith)
  unfold F at h
  have e : 1 - (2 * d) ^ 2 / 2 = 1 - 2 * d ^ 2 := by ring
  rw [e] at h
  have eI : I d = ((1 + 2 * d) * log (1 + 2 * d) + (1 - 2 * d) * log (1 - 2 * d)) / 2 := by
    unfold I; ring
  linarith

/-- At full revelation the information is `log 2`. -/
theorem I_half : I (1 / 2) = log 2 := by
  have e1 : (1:ℝ) + 2 * (1 / 2) = 2 := by norm_num
  have e2 : (1:ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have e3 : (1:ℝ) / 2 - 1 / 2 = 0 := by norm_num
  unfold I
  rw [e1, e2, e3]
  ring

private theorem eq_at_half : 1 - exp (-I (1 / 2)) = 2 * (1 / 2 : ℝ) ^ 2 := by
  rw [I_half, exp_neg, exp_log two_pos]
  norm_num

private theorem lt_inside {d : ℝ} (h0 : 0 < d) (h1 : d < 1 / 2) :
    1 - exp (-I d) < 2 * d ^ 2 := by
  have hpos : 0 < 1 - 2 * d ^ 2 := by nlinarith
  have h := I_lt_neg_log h0 h1
  have h' : log (1 - 2 * d ^ 2) < -I d := by linarith
  have := (log_lt_iff_lt_exp hpos).mp h'
  linarith

/-- `1 - exp (-I d) <= 2 d²` on `(0, 1/2]`. -/
theorem one_sub_exp_le {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) :
    1 - exp (-I d) ≤ 2 * d ^ 2 := by
  rcases h1.lt_or_eq with h | h
  · exact (lt_inside h0 h).le
  · rw [h]; exact eq_at_half.le

/-- **Symmetric binary report**: `τ (1 - exp (-I d)) <= 2 τ d²`. -/
theorem binary_report_bound {τ d : ℝ} (hτ : 0 ≤ τ) (h0 : 0 < d) (h1 : d ≤ 1 / 2) :
    τ * (1 - exp (-I d)) ≤ 2 * τ * d ^ 2 := by
  have := mul_le_mul_of_nonneg_left (one_sub_exp_le h0 h1) hτ
  linarith

/-- For `τ > 0` equality holds exactly at full revelation. -/
theorem binary_report_eq_iff {τ d : ℝ} (hτ : 0 < τ) (h0 : 0 < d) (h1 : d ≤ 1 / 2) :
    τ * (1 - exp (-I d)) = 2 * τ * d ^ 2 ↔ d = 1 / 2 := by
  constructor
  · intro h
    rcases h1.lt_or_eq with hlt | heq
    · have := mul_lt_mul_of_pos_left (lt_inside h0 hlt) hτ
      linarith
    · exact heq
  · intro h
    rw [h, eq_at_half]
    ring

end FamaV390.ReversePinsker
