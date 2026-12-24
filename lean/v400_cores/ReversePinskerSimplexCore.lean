/-
ReversePinskerSimplexCore: the sharp reverse Pinsker constant on a finite state space
(Theorem 1.47, `lv:thm:K`, of Edition v39.0).

For a prior `q` with all `q i > 0`, `∑ q i = 1`, at least two states, and `m = min_i q i`:

* `KL(P‖q) ≤ L(m) χ²(P‖q)` for every `P` in the simplex, `L(x) = -(1-x) log(1-x) / x`;
* equality holds iff `P = q` or `P = q(·|{i}ᶜ)` for a state with `q i = m`;
* `L(m)` is the smallest constant valid for all `P`.

`Real.log 0 = 0` in Mathlib, which agrees with the convention `0 log 0 = 0`.
The module imports only Mathlib.
-/
import Mathlib

open Real Set Finset

namespace FamaV400.SimplexPinsker

/-! ### The constant `L` -/

/-- The constant `L(x) = -(1-x) log(1-x) / x`. -/
noncomputable def L (x : ℝ) : ℝ := -(1 - x) * log (1 - x) / x

theorem L_antitone : AntitoneOn L (Ioo (0:ℝ) 1) := by
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt L ((log (1 - x) + x) / x ^ 2) x := by
    intro x hx
    have h0 : x ≠ 0 := hx.1.ne'
    have h1 : (1:ℝ) - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have s : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have a : HasDerivAt (fun t : ℝ => (1 - t) * log (1 - t)) ((log (1 - x) + 1) * -1) x :=
      (Real.hasDerivAt_mul_log h1).comp x s
    have b := (a.neg).div (hasDerivAt_id x) h0
    have e : L = fun t => -((1 - t) * log (1 - t)) / t := by
      funext t; unfold L; ring
    rw [e]
    refine b.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ioo] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    have := log_le_sub_one_of_pos (sub_pos.mpr hx.2)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem L_half : L (1 / 2) = log 2 := by
  have e : (1:ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  unfold L
  rw [e, log_inv]
  ring

theorem half_lt_L {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1 / 2) : 1 / 2 < L m := by
  have h := L_antitone ⟨h0, by linarith⟩ (⟨by norm_num, by norm_num⟩ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1) h1
  rw [L_half] at h
  have := Real.log_two_gt_d9
  linarith

/-! ### Two states, strict form in the interior -/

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

private theorem deriv2_gapFn (C q : ℝ) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    deriv^[2] (gapFn C q) u = 2 * C - 1 / (u * (1 - u)) := by
  have e : deriv (gapFn C q) =ᶠ[nhds u] gapD C q := by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact (hasDerivAt_gapFn C q ht.1.ne' (sub_pos.mpr ht.2).ne').deriv
  show deriv (deriv (gapFn C q)) u = _
  rw [e.deriv_eq]
  exact (hasDerivAt_gapD C q h0.ne' (sub_pos.mpr h1).ne').deriv

/-- `q² log q ≥ (1-q)² log(1-q)` on `(0, 1/2]`. -/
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

/-- The two-state gap is strictly positive inside `(0,1)` away from the prior. -/
private theorem gap_pos {q p : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≠ q) : 0 < gapFn (-log (1 - q) / q ^ 2) q p := by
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
  have hqr : r ≤ q := by
    by_contra hcon
    have hlt : q < r := lt_of_not_ge hcon
    have h1 : q * (1 - q) < r * (1 - r) := by
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 - q - r by linarith)]
    have h2 : 1 ≤ 2 * C * (q * (1 - q)) := by
      nlinarith [mul_le_mul_of_nonneg_right hCq h1q.le]
    nlinarith [mul_lt_mul_of_pos_left h1 (show 0 < 2 * C by linarith)]
  have hqr' : q ≤ 1 - r := by linarith
  have hqmem : q ∈ Icc r (1 - r) := ⟨hqr, hqr'⟩
  -- strictly convex middle piece with a stationary zero at `q`
  have conv : StrictConvexOn ℝ (Icc r (1 - r)) (gapFn C q) := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (continuous_gapFn C q).continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    have u0 : 0 < u := lt_of_le_of_lt hr0 hu.1
    have u1 : u < 1 := by linarith [hu.2]
    rw [deriv2_gapFn C q u0 u1]
    have h1 : r * (1 - r) < u * (1 - u) := by
      nlinarith [mul_pos (sub_pos.mpr hu.1) (show 0 < 1 - u - r by linarith [hu.2])]
    have h2 : 1 < 2 * C * (u * (1 - u)) := by
      nlinarith [mul_lt_mul_of_pos_left h1 (show 0 < 2 * C by linarith)]
    rw [sub_pos, div_lt_iff₀ (mul_pos u0 (by linarith))]
    exact h2
  have g_q : gapFn C q q = 0 := by unfold gapFn; ring
  have hd0 : HasDerivAt (gapFn C q) 0 q := by
    have := hasDerivAt_gapFn C q hq0.ne' h1q.ne'
    have e : gapD C q q = 0 := by unfold gapD; ring
    rwa [e] at this
  have mid : ∀ t ∈ Icc r (1 - r), t ≠ q → 0 < gapFn C q t := by
    intro t ht htq
    rcases lt_or_gt_of_ne htq with h | h
    · have := conv.slope_lt_of_hasDerivAt ht hqmem h hd0
      rw [slope_def_field, g_q, div_lt_iff₀ (by linarith)] at this
      linarith
    · have := conv.lt_slope_of_hasDerivAt hqmem ht h hd0
      rw [slope_def_field, g_q, lt_div_iff₀ (by linarith)] at this
      linarith
  have mid0 : ∀ t ∈ Icc r (1 - r), 0 ≤ gapFn C q t := by
    intro t ht
    rcases eq_or_ne t q with h | h
    · rw [h, g_q]
    · exact (mid t ht h).le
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
  -- strictly concave outer pieces
  have outer : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (b ≤ r ∨ 1 - r ≤ a) → 0 ≤ gapFn C q a →
      0 ≤ gapFn C q b → ∀ t, a < t → t < b → 0 < gapFn C q t := by
    intro a b ha hb hside hga hgb t hat htb
    have hab : a < b := hat.trans htb
    have conc : StrictConcaveOn ℝ (Icc a b) (gapFn C q) := by
      refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _)
        (continuous_gapFn C q).continuousOn fun u hu => ?_
      rw [interior_Icc] at hu
      have u0 : 0 < u := lt_of_le_of_lt ha hu.1
      have u1 : u < 1 := lt_of_lt_of_le hu.2 hb
      rw [deriv2_gapFn C q u0 u1]
      have h1 : u * (1 - u) < r * (1 - r) := by
        rcases hside with h | h
        · have hur : u < r := lt_of_lt_of_le hu.2 h
          nlinarith [mul_pos (sub_pos.mpr hur) (show 0 < 1 - u - r by linarith)]
        · have hur : 1 - r < u := lt_of_le_of_lt h hu.1
          nlinarith [mul_pos (show 0 < u - (1 - r) by linarith)
            (show 0 < u - r by linarith)]
      have h2 : 2 * C * (u * (1 - u)) < 1 := by
        nlinarith [mul_lt_mul_of_pos_left h1 (show 0 < 2 * C by linarith)]
      rw [sub_neg, lt_div_iff₀ (mul_pos u0 (by linarith))]
      exact h2
    have hmem : t ∈ openSegment ℝ a b := by
      rw [openSegment_eq_Ioo hab]; exact ⟨hat, htb⟩
    have := conc.lt_on_openSegment (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
      hab.ne hmem
    exact lt_of_le_of_lt (le_min hga hgb) this
  rcases lt_or_ge p r with hpr | hpr
  · exact outer 0 r le_rfl (by linarith) (Or.inl le_rfl) g0.ge
      (mid0 r ⟨le_rfl, by linarith⟩) p hp0 hpr
  rcases le_or_gt p (1 - r) with hpr' | hpr'
  · exact mid p ⟨hpr, hpr'⟩ hpq
  · exact outer (1 - r) 1 (by linarith) le_rfl (Or.inr le_rfl)
      (mid0 (1 - r) ⟨by linarith, le_rfl⟩) g1 p hpr' hp1

private theorem mul_log_div' {a b : ℝ} (hb : b ≠ 0) :
    a * log (a / b) = a * log a - a * log b := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · rw [log_div h hb]; ring

/-- Two-state divergence of `(p,1-p)` from `(q,1-q)`. -/
noncomputable def kl₂ (q p : ℝ) : ℝ := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

/-- Two-state chi-square. -/
noncomputable def chi₂ (q p : ℝ) : ℝ := (p - q) ^ 2 / q + (p - q) ^ 2 / (1 - q)

/-- **Two states, strict** (Lemma `lv:lem:two` in the interior). -/
theorem kl₂_lt_L_min_mul_chi₂ {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≠ q) : kl₂ q p < L (min q (1 - q)) * chi₂ q p := by
  have small : ∀ q p : ℝ, 0 < q → q ≤ 1 / 2 → 0 < p → p < 1 → p ≠ q →
      kl₂ q p < L q * chi₂ q p := by
    intro q p hq0 hq hp0 hp1 hpq
    have h := gap_pos hq0 hq hp0 hp1 hpq
    have h1q : (1:ℝ) - q ≠ 0 := by
      have : 0 < 1 - q := by linarith
      exact this.ne'
    have ek : kl₂ q p =
        p * log p + (1 - p) * log (1 - p) - p * log q - (1 - p) * log (1 - q) := by
      unfold kl₂
      rw [mul_log_div' hq0.ne', mul_log_div' h1q]
      ring
    have er : L q * chi₂ q p = -log (1 - q) / q ^ 2 * (p - q) ^ 2 := by
      unfold L chi₂
      field_simp
      ring
    unfold gapFn at h
    linarith
  rcases le_total q (1 / 2) with h | h
  · rw [min_eq_left (by linarith)]
    exact small q p hq0 h hp0 hp1 hpq
  · rw [min_eq_right (by linarith)]
    have e1 : kl₂ (1 - q) (1 - p) = kl₂ q p := by
      unfold kl₂; rw [sub_sub_cancel, sub_sub_cancel, add_comm]
    have e2 : chi₂ (1 - q) (1 - p) = chi₂ q p := by
      unfold chi₂; rw [sub_sub_cancel, add_comm]; congr 2 <;> ring
    rw [← e1, ← e2]
    exact small (1 - q) (1 - p) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun e => hpq (by linarith))

/-! ### The function `k` -/

/-- `k t = t (log t - ℓ (t - 1))`. -/
noncomputable def k (ℓ t : ℝ) : ℝ := t * log t - ℓ * (t * (t - 1))

private theorem continuous_k (ℓ : ℝ) : Continuous (k ℓ) := by
  have h1 : Continuous fun t : ℝ => t * log t := Real.continuous_mul_log
  unfold k
  fun_prop

private theorem hasDerivAt_k (ℓ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (k ℓ) (log t + 1 - ℓ * (2 * t - 1)) t := by
  have a := Real.hasDerivAt_mul_log ht
  have b := ((hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1)).const_mul ℓ
  refine (a.sub b).congr_deriv ?_
  simp only [id_eq]
  ring

private theorem strictConvexOn_k {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictConvexOn ℝ (Icc 0 (1 / (2 * ℓ))) (k ℓ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) (continuous_k ℓ).continuousOn
    fun u hu => ?_
  rw [interior_Icc] at hu
  have u0 : 0 < u := hu.1
  have e : deriv (k ℓ) =ᶠ[nhds u] fun t => log t + 1 - ℓ * (2 * t - 1) := by
    filter_upwards [Ioi_mem_nhds u0] with t ht
    exact (hasDerivAt_k ℓ (ne_of_gt ht)).deriv
  have d : HasDerivAt (fun t => log t + 1 - ℓ * (2 * t - 1)) (u⁻¹ - ℓ * 2) u := by
    have a := (Real.hasDerivAt_log u0.ne').add_const 1
    have b := (((hasDerivAt_id u).const_mul 2).sub_const 1).const_mul ℓ
    refine (a.sub b).congr_deriv ?_
    ring
  show 0 < deriv (deriv (k ℓ)) u
  rw [e.deriv_eq, d.deriv]
  have h2 : u * (2 * ℓ) < 1 := by
    rw [← lt_div_iff₀ (by positivity)]; exact hu.2
  have : ℓ * 2 < u⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ u0]; linarith
  linarith

private theorem strictAntiOn_h {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictAntiOn (fun t => log t - 2 * ℓ * t) (Ici (1 / (2 * ℓ))) := by
  have hc : (0:ℝ) < 1 / (2 * ℓ) := by positivity
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ fun u hu => ?_
  · refine (ContinuousOn.log continuousOn_id fun t ht => ?_).sub (by fun_prop)
    exact (lt_of_lt_of_le hc ht).ne'
  · rw [interior_Ici] at hu
    have u0 : 0 < u := hc.trans hu
    have d : HasDerivAt (fun t => log t - 2 * ℓ * t) (u⁻¹ - 2 * ℓ) u := by
      have a := Real.hasDerivAt_log u0.ne'
      have b := (hasDerivAt_id u).const_mul (2 * ℓ)
      refine (a.sub b).congr_deriv ?_
      ring
    rw [d.deriv]
    have h2 : 1 < u * (2 * ℓ) := by
      rw [← div_lt_iff₀ (by positivity)]; exact hu
    have : u⁻¹ < 2 * ℓ := by
      rw [inv_eq_one_div, div_lt_iff₀ u0]; linarith
    linarith

/-- Sign window: with `ℓ = L m`, `k` is negative on `(0,1)` and beyond `1/(1-m)`. -/
private theorem k_neg {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 < t)
    (ht : t < 1 ∨ 1 / (1 - m) < t) : k (L m) t < 0 := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  set t1 := 1 / (1 - m) with ht1
  have t11 : 1 < t1 := by rw [ht1, lt_div_iff₀ h1m]; linarith
  set ψ : ℝ → ℝ := fun u => log u - L m * (u - 1) with hψ
  have conc : StrictConcaveOn ℝ (Ioi 0) ψ := by
    have lin : ConvexOn ℝ (Ioi (0:ℝ)) (fun u => L m * (u - 1)) := by
      refine ⟨convex_Ioi _, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
      have eb : b = 1 - a := by linarith
      subst eb
      simp only [smul_eq_mul]
      ring
    exact strictConcaveOn_log_Ioi.sub_convexOn lin
  have z1 : ψ 1 = 0 := by simp [hψ]
  have zt : ψ t1 = 0 := by
    have e : t1 - 1 = m / (1 - m) := by rw [ht1]; field_simp; ring
    have e2 : log t1 = -log (1 - m) := by rw [ht1, one_div, log_inv]
    simp only [hψ, e, e2, L]
    field_simp
    ring
  have key : ψ t < 0 := by
    by_contra hcon
    have hge : 0 ≤ ψ t := not_lt.mp hcon
    rcases ht with h | h
    · have hmem : (1:ℝ) ∈ openSegment ℝ t t1 := by
        rw [openSegment_eq_Ioo (h.trans t11)]; exact ⟨h, t11⟩
      have := conc.lt_on_openSegment (x := t) (y := t1) ht0 (show (0:ℝ) < t1 by linarith)
        (h.trans t11).ne hmem
      rw [z1, zt] at this
      exact absurd this (not_lt.mpr (le_min hge le_rfl))
    · have hmem : t1 ∈ openSegment ℝ 1 t := by
        rw [openSegment_eq_Ioo (t11.trans h)]; exact ⟨t11, h⟩
      have := conc.lt_on_openSegment (x := 1) (y := t) (show (0:ℝ) < 1 by norm_num) ht0
        (t11.trans h).ne hmem
      rw [z1, zt] at this
      exact absurd this (not_lt.mpr (le_min le_rfl hge))
  have e : k (L m) t = t * ψ t := by simp only [k, hψ]; ring
  rw [e]
  exact mul_neg_of_pos_of_neg ht0 key

private theorem k_t1 {m : ℝ} (hm1 : m < 1) (hm0 : 0 < m) : k (L m) (1 / (1 - m)) = 0 := by
  have h1m : (1:ℝ) - m ≠ 0 := (sub_pos.mpr hm1).ne'
  have e : (1:ℝ) / (1 - m) - 1 = m / (1 - m) := by field_simp; ring
  have e2 : log (1 / (1 - m)) = -log (1 - m) := by rw [one_div, log_inv]
  unfold k
  rw [e, e2]
  unfold L
  field_simp
  ring

@[simp] private theorem k_zero (ℓ : ℝ) : k ℓ 0 = 0 := by simp [k]

@[simp] private theorem k_one (ℓ : ℝ) : k ℓ 1 = 0 := by simp [k]

private theorem k_nonpos {m t : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (ht0 : 0 ≤ t)
    (ht : t ≤ 1 ∨ 1 / (1 - m) ≤ t) : k (L m) t ≤ 0 := by
  rcases ht0.lt_or_eq with h0 | h0
  swap
  · rw [← h0]; simp
  rcases ht with h | h
  · rcases h.lt_or_eq with h | h
    · exact (k_neg hm0 hm1 h0 (Or.inl h)).le
    · rw [h]; simp
  · rcases h.lt_or_eq with h | h
    · exact (k_neg hm0 hm1 h0 (Or.inr h)).le
    · rw [← h, k_t1 hm1 hm0]

/-! ### The simplex -/

variable {ι : Type*} [Fintype ι]

/-- The probability vectors on `ι`. -/
def simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {P | (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1}

private theorem isCompact_simplex : IsCompact (simplex ι) := by
  have box : IsCompact (Set.univ.pi fun _ : ι => Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine box.of_isClosed_subset ?_ fun P hP i _ => ⟨hP.1 i, ?_⟩
  · have e : simplex ι = (⋂ i, {P : ι → ℝ | 0 ≤ P i}) ∩ {P | ∑ i, P i = 1} := by
      ext P; simp [simplex]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · rw [← hP.2]
    exact single_le_sum (fun j _ => hP.1 j) (mem_univ i)

/-- Kullback-Leibler divergence on a finite state space. -/
noncomputable def kl (q P : ι → ℝ) : ℝ := ∑ i, P i * log (P i / q i)

/-- Chi-square divergence on a finite state space. -/
noncomputable def chi2 (q P : ι → ℝ) : ℝ := ∑ i, (P i - q i) ^ 2 / q i

/-- The smallest prior probability. -/
noncomputable def qmin [Nonempty ι] (q : ι → ℝ) : ℝ := Finset.univ.inf' univ_nonempty q

/-- The prior conditioned on excluding state `i`. -/
noncomputable def excl [DecidableEq ι] (q : ι → ℝ) (i : ι) : ι → ℝ :=
  fun l => if l = i then 0 else q l / (1 - q i)

private noncomputable def Fk (ℓ : ℝ) (q P : ι → ℝ) : ℝ := ∑ i, q i * k ℓ (P i / q i)

private theorem gap_eq_Fk (ℓ : ℝ) {q P : ι → ℝ} (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1)
    (hP1 : ∑ i, P i = 1) : kl q P - ℓ * chi2 q P = Fk ℓ q P := by
  have e1 : ∀ i, q i * k ℓ (P i / q i) =
      P i * log (P i / q i) - ℓ * ((P i - q i) ^ 2 / q i + P i - q i) := by
    intro i
    have := (hq i).ne'
    unfold k
    field_simp
    ring
  unfold Fk kl chi2
  rw [sum_congr rfl fun i _ => e1 i, sum_sub_distrib, ← mul_sum, sum_sub_distrib,
    sum_add_distrib, hP1, hq1]
  ring

private theorem continuous_Fk (ℓ : ℝ) (q : ι → ℝ) : Continuous (Fk ℓ q) := by
  unfold Fk
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_k ℓ).comp ((continuous_apply i).div_const _))

private theorem two_point [DecidableEq ι] (f : ι → ℝ → ℝ) (P : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (d : ℝ) :
    ∑ l, f l (P l + d * ((if l = i then 1 else 0) - (if l = j then 1 else 0))) =
      ∑ l, f l (P l) + (f i (P i + d) - f i (P i)) + (f j (P j - d) - f j (P j)) := by
  have h : ∑ l, (f l (P l + d * ((if l = i then 1 else 0) - (if l = j then 1 else 0)))
      - f l (P l)) = (f i (P i + d) - f i (P i)) + (f j (P j - d) - f j (P j)) := by
    rw [sum_eq_add i j hij]
    · simp [hij, hij.symm, sub_eq_add_neg]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp
  rw [sum_sub_distrib] at h
  linarith

private theorem mem_perturb [DecidableEq ι] {P : ι → ℝ} (hP : P ∈ simplex ι) {i j : ι}
    (hij : i ≠ j) {d : ℝ} (hi : -d ≤ P i) (hj : d ≤ P j) :
    (fun l => P l + d * ((if l = i then 1 else 0) - (if l = j then 1 else 0)))
      ∈ simplex ι := by
  constructor
  · intro l
    by_cases h1 : l = i
    · subst h1; simp [hij]; linarith
    by_cases h2 : l = j
    · subst h2; simp [h1]; linarith
    simp [h1, h2, hP.1 l]
  · have := two_point (fun _ x => x) P hij d
    rw [this, hP.2]
    ring

set_option maxHeartbeats 800000 in
-- the case analysis is long
/-- The core: `Fk ≤ 0` on the simplex, and a zero other than the prior has the exclusion form. -/
private theorem core [DecidableEq ι] [Nontrivial ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hq1 : ∑ i, q i = 1) {m : ℝ} (hm : ∀ i, m ≤ q i) (hm0 : 0 < m) :
    ∀ P ∈ simplex ι, Fk (L m) q P ≤ 0 ∧
      (Fk (L m) q P = 0 → P = q ∨ ∃ i, q i = m ∧ P = excl q i) := by
  -- `m ≤ 1/2` because there are two states
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  have two_le : ∀ i j : ι, i ≠ j → q i + q j ≤ 1 := by
    intro i j hij
    rw [← hq1, ← sum_pair (f := q) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => (hq l).le
  have hmh : m ≤ 1 / 2 := by linarith [two_le a b hab, hm a, hm b]
  have hm1 : m < 1 := by linarith
  set ℓ := L m with hℓdef
  have hℓh : 1 / 2 < ℓ := half_lt_L hm0 hmh
  have hℓ : 0 < ℓ := by linarith
  set c := 1 / (2 * ℓ) with hcdef
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [hcdef, div_lt_one (by positivity)]; linarith
  have hqP : q ∈ simplex ι := ⟨fun i => (hq i).le, hq1⟩
  have Fq : Fk ℓ q q = 0 := by
    unfold Fk
    exact sum_eq_zero fun i _ => by rw [div_self (hq i).ne', k_one, mul_zero]
  -- it suffices to treat maximisers
  suffices H : ∀ P ∈ simplex ι, IsMaxOn (Fk ℓ q) (simplex ι) P →
      Fk ℓ q P ≤ 0 ∧ (Fk ℓ q P = 0 → P = q ∨ ∃ i, q i = m ∧ P = excl q i) by
    obtain ⟨M, hM, hmax⟩ := (isCompact_simplex).exists_isMaxOn ⟨q, hqP⟩
      (continuous_Fk ℓ q).continuousOn
    intro P hP
    have hPM : Fk ℓ q P ≤ Fk ℓ q M := hmax hP
    refine ⟨hPM.trans (H M hM hmax).1, fun h0 => ?_⟩
    have hPmax : IsMaxOn (Fk ℓ q) (simplex ι) P := by
      intro Q hQ
      have hQM : Fk ℓ q Q ≤ Fk ℓ q M := hmax hQ
      have := (H M hM hmax).1
      show Fk ℓ q Q ≤ Fk ℓ q P
      linarith
    exact (H P hP hPmax).2 h0
  intro P hP hmax
  set x : ι → ℝ := fun i => P i / q i with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => div_nonneg (hP.1 i) (hq i).le
  have Px : ∀ i, P i = q i * x i := fun i => by
    have := (hq i).ne'
    simp only [hx]; field_simp
  have Fx : Fk ℓ q P = ∑ i, q i * k ℓ (x i) := rfl
  have pert : ∀ i j : ι, i ≠ j → ∀ d : ℝ, -d ≤ P i → d ≤ P j →
      q i * k ℓ ((P i + d) / q i) + q j * k ℓ ((P j - d) / q j)
        ≤ q i * k ℓ (x i) + q j * k ℓ (x j) := by
    intro i j hij d hi hj
    have h := isMaxOn_iff.mp hmax _ (mem_perturb hP hij hi hj)
    have e := two_point (fun l y => q l * k ℓ (y / q l)) P hij d
    unfold Fk at h
    rw [e] at h
    simp only [hx]
    linarith
  have shift : ∀ i (d : ℝ), (P i + d) / q i = x i + d / q i := fun i d => by
    simp only [hx]; ring
  have shift' : ∀ i (d : ℝ), (P i - d) / q i = x i - d / q i := fun i d => by
    simp only [hx]; ring
  -- second order: at most one positive coordinate below `c`
  have one_small : ∀ i j : ι, i ≠ j → 0 < x i → x i < c → 0 < x j → x j < c → False := by
    intro i j hij hi0 hic hj0 hjc
    have pos : ∀ l, 0 < x l → x l < c → 0 < q l * min (x l) (c - x l) := fun l h1 h2 =>
      mul_pos (hq l) (lt_min h1 (by linarith))
    set d := min (q i * min (x i) (c - x i)) (q j * min (x j) (c - x j)) with hd
    have d0 : 0 < d := lt_min (pos i hi0 hic) (pos j hj0 hjc)
    have small : ∀ l, d ≤ q l * min (x l) (c - x l) → d / q l ≤ x l ∧ x l + d / q l ≤ c := by
      intro l hl
      have h : d / q l ≤ min (x l) (c - x l) := by
        rw [div_le_iff₀ (hq l), mul_comm]; exact hl
      have h1 := h.trans (min_le_left _ _)
      have h2 := h.trans (min_le_right _ _)
      exact ⟨h1, by linarith⟩
    have si := small i (min_le_left _ _)
    have sj := small j (min_le_right _ _)
    have mid : ∀ l, 0 < d / q l → d / q l ≤ x l → x l + d / q l ≤ c →
        k ℓ (x l) < (k ℓ (x l - d / q l) + k ℓ (x l + d / q l)) / 2 := by
      intro l e0 e1 e2
      have hA : x l - d / q l ∈ Icc (0:ℝ) c := ⟨by linarith, by linarith⟩
      have hB : x l + d / q l ∈ Icc (0:ℝ) c := ⟨by linarith [x0 l], e2⟩
      have hne : x l - d / q l ≠ x l + d / q l := by intro h; linarith
      have half : (0:ℝ) < 1 / 2 := by norm_num
      have h := (strictConvexOn_k hℓ).2 hA hB hne half half (add_halves 1)
      simp only [smul_eq_mul] at h
      have em : (1:ℝ)/2 * (x l - d / q l) + 1/2 * (x l + d / q l) = x l := by ring
      rw [em] at h
      linarith
    have mi := mul_lt_mul_of_pos_left (mid i (div_pos d0 (hq i)) si.1 si.2) (hq i)
    have mj := mul_lt_mul_of_pos_left (mid j (div_pos d0 (hq j)) sj.1 sj.2) (hq j)
    have Pi : d ≤ P i := by
      have := (div_le_iff₀ (hq i)).mp si.1
      rw [Px i, mul_comm]; exact this
    have Pj : d ≤ P j := by
      have := (div_le_iff₀ (hq j)).mp sj.1
      rw [Px j, mul_comm]; exact this
    have p1 := pert i j hij d (by linarith [hP.1 i]) Pj
    have p2 := pert i j hij (-d) (by linarith) (by linarith [hP.1 j])
    rw [shift, shift'] at p1
    rw [shift, shift'] at p2
    have en : ∀ l, x l + -d / q l = x l - d / q l := fun l => by ring
    have ep : ∀ l, x l - -d / q l = x l + d / q l := fun l => by ring
    rw [en, ep] at p2
    linarith
  -- first order: `log t - 2 ℓ t` is constant on the support
  have first : ∀ i j : ι, i ≠ j → 0 < x i → 0 < x j →
      log (x i) - 2 * ℓ * x i = log (x j) - 2 * ℓ * x j := by
    intro i j hij hi0 hj0
    let g : ℝ → ℝ := fun d => q i * k ℓ (x i + d / q i) + q j * k ℓ (x j - d / q j)
    have Pi : 0 < P i := by rw [Px i]; exact mul_pos (hq i) hi0
    have Pj : 0 < P j := by rw [Px j]; exact mul_pos (hq j) hj0
    have loc : IsLocalMax g 0 := by
      have nb : Ioo (-(P i)) (P j) ∈ nhds (0:ℝ) := Ioo_mem_nhds (by linarith) Pj
      filter_upwards [nb] with d hd
      have h := pert i j hij d (by linarith [hd.1]) hd.2.le
      rw [shift, shift'] at h
      simpa [g, -one_div] using h
    have di : HasDerivAt (fun d : ℝ => x i + d / q i) (1 / q i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).div_const (q i)).const_add (x i)
    have dj : HasDerivAt (fun d : ℝ => x j - d / q j) (-(1 / q j)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).div_const (q j)).const_sub (x j)
    have ei : x i + 0 / q i = x i := by simp
    have ej : x j - 0 / q j = x j := by simp
    have ki : HasDerivAt (k ℓ) (log (x i) + 1 - ℓ * (2 * x i - 1)) (x i + 0 / q i) := by
      rw [ei]; exact hasDerivAt_k ℓ hi0.ne'
    have kj : HasDerivAt (k ℓ) (log (x j) + 1 - ℓ * (2 * x j - 1)) (x j - 0 / q j) := by
      rw [ej]; exact hasDerivAt_k ℓ hj0.ne'
    have ci : HasDerivAt (fun d : ℝ => k ℓ (x i + d / q i))
        ((log (x i) + 1 - ℓ * (2 * x i - 1)) * (1 / q i)) 0 :=
      HasDerivAt.comp (h₂ := k ℓ) (0:ℝ) ki di
    have cj : HasDerivAt (fun d : ℝ => k ℓ (x j - d / q j))
        ((log (x j) + 1 - ℓ * (2 * x j - 1)) * -(1 / q j)) 0 :=
      HasDerivAt.comp (h₂ := k ℓ) (0:ℝ) kj dj
    have dg : HasDerivAt g
        (q i * ((log (x i) + 1 - ℓ * (2 * x i - 1)) * (1 / q i)) +
          q j * ((log (x j) + 1 - ℓ * (2 * x j - 1)) * -(1 / q j))) 0 :=
      (ci.const_mul (q i)).add (cj.const_mul (q j))
    have z := loc.hasDerivAt_eq_zero dg
    have := (hq i).ne'
    have := (hq j).ne'
    have z' : (log (x i) + 1 - ℓ * (2 * x i - 1)) - (log (x j) + 1 - ℓ * (2 * x j - 1)) = 0 := by
      rw [← z]; field_simp; ring
    linarith
  -- all coordinates at least `c` on the support coincide
  have big_eq : ∀ i j : ι, c ≤ x i → c ≤ x j → x i = x j := by
    intro i j hi hj
    rcases eq_or_ne i j with h | h
    · rw [h]
    exact (strictAntiOn_h hℓ).injOn (show x i ∈ Ici (1 / (2 * ℓ)) from hi)
      (show x j ∈ Ici (1 / (2 * ℓ)) from hj)
      (first i j h (hc0.trans_le hi) (hc0.trans_le hj))
  have sum_qx : ∑ i, q i * x i = 1 := by
    rw [← hP.2]; exact sum_congr rfl fun i _ => (Px i).symm
  by_cases hfull : ∀ i, 0 < x i
  · -- full support
    by_cases hsmall : ∃ j, x j < c
    swap
    · -- no small coordinate: `P = q`
      have hbig : ∀ i, c ≤ x i := fun i => not_lt.mp fun h => hsmall ⟨i, h⟩
      have all : ∀ i, x i = x a := fun i => big_eq i a (hbig i) (hbig a)
      have : x a = 1 := by
        rw [← sum_qx]
        simp only [all, ← sum_mul, hq1, one_mul]
      have hPq : P = q := by
        funext i; rw [Px i, all i, this, mul_one]
      exact ⟨by rw [hPq, Fq], fun _ => Or.inl hPq⟩
    · obtain ⟨j, hj⟩ := hsmall
      have big : ∀ i, i ≠ j → c ≤ x i := by
        intro i hi
        exact not_lt.mp fun h => one_small i j hi (hfull i) h (hfull j) hj
      obtain ⟨i0, hi0⟩ := exists_ne j
      set t := x i0 with ht
      have all : ∀ i, i ≠ j → x i = t := fun i hi => big_eq i i0 (big i hi) (big i0 hi0)
      obtain ⟨w, hw⟩ : ∃ w, w = q j := ⟨_, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, s = x j := ⟨_, rfl⟩
      rw [← hs] at hj
      have w0 : 0 < w := hw ▸ hq j
      have w1 : w < 1 := by
        have := two_le j i0 hi0.symm
        linarith [hq i0]
      have h1w : 0 < 1 - w := sub_pos.mpr w1
      have rest : ∑ i ∈ Finset.univ.erase j, q i = 1 - w := by
        rw [sum_erase_eq_sub (mem_univ j), hq1, hw]
      have split : ∀ f : ℝ → ℝ, ∑ i, q i * f (x i) = w * f s + (1 - w) * f t := by
        intro f
        rw [← add_sum_erase Finset.univ (fun i => q i * f (x i)) (mem_univ j), ← rest, sum_mul,
          hw, hs]
        congr 1
        exact sum_congr rfl fun i hi => by rw [all i (ne_of_mem_erase hi)]
      have mass : w * s + (1 - w) * t = 1 := by
        exact (split id).symm.trans sum_qx
      have s0 : 0 < s := hs ▸ hfull j
      have s1 : s < 1 := hj.trans hc1
      have t0 : 0 < t := hfull i0
      set p := w * s with hp
      have p0 : 0 < p := mul_pos w0 s0
      have pw : p < w := by
        have := mul_lt_mul_of_pos_left s1 w0
        linarith
      have p1 : p < 1 := pw.trans w1
      have et : t = (1 - p) / (1 - w) := by
        rw [eq_div_iff h1w.ne']; linarith
      have two := kl₂_lt_L_min_mul_chi₂ w0 w1 p0 p1 pw.ne
      have mm : m ≤ min w (1 - w) := by
        rw [hw]
        refine le_min (hm j) ?_
        have := two_le j i0 hi0.symm
        linarith [hm i0]
      have mono : L (min w (1 - w)) ≤ ℓ := by
        have h1 : min w (1 - w) < 1 := lt_of_le_of_lt (min_le_left _ _) w1
        exact L_antitone ⟨hm0, hm1⟩ ⟨lt_min w0 h1w, h1⟩ mm
      have chin : 0 ≤ chi₂ w p := by
        unfold chi₂
        exact add_nonneg (div_nonneg (sq_nonneg _) w0.le) (div_nonneg (sq_nonneg _) h1w.le)
      have val : Fk ℓ q P = kl₂ w p - ℓ * chi₂ w p := by
        have es : p / w = s := by rw [hp]; field_simp
        have et' : (1 - p) / (1 - w) = t := et.symm
        have e1p : 1 - p = (1 - w) * t := by rw [et]; field_simp
        have epw : p - w = w * (s - 1) := by rw [hp]; ring
        have epw' : p - w = (1 - w) * (1 - t) := by linarith
        have c1 : (p - w) ^ 2 / w = w * (s - 1) ^ 2 := by
          rw [epw]; field_simp
        have c2 : (p - w) ^ 2 / (1 - w) = (1 - w) * (1 - t) ^ 2 := by
          rw [epw']; field_simp
        rw [Fx, split (k ℓ)]
        unfold kl₂ chi₂ k
        rw [es, et', c1, c2, e1p, hp]
        linear_combination (-ℓ) * mass
      have neg : Fk ℓ q P < 0 := by
        have h1 := mul_le_mul_of_nonneg_right mono chin
        rw [val]; linarith
      exact ⟨neg.le, fun h => absurd h neg.ne⟩
  · -- partial support
    obtain ⟨n0, hn0⟩ := not_forall.mp hfull
    have xn0 : x n0 = 0 := le_antisymm (not_lt.mp hn0) (x0 n0)
    set N := Finset.univ.filter (fun i => x i = 0) with hN
    set S := Finset.univ.filter (fun i => ¬ x i = 0) with hS
    have split : q n0 + ∑ i ∈ S, q i ≤ 1 := by
      have h1 : q n0 ≤ ∑ i ∈ N, q i :=
        single_le_sum (fun i _ => (hq i).le) (by simp [hN, xn0])
      have h2 := sum_filter_add_sum_filter_not Finset.univ (fun i => x i = 0) q
      rw [hq1, ← hN, ← hS] at h2
      linarith
    have sumS : ∑ i ∈ S, q i * x i = 1 := by
      rw [← sum_qx, hS]
      exact sum_filter_of_ne fun i _ h e => h (by rw [e, mul_zero])
    have posS : ∀ i ∈ S, 0 < x i := fun i hi =>
      lt_of_le_of_ne (x0 i) (Ne.symm (mem_filter.mp hi).2)
    have memS : ∀ i, 0 < x i → i ∈ S := fun i hi => by simp [hS, hi.ne']
    have no_small : ∀ i ∈ S, c ≤ x i := by
      intro j hjS
      by_contra hcon
      have hj : x j < c := not_le.mp hcon
      have s0 := posS j hjS
      set w := q j with hw
      set s := x j with hs
      have s1 : s < 1 := hj.trans hc1
      set A := S.erase j with hA
      have mass : w * s + ∑ i ∈ A, q i * x i = 1 := by
        rw [← sumS, hA, hw, hs]
        exact add_sum_erase S (fun i => q i * x i) hjS
      have w1 : w ≤ 1 := by
        rw [hw, ← hq1]
        exact single_le_sum (fun i _ => (hq i).le) (mem_univ j)
      have ws : w * s < 1 := by
        have := mul_lt_mul_of_pos_left s1 (hq j)
        rw [← hw] at this
        linarith
      have Ane : A.Nonempty := by
        rcases A.eq_empty_or_nonempty with h | h
        · rw [h, sum_empty] at mass; linarith
        · exact h
      obtain ⟨i0, hi0⟩ := Ane
      set t := x i0 with ht
      have all : ∀ i ∈ A, x i = t := by
        intro i hi
        have big : ∀ l ∈ A, c ≤ x l := by
          intro l hl
          have hlj := ne_of_mem_erase hl
          exact not_lt.mp fun h => one_small l j hlj (posS l (mem_of_mem_erase hl)) h s0 hj
        exact big_eq i i0 (big i hi) (big i0 hi0)
      set r := ∑ i ∈ A, q i with hr
      have r0 : 0 < r := sum_pos (fun i _ => hq i) ⟨i0, hi0⟩
      have mass' : w * s + r * t = 1 := by
        rw [← mass, hr, sum_mul]
        congr 1
        exact sum_congr rfl fun i hi => by rw [all i hi]
      have rle : r ≤ 1 - w - m := by
        have h1 : w + r = ∑ i ∈ S, q i := by
          rw [hw, hr, hA]; exact add_sum_erase S q hjS
        linarith [hm n0]
      have tbig : 1 / (1 - m) < t := by
        have h1m : 0 < 1 - m := sub_pos.mpr hm1
        rw [div_lt_iff₀ h1m]
        have key : (1 - w - m) < (1 - w * s) * (1 - m) := by
          have hpos : 0 < w * (1 - s + s * m) :=
            mul_pos (hq j) (by nlinarith [mul_pos s0 hm0])
          nlinarith
        have t0 : 0 < t := posS i0 (mem_of_mem_erase hi0)
        have h2 : 1 - w * s ≤ (1 - w - m) * t := by
          have := mul_le_mul_of_nonneg_right rle t0.le
          linarith
        have h3 : (1 - w - m) < (1 - w - m) * t * (1 - m) :=
          lt_of_lt_of_le key (mul_le_mul_of_nonneg_right h2 h1m.le)
        have h4 : 0 < 1 - w - m := lt_of_lt_of_le r0 rle
        by_contra hcon2
        have := mul_le_mul_of_nonneg_left (not_lt.mp hcon2) h4.le
        nlinarith
      -- then `t > 1` and `x i0 = t ≥ c`, while `s < c`: the first order condition gives a
      -- contradiction only through the sign window below
      have hFP : Fk ℓ q P < 0 := by
        rw [Fx]
        have hle : ∀ i ∈ Finset.univ, q i * k ℓ (x i) ≤ 0 := by
          intro i _
          refine mul_nonpos_of_nonneg_of_nonpos (hq i).le (k_nonpos hm0 hm1 (x0 i) ?_)
          rcases eq_or_ne (x i) 0 with h | h
          · exact Or.inl (by rw [h]; norm_num)
          rcases eq_or_ne i j with h' | h'
          · exact Or.inl (by rw [h', ← hs]; exact s1.le)
          · have hiA : i ∈ A := mem_erase.mpr ⟨h', by simp [hS, h]⟩
            exact Or.inr (by rw [all i hiA]; exact tbig.le)
        have : q j * k ℓ (x j) < 0 :=
          mul_neg_of_pos_of_neg (hq j) (k_neg hm0 hm1 s0 (Or.inl s1))
        calc ∑ i, q i * k ℓ (x i) < ∑ _i : ι, (0:ℝ) :=
              sum_lt_sum hle ⟨j, mem_univ j, this⟩
          _ = 0 := by simp
      -- but a maximiser is at least as large as at the prior
      have := isMaxOn_iff.mp hmax q hqP
      rw [Fq] at this
      linarith
    -- every positive coordinate equals `t = 1 / q(S) ≥ 1/(1-m)`
    have Sne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty] at sumS; norm_num at sumS
      · exact h
    obtain ⟨i0, hi0⟩ := Sne
    set t := x i0 with ht
    have all : ∀ i ∈ S, x i = t := fun i hi => big_eq i i0 (no_small i hi) (no_small i0 hi0)
    have t0 : 0 < t := posS i0 hi0
    have mass : (∑ i ∈ S, q i) * t = 1 := by
      rw [← sumS, sum_mul]
      exact sum_congr rfl fun i hi => by rw [all i hi]
    have Sle : ∑ i ∈ S, q i ≤ 1 - m := by linarith [hm n0]
    have h1m : 0 < 1 - m := sub_pos.mpr hm1
    have tge : 1 / (1 - m) ≤ t := by
      rw [div_le_iff₀ h1m]
      have := mul_le_mul_of_nonneg_right Sle t0.le
      linarith
    have vals : ∀ i, x i = 0 ∨ x i = t := fun i => by
      rcases eq_or_ne (x i) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (all i (by simp [hS, h]))
    have hle : ∀ i ∈ Finset.univ, q i * k ℓ (x i) ≤ 0 := by
      intro i _
      refine mul_nonpos_of_nonneg_of_nonpos (hq i).le (k_nonpos hm0 hm1 (x0 i) ?_)
      rcases vals i with h | h
      · exact Or.inl (by rw [h]; norm_num)
      · exact Or.inr (by rw [h]; exact tge)
    have nonpos : Fk ℓ q P ≤ 0 := by rw [Fx]; exact sum_nonpos hle
    refine ⟨nonpos, fun h0 => Or.inr ?_⟩
    have zero : q i0 * k ℓ (x i0) = 0 := by
      rw [Fx] at h0
      exact (sum_eq_zero_iff_of_nonpos hle).mp h0 i0 (mem_univ _)
    have kt : k ℓ t = 0 := by
      rcases mul_eq_zero.mp zero with h | h
      · exact absurd h (hq i0).ne'
      · exact h
    have t1 : 1 < t := lt_of_lt_of_le (by rw [lt_div_iff₀ h1m]; linarith) tge
    have teq : t = 1 / (1 - m) := by
      rcases tge.lt_or_eq with h | h
      · exact absurd kt (k_neg hm0 hm1 t0 (Or.inr h)).ne
      · exact h.symm
    have Seq : ∑ i ∈ S, q i = 1 - m := by
      rw [teq, mul_one_div, div_eq_one_iff_eq h1m.ne'] at mass
      exact mass
    have qn0 : q n0 = m := le_antisymm (by linarith) (hm n0)
    have only : ∀ i, x i = 0 → i = n0 := by
      intro i hi
      by_contra hne
      have h2 := sum_filter_add_sum_filter_not Finset.univ (fun i => x i = 0) q
      rw [hq1, ← hN, ← hS] at h2
      have h3 : q n0 + q i ≤ ∑ l ∈ N, q l := by
        rw [← sum_pair (f := q) (Ne.symm hne)]
        refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => (hq l).le
        rw [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · simp [hN, xn0]
        · simp [hN, hi]
      linarith [hq i]
    refine ⟨n0, qn0, funext fun i => ?_⟩
    unfold excl
    split_ifs with h
    · rw [Px i, h, xn0, mul_zero]
    · have : x i = t := (vals i).resolve_left fun e => h (only i e)
      rw [Px i, this, teq, qn0, mul_one_div]

variable [Nontrivial ι] {q : ι → ℝ}

omit [Nontrivial ι] in
private theorem qmin_le [Nonempty ι] (i : ι) : qmin q ≤ q i := inf'_le _ (mem_univ i)

omit [Nontrivial ι] in
private theorem qmin_pos [Nonempty ι] (hq : ∀ i, 0 < q i) : 0 < qmin q :=
  (lt_inf'_iff _).mpr fun i _ => hq i

/-- **Theorem `lv:thm:K`**: `KL(P‖q) ≤ L(q_min) χ²(P‖q)` on the whole simplex. -/
theorem kl_le_L_qmin_mul_chi2 (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) {P : ι → ℝ}
    (hP : P ∈ simplex ι) : kl q P ≤ L (qmin q) * chi2 q P := by
  classical
  have h := (core hq hq1 (fun i => qmin_le (q := q) i) (qmin_pos hq) P hP).1
  rw [← gap_eq_Fk _ hq hq1 hP.2] at h
  linarith

private theorem excl_values [DecidableEq ι] (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) (i : ι) :
    excl q i ∈ simplex ι ∧ kl q (excl q i) = -log (1 - q i) ∧
      chi2 q (excl q i) = q i / (1 - q i) := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 : q i + q j ≤ 1 := by
    rw [← hq1, ← sum_pair (f := q) hj.symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => (hq l).le
  have h1q : 0 < 1 - q i := by linarith [hq j]
  have rest : ∑ l ∈ Finset.univ.erase i, q l = 1 - q i := by
    rw [sum_erase_eq_sub (mem_univ i), hq1]
  have on : ∀ l ∈ Finset.univ.erase i, excl q i l = q l / (1 - q i) := fun l hl => by
    simp [excl, ne_of_mem_erase hl]
  have at_i : excl q i i = 0 := by simp [excl]
  have sum1 : ∑ l, excl q i l = 1 := by
    rw [← add_sum_erase Finset.univ (excl q i) (mem_univ i), at_i, zero_add, sum_congr rfl on,
      ← sum_div, rest, div_self h1q.ne']
  refine ⟨⟨fun l => ?_, sum1⟩, ?_, ?_⟩
  · unfold excl
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hq l).le h1q.le
  · unfold kl
    rw [← add_sum_erase Finset.univ (fun l => excl q i l * log (excl q i l / q l)) (mem_univ i), at_i,
      zero_mul, zero_add]
    have : ∀ l ∈ Finset.univ.erase i, excl q i l * log (excl q i l / q l) =
        q l * (-log (1 - q i) / (1 - q i)) := by
      intro l hl
      have e : q l / (1 - q i) / q l = (1 - q i)⁻¹ := by
        have := (hq l).ne'
        field_simp
      rw [on l hl, e, log_inv]
      ring
    rw [sum_congr rfl this, ← sum_mul, rest]
    field_simp
  · unfold chi2
    rw [← add_sum_erase Finset.univ (fun l => (excl q i l - q l) ^ 2 / q l) (mem_univ i), at_i]
    have : ∀ l ∈ Finset.univ.erase i, (excl q i l - q l) ^ 2 / q l =
        q l * (q i / (1 - q i)) ^ 2 := by
      intro l hl
      have := (hq l).ne'
      have := h1q.ne'
      rw [on l hl]
      field_simp
      ring
    rw [sum_congr rfl this, ← sum_mul, rest]
    have := (hq i).ne'
    have := h1q.ne'
    field_simp
    ring

/-- The exclusion posteriors attain `L(q_i)`, with positive chi-square. -/
theorem kl_excl_eq [DecidableEq ι] (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) (i : ι) :
    excl q i ∈ simplex ι ∧ 0 < chi2 q (excl q i) ∧
      kl q (excl q i) = L (q i) * chi2 q (excl q i) := by
  obtain ⟨h1, h2, h3⟩ := excl_values hq hq1 i
  obtain ⟨j, hj⟩ := exists_ne i
  have h4 : q i + q j ≤ 1 := by
    rw [← hq1, ← sum_pair (f := q) hj.symm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => (hq l).le
  have h1q : 0 < 1 - q i := by linarith [hq j]
  refine ⟨h1, by rw [h3]; exact div_pos (hq i) h1q, ?_⟩
  rw [h2, h3]
  unfold L
  have := (hq i).ne'
  have := h1q.ne'
  field_simp

/-- **Equality case of `lv:thm:K`.** -/
theorem kl_eq_iff [DecidableEq ι] (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) {P : ι → ℝ}
    (hP : P ∈ simplex ι) :
    kl q P = L (qmin q) * chi2 q P ↔ P = q ∨ ∃ i, q i = qmin q ∧ P = excl q i := by
  constructor
  · intro h
    refine (core hq hq1 (fun i => qmin_le (q := q) i) (qmin_pos hq) P hP).2 ?_
    rw [← gap_eq_Fk _ hq hq1 hP.2, h, sub_self]
  · rintro (h | ⟨i, hi, h⟩)
    · have k0 : kl q P = 0 := by
        rw [h]; unfold kl
        exact sum_eq_zero fun i _ => by rw [div_self (hq i).ne', log_one, mul_zero]
      have c0 : chi2 q P = 0 := by
        rw [h]; unfold chi2
        exact sum_eq_zero fun i _ => by simp
      rw [k0, c0, mul_zero]
    · rw [h, ← hi]
      exact (kl_excl_eq hq hq1 i).2.2

/-- **Sharpness**: `L(q_min)` is the least constant valid on the whole simplex. -/
theorem isLeast_L_qmin (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) :
    IsLeast {K : ℝ | ∀ P ∈ simplex ι, kl q P ≤ K * chi2 q P} (L (qmin q)) := by
  classical
  refine ⟨fun P hP => kl_le_L_qmin_mul_chi2 hq hq1 hP, fun K hK => ?_⟩
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (s := (Finset.univ : Finset ι)) univ_nonempty q
  have hi' : qmin q = q i := hi
  obtain ⟨h1, h2, h3⟩ := kl_excl_eq hq hq1 i
  have := hK _ h1
  rw [h3, ← hi'] at this
  exact le_of_mul_le_mul_right this h2

end FamaV400.SimplexPinsker
