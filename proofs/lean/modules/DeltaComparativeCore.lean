/-
  DeltaComparativeCore.lean
  Core algebra and calculus behind the signed comparative statics in the auction
  interval, as treated in the monograph.
  Standalone: imports Mathlib only.
-/
import Mathlib

namespace DeltaCS

open Real Set Filter
open scoped Topology

/-! ## The root function -/

/-- `g_n(r) = ((n+1)r - 1) / (r^{3/2} (1 + (n-1) r))`, with `r^{3/2} = r √r`. -/
noncomputable def g (n : ℕ) (r : ℝ) : ℝ :=
  (((n : ℝ) + 1) * r - 1) / (r * √r * (1 + ((n : ℝ) - 1) * r))

/-- `Q_n(r) = -3(n²-1) r² + (4n-6) r + 3`. -/
def Q (n : ℕ) (r : ℝ) : ℝ :=
  -3 * ((n : ℝ) ^ 2 - 1) * r ^ 2 + (4 * (n : ℝ) - 6) * r + 3

/-- Upper bound for the equilibrium root: `1` (n=1), `11/20` (n=2), `1/n` (n≥3). -/
noncomputable def R (n : ℕ) : ℝ :=
  if n = 1 then 1 else if n = 2 then 11 / 20 else 1 / (n : ℝ)

lemma R_le_one {n : ℕ} (hn : 1 ≤ n) : R n ≤ 1 := by
  unfold R
  split_ifs
  · exact le_refl _
  · norm_num
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by linarith)]; exact this

lemma lower_lt_R {n : ℕ} (hn : 1 ≤ n) : 1 / ((n : ℝ) + 1) < R n := by
  unfold R
  split_ifs with h1 h2
  · subst h1; norm_num
  · subst h2; norm_num
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    exact one_div_lt_one_div_of_lt this (by linarith)

lemma base_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < 1 + ((n : ℝ) - 1) * r := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma den_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < r * √r * (1 + ((n : ℝ) - 1) * r) :=
  mul_pos (mul_pos hr (Real.sqrt_pos.mpr hr)) (base_pos hn hr)

/-- `Q_n > 0` on `[1/(n+1), R_n]`: the equilibrium range lies on the increasing branch. -/
lemma Q_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hl : 1 / ((n : ℝ) + 1) ≤ r) (hu : r ≤ R n) :
    0 < Q n r := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
  unfold R at hu
  unfold Q
  split_ifs at hu with h1 h2
  · subst h1; push_cast; nlinarith
  · subst h2; push_cast at hl ⊢
    have hl' : (1 : ℝ) / 3 ≤ r := by norm_num at hl; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu)]
  · have h3 : 3 ≤ n := by omega
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hnr : (n : ℝ) * r ≤ 1 := by
      have := (le_div_iff₀ (by linarith : (0:ℝ) < n)).mp hu
      linarith
    have hnr2 : 1 ≤ ((n : ℝ) + 1) * r := by
      have := (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ) + 1)).mp hl
      linarith
    have hr3 : r ≤ 1 / 3 := by nlinarith
    have hsq : ((n : ℝ) * r) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hnr
    nlinarith [sq_nonneg r]

/-- Derivative of the root function: `g_n' = Q_n / (2 r^{5/2} (1+(n-1)r)²)`. -/
lemma hasDerivAt_g {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (g n) (Q n r / (2 * (r ^ 2 * √r) * (1 + ((n : ℝ) - 1) * r) ^ 2)) r := by
  have hs : 0 < √r := Real.sqrt_pos.mpr hr
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
  have hb := base_pos hn hr
  have hA : HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x - 1) ((n : ℝ) + 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((n : ℝ) + 1)).sub_const 1
  have hC : HasDerivAt (fun x : ℝ => 1 + ((n : ℝ) - 1) * x) ((n : ℝ) - 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((n : ℝ) - 1)).const_add 1
  have hB := ((hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne')).mul hC
  have h := hA.div hB (den_pos hn hr).ne'
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id_eq]
  unfold Q
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ r = t ^ 2 := ⟨√r, hs, hsq.symm⟩
  rw [Real.sqrt_sq ht.le] at *
  field_simp
  ring

lemma continuousAt_g {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : ContinuousAt (g n) r :=
  (hasDerivAt_g hn hr).continuousAt

lemma strictMonoOn_g {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (g n) (Icc (1 / ((n : ℝ) + 1)) (R n)) := by
  have hpos : ∀ x ∈ Icc (1 / ((n : ℝ) + 1)) (R n), 0 < x := fun x hx =>
    lt_of_lt_of_le (by positivity) hx.1
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (continuousAt_g hn (hpos x hx)).continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have h0 := hpos x hx'
    rw [(hasDerivAt_g hn h0).deriv]
    have := Q_pos hn hx'.1 hx'.2
    have := base_pos hn h0
    have := Real.sqrt_pos.mpr h0
    positivity

lemma g_lower {n : ℕ} : g n (1 / ((n : ℝ) + 1)) = 0 := by
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  unfold g
  rw [mul_one_div_cancel this, sub_self, zero_div]

/-- Beyond `R_n` (and up to `1`) the root function is at least `1`. -/
lemma one_le_g {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hl : R n ≤ r) (hu : r ≤ 1) : 1 ≤ g n r := by
  have hr : 0 < r := lt_of_lt_of_le (lt_trans (by positivity) (lower_lt_R hn)) hl
  unfold g
  rw [le_div_iff₀ (den_pos hn hr), one_mul]
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ r = t ^ 2 :=
    ⟨√r, Real.sqrt_pos.mpr hr, (Real.sq_sqrt hr.le).symm⟩
  rw [Real.sqrt_sq ht.le]
  have ht1 : t ≤ 1 := by nlinarith
  -- `B - A = (1 - t) * N(t)`, and `N(t) ≤ 0` in this range
  have key : t ^ 2 * t * (1 + ((n : ℝ) - 1) * t ^ 2) - (((n : ℝ) + 1) * t ^ 2 - 1)
      = (1 - t) * (1 + t - (n : ℝ) * t ^ 2 - ((n : ℝ) - 1) * (t ^ 3 + t ^ 4)) := by ring
  have hN : 1 + t - (n : ℝ) * t ^ 2 - ((n : ℝ) - 1) * (t ^ 3 + t ^ 4) ≤ 0 ∨ t = 1 := by
    unfold R at hl
    split_ifs at hl with h1 h2
    · right; nlinarith
    · left; subst h2; push_cast
      have h74 : (74 : ℝ) / 100 ≤ t := by nlinarith
      have h2' : (11 : ℝ) / 20 ≤ t ^ 2 := hl
      have h3' : (74 / 100) * (11 / 20) ≤ t ^ 3 := by
        have := mul_le_mul h74 h2' (by norm_num) ht.le
        nlinarith
      have h4' : (11 / 20) * (11 / 20) ≤ t ^ 4 := by
        have := mul_le_mul h2' h2' (by norm_num) (sq_nonneg t)
        nlinarith
      nlinarith
    · left
      have h3 : 3 ≤ n := by omega
      have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
      have hnr : 1 ≤ (n : ℝ) * t ^ 2 := by
        have := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mp hl
        linarith
      have htn : 1 ≤ ((n : ℝ) - 1) * t := by
        by_contra hc
        push Not at hc
        have h0 : 0 ≤ ((n : ℝ) - 1) * t := mul_nonneg (by linarith) ht.le
        have : (((n : ℝ) - 1) * t) ^ 2 < 1 := pow_lt_one₀ h0 hc two_ne_zero
        have h4 : (n : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg t)]
      have : t ≤ ((n : ℝ) - 1) * (t ^ 3 + t ^ 4) := by
        have h5 : 1 ≤ ((n : ℝ) - 1) * (t ^ 2 + t ^ 3) := by
          have h6 : (n : ℝ) - 1 ≤ ((n : ℝ) - 1) * ((n : ℝ) * t ^ 2) :=
            le_mul_of_one_le_right (by linarith) hnr
          have h7 : (n : ℝ) * t ^ 2 ≤ ((n : ℝ) - 1) * (t ^ 2 + t ^ 3) := by
            have := mul_le_mul_of_nonneg_right htn (sq_nonneg t)
            nlinarith
          have h8 : 1 ≤ (n : ℝ) * t ^ 2 := hnr
          linarith
        have := mul_le_mul_of_nonneg_left h5 ht.le
        nlinarith
      nlinarith
  rcases hN with hN | h
  · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hN
    linarith
  · subst h; norm_num

/-! ## Existence and uniqueness of the equilibrium root -/

theorem exists_root {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ r ∈ Ioo (1 / ((n : ℝ) + 1)) (R n), g n r = q := by
  have hab := (lower_lt_R hn).le
  have hcont : ContinuousOn (g n) (Icc (1 / ((n : ℝ) + 1)) (R n)) := fun x hx =>
    (continuousAt_g hn (lt_of_lt_of_le (by positivity) hx.1)).continuousWithinAt
  have h1 : 1 ≤ g n (R n) := one_le_g hn le_rfl (R_le_one hn)
  have hmem : q ∈ Ioo (g n (1 / ((n : ℝ) + 1))) (g n (R n)) := by
    rw [g_lower]; exact ⟨hq0, lt_of_lt_of_le hq1 h1⟩
  exact intermediate_value_Ioo hab hcont hmem

/-- A root in `(1/(n+1), 1)` of `g_n r = q < 1` automatically lies below `R_n`. -/
lemma root_lt_R {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (h1 : r ≤ 1) (h : g n r < 1) : r < R n := by
  by_contra hc
  exact absurd (one_le_g hn (not_lt.mp hc) h1) (not_le.mpr h)

theorem root_unique {n : ℕ} (hn : 1 ≤ n) {r s : ℝ}
    (hr : r ∈ Ioo (1 / ((n : ℝ) + 1)) 1) (hs : s ∈ Ioo (1 / ((n : ℝ) + 1)) 1)
    (h : g n r = g n s) (h1 : g n r < 1) : r = s :=
  (strictMonoOn_g hn).injOn ⟨hr.1.le, (root_lt_R hn hr.2.le h1).le⟩
    ⟨hs.1.le, (root_lt_R hn hs.2.le (h ▸ h1)).le⟩ h

/-- The equilibrium retention factor `r_n*(q)` (junk value `0` outside `(0,1)`). -/
noncomputable def rstar (n : ℕ) (q : ℝ) : ℝ :=
  if h : 1 ≤ n ∧ 0 < q ∧ q < 1 then Classical.choose (exists_root h.1 h.2.1 h.2.2) else 0

lemma rstar_spec {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    rstar n q ∈ Ioo (1 / ((n : ℝ) + 1)) (R n) ∧ g n (rstar n q) = q := by
  unfold rstar
  rw [dite_eq_left ⟨hn, hq0, hq1⟩]
  exact Classical.choose_spec (exists_root hn hq0 hq1)

lemma rstar_pos {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < rstar n q :=
  lt_trans (by positivity) (rstar_spec hn hq0 hq1).1.1

lemma rstar_lt_one {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : rstar n q < 1 :=
  lt_of_lt_of_le (rstar_spec hn hq0 hq1).1.2 (R_le_one hn)

/-- Any admissible root equals `rstar`. -/
theorem eq_rstar {n : ℕ} (hn : 1 ≤ n) {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr : r ∈ Ioo (1 / ((n : ℝ) + 1)) 1) (h : g n r = q) : r = rstar n q := by
  have hs := rstar_spec hn hq0 hq1
  exact root_unique hn hr ⟨hs.1.1, rstar_lt_one hn hq0 hq1⟩ (by rw [h, hs.2]) (h ▸ hq1)

lemma strictMonoOn_rstar {n : ℕ} (hn : 1 ≤ n) : StrictMonoOn (rstar n) (Ioo 0 1) := by
  intro a ha b hb hab
  have sa := rstar_spec hn ha.1 ha.2
  have sb := rstar_spec hn hb.1 hb.2
  refine ((strictMonoOn_g hn).lt_iff_lt ⟨sa.1.1.le, sa.1.2.le⟩ ⟨sb.1.1.le, sb.1.2.le⟩).mp ?_
  rw [sa.2, sb.2]; exact hab

lemma continuousAt_rstar {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousAt (rstar n) q := by
  have s := rstar_spec hn hq0 hq1
  have h0 := rstar_pos hn hq0 hq1
  refine (strictMonoOn_rstar hn).continuousAt_of_image_mem_nhds (Ioo_mem_nhds hq0 hq1) ?_
  have hI : ∀ᶠ r in 𝓝 (rstar n q), r ∈ Ioo (1 / ((n : ℝ) + 1)) 1 :=
    Ioo_mem_nhds s.1.1 (rstar_lt_one hn hq0 hq1)
  have hg : ∀ᶠ r in 𝓝 (rstar n q), g n r ∈ Ioo (0 : ℝ) 1 :=
    (continuousAt_g hn h0).preimage_mem_nhds (by rw [s.2]; exact Ioo_mem_nhds hq0 hq1)
  filter_upwards [hI, hg] with r hr hgr
  exact ⟨g n r, hgr, (eq_rstar hn hgr.1 hgr.2 hr rfl).symm⟩

/-- Implicit-function derivative `r'(q) = 1 / g_n'(r)`. -/
theorem hasDerivAt_rstar {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (rstar n)
      (Q n (rstar n q) /
        (2 * (rstar n q ^ 2 * √(rstar n q)) * (1 + ((n : ℝ) - 1) * rstar n q) ^ 2))⁻¹ q := by
  have s := rstar_spec hn hq0 hq1
  have h0 := rstar_pos hn hq0 hq1
  refine HasDerivAt.of_local_left_inverse (continuousAt_rstar hn hq0 hq1)
    (hasDerivAt_g hn h0) ?_ ?_
  · have := Q_pos hn s.1.1.le s.1.2.le
    have := base_pos hn h0
    have := Real.sqrt_pos.mpr h0
    exact (by positivity : (0:ℝ) < _).ne'
  · filter_upwards [Ioo_mem_nhds hq0 hq1] with y hy
    exact (rstar_spec hn hy.1 hy.2).2

lemma exp_clock {D : ℝ} (hD : 0 < D) : 0 < exp (-D) ∧ exp (-D) < 1 :=
  ⟨exp_pos _, by rw [exp_lt_one_iff]; linarith⟩

/-! ## (1) Monopoly profit -/

/-- `Θ(r,q) = q √(r(1-r)) / (1 - q √r)`. -/
noncomputable def Theta (r q : ℝ) : ℝ := q * √(r * (1 - r)) / (1 - q * √r)

/-- Normalized per-insider profit `π̂_n(D)`. -/
noncomputable def pihat (n : ℕ) (D : ℝ) : ℝ :=
  √(2 * D) / n * Theta (rstar n (exp (-D))) (exp (-D))

/-- On the monopoly root locus, `Θ = (2r-1)/√(1-r)`. -/
lemma Theta_monopoly {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Theta r (g 1 r) = (2 * r - 1) / √(1 - r) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ r = t ^ 2 :=
    ⟨√r, Real.sqrt_pos.mpr hr, (Real.sq_sqrt hr.le).symm⟩
  have h1 : 0 < 1 - t ^ 2 := by linarith
  have hu : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr h1
  have hu2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1.le
  have hg : g 1 (t ^ 2) = (2 * t ^ 2 - 1) / t ^ 3 := by
    unfold g
    rw [Real.sqrt_sq ht.le]
    norm_num
    ring
  have hden : 1 - (2 * t ^ 2 - 1) / t ^ 3 * t = (1 - t ^ 2) / t ^ 2 := by
    field_simp
    ring
  unfold Theta
  rw [hg, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, hden]
  generalize √(1 - t ^ 2) = u at hu hu2 ⊢
  rw [← hu2]
  field_simp

/-- The strict inequality `D = -ln q > (1-r)/(2r)` at the monopoly root. -/
lemma monopoly_clock_bound {D : ℝ} (hD : 0 < D) :
    1 - rstar 1 (exp (-D)) < 2 * rstar 1 (exp (-D)) * D := by
  have hq := exp_clock hD
  have s := rstar_spec le_rfl hq.1 hq.2
  have h0 := rstar_pos le_rfl hq.1 hq.2
  have h1 := rstar_lt_one le_rfl hq.1 hq.2
  obtain ⟨t, ht, htr⟩ : ∃ t : ℝ, 0 < t ∧ rstar 1 (exp (-D)) = t ^ 2 :=
    ⟨_, Real.sqrt_pos.mpr h0, (Real.sq_sqrt h0.le).symm⟩
  have hg : g 1 (t ^ 2) = (2 * t ^ 2 - 1) / t ^ 3 := by
    unfold g
    rw [Real.sqrt_sq ht.le]
    norm_num
    ring
  have hroot : (2 * t ^ 2 - 1) / t ^ 3 = exp (-D) := by rw [← hg, ← htr]; exact s.2
  have hDlow : 1 - exp (-D) < D := by
    have := Real.add_one_lt_exp (show -D ≠ 0 by linarith)
    linarith
  have ht1 : t < 1 := by nlinarith
  -- `3t³ - 4t² - t + 2 = (t-1)² (3t+2) ≥ 0`
  have key : 1 - t ^ 2 ≤ 2 * t ^ 2 * (1 - (2 * t ^ 2 - 1) / t ^ 3) := by
    have e : 2 * t ^ 2 * (1 - (2 * t ^ 2 - 1) / t ^ 3) - (1 - t ^ 2)
        = (t - 1) ^ 2 * (3 * t + 2) / t := by
      field_simp
      ring
    have : 0 ≤ (t - 1) ^ 2 * (3 * t + 2) / t := by positivity
    linarith
  rw [hroot] at key
  rw [htr]
  calc 1 - t ^ 2 ≤ 2 * t ^ 2 * (1 - exp (-D)) := key
    _ < 2 * t ^ 2 * D := by
      exact mul_lt_mul_of_pos_left hDlow (by positivity)

/-- Negativity of the monopoly log-derivative. -/
theorem monopoly_logDeriv_neg {D : ℝ} (hD : 0 < D) :
    1 / (2 * D) - rstar 1 (exp (-D)) / (1 - rstar 1 (exp (-D))) < 0 := by
  have hq := exp_clock hD
  have h1 := rstar_lt_one le_rfl hq.1 hq.2
  have h := monopoly_clock_bound hD
  rw [sub_neg, div_lt_div_iff₀ (by positivity) (by linarith)]
  nlinarith

lemma pihat_one_pos {D : ℝ} (hD : 0 < D) : 0 < pihat 1 D := by
  have hq := exp_clock hD
  have s := rstar_spec le_rfl hq.1 hq.2
  have h0 := rstar_pos le_rfl hq.1 hq.2
  have h1 := rstar_lt_one le_rfl hq.1 hq.2
  have hT := Theta_monopoly h0 h1
  rw [s.2] at hT
  unfold pihat
  rw [hT]
  have : 0 < 2 * rstar 1 (exp (-D)) - 1 := by
    have := s.1.1; norm_num at this; linarith
  have : 0 < √(1 - rstar 1 (exp (-D))) := Real.sqrt_pos.mpr (by linarith)
  have : 0 < √(2 * D) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- **(1)** `(d/dD) ln π̂_1(D) = 1/(2D) - r/(1-r)`, with `r = r_1*(e^{-D})`. -/
theorem hasDerivAt_log_pihat_one {D : ℝ} (hD : 0 < D) :
    HasDerivAt (fun D => log (pihat 1 D))
      (1 / (2 * D) - rstar 1 (exp (-D)) / (1 - rstar 1 (exp (-D)))) D := by
  have hq := exp_clock hD
  have s := rstar_spec le_rfl hq.1 hq.2
  have h0 := rstar_pos le_rfl hq.1 hq.2
  have h1 := rstar_lt_one le_rfl hq.1 hq.2
  have h2 : 0 < 2 * rstar 1 (exp (-D)) - 1 := by
    have := s.1.1; norm_num at this; linarith
  -- local closed form of the log-profit
  have hev : (fun D => log (pihat 1 D)) =ᶠ[𝓝 D] fun D =>
      log (2 * D) / 2 + (log (2 * rstar 1 (exp (-D)) - 1)
        - log (1 - rstar 1 (exp (-D))) / 2) := by
    filter_upwards [Ioi_mem_nhds hD] with x hx
    have hx : 0 < x := hx
    have qx := exp_clock hx
    have sx := rstar_spec le_rfl qx.1 qx.2
    have x0 := rstar_pos le_rfl qx.1 qx.2
    have x1 := rstar_lt_one le_rfl qx.1 qx.2
    have x2 : 0 < 2 * rstar 1 (exp (-x)) - 1 := by
      have := sx.1.1; norm_num at this; linarith
    have hT := Theta_monopoly x0 x1
    rw [sx.2] at hT
    have a : 0 < √(2 * x) := Real.sqrt_pos.mpr (by linarith)
    have b : 0 < √(1 - rstar 1 (exp (-x))) := Real.sqrt_pos.mpr (by linarith)
    simp only [pihat, Nat.cast_one, div_one]
    rw [hT, log_mul a.ne' (div_pos x2 b).ne', log_div x2.ne' b.ne',
      log_sqrt (by linarith), log_sqrt (by linarith)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have he : HasDerivAt (fun x => exp (-x)) (-exp (-D)) D := by
    simpa using (hasDerivAt_neg D).exp
  have hr := (hasDerivAt_rstar le_rfl hq.1 hq.2).comp D he
  have hA := (((hasDerivAt_id D).const_mul (2 : ℝ)).log (by simp; linarith)).div_const 2
  have hB := ((hr.const_mul 2).sub_const 1).log (by simpa using h2.ne')
  have hC := ((hr.const_sub 1).log (by simp; linarith)).div_const 2
  refine (hA.add (hB.sub hC)).congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  -- substitute the root identity `e^{-D} = g_1(r)`
  have hg := s.2
  generalize exp (-D) = q at hg h0 h1 h2 ⊢
  obtain ⟨t, ht, htr⟩ : ∃ t : ℝ, 0 < t ∧ rstar 1 q = t ^ 2 :=
    ⟨_, Real.sqrt_pos.mpr h0, (Real.sq_sqrt h0.le).symm⟩
  rw [htr] at hg h1 h2 ⊢
  rw [← hg]
  unfold g Q
  rw [Real.sqrt_sq ht.le]
  norm_num
  have a : 1 - t ^ 2 ≠ 0 := by linarith
  have b : 2 * t ^ 2 - 1 ≠ 0 := h2.ne'
  have c : -(2 * t ^ 2) + 3 ≠ 0 := by
    have : 0 < -(2 * t ^ 2) + 3 := by linarith
    exact this.ne'
  field_simp
  ring

/-- Strict decrease of the normalized monopoly rent in `D = νΔ`. -/
theorem strictAntiOn_pihat_one : StrictAntiOn (pihat 1) (Ioi 0) := by
  have hlog : StrictAntiOn (fun D => log (pihat 1 D)) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun x hx => (hasDerivAt_log_pihat_one hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hasDerivAt_log_pihat_one hx).deriv]
      exact monopoly_logDeriv_neg hx
  intro a ha b hb hab
  exact (log_lt_log_iff (pihat_one_pos hb) (pihat_one_pos ha)).mp (hlog ha hb hab)

/-! ## (2) Oligopoly parametrization and `H_n` -/

/-- `q(x) = x^{3/2} (n+1-x) / (x+n-1)`. -/
noncomputable def qx (n : ℕ) (x : ℝ) : ℝ :=
  x * √x * ((n : ℝ) + 1 - x) / (x + (n : ℝ) - 1)

/-- `D(x) = -(3/2) ln x + ln(x+n-1) - ln(n+1-x)`. -/
noncomputable def Dx (n : ℕ) (x : ℝ) : ℝ :=
  -(3 / 2) * log x + log (x + (n : ℝ) - 1) - log ((n : ℝ) + 1 - x)

lemma g_one_div {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) : g n (1 / x) = qx n x := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : x + (n : ℝ) - 1 ≠ 0 := by
    have : 0 < x + (n : ℝ) - 1 := by linarith
    exact this.ne'
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ x = s ^ 2 :=
    ⟨√x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt hx.le).symm⟩
  unfold g qx
  rw [one_div, Real.sqrt_inv, Real.sqrt_sq hs.le]
  have h3 : s ^ 2 + ((n : ℝ) - 1) ≠ 0 := by
    intro h; apply h2; linarith
  field_simp
  ring

lemma neg_log_qx {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (hxu : x < (n : ℝ) + 1)
    (hxl : 0 < x + (n : ℝ) - 1) : -log (qx n x) = Dx n x := by
  have _ := hn
  have s := Real.sqrt_pos.mpr hx
  have h2 : 0 < (n : ℝ) + 1 - x := by linarith
  unfold qx Dx
  rw [log_div (mul_pos (mul_pos hx s) h2).ne' hxl.ne', log_mul (mul_pos hx s).ne' h2.ne',
    log_mul hx.ne' s.ne', log_sqrt hx.le]
  ring

/-- At the equilibrium root, `x = 1/r` satisfies `D(x) = D`. -/
theorem Dx_reciprocal_root {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 0 < D) :
    Dx n (1 / rstar n (exp (-D))) = D := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := exp_clock hD
  have s := rstar_spec hn hq.1 hq.2
  have h0 := rstar_pos hn hq.1 hq.2
  have hlt := rstar_lt_one hn hq.1 hq.2
  have hx : 0 < 1 / rstar n (exp (-D)) := by positivity
  have hx1 : 1 < 1 / rstar n (exp (-D)) := by rw [lt_div_iff₀ h0]; linarith
  have hxu : 1 / rstar n (exp (-D)) < (n : ℝ) + 1 := by
    have := one_div_lt_one_div_of_lt (by positivity) s.1.1
    rwa [one_div_one_div] at this
  rw [← neg_log_qx hn hx hxu (by linarith), ← g_one_div hn hx, one_div_one_div, s.2,
    log_exp, neg_neg]

/-- Root bounds in `x`: `x ∈ (n, n+1)` for `n ≥ 3`. -/
theorem reciprocal_root_mem {n : ℕ} (hn : 3 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / rstar n q ∈ Ioo (n : ℝ) ((n : ℝ) + 1) := by
  have hn1 : 1 ≤ n := by omega
  have s := rstar_spec hn1 hq0 hq1
  have h0 := rstar_pos hn1 hq0 hq1
  have hR : R n = 1 / (n : ℝ) := by
    unfold R; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · have h := s.1.2
    rw [hR] at h
    have := one_div_lt_one_div_of_lt h0 h
    rwa [one_div_one_div] at this
  · have := one_div_lt_one_div_of_lt (by positivity) s.1.1
    rwa [one_div_one_div] at this

/-- Root bounds in `x` for the duopoly: `x ∈ (9/5, 3)`. -/
theorem reciprocal_root_mem_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / rstar 2 q ∈ Ioo (9 / 5 : ℝ) 3 := by
  have s := rstar_spec (n := 2) (by norm_num) hq0 hq1
  have h0 := rstar_pos (n := 2) (by norm_num) hq0 hq1
  have hR : R 2 = 11 / 20 := by unfold R; norm_num
  have hlo : (1 : ℝ) / 3 < rstar 2 q := by have := s.1.1; norm_num at this ⊢; linarith
  have hhi : rstar 2 q < 11 / 20 := hR ▸ s.1.2
  constructor
  · rw [lt_div_iff₀ h0]; linarith
  · rw [div_lt_iff₀ h0]; linarith

/-- Profit factor on the root locus. -/
theorem Theta_param {n : ℕ} {x : ℝ} (hx : 1 < x) (hxl : 0 < x + (n : ℝ) - 1)
    (hxm : x - (n : ℝ) + 1 ≠ 0) :
    Theta (1 / x) (qx n x) = √x * ((n : ℝ) + 1 - x) / (√(x - 1) * (x - (n : ℝ) + 1)) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ x = s ^ 2 :=
    ⟨√x, Real.sqrt_pos.mpr hx0, (Real.sq_sqrt hx0.le).symm⟩
  have h1 : 0 < s ^ 2 - 1 := by linarith
  have hu : 0 < √(s ^ 2 - 1) := Real.sqrt_pos.mpr h1
  have hu2 : √(s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt h1.le
  have e1 : √(1 / s ^ 2 * (1 - 1 / s ^ 2)) = √(s ^ 2 - 1) / s ^ 2 := by
    have : 1 / s ^ 2 * (1 - 1 / s ^ 2) = (s ^ 2 - 1) / (s ^ 2) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_div h1.le, Real.sqrt_sq (sq_nonneg s)]
  have e2 : √(1 / s ^ 2) = 1 / s := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hs.le, one_div]
  have e3 : 1 - qx n (s ^ 2) * (1 / s)
      = (s ^ 2 - 1) * (s ^ 2 - (n : ℝ) + 1) / (s ^ 2 + (n : ℝ) - 1) := by
    unfold qx
    rw [Real.sqrt_sq hs.le, eq_div_iff hxl.ne']
    have c := hxl.ne'
    field_simp
    ring
  unfold Theta
  rw [e1, e2, e3, Real.sqrt_sq hs.le]
  unfold qx
  rw [Real.sqrt_sq hs.le]
  generalize √(s ^ 2 - 1) = u at hu hu2 ⊢
  rw [← hu2]
  have c := hxl.ne'
  have d := hu.ne'
  field_simp

/-- `D'(x)` in closed form. -/
theorem hasDerivAt_Dx {n : ℕ} {x : ℝ} (hx : 0 < x) (hxu : x < (n : ℝ) + 1)
    (hxl : 0 < x + (n : ℝ) - 1) :
    HasDerivAt (Dx n)
      ((3 * x ^ 2 + (4 * (n : ℝ) - 6) * x - 3 * ((n : ℝ) ^ 2 - 1)) /
        (2 * x * (x + (n : ℝ) - 1) * ((n : ℝ) + 1 - x))) x := by
  have h2 : 0 < (n : ℝ) + 1 - x := by linarith
  have a := (Real.hasDerivAt_log hx.ne').const_mul (-(3 / 2) : ℝ)
  have b := (((hasDerivAt_id x).add_const (n : ℝ)).sub_const 1).log
    (show id x + (n : ℝ) - 1 ≠ 0 by simpa using hxl.ne')
  have c := ((hasDerivAt_id x).const_sub ((n : ℝ) + 1)).log
    (show (n : ℝ) + 1 - id x ≠ 0 by simpa using h2.ne')
  refine ((a.add b).sub c).congr_deriv ?_
  simp only [id_eq]
  have d := hxl.ne'
  have e := h2.ne'
  have f := hx.ne'
  field_simp
  ring

/-- `ln Θ(x)` as written in the paper, and its (negated) derivative. -/
noncomputable def logThetaX (n : ℕ) (x : ℝ) : ℝ :=
  log x / 2 + log ((n : ℝ) + 1 - x) - log (x - 1) / 2 - log (x - (n : ℝ) + 1)

noncomputable def E (n : ℕ) (x : ℝ) : ℝ :=
  1 / (2 * x * (x - 1)) + 2 / (((n : ℝ) + 1 - x) * (x - (n : ℝ) + 1))

theorem hasDerivAt_logThetaX {n : ℕ} {x : ℝ} (hx : 1 < x) (hxu : x < (n : ℝ) + 1)
    (hxm : 0 < x - (n : ℝ) + 1) : HasDerivAt (logThetaX n) (-E n x) x := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < (n : ℝ) + 1 - x := by linarith
  have a := (Real.hasDerivAt_log hx0.ne').div_const 2
  have b := ((hasDerivAt_id x).const_sub ((n : ℝ) + 1)).log
    (show (n : ℝ) + 1 - id x ≠ 0 by simpa using h2.ne')
  have c := (((hasDerivAt_id x).sub_const 1).log
    (show id x - 1 ≠ 0 by simpa using h1.ne')).div_const 2
  have d := (((hasDerivAt_id x).sub_const (n : ℝ)).add_const 1).log
    (show id x - (n : ℝ) + 1 ≠ 0 by simpa using hxm.ne')
  refine (((a.add b).sub c).sub d).congr_deriv ?_
  simp only [id_eq, E]
  have e1 := h1.ne'
  have e2 := h2.ne'
  have e3 := hxm.ne'
  have e4 := hx0.ne'
  field_simp
  ring

/-- `logThetaX` is the logarithm of the profit factor of `Theta_param`. -/
lemma log_Theta_param {n : ℕ} {x : ℝ} (hx : 1 < x) (hxu : x < (n : ℝ) + 1)
    (hxm : 0 < x - (n : ℝ) + 1) (hxl : 0 < x + (n : ℝ) - 1) :
    log (Theta (1 / x) (qx n x)) = logThetaX n x := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < (n : ℝ) + 1 - x := by linarith
  have a := Real.sqrt_pos.mpr hx0
  have b := Real.sqrt_pos.mpr h1
  rw [Theta_param hx hxl hxm.ne', logThetaX,
    log_div (mul_pos a h2).ne' (mul_pos b hxm).ne', log_mul a.ne' h2.ne',
    log_mul b.ne' hxm.ne', log_sqrt hx0.le, log_sqrt h1.le]
  ring

/-- `H_n(x)` in factored form. -/
noncomputable def H (n : ℕ) (x : ℝ) : ℝ :=
  (x - 1) * (x - (n : ℝ) + 1) * (3 * x ^ 2 + (4 * (n : ℝ) - 6) * x - 3 * ((n : ℝ) ^ 2 - 1)) /
    ((x + (n : ℝ) - 1) ^ 2 * (3 * x - (n : ℝ) - 1))

/-- `H_n = D' / (-Θ'/Θ)`. -/
theorem H_eq_ratio {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 1 < x) (hxu : x < (n : ℝ) + 1)
    (hxm : 0 < x - (n : ℝ) + 1) (h3 : 3 * x - (n : ℝ) - 1 ≠ 0) :
    (3 * x ^ 2 + (4 * (n : ℝ) - 6) * x - 3 * ((n : ℝ) ^ 2 - 1)) /
        (2 * x * (x + (n : ℝ) - 1) * ((n : ℝ) + 1 - x)) / E n x = H n x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < (n : ℝ) + 1 - x := by linarith
  have hl : 0 < x + (n : ℝ) - 1 := by linarith
  have hE : E n x = (x + (n : ℝ) - 1) * (3 * x - (n : ℝ) - 1) /
      (2 * x * (x - 1) * ((n : ℝ) + 1 - x) * (x - (n : ℝ) + 1)) := by
    unfold E
    have e1 := h1.ne'
    have e2 := h2.ne'
    have e3 := hxm.ne'
    have e4 := hx0.ne'
    field_simp
    ring
  rw [hE]
  unfold H
  have e1 := h1.ne'
  have e2 := h2.ne'
  have e3 := hxm.ne'
  have e4 := hx0.ne'
  have e5 := hl.ne'
  field_simp

noncomputable def A (n : ℕ) : ℝ := 4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ) - 1)
noncomputable def B (n : ℕ) : ℝ :=
  -(2 * (n : ℝ) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2)) / (2 * (n : ℝ) - 1) ^ 2
noncomputable def C (n : ℕ) : ℝ :=
  2 * ((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) + 1) / (3 * (2 * (n : ℝ) - 1) ^ 2)

/-- **(2)** Partial-fraction decomposition of `H_n`. -/
theorem H_partial_fraction {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (h1 : x + (n : ℝ) - 1 ≠ 0) (h3 : 3 * x - (n : ℝ) - 1 ≠ 0) :
    H n x = x - (4 * (n : ℝ) - 1) / 3 + A n / (x + (n : ℝ) - 1) ^ 2
      + B n / (x + (n : ℝ) - 1) + C n / (3 * x - (n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : 0 < 2 * (n : ℝ) - 1 := by linarith
    exact this.ne'
  unfold H A B C
  -- substitute `d = 2n - 1` so that `field_simp` treats the constant denominators atomically
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (n : ℝ) = (d + 1) / 2 := ⟨2 * (n : ℝ) - 1, by ring⟩
  have e : 2 * ((d + 1) / 2) - 1 = d := by ring
  rw [hd] at h1 h2 h3 ⊢
  rw [e] at h2 ⊢
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 h1) h3)]
  generalize hy : x + (d + 1) / 2 - 1 = y at h1 ⊢
  generalize hz : 3 * x - (d + 1) / 2 - 1 = z at h3 ⊢
  field_simp
  subst hy hz
  ring

lemma A_pos {n : ℕ} (hn : 2 ≤ n) : 0 < A n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold A
  have : 0 < (n : ℝ) - 1 := by linarith
  have : 0 < 2 * (n : ℝ) - 1 := by linarith
  have : 0 < (n : ℝ) := by linarith
  positivity

lemma B_nonpos {n : ℕ} (hn : 2 ≤ n) : B n ≤ 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold B
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have : 0 ≤ (n : ℝ) - 2 := by linarith
  have : 0 ≤ (n : ℝ) := by linarith
  rw [neg_nonpos]; positivity

lemma C_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ C n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold C
  have : 0 ≤ (n : ℝ) - 1 := by linarith
  positivity

lemma H_at_top {n : ℕ} (hn : 2 ≤ n) : H n ((n : ℝ) + 1) = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have a : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by linarith
    exact this.ne'
  have b : (n : ℝ) + 1 - 1 ≠ 0 := by simpa using a
  unfold H
  rw [div_eq_one_iff_eq]
  · ring
  · have c : (n : ℝ) + 1 + (n : ℝ) - 1 = 2 * n := by ring
    have d : 3 * ((n : ℝ) + 1) - (n : ℝ) - 1 = 2 * ((n : ℝ) + 1) := by ring
    rw [c, d]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero two_ne_zero a)) (mul_ne_zero two_ne_zero this)

/-- Derivative of `H_n`, read off the partial fractions. -/
theorem hasDerivAt_H {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (h1 : 0 < x + (n : ℝ) - 1) (h3 : 0 < 3 * x - (n : ℝ) - 1) :
    HasDerivAt (H n)
      (1 - (2 * A n + B n * (x + (n : ℝ) - 1)) / (x + (n : ℝ) - 1) ^ 3
        - 3 * C n / (3 * x - (n : ℝ) - 1) ^ 2) x := by
  have hP : HasDerivAt (fun y : ℝ => y + (n : ℝ) - 1) 1 x :=
    ((hasDerivAt_id x).add_const (n : ℝ)).sub_const 1
  have hT : HasDerivAt (fun y : ℝ => 3 * y - (n : ℝ) - 1) 3 x := by
    simpa using (((hasDerivAt_id x).const_mul (3 : ℝ)).sub_const (n : ℝ)).sub_const 1
  have h := ((((hasDerivAt_id x).sub_const ((4 * (n : ℝ) - 1) / 3)).add
      ((hasDerivAt_const x (A n)).div (hP.pow 2) (pow_ne_zero 2 h1.ne'))).add
      ((hasDerivAt_const x (B n)).div hP h1.ne')).add
      ((hasDerivAt_const x (C n)).div hT h3.ne')
  have hev : H n =ᶠ[𝓝 x] fun y => y - (4 * (n : ℝ) - 1) / 3 + A n / (y + (n : ℝ) - 1) ^ 2
      + B n / (y + (n : ℝ) - 1) + C n / (3 * y - (n : ℝ) - 1) := by
    filter_upwards [hP.continuousAt.eventually_ne h1.ne',
      hT.continuousAt.eventually_ne h3.ne'] with y hy1 hy3
    exact H_partial_fraction hn hy1 hy3
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.pow_apply]
  have e1 := h1.ne'
  have e3 := h3.ne'
  push_cast
  field_simp
  ring

/-- `H_n' < 1` for `x < n+1` in the pole-free region. -/
theorem H_deriv_lt_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (h1 : 0 < x + (n : ℝ) - 1) (hu : x < (n : ℝ) + 1) :
    1 - (2 * A n + B n * (x + (n : ℝ) - 1)) / (x + (n : ℝ) - 1) ^ 3
        - 3 * C n / (3 * x - (n : ℝ) - 1) ^ 2 < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := B_nonpos hn
  have hC := C_nonneg hn
  have key : 2 * A n + B n * (2 * n) = 12 * (n : ℝ) ^ 3 * ((n : ℝ) - 1) ^ 2 / (2 * n - 1) ^ 2 := by
    have : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : 0 < 2 * (n : ℝ) - 1 := by linarith
      exact this.ne'
    unfold A B
    field_simp
    ring
  have hpos : 0 < 2 * A n + B n * (2 * n) := by
    rw [key]
    have : 0 < (n : ℝ) - 1 := by linarith
    have : 0 < 2 * (n : ℝ) - 1 := by linarith
    have : 0 < (n : ℝ) := by linarith
    positivity
  have hnum : 0 < 2 * A n + B n * (x + (n : ℝ) - 1) := by
    have := mul_le_mul_of_nonpos_left (show x + (n : ℝ) - 1 ≤ 2 * n by linarith) hB
    linarith
  have h4 : 0 < (2 * A n + B n * (x + (n : ℝ) - 1)) / (x + (n : ℝ) - 1) ^ 3 :=
    div_pos hnum (pow_pos h1 3)
  have h5 : 0 ≤ 3 * C n / (3 * x - (n : ℝ) - 1) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- `2 D'(x) > 1` on the admissible range for `n ≥ 3`, hence `2D' - H' > 0`. -/
theorem two_Dderiv_gt_one {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hl : (n : ℝ) < x)
    (hu : x < (n : ℝ) + 1) :
    1 < 2 / ((n : ℝ) + 1 - x) + 2 / (x + (n : ℝ) - 1) - 3 / x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have a : 2 < 2 / ((n : ℝ) + 1 - x) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have b : 1 / (n : ℝ) < 2 / (x + (n : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  have c : 3 / x ≤ 3 / (n : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hl.le
  have d : 3 / (n : ℝ) - 1 / (n : ℝ) ≤ 1 := by
    rw [div_sub_div_same, div_le_one (by linarith)]; linarith
  linarith

/-- `D'(x)` equals the three-pole form used above. -/
lemma Dderiv_poles {n : ℕ} {x : ℝ} (hx : x ≠ 0) (h1 : x + (n : ℝ) - 1 ≠ 0)
    (h2 : (n : ℝ) + 1 - x ≠ 0) :
    2 * ((3 * x ^ 2 + (4 * (n : ℝ) - 6) * x - 3 * ((n : ℝ) ^ 2 - 1)) /
        (2 * x * (x + (n : ℝ) - 1) * ((n : ℝ) + 1 - x)))
      = 2 / ((n : ℝ) + 1 - x) + 2 / (x + (n : ℝ) - 1) - 3 / x := by
  field_simp
  ring

/-- Duopoly: `2D'(x) - H_2'(x) > 0` on `(9/5, 3)`. -/
theorem duopoly_slope_gap {x : ℝ} (hl : 9 / 5 < x) (hu : x < 3) :
    0 < (2 / (3 - x) + 2 / (x + 1) - 3 / x) - (1 - 32 / (3 * (x + 1) ^ 3)) := by
  have hx : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have h3 : 0 < 3 - x := by linarith
  have hE : 0 < 32 / (3 * (x + 1) ^ 3) := by positivity
  rcases lt_or_ge x 2 with h2 | h2
  · have a : 0 ≤ 2 / (3 - x) - 3 / x := by
      rw [sub_nonneg, div_le_div_iff₀ hx h3]; linarith
    have b : 2 / 3 ≤ 2 / (x + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hx1]; linarith
    have c : 32 / 81 ≤ 32 / (3 * (x + 1) ^ 3) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (x + 1) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ hx1.le (by linarith) 3
      linarith
    linarith
  · have a : 2 ≤ 2 / (3 - x) := by rw [le_div_iff₀ h3]; linarith
    have b : 3 / x ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    have c : 1 / 2 < 2 / (x + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) hx1]; linarith
    linarith

/-- The key monotonicity input for unimodality: `2 D'(x) - H_n'(x) > 0` at every
equilibrium point `x = 1/r_n*(q)`, for every `n ≥ 2`. -/
theorem slope_gap {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < 2 * deriv (Dx n) (1 / rstar n q) - deriv (H n) (1 / rstar n q) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmem : 1 / rstar n q < (n : ℝ) + 1 ∧ 0 < 3 * (1 / rstar n q) - (n : ℝ) - 1 ∧
      1 < 1 / rstar n q := by
    rcases eq_or_lt_of_le hn with rfl | h3
    · have h := reciprocal_root_mem_two hq0 hq1
      refine ⟨by push_cast; linarith [h.2], by push_cast; linarith [h.1], by linarith [h.1]⟩
    · have h := reciprocal_root_mem (show 3 ≤ n by omega) hq0 hq1
      exact ⟨h.2, by linarith [h.1], by linarith [h.1]⟩
  obtain ⟨hu, h3, hx1⟩ := hmem
  have hcase : 1 / rstar n q < (n : ℝ) + 1 := hu
  generalize hx : 1 / rstar n q = x at *
  have hx0 : 0 < x := by linarith
  have hl : 0 < x + (n : ℝ) - 1 := by linarith
  have h2 : 0 < (n : ℝ) + 1 - x := by linarith
  rw [(hasDerivAt_Dx hx0 hu hl).deriv, (hasDerivAt_H hn hl h3).deriv,
    Dderiv_poles hx0.ne' hl.ne' h2.ne']
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    have hm := reciprocal_root_mem_two hq0 hq1
    rw [hx] at hm
    have key := duopoly_slope_gap hm.1 hm.2
    have e1 : x + ((2 : ℕ) : ℝ) - 1 = x + 1 := by push_cast; ring
    have e2 : ((2 : ℕ) : ℝ) + 1 - x = 3 - x := by push_cast; ring
    have eA : A 2 = 16 / 3 := by unfold A; norm_num
    have eB : B 2 = 0 := by unfold B; norm_num
    have eC : C 2 = 0 := by unfold C; norm_num
    rw [e1, e2, eA, eB, eC]
    have : (2 * (16 / 3) + 0 * (x + 1)) / (x + 1) ^ 3 = 32 / (3 * (x + 1) ^ 3) := by
      have : x + 1 ≠ 0 := by
        have : 0 < x + 1 := by linarith
        exact this.ne'
      field_simp
      ring
    rw [this, mul_zero, zero_div, sub_zero]
    exact key
  · have hm := reciprocal_root_mem (show 3 ≤ n by omega) hq0 hq1
    rw [hx] at hm
    have a := two_Dderiv_gt_one (show 3 ≤ n by omega) hm.1 hm.2
    have b := H_deriv_lt_one hn hl hu
    linarith

/-! ## (3) Fixed-count announcement error -/

/-- `f_n(q) = (1-q)/(1 - q r_n*(q))`. -/
noncomputable def f (n : ℕ) (q : ℝ) : ℝ := (1 - q) / (1 - q * rstar n q)

/-- `f_n` is the lifetime-weighted geometric series of the paper. -/
theorem f_eq_tsum {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    f n q = (1 - q) * ∑' t : ℕ, q ^ t * rstar n q ^ t := by
  have h0 := rstar_pos hn hq0 hq1
  have h1 := rstar_lt_one hn hq0 hq1
  have hlt : q * rstar n q < 1 := by nlinarith
  simp_rw [← mul_pow]
  rw [tsum_geometric_of_lt_one (mul_nonneg hq0.le h0.le) hlt]
  rfl

/-- Arithmetic-geometric-mean step: strict negativity of the numerator of `f_n'` for `n ≥ 2`. -/
lemma amgm_bound {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hl : 1 / ((n : ℝ) + 1) < r) (hu : r < R n) :
    1 / 2 * r ^ 2 * (1 + ((n : ℝ) - 1) * r) ^ 2 < (1 - r) * Q n r := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := lt_trans (by positivity) hl
  unfold R at hu
  rw [ite_eq_right (by omega)] at hu
  unfold Q
  split_ifs at hu with h2
  · subst h2; push_cast at hl ⊢
    have hl' : (1 : ℝ) / 3 < r := by norm_num at hl; linarith
    have hQ : (551 : ℝ) / 400 ≤ -3 * (2 ^ 2 - 1) * r ^ 2 + (4 * 2 - 6) * r + 3 := by
      nlinarith
    have hL : 1 / 2 * r ^ 2 * (1 + (2 - 1) * r) ^ 2 ≤ 37 / 100 := by
      have h1 : r * (1 + r) ≤ 11 / 20 * (31 / 20) :=
        mul_le_mul hu.le (by linarith) (by linarith) (by norm_num)
      have h2 : (r * (1 + r)) ^ 2 ≤ (11 / 20 * (31 / 20)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    have hR : (9 : ℝ) / 20 * (551 / 400) ≤
        (1 - r) * (-3 * (2 ^ 2 - 1) * r ^ 2 + (4 * 2 - 6) * r + 3) :=
      mul_le_mul (by linarith) hQ (by norm_num) (by linarith)
    linarith
  · have h3 : 3 ≤ n := by omega
    have h3' : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hnr : (n : ℝ) * r < 1 := by
      have := (lt_div_iff₀ (by linarith : (0:ℝ) < n)).mp hu
      linarith
    have hnr2 : 1 < ((n : ℝ) + 1) * r := by
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < (n:ℝ) + 1)).mp hl
      linarith
    have hr3 : r < 1 / 3 := by nlinarith
    have hQ : 1 ≤ -3 * ((n : ℝ) ^ 2 - 1) * r ^ 2 + (4 * (n : ℝ) - 6) * r + 3 := by
      have hsq : ((n : ℝ) * r) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hnr.le
      nlinarith [sq_nonneg r]
    have hB : 1 + ((n : ℝ) - 1) * r ≤ 2 := by nlinarith
    have hB0 : 0 ≤ 1 + ((n : ℝ) - 1) * r := (base_pos (by omega) hr).le
    have hL : 1 / 2 * r ^ 2 * (1 + ((n : ℝ) - 1) * r) ^ 2 < 1 / 2 := by
      have h1 : (1 + ((n : ℝ) - 1) * r) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hB0 hB 2
      have h2 : r ^ 2 < (1 / 3) ^ 2 := pow_lt_pow_left₀ hr3 hr.le two_ne_zero
      nlinarith [mul_le_mul h2.le h1 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ (1/3)^2)]
    have hR : 2 / 3 ≤ (1 - r) * (-3 * ((n : ℝ) ^ 2 - 1) * r ^ 2 + (4 * (n : ℝ) - 6) * r + 3) :=
      by
        have := mul_le_mul (show 2 / 3 ≤ 1 - r by linarith) hQ (by norm_num) (by linarith)
        linarith
    linarith

/-- `f_n'(q) < 0` for `n ≥ 2`. -/
lemma f_deriv_neg {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ d < 0, HasDerivAt (f n) d q := by
  have hn1 : 1 ≤ n := by omega
  have s := rstar_spec hn1 hq0 hq1
  have h0 := rstar_pos hn1 hq0 hq1
  have h1 := rstar_lt_one hn1 hq0 hq1
  have hQ := Q_pos hn1 s.1.1.le s.1.2.le
  have hb := base_pos hn1 h0
  have hr := hasDerivAt_rstar hn1 hq0 hq1
  have hden : 1 - q * rstar n q ≠ 0 := by
    have : 0 < 1 - q * rstar n q := by nlinarith
    exact this.ne'
  have h := ((hasDerivAt_id q).const_sub 1).div
    (((hasDerivAt_id q).mul hr).const_sub 1) hden
  refine ⟨_, ?_, h⟩
  simp only [id_eq, Pi.mul_apply]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero hden)
  have hg := s.2
  have key := amgm_bound hn s.1.1 s.1.2
  generalize rstar n q = r at *
  have hs : 0 < √r := Real.sqrt_pos.mpr h0
  have hsq : √r ^ 2 = r := Real.sq_sqrt h0.le
  have hs1 : √r ≤ 1 := by rw [Real.sqrt_le_one]; exact h1.le
  -- `A = q B`
  have hA : q * (r * √r * (1 + ((n : ℝ) - 1) * r)) = ((n : ℝ) + 1) * r - 1 := by
    rw [← hg]; unfold g
    exact div_mul_cancel₀ _ (den_pos hn1 h0).ne'
  set c := 1 + ((n : ℝ) - 1) * r with hc
  have expr : -1 * (1 - q * r) - (1 - q) * -(1 * r + q * (Q n r / (2 * (r ^ 2 * √r) * c ^ 2))⁻¹)
      = -(1 - r) + q * (1 - q) * (2 * (r ^ 2 * √r) * c ^ 2) / Q n r := by
    rw [inv_div]
    ring
  rw [expr, neg_add_lt_iff_lt_add, add_zero, div_lt_iff₀ hQ]
  -- AM-GM: `q (1-q) ≤ 1/4`
  have h4 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have h5 : 0 ≤ 2 * (r ^ 2 * √r) * c ^ 2 := by positivity
  have h6 : r ^ 2 * √r ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg r) hs1
  have h7 : 1 / 4 * (2 * (r ^ 2 * √r) * c ^ 2) ≤ 1 / 2 * r ^ 2 * c ^ 2 := by
    have := mul_le_mul_of_nonneg_right h6 (sq_nonneg c)
    linarith
  calc q * (1 - q) * (2 * (r ^ 2 * √r) * c ^ 2)
      ≤ 1 / 4 * (2 * (r ^ 2 * √r) * c ^ 2) := mul_le_mul_of_nonneg_right h4 h5
    _ ≤ 1 / 2 * r ^ 2 * c ^ 2 := h7
    _ < (1 - r) * Q n r := key

/-- Monopoly case: `f_1 = (1+t-t²)/(t²(1+2t))` with `t = √r`, numerator falls, denominator rises. -/
lemma strictAntiOn_f_one : StrictAntiOn (f 1) (Ioo 0 1) := by
  intro a ha b hb hab
  have hf : ∀ q ∈ Ioo (0:ℝ) 1, ∀ t : ℝ, 0 < t → rstar 1 q = t ^ 2 →
      f 1 q = (1 + t - t ^ 2) / (t ^ 2 * (1 + 2 * t)) := by
    intro q hq t ht htr
    have s := rstar_spec le_rfl hq.1 hq.2
    have h1 := rstar_lt_one le_rfl hq.1 hq.2
    have hg := s.2
    rw [htr] at hg h1
    have ht1 : t < 1 := by nlinarith
    have hg' : g 1 (t ^ 2) = (2 * t ^ 2 - 1) / t ^ 3 := by
      unfold g
      rw [Real.sqrt_sq ht.le]
      norm_num
      ring
    unfold f
    rw [htr, ← hg, hg']
    have h2 : 1 - (2 * t ^ 2 - 1) / t ^ 3 * t ^ 2 = (1 - t) * (1 + 2 * t) / t * 1 := by
      field_simp
      ring
    have h3 : 1 - (2 * t ^ 2 - 1) / t ^ 3 = (1 - t) * (1 + t - t ^ 2) / t ^ 3 := by
      field_simp
      ring
    rw [h2, h3]
    have c : 1 - t ≠ 0 := by
      have : 0 < 1 - t := by linarith
      exact this.ne'
    have d : 1 + 2 * t ≠ 0 := by
      have : 0 < 1 + 2 * t := by linarith
      exact this.ne'
    field_simp
  have sa := rstar_spec le_rfl ha.1 ha.2
  have sb := rstar_spec le_rfl hb.1 hb.2
  have a0 := rstar_pos le_rfl ha.1 ha.2
  have b0 := rstar_pos le_rfl hb.1 hb.2
  have b1 := rstar_lt_one le_rfl hb.1 hb.2
  have hrr := strictMonoOn_rstar le_rfl ha hb hab
  set t := √(rstar 1 a) with ht
  set u := √(rstar 1 b) with hu
  have t0 : 0 < t := Real.sqrt_pos.mpr a0
  have u0 : 0 < u := Real.sqrt_pos.mpr b0
  have t2 : rstar 1 a = t ^ 2 := (Real.sq_sqrt a0.le).symm
  have u2 : rstar 1 b = u ^ 2 := (Real.sq_sqrt b0.le).symm
  have htu : t < u := Real.sqrt_lt_sqrt a0.le hrr
  rw [hf a ha t t0 t2, hf b hb u u0 u2]
  have thalf : 1 / 2 < t := by
    have := sa.1.1; rw [t2] at this; norm_num at this
    nlinarith
  have u1 : u < 1 := by rw [u2] at b1; nlinarith
  have hN : 1 + u - u ^ 2 < 1 + t - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr htu) (show 0 < t + u - 1 by linarith)]
  have hN0 : 0 < 1 + u - u ^ 2 := by nlinarith
  have hM : t ^ 2 * (1 + 2 * t) < u ^ 2 * (1 + 2 * u) := by
    have : t ^ 2 < u ^ 2 := pow_lt_pow_left₀ htu t0.le two_ne_zero
    exact mul_lt_mul this (by linarith) (by linarith) (sq_nonneg u)
  have hM0 : 0 < t ^ 2 * (1 + 2 * t) := by positivity
  exact div_lt_div₀ hN hM.le (le_of_lt (lt_trans hN0 hN)) hM0

/-- For every `n ≥ 1`, `f_n` is strictly decreasing in `q` on `(0,1)`. -/
theorem strictAntiOn_f {n : ℕ} (hn : 1 ≤ n) : StrictAntiOn (f n) (Ioo 0 1) := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · exact strictAntiOn_f_one
  have h2' : 2 ≤ n := h2
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro q hq
    obtain ⟨d, _, hd⟩ := f_deriv_neg h2' hq.1 hq.2
    exact hd.continuousAt.continuousWithinAt
  · intro q hq
    rw [interior_Ioo] at hq
    obtain ⟨d, hd0, hd⟩ := f_deriv_neg h2' hq.1 hq.2
    rw [hd.deriv]; exact hd0

/-- **(3)** Fixed-count error monotonicity: `Δ ↦ f_n(e^{-νΔ})` is strictly increasing. -/
theorem strictMonoOn_f_clock {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (fun Δ => f n (exp (-(ν * Δ)))) (Ioi 0) := by
  intro a ha b hb hab
  have qa := exp_clock (mul_pos hν ha)
  have qb := exp_clock (mul_pos hν hb)
  refine strictAntiOn_f hn qb qa ?_
  rw [exp_lt_exp, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left hab hν

#print axioms exists_root
#print axioms eq_rstar
#print axioms hasDerivAt_log_pihat_one
#print axioms monopoly_logDeriv_neg
#print axioms strictAntiOn_pihat_one
#print axioms Dx_reciprocal_root
#print axioms reciprocal_root_mem
#print axioms reciprocal_root_mem_two
#print axioms Theta_param
#print axioms hasDerivAt_Dx
#print axioms hasDerivAt_logThetaX
#print axioms H_eq_ratio
#print axioms H_partial_fraction
#print axioms H_at_top
#print axioms hasDerivAt_H
#print axioms H_deriv_lt_one
#print axioms two_Dderiv_gt_one
#print axioms Dderiv_poles
#print axioms duopoly_slope_gap
#print axioms log_Theta_param
#print axioms slope_gap
#print axioms f_eq_tsum
#print axioms strictMonoOn_f_clock

end DeltaCS
