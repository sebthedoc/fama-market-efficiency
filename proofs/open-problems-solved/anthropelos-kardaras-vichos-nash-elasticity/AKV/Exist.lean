import AKV.Real

/-!
PROOF.md, Step 3: if no trader satisfies (3.6), a non-extreme equilibrium exists.
-/

open Filter Topology Set

namespace AKV

/-- The smaller root of `s² - (1 + 2x) s + B x = 0`, with `x = d t`, `t = 1/T`. -/
noncomputable def root (B x : ℝ) : ℝ := 2*B*x/(1+2*x+√((1+2*x)^2-4*B*x))

lemma root_den {B x : ℝ} (hx : 0 ≤ x) : 0 < 1+2*x+√((1+2*x)^2-4*B*x) := by
  have := Real.sqrt_nonneg ((1+2*x)^2-4*B*x); linarith

lemma root_nonneg {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) : 0 ≤ root B x :=
  div_nonneg (by positivity) (root_den hx).le

lemma root_eq {B x : ℝ} (hx : 0 ≤ x) (h : 4*B*x ≤ (1+2*x)^2) :
    B*x = 2*x*root B x + root B x*(1-root B x) := by
  have hq := Real.sq_sqrt (sub_nonneg.mpr h)
  have hD := root_den (B := B) hx
  unfold root
  generalize √((1+2*x)^2-4*B*x) = q at *
  obtain ⟨r, hr⟩ : ∃ r, r = 2*B*x/(1+2*x+q) := ⟨_, rfl⟩
  rw [← hr]
  have h1 : r*(1+2*x+q) = 2*B*x := by rw [hr]; field_simp
  have h3 : r*2 = 1+2*x-q := mul_right_cancel₀ hD.ne' (by linear_combination 2*h1 + hq)
  have h4 : q = 1+2*x-2*r := by linarith
  rw [h4] at hq
  linear_combination hq/4

lemma root_cont {B : ℝ} : ContinuousOn (root B) (Ici 0) := by
  unfold root
  refine ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun x hx => (root_den hx).ne'

lemma root_zero (B : ℝ) : root B 0 = 0 := by simp [root]

/-- `root B x / x → B` as `x → 0`. -/
lemma root_eq_mul (B x : ℝ) : root B x = x*(2*B/(1+2*x+√((1+2*x)^2-4*B*x))) := by
  unfold root; ring

lemma disc_le_two {B x : ℝ} (hx : 0 ≤ x) (hB : B ≤ 2) : 4*B*x ≤ (1+2*x)^2 := by
  nlinarith [sq_nonneg (1-2*x), mul_le_mul_of_nonneg_right hB hx]

variable {I : Type*} [Fintype I] [DecidableEq I] {d B : I → ℝ}

/-- From a solution in `t = 1/T` to the system. -/
lemma sys_of {s : I → ℝ} {t : ℝ} (ht : 0 < t)
    (hE : ∀ k, ¬ Ext d B k) (h0 : ∀ i, 0 ≤ s i)
    (he : ∀ i, B i*(d i*t) = 2*(d i*t)*s i + s i*(1-s i)) (h1 : ∑ i, s i = 1) :
    Sys d B s (1/t) := by
  have e' : ∀ i, d i*B i = 2*d i*s i + 1/t*(s i*(1-s i)) := fun i => by
    field_simp; linear_combination he i
  have le1 : ∀ i, s i ≤ 1 := fun i => h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  refine ⟨by positivity, h0, fun i => lt_of_le_of_ne (le1 i) fun hi => hE i ?_, e', h1⟩
  have a := sum_split s i
  rw [h1, hi] at a
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h0 j).mp
    (by linarith : ∑ j ∈ Finset.univ.erase i, s j = 0)
  have z' : ∑ j ∈ Finset.univ.erase i, d j*B j = 0 := Finset.sum_eq_zero fun j hj => by
    rw [e' j, z j hj]; ring
  have b := e' i
  rw [hi] at b
  unfold Ext; rw [z']; linarith

/-- Step 3, all `B i ≤ 2`. -/
lemma step3_small (hd : ∀ i, 0 < d i) (hB : ∀ i, 0 ≤ B i) (hS : 2 < ∑ i, B i)
    (hE : ∀ k, ¬ Ext d B k) (h2 : ∀ i, B i ≤ 2) : ∃ s T, Sys d B s T := by
  have hc : ContinuousOn (fun t => ∑ i, root (B i) (d i*t)) (Ici 0) :=
    continuousOn_finsetSum _ fun i _ => root_cont.comp (by fun_prop)
      fun t ht => mul_nonneg (hd i).le ht
  -- a lower bound for the root: `B x ≤ (2x+1) s`
  have lb : ∀ i t, 0 ≤ t → B i*(d i*t) ≤ (2*(d i*t)+1)*root (B i) (d i*t) := fun i t ht => by
    have hx : 0 ≤ d i*t := mul_nonneg (hd i).le ht
    have := root_eq hx (disc_le_two hx (h2 i))
    nlinarith [sq_nonneg (root (B i) (d i*t))]
  have lim : Tendsto (fun t => ∑ i, B i*(d i*t)/(2*(d i*t)+1)) atTop (𝓝 (∑ i, B i/2)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : Tendsto (fun t => 2*(d i*t)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_id.const_mul_atTop (hd i)).const_mul_atTop two_pos)
    have h3 : Tendsto (fun t => B i/2 - B i/2*(2*(d i*t)+1)⁻¹) atTop (𝓝 (B i/2 - B i/2*0)) :=
      (h1.inv_tendsto_atTop.const_mul _).const_sub _
    rw [mul_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have : 0 < 2*(d i*t)+1 := by have := mul_nonneg (hd i).le ht; linarith
    rw [eq_div_iff this.ne', sub_mul, mul_assoc (B i/2), inv_mul_cancel₀ this.ne']; ring
  have big : 1 < ∑ i, B i/2 := by rw [← Finset.sum_div]; linarith
  obtain ⟨t, ht1, ht0⟩ := ((lim.eventually (lt_mem_nhds big)).and (eventually_gt_atTop 0)).exists
  have ht1' : 1 ≤ ∑ i, root (B i) (d i*t) := by
    refine ht1.le.trans (Finset.sum_le_sum fun i _ => ?_)
    have hx : 0 < d i*t := mul_pos (hd i) ht0
    rw [div_le_iff₀ (by positivity)]; linarith [lb i t ht0.le]
  obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc ht0.le (hc.mono Icc_subset_Ici_self)
    (show (1:ℝ) ∈ Icc _ _ from ⟨by simp [root_zero], ht1'⟩)
  simp only at hu1
  have u0 : 0 < u := lt_of_le_of_ne hu.1 fun h => by rw [← h] at hu1; simp [root_zero] at hu1
  exact ⟨_, _, sys_of u0 hE (fun i => root_nonneg (hB i) (mul_nonneg (hd i).le hu.1))
    (fun i => root_eq (mul_nonneg (hd i).le hu.1)
      (disc_le_two (mul_nonneg (hd i).le hu.1) (h2 i))) hu1⟩

/-- `w(B) = c - √(c² - 1)`, `c = B - 1`: the roots are real for `2x ≤ w(B)`. -/
noncomputable def ww (B : ℝ) : ℝ := (B-1) - √((B-1)^2-1)

lemma ww_facts {B : ℝ} (hB : 2 < B) : 0 < ww B ∧ ww B < 1 ∧ ww B^2 + 1 = 2*(B-1)*ww B := by
  have hq := Real.sq_sqrt (by nlinarith : 0 ≤ (B-1)^2-1)
  have hq0 : 0 < √((B-1)^2-1) := Real.sqrt_pos.mpr (by nlinarith)
  unfold ww
  generalize √((B-1)^2-1) = q at *
  refine ⟨by nlinarith, by nlinarith, by linear_combination hq⟩

lemma disc_ww {B x : ℝ} (hB : 2 < B) (hx : 0 ≤ x) (h : 2*x ≤ ww B) : 4*B*x ≤ (1+2*x)^2 := by
  obtain ⟨h0, h1, h2⟩ := ww_facts hB
  -- `(2x - w)(2x w - 1) ≥ 0`
  have a : 0 ≤ (ww B - 2*x)*(1 - 2*x*ww B) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith
  have b : (ww B - 2*x)*(1 - 2*x*ww B) = ww B*((1+2*x)^2 - 4*B*x) := by
    linear_combination -(2*x)*h2
  rw [b] at a
  linarith [nonneg_of_mul_nonneg_right a h0]

lemma tt_le {B s : ℝ} (hB : 2 < B) (h1 : s ≤ 1) : 2*(s*(1-s)/(B-2*s)) ≤ ww B := by
  obtain ⟨w0, w1, w2⟩ := ww_facts hB
  have hp : 0 < B-2*s := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [sq_nonneg (2*s-1-ww B)]

/-- Step 3, some `B i > 2`. -/
lemma step3_big (hd : ∀ i, 0 < d i) (hB : ∀ i, 0 ≤ B i) (hE : ∀ k, ¬ Ext d B k)
    (h2 : ∃ i, 2 < B i) : ∃ s T, Sys d B s T := by
  -- the index with the smallest range
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun i => 2 < B i).exists_min_image
    (fun i => ww (B i)/d i) (h2.imp fun i hi => by simpa using hi)
  have hk2 : 2 < B k := by simpa using hk
  have hmin' : ∀ j, 2 < B j → ww (B k)/d k ≤ ww (B j)/d j := fun j hj => hmin j (by simpa using hj)
  have dk := hd k
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun s => s*(1-s)/(B k-2*s)/d k := ⟨_, rfl⟩
  have t0 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ t s := fun s h0 h1 => by
    rw [ht]; exact div_nonneg (div_nonneg (mul_nonneg h0 (by linarith)) (by linarith)) dk.le
  have disc : ∀ j s, 0 ≤ s → s ≤ 1 → 4*B j*(d j*t s) ≤ (1+2*(d j*t s))^2 := by
    intro j s h0 h1
    have hx := mul_nonneg (hd j).le (t0 s h0 h1)
    rcases le_or_gt (B j) 2 with hj | hj
    · exact disc_le_two hx hj
    · refine disc_ww hj hx ?_
      have a1 := tt_le hk2 h1
      have a2 : 2*t s ≤ ww (B j)/d j := by
        refine le_trans ?_ (hmin' j hj)
        rw [ht, le_div_iff₀ dk]; simp only; field_simp; field_simp at a1; exact a1
      rw [le_div_iff₀ (hd j)] at a2; linarith
  -- `root` as a product: `h(s) = (1-s) * (-1 + ...)`
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun s => ∑ j ∈ Finset.univ.erase k,
      d j*(s/(B k-2*s)/d k)*(2*B j/(1+2*(d j*t s)+√((1+2*(d j*t s))^2-4*B j*(d j*t s)))) := ⟨_, rfl⟩
  have ctt : ContinuousOn t (Icc 0 1) := by
    rw [ht]
    exact (ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun s hs => by
      have := hs.2; exact (by linarith : 0 < B k-2*s).ne').div_const _
  have cR : ContinuousOn R (Icc 0 1) := by
    rw [hR]
    refine continuousOn_finsetSum _ fun j _ => ?_
    have p1 : ∀ s ∈ Icc (0:ℝ) 1, B k-2*s ≠ 0 := fun s hs => by
      have := hs.2; exact (by linarith : 0 < B k-2*s).ne'
    have p2 : ∀ s ∈ Icc (0:ℝ) 1, 1+2*(d j*t s)+√((1+2*(d j*t s))^2-4*B j*(d j*t s)) ≠ 0 :=
      fun s hs => (root_den (mul_nonneg (hd j).le (t0 s hs.1 hs.2))).ne'
    have n1 : ContinuousOn (fun s : ℝ => B k-2*s) (Icc 0 1) := by fun_prop
    have c1 : ContinuousOn (fun s : ℝ => d j*(s/(B k-2*s)/d k)) (Icc 0 1) :=
      continuousOn_const.mul ((continuousOn_id.div₀ n1 p1).div_const _)
    have n2 : ContinuousOn (fun s => d j*t s) (Icc 0 1) := continuousOn_const.mul ctt
    have n3 : ContinuousOn (fun s => 1+2*(d j*t s)) (Icc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul n2)
    have n4 : ContinuousOn (fun s => 1+2*(d j*t s)+√((1+2*(d j*t s))^2-4*B j*(d j*t s))) (Icc 0 1) :=
      n3.add ((n3.pow 2).sub (continuousOn_const.mul n2)).sqrt
    exact c1.mul (continuousOn_const.div₀ n4 p2)
  have R0 : R 0 = 0 := by rw [hR]; simp
  have R1 : 1 < R 1 := by
    have h1 := hE k
    unfold Ext at h1
    push Not at h1
    have e : R 1 = (∑ j ∈ Finset.univ.erase k, d j*B j)/(d k*(B k-2)) := by
      have tt : t 1 = 0 := by rw [ht]; simp
      rw [hR, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : 0 < B k - 2 := by linarith
      simp only [tt]
      norm_num
      field_simp
    rw [e, lt_div_iff₀ (mul_pos dk (by linarith))]; linarith
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc zero_le_one cR
    (show (1:ℝ) ∈ Icc _ _ from ⟨by rw [R0]; exact zero_le_one, R1.le⟩)
  have s0 : 0 < s := lt_of_le_of_ne hs.1 fun h => by rw [← h, R0] at hs1; exact zero_ne_one hs1
  have s1 : s < 1 := lt_of_le_of_ne hs.2 fun h => by rw [h] at hs1; linarith
  have hp : 0 < B k-2*s := by linarith
  have ts : 0 < t s := by
    rw [ht]; exact div_pos (div_pos (mul_pos s0 (by linarith)) hp) dk
  have hsum : ∑ j ∈ Finset.univ.erase k, root (B j) (d j*t s) = 1 - s := by
    have : ∑ j ∈ Finset.univ.erase k, root (B j) (d j*t s) = (1-s)*R s := by
      rw [hR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [root_eq_mul]
      have : d j*t s = (1-s)*(d j*(s/(B k-2*s)/d k)) := by rw [ht]; ring
      nth_rewrite 1 [this]; ring
    rw [this, hs1, mul_one]
  refine ⟨fun j => if j = k then s else root (B j) (d j*t s), _, sys_of ts hE ?_ ?_ ?_⟩
  · intro j
    by_cases hj : j = k
    · simp only [hj, ite_true]; exact hs.1
    · simp only [hj, ite_false]; exact root_nonneg (hB j) (mul_nonneg (hd j).le ts.le)
  · intro j
    by_cases hj : j = k
    · simp only [hj, ite_true]
      have e : d k*t s*(B k-2*s) = s*(1-s) := by
        rw [ht]; simp only
        have hp' := hp.ne'
        clear * - dk hp'
        generalize B k-2*s = D at *
        field_simp
      linear_combination e
    · simp only [hj, ite_false]
      exact root_eq (mul_nonneg (hd j).le ts.le) (disc j s hs.1 hs.2)
  · rw [sum_split _ k, Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj), hsum]
    simp

/-- **Step 3.** -/
theorem step3 (hd : ∀ i, 0 < d i) (hB : ∀ i, 0 ≤ B i) (hS : 2 < ∑ i, B i)
    (hE : ∀ k, ¬ Ext d B k) : ∃ s T, Sys d B s T := by
  by_cases h : ∃ i, 2 < B i
  · exact step3_big hd hB hE h
  · push Not at h; exact step3_small hd hB hS hE h

end AKV
