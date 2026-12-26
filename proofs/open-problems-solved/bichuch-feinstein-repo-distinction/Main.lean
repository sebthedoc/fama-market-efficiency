import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open MeasureTheory Set Finset Filter Topology

namespace Repo

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The model -/

/-- What the banks of `K` have sold up to "time" `t` when all sell at the same rate. -/
def volK (K : Finset ι) (s : ι → ℝ) (t : ℝ) : ℝ := ∑ i ∈ K, min (s i) t

/-- Proceeds of bank `i` in the limit order book setting. -/
noncomputable def revL (f : ℝ → ℝ) (s : ι → ℝ) (i : ι) : ℝ :=
  ∫ t in (0 : ℝ)..s i, f (volK univ s t)

/-- Average price of bank `i`, limit order book (LOB). -/
noncomputable def priceL (f : ℝ → ℝ) (s : ι → ℝ) (i : ι) : ℝ :=
  if s i = 0 then 1 else revL f s i / s i

noncomputable def avg (f : ℝ → ℝ) (S : ℝ) : ℝ := if S = 0 then 1 else (∫ x in (0 : ℝ)..S, f x) / S

/-- Average price of every bank, volume weighted (VWAP). -/
noncomputable def priceV (f : ℝ → ℝ) (s : ι → ℝ) (_ : ι) : ℝ := avg f (∑ j, s j)

/-- The constraints of (2.2) for bank `i` at the prices `q`, `p`. -/
def Feasible (a h p q x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ a ∧ x ≤ h / p ∧ (h - a * q) / (p - q) ≤ x

/-- The aim of (2.2): loss from selling and cost of borrowing. -/
noncomputable def cost (price : (ι → ℝ) → ι → ℝ) (r : ℝ) (h s : ι → ℝ) (i : ι) (x : ℝ) : ℝ :=
  x * (1 - price (Function.update s i x) i) + r * (h i - x * price (Function.update s i x) i)

/-- A clearing solution, (2.2) with (2.3): a bank with `h i ≥ a i * price` defaults and sells all;
every other bank solves (2.2) at the clearing prices. -/
structure Clearing (price : (ι → ℝ) → ι → ℝ) (g : ℝ → ℝ) (r : ℝ) (a h s : ι → ℝ) : Prop where
  mem : ∀ i, 0 ≤ s i ∧ s i ≤ a i
  default : ∀ i, a i * price s i ≤ h i → s i = a i
  feas : ∀ i, h i < a i * price s i → Feasible (a i) (h i) (price s i) (g (∑ j, s j)) (s i)
  opt : ∀ i, h i < a i * price s i → ∀ x,
    Feasible (a i) (h i) (price s i) (g (∑ j, s j)) x →
      cost price r h s i (s i) ≤ cost price r h s i x

/-- Bank `i` sells, and its proceeds leave a part of the shortfall, `h i - s i * price`, open. -/
def Both (price : (ι → ℝ) → ι → ℝ) (h s : ι → ℝ) (i : ι) : Prop :=
  0 < s i ∧ s i * price s i < h i

/-- The same, but only for a bank that does not default, so that the open part is a loan. -/
def BothLoan (price : (ι → ℝ) → ι → ℝ) (a h s : ι → ℝ) (i : ι) : Prop :=
  Both price h s i ∧ h i < a i * price s i

/-! ### All sales together give the integral of the book -/

lemma volK_cont (K : Finset ι) (s : ι → ℝ) : Continuous (volK K s) := by
  unfold volK; fun_prop

lemma min_right_deriv (c x : ℝ) :
    HasDerivWithinAt (fun t => min c t) (if x < c then 1 else 0) (Ici x) x := by
  by_cases h : x < c
  · rw [ite_eq_left h]
    have : (fun t => min c t) =ᶠ[𝓝 x] fun t => t := by
      filter_upwards [Iio_mem_nhds h] with t ht
      exact min_eq_right (le_of_lt ht)
    exact ((hasDerivAt_id x).congr_of_eventuallyEq this).hasDerivWithinAt
  · rw [ite_eq_right h]
    have h := not_lt.mp h
    exact (hasDerivWithinAt_const x (Ici x) c).congr
      (fun t ht => min_eq_left (h.trans ht)) (min_eq_left h)

lemma prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma total {f : ℝ → ℝ} (hf : Continuous f) (K : Finset ι) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∑ i ∈ K, ∫ t in (0 : ℝ)..s i, f (volK K s t) = ∫ x in (0 : ℝ)..∑ i ∈ K, s i, f x := by
  set T := ∑ i ∈ K, s i with hT
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => hs i
  have hle : ∀ i ∈ K, s i ≤ T := fun i hi => single_le_sum (fun j _ => hs j) hi
  have hfv : Continuous fun t => f (volK K s t) := hf.comp (volK_cont K s)
  let G : ℝ → ℝ := fun u => ∑ i ∈ K, (∫ t in (0 : ℝ)..min (s i) u, f (volK K s t))
    - ∫ x in (0 : ℝ)..volK K s u, f x
  have hd : ∀ u, HasDerivWithinAt G 0 (Ici u) u := by
    intro u
    have h1 : ∀ i ∈ K, HasDerivWithinAt (fun u => ∫ t in (0 : ℝ)..min (s i) u, f (volK K s t))
        (f (volK K s u) * (if u < s i then 1 else 0)) (Ici u) u := by
      intro i _
      have := (prim_deriv hfv (min (s i) u)).comp_hasDerivWithinAt u (min_right_deriv (s i) u)
      refine this.congr_deriv ?_
      by_cases h : u < s i
      · rw [min_eq_right h.le]
      · simp [h]
    have h2 : HasDerivWithinAt (volK K s) (∑ i ∈ K, if u < s i then (1 : ℝ) else 0) (Ici u) u := by
      unfold volK
      exact HasDerivWithinAt.fun_sum fun i _ => min_right_deriv (s i) u
    have h3 := (prim_deriv hf (volK K s u)).comp_hasDerivWithinAt u h2
    refine ((HasDerivWithinAt.fun_sum h1).sub h3).congr_deriv ?_
    rw [mul_sum, sub_self]
  have hc : ContinuousOn G (Icc 0 T) := by
    have c1 : ∀ {k : ℝ → ℝ}, Continuous k → Continuous fun u => ∫ x in (0 : ℝ)..u, k x :=
      fun hk => continuous_iff_continuousAt.mpr fun u => (prim_deriv hk u).continuousAt
    apply Continuous.continuousOn
    apply Continuous.sub
    · refine continuous_finsetSum _ fun i _ => ?_
      exact
        (c1 hfv).comp (continuous_const.min continuous_id)
    · exact (c1 hf).comp (volK_cont K s)
  have h0 := constant_of_has_deriv_right_zero hc (fun u _ => hd u) T (right_mem_Icc.mpr hT0)
  have g0 : G 0 = 0 := by
    have : ∀ i, min (s i) 0 = 0 := fun i => min_eq_right (hs i)
    simp [G, volK, this]
  have gT : G T = ∑ i ∈ K, (∫ t in (0 : ℝ)..s i, f (volK K s t)) - ∫ x in (0 : ℝ)..T, f x := by
    have e1 : volK K s T = T := by
      unfold volK; rw [hT]; exact sum_congr rfl fun i hi => min_eq_left (hT ▸ hle i hi)
    simp only [G, e1]
    congr 1
    exact sum_congr rfl fun i hi => by rw [min_eq_left (hle i hi)]
  rw [g0, gT] at h0
  linarith

/-! ### The average price -/

lemma avg_eq {f : ℝ → ℝ} (h0 : f 0 = 1) (S : ℝ) : avg f S = ∫ u in (0 : ℝ)..1, f (S * u) := by
  unfold avg
  by_cases h : S = 0
  · simp [h, h0]
  · rw [ite_eq_right h, intervalIntegral.integral_comp_mul_left _ h]
    simp [div_eq_inv_mul]

lemma avg_cont {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 1) : Continuous (avg f) := by
  have : avg f = fun S => ∫ u in (0 : ℝ)..1, f (S * u) := funext fun S => avg_eq h0 S
  rw [this]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

lemma avg_mul {f : ℝ → ℝ} (S : ℝ) : S * avg f S = ∫ x in (0 : ℝ)..S, f x := by
  unfold avg
  by_cases h : S = 0
  · simp [h]
  · rw [ite_eq_right h]; field_simp

lemma avg_lt {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (h0 : f 0 = 1)
    (hd : StrictAntiOn f (Icc 0 M)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ M) :
    avg f y < avg f x := by
  rw [avg_eq h0, avg_eq h0]
  have hlt : ∀ u ∈ Ioc (0 : ℝ) 1, f (y * u) < f (x * u) := fun u hu =>
    hd ⟨mul_nonneg hx hu.1.le, by nlinarith [hu.1, hu.2]⟩
      ⟨mul_nonneg (hx.trans hxy.le) hu.1.le, by nlinarith [hu.1, hu.2]⟩
      (mul_lt_mul_of_pos_right hxy hu.1)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
    (by fun_prop) (by fun_prop) (fun u hu => (hlt u hu).le)
    ⟨1, right_mem_Icc.mpr zero_le_one, hlt 1 (right_mem_Ioc.mpr one_pos)⟩

lemma prim_lt {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hp : ∀ x ∈ Icc 0 M, 0 < f x) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ M) :
    ∫ t in (0 : ℝ)..x, f t < ∫ t in (0 : ℝ)..y, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 x)
    (hf.intervalIntegrable x y)]
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable x y)
    (fun t ht => hp t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩) hxy
  linarith

/-! ### The conjecture -/

lemma mul_priceL (f : ℝ → ℝ) (s : ι → ℝ) (i : ι) : s i * priceL f s i = revL f s i := by
  unfold priceL
  by_cases h : s i = 0
  · simp [h, revL]
  · rw [ite_eq_right h]; field_simp

lemma cost_L (f : ℝ → ℝ) (r : ℝ) (h s : ι → ℝ) (i : ι) (x : ℝ) :
    cost (priceL f) r h s i x = x - (1 + r) * revL f (Function.update s i x) i + r * h i := by
  have := mul_priceL f (Function.update s i x) i
  rw [Function.update_self] at this
  unfold cost
  linear_combination -(1 + r) * this

lemma cost_V (f : ℝ → ℝ) (r : ℝ) (h s : ι → ℝ) (i : ι) (x : ℝ) :
    cost (priceV f) r h s i x = x * (1 - (1 + r) * avg f (∑ j, s j - s i + x)) + r * h i := by
  have : ∑ j, Function.update s i x j = ∑ j, s j - s i + x := by
    rw [sum_update_of_mem (mem_univ i), ← sum_sdiff (subset_univ {i}) (f := s), sum_singleton]
    ring
  unfold cost priceV
  rw [this]; ring

/-- In the limit order book setting every bank sells something, since the first unit brings 1. -/
lemma sells {f g : ℝ → ℝ} {r : ℝ} {a h s : ι → ℝ} (hf : Continuous f) (h0 : f 0 = 1) (hr : 0 < r)
    (ha : ∀ i, 0 < a i) (hh : ∀ i, 0 < h i) (hc : Clearing (priceL f) g r a h s) (i : ι) :
    0 < s i := by
  rcases (hc.mem i).1.lt_or_eq with hpos | hz
  · exact hpos
  exfalso
  have hz : s i = 0 := hz.symm
  have hp : priceL f s i = 1 := by simp [priceL, hz]
  rcases le_or_gt (a i * priceL f s i) (h i) with hd | hd
  · have := hc.default i hd; have := ha i; linarith
  obtain ⟨-, -, -, hlow⟩ := hc.feas i hd
  rw [hz] at hlow
  -- a price above `1/(1+r)` near zero
  obtain ⟨c, hc1, hc2⟩ : ∃ c, 1 / (1 + r) < c ∧ c < 1 :=
    exists_between (by rw [div_lt_one (by linarith)]; linarith)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), c < f x := hf.continuousAt.eventually (by
    rw [h0]; exact Ioi_mem_nhds hc2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let m : ℝ := Fintype.card ι + 1
  have hm : 0 < m := by positivity
  let x := min (min (h i) (a i)) (δ / 2 / m)
  have hx : 0 < x := lt_min (lt_min (hh i) (ha i)) (by positivity)
  have hx1 : x ≤ h i := (min_le_left _ _).trans (min_le_left _ _)
  have hx2 : x ≤ a i := (min_le_left _ _).trans (min_le_right _ _)
  have hx3 : m * x ≤ δ / 2 := by
    have := (min_le_right (min (h i) (a i)) (δ / 2 / m) : x ≤ _)
    rw [le_div_iff₀ hm] at this; linarith
  have key := hc.opt i hd x ⟨hx.le, hx2, by rw [hp]; simpa using hx1, hlow.trans hx.le⟩
  rw [cost_L, cost_L] at key
  have e0 : revL f (Function.update s i (s i)) i = 0 := by simp [revL, hz]
  rw [e0, hz] at key
  have hs : ∀ j, 0 ≤ Function.update s i x j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [hx.le]
    · rw [Function.update_of_ne hj]; exact (hc.mem j).1
  have hrev : c * x ≤ revL f (Function.update s i x) i := by
    unfold revL
    rw [Function.update_self]
    have : ∫ _ in (0 : ℝ)..x, c = c * x := by simp [mul_comm]
    rw [← this]
    refine intervalIntegral.integral_mono_on hx.le (by simp)
      ((hf.comp (volK_cont _ _)).intervalIntegrable _ _) fun t ht => ?_
    have h1 : 0 ≤ volK univ (Function.update s i x) t :=
      sum_nonneg fun j _ => le_min (hs j) ht.1
    have h2 : volK univ (Function.update s i x) t ≤ m * x := by
      calc volK univ (Function.update s i x) t ≤ ∑ _j : ι, x :=
            sum_le_sum fun j _ => (min_le_right _ _).trans ht.2
        _ = Fintype.card ι * x := by simp
        _ ≤ m * x := by simp only [m]; nlinarith
    exact (hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]; linarith)).le
  rw [div_lt_iff₀ (by linarith)] at hc1
  nlinarith [mul_lt_mul_of_pos_right hc1 hx, mul_le_mul_of_nonneg_left hrev (by linarith : 0 ≤ 1 + r)]

/-- If no bank sells and leaves a part open, every selling bank raises exactly its shortfall. -/
lemma exact_of_not_both {price : (ι → ℝ) → ι → ℝ} {g : ℝ → ℝ} {r : ℝ} {a h s : ι → ℝ}
    (hc : Clearing price g r a h s) (hpos : ∀ i, 0 < price s i) (i : ι) (hs : 0 < s i)
    (hb : ¬ Both price h s i) : s i * price s i = h i := by
  have h1 : h i ≤ s i * price s i := not_lt.mp fun h => hb ⟨hs, h⟩
  refine le_antisymm ?_ h1
  rcases le_or_gt (a i * price s i) (h i) with hd | hd
  · rw [hc.default i hd]; exact hd
  · have := (hc.feas i hd).2.2.1
    rwa [le_div_iff₀ (hpos i)] at this

/-- **The conjecture of Bichuch and Feinstein holds for every repo rate `r > 0`.** If the total
sales under VWAP and LOB differ, for any clearing solution of each, then in one of the two some bank
both sells and has a part of its shortfall left open. -/
theorem conjecture {f g : ℝ → ℝ} {M r : ℝ} {a h s s' : ι → ℝ}
    (hf : Continuous f) (h0 : f 0 = 1) (hfp : ∀ x ∈ Icc 0 M, 0 < f x)
    (hfd : StrictAntiOn f (Icc 0 M)) (hM : ∑ i, a i ≤ M) (hgp : ∀ x ∈ Icc 0 M, 0 < g x)
    (hgV : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ a i) → ∀ i, g (∑ j, t j) < priceV f t i)
    (hgL : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ a i) → ∀ i, g (∑ j, t j) < priceL f t i)
    (hr : 0 < r) (ha : ∀ i, 0 < a i) (hh : ∀ i, 0 < h i)
    (hV : Clearing (priceV f) g r a h s') (hL : Clearing (priceL f) g r a h s)
    (hne : ∑ i, s' i ≠ ∑ i, s i) :
    (∃ i, Both (priceV f) h s' i) ∨ ∃ i, Both (priceL f) h s i := by
  by_contra hno
  rw [not_or, not_exists, not_exists] at hno
  obtain ⟨nV, nL⟩ := hno
  have rng : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ a i) → ∑ j, t j ∈ Icc 0 M := fun t ht =>
    ⟨sum_nonneg fun i _ => (ht i).1, (sum_le_sum fun i _ => (ht i).2).trans hM⟩
  have pL : ∀ i, 0 < priceL f s i := fun i => (hgp _ (rng s hL.mem)).trans (hgL s hL.mem i)
  have hspos := sells hf h0 hr ha hh hL
  have eL : ∀ i, revL f s i = h i := fun i => by
    rw [← mul_priceL]; exact exact_of_not_both hL pL i (hspos i) (nL i)
  set S' := ∑ j, s' j with hS'
  set p := avg f S' with hpdef
  have hqp : ∀ i : ι, g S' < p := fun i => hgV s' hV.mem i
  have hq0 : 0 < g S' := hgp _ (rng s' hV.mem)
  have pV : ∀ i, 0 < priceV f s' i := fun i => hq0.trans (hqp i)
  have eV : ∀ i, 0 < s' i → s' i * p = h i := fun i hi =>
    exact_of_not_both hV pV i hi (nV i)
  by_cases hall : ∀ i, 0 < s' i
  · -- everybody raises the shortfall in full in both settings
    have t1 := total hf univ s fun i => (hL.mem i).1
    have t2 : ∑ i, s' i * p = ∫ x in (0 : ℝ)..S', f x := by rw [← sum_mul, ← hS', avg_mul]
    have t3 : ∫ x in (0 : ℝ)..S', f x = ∫ x in (0 : ℝ)..∑ i, s i, f x := by
      rw [← t2, ← t1]
      exact sum_congr rfl fun i _ => (eV i (hall i)).trans (eL i).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd t3 (prim_lt hf hfp (rng s' hV.mem).1 hlt (rng s hL.mem).2).ne
    · exact absurd t3.symm (prim_lt hf hfp (rng s hL.mem).1 hlt (rng s' hV.mem).2).ne
  -- some bank `j` sells nothing under VWAP
  obtain ⟨j, hj⟩ := not_forall.mp hall
  have hj : s' j = 0 := le_antisymm (not_lt.mp hj) (hV.mem j).1
  have hjd : h j < a j * priceV f s' j := by
    by_contra hd
    have := hV.default j (not_lt.mp hd); have := ha j; linarith
  have hp1 : (1 + r) * p ≤ 1 := by
    by_contra hbig
    have hbig := not_le.mp hbig
    have hcont : Continuous fun x => (1 + r) * avg f (S' + x) :=
      continuous_const.mul ((avg_cont hf h0).comp (continuous_const.add continuous_id))
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 1 < (1 + r) * avg f (S' + x) :=
      hcont.continuousAt.eventually (by
        have e : (1 + r) * avg f (S' + 0) = (1 + r) * p := by rw [add_zero]
        show ∀ᶠ y in 𝓝 ((1 + r) * avg f (S' + 0)), 1 < y
        rw [e]; exact Ioi_mem_nhds hbig)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let x := min (min (h j / p) (a j)) (δ / 2)
    have hppos : 0 < p := pV j
    have hx : 0 < x := lt_min (lt_min (div_pos (hh j) hppos) (ha j)) (by positivity)
    have hlow := (hV.feas j hjd).2.2.2
    rw [hj] at hlow
    have key := hV.opt j hjd x ⟨hx.le, (min_le_left _ _).trans (min_le_right _ _),
      (min_le_left _ _).trans (min_le_left _ _), hlow.trans hx.le⟩
    rw [cost_V, cost_V, hj] at key
    have := hball (y := x) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      exact (min_le_right _ _).trans_lt (by linarith))
    rw [← hS', sub_zero] at key
    nlinarith [mul_pos hx (sub_pos.mpr this)]
  -- every bank that sells under VWAP must sell all it has
  have hK : ∀ k, 0 < s' k → s' k = a k := by
    intro k hk
    rcases le_or_gt (a k * priceV f s' k) (h k) with hd | hd
    · exact hV.default k hd
    exfalso
    have hd' : h k < a k * p := hd
    have hek := eV k hk
    have hka : s' k < a k := by
      have hppos : 0 < p := pV k
      by_contra hcon
      nlinarith [not_lt.mp hcon]
    set l := (h k - a k * g S') / (p - g S') with hl
    have hlk : l < s' k := by
      rw [hl, div_lt_iff₀ (sub_pos.mpr (hqp k))]
      nlinarith [mul_pos hq0 (sub_pos.mpr hka)]
    let x := (max l 0 + s' k) / 2
    have hm : max l 0 < s' k := max_lt hlk hk
    have hx1 : x < s' k := by simp only [x]; linarith
    have hx0 : 0 < x := by have := le_max_right l 0; simp only [x]; linarith
    have hxl : l ≤ x := by have := le_max_left l 0; simp only [x]; linarith
    have key := hV.opt k hd x ⟨hx0.le, (hx1.trans hka).le, by
      rw [le_div_iff₀ (pV k)]
      calc x * p ≤ s' k * p := mul_le_mul_of_nonneg_right hx1.le (pV k).le
        _ = h k := hek, hxl⟩
    rw [cost_V, cost_V, ← hS'] at key
    have hsum : s' k ≤ S' := single_le_sum (fun j _ => (hV.mem j).1) (mem_univ k)
    have hP : p < avg f (S' - s' k + x) :=
      avg_lt hf h0 hfd (by linarith) (by linarith) (rng s' hV.mem).2
    have e : S' - s' k + s' k = S' := by ring
    rw [e, ← hpdef] at key
    have h1 : 0 < x * ((1 + r) * (avg f (S' - s' k + x) - p)) :=
      mul_pos hx0 (mul_pos (by linarith) (sub_pos.mpr hP))
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1.le) (sub_nonneg.mpr hp1)]
  -- compare with what the same banks raise in the order book
  let K : Finset ι := univ.filter fun k => 0 < s' k
  have hKS : ∑ k ∈ K, s' k = S' := by
    rw [hS']
    refine sum_subset (subset_univ K) fun k _ hk => ?_
    have : ¬ 0 < s' k := fun h => hk (by simp [K, h])
    exact le_antisymm (not_lt.mp this) (hV.mem k).1
  have hKne : K.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hK0
    rw [hK0, sum_empty] at hKS
    have : p = 1 := by rw [hpdef, ← hKS]; simp [avg]
    rw [this] at hp1; linarith
  have jK : j ∉ K := by simp [K, hj]
  have c1 : ∑ k ∈ K, revL f s k = ∫ x in (0 : ℝ)..S', f x := by
    rw [← avg_mul, ← hKS, sum_mul, hKS]
    exact sum_congr rfl fun k hk => (eL k).trans (eV k (by simpa [K] using hk)).symm
  have c2 : ∑ k ∈ K, revL f s k < ∑ k ∈ K, ∫ t in (0 : ℝ)..s k, f (volK K s t) := by
    refine sum_lt_sum_of_nonempty hKne fun k _ => ?_
    have hlt : ∀ t ∈ Ioc 0 (s k), f (volK univ s t) < f (volK K s t) := by
      intro t ht
      have m0 : ∀ i, 0 ≤ min (s i) t := fun i => le_min (hspos i).le ht.1.le
      have hv : volK K s t < volK univ s t := by
        unfold volK
        exact sum_lt_sum_of_subset (subset_univ K) (mem_univ j) jK (lt_min (hspos j) ht.1)
          fun i _ _ => m0 i
      have hu : volK univ s t ≤ M :=
        (sum_le_sum fun i _ => min_le_left _ _).trans (rng s hL.mem).2
      exact hfd ⟨sum_nonneg fun i _ => m0 i, hv.le.trans hu⟩
        ⟨sum_nonneg fun i _ => m0 i, hu⟩ hv
    have cU := hf.comp (volK_cont univ s)
    have cK := hf.comp (volK_cont K s)
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (hspos k)
      cU.continuousOn cK.continuousOn (fun t ht => (hlt t ht).le)
      ⟨s k, right_mem_Icc.mpr (hspos k).le, hlt _ (right_mem_Ioc.mpr (hspos k))⟩
  rw [total hf K s fun i => (hL.mem i).1, c1] at c2
  have c3 : ∑ k ∈ K, s k ≤ S' := by
    rw [← hKS]
    exact sum_le_sum fun k hk => by rw [hK k (by simpa [K] using hk)]; exact (hL.mem k).2
  rcases c3.lt_or_eq with hlt | heq
  · exact absurd c2 (prim_lt hf hfp (sum_nonneg fun i _ => (hL.mem i).1) hlt
      (rng s' hV.mem).2).le.not_gt
  · rw [heq] at c2; exact lt_irrefl _ c2

/-- **The conjecture with "borrowing" in the strict sense, for solvent banks.** If every bank can
always cover its shortfall by selling all it has (Definition 3.5: the average prices are lowest when
all sell all), the bank named by the theorem does not default, so its open part is a loan. -/
theorem conjecture_solvent {f g : ℝ → ℝ} {M r : ℝ} {a h s s' : ι → ℝ}
    (hf : Continuous f) (h0 : f 0 = 1) (hfp : ∀ x ∈ Icc 0 M, 0 < f x)
    (hfd : StrictAntiOn f (Icc 0 M)) (hM : ∑ i, a i ≤ M) (hgp : ∀ x ∈ Icc 0 M, 0 < g x)
    (hgV : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ a i) → ∀ i, g (∑ j, t j) < priceV f t i)
    (hgL : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ a i) → ∀ i, g (∑ j, t j) < priceL f t i)
    (hr : 0 < r) (ha : ∀ i, 0 < a i) (hh : ∀ i, 0 < h i)
    (solvV : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ a i) → ∀ i, h i ≤ a i * priceV f t i)
    (solvL : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ a i) → ∀ i, h i ≤ a i * priceL f t i)
    (hV : Clearing (priceV f) g r a h s') (hL : Clearing (priceL f) g r a h s)
    (hne : ∑ i, s' i ≠ ∑ i, s i) :
    (∃ i, BothLoan (priceV f) a h s' i) ∨ ∃ i, BothLoan (priceL f) a h s i := by
  have up : ∀ {price : (ι → ℝ) → ι → ℝ} {t : ι → ℝ}, Clearing price g r a h t →
      (∀ i, h i ≤ a i * price t i) → ∀ i, Both price h t i → BothLoan price a h t i := by
    intro price t hc hs i hb
    refine ⟨hb, lt_of_not_ge fun hd => ?_⟩
    have h2 := hb.2
    rw [hc.default i hd] at h2
    exact absurd (hs i) (not_le.mpr h2)
  rcases conjecture hf h0 hfp hfd hM hgp hgV hgL hr ha hh hV hL hne with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, up hV (solvV s' hV.mem) i hi⟩
  · exact Or.inr ⟨i, up hL (solvL s hL.mem) i hi⟩

/-! ### The limit order book price as printed in the paper -/

/-- The order statistics `s_[0] = 0 ≤ s_[1] ≤ ... ≤ s_[n]` of a sorted vector. -/
def ord {n : ℕ} (s : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => if h : j < n then s ⟨j, h⟩ else 0

/-- `∑_{l=1}^{j} (n - (l-1)) (s_[l] - s_[l-1])`. -/
def lim {n : ℕ} (s : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range j, ((n : ℝ) - l) * (ord s (l + 1) - ord s l)

lemma vol_step {n : ℕ} (s : Fin n → ℝ) (h0 : ∀ i, 0 ≤ s i) (hm : Monotone s) (j : ℕ) (hj : j < n)
    {t : ℝ} (h1 : ord s j ≤ t) (h2 : t ≤ ord s (j + 1)) :
    volK univ s t = volK univ s (ord s j) + ((n : ℝ) - j) * (t - ord s j) := by
  have e : ∀ i : Fin n, min (s i) t
      = min (s i) (ord s j) + (if i.val < j then 0 else t - ord s j) := by
    intro i
    have h2' : t ≤ s ⟨j, hj⟩ := by simpa [ord, hj] using h2
    by_cases hi : i.val < j
    · have : s i ≤ ord s j := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        have hmn : m < n := by omega
        simp only [ord, hmn, dite_true]
        exact hm (by rw [Fin.le_def]; simp; omega)
      rw [min_eq_left (this.trans h1), min_eq_left this]; simp [hi]
    · have : t ≤ s i := h2'.trans (hm (by rw [Fin.le_def]; simp; omega))
      rw [min_eq_right this, min_eq_right (h1.trans this)]; simp [hi]
  unfold volK
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then (0 : ℝ) else t - ord s j) n]
  generalize t - ord s j = c
  clear e h1 h2 hm h0 s
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show j + m + 1 = j + (m + 1) by ring, sum_range_add,
    sum_congr rfl (g := fun _ => (0 : ℝ)) (fun i hi => by simp [Finset.mem_range.mp hi])]
  simp

lemma ord_mono {n : ℕ} (s : Fin n → ℝ) (h0 : ∀ i, 0 ≤ s i) (hm : Monotone s) (j : ℕ) (hj : j < n) :
    ord s j ≤ ord s (j + 1) := by
  cases j with
  | zero => simpa [ord, hj] using h0 _
  | succ m =>
    have : m < n := by omega
    simp only [ord, hj, this, dite_true]
    exact hm (by rw [Fin.le_def]; simp)

lemma vol_ord {n : ℕ} (s : Fin n → ℝ) (h0 : ∀ i, 0 ≤ s i) (hm : Monotone s) (j : ℕ) (hj : j ≤ n) :
    volK univ s (ord s j) = lim s j := by
  induction j with
  | zero => simp [volK, ord, lim, h0]
  | succ m ih =>
    rw [vol_step s h0 hm m hj (ord_mono s h0 hm m hj) le_rfl, ih (by omega)]
    simp [lim, sum_range_succ]

/-- For sales in increasing order, `revL` is the sum printed in the paper (Section 3, p. 8). -/
theorem revL_printed {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (s : Fin n → ℝ) (h0 : ∀ i, 0 ≤ s i)
    (hm : Monotone s) (k : Fin n) :
    revL f s k = ∑ j ∈ Finset.range (k.val + 1),
      1 / ((n : ℝ) - j) * ∫ x in lim s j..lim s (j + 1), f x := by
  have cU : Continuous fun t => f (volK univ s t) := hf.comp (volK_cont univ s)
  have main : ∀ m ≤ n, ∫ t in (0 : ℝ)..ord s m, f (volK univ s t)
      = ∑ j ∈ Finset.range m, 1 / ((n : ℝ) - j) * ∫ x in lim s j..lim s (j + 1), f x := by
    intro m
    induction m with
    | zero => simp [ord]
    | succ j ih =>
      intro hj
      have hj' : j < n := hj
      rw [sum_range_succ, ← ih (by omega), ← intervalIntegral.integral_add_adjacent_intervals
        (cU.intervalIntegrable 0 (ord s j)) (cU.intervalIntegrable _ _)]
      congr 1
      have hc : (n : ℝ) - j ≠ 0 := by
        have : (j : ℝ) < n := by exact_mod_cast hj'
        linarith
      have hle := ord_mono s h0 hm j hj'
      have e : ∫ t in ord s j..ord s (j + 1), f (volK univ s t)
          = ∫ t in ord s j..ord s (j + 1),
              f (((n : ℝ) - j) * t + (lim s j - ((n : ℝ) - j) * ord s j)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hle] at ht
        show f _ = f _
        rw [vol_step s h0 hm j hj' ht.1 ht.2, vol_ord s h0 hm j hj'.le]
        congr 1; ring
      have b : ((n : ℝ) - j) * ord s (j + 1) + (lim s j - ((n : ℝ) - j) * ord s j)
          = lim s (j + 1) := by simp [lim, sum_range_succ]; ring
      rw [e, intervalIntegral.integral_comp_mul_add _ hc, b, smul_eq_mul, one_div]
      congr 2; ring
  have := main (k.val + 1) k.isLt
  simpa [revL, ord] using this

/-! ### With a defaulting bank whose gap is not a loan, the totals can differ -/

noncomputable def cf (x : ℝ) : ℝ := 1 - x / 250
noncomputable def cg (x : ℝ) : ℝ := 1 / 4 - x / 1000
noncomputable def ca : Fin 2 → ℝ := ![1, 100]
noncomputable def ch : Fin 2 → ℝ := ![0.89676, 101]

lemma cf_cont : Continuous cf := by unfold cf; fun_prop

lemma cf_int (S : ℝ) : ∫ x in (0 : ℝ)..S, cf x = S - S ^ 2 / 500 := by
  have : ∀ x ∈ uIcc 0 S, HasDerivAt (fun x : ℝ => x - x ^ 2 / 500) (cf x) x := by
    intro x _
    have := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 500)
    refine this.congr_deriv ?_
    unfold cf; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (cf_cont.intervalIntegrable _ _)]
  simp

lemma cavg (S : ℝ) : avg cf S = 1 - S / 500 := by
  unfold avg
  by_cases h : S = 0
  · simp [h]
  · rw [ite_eq_right h, cf_int]; field_simp

/-- The market volume seen by bank `i` before it is done does not depend on its own order. -/
lemma revL_update {f : ℝ → ℝ} (s : ι → ℝ) (i : ι) {x : ℝ} (hx : 0 ≤ x) :
    revL f (Function.update s i x) i = ∫ t in (0 : ℝ)..x, f (volK (univ.erase i) s t + t) := by
  unfold revL
  rw [Function.update_self]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx] at ht
  show f _ = f _
  congr 1
  unfold volK
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self, min_eq_right ht.2]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Assumptions 2.1 (3), (4) of the paper for one of the two price rules. -/
structure Assumption21 (price : (ι → ℝ) → ι → ℝ) (g : ℝ → ℝ) (M : ℝ) (a : ι → ℝ) : Prop where
  cont : ContinuousOn g (Icc 0 M)
  convex : ConvexOn ℝ (Icc 0 M) g
  anti : StrictAntiOn g (Icc 0 M)
  range : ∀ x ∈ Icc 0 M, 0 < g x ∧ g x ≤ 1
  below : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ a i) → ∀ i, g (∑ j, s j) < price s i
  cash : ∀ s : ι → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ a i) → ∀ i,
    StrictMonoOn (fun x => x * price (Function.update s i x) i
      + (a i - x) * g (∑ j, Function.update s i x j)) (Icc 0 (a i))

/-- Assumption 3.1 of the paper on the density of the order book. -/
structure Assumption31 (f : ℝ → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  one : f 0 = 1
  anti : StrictAntiOn f (Icc 0 M)
  range : ∀ x ∈ Icc 0 M, 0 < f x ∧ f x ≤ 1
  deriv_neg : ∀ x ∈ Icc 0 M, deriv f x ≤ 0
  deriv_mono : MonotoneOn (deriv f) (Icc 0 M)

lemma cf_ass : Assumption31 cf 101 := by
  have hd : ∀ x, deriv cf x = -(1 / 250) := fun x => by
    have : HasDerivAt cf (-(1 / 250)) x := by
      have := ((hasDerivAt_id x).div_const 250).const_sub 1
      exact this
    exact this.deriv
  refine ⟨by unfold cf; fun_prop, by simp [cf], fun x _ y _ h => ?_, fun x hx => ?_,
    fun x _ => by rw [hd]; norm_num, fun x _ y _ _ => by rw [hd, hd]⟩
  · unfold cf; linarith
  · unfold cf; constructor <;> linarith [hx.1, hx.2]

lemma sum_rng {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ ca i) :
    0 ≤ ∑ j, s j ∧ ∑ j, s j ≤ 101 := by
  have h0 := hs 0; have h1 := hs 1
  simp [ca] at h0 h1
  rw [Fin.sum_univ_two]; constructor <;> linarith

lemma upd_mem {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ ca i) {i : Fin 2} {x : ℝ}
    (hx : x ∈ Icc 0 (ca i)) : ∀ j, 0 ≤ Function.update s i x j ∧ Function.update s i x j ≤ ca j := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hx
  · rw [Function.update_of_ne h]; exact hs j

lemma upd_sum (s : ι → ℝ) (i : ι) (x : ℝ) :
    ∑ j, Function.update s i x j = ∑ j, s j - s i + x := by
  rw [sum_update_of_mem (mem_univ i), ← sum_sdiff (subset_univ {i}) (f := s), sum_singleton]
  ring

lemma ca_le (i : Fin 2) : ca i ≤ 100 := by fin_cases i <;> simp [ca]

/-- If proceeds grow at least at the rate 0.59, assumption 2.1 (4) holds. -/
lemma cash_of {price : (Fin 2 → ℝ) → Fin 2 → ℝ} {s : Fin 2 → ℝ}
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ ca i) (i : Fin 2)
    (hp : ∀ x ∈ Icc 0 (ca i), ∀ y ∈ Icc 0 (ca i), x < y →
      0.59 * (y - x) ≤ y * price (Function.update s i y) i - x * price (Function.update s i x) i) :
    StrictMonoOn (fun x => x * price (Function.update s i x) i
      + (ca i - x) * cg (∑ j, Function.update s i x j)) (Icc 0 (ca i)) := by
  intro x hx y hy hxy
  have h1 := hp x hx y hy hxy
  have h2 := ca_le i
  have h3 := sum_rng (upd_mem hs hx)
  simp only
  rw [upd_sum] at h3
  rw [upd_sum, upd_sum]
  unfold cg
  set R := ∑ j, s j - s i
  have hd : 0 < y - x := sub_pos.mpr hxy
  nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hy.2), mul_nonneg hd.le h3.1,
    mul_nonneg hd.le (by linarith [hy.1] : 0 ≤ 100 - (ca i - y)), hx.1, hy.2]

lemma revL_lower {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ ca i) (i : Fin 2) :
    0.59 * s i ≤ revL cf s i := by
  unfold revL
  have : ∫ _ in (0 : ℝ)..s i, (0.59 : ℝ) = 0.59 * s i := by simp [mul_comm]
  rw [← this]
  refine intervalIntegral.integral_mono_on (hs i).1 (by simp)
    ((cf_cont.comp (volK_cont _ _)).intervalIntegrable _ _) fun t ht => ?_
  have : volK univ s t ≤ ∑ j, s j := sum_le_sum fun j _ => min_le_left _ _
  have := (sum_rng hs).2
  show (0.59 : ℝ) ≤ 1 - volK univ s t / 250
  linarith

lemma priceL_lower {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ ca i) (i : Fin 2) :
    0.59 ≤ priceL cf s i := by
  unfold priceL
  by_cases h : s i = 0
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h, le_div_iff₀ (lt_of_le_of_ne (hs i).1 (Ne.symm h))]
    exact revL_lower hs i

lemma cg_common : ContinuousOn cg (Icc 0 101) ∧ ConvexOn ℝ (Icc 0 101) cg ∧
    StrictAntiOn cg (Icc 0 101) ∧ ∀ x ∈ Icc (0 : ℝ) 101, 0 < cg x ∧ cg x ≤ 1 := by
  refine ⟨by unfold cg; fun_prop, ⟨convex_Icc _ _, fun x _ y _ p q _ _ hpq => ?_⟩,
    fun x _ y _ h => by unfold cg; linarith, fun x hx => ?_⟩
  · unfold cg; simp only [smul_eq_mul]; apply le_of_eq; linear_combination (1 / 4 : ℝ) * (-hpq)
  · unfold cg; constructor <;> linarith [hx.1, hx.2]

lemma assV : Assumption21 (priceV cf) cg 101 ca := by
  obtain ⟨h1, h2, h3, h4⟩ := cg_common
  refine ⟨h1, h2, h3, h4, fun s hs i => ?_, fun s hs i => cash_of hs i fun x hx y hy hxy => ?_⟩
  · have := sum_rng hs
    unfold priceV; rw [cavg]; unfold cg; linarith
  · unfold priceV
    rw [cavg, cavg, upd_sum, upd_sum]
    have a1 := sum_rng (upd_mem hs hy)
    have a0 := sum_rng (upd_mem hs (i := i) ⟨le_rfl, hx.1.trans hx.2⟩)
    rw [upd_sum] at a1 a0
    set R := ∑ j, s j - s i
    have hd : 0 < y - x := sub_pos.mpr hxy
    nlinarith [mul_nonneg hd.le (by linarith [a1.2, a0.1] : 0 ≤ 202 - (R + x + y) + 0 * R)]

lemma assL : Assumption21 (priceL cf) cg 101 ca := by
  obtain ⟨h1, h2, h3, h4⟩ := cg_common
  refine ⟨h1, h2, h3, h4, fun s hs i => ?_, fun s hs i => cash_of hs i fun x hx y hy hxy => ?_⟩
  · have := sum_rng hs; have := priceL_lower hs i
    unfold cg; linarith
  · have ex := mul_priceL cf (Function.update s i x) i
    have ey := mul_priceL cf (Function.update s i y) i
    rw [Function.update_self, revL_update s i hx.1] at ex
    rw [Function.update_self, revL_update s i hy.1] at ey
    have cW : Continuous fun t => cf (volK (univ.erase i) s t + t) :=
      cf_cont.comp ((volK_cont _ _).add continuous_id)
    rw [ex, ey, intervalIntegral.integral_interval_sub_left (cW.intervalIntegrable _ _)
      (cW.intervalIntegrable _ _)]
    have : ∫ _ in x..y, (0.59 : ℝ) = 0.59 * (y - x) := by simp [mul_comm]
    rw [← this]
    refine intervalIntegral.integral_mono_on hxy.le (by simp) (cW.intervalIntegrable _ _)
      fun t ht => ?_
    have b1 : volK (univ.erase i) s t ≤ ∑ j ∈ univ.erase i, s j :=
      sum_le_sum fun j _ => min_le_left _ _
    have b2 : ∑ j ∈ univ.erase i, s j = ∑ j, s j - s i := by
      rw [← sum_erase_add _ _ (mem_univ i)]; ring
    have b3 := (sum_rng (upd_mem hs hy)).2
    rw [upd_sum] at b3
    show (0.59 : ℝ) ≤ 1 - (volK (univ.erase i) s t + t) / 250
    linarith [ht.2]

lemma priceL_le {s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ ca i) (i : Fin 2) :
    priceL cf s i ≤ 1 := by
  unfold priceL
  by_cases h : s i = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, div_le_one (lt_of_le_of_ne (hs i).1 (Ne.symm h))]
    unfold revL
    have : ∫ _ in (0 : ℝ)..s i, (1 : ℝ) = s i := by simp
    conv_rhs => rw [← this]
    refine intervalIntegral.integral_mono_on (hs i).1
      ((cf_cont.comp (volK_cont _ _)).intervalIntegrable _ _) (by simp) fun t ht => ?_
    have : 0 ≤ volK univ s t := sum_nonneg fun j _ => le_min (hs j).1 ht.1
    show 1 - volK univ s t / 250 ≤ 1
    linarith

/-- The small bank beside a large one that sells 100 units. -/
lemma small_rev {s : Fin 2 → ℝ} (h1 : s 1 = 100) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    revL cf (Function.update s 0 x) 0 = x - x ^ 2 / 250 := by
  rw [revL_update s 0 hx]
  have : ∀ y ∈ uIcc 0 x, HasDerivAt (fun x : ℝ => x - x ^ 2 / 250) (cf (2 * y)) y := by
    intro y _
    have := (hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 250)
    refine this.congr_deriv ?_
    unfold cf; simp <;> ring
  rw [← show ∫ t in (0 : ℝ)..x, cf (2 * t) = x - x ^ 2 / 250 by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
      ((cf_cont.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx] at ht
  show cf _ = cf _
  congr 1
  have e : (univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  rw [e]
  simp only [volK, sum_singleton, h1]
  rw [min_eq_right (by linarith [ht.2])]; ring

lemma small_price {s : Fin 2 → ℝ} (h1 : s 1 = 100) (h0 : 0 ≤ s 0) (h0' : s 0 ≤ 1) :
    priceL cf s 0 = 1 - s 0 / 250 := by
  have := small_rev h1 h0 h0'
  rw [Function.update_eq_self] at this
  unfold priceL
  by_cases h : s 0 = 0
  · simp [h]
  · rw [ite_eq_right h, this]; field_simp

lemma small_cost {s : Fin 2 → ℝ} (h1 : s 1 = 100) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    cost (priceL cf) (1 / 100) ch s 0 x
      = x - 1.01 * (x - x ^ 2 / 250) + 1 / 100 * ch 0 := by
  rw [cost_L, small_rev h1 hx hx1]; norm_num

lemma clearV (s : Fin 2 → ℝ) : Clearing (priceV cf) cg (1 / 100) ca ch s ↔ s = ![1, 100] := by
  constructor
  · intro hc
    have hb := sum_rng hc.mem
    have h1 : s 1 = 100 := by
      have := hc.default 1 (by unfold priceV; rw [cavg]; have := hb.1; simp only [ca, ch, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)
      simpa [ca] using this
    have h0 : s 0 = 1 := by
      have := hc.default 0 (by
        unfold priceV; rw [cavg, Fin.sum_univ_two, h1]
        have := (hc.mem 0).1
        simp [ca, ch]; norm_num; linarith)
      simpa [ca] using this
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl
    have hd : ∀ i, ca i * priceV cf ![1, 100] i ≤ ch i := by
      intro i; unfold priceV; rw [cavg, Fin.sum_univ_two]
      fin_cases i <;> simp [ca, ch] <;> norm_num
    exact ⟨fun i => by fin_cases i <;> simp [ca], fun i _ => by fin_cases i <;> simp [ca],
      fun i h => absurd (hd i) (not_le.mpr h), fun i h => absurd (hd i) (not_le.mpr h)⟩

lemma clearL (s : Fin 2 → ℝ) : Clearing (priceL cf) cg (1 / 100) ca ch s ↔ s = ![0.9, 100] := by
  constructor
  · intro hc
    have h1 : s 1 = 100 := by
      have := hc.default 1 (by have := priceL_le hc.mem 1; simp [ca, ch]; linarith)
      simpa [ca] using this
    have m0 := (hc.mem 0).1
    have m1 : s 0 ≤ 1 := by have := (hc.mem 0).2; simpa [ca] using this
    have hp := small_price h1 m0 m1
    have hp0 : 0 < priceL cf s 0 := by rw [hp]; linarith
    have hd : ch 0 < ca 0 * priceL cf s 0 := by rw [hp]; simp [ca, ch]; norm_num; linarith
    obtain ⟨-, -, f3, f4⟩ := hc.feas 0 hd
    have f3' : s 0 * priceL cf s 0 ≤ 0.89676 := by
      rw [le_div_iff₀ hp0] at f3; simpa [ch] using f3
    have hle : s 0 ≤ 0.9 := by
      rw [hp] at f3'
      by_contra hcon
      nlinarith [not_le.mp hcon]
    have h0 : s 0 = 0.9 := by
      rcases hle.lt_or_eq with hlt | h
      swap
      · exact h
      exfalso
      set x := ch 0 / priceL cf s 0 with hx
      have hx1 : s 0 < x := by
        rw [hx, lt_div_iff₀ hp0, hp]; simp [ch]; nlinarith
      have hx2 : x ≤ 0.9 := by
        rw [hx, div_le_iff₀ hp0, hp]; simp [ch]; nlinarith
      have key := hc.opt 0 hd x ⟨by linarith, by simp [ca]; linarith, le_rfl, f4.trans hx1.le⟩
      rw [small_cost h1 m0 m1, small_cost h1 (by linarith) (by linarith)] at key
      nlinarith [mul_pos (sub_pos.mpr hx1) (by linarith : 0 < 1.9 - (s 0 + x))]
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl
    have h1 : (![0.9, 100] : Fin 2 → ℝ) 1 = 100 := by simp
    have hm : ∀ i, 0 ≤ (![0.9, 100] : Fin 2 → ℝ) i ∧ (![0.9, 100] : Fin 2 → ℝ) i ≤ ca i := by
      intro i; fin_cases i <;> simp [ca] <;> norm_num
    have hp : priceL cf ![0.9, 100] 0 = 0.9964 := by
      rw [small_price h1 (by simp; norm_num) (by simp; norm_num)]; simp; norm_num
    have hd1 : ca 1 * priceL cf ![0.9, 100] 1 ≤ ch 1 := by
      have := priceL_le hm 1; simp [ca, ch]; linarith
    refine ⟨hm, fun i h => ?_, fun i h => ?_, fun i h x hx => ?_⟩
    · fin_cases i
      · exfalso; simp only [Fin.zero_eta] at h; rw [hp] at h; simp [ca, ch] at h; norm_num at h
      · simp [ca]
    · fin_cases i
      · simp only [Fin.zero_eta]
        rw [hp]
        refine ⟨by simp; norm_num, by simp [ca]; norm_num, by simp [ch]; norm_num, ?_⟩
        rw [Fin.sum_univ_two]; simp [ca, ch, cg]; norm_num
      · exact absurd hd1 (not_le.mpr h)
    · fin_cases i
      · simp only [Fin.zero_eta] at hx ⊢
        rw [hp] at hx
        obtain ⟨x0, -, x2, -⟩ := hx
        have x2' : x ≤ 0.9 := by
          refine x2.trans (le_of_eq ?_); simp [ch]; norm_num
        rw [small_cost h1 x0 (by linarith), small_cost h1 (by simp; norm_num) (by simp; norm_num)]
        have : (![0.9, 100] : Fin 2 → ℝ) 0 = 0.9 := by simp
        rw [this]
        nlinarith [mul_nonneg (sub_nonneg.mpr x2') (by linarith : 0 ≤ 1.9 - (0.9 + x))]
      · exact absurd hd1 (not_le.mpr h)

/-- **If the uncovered gap of a defaulting bank is not counted as borrowing, the conjecture fails.**
All assumptions of the paper hold, each setting has exactly one clearing solution, in neither does
a bank both sell and take a loan, and the total sales differ (101 and 100.9). -/
theorem default_example :
    ∃ (f g : ℝ → ℝ) (M r : ℝ) (a h : Fin 2 → ℝ), Assumption31 f M ∧ ∑ i, a i ≤ M ∧
      Assumption21 (priceV f) g M a ∧ Assumption21 (priceL f) g M a ∧ 0 < r ∧
      (∀ i, 0 < a i) ∧ (∀ i, 0 < h i) ∧
      ∃ sV sL, (∀ s, Clearing (priceV f) g r a h s ↔ s = sV) ∧
        (∀ s, Clearing (priceL f) g r a h s ↔ s = sL) ∧
        (∀ i, ¬ BothLoan (priceV f) a h sV i) ∧ (∀ i, ¬ BothLoan (priceL f) a h sL i) ∧
        ∑ i, sV i ≠ ∑ i, sL i := by
  refine ⟨cf, cg, 101, 1 / 100, ca, ch, cf_ass, ?_, assV, assL, by norm_num, ?_, ?_,
    ![1, 100], ![0.9, 100], clearV, clearL, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; simp [ca]; norm_num
  · intro i; fin_cases i <;> simp [ca]
  · intro i; fin_cases i <;> simp [ch] <;> norm_num
  · intro i hb
    have := hb.2
    unfold priceV at this
    rw [cavg, Fin.sum_univ_two] at this
    fin_cases i <;> simp [ca, ch] at this <;> norm_num at this
  · intro i hb
    have hc := (clearL _).mpr rfl
    fin_cases i
    · have h2 := hb.1.2
      simp only [Fin.zero_eta] at h2
      rw [small_price (by simp) (by simp; norm_num) (by simp; norm_num)] at h2
      simp [ch] at h2; norm_num at h2
    · have h2 := hb.2
      have := priceL_le hc.mem 1
      simp [ca, ch] at h2; linarith
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num

end Repo

#print axioms Repo.conjecture
#print axioms Repo.conjecture_solvent
#print axioms Repo.revL_printed
#print axioms Repo.default_example
