import KV.ExistX2

/-!
# Equation (X): shooting in the value, and the limit to the whole line

1. On `[a, ∞)` some initial value `Z a ∈ [0, Zbar]` with `Z' a = 0` keeps `Z` in `[0, Zbar]` for ever.
2. As `a → -∞` the values at `0` lie in a compact set; continuous dependence gives a solution on `ℝ`.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace KV

namespace Params
variable (p : Params)

/-- The truncated field, with time frozen to the left of `e`. -/
def fld (e L : ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.P0 (max t e) - p.chi L x.2, p.gP (p.P0 (max t e)) (p.zet x.1) (p.chi L x.2))

/-- The field is bounded, Lipschitz and continuous in time, so it has global solutions. -/
lemma fld_global (e L : ℝ) : ∃ K : ℝ≥0, (∀ t, LipschitzWith K (p.fld e L t)) ∧
    ∀ (t₀ : ℝ) (x₀ : ℝ × ℝ), ∃ x : ℝ → ℝ × ℝ, x t₀ = x₀ ∧
      ∀ t, HasDerivAt x (p.fld e L t (x t)) t := by
  set G : ℝ × ℝ × ℝ → ℝ × ℝ := fun v => (v.1 - v.2.2, p.gP v.1 v.2.1 v.2.2) with hG
  have hGs : ContDiff ℝ 1 G := by unfold G gP; fun_prop
  set Q : Set (ℝ × ℝ × ℝ) := Icc 0 (p.P0 e) ×ˢ Icc 0 p.Zbar ×ˢ Icc 0 (max (1 / (2 * p.α)) L) with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hQv : Convex ℝ Q := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨K, hK⟩ := hGs.contDiffOn.exists_lipschitzOnWith one_ne_zero hQv hQc
  obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn hGs.continuous.continuousOn
  have hmem : ∀ t (x : ℝ × ℝ), (p.P0 (max t e), p.zet x.1, p.chi L x.2) ∈ Q := by
    intro t x
    refine ⟨⟨(p.P0_pos _).le, p.P0_anti.antitone (le_max_right _ _)⟩,
      ⟨le_max_left _ _, max_le p.Zbar_pos.le (min_le_right _ _)⟩, ⟨(p.chi_pos _ _).le, ?_⟩⟩
    exact max_le_max le_rfl (min_le_right _ _)
  have hL : ∀ t, LipschitzWith K (p.fld e L t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hK.dist_le_mul _ (hmem t x) _ (hmem t y)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    simp only [Prod.dist_eq, dist_self]
    refine max_le (le_max_of_le_left dist_nonneg) (max_le_max ?_ ?_)
    · simpa [Real.dist_eq] using p.zet_lip x.1 y.1
    · simpa [Real.dist_eq] using p.chi_lip L x.2 y.2
  have hP0c : Continuous p.P0 :=
    continuous_iff_continuousAt.mpr fun t => (p.hasDerivAt_P0 t).continuousAt
  refine ⟨K, hL, fun t₀ x₀ => ode_global (C := C.toNNReal) hL ?_ ?_ t₀ x₀⟩
  · intro x
    have : Continuous fun t => (p.P0 (max t e), p.zet x.1, p.chi L x.2) := by fun_prop
    exact hGs.continuous.comp this
  · intro t x
    exact (hC _ (hmem t x)).trans (Real.le_coe_toNNReal C)

variable {p}

lemma hasDerivAt_fst_snd {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt x v t) :
    HasDerivAt (fun t => (x t).1) v.1 t ∧ HasDerivAt (fun t => (x t).2) v.2 t :=
  ⟨(hasFDerivAt_fst (p := x t)).comp_hasDerivAt t h, (hasFDerivAt_snd (p := x t)).comp_hasDerivAt t h⟩

/-- Second derivative of `Z` at a critical point, in the truncated system. -/
lemma second_deriv {L a y : ℝ} {Z P : ℝ → ℝ} (hL : p.B a < L) (hy : a ≤ y)
    (dP : HasDerivAt P (p.gP (p.P0 y) (p.zet (Z y)) (p.chi L (P y))) y)
    (h0 : p.P0 y - p.chi L (P y) = 0) :
    HasDerivAt (fun t => p.P0 t - p.chi L (P t))
      (p.dP0 y - p.P0 y + 2 * p.P0 y ^ 2 / p.S * (p.r * p.zet (Z y))) y := by
  have h1 : 1 / (2 * p.α) < p.P0 y := p.half_lt.trans (p.P0_gt y)
  have h2 : p.P0 y < L := ((p.P0_lt_B y).trans_le (p.B_anti.antitone hy)).trans hL
  have h3 : p.chi L (P y) = p.P0 y := by linarith
  have h4 : P y = p.P0 y := p.chi_inner h3 h1 h2
  have hev : (fun t => p.P0 t - p.chi L (P t)) =ᶠ[𝓝 y] fun t => p.P0 t - P t := by
    have e1 : ∀ᶠ t in 𝓝 y, 1 / (2 * p.α) < P t :=
      dP.continuousAt.eventually (lt_mem_nhds (by rw [h4]; exact h1))
    have e2 : ∀ᶠ t in 𝓝 y, P t < L :=
      dP.continuousAt.eventually (gt_mem_nhds (by rw [h4]; exact h2))
    filter_upwards [e1, e2] with t ht1 ht2
    unfold chi
    rw [min_eq_left ht2.le, max_eq_right ht1.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine ((p.hasDerivAt_P0 y).sub dP).congr_deriv ?_
  rw [h3]; unfold gP; ring

/-- `Z` cannot be both below `0` and above `Zbar`. -/
lemma not_both {L a : ℝ} {Z P : ℝ → ℝ} (hL : p.B a < L)
    (dZ : ∀ y, a - 1 < y → HasDerivAt Z (p.P0 y - p.chi L (P y)) y)
    (dP : ∀ y, a - 1 < y → HasDerivAt P (p.gP (p.P0 y) (p.zet (Z y)) (p.chi L (P y))) y)
    (h0 : 0 ≤ Z a) (h1 : Z a ≤ p.Zbar) {t₁ t₂ : ℝ} (ht₁ : a ≤ t₁) (ht₂ : a ≤ t₂)
    (hl : Z t₁ < 0) (hh : p.Zbar < Z t₂) : False := by
  have hb := p.Zbar_pos
  have cont : ∀ b, ContinuousOn Z (Icc a b) := fun b t ht =>
    (dZ t (by linarith [ht.1])).continuousAt.continuousWithinAt
  have ev : ∀ y, a ≤ y → ∀ᶠ t in 𝓝 y, HasDerivAt Z (p.P0 t - p.chi L (P t)) t := fun y hy =>
    (lt_mem_nhds (by linarith : a - 1 < y)).mono dZ
  rcases le_total t₁ t₂ with h | h
  · obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t₁, ht₁, h⟩ (cont t₂)
    have hm1 : Z m ≤ Z t₁ := hmin ⟨ht₁, h⟩
    have hma : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    have hmb : m < t₂ := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
    have hloc : IsLocalMin Z m := hmin.isLocalMin (Icc_mem_nhds hma hmb)
    have hz := hloc.hasDerivAt_eq_zero (dZ m (by linarith))
    refine not_isLocalMin (ev m hma.le) hz (second_deriv hL hma.le (dP m (by linarith)) hz) ?_ hloc
    rw [p.zet_low (by linarith)]
    simpa using p.phi_low m
  · obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t₂, ht₂, h⟩ (cont t₁)
    have hm1 : Z t₂ ≤ Z m := hmax ⟨ht₂, h⟩
    have hma : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    have hmb : m < t₁ := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
    have hloc : IsLocalMax Z m := hmax.isLocalMax (Icc_mem_nhds hma hmb)
    have hz := hloc.hasDerivAt_eq_zero (dZ m (by linarith))
    refine not_isLocalMax (ev m hma.le) hz (second_deriv hL hma.le (dP m (by linarith)) hz) ?_ hloc
    rw [p.zet_high (by linarith)]
    exact p.phi_high m

/-- Shooting: a solution on `[a, ∞)` with `Z` in its band. -/
theorem exists_TSol (p : Params) (a L : ℝ) (hL : p.B a < L) :
    ∃ Z P : ℝ → ℝ, p.TSol L a Z P ∧ P a = p.P0 a := by
  obtain ⟨K, hK, hex⟩ := p.fld_global (a - 1) L
  choose X hX0 hX using fun ζ : ℝ => hex a (ζ, p.P0 a)
  have hb := p.Zbar_pos
  have dZ : ∀ ζ y, a - 1 < y →
      HasDerivAt (fun t => (X ζ t).1) (p.P0 y - p.chi L (X ζ y).2) y := by
    intro ζ y hy
    have := (hasDerivAt_fst_snd (hX ζ y)).1
    simpa [fld, max_eq_left hy.le] using this
  have dP : ∀ ζ y, a - 1 < y → HasDerivAt (fun t => (X ζ t).2)
      (p.gP (p.P0 y) (p.zet (X ζ y).1) (p.chi L (X ζ y).2)) y := by
    intro ζ y hy
    have := (hasDerivAt_fst_snd (hX ζ y)).2
    simpa [fld, max_eq_left hy.le] using this
  have contX : ∀ t, Continuous fun ζ => (X ζ t).1 := by
    intro t
    have : LipschitzWith (Real.toNNReal (Real.exp (K * |t - a|))) fun ζ => X ζ t := by
      refine LipschitzWith.of_dist_le_mul fun ζ ξ => ?_
      have h := ode_dist hK (hX ζ) (hX ξ) a t
      rw [hX0, hX0] at h
      have e : dist (ζ, p.P0 a) (ξ, p.P0 a) = dist ζ ξ := by simp [Prod.dist_eq]
      rw [e, mul_comm] at h
      rwa [Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact continuous_fst.comp this.continuous
  set U : Set ℝ := ⋃ t ∈ Ici a, {ζ | (X ζ t).1 < 0} with hU
  set V : Set ℝ := ⋃ t ∈ Ici a, {ζ | p.Zbar < (X ζ t).1} with hV
  have oU : IsOpen U := isOpen_biUnion fun t _ => isOpen_lt (contX t) continuous_const
  have oV : IsOpen V := isOpen_biUnion fun t _ => isOpen_lt continuous_const (contX t)
  have Za : ∀ ζ, (X ζ a).1 = ζ := fun ζ => by rw [hX0]
  have crit0 : ∀ ζ, p.P0 a - p.chi L (X ζ a).2 = 0 := fun ζ => by
    rw [hX0]
    simp only
    rw [p.chi_eq (p.P0_gt a).le ((p.P0_lt_B a).trans hL).le, sub_self]
  have ev : ∀ ζ, ∀ᶠ t in 𝓝 a, HasDerivAt (fun t => (X ζ t).1) (p.P0 t - p.chi L (X ζ t).2) t :=
    fun ζ => (lt_mem_nhds (by linarith : a - 1 < a)).mono (dZ ζ)
  have mU : (0 : ℝ) ∈ U := by
    have h := lt_right_of_second_neg (ev 0) (crit0 0)
      (second_deriv (Z := fun t => (X 0 t).1) (P := fun t => (X 0 t).2) hL le_rfl
        (dP 0 a (by linarith)) (crit0 0))
      (by simp only [Za]; rw [p.zet_low le_rfl]; simpa using p.phi_low a)
    obtain ⟨t, h1, h2⟩ := (h.and eventually_mem_nhdsWithin).exists
    simp only [Za] at h1
    exact mem_biUnion (show t ∈ Ici a from (mem_Ioi.mp h2).le) h1
  have mV : p.Zbar ∈ V := by
    have h := lt_right_of_second_neg (f := fun t => -(X p.Zbar t).1)
      ((ev p.Zbar).mono fun t ht => ht.neg) (by rw [crit0, neg_zero])
      (second_deriv (Z := fun t => (X p.Zbar t).1) (P := fun t => (X p.Zbar t).2) hL le_rfl
        (dP p.Zbar a (by linarith)) (crit0 p.Zbar)).neg
      (by simp only [Za]; rw [p.zet_high le_rfl]; linarith [p.phi_high a])
    obtain ⟨t, h1, h2⟩ := (h.and eventually_mem_nhdsWithin).exists
    simp only [Za] at h1
    exact mem_biUnion (show t ∈ Ici a from (mem_Ioi.mp h2).le) (by simp only [mem_ofPred_eq]; linarith)
  obtain ⟨ζ, hζ, hζn⟩ : ∃ ζ ∈ Icc 0 p.Zbar, ζ ∉ U ∪ V := by
    by_contra hn
    push Not at hn
    obtain ⟨ζ, hζ, h1, h2⟩ := isPreconnected_Icc U V oU oV hn
      ⟨0, ⟨le_rfl, hb.le⟩, mU⟩ ⟨p.Zbar, ⟨hb.le, le_rfl⟩, mV⟩
    simp only [hU, hV, mem_iUnion, mem_ofPred_eq, mem_Ici, exists_prop] at h1 h2
    obtain ⟨t₁, ht₁, h1⟩ := h1
    obtain ⟨t₂, ht₂, h2⟩ := h2
    exact not_both (Z := fun t => (X ζ t).1) (P := fun t => (X ζ t).2) hL (dZ ζ) (dP ζ)
      (by simp only [Za]; exact hζ.1) (by simp only [Za]; exact hζ.2) ht₁ ht₂ h1 h2
  have h1 : ∀ t, a ≤ t → 0 ≤ (X ζ t).1 := fun t ht => by
    by_contra hc
    exact hζn (Or.inl (mem_biUnion (show t ∈ Ici a from ht) (not_le.mp hc)))
  have h2 : ∀ t, a ≤ t → (X ζ t).1 ≤ p.Zbar := fun t ht => by
    by_contra hc
    exact hζn (Or.inr (mem_biUnion (show t ∈ Ici a from ht) (not_le.mp hc)))
  refine ⟨fun t => (X ζ t).1, fun t => (X ζ t).2, ⟨fun y hy => dZ ζ y (by linarith),
    fun y hy => ?_, h1, h2, hL⟩, by simp only [hX0]⟩
  have := dP ζ y (by linarith)
  rwa [p.zet_eq (h1 y hy) (h2 y hy)] at this

/-- A global solution of the system for `(Z, P)`. -/
structure ZSol (p : Params) (Z P : ℝ → ℝ) : Prop where
  dZ : ∀ y, HasDerivAt Z (p.P0 y - P y) y
  dP : ∀ y, HasDerivAt P (p.gP (p.P0 y) (Z y) (P y)) y
  nonneg : ∀ y, 0 ≤ Z y
  le_bar : ∀ y, Z y ≤ p.Zbar
  lower : ∀ y, 1 / p.α ≤ P y
  bdd : ∀ a, ∃ L, ∀ y, a ≤ y → P y ≤ L

/-- Existence on the whole line. -/
theorem exists_ZSol (p : Params) : ∃ Z P : ℝ → ℝ, p.ZSol Z P := by
  -- solutions on `[-n - 1, ∞)`
  set A : ℕ → ℝ := fun n => -(n : ℝ) - 1 with hA
  set L : ℕ → ℝ := fun n => max (p.B (A n)) (p.Mb (A n + 1)) + 1 with hLd
  have hBL : ∀ n, p.B (A n) < L n := fun n => (le_max_left _ _).trans_lt (lt_add_one _)
  choose Z P hT hPa using fun n => p.exists_TSol (A n) (L n) (hBL n)
  have low : ∀ n y, A n ≤ y → 1 / p.α ≤ P n y := fun n =>
    (hT n).lower (by rw [hPa]; exact (p.P0_gt _).le)
  have upp : ∀ n y, A n ≤ y → P n y ≤ L n := fun n y hy =>
    ((hT n).upper (by rw [hPa]; exact (p.P0_lt_B _).le) y hy).trans (hBL n).le
  have unif : ∀ (k n : ℕ), k ≤ n → ∀ y, -(k : ℝ) ≤ y → P n y ≤ p.Mb (-(k : ℝ)) := by
    intro k n hkn
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    exact (hT n).upper_unif ((le_max_right _ _).trans (lt_add_one _).le) (by simp only [hA]; linarith)
  set x : ℕ → ℝ → ℝ × ℝ := fun n t => (Z n t, P n t) with hx
  -- they solve one truncated system on `[-k, ∞)`
  have fsol : ∀ (k n : ℕ), k ≤ n → ∀ t, -(k : ℝ) ≤ t →
      HasDerivAt (x n) (p.fld (-(k : ℝ)) (p.Mb (-(k : ℝ))) t (x n t)) t := by
    intro k n hkn t ht
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hAt : A n ≤ t := by simp only [hA]; linarith
    have h1 := (hT n).dZ t hAt
    have h2 := (hT n).dP t hAt
    rw [p.chi_eq (low n t hAt) (upp n t hAt)] at h1 h2
    have e : p.fld (-(k : ℝ)) (p.Mb (-(k : ℝ))) t (x n t)
        = (p.P0 t - P n t, p.gP (p.P0 t) (Z n t) (P n t)) := by
      simp only [fld, hx, max_eq_left ht, p.chi_eq (low n t hAt) (unif k n hkn t ht),
        p.zet_eq ((hT n).nonneg t hAt) ((hT n).le_bar t hAt)]
    rw [e]
    exact h1.prodMk h2
  -- a convergent subsequence of the values at `0`
  have hcpt : IsCompact (Icc 0 p.Zbar ×ˢ Icc (1 / p.α) (p.Mb (-((0 : ℕ) : ℝ)))) :=
    isCompact_Icc.prod isCompact_Icc
  have hA0 : ∀ n, A n ≤ 0 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [hA]; linarith
  obtain ⟨v, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => x n 0) fun n =>
    ⟨⟨(hT n).nonneg 0 (hA0 n), (hT n).le_bar 0 (hA0 n)⟩,
      ⟨low n 0 (hA0 n), unif 0 n (Nat.zero_le n) 0 (by simp)⟩⟩
  -- the solution through the limit, for each truncation
  choose K hK hex using fun k : ℕ => p.fld_global (-(k : ℝ)) (p.Mb (-(k : ℝ)))
  choose Y hY0 hY using fun k : ℕ => hex k 0 v
  have conv : ∀ (k : ℕ) (t : ℝ), |t| ≤ k → Tendsto (fun n => x (φ n) t) atTop (𝓝 (Y k t)) := by
    intro k t ht
    rw [abs_le] at ht
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hbd : ∀ᶠ n in atTop, dist (x (φ n) t) (Y k t)
        ≤ dist (x (φ n) 0) v * Real.exp (K k * |t|) := by
      filter_upwards [eventually_ge_atTop k] with n hn
      have hkn : k ≤ φ n := hn.trans (hφ.id_le n)
      have h1 := fsol k (φ n) hkn
      rcases le_total 0 t with h | h
      · have := ode_dist_right (hK k) (a := 0) (b := t) (fun s hs => h1 s (by linarith [hs.1]))
          (fun s _ => hY k s) t ⟨h, le_rfl⟩
        rw [hY0, sub_zero] at this
        rwa [abs_of_nonneg h]
      · have := ode_dist_left (hK k) (a := t) (b := 0) (fun s hs => h1 s (by linarith [hs.1]))
          (fun s _ => hY k s) t ⟨le_rfl, h⟩
        rw [hY0, zero_sub] at this
        rwa [abs_of_nonpos h]
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun n => dist (x (φ n) 0) v * Real.exp (K k * |t|)) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.mp hlim).mul_const (Real.exp (K k * |t|))
      rwa [zero_mul] at this
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbd h0
  set y : ℝ → ℝ × ℝ := fun t => Y ⌈|t|⌉₊ t with hy
  have convy : ∀ t, Tendsto (fun n => x (φ n) t) atTop (𝓝 (y t)) := fun t =>
    conv _ t (Nat.le_ceil _)
  have hyY : ∀ (k : ℕ) (t : ℝ), |t| ≤ k → y t = Y k t := fun k t ht =>
    tendsto_nhds_unique (convy t) (conv k t ht)
  have large : ∀ t, ∀ᶠ n in atTop, A (φ n) ≤ t := by
    intro t
    filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
    have h1 : (⌈|t|⌉₊ : ℝ) ≤ φ n := by exact_mod_cast hn.trans (hφ.id_le n)
    have := Nat.le_ceil |t|
    simp only [hA]; linarith [neg_abs_le t]
  have c1 : ∀ t, Tendsto (fun n => Z (φ n) t) atTop (𝓝 (y t).1) := fun t =>
    (continuous_fst.tendsto _).comp (convy t)
  have c2 : ∀ t, Tendsto (fun n => P (φ n) t) atTop (𝓝 (y t).2) := fun t =>
    (continuous_snd.tendsto _).comp (convy t)
  have b1 : ∀ t, 0 ≤ (y t).1 := fun t =>
    ge_of_tendsto (c1 t) ((large t).mono fun n hn => (hT _).nonneg t hn)
  have b2 : ∀ t, (y t).1 ≤ p.Zbar := fun t =>
    le_of_tendsto (c1 t) ((large t).mono fun n hn => (hT _).le_bar t hn)
  have b3 : ∀ t, 1 / p.α ≤ (y t).2 := fun t =>
    ge_of_tendsto (c2 t) ((large t).mono fun n hn => low _ t hn)
  have b4 : ∀ (k : ℕ) (t : ℝ), -(k : ℝ) ≤ t → (y t).2 ≤ p.Mb (-(k : ℝ)) := fun k t ht =>
    le_of_tendsto (c2 t) ((eventually_ge_atTop k).mono fun n hn =>
      unif k _ (hn.trans (hφ.id_le n)) t ht)
  have dy : ∀ t, HasDerivAt y (p.P0 t - (y t).2, p.gP (p.P0 t) (y t).1 (y t).2) t := by
    intro t
    set k : ℕ := ⌈|t|⌉₊ + 1 with hk
    have hlt : |t| < k := by
      have := Nat.le_ceil |t|
      rw [hk]; push_cast; linarith
    have hev : y =ᶠ[𝓝 t] Y k := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hlt)] with s hs
      exact hyY k s hs.le
    have h1 := (hY k t).congr_of_eventuallyEq hev
    rw [← hyY k t hlt.le] at h1
    have ht : -(k : ℝ) ≤ t := (abs_le.mp hlt.le).1
    refine h1.congr_deriv ?_
    simp only [fld, max_eq_left ht, p.chi_eq (b3 t) (b4 k t ht), p.zet_eq (b1 t) (b2 t)]
  exact ⟨fun t => (y t).1, fun t => (y t).2, fun t => (hasDerivAt_fst_snd (dy t)).1,
    fun t => (hasDerivAt_fst_snd (dy t)).2, b1, b2, b3, fun a => by
      obtain ⟨k, hk⟩ := exists_nat_ge |a|
      exact ⟨_, fun t ht => b4 k t (by linarith [neg_abs_le a])⟩⟩

end Params

end KV
