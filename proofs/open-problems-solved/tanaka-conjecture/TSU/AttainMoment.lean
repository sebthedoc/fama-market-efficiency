import TSU.Scheme

/-!
# Section 8, moments: second moments of inner products, short-time estimates for the source,
independence of `X` and `V`
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B : Mat n}

/-! ## second moments -/

theorem memLp_inner (v : Vec n) {u : Ω → Vec n} (hu : MemLp u 2 P) :
    MemLp (fun ω => (inner ℝ v (u ω) : ℝ)) 2 P :=
  (innerSL ℝ v).comp_memLp' hu

theorem e2_sec (v : Vec n) {u : Ω → Vec n} (hu : MemLp u 2 P) :
    ∫ ω, (inner ℝ v (u ω) : ℝ) ^ 2 ∂P = quad (sec P u) v := by
  have hi : ∀ i j, Integrable (fun ω => v i * (u ω i * u ω j * v j)) P := fun i j =>
    (((MemLp.coord hu i).integrable_mul (MemLp.coord hu j)).mul_const (v j)).const_mul (v i)
  have e : ∀ ω, (inner ℝ v (u ω) : ℝ) ^ 2 = ∑ i, ∑ j, v i * (u ω i * u ω j * v j) := by
    intro ω
    have : (inner ℝ v (u ω) : ℝ) = ∑ i, v i * u ω i := by
      simp [PiLp.inner_apply, mul_comm]
    rw [this, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [quad, dotProduct, mulVec, Finset.mul_sum, sec, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const]

theorem e2_add {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) (h : ∫ ω, f ω * g ω ∂P = 0) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) + ∫ ω, g ω ^ 2 ∂P := by
  have i1 := hf.integrable_sq
  have i2 := hg.integrable_sq
  have i3 : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + (2 * (f ω * g ω) + g ω ^ 2) := fun ω => by ring
  have i4 : Integrable (fun ω => 2 * (f ω * g ω) + g ω ^ 2) P := (i3.const_mul 2).add i2
  simp_rw [e]
  rw [integral_add i1 i4, integral_add (i3.const_mul 2) i2, integral_const_mul, h]
  ring

theorem e2_peter {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P ≤ (1 + ε) * (∫ ω, f ω ^ 2 ∂P) + (1 + 1 / ε) * ∫ ω, g ω ^ 2 ∂P := by
  have i1 := hf.integrable_sq
  have i2 := hg.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_mono (hf.add hg).integrable_sq ((i1.const_mul _).add (i2.const_mul _)) fun ω => ?_
  have h : 0 ≤ (ε * f ω - g ω) ^ 2 / ε := by positivity
  have e : (ε * f ω - g ω) ^ 2 / ε = ε * f ω ^ 2 - 2 * (f ω * g ω) + 1 / ε * g ω ^ 2 := by
    field_simp
    ring
  simp only []
  nlinarith

theorem inner_act_left (M : Mat n) (v x : Vec n) :
    (inner ℝ v (act M x) : ℝ) = inner ℝ (act Mᵀ v) x := by
  rw [real_inner_comm, inner_act, real_inner_comm]

theorem inner_sq_le (v x : Vec n) : (inner ℝ v x : ℝ) ^ 2 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
  have h := abs_real_inner_le_norm v x
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- mean square of a time integral -/
theorem int_cs {x : ℝ → Ω → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (hx : ∀ ω, ContinuousOn (fun s => x s ω) (Icc a b)) (hm : ∀ s ∈ Icc a b, Measurable (x s))
    (hL : ∀ s ∈ Icc a b, MemLp (x s) 2 P) (hb : ∀ s ∈ Icc a b, ∫ ω, x s ω ^ 2 ∂P ≤ c) :
    MemLp (fun ω => ∫ s in a..b, x s ω) 2 P ∧
      ∫ ω, (∫ s in a..b, x s ω) ^ 2 ∂P ≤ (b - a) ^ 2 * c := by
  set y : ℝ → Ω → ℝ := fun s ω => x (projIcc a b hab s) ω with hy
  have yc : ∀ ω, Continuous fun s => y s ω := fun ω =>
    (continuousOn_iff_continuous_domRestrict.1 (hx ω)).comp continuous_projIcc
  have ym : ∀ s, Measurable (y s) := fun s => hm _ (projIcc a b hab s).2
  have yj : Measurable (Function.uncurry y) := measurable_uncurry_of_continuous_of_measurable yc ym
  have ye : ∀ s ∈ Icc a b, ∀ ω, y s ω = x s ω := fun s hs ω => by
    simp only [hy, projIcc_of_mem hab hs]
  have ie : ∀ ω, ∫ s in a..b, x s ω = ∫ s in Ioc a b, y s ω := fun ω => by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (ye s ⟨hs.1.le, hs.2⟩ ω).symm
  have jm : Measurable fun ω => ∫ s in a..b, x s ω := by
    simp_rw [ie]
    exact (yj.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc a b))).measurable
  -- pointwise Cauchy-Schwarz
  have pt : ∀ ω, (∫ s in a..b, x s ω) ^ 2 ≤ (b - a) * ∫ s in Ioc a b, y s ω ^ 2 := by
    intro ω
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have c1 := yc ω
    set I := ∫ s in a..b, y s ω with hI
    have e1 : ∫ s in a..b, x s ω = I := by rw [ie, hI, intervalIntegral.integral_of_le hab]
    have h0 : 0 ≤ ∫ s in a..b, ((b - a) * y s ω - I) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
    have e2 : ∫ s in a..b, ((b - a) * y s ω - I) ^ 2
        = (b - a) ^ 2 * (∫ s in a..b, y s ω ^ 2) - (b - a) * I ^ 2 := by
      have i1 : IntervalIntegrable (fun s => (b - a) ^ 2 * y s ω ^ 2) volume a b :=
        (continuous_const.mul (c1.pow 2)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => (2 * (b - a) * I) * y s ω) volume a b :=
        (continuous_const.mul c1).intervalIntegrable _ _
      have e3 : ∀ s, ((b - a) * y s ω - I) ^ 2
          = (b - a) ^ 2 * y s ω ^ 2 - (2 * (b - a) * I) * y s ω + I ^ 2 := fun s => by ring
      simp_rw [e3]
      rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hI]
      simp; ring
    rw [e2] at h0
    have hpos : 0 < b - a := sub_pos.2 hlt
    have h1 : 0 ≤ (b - a) * ((b - a) * (∫ s in a..b, y s ω ^ 2) - I ^ 2) := by nlinarith
    have h2 := nonneg_of_mul_nonneg_right h1 hpos
    rw [e1, ← intervalIntegral.integral_of_le hab]
    linarith
  -- Fubini
  have hbL : ∀ s ∈ Icc a b, ∫⁻ ω, ENNReal.ofReal (y s ω ^ 2) ∂P ≤ ENNReal.ofReal c := by
    intro s hs
    have e : ∀ ω, y s ω ^ 2 = x s ω ^ 2 := fun ω => by rw [ye s hs]
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (hL s hs).integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb s hs)
  have m2 : Measurable fun p : ℝ × Ω => ENNReal.ofReal (y p.1 p.2 ^ 2) :=
    (Measurable.pow_const yj 2).ennreal_ofReal
  have tot : ∫⁻ ω, ENNReal.ofReal ((∫ s in a..b, x s ω) ^ 2) ∂P
      ≤ ENNReal.ofReal ((b - a) ^ 2 * c) := by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (b - a) * ∫⁻ s in Ioc a b, ENNReal.ofReal (y s ω ^ 2)) ∂P := by
          refine lintegral_mono fun ω => ?_
          refine (ENNReal.ofReal_le_ofReal (pt ω)).trans ?_
          have i5 : IntegrableOn (fun s => y s ω ^ 2) (Ioc a b) volume :=
            ((yc ω).pow 2).integrableOn_Ioc
          rw [ENNReal.ofReal_mul (sub_nonneg.2 hab), ofReal_integral_eq_lintegral_ofReal
            i5 (Eventually.of_forall fun s => sq_nonneg _)]
      _ = ENNReal.ofReal (b - a) * ∫⁻ s in Ioc a b, (∫⁻ ω, ENNReal.ofReal (y s ω ^ 2) ∂P) := by
          rw [lintegral_const_mul]
          · congr 1
            exact lintegral_lintegral_swap (f := fun ω s => ENNReal.ofReal (y s ω ^ 2))
              (m2.comp measurable_swap).aemeasurable
          · exact Measurable.lintegral_prod_left' (f := fun p : ℝ × Ω =>
              ENNReal.ofReal (y p.1 p.2 ^ 2)) m2
      _ ≤ ENNReal.ofReal (b - a) * ∫⁻ _ in Ioc a b, ENNReal.ofReal c := by
          refine mul_le_mul_right ?_ _
          exact setLIntegral_mono measurable_const
            fun s (hs : s ∈ Ioc a b) => hbL s ⟨hs.1.le, hs.2⟩
      _ = ENNReal.ofReal ((b - a) ^ 2 * c) := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm (ENNReal.ofReal c), ← mul_assoc,
            ← ENNReal.ofReal_mul (sub_nonneg.2 hab), ← ENNReal.ofReal_mul (by nlinarith)]
          congr 1; ring
  have hM : MemLp (fun ω => ∫ s in a..b, x s ω) 2 P := by
    refine (memLp_two_iff_integrable_sq jm.aestronglyMeasurable).2
      ⟨(jm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
    exact tot.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hM, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hM.integrable_sq
    (Eventually.of_forall fun ω => sq_nonneg _)] at tot
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 tot

/-- the vector form: `∫_a^b X_s ds - (b - a) u` -/
theorem int_err (hXc : ∀ ω, ContinuousOn (fun t => X t ω) (Ici 0)) (hXm : ∀ t, Measurable (X t))
    {u : Ω → Vec n} (hu : Measurable u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hL : ∀ s ∈ Icc a b, MemLp (fun ω => X s ω - u ω) 2 P) {c : Vec n → ℝ}
    (hb : ∀ v, ∀ s ∈ Icc a b, ∫ ω, (inner ℝ v (X s ω - u ω) : ℝ) ^ 2 ∂P ≤ c v) :
    MemLp (fun ω => (∫ s in a..b, X s ω) - (b - a) • u ω) 2 P ∧
      ∀ v, ∫ ω, (inner ℝ v ((∫ s in a..b, X s ω) - (b - a) • u ω) : ℝ) ^ 2 ∂P
        ≤ (b - a) ^ 2 * c v := by
  have hci : ∀ ω, IntervalIntegrable (fun s => X s ω) volume a b := fun ω =>
    ContinuousOn.intervalIntegrable ((hXc ω).mono fun s hs => by
      rw [uIcc_of_le hab] at hs; exact ha.trans hs.1)
  have e : ∀ v ω, (inner ℝ v ((∫ s in a..b, X s ω) - (b - a) • u ω) : ℝ)
      = ∫ s in a..b, (inner ℝ v (X s ω - u ω) : ℝ) := by
    intro v ω
    have h1 : (∫ s in a..b, X s ω) - (b - a) • u ω = ∫ s in a..b, (X s ω - u ω) := by
      rw [intervalIntegral.integral_sub (hci ω) (by simp)]; simp
    rw [h1]
    exact ((innerSL ℝ v).intervalIntegral_comp_comm ((hci ω).sub (by simp))).symm
  have key : ∀ v, MemLp (fun ω => ∫ s in a..b, (inner ℝ v (X s ω - u ω) : ℝ)) 2 P ∧
      ∫ ω, (∫ s in a..b, (inner ℝ v (X s ω - u ω) : ℝ)) ^ 2 ∂P ≤ (b - a) ^ 2 * c v := fun v => by
    have hcv : 0 ≤ c v := (integral_nonneg fun ω => sq_nonneg _).trans (hb v a ⟨le_rfl, hab⟩)
    refine int_cs hab hcv (fun ω => ?_) (fun s _ => ?_) (fun s hs => memLp_inner v (hL s hs))
      (hb v)
    · have h2 : ContinuousOn (fun s => X s ω) (Icc a b) :=
        (hXc ω).mono fun s hs => ha.trans hs.1
      exact continuousOn_const.inner (h2.sub continuousOn_const)
    · exact (innerSL ℝ v).continuous.measurable.comp ((hXm s).sub hu)
  refine ⟨memLp_of_coord fun i => ?_, fun v => ?_⟩
  · have h3 := (key (EuclideanSpace.single i 1)).1
    simp_rw [← e] at h3
    refine h3.ae_eq (Eventually.of_forall fun ω => ?_)
    simp [EuclideanSpace.inner_single_left]
  · simp_rw [e]; exact (key v).2

/-! ## short times -/

theorem Phi_bounds (A : Mat n) (T : ℝ) : ∃ c, 0 ≤ c ∧ ∀ h ∈ Icc 0 T,
    ‖Phi A h‖ ≤ c ∧ ‖Phi A h - 1‖ ≤ c * h ∧ ‖Phi A h - 1 - h • A‖ ≤ c * h ^ 2 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_Phi A).continuousOn
  have h1 : ∀ h ∈ Icc 0 T, ‖Phi A h - 1‖ ≤ |C| * ‖A‖ * h := by
    intro h hh
    have := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Phi A) (f' := fun t => Phi A t * A) (C := |C| * ‖A‖)
      (fun t _ => (hasDerivAt_Phi A t).hasDerivWithinAt) (fun t ht => (norm_mul_le _ _).trans (by
        gcongr; exact (hC t ⟨ht.1, ht.2.trans hh.2⟩).trans (le_abs_self C)))
      (left_mem_Icc.2 hh.1) (right_mem_Icc.2 hh.1)
    rwa [Phi_zero, sub_zero, Real.norm_of_nonneg hh.1] at this
  have h2 : ∀ h ∈ Icc 0 T, ‖Phi A h - 1 - h • A‖ ≤ |C| * ‖A‖ * ‖A‖ * h ^ 2 := by
    intro h hh
    have hd : ∀ t, HasDerivAt (fun t => Phi A t - 1 - t • A) (Phi A t * A - A) t := fun t => by
      have h5 : HasDerivAt (fun t => Phi A t - 1 - t • A) (Phi A t * A - (1 : ℝ) • A) t :=
        ((hasDerivAt_Phi A t).sub_const 1).sub ((hasDerivAt_id t).smul_const A)
      rwa [one_smul] at h5
    have := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => Phi A t - 1 - t • A) (f' := fun t => Phi A t * A - A) (C := |C| * ‖A‖ * h * ‖A‖)
      (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
        have e : Phi A t * A - A = (Phi A t - 1) * A := by rw [sub_mul, one_mul]
        rw [e]
        refine (norm_mul_le _ _).trans ?_
        have h3 := h1 t ⟨ht.1, ht.2.trans hh.2⟩
        have h4 : |C| * ‖A‖ * t ≤ |C| * ‖A‖ * h := by have := ht.2; gcongr
        exact mul_le_mul_of_nonneg_right (h3.trans h4) (norm_nonneg _))
      (left_mem_Icc.2 hh.1) (right_mem_Icc.2 hh.1)
    simp only [Phi_zero, sub_self, zero_smul, sub_zero, Real.norm_of_nonneg hh.1] at this
    exact this.trans (le_of_eq (by ring))
  refine ⟨max |C| (max (|C| * ‖A‖) (|C| * ‖A‖ * ‖A‖)), by positivity, fun h hh => ⟨?_, ?_, ?_⟩⟩
  · exact ((hC h hh).trans (le_abs_self C)).trans (le_max_left _ _)
  · exact (h1 h hh).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hh.1)
  · exact (h2 h hh).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))

theorem act_transpose_le (M : Mat n) (v : Vec n) : ‖act Mᵀ v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := norm_act_le Mᵀ v
  rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] at h

/-- `Q_h` is `h B Bᵀ` up to a term of order `h²`, and it is of order `h` -/
theorem Gram_bounds (A B : Mat n) (T : ℝ) : ∃ c, 0 ≤ c ∧ ∀ h ∈ Icc 0 T, ∀ v : Vec n,
    quad (Gram A (B * Bᵀ) h) v ≤ c * h * ‖v‖ ^ 2 ∧
    quad (Gram A (B * Bᵀ) h) v ≤ h * ‖act Bᵀ v‖ ^ 2 + c * h ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨c, hc0, hc⟩ := Phi_bounds A T
  refine ⟨(c * ‖B‖) ^ 2 + (2 * ‖B‖ * (c * ‖B‖) + (c * ‖B‖) ^ 2 * |T|), by positivity,
    fun h hh v => ?_⟩
  have hi : ∀ a b, IntervalIntegrable (fun t => ‖act (Phi A t * B)ᵀ v‖ ^ 2) volume a b :=
    fun a b => (continuous_quadPhi A B v).intervalIntegrable _ _
  have b1 : ∀ t ∈ Icc 0 h, ‖act (Phi A t * B)ᵀ v‖ ^ 2 ≤ (c * ‖B‖) ^ 2 * ‖v‖ ^ 2 := fun t ht => by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((act_transpose_le _ _).trans ?_) 2
    refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (hc t ⟨ht.1, ht.2.trans hh.2⟩).1 (norm_nonneg _)
  have b2 : ∀ t ∈ Icc 0 h, ‖act (Phi A t * B)ᵀ v‖ ^ 2 ≤ ‖act Bᵀ v‖ ^ 2
      + (2 * ‖B‖ * (c * ‖B‖) + (c * ‖B‖) ^ 2 * |T|) * h * ‖v‖ ^ 2 := fun t ht => by
    have e : act (Phi A t * B)ᵀ v = act Bᵀ v + act ((Phi A t - 1) * B)ᵀ v := by
      have : (Phi A t * B)ᵀ = Bᵀ - (-(((Phi A t - 1) * B)ᵀ)) := by
        rw [sub_mul, one_mul, transpose_sub]; abel
      rw [this, sub_act, show -(((Phi A t - 1) * B)ᵀ) = (-1 : ℝ) • ((Phi A t - 1) * B)ᵀ by simp,
        smul_act]; simp
    have n1 : ‖act ((Phi A t - 1) * B)ᵀ v‖ ≤ (c * ‖B‖) * t * ‖v‖ := by
      refine (act_transpose_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      have := mul_le_mul_of_nonneg_right (hc t ⟨ht.1, ht.2.trans hh.2⟩).2.1 (norm_nonneg B)
      linarith
    have n2 : ‖act Bᵀ v‖ ≤ ‖B‖ * ‖v‖ := act_transpose_le _ _
    have n3 : ‖act (Phi A t * B)ᵀ v‖ ≤ ‖act Bᵀ v‖ + (c * ‖B‖) * t * ‖v‖ := by
      rw [e]; exact (norm_add_le _ _).trans (by linarith)
    have hT : t ≤ |T| := ht.2.trans (hh.2.trans (le_abs_self T))
    have hcB : 0 ≤ c * ‖B‖ := by positivity
    have ht0 := ht.1
    have hh0 := hh.1
    calc _ ≤ (‖act Bᵀ v‖ + (c * ‖B‖) * t * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n3 2
      _ = ‖act Bᵀ v‖ ^ 2 + 2 * ((c * ‖B‖) * t * ‖v‖) * ‖act Bᵀ v‖
          + (c * ‖B‖) ^ 2 * ‖v‖ ^ 2 * (t * t) := by ring
      _ ≤ ‖act Bᵀ v‖ ^ 2 + 2 * ((c * ‖B‖) * h * ‖v‖) * (‖B‖ * ‖v‖)
          + (c * ‖B‖) ^ 2 * ‖v‖ ^ 2 * (|T| * h) := by
          have := ht.2
          gcongr
      _ = _ := by ring
  rw [quad_Gram]
  have h1 := intervalIntegral.integral_mono_on hh.1 (hi 0 h) (by simp) b1
  have h2 := intervalIntegral.integral_mono_on hh.1 (hi 0 h) (by simp) b2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 h2
  have hh0 := hh.1
  constructor
  · refine h1.trans ?_
    have : 0 ≤ (2 * ‖B‖ * (c * ‖B‖) + (c * ‖B‖) ^ 2 * |T|) * h * ‖v‖ ^ 2 := by positivity
    nlinarith
  · refine h2.trans ?_
    have : 0 ≤ (c * ‖B‖) ^ 2 * h ^ 2 * ‖v‖ ^ 2 := by positivity
    nlinarith

/-! ## independence of the source and of `V` -/

/-- independence passes to everything known up to null sets -/
theorem indep_of_bar {F' : Filtration ℝ mΩ} {s : ℝ} {f : Ω → Vec n} 
    (h : Indep (F' s) (MeasurableSpace.comap f inferInstance) P) {β : Type*} [MeasurableSpace β]
    {y : Ω → β} (hy : Measurable[Fbar F' P s] y) : IndepFun y f P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C D hC hD
  obtain ⟨G, hG, he⟩ := hy hC
  have h1 : P (y ⁻¹' C ∩ f ⁻¹' D) = P (G ∩ f ⁻¹' D) := measure_congr (he.inter .rfl)
  rw [h1, measure_congr he]
  exact (Indep_iff _ _ P).1 h G _ hG ⟨D, hD, rfl⟩

/-- the σ-algebra of the whole path of `W`, as a filtration that does not move -/
def allW (hW : IsWiener F P W) : Filtration ℝ mΩ where
  seq _ := MeasurableSpace.comap (fun ω (t : Ici (0 : ℝ)) => W t ω) inferInstance
  mono' _ _ _ := le_rfl
  le' _ := (Measurable.of_eval fun t : Ici (0 : ℝ) => hW.meas t.2).comap_le

theorem W_all (hW : IsWiener F P W) {t s : ℝ} (ht : 0 ≤ t) : Measurable[allW hW s] (W t) := by
  have h1 : Measurable[allW hW s] (fun ω (t : Ici (0 : ℝ)) => W t ω) := comap_measurable _
  exact (measurable_pi_apply (⟨t, ht⟩ : Ici (0 : ℝ))).comp h1

/-- `X_t` is, up to a null set, a function of the path of `W` -/
theorem X_all (hW : IsWiener F P W) (hX : IsSource P A B W X) {t s : ℝ} (ht : 0 ≤ t) :
    Measurable[Fbar (allW hW) P s] (X t) := by
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      act (Phi A (t - grid 0 t N (k + 1)) * B)
        (W (grid 0 t N (k + 1)) ω - W (grid 0 t N k) ω)) atTop (𝓝 (X t ω)) := by
    filter_upwards [hX.equation, X_eq_noise hW hX t] with ω hω h2
    rw [h2]
    exact tendsto_sum (x := fun r => X r ω) (b := fun r => W r ω) le_rfl ht (hX.continuous ω) hω
  refine known_of_tendsto (fun N => ?_) hlim
  have h0 : ∀ j, 0 ≤ grid 0 t N j := fun j => by
    have := grid_mono ht N (Nat.zero_le j); rwa [grid_zero] at this
  have hm : Measurable[allW hW s] fun ω => ∑ k ∈ Finset.range (N + 1),
      act (Phi A (t - grid 0 t N (k + 1)) * B)
        (W (grid 0 t N (k + 1)) ω - W (grid 0 t N k) ω) :=
    Finset.measurable_fun_sum _ fun k _ =>
      (measurable_act _).comp ((W_all hW (h0 _)).sub (W_all hW (h0 _)))
  exact hm.mono F_le_Fbar le_rfl

/-- the source is independent of every measurable function of the path of `V` -/
theorem indep_X_V (hW : IsWiener F P W) (hWV : IndepProcesses P W V)
    {φ : (Ici (0 : ℝ) → Vec n) → Vec n} (hφ : Measurable φ)
    (hV : ∀ t, 0 ≤ t → Measurable (V t)) {β : Type*} [MeasurableSpace β] {y : Ω → β}
    (hy : Measurable[Fbar (allW hW) P 0] y) :
    IndepFun y (fun ω => φ fun t => V t ω) P := by
  have mV : Measurable fun ω (t : Ici (0 : ℝ)) => V t ω := Measurable.of_eval fun t => hV t t.2
  refine indep_of_bar (F' := allW hW) ?_ hy
  refine indep_of_indep_of_le_right hWV ?_
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨φ ⁻¹' D, hφ hD, rfl⟩

end TSU
