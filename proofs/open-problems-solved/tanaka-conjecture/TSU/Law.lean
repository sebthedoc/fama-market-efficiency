import TSU.Noise
import TSU.Second

/-!
# Layer (c2): 2.1: law of the noise, and its independence of the past
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W X : ℝ → Ω → Vec n} {A B : Mat n}

theorem IsWiener.meas (hW : IsWiener F P W) {t : ℝ} (ht : 0 ≤ t) : Measurable (W t) :=
  (hW.adapted t ht).mono (F.le t) le_rfl

/-- characteristic function of an increment -/
theorem IsWiener.char (hW : IsWiener F P W) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (η : Vec n) :
    ∫ ω, Complex.exp ((inner ℝ (W t ω - W s ω) η : ℝ) * Complex.I) ∂P
      = Complex.exp ((-((t - s) * ‖η‖ ^ 2 / 2) : ℝ)) := by
  have hm : Measurable fun ω => W t ω - W s ω := (hW.meas (hs.trans hst)).sub (hW.meas hs)
  have hS : ((t - s) • (1 : Mat n)).PosSemidef := PosSemidef.one.smul (sub_nonneg.2 hst)
  have h := charFun_multivariateGaussian (μ := (0 : Vec n)) hS η
  rw [← hW.law s t hs hst, charFun_apply, integral_map hm.aemeasurable (by fun_prop)] at h
  rw [h]
  congr 1
  rw [smul_mulVec, one_mulVec, dotProduct_smul, EuclideanSpace.real_norm_sq_eq]
  simp only [inner_zero_right, dotProduct, smul_eq_mul]
  push_cast
  simp [sq]

/-- Joint characteristic function of successive increments, on an event of the past. -/
theorem IsWiener.char_prod (hW : IsWiener F P W) {u : ℕ → ℝ} (hu : Monotone u) (hu0 : 0 ≤ u 0)
    (η : ℕ → Vec n) {G : Set Ω} (hG : MeasurableSet[F (u 0)] G) (N : ℕ) :
    ∫ ω, G.indicator (fun _ => (1 : ℂ)) ω * ∏ k ∈ Finset.range N,
        Complex.exp ((inner ℝ (W (u (k + 1)) ω - W (u k) ω) (η k) : ℝ) * Complex.I) ∂P
      = (P.real G : ℂ) * ∏ k ∈ Finset.range N,
        Complex.exp ((-((u (k + 1) - u k) * ‖η k‖ ^ 2 / 2) : ℝ)) := by
  have hpos : ∀ k, 0 ≤ u k := fun k => hu0.trans (hu (Nat.zero_le k))
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    rw [integral_indicator_const _ (F.le _ _ hG)]; simp
  | succ N ih =>
    simp_rw [Finset.prod_range_succ, ← mul_assoc]
    set Z : Ω → ℂ := fun ω => G.indicator (fun _ => (1 : ℂ)) ω * ∏ k ∈ Finset.range N,
        Complex.exp ((inner ℝ (W (u (k + 1)) ω - W (u k) ω) (η k) : ℝ) * Complex.I) with hZ
    set E : Vec n → ℂ := fun y => Complex.exp ((inner ℝ y (η N) : ℝ) * Complex.I) with hE
    have mE : Measurable E := by fun_prop
    have mZ : Measurable[F (u N)] Z := by
      refine Measurable.mul ?_ ?_
      · exact (measurable_const.indicator hG).mono (F.mono (hu (Nat.zero_le N))) le_rfl
      · refine Finset.measurable_fun_prod _ fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have m1 : Measurable[F (u N)] (W (u (k + 1))) :=
          (hW.adapted _ (hpos _)).mono (F.mono (hu (Nat.succ_le_of_lt hk'))) le_rfl
        have m2 : Measurable[F (u N)] (W (u k)) :=
          (hW.adapted _ (hpos _)).mono (F.mono (hu hk'.le)) le_rfl
        have m3 : Measurable fun y : Vec n =>
            Complex.exp ((inner ℝ y (η k) : ℝ) * Complex.I) := by fun_prop
        exact m3.comp (m1.sub m2)
    have hm : Measurable fun ω => W (u (N + 1)) ω - W (u N) ω :=
      (hW.meas (hpos _)).sub (hW.meas (hpos _))
    have hind : IndepFun Z (fun ω => W (u (N + 1)) ω - W (u N) ω) P := by
      have h1 := (hW.indep (u N) (u (N + 1)) (hpos _) (hu (Nat.le_succ N))).symm
      exact indep_of_indep_of_le_left h1 mZ.comap_le
    have h2 := (hind.comp measurable_id mE).integral_fun_mul_eq_mul_integral
      (mZ.mono (F.le _) le_rfl).aestronglyMeasurable (mE.comp hm).aestronglyMeasurable
    have h3 := hW.char (hpos N) (hu (Nat.le_succ N)) (η N)
    simp only [Function.comp, id] at h2
    change ∫ ω, Z ω * E (W (u (N + 1)) ω - W (u N) ω) ∂P = _
    rw [h2, ih]
    change _ * ∫ ω, Complex.exp ((inner ℝ (W (u (N + 1)) ω - W (u N) ω) (η N) : ℝ) * Complex.I) ∂P = _
    rw [h3]

theorem inner_act (M : Mat n) (x y : Vec n) : inner ℝ (act M x) y = inner ℝ x (act Mᵀ y) := by
  simp only [act, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose]

theorem continuous_quadPhi (A B : Mat n) (ξ : Vec n) :
    Continuous fun v => ‖act (Phi A v * B)ᵀ ξ‖ ^ 2 := by
  have h : Continuous fun v => act (Phi A v * B)ᵀ ξ := by
    unfold act
    exact (PiLp.continuous_toLp 2 _).comp
      (Continuous.matrix_mulVec (((continuous_Phi A).mul continuous_const).matrix_transpose)
        continuous_const)
  fun_prop

theorem norm_sq_act (A B : Mat n) (ξ : Vec n) (v : ℝ) :
    ‖act (Phi A v * B)ᵀ ξ‖ ^ 2 = quad (Phi A v * (B * Bᵀ) * (Phi A v)ᵀ) ξ := by
  rw [EuclideanSpace.real_norm_sq_eq, quad]
  have : ∑ i, (act (Phi A v * B)ᵀ ξ).ofLp i ^ 2
      = ((Phi A v * B)ᵀ *ᵥ ξ.ofLp) ⬝ᵥ ((Phi A v * B)ᵀ *ᵥ ξ.ofLp) := by
    simp [act, dotProduct, sq]
  rw [this, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
    dotProduct_comm, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem quad_Gram (A B : Mat n) (ξ : Vec n) (h : ℝ) :
    quad (Gram A (B * Bᵀ) h) ξ = ∫ v in (0 : ℝ)..h, ‖act (Phi A v * B)ᵀ ξ‖ ^ 2 := by
  have hc : Continuous fun v => Phi A v * (B * Bᵀ) * (Phi A v)ᵀ :=
    ((continuous_Phi A).mul continuous_const).mul (continuous_Phi A).matrix_transpose
  have hi : ∀ i j, Continuous fun v => ξ i * ((Phi A v * (B * Bᵀ) * (Phi A v)ᵀ) i j * ξ j) :=
    fun i j => continuous_const.mul ((hc.matrix_elem i j).mul continuous_const)
  simp_rw [norm_sq_act, quad, dotProduct, mulVec, dotProduct, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => hi i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hi i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rfl

theorem Gram_psd (A B : Mat n) {h : ℝ} (hh : 0 ≤ h) : (Gram A (B * Bᵀ) h).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [Gram, conjTranspose_apply, of_apply, star_trivial]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have : (Phi A v * (B * Bᵀ) * (Phi A v)ᵀ)ᵀ = Phi A v * (B * Bᵀ) * (Phi A v)ᵀ := by
      simp [Matrix.mul_assoc]
    exact congrFun (congrFun this i) j
  · have := quad_Gram A B (WithLp.toLp 2 v) h
    simp only [quad] at this
    rw [star_trivial, this]
    exact intervalIntegral.integral_nonneg hh fun _ _ => sq_nonneg _

/-- the noise of the source between `s` and `t` -/
noncomputable def noise (A : Mat n) (X : ℝ → Ω → Vec n) (s t : ℝ) (ω : Ω) : Vec n :=
  X t ω - act (Phi A (t - s)) (X s ω)

theorem measurable_noise (hX : IsSource P A B W X) (s t : ℝ) : Measurable (noise A X s t) :=
  (hX.measurable t).sub ((measurable_act _).comp (hX.measurable s))

theorem char_noise (hW : IsWiener F P W) (hX : IsSource P A B W X) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {G : Set Ω} (hG : MeasurableSet[F s] G) (ξ : Vec n) :
    ∫ ω, G.indicator (fun _ => (1 : ℂ)) ω
        * Complex.exp ((inner ℝ (noise A X s t ω) ξ : ℝ) * Complex.I) ∂P
      = (P.real G : ℂ) * Complex.exp ((-(quad (Gram A (B * Bᵀ) (t - s)) ξ / 2) : ℝ)) := by
  -- the approximating sums
  set S : ℕ → Ω → Vec n := fun N ω => ∑ k ∈ Finset.range (N + 1),
      act (Phi A (t - grid s t N (k + 1)) * B)
        (W (grid s t N (k + 1)) ω - W (grid s t N k) ω) with hS
  have hg0 : ∀ N k, 0 ≤ grid s t N k := fun N k => hs.trans (by
    have := grid_mono hst N (Nat.zero_le k); rwa [grid_zero] at this)
  have mS : ∀ N, Measurable (S N) := fun N => Finset.measurable_fun_sum _ fun k _ =>
    (measurable_act _).comp ((hW.meas (hg0 _ _)).sub (hW.meas (hg0 _ _)))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => S N ω) atTop (𝓝 (noise A X s t ω)) := by
    filter_upwards [hX.equation] with ω hω
    exact tendsto_sum (x := fun r => X r ω) (b := fun r => W r ω) hs hst (hX.continuous ω) hω
  have hGm : MeasurableSet G := F.le _ _ hG
  have left : Tendsto (fun N => ∫ ω, G.indicator (fun _ => (1 : ℂ)) ω
      * Complex.exp ((inner ℝ (S N ω) ξ : ℝ) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, G.indicator (fun _ => (1 : ℂ)) ω
        * Complex.exp ((inner ℝ (noise A X s t ω) ξ : ℝ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
      (integrable_const _) (fun N => ?_) ?_
    · have m1 : Measurable fun ω => Complex.exp ((inner ℝ (S N ω) ξ : ℝ) * Complex.I) := by
        have m2 : Measurable fun y : Vec n =>
          Complex.exp ((inner ℝ y ξ : ℝ) * Complex.I) := by fun_prop
        exact m2.comp (mS N)
      exact ((measurable_const.indicator hGm).mul m1).aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases h : ω ∈ G <;> simp [h]
    · filter_upwards [hlim] with ω hω
      refine Tendsto.const_mul _ ?_
      have hc : Continuous fun y : Vec n =>
        Complex.exp ((inner ℝ y ξ : ℝ) * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp hω
  have eq : ∀ N, ∫ ω, G.indicator (fun _ => (1 : ℂ)) ω
      * Complex.exp ((inner ℝ (S N ω) ξ : ℝ) * Complex.I) ∂P
      = (P.real G : ℂ) * Complex.exp ((-((∑ k ∈ Finset.range (N + 1),
        (grid s t N (k + 1) - grid s t N k)
          * ‖act (Phi A (t - grid s t N (k + 1)) * B)ᵀ ξ‖ ^ 2) / 2) : ℝ)) := by
    intro N
    have h1 := hW.char_prod (grid_mono hst N) (hg0 N 0)
      (fun k => act (Phi A (t - grid s t N (k + 1)) * B)ᵀ ξ) (G := G)
      (by rw [grid_zero]; exact hG) (N + 1)
    have h2 : ∀ ω, Complex.exp ((inner ℝ (S N ω) ξ : ℝ) * Complex.I)
        = ∏ k ∈ Finset.range (N + 1), Complex.exp ((inner ℝ (W (grid s t N (k + 1)) ω
          - W (grid s t N k) ω) (act (Phi A (t - grid s t N (k + 1)) * B)ᵀ ξ) : ℝ)
            * Complex.I) := by
      intro ω
      rw [← Complex.exp_sum, hS, sum_inner, Complex.ofReal_sum, Finset.sum_mul]
      simp_rw [inner_act]
    simp_rw [h2]
    rw [h1, ← Complex.exp_sum, ← Complex.ofReal_sum]
    congr 3
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  have right := (tendsto_riemann (g := fun v => ‖act (Phi A (t - v) * B)ᵀ ξ‖ ^ 2)
    ((continuous_quadPhi A B ξ).comp (continuous_const.sub continuous_id)) hst)
  have e : ∫ v in s..t, ‖act (Phi A (t - v) * B)ᵀ ξ‖ ^ 2
      = quad (Gram A (B * Bᵀ) (t - s)) ξ := by
    rw [quad_Gram, intervalIntegral.integral_comp_sub_left
      (fun v => ‖act (Phi A v * B)ᵀ ξ‖ ^ 2) t, sub_self]
  rw [e] at right
  have right2 : Tendsto (fun N : ℕ => (P.real G : ℂ) * Complex.exp ((-((∑ k ∈ Finset.range (N + 1),
        (grid s t N (k + 1) - grid s t N k)
          * ‖act (Phi A (t - grid s t N (k + 1)) * B)ᵀ ξ‖ ^ 2) / 2) : ℝ))) atTop
      (𝓝 ((P.real G : ℂ) * Complex.exp ((-(quad (Gram A (B * Bᵀ) (t - s)) ξ / 2) : ℝ)))) := by
    refine Tendsto.const_mul _ ?_
    have hc : Continuous fun y : ℝ => Complex.exp ((-(y / 2) : ℝ)) := by fun_prop
    exact (hc.tendsto _).comp right
  simp_rw [eq] at left
  exact tendsto_nhds_unique left right2

/-- The law of the noise on an event of the past. -/
theorem map_restrict_noise (hW : IsWiener F P W) (hX : IsSource P A B W X) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {G : Set Ω} (hG : MeasurableSet[F s] G) :
    (P.restrict G).map (noise A X s t)
      = P G • multivariateGaussian (0 : Vec n) (Gram A (B * Bᵀ) (t - s)) := by
  have mw := measurable_noise hX s t
  have hGm : MeasurableSet G := F.le _ _ hG
  have : IsFiniteMeasure (P G • multivariateGaussian (0 : Vec n) (Gram A (B * Bᵀ) (t - s))) :=
    ⟨by simp [measure_lt_top]⟩
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_apply, integral_map mw.aemeasurable (by fun_prop), charFun_apply,
    integral_smul_measure, ← charFun_apply,
    charFun_multivariateGaussian (Gram_psd A B (sub_nonneg.2 hst))]
  have h := char_noise hW hX hs hst hG ξ
  have e : ∀ ω, G.indicator (fun _ => (1 : ℂ)) ω
        * Complex.exp ((inner ℝ (noise A X s t ω) ξ : ℝ) * Complex.I)
      = G.indicator (fun ω => Complex.exp ((inner ℝ (noise A X s t ω) ξ : ℝ) * Complex.I)) ω := by
    intro ω; by_cases h : ω ∈ G <;> simp [h]
  simp_rw [e] at h
  rw [integral_indicator hGm] at h
  rw [h, Complex.real_smul]
  congr 2
  simp only [inner_zero_right, quad]
  push_cast; ring

/-- **2.1**, law. -/
theorem law_noise (hW : IsWiener F P W) (hX : IsSource P A B W X) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    P.map (noise A X s t) = multivariateGaussian (0 : Vec n) (Gram A (B * Bᵀ) (t - s)) := by
  have := map_restrict_noise hW hX hs hst (G := univ) (@MeasurableSet.univ _ (F s))
  simpa using this

/-- The past `F_s` together with all sets that differ from one of its members by a null set. -/
@[instance_reducible]
def Fbar (F : Filtration ℝ mΩ) (P : Measure Ω) (s : ℝ) : MeasurableSpace Ω :=
  eventuallyMeasurableSpace (F s) (ae P)

theorem Fbar_mono {s t : ℝ} (h : s ≤ t) : Fbar F P s ≤ Fbar F P t := by
  rintro G ⟨G', hG', he⟩
  exact ⟨G', F.mono h _ hG', he⟩

/-- **2.1**, independence: the noise after `s` is independent of every random variable that is
known at `s` up to null sets. -/
theorem indep_noise (hW : IsWiener F P W) (hX : IsSource P A B W X) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {β : Type*} [MeasurableSpace β] {y : Ω → β} (hy : Measurable[Fbar F P s] y) :
    IndepFun y (noise A X s t) P := by
  have mw := measurable_noise hX s t
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C D hC hD
  obtain ⟨G, hG, he⟩ := hy hC
  have h1 : P (y ⁻¹' C ∩ noise A X s t ⁻¹' D) = P (G ∩ noise A X s t ⁻¹' D) :=
    measure_congr (he.inter .rfl)
  have h2 := congrArg (fun μ => μ D) (map_restrict_noise hW hX hs hst hG)
  simp only [Measure.map_apply mw hD, Measure.restrict_apply (mw hD), smul_apply,
    smul_eq_mul] at h2
  rw [h1, inter_comm, h2, measure_congr he, ← law_noise hW hX hs hst, Measure.map_apply mw hD]

end TSU
