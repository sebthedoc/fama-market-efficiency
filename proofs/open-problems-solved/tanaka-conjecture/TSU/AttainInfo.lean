import TSU.AttainIndep
import TSU.AttainDir

/-! # Section 8 (iii)-(v): the information of the whole path, from a causal filter on grids -/

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Matrix
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B C : Mat n}

/-- the observations at the grid times, from the increments -/
def pos : ∀ k, Dat n k → ℕ → Vec n
  | 0 => fun _ _ => 0
  | k + 1 => fun d i => if i ≤ k then pos k d.1 i else pos k d.1 k + d.2

theorem measurable_pos : ∀ k, Measurable (pos (n := n) k)
  | 0 => measurable_const
  | k + 1 => by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : ∀ i, Measurable fun d : Dat n k × Vec n => pos k d.1 i := fun i =>
      (measurable_pi_iff.1 (measurable_pos k) i).comp measurable_fst
    change Measurable fun d : Dat n k × Vec n => if i ≤ k then pos k d.1 i else pos k d.1 k + d.2
    by_cases h : i ≤ k
    · simp only [h, ite_true]; exact h1 i
    · simp only [h, ite_false]; exact (h1 k).add measurable_snd

theorem pos_datum {ξ : ℕ → Ω → Vec n} {y : ℕ → Vec n} {ω : Ω} (h0 : y 0 = 0)
    (h : ∀ j, ξ j ω = y (j + 1) - y j) : ∀ k, ∀ i ≤ k, pos k (datum ξ k ω) i = y i
  | 0, i, hi => by obtain rfl := Nat.le_zero.1 hi; exact h0.symm
  | k + 1, i, hi => by
    change (if i ≤ k then pos k (datum ξ k ω) i else pos k (datum ξ k ω) k + ξ k ω) = y i
    by_cases hk : i ≤ k
    · rw [ite_eq_left hk, pos_datum h0 h k i hk]
    · have e : i = k + 1 := by omega
      rw [ite_eq_right hk, pos_datum h0 h k k le_rfl, h, e]; abel

/-- the observations, driven by the noise of `V` -/
def Observes (C : Mat n) (X V Y : ℝ → Ω → Vec n) : Prop :=
  ∀ ω t, 0 ≤ t → Y t ω = (∫ s in (0 : ℝ)..t, act C (X s ω)) + (V t ω - V 0 ω)

/-- `z` is a causal filter for the observations at the times of the grid `t`, with mean square
error at most `G` in the directions seen by the sensor. -/
structure GridFilter (P : Measure Ω) (C : Mat n) (X Y : ℝ → Ω → Vec n) (T : ℝ) (t : ℕ → ℝ)
    (G : ℝ) (z : ℕ → (ℕ → Vec n) → Vec n) : Prop where
  meas : ∀ j, Measurable (z j)
  causal : ∀ j y y', (∀ i ≤ j, y i = y' i) → z j y = z j y'
  good : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
    Integrable (fun ω => ‖act C (X s ω - z j fun i => Y (t i) ω)‖ ^ 2) P ∧
      ∫ ω, ‖act C (X s ω - z j fun i => Y (t i) ω)‖ ^ 2 ∂P ≤ G

theorem klDiv_grid (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hX : IsSource P A B W X) (hYm : ∀ t, Measurable (Y t)) (hY : Observes C X V Y) {T : ℝ}
    {t : ℕ → ℝ} (mono : Monotone t) (h0 : t 0 = 0) (hT : ∀ j, t j ≤ T) {G : ℝ}
    {z : ℕ → (ℕ → Vec n) → Vec n} (hz : GridFilter P C X Y T t G z) {m : ℕ}
    (U : Finset (Icc (0 : ℝ) T)) (hU : ∀ u ∈ U, ∃ j ≤ m, t j = u) :
    klDiv (P.map fun ω => (path T X ω, U.restrict (path T Y ω)))
      ((P.map (path T X)).prod (P.map fun ω => U.restrict (path T Y ω)))
      ≤ ENNReal.ofReal (T * G / 2) := by
  have hp : ∀ j, 0 ≤ t j := fun j => h0.ge.trans (mono (Nat.zero_le j))
  have hG : 0 ≤ G := (integral_nonneg fun _ => sq_nonneg _).trans
    (hz.good 0 (t 0) ⟨le_rfl, mono (Nat.le_succ 0)⟩).2
  set S := signal T t C X with hS
  have mS : Measurable S := measurable_signal hp hT hX.continuous fun s _ => hX.measurable s
  set N : ℕ → Ω → Vec n := fun j ω => V (t (j + 1)) ω - V (t j) ω with hN
  have mN : ∀ j, Measurable (N j) := fun j => (hV.meas (hp _)).sub (hV.meas (hp _))
  set a : ℕ → ((Icc (0 : ℝ) T → Vec n) × (ℕ → Vec n)) → Vec n :=
    fun k θ => if t k < t (k + 1) then θ.2 k else 0 with ha
  have ma : ∀ k, Measurable (a k) := fun k => by
    by_cases h : t k < t (k + 1)
    · simp only [ha, h, ite_true]; exact (measurable_pi_apply k).comp measurable_snd
    · simp only [ha, h, ite_false]; exact measurable_const
  set b : ∀ k, Dat n k → Vec n := fun k d => (t (k + 1) - t k) • act C (z k (pos k d)) with hb
  have mb : ∀ k, Measurable (b k) := fun k =>
    ((measurable_act C).comp ((hz.meas k).comp (measurable_pos k))).const_smul (t (k + 1) - t k)
  set ξ : ℕ → Ω → Vec n := fun j ω => a j (S ω) + N j ω with hξ
  have ea : ∀ k ω, a k (S ω) = ∫ s in t k..t (k + 1), act C (X s ω) := fun k ω => by
    by_cases h : t k < t (k + 1)
    · simp only [ha, h, ite_true]; rfl
    · have e : t (k + 1) = t k := le_antisymm (not_lt.1 h) (mono (Nat.le_succ k))
      simp only [ha, h, ite_false]
      rw [e, intervalIntegral.integral_same]
  have hinc : ∀ ω j, ξ j ω = Y (t (j + 1)) ω - Y (t j) ω := fun ω j => by
    simp only [hξ, hN]
    rw [ea, hY ω _ (hp _), hY ω _ (hp _), ← intervalIntegral.integral_interval_sub_left
      (drift_ii hX.continuous ω le_rfl (hp (j + 1))) (drift_ii hX.continuous ω le_rfl (hp j))]
    abel
  have hy0 : ∀ ω, Y (t 0) ω = 0 := fun ω => by rw [h0, hY ω 0 le_rfl]; simp
  have hpos : ∀ ω k, ∀ i ≤ k, pos k (datum ξ k ω) i = Y (t i) ω := fun ω =>
    pos_datum (y := fun i => Y (t i) ω) (hy0 ω) (hinc ω)
  have hc : ∀ k < m, StepCost P S (datum ξ k) (t (k + 1) - t k) (a k) (b k)
      ((t (k + 1) - t k) * (G / 2)) := fun k _ => by
    by_cases h : t k < t (k + 1)
    · right
      have hh : 0 < t (k + 1) - t k := sub_pos.2 h
      have mZ : Measurable fun ω => z k fun i => Y (t i) ω :=
        (hz.meas k).comp (measurable_pi_iff.2 fun i => hYm (t i))
      have e : ∀ ω, a k (S ω) - b k (datum ξ k ω)
          = ∫ s in t k..t (k + 1), act C (X s ω - z k fun i => Y (t i) ω) := fun ω => by
        simp only [act_sub]
        rw [intervalIntegral.integral_sub (drift_ii hX.continuous ω (hp _) (hp _)) (by simp),
          intervalIntegral.integral_const, ea, hb]
        simp only
        rw [hz.causal k _ _ (hpos ω k)]
      have mI : Measurable fun ω => ∫ s in t k..t (k + 1),
          act C (X s ω - z k fun i => Y (t i) ω) := by
        simp_rw [← e]
        exact ((ma k).comp mS).sub ((mb k).comp (measurable_datum fun j _ =>
          ((ma j).comp mS).add (mN j)))
      have := mean_sq_integral (P := P) (u := fun s ω => act C (X s ω - z k fun i => Y (t i) ω))
        (fun ω => (continuous_act C).comp_continuousOn ((hX.continuous ω).sub continuousOn_const))
        (fun s => (measurable_act C).comp ((hX.measurable s).sub mZ)) (hp k) h.le (hz.good k) mI
      simp only [← e] at this
      refine ⟨hh, this.1, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      refine this.2.trans (le_of_eq ?_)
      ring
    · left
      have e : t (k + 1) - t k = 0 := sub_eq_zero.2 (le_antisymm (not_lt.1 h) (mono (Nat.le_succ k)))
      exact ⟨fun θ => by simp only [ha, h, ite_false], fun d => by simp only [hb, e, zero_smul]⟩
  have main := klDiv_chain' (P := P) (U := S) mS mN
    (fun k => hV.law (t k) (t (k + 1)) (hp k) (mono (Nat.le_succ k)))
    (fun k => indep_signal hW hV hI hX mono (hp 0) hT k) ma mb hc
  have hsum : ∑ k ∈ Finset.range m, ENNReal.ofReal ((t (k + 1) - t k) * (G / 2))
      ≤ ENNReal.ofReal (T * G / 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.2 (mono (Nat.le_succ k))) (by positivity), ← Finset.sum_mul,
      Finset.sum_range_sub, h0, sub_zero]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hT m])
  refine le_trans ?_ (main.trans hsum)
  choose! j hj1 hj2 using hU
  set ψ : Dat n m → (U → Vec n) := fun d u => pos m d (j u) with hψ
  have mψ : Measurable ψ := measurable_pi_iff.2 fun u =>
    measurable_pi_iff.1 (measurable_pos m) (j u)
  have mD : Measurable (datum ξ m) := measurable_datum fun i _ => ((ma i).comp mS).add (mN i)
  have e1 : (fun ω => U.restrict (path T Y ω)) = ψ ∘ datum ξ m := by
    funext ω u
    simp only [hψ, Function.comp]
    rw [hpos ω m _ (hj1 u u.2), hj2 u u.2]; rfl
  have e2 : (fun ω => (path T X ω, U.restrict (path T Y ω)))
      = Prod.map Prod.fst ψ ∘ fun ω => (S ω, datum ξ m ω) := by
    funext ω
    exact Prod.ext rfl (congrFun e1 ω)
  have e3 : path T X = Prod.fst ∘ S := rfl
  have pS : IsProbabilityMeasure (P.map S) := isProb_map mS.aemeasurable
  have pD : IsProbabilityMeasure (P.map (datum ξ m)) := isProb_map mD.aemeasurable
  have pJ : IsProbabilityMeasure (P.map fun ω => (S ω, datum ξ m ω)) :=
    isProb_map (mS.prodMk mD).aemeasurable
  rw [e2, e1, e3, ← Measure.map_map (measurable_fst.prodMap mψ) (mS.prodMk mD),
    ← Measure.map_map measurable_fst mS, ← Measure.map_map mψ mD,
    Measure.map_prod_map _ _ measurable_fst mψ]
  exact klDiv_map_le _ _ (measurable_fst.prodMap mψ)

/-- **(iv), (v)**: the whole path -/
theorem klDiv_paths (hW : IsWiener F P W) (hV : IsWiener F P V) (hI : IndepProcesses P W V)
    (hX : IsSource P A B W X) (hYm : ∀ t, Measurable (Y t)) (hY : Observes C X V Y) {T : ℝ}
    (hT : 0 ≤ T) {τ : ℝ} (hτ : 0 ≤ τ)
    (H : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ t : ℕ → ℝ, Monotone t → t 0 = 0 → (∀ j, t j ≤ T) →
      (∀ j, t (j + 1) - t j ≤ d) → ∃ z, GridFilter P C X Y T t (τ + ε) z) :
    klDiv (P.map fun ω => (path T X ω, path T Y ω)) ((P.map (path T X)).prod (P.map (path T Y)))
      ≤ ENNReal.ofReal (T * τ / 2) := by
  have mX : Measurable (path T X) := measurable_pi_iff.2 fun s => hX.measurable s
  have mY : Measurable (path T Y) := measurable_pi_iff.2 fun s => hYm s
  have p1 : IsProbabilityMeasure (P.map (path T X)) := isProb_map mX.aemeasurable
  have p2 : IsProbabilityMeasure (P.map (path T Y)) := isProb_map mY.aemeasurable
  have p3 : IsProbabilityMeasure (P.map fun ω => (path T X ω, path T Y ω)) :=
    isProb_map (mX.prodMk mY).aemeasurable
  set g : ∀ U : Finset (Icc (0 : ℝ) T), (Icc (0 : ℝ) T → Vec n) × (Icc (0 : ℝ) T → Vec n) →
    (Icc (0 : ℝ) T → Vec n) × (U → Vec n) := fun U p => (p.1, U.restrict p.2) with hg
  have mg : ∀ U, Measurable (g U) := fun U =>
    measurable_fst.prodMk ((Finset.measurable_restrict U).comp measurable_snd)
  have mono : ∀ U U' : Finset (Icc (0 : ℝ) T), U ⊆ U' →
      MeasurableSpace.comap (g U) inferInstance ≤ MeasurableSpace.comap (g U') inferInstance := by
    intro U U' h
    set k : (U' → Vec n) → (U → Vec n) := fun f u => f ⟨u, h u.2⟩ with hk
    have mk : Measurable k := measurable_pi_iff.2 fun u => measurable_pi_apply _
    have e : g U = Prod.map id k ∘ g U' := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_id.prodMap mk).comap_le)
  have low : ∀ ε : ℝ, 0 < ε → ∀ U, klDiv ((P.map fun ω => (path T X ω, path T Y ω)).map (g U))
      (((P.map (path T X)).prod (P.map (path T Y))).map (g U))
      ≤ ENNReal.ofReal (T * (τ + ε) / 2) := by
    intro ε hε U
    obtain ⟨d, hd, h⟩ := H ε hε
    obtain ⟨m, t, h1, h2, h3, -, h5, h6⟩ := exists_grid hT hd U
    obtain ⟨z, hz⟩ := h t h1 h2 h3 h5
    have := klDiv_grid hW hV hI hX hYm hY h1 h2 h3 hz U h6
    have e : g U = Prod.map id
        (fun f : Icc (0 : ℝ) T → Vec n => (U.restrict f : U → Vec n)) := rfl
    rw [Measure.map_map (mg U) (mX.prodMk mY), e,
      ← Measure.map_prod_map _ _ measurable_id (Finset.measurable_restrict U), Measure.map_id,
      Measure.map_map (Finset.measurable_restrict U) mY]
    exact this
  classical
  refine klDiv_le_of_directed g mg (fun U U' => ⟨U ∪ U', mono _ _ Finset.subset_union_left,
    mono _ _ Finset.subset_union_right⟩) ?_ (by positivity) fun U => ?_
  · refine sup_le ?_ ?_
    · refine le_trans ?_ (le_iSup _ (∅ : Finset (Icc (0 : ℝ) T)))
      have e : (Prod.fst : (Icc (0 : ℝ) T → Vec n) × (Icc (0 : ℝ) T → Vec n) → _)
        = Prod.fst ∘ g ∅ := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun s => ?_
      refine le_trans ?_ (le_iSup _ ({s} : Finset (Icc (0 : ℝ) T)))
      rw [MeasurableSpace.comap_comp]
      have e : ((fun b : Icc (0 : ℝ) T → Vec n => b s) ∘
          (Prod.snd : (Icc (0 : ℝ) T → Vec n) × (Icc (0 : ℝ) T → Vec n) → _))
        = (fun p : (Icc (0 : ℝ) T → Vec n) × (({s} : Finset (Icc (0 : ℝ) T)) → Vec n) =>
          p.2 ⟨s, Finset.mem_singleton_self s⟩) ∘ g {s} := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_pi_apply _).comp measurable_snd).comap_le
  · have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (T * (τ + ε) / 2)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (T * τ / 2))) := by
      have hc : Continuous fun ε : ℝ => ENNReal.ofReal (T * (τ + ε) / 2) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have := hc.tendsto 0
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using low ε hε U

/-- **(iii)**: the estimate carries no more information than the observations -/
theorem info_estimate_le (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t)) (T : ℝ) :
    info P X (estimate P X Y) T ≤ klDiv (P.map fun ω => (path T X ω, path T Y ω))
      ((P.map (path T X)).prod (P.map (path T Y))) := by
  have mX : Measurable (path T X) := measurable_pi_iff.2 fun s => hX s
  have mY : Measurable (path T Y) := measurable_pi_iff.2 fun s => hY s
  have p1 : IsProbabilityMeasure (P.map (path T X)) := isProb_map mX.aemeasurable
  have p2 : IsProbabilityMeasure (P.map (path T Y)) := isProb_map mY.aemeasurable
  have p3 : IsProbabilityMeasure (P.map fun ω => (path T X ω, path T Y ω)) :=
    isProb_map (mX.prodMk mY).aemeasurable
  have hle : ∀ s : Icc (0 : ℝ) T, past Y s ≤ MeasurableSpace.comap (path T Y) inferInstance := by
    refine fun s => iSup₂_le fun r hr => ?_
    have e : Y r = (fun f : Icc (0 : ℝ) T → Vec n => f ⟨r, hr.1, hr.2.trans s.2.2⟩) ∘ path T Y :=
      rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hex : ∀ s : Icc (0 : ℝ) T, ∃ h : (Icc (0 : ℝ) T → Vec n) → Vec n, Measurable h ∧
      estimate P X Y s = h ∘ path T Y := fun s =>
    ((stronglyMeasurable_condExp (m := past Y s) (f := X s) (μ := P)).measurable.mono (hle s)
      le_rfl).exists_eq_measurable_comp
  choose h mh eh using hex
  set φ : (Icc (0 : ℝ) T → Vec n) → (Icc (0 : ℝ) T → Vec n) := fun y s => h s y with hφ
  have mφ : Measurable φ := measurable_pi_iff.2 mh
  have e1 : path T (estimate P X Y) = φ ∘ path T Y := by
    funext ω s; exact congrFun (eh s) ω
  have e2 : (fun ω => (path T X ω, path T (estimate P X Y) ω))
      = Prod.map id φ ∘ fun ω => (path T X ω, path T Y ω) := by rw [e1]; rfl
  have e3 : (P.map (path T X)).prod (P.map (path T (estimate P X Y)))
      = ((P.map (path T X)).prod (P.map (path T Y))).map (Prod.map id φ) := by
    rw [e1, ← Measure.map_map mφ mY, ← Measure.map_prod_map _ _ measurable_id mφ, Measure.map_id]
  rw [info, e2, e3, ← Measure.map_map (measurable_id.prodMap mφ) (mX.prodMk mY)]
  exact klDiv_map_le _ _ (measurable_id.prodMap mφ)

end TSU
