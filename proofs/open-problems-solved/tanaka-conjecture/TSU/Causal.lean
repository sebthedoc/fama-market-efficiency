import TSU.Law

/-!
# Layer (d1): every reproduction in the class GCR is causal

The only thing the converse uses of a scheme is `Causal`: `Y_t` is known at time `t`, up to null sets.
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B : Mat n}

/-- `Y_t` is known at time `t`, up to null sets. -/
structure Causal (F : Filtration ℝ mΩ) (P : Measure Ω) (Y : ℝ → Ω → Vec n) : Prop where
  measurable : ∀ t, Measurable (Y t)
  known : ∀ t, 0 ≤ t → Measurable[Fbar F P t] (Y t)

theorem past_le (hY : ∀ t, Measurable (Y t)) (t : ℝ) : past Y t ≤ mΩ :=
  iSup₂_le fun s _ => (hY s).comap_le

theorem past_mono {s t : ℝ} (h : s ≤ t) : past Y s ≤ past Y t :=
  biSup_mono fun _ hr => ⟨hr.1, hr.2.trans h⟩

theorem Causal.past_le_Fbar (hY : Causal F P Y) {t : ℝ} : past Y t ≤ Fbar F P t :=
  iSup₂_le fun s hs => ((hY.known s hs.1).mono (Fbar_mono hs.2) le_rfl).comap_le

/-- a function almost surely equal to a known one is known -/
theorem known_congr {β : Type*} [MeasurableSpace β] {t : ℝ} {f g : Ω → β}
    (hg : Measurable[Fbar F P t] g) (h : f =ᵐ[P] g) : Measurable[Fbar F P t] f := by
  intro C hC
  obtain ⟨G, hG, he⟩ := hg hC
  refine ⟨G, hG, EventuallyEqSet.trans ?_ he⟩
  filter_upwards [h] with ω hω
  simp only [Set.mem_preimage, hω]

theorem F_le_Fbar {t : ℝ} : F t ≤ Fbar F P t := fun G hG => ⟨G, hG, .rfl⟩

/-- an almost sure limit of known functions is known -/
theorem known_of_tendsto {t : ℝ} {f : ℕ → Ω → Vec n} {g : Ω → Vec n}
    (hf : ∀ N, Measurable[Fbar F P t] (f N))
    (h : ∀ᵐ ω ∂P, Tendsto (fun N => f N ω) atTop (𝓝 (g ω))) : Measurable[Fbar F P t] g := by
  set D : Set Ω := {ω | Tendsto (fun N => f N ω) atTop (𝓝 (g ω))} with hD
  have mD : MeasurableSet[Fbar F P t] D := by
    refine ⟨univ, MeasurableSet.univ, ?_⟩
    filter_upwards [h] with ω hω
    simp only [hD, Set.mem_ofPred_eq, hω, Set.mem_univ]
  have h1 : Measurable[Fbar F P t] (D.indicator g) := by
    refine @measurable_of_tendsto_metrizable Ω (Vec n) (Fbar F P t) _ _ _ _
      (fun N => D.indicator (f N)) _ (fun N => (hf N).indicator mD) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases hω : ω ∈ D
    · have h3 : Tendsto (fun N => f N ω) atTop (𝓝 (g ω)) := hω
      simpa only [Set.indicator_of_mem hω] using h3
    · simp [hω]
  refine known_congr h1 ?_
  filter_upwards [h] with ω hω
  exact (Set.indicator_of_mem (show ω ∈ D from hω) g).symm

theorem act_meas {β : Type*} [MeasurableSpace β] {S : β → Mat n} {v : β → Vec n}
    (hS : ∀ a b, Measurable fun x => S x a b) (hv : Measurable v) :
    Measurable fun x => act (S x) (v x) := by
  have h4 : ∀ b, Measurable fun x => (v x).ofLp b := fun b => by
    have : Measurable fun y : Vec n => y.ofLp b := by fun_prop
    exact this.comp hv
  have m5 : Measurable fun x => (S x *ᵥ (v x).ofLp : Fin n → ℝ) := by
    refine Measurable.of_eval fun a => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun b _ => (hS a b).mul (h4 b)
  have m6 : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Vec n) := by fun_prop
  exact m6.comp m5

theorem X_zero (hW : IsWiener F P W) (hX : IsSource P A B W X) : ∀ᵐ ω ∂P, X 0 ω = 0 := by
  filter_upwards [hX.equation, hW.zero] with ω h1 h2
  rw [h1 0 le_rfl, h2, act_zero]; simp

theorem X_eq_noise (hW : IsWiener F P W) (hX : IsSource P A B W X) (t : ℝ) :
    ∀ᵐ ω ∂P, X t ω = noise A X 0 t ω := by
  filter_upwards [X_zero hW hX] with ω h
  rw [noise, h, act_zero, sub_zero]

/-- The source is causal. -/
theorem source_causal (hW : IsWiener F P W) (hX : IsSource P A B W X) : Causal F P X := by
  refine ⟨hX.measurable, fun t ht => ?_⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      act (Phi A (t - grid 0 t N (k + 1)) * B)
        (W (grid 0 t N (k + 1)) ω - W (grid 0 t N k) ω)) atTop (𝓝 (X t ω)) := by
    filter_upwards [hX.equation, X_eq_noise hW hX t] with ω hω h2
    rw [h2]
    exact tendsto_sum (x := fun r => X r ω) (b := fun r => W r ω) le_rfl ht (hX.continuous ω) hω
  refine known_of_tendsto (fun N => ?_) hlim
  have hm : Measurable[F t] fun ω => ∑ k ∈ Finset.range (N + 1),
      act (Phi A (t - grid 0 t N (k + 1)) * B)
        (W (grid 0 t N (k + 1)) ω - W (grid 0 t N k) ω) := by
    refine Finset.measurable_fun_sum _ fun k hk => ?_
    have h0 : ∀ j, 0 ≤ grid 0 t N j := fun j => by
      have := grid_mono ht N (Nat.zero_le j); rwa [grid_zero] at this
    have h1 : ∀ j ≤ N + 1, grid 0 t N j ≤ t := fun j hj => by
      have := grid_mono ht N hj; rwa [grid_last] at this
    have hk' := Finset.mem_range.1 hk
    have m1 : Measurable[F t] (W (grid 0 t N (k + 1))) :=
      (hW.adapted _ (h0 _)).mono (F.mono (h1 _ hk')) le_rfl
    have m2 : Measurable[F t] (W (grid 0 t N k)) :=
      (hW.adapted _ (h0 _)).mono (F.mono (h1 _ hk'.le)) le_rfl
    exact (measurable_act _).comp (m1.sub m2)
  exact hm.mono F_le_Fbar le_rfl

theorem simple_integral_meas (hV : IsWiener F P V) (S : Simple n F) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[F t] (S.integral V t) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h0 : ∀ j, 0 ≤ S.time j := fun j => S.time_nonneg.trans (S.time_mono (Nat.zero_le j))
  by_cases h : S.time i ≤ t
  · have m1 : Measurable[F t] (V (min (S.time (i + 1)) t)) :=
      (hV.adapted _ (le_min (h0 _) ht)).mono (F.mono (min_le_right _ _)) le_rfl
    have m2 : Measurable[F t] (V (min (S.time i) t)) :=
      (hV.adapted _ (le_min (h0 _) ht)).mono (F.mono (min_le_right _ _)) le_rfl
    exact @act_meas n Ω (F t) _ _
      (fun a b => (S.value_measurable i a b).mono (F.mono h) le_rfl) (m1.sub m2)
  · push Not at h
    have h2 : t ≤ S.time (i + 1) := h.le.trans (S.time_mono (Nat.le_succ i))
    have e : (fun ω => act (S.value i ω) (V (min (S.time (i + 1)) t) ω - V (min (S.time i) t) ω))
        = fun _ => 0 := by
      funext ω; rw [min_eq_right h2, min_eq_right h.le, sub_self, act_zero]
    rw [e]; exact measurable_const

theorem ito_known (hV : IsWiener F P V) {N : ℝ → Ω → Mat n} {J : ℝ → Ω → Vec n}
    (hJ : IsItoIntegral F P N V J) {t : ℝ} (ht : 0 ≤ t) : Measurable[Fbar F P t] (J t) := by
  obtain ⟨S, -, h⟩ := hJ t ht
  obtain ⟨ns, -, hns⟩ := h.exists_seq_tendsto_ae
  exact known_of_tendsto (fun k => (simple_integral_meas hV (S (ns k)) ht).mono F_le_Fbar le_rfl) hns

theorem integral_meas {β : Type*} [MeasurableSpace β] {t : ℝ} {f : Icc (0 : ℝ) t × β → Vec n}
    (hf : Measurable f) :
    Measurable fun b => ∫ s : Icc (0 : ℝ) t, f (s, b) ∂(volume.comap Subtype.val) := by
  have : SFinite ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) t → ℝ)) := by
    have : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Icc (0 : ℝ) t → ℝ)) := by
      refine ⟨?_⟩
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
        Subtype.range_coe]
      exact measure_Icc_lt_top
    infer_instance
  exact (hf.stronglyMeasurable.integral_prod_left').measurable

/-- **Every general causal reproduction is causal.** -/
theorem IsGCR.causal (hW : IsWiener F P W) (hV : IsWiener F P V) (hX : IsSource P A B W X)
    {M : ℝ → Ω → Vec n} {N : ℝ → Ω → Mat n} {J : ℝ → Ω → Vec n} (h : IsGCR F P X V Y M N J) :
    Causal F P Y := by
  refine ⟨h.measurable, fun t ht => known_congr ?_ (h.equation t ht)⟩
  have m1 : Measurable[Fbar F P t] (Y 0) := by
    obtain ⟨y, hy, he⟩ := h.start
    exact (known_congr (hy.mono F_le_Fbar le_rfl) he).mono
      (Fbar_mono ht) le_rfl
  have m2 : Measurable[past X t] fun ω => ∫ s in (0 : ℝ)..t, M s ω := by
    have h1 := @integral_meas n Ω (past X t) t (fun p => M p.1 p.2) (h.drift_causal t ht)
    have e : (fun ω => ∫ s in (0 : ℝ)..t, M s ω)
        = fun ω => ∫ s : Icc (0 : ℝ) t, M s ω ∂(volume.comap Subtype.val) := by
      funext ω
      rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
        integral_subtype_comap measurableSet_Icc (fun s => M s ω)]
    rw [e]; exact h1
  have m3 := m2.mono (source_causal hW hX).past_le_Fbar le_rfl
  exact (m1.add m3).add (ito_known hV h.ito ht)

end TSU
