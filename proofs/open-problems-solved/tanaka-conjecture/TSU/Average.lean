import TSU.Grid
import TSUM.ErrorFam

/-!
# Layer (d4): the bound (5.3), by averaging over the position of the grid
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W X Y : ℝ → Ω → Vec n} {A B : Mat n}

theorem ii_trace {E : ℝ → Mat n} {a b : ℝ} (h : MInt E a b) (M : Mat n) :
    IntervalIntegrable (fun s => (M * E s).trace) volume a b := by
  simp only [trace_mul_eq']
  exact (dsum h _).1

/-- sum of integrals over shifted cells -/
theorem sum_shift {q : ℝ → ℝ} {δ T : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : (m + 1) * δ ≤ T)
    (hq : IntervalIntegrable q volume 0 T) (h0 : ∀ t ∈ Icc 0 T, 0 ≤ q t) :
    (∀ j < m, IntervalIntegrable (fun θ => q (θ + ((j : ℝ) + 1) * δ)) volume 0 δ) ∧
    ∑ j ∈ Finset.range m, ∫ θ in (0 : ℝ)..δ, q (θ + ((j : ℝ) + 1) * δ) ≤ ∫ t in (0 : ℝ)..T, q t := by
  have hT : 0 ≤ T := le_trans (by positivity) hm
  have hle : ∀ j ≤ m, ((j : ℝ) + 1) * δ ≤ T := fun j hj =>
    le_trans (by have : (j : ℝ) ≤ m := by exact_mod_cast hj
                 nlinarith) hm
  have hsub : ∀ a b, 0 ≤ a → a ≤ T → 0 ≤ b → b ≤ T → IntervalIntegrable q volume a b :=
    fun a b ha ha' hb hb' => hq.mono_set (by
      rw [uIcc_of_le hT]; exact uIcc_subset_Icc ⟨ha, ha'⟩ ⟨hb, hb'⟩)
  have cell : ∀ j < m, IntervalIntegrable q volume (((j : ℝ) + 1) * δ) (((j + 1 : ℕ) : ℝ) * δ + δ) :=
    fun j hj => hsub _ _ (by positivity) (hle j hj.le) (by positivity) (by
      have := hle (j + 1) hj; push_cast at this ⊢; linarith)
  refine ⟨fun j hj => ?_, ?_⟩
  · have := (cell j hj).comp_add_right (((j : ℝ) + 1) * δ)
    have e : ((j + 1 : ℕ) : ℝ) * δ + δ - ((j : ℝ) + 1) * δ = δ := by push_cast; ring
    rwa [sub_self, e] at this
  · have e : ∀ j ∈ Finset.range m, ∫ θ in (0 : ℝ)..δ, q (θ + ((j : ℝ) + 1) * δ)
        = ∫ t in (fun i : ℕ => ((i : ℝ) + 1) * δ) j..(fun i : ℕ => ((i : ℝ) + 1) * δ) (j + 1), q t := by
      intro j _
      rw [intervalIntegral.integral_comp_add_right]
      congr 1
      · ring
      · push_cast; ring
    rw [Finset.sum_congr rfl e, intervalIntegral.sum_integral_adjacent_intervals fun j hj => by
      have h1 := hle j hj.le
      have h2 := hle (j + 1) hj
      exact hsub _ _ (by positivity) h1 (by positivity) h2]
    refine intervalIntegral.integral_mono_interval (by positivity) (by
      push_cast; have : (0 : ℝ) ≤ m := by positivity
      nlinarith) hm ?_ hq
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    exact h0 t ⟨ht.1.le, ht.2⟩

/-- **(5.3)** -/
theorem bound53 (hW : IsWiener F P W) (hX : IsSource P A B W X) (hc : Ctrb A (B * Bᵀ))
    (hY : Causal F P Y) {S : Mat n} (hS : S.PosDef) {δ T : ℝ} (hδ : 0 < δ) (hT : 3 * δ < T) :
    ((rhs53 A (B * Bᵀ) S δ T (avg (errMat P X Y) T) : ℝ) : EReal)
      ≤ ((info P X (estimate P X Y) T : ℝ≥0∞) : EReal) := by
  by_cases htop : info P X (estimate P X Y) T = ∞
  · rw [htop]; simp
  set r := (info P X (estimate P X Y) T).toReal with hr
  suffices h : rhs53 A (B * Bᵀ) S δ T (avg (errMat P X Y) T) ≤ r by
    rw [← EReal.coe_ennreal_toReal htop]
    exact_mod_cast h
  have hT0 : 0 < T := by linarith
  have hG : (B * Bᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have hE := errorFamily (P := P) (Y := Y) hW hX hY
  have hI := hE.mInt hT0.le
  set E := errMat P X Y with hEdef
  set M := Mmat A (B * Bᵀ) S δ with hM
  have hMp : M.PosSemidef := Mmat_psd A hG hS hδ.le
  have hk3 : 3 ≤ ⌊T / δ⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hδ]; push_cast; linarith)
  obtain ⟨m, hm⟩ : ∃ m, ⌊T / δ⌋₊ = m + 2 := ⟨⌊T / δ⌋₊ - 2, by omega⟩
  have hmT : ((m : ℝ) + 2) * δ ≤ T := by
    have := Nat.floor_le (div_nonneg hT0.le hδ.le)
    rw [hm, le_div_iff₀ hδ] at this
    push_cast at this; exact this
  set q : ℝ → ℝ := fun t => (M * E t).trace with hq
  set p : ℝ → ℝ := fun t => (E t).trace with hp
  have iq : IntervalIntegrable q volume 0 T := ii_trace hI M
  have ip : IntervalIntegrable p volume 0 T := by
    have := ii_trace hI 1
    simpa only [Matrix.one_mul] using this
  have q0 : ∀ t ∈ Icc 0 T, 0 ≤ q t := fun t ht => trace_mul_nonneg hMp (hE.nonneg t ht.1)
  have p0 : ∀ t ∈ Icc 0 T, 0 ≤ p t := fun t ht => (hE.nonneg t ht.1).trace_nonneg
  obtain ⟨jq, sq⟩ := sum_shift hδ m (by nlinarith) iq q0
  obtain ⟨jp, sp⟩ := sum_shift hδ (m + 1) (by push_cast; linarith) ip p0
  have jpm := jp m (Nat.lt_succ_self m)
  have spm : ∫ θ in (0 : ℝ)..δ, p (θ + ((m : ℝ) + 1) * δ) ≤ ∫ t in (0 : ℝ)..T, p t := by
    refine le_trans ?_ sp
    refine Finset.single_le_sum
      (f := fun j : ℕ => ∫ θ in (0 : ℝ)..δ, p (θ + ((j : ℝ) + 1) * δ)) (fun j hj => ?_)
      (Finset.mem_range.2 (Nat.lt_succ_self m))
    refine intervalIntegral.integral_nonneg hδ.le fun θ hθ => p0 _ ⟨?_, ?_⟩
    · have := hθ.1; positivity
    · have h1 : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have := hθ.2; nlinarith
  set K : ℝ := (1 / 2) * log (Gram A (B * Bᵀ) δ).det + (n : ℝ) / 2 - (n : ℝ) / 2 * log T
    + m * elld A (B * Bᵀ) S δ 0 with hK
  set g : ℝ → ℝ := fun θ => K - (1 / 2) * ∑ j ∈ Finset.range m, q (θ + ((j : ℝ) + 1) * δ)
    - (1 / (2 * T)) * p (θ + ((m : ℝ) + 1) * δ) with hg
  have ptw : ∀ θ ∈ Ioo 0 δ, g θ ≤ r := by
    intro θ hθ
    have h1 := bound51 (P := P) hW hX hc hY hS hδ hθ.1.le hT0 (m := m) (by nlinarith [hθ.2])
    have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).1 h1
    refine le_trans ?_ h2
    have h3 : log (Gram A (B * Bᵀ) δ).det ≤ log (Gram A (B * Bᵀ) (θ + δ)).det := by
      refine log_det_mono (Gram_posDef hG hc hδ) (Gram_posDef hG hc (by linarith [hθ.1])) ?_
      rw [Gram_add, add_sub_cancel_right]
      exact PSD_conj (TSUM.Gram_psd A hG hθ.1.le) _
    have h4 : ∑ j ∈ Finset.range m, elld A (B * Bᵀ) S δ (E (θ + ((j : ℝ) + 1) * δ))
        = m * elld A (B * Bᵀ) S δ 0
          - (1 / 2) * ∑ j ∈ Finset.range m, q (θ + ((j : ℝ) + 1) * δ) := by
      rw [Finset.sum_congr rfl fun (j : ℕ) _ => elld_affine A (B * Bᵀ) S δ (E (θ + ((j : ℝ) + 1) * δ)),
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    rw [h4]
    simp only [hg, hK, hp]
    have h5 : (1 / (2 * T)) * (E (θ + ((m : ℝ) + 1) * δ)).trace
      = (E (θ + ((m : ℝ) + 1) * δ)).trace / (2 * T) := by ring
    rw [h5]
    linarith
  have jqs : IntervalIntegrable (fun θ => ∑ j ∈ Finset.range m, q (θ + ((j : ℝ) + 1) * δ))
      volume 0 δ := by
    have := IntervalIntegrable.sum (Finset.range m)
      (f := fun (j : ℕ) θ => q (θ + ((j : ℝ) + 1) * δ)) fun j hj => jq j (Finset.mem_range.1 hj)
    exact this.congr fun θ _ => by simp
  have i1 : IntervalIntegrable (fun θ => K - (1 / 2) * ∑ j ∈ Finset.range m,
      q (θ + ((j : ℝ) + 1) * δ)) volume 0 δ := (by simp : IntervalIntegrable (fun _ => K) volume 0 δ).sub (jqs.const_mul _)
  have i2 := jpm.const_mul (1 / (2 * T))
  have int1 : ∫ θ in (0 : ℝ)..δ, g θ ≤ ∫ _ in (0 : ℝ)..δ, r :=
    intervalIntegral.integral_mono_on_of_le_Ioo hδ.le (i1.sub i2) (by simp) ptw
  have int2 : ∫ θ in (0 : ℝ)..δ, g θ = δ * K
      - (1 / 2) * ∑ j ∈ Finset.range m, (∫ θ in (0 : ℝ)..δ, q (θ + ((j : ℝ) + 1) * δ))
      - (1 / (2 * T)) * ∫ θ in (0 : ℝ)..δ, p (θ + ((m : ℝ) + 1) * δ) := by
    simp only [hg]
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_sub (by simp)
      (jqs.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun j hj => jq j (Finset.mem_range.1 hj)]
    simp
  rw [int2] at int1
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at int1
  have aq : (M * avg E T).trace = T⁻¹ * ∫ t in (0 : ℝ)..T, q t := by
    rw [avg_eq, Matrix.mul_smul, trace_smul, trace_mul_mint hI, smul_eq_mul]
  have ap : (avg E T).trace = T⁻¹ * ∫ t in (0 : ℝ)..T, p t := by
    have h1 := trace_mul_mint hI 1
    simp only [Matrix.one_mul] at h1
    rw [avg_eq, trace_smul, h1, smul_eq_mul]
  have key : δ * rhs53 A (B * Bᵀ) S δ T (avg E T) = δ * K - (1 / 2) * (∫ t in (0 : ℝ)..T, q t)
      - (1 / (2 * T)) * ∫ t in (0 : ℝ)..T, p t := by
    rw [rhs53, ← hM, aq, ap, hm, hK, Fintype.card_fin]
    push_cast
    field_simp
    ring
  have fin : δ * rhs53 A (B * Bᵀ) S δ T (avg E T) ≤ δ * r := by
    rw [key]
    have h7 : (1 / (2 * T)) * (∫ θ in (0 : ℝ)..δ, p (θ + ((m : ℝ) + 1) * δ))
        ≤ (1 / (2 * T)) * ∫ t in (0 : ℝ)..T, p t :=
      mul_le_mul_of_nonneg_left spm (by positivity)
    linarith
  exact le_of_mul_le_mul_left fin hδ

end TSU
