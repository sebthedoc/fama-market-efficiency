import TSU.AttainStep

/-!
# Section 8, (i) and (ii): the error of the filter on a grid
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B C S : Mat n}

set_option maxHeartbeats 1000000 in
/-- **(i), (ii).** Second moments of the error of the filter. -/
theorem filter_bound (hW : IsWiener F P W) (hV : IsWiener F P V) (hWV : IndepProcesses P W V)
    (hX : IsSource P A B W X) (hY : IsSensor P C X V Y) (hS : S.PosSemidef)
    (hR : S * Cᵀ * C * S = drift A B S) (T : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ (t : ℕ → ℝ) (r : ℝ), t 0 = 0 → Monotone t → (∀ j, t j ≤ T) → 0 < r → r ≤ 1 →
      (∀ j, t (j + 1) - t j ≤ r ^ 2) → ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
        MemLp (fun ω => X s ω - filt A C (S * Cᵀ) t (fun i => Y (t i) ω) j) 2 P ∧ ∀ v,
        ∫ ω, (inner ℝ v (X s ω - filt A C (S * Cᵀ) t (fun i => Y (t i) ω) j) : ℝ) ^ 2 ∂P
          ≤ quad S v + c * r * ‖v‖ ^ 2 := by
  have hST : Sᵀ = S := hS.isHermitian
  have hYc : Causal F P Y := (hY.isGCR hV hX).causal hW hV hX
  obtain ⟨m, hm0, hm, hm'⟩ := source_moments hW hX T
  obtain ⟨g, hg0, hg⟩ := Gram_bounds A B T
  obtain ⟨b, hb0, hb⟩ := remainder hW hX (S * Cᵀ * C) T
  set K := A - S * Cᵀ * C with hK
  set a := ‖S‖ * ‖K‖ ^ 2 + g + (2 * ‖K‖ + ‖K‖ ^ 2) + ‖S‖ + b with ha
  have ha0 : 0 ≤ a := by positivity
  set κ := 5 * a + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨a + 2 * exp (κ * T) + 2 * m, by positivity, fun t r h0 hmono hT hr hr1 hstep => ?_⟩
  have tp : ∀ j, 0 ≤ t j := fun j => h0 ▸ hmono (Nat.zero_le j)
  set Z : ℕ → Ω → Vec n := fun j ω => filt A C (S * Cᵀ) t (fun i => Y (t i) ω) j with hZ
  have LZ : ∀ j, MemLp (Z j) 2 P := filt_memLp fun j => Y_memLp hW hV hX hY (tp j)
  have LX : ∀ j, MemLp (X (t j)) 2 P := fun j => memLp_X hW hX (tp j)
  have mZ : ∀ j, Measurable (Z j) := fun j => filt_meas fun i _ => hY.measurable _
  have kZ : ∀ j, Measurable[Fbar F P (t j)] (Z j) := fun j =>
    @filt_meas n A C (S * Cᵀ) t Ω (Fbar F P (t j)) (fun ω i => Y (t i) ω) j
      fun i hi => (hYc.known (t i) (tp i)).mono (Fbar_mono (hmono hi)) le_rfl
  have kE : ∀ j, Measurable[Fbar F P (t j)] fun ω => X (t j) ω - Z j ω := fun j =>
    ((source_causal hW hX).known _ (tp j)).sub (kZ j)
  have LE : ∀ j, MemLp (fun ω => X (t j) ω - Z j ω) 2 P := fun j => (LX j).sub (LZ j)
  -- the induction over the grid
  have key : ∀ j, ∀ v, ∫ ω, (inner ℝ v (X (t j) ω - Z j ω) : ℝ) ^ 2 ∂P
      ≤ quad S v + r * (exp (κ * t j) - 1) * ‖v‖ ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro v
      have e : ∫ ω, (inner ℝ v (X (t 0) ω - Z 0 ω) : ℝ) ^ 2 ∂P = 0 := by
        rw [h0]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [X_zero hW hX] with ω h
        simp [h, hZ, filt]
      rw [e, h0]
      have : 0 ≤ quad S v := by
        have := hS.dotProduct_mulVec_nonneg v.ofLp
        simpa [quad] using this
      simpa using this
    | succ j ih =>
      intro v
      rcases (hmono (Nat.le_succ j)).eq_or_lt with hd | hd
      · have hd' : t (j + 1) = t j := hd.symm
        have e : Z (j + 1) = Z j := by
          funext ω
          simp only [hZ, filt, hd', sub_self, zero_smul, add_zero, act_zero]
        rw [e, hd']; exact ih v
      have hd0 : 0 < t (j + 1) - t j := sub_pos.2 hd
      have hdr := hstep j
      have hd1 : t (j + 1) - t j ≤ 1 := hdr.trans (by nlinarith)
      set d := t (j + 1) - t j with hdd
      have hdT : d ∈ Icc 0 T := ⟨hd0.le, by linarith [tp j, hT (j + 1)]⟩
      obtain ⟨Lρ, hρ⟩ := hb (t j) (t (j + 1)) (tp j) hd.le (hT _) hd1
      rw [← hdd] at Lρ hρ
      set ρ : Ω → Vec n := fun ω => act (Phi A d - 1 - d • A) (X (t j) ω)
        - act (S * Cᵀ * C) ((∫ r in t j..t (j + 1), X r ω) - d • X (t j) ω) with hρd
      obtain ⟨L3, h3⟩ := three hW hV hWV hX (tp j) hd.le (kE j) ((hX.measurable _).sub (mZ j)) (LE j)
        (v + d • act Kᵀ v) v (act (S * Cᵀ)ᵀ v)
      rw [← hdd] at h3
      have e : ∀ᵐ ω ∂P, (inner ℝ v (X (t (j + 1)) ω - Z (j + 1) ω) : ℝ) ^ 2
          = (((inner ℝ (v + d • act Kᵀ v) (X (t j) ω - Z j ω) : ℝ)
            + inner ℝ v (noise A X (t j) (t (j + 1)) ω)
            + -inner ℝ (act (S * Cᵀ)ᵀ v) (V (t (j + 1)) ω - V (t j) ω))
            + inner ℝ v (ρ ω)) ^ 2 := by
        filter_upwards [Y_step hX hY (tp j) hd.le] with ω hω
        congr 1
        have h5 := error_step (A := A) (C := C) (L := S * Cᵀ) (t := t)
          (y := fun i => Y (t i) ω) (j := j) (x := X (t j) ω) (x' := X (t (j + 1)) ω) hω
        rw [← hdd] at h5
        simp only [hZ]
        rw [h5]
        simp only [inner_add_right, inner_add_left, inner_neg_right, real_inner_smul_left,
          real_inner_smul_right, inner_act_left, noise, ← hdd, hρd, inner_sub_right, hK]
        ring
      rw [integral_congr_ae e]
      have hε : 0 < d * r := by positivity
      have p1 := e2_peter L3 (memLp_inner v Lρ) hε
      have hE0 : 0 ≤ r * (exp (κ * t j) - 1) :=
        mul_nonneg hr.le (sub_nonneg.2 (one_le_exp (mul_nonneg hκ0.le (tp j))))
      have nK : ‖act Kᵀ v‖ ≤ ‖K‖ * ‖v‖ := act_transpose_le _ _
      have nK2 : ‖act Kᵀ v‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) nK 2
      have hv' : ‖v + d • act Kᵀ v‖ ^ 2 ≤ (1 + a * d) * ‖v‖ ^ 2 := by
        have i1 : ‖v + d • act Kᵀ v‖ ≤ (1 + d * ‖K‖) * ‖v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hd0.le]
          have := mul_le_mul_of_nonneg_left nK hd0.le
          linarith
        have i2 : (1 + d * ‖K‖) ^ 2 ≤ 1 + a * d := by
          have j1 : 2 * ‖K‖ + ‖K‖ ^ 2 ≤ a := by
            have : 0 ≤ ‖S‖ * ‖K‖ ^ 2 := by positivity
            have := norm_nonneg S
            linarith
          have j2 : d ^ 2 * ‖K‖ ^ 2 ≤ d * ‖K‖ ^ 2 := by
            have : d ^ 2 ≤ d := by nlinarith
            gcongr
          have j3 := mul_le_mul_of_nonneg_right j1 hd0.le
          nlinarith
        calc _ ≤ ((1 + d * ‖K‖) * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) i1 2
          _ = (1 + d * ‖K‖) ^ 2 * ‖v‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      have p2 : ∫ ω, ((inner ℝ (v + d • act Kᵀ v) (X (t j) ω - Z j ω) : ℝ)
            + inner ℝ v (noise A X (t j) (t (j + 1)) ω)
            + -inner ℝ (act (S * Cᵀ)ᵀ v) (V (t (j + 1)) ω - V (t j) ω)) ^ 2 ∂P
          ≤ quad S v + a * d ^ 2 * ‖v‖ ^ 2
            + (r * (exp (κ * t j) - 1)) * (1 + a * d) * ‖v‖ ^ 2 := by
        rw [h3]
        have i1 := ih (v + d • act Kᵀ v)
        have i2 := (hg d hdT v).2
        have i3 := riccati_step (B := B) hST hR v d
        rw [← hK] at i3
        have i4 : quad S (act Kᵀ v) ≤ ‖S‖ * ‖K‖ ^ 2 * ‖v‖ ^ 2 := by
          refine (quad_le_norm _ _).trans ?_
          rw [mul_assoc]; gcongr
        have i5 := mul_le_mul_of_nonneg_left hv' hE0
        have i6 : d ^ 2 * quad S (act Kᵀ v) + g * d ^ 2 * ‖v‖ ^ 2 ≤ a * d ^ 2 * ‖v‖ ^ 2 := by
          have j1 : ‖S‖ * ‖K‖ ^ 2 + g ≤ a := by
            have := norm_nonneg S
            have : 0 ≤ 2 * ‖K‖ + ‖K‖ ^ 2 := by positivity
            linarith
          have j2 := mul_le_mul_of_nonneg_left i4 (sq_nonneg d)
          have j3 : (‖S‖ * ‖K‖ ^ 2 + g) * (d ^ 2 * ‖v‖ ^ 2) ≤ a * (d ^ 2 * ‖v‖ ^ 2) := by gcongr
          linarith
        linarith
      have p3 : quad S v ≤ a * ‖v‖ ^ 2 := by
        refine (quad_le_norm _ _).trans ?_
        have : ‖S‖ ≤ a := by
          have : 0 ≤ ‖S‖ * ‖K‖ ^ 2 := by positivity
          have : 0 ≤ 2 * ‖K‖ + ‖K‖ ^ 2 := by positivity
          linarith
        gcongr
      have p4 : ∫ ω, (inner ℝ v (ρ ω) : ℝ) ^ 2 ∂P ≤ a * d ^ 3 * ‖v‖ ^ 2 := by
        refine (hρ v).trans ?_
        have : b ≤ a := by
          have : 0 ≤ ‖S‖ * ‖K‖ ^ 2 := by positivity
          have : 0 ≤ 2 * ‖K‖ + ‖K‖ ^ 2 := by positivity
          have := norm_nonneg S
          linarith
        gcongr
      refine (step_real (sq_nonneg ‖v‖) hE0 ha0 hd0 hr hr1 hdr p1 p2 p3 p4).trans ?_
      have p5 : r * (exp (κ * t j) - 1) * (1 + κ * d) + κ * d * r
          ≤ r * (exp (κ * t (j + 1)) - 1) := by
        have j1 : κ * t (j + 1) = κ * t j + κ * d := by rw [hdd]; ring
        rw [j1, Real.exp_add]
        have j2 := add_one_le_exp (κ * d)
        have j3 := mul_le_mul_of_nonneg_left j2 (exp_pos (κ * t j)).le
        have j4 := mul_le_mul_of_nonneg_left j3 hr.le
        linarith
      have := mul_le_mul_of_nonneg_right p5 (sq_nonneg ‖v‖)
      linarith
  -- between the points of the grid
  intro j s hs
  have hs0 : 0 ≤ s := (tp j).trans hs.1
  have hsT : s ≤ T := hs.2.trans (hT _)
  have hh : s - t j ≤ r ^ 2 := (by linarith [hs.2] : s - t j ≤ t (j + 1) - t j).trans (hstep j)
  have hh1 : s - t j ≤ 1 := hh.trans (by nlinarith)
  refine ⟨(memLp_X hW hX hs0).sub (LZ j), fun v => ?_⟩
  have e : ∀ ω, (inner ℝ v (X s ω - Z j ω) : ℝ)
      = inner ℝ v (X (t j) ω - Z j ω) + inner ℝ v (X s ω - X (t j) ω) := fun ω => by
    rw [← inner_add_right]; congr 1; abel
  change ∫ ω, (inner ℝ v (X s ω - Z j ω) : ℝ) ^ 2 ∂P ≤ _
  simp_rw [e]
  refine (e2_peter (memLp_inner v (LE j))
    (memLp_inner v ((memLp_X hW hX hs0).sub (LX j))) hr).trans ?_
  have q1 := key j v
  have q2 := hm' (t j) s (tp j) hs.1 hsT hh1 v
  have q3 : exp (κ * t j) - 1 ≤ exp (κ * T) := by
    have := exp_le_exp.2 (mul_le_mul_of_nonneg_left (hT j) hκ0.le)
    linarith
  have q4 : quad S v ≤ a * ‖v‖ ^ 2 := by
    refine (quad_le_norm _ _).trans ?_
    have : ‖S‖ ≤ a := by
      have : 0 ≤ ‖S‖ * ‖K‖ ^ 2 := by positivity
      have : 0 ≤ 2 * ‖K‖ + ‖K‖ ^ 2 := by positivity
      linarith
    gcongr
  have q5 : (1 + 1 / r) * (m * (s - t j) * ‖v‖ ^ 2) ≤ 2 * m * r * ‖v‖ ^ 2 := by
    have k1 : 1 + 1 / r ≤ 2 / r := by rw [le_div_iff₀ hr]; field_simp; linarith
    have k0 : 0 ≤ s - t j := sub_nonneg.2 hs.1
    calc _ ≤ 2 / r * (m * r ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ = _ := by field_simp
  have q6 : r * (exp (κ * t j) - 1) * ‖v‖ ^ 2 ≤ r * exp (κ * T) * ‖v‖ ^ 2 := by gcongr
  have q7 : (1 + r) * (quad S v + r * exp (κ * T) * ‖v‖ ^ 2)
      ≤ quad S v + r * (a * ‖v‖ ^ 2) + 2 * (r * exp (κ * T) * ‖v‖ ^ 2) := by
    have k1 := mul_le_mul_of_nonneg_left q4 hr.le
    have k2 : 0 ≤ r * exp (κ * T) * ‖v‖ ^ 2 := by positivity
    nlinarith
  calc _ ≤ (1 + r) * (quad S v + r * exp (κ * T) * ‖v‖ ^ 2)
        + (1 + 1 / r) * (m * (s - t j) * ‖v‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_left q2 (by positivity))
    _ ≤ _ := by linarith

/-- mean square of `M (X_s - Z_j)` -/
theorem filter_norm (hW : IsWiener F P W) (hV : IsWiener F P V) (hWV : IndepProcesses P W V)
    (hX : IsSource P A B W X) (hY : IsSensor P C X V Y) (hS : S.PosSemidef)
    (hR : S * Cᵀ * C * S = drift A B S) (T : ℝ) (M : Mat n) :
    ∃ c, 0 ≤ c ∧ ∀ (t : ℕ → ℝ) (r : ℝ), t 0 = 0 → Monotone t → (∀ j, t j ≤ T) → 0 < r → r ≤ 1 →
      (∀ j, t (j + 1) - t j ≤ r ^ 2) → ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
        Integrable (fun ω =>
          ‖act M (X s ω - filt A C (S * Cᵀ) t (fun i => Y (t i) ω) j)‖ ^ 2) P ∧
        ∫ ω, ‖act M (X s ω - filt A C (S * Cᵀ) t (fun i => Y (t i) ω) j)‖ ^ 2 ∂P
          ≤ (M * S * Mᵀ).trace + c * r := by
  obtain ⟨c, hc0, hc⟩ := filter_bound hW hV hWV hX hY hS hR T
  refine ⟨c * ∑ i, ‖act Mᵀ (EuclideanSpace.single i (1 : ℝ))‖ ^ 2, by positivity,
    fun t r h0 hm hT hr hr1 hst j s hs => ?_⟩
  obtain ⟨hL, hq⟩ := hc t r h0 hm hT hr hr1 hst j s hs
  have LM := memLp_act M hL
  refine ⟨(memLp_two_iff_integrable_sq_norm LM.aestronglyMeasurable).1 LM, ?_⟩
  have e : ∀ x : Vec n, ‖act M x‖ ^ 2
      = ∑ i, (inner ℝ (act Mᵀ (EuclideanSpace.single i (1 : ℝ))) x : ℝ) ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_act_left]; simp [EuclideanSpace.inner_single_left]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => (memLp_inner _ hL).integrable_sq]
  refine (Finset.sum_le_sum fun i _ => hq _).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : quad S (act Mᵀ (EuclideanSpace.single i (1 : ℝ)))
        = quad (M * S * Mᵀ) (EuclideanSpace.single i (1 : ℝ)) := by
      rw [quad_inner, inner_act, transpose_transpose, quad_inner, act_mul, act_mul]
    rw [this]
    simp [quad, Matrix.diag]
  · exact Finset.sum_congr rfl fun i _ => by ring

end TSU

#print axioms TSU.filter_norm
