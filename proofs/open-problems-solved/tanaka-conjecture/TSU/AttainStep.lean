import TSU.AttainMoment
import TSU.AttainGCR
import TSU.Algebra

/-!
# Section 8, (i): the filter on a grid, and the terms of one step

`filt` is the discrete (Euler) filter with the constant gain `L = S Cᵀ`. If `S` solves the
Riccati equation `S Cᵀ C S = A S + S Aᵀ + B Bᵀ`, the second moments of its error stay below `S`,
up to a term that goes to zero with the mesh.
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B C S : Mat n}

/-- the filter on the grid `t`, from the observations `y j` at the times `t j` -/
noncomputable def filt (A C L : Mat n) (t : ℕ → ℝ) (y : ℕ → Vec n) : ℕ → Vec n
  | 0 => 0
  | j + 1 => filt A C L t y j + (t (j + 1) - t j) • act A (filt A C L t y j)
      + act L (y (j + 1) - y j - (t (j + 1) - t j) • act C (filt A C L t y j))

theorem filt_congr {L : Mat n} {t : ℕ → ℝ} {y z : ℕ → Vec n} : ∀ {j : ℕ}, (∀ i ≤ j, y i = z i) →
    filt A C L t y j = filt A C L t z j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [filt]
    rw [filt_congr (j := j) fun i hi => h i (hi.trans (Nat.le_succ j)), h j (Nat.le_succ j),
      h (j + 1) le_rfl]

theorem filt_meas {L : Mat n} {t : ℕ → ℝ} {β : Type*} [MeasurableSpace β] {y : β → ℕ → Vec n}
    {j : ℕ} (h : ∀ i ≤ j, Measurable fun b => y b i) :
    Measurable fun b => filt A C L t (y b) j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have h1 := ih fun i hi => h i (hi.trans (Nat.le_succ j))
    simp only [filt]
    generalize t (j + 1) - t j = d
    have h2 : Measurable fun b => d • act A (filt A C L t (y b) j) :=
      ((measurable_act A).comp h1).const_smul d
    have h3 : Measurable fun b => d • act C (filt A C L t (y b) j) :=
      ((measurable_act C).comp h1).const_smul d
    have h4 : Measurable fun b => y b (j + 1) - y b j := (h (j + 1) le_rfl).sub (h j (Nat.le_succ j))
    exact (h1.add h2).add ((measurable_act L).comp (h4.sub h3))

theorem filt_measurable (L : Mat n) (t : ℕ → ℝ) (j : ℕ) :
    Measurable fun y : ℕ → Vec n => filt A C L t y j :=
  filt_meas (y := fun y => y) fun i _ => measurable_pi_apply i

/-! ## algebra of the step -/

theorem quad_inner (M : Mat n) (v : Vec n) : quad M v = inner ℝ v (act M v) := by
  simp only [quad, act, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

theorem norm_act_sq (M : Mat n) (v : Vec n) : ‖act Mᵀ v‖ ^ 2 = quad (M * Mᵀ) v := by
  rw [quad_inner, act_mul, ← real_inner_self_eq_norm_sq, inner_act, transpose_transpose]

theorem quad_add (M N : Mat n) (v : Vec n) : quad (M + N) v = quad M v + quad N v := by
  simp only [quad, add_mulVec, dotProduct_add]

theorem quad_sub (M N : Mat n) (v : Vec n) : quad (M - N) v = quad M v - quad N v := by
  simp only [quad, sub_mulVec, dotProduct_sub]

theorem quad_le_norm (M : Mat n) (v : Vec n) : quad M v ≤ ‖M‖ * ‖v‖ ^ 2 := by
  rw [quad_inner]
  refine (real_inner_le_norm _ _).trans ?_
  nlinarith [norm_act_le M v, norm_nonneg v]

/-- `quad S (v + d Kᵀ v)`, `K = A - S Cᵀ C`, through the Riccati equation -/
theorem riccati_step (hS : Sᵀ = S) (hR : S * Cᵀ * C * S = drift A B S) (v : Vec n) (d : ℝ) :
    quad S (v + d • act (A - S * Cᵀ * C)ᵀ v) + d * ‖act Bᵀ v‖ ^ 2 + d * ‖act (S * Cᵀ)ᵀ v‖ ^ 2
      = quad S v + d ^ 2 * quad S (act (A - S * Cᵀ * C)ᵀ v) := by
  set K := A - S * Cᵀ * C with hK
  have h1 : quad S (v + d • act Kᵀ v)
      = quad S v + d * (quad (K * S) v + quad (S * Kᵀ) v) + d ^ 2 * quad S (act Kᵀ v) := by
    have e1 : (inner ℝ (act Kᵀ v) (act S v) : ℝ) = quad (K * S) v := by
      rw [inner_act, transpose_transpose, quad_inner, act_mul]
    have e2 : (inner ℝ v (act S (act Kᵀ v)) : ℝ) = quad (S * Kᵀ) v := by
      rw [quad_inner, act_mul]
    rw [quad_inner, act_add, act_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      e1, e2, quad_inner S v, quad_inner S (act Kᵀ v)]
    ring
  have h2 : quad (K * S) v + quad (S * Kᵀ) v + quad (B * Bᵀ) v
      + quad (S * Cᵀ * (S * Cᵀ)ᵀ) v = 0 := by
    rw [← quad_add, ← quad_add, ← quad_add]
    have e : K * S + S * Kᵀ + B * Bᵀ + S * Cᵀ * (S * Cᵀ)ᵀ = drift A B S - S * Cᵀ * C * S := by
      simp only [hK, drift, transpose_sub, transpose_mul, transpose_transpose, hS, sub_mul,
        mul_sub, Matrix.mul_assoc]
      abel
    rw [e, hR, sub_self]; simp [quad]
  rw [h1, norm_act_sq, norm_act_sq]
  linear_combination d * h2

/-- the recursion for the error -/
theorem error_step {L : Mat n} {t : ℕ → ℝ} {y : ℕ → Vec n} {j : ℕ} {x x' ΔV I : Vec n}
    (hy : y (j + 1) - y j = act C I + ΔV) :
    x' - filt A C L t y (j + 1)
      = ((x - filt A C L t y j) + (t (j + 1) - t j) • act (A - L * C) (x - filt A C L t y j))
        + (x' - act (Phi A (t (j + 1) - t j)) x) + (-(act L ΔV))
        + (act (Phi A (t (j + 1) - t j) - 1 - (t (j + 1) - t j) • A) x
          - act (L * C) (I - (t (j + 1) - t j) • x)) := by
  simp only [filt, hy, sub_act, act_sub, act_add, act_smul, smul_act, act_mul, act_one, smul_sub]
  abel

/-- the arithmetic of one step -/
theorem step_real {q M R s c a d r N : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 < d)
    (hr : 0 < r) (hr1 : r ≤ 1) (hdr : d ≤ r ^ 2)
    (h1 : q ≤ (1 + d * r) * M + (1 + 1 / (d * r)) * R)
    (h2 : M ≤ s + a * d ^ 2 * N + c * (1 + a * d) * N) (h3 : s ≤ a * N) (h4 : R ≤ a * d ^ 3 * N) :
    q ≤ s + (c * (1 + (5 * a + 1) * d) + (5 * a + 1) * d * r) * N := by
  have hrr : r ^ 2 ≤ r := by nlinarith
  have hd1 : d ≤ r := hdr.trans hrr
  have hdr1 : d * r ≤ 1 := by nlinarith
  have hdr0 : 0 < d * r := by positivity
  have e1 : (1 + 1 / (d * r)) * R ≤ 2 * a * (d * r) * N := by
    have : (1 + 1 / (d * r)) ≤ 2 / (d * r) := by
      rw [le_div_iff₀ hdr0]; field_simp; linarith
    calc _ ≤ (1 + 1 / (d * r)) * (a * d ^ 3 * N) := by gcongr
      _ ≤ 2 / (d * r) * (a * d ^ 3 * N) := by gcongr
      _ = 2 * a * N * (d ^ 2 / r) := by field_simp
      _ ≤ 2 * a * N * (d * r) := by
          gcongr
          rw [div_le_iff₀ hr]; nlinarith
      _ = _ := by ring
  have e2 : (1 + d * r) * M ≤ s + d * r * (a * N) + 2 * (a * (d * r) * N)
      + c * (1 + (2 * a + 1) * d) * N := by
    calc _ ≤ (1 + d * r) * (s + a * d ^ 2 * N + c * (1 + a * d) * N) := by gcongr
      _ = s + d * r * s + (1 + d * r) * (a * d ^ 2 * N)
          + c * ((1 + d * r) * (1 + a * d)) * N := by ring
      _ ≤ _ := by
          have i1 : d * r * s ≤ d * r * (a * N) := by gcongr
          have i2 : (1 + d * r) * (a * d ^ 2 * N) ≤ 2 * (a * (d * r) * N) := by
            have : d ^ 2 ≤ d * r := by nlinarith
            have : a * d ^ 2 * N ≤ a * (d * r) * N := by gcongr
            have h0 : 0 ≤ a * d ^ 2 * N := by positivity
            nlinarith
          have i3 : (1 + d * r) * (1 + a * d) ≤ 1 + (2 * a + 1) * d := by
            have j1 : d * r ≤ d := by nlinarith
            have j2 : d * r * (a * d) ≤ a * d := by
              have : 0 ≤ a * d := by positivity
              nlinarith
            nlinarith
          have i4 : c * ((1 + d * r) * (1 + a * d)) * N ≤ c * (1 + (2 * a + 1) * d) * N := by
            gcongr
          linarith
  have e3 : 0 ≤ c * (3 * a * d) * N := by positivity
  have e4 : 0 ≤ d * r * N := by positivity
  nlinarith

/-! ## uncorrelated terms -/

theorem mean_inner {R : Mat n} {u : Ω → Vec n} (hu : Measurable u)
    (h : P.map u = multivariateGaussian 0 R) (v : Vec n) : ∫ ω, (inner ℝ v (u ω) : ℝ) ∂P = 0 := by
  have h2 : ∫ ω, (inner ℝ v (u ω) : ℝ) ∂P = ∫ y, (innerSL ℝ v) y ∂(P.map u) := by
    rw [integral_map hu.aemeasurable (by fun_prop)]; rfl
  rw [h2, h, ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
  simp

theorem cross_zero {f u : Ω → Vec n} (hi : IndepFun f u P) (hf : Measurable f) (hu : Measurable u)
    {v w : Vec n} (h0 : ∫ ω, (inner ℝ w (u ω) : ℝ) ∂P = 0) :
    ∫ ω, (inner ℝ v (f ω) : ℝ) * inner ℝ w (u ω) ∂P = 0 := by
  have mc : ∀ v : Vec n, Measurable fun y : Vec n => (inner ℝ v y : ℝ) := fun v => by fun_prop
  have h2 := (hi.comp (mc v) (mc w)).integral_fun_mul_eq_mul_integral
    ((mc v).comp hf).aestronglyMeasurable ((mc w).comp hu).aestronglyMeasurable
  simp only [Function.comp] at h2
  rw [h2, h0, mul_zero]

theorem quad_smul_one (h : ℝ) (v : Vec n) : quad (h • (1 : Mat n)) v = h * ‖v‖ ^ 2 := by
  rw [quad_inner, smul_act, act_one, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- mean square of the three uncorrelated terms -/
theorem three (hW : IsWiener F P W) (hV : IsWiener F P V) (hWV : IndepProcesses P W V)
    (hX : IsSource P A B W X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {e : Ω → Vec n}
    (he : Measurable[Fbar F P s] e) (hem : Measurable e) (heL : MemLp e 2 P) (v w z : Vec n) :
    MemLp (fun ω => (inner ℝ v (e ω) : ℝ) + inner ℝ w (noise A X s t ω)
        + -inner ℝ z (V t ω - V s ω)) 2 P ∧
    ∫ ω, ((inner ℝ v (e ω) : ℝ) + inner ℝ w (noise A X s t ω) + -inner ℝ z (V t ω - V s ω)) ^ 2 ∂P
      = (∫ ω, (inner ℝ v (e ω) : ℝ) ^ 2 ∂P) + quad (Gram A (B * Bᵀ) (t - s)) w
        + (t - s) * ‖z‖ ^ 2 := by
  have ht := hs.trans hst
  have mN := measurable_noise hX s t
  have lN := law_noise hW hX hs hst
  have mV : Measurable fun ω => V t ω - V s ω := (hV.meas ht).sub (hV.meas hs)
  have lV := hV.law s t hs hst
  have pV : ((t - s) • (1 : Mat n)).PosSemidef := PosSemidef.one.smul (sub_nonneg.2 hst)
  have LN := memLp_of_law mN lN
  have LV := memLp_of_law mV lV
  have a1 := memLp_inner v heL
  have a2 := memLp_inner w LN
  have a3 := memLp_inner z LV
  have c1 : ∫ ω, (inner ℝ v (e ω) : ℝ) * inner ℝ w (noise A X s t ω) ∂P = 0 :=
    cross_zero (indep_noise hW hX hs hst he) hem mN (mean_inner mN lN w)
  have c2 : ∫ ω, (inner ℝ v (e ω) : ℝ) * inner ℝ z (V t ω - V s ω) ∂P = 0 :=
    cross_zero (indep_of_bar (hV.indep s t hs hst).symm he) hem mV (mean_inner mV lV z)
  have kN : Measurable[Fbar (allW hW) P 0] (noise A X s t) :=
    (X_all hW hX ht).sub ((measurable_act _).comp (X_all hW hX hs))
  have iNV : IndepFun (noise A X s t) (fun ω => V t ω - V s ω) P :=
    indep_X_V hW hWV (φ := fun p => p ⟨t, ht⟩ - p ⟨s, hs⟩)
      ((measurable_pi_apply _).sub (measurable_pi_apply _)) (fun r hr => hV.meas hr) kN
  have c3 : ∫ ω, (inner ℝ w (noise A X s t ω) : ℝ) * inner ℝ z (V t ω - V s ω) ∂P = 0 :=
    cross_zero iNV mN mV (mean_inner mV lV z)
  refine ⟨(a1.add a2).add a3.neg, ?_⟩
  have c4 : ∫ ω, ((inner ℝ v (e ω) : ℝ) + inner ℝ w (noise A X s t ω))
      * -inner ℝ z (V t ω - V s ω) ∂P = 0 := by
    have j1 : Integrable (fun ω => (inner ℝ v (e ω) : ℝ) * inner ℝ z (V t ω - V s ω)) P :=
      a1.integrable_mul a3
    have j2 : Integrable (fun ω => (inner ℝ w (noise A X s t ω) : ℝ)
      * inner ℝ z (V t ω - V s ω)) P := a2.integrable_mul a3
    have e1 : ∀ ω, ((inner ℝ v (e ω) : ℝ) + inner ℝ w (noise A X s t ω))
        * -inner ℝ z (V t ω - V s ω) = -((inner ℝ v (e ω) : ℝ) * inner ℝ z (V t ω - V s ω)
          + (inner ℝ w (noise A X s t ω) : ℝ) * inner ℝ z (V t ω - V s ω)) := fun ω => by ring
    simp_rw [e1]
    rw [integral_neg, integral_add j1 j2, c2, c3]; simp
  have h5 := e2_add (a1.add a2) a3.neg c4
  simp only [Pi.add_apply, Pi.neg_apply] at h5
  rw [h5, e2_add a1 a2 c1]
  simp only [neg_sq]
  rw [e2_sec w LN, e2_sec z LV, sec_of_law (Gram_psd A B (sub_nonneg.2 hst)) mN lN,
    sec_of_law pV mV lV, quad_smul_one]

/-! ## moments of the source on `[0, T]` -/

theorem source_moments (hW : IsWiener F P W) (hX : IsSource P A B W X) (T : ℝ) :
    ∃ m, 0 ≤ m ∧ (∀ s ∈ Icc 0 T, ∀ v, ∫ ω, (inner ℝ v (X s ω) : ℝ) ^ 2 ∂P ≤ m * ‖v‖ ^ 2) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ 1 → ∀ v,
        ∫ ω, (inner ℝ v (X t ω - X s ω) : ℝ) ^ 2 ∂P ≤ m * (t - s) * ‖v‖ ^ 2 := by
  obtain ⟨g, hg0, hg⟩ := Gram_bounds A B T
  obtain ⟨p, hp0, hp⟩ := Phi_bounds A T
  have h1 : ∀ s ∈ Icc 0 T, ∀ v, ∫ ω, (inner ℝ v (X s ω) : ℝ) ^ 2 ∂P ≤ g * |T| * ‖v‖ ^ 2 := by
    intro s hs v
    rw [e2_sec v (memLp_X hW hX hs.1), sec_X hW hX hs.1]
    refine ((hg s hs v).1).trans ?_
    have := hs.2.trans (le_abs_self T)
    gcongr
  refine ⟨g * |T| + (2 * (g * |T| * p ^ 2) + 2 * g), by positivity, fun s hs v => ?_, ?_⟩
  · refine (h1 s hs v).trans ?_
    gcongr
    have : 0 ≤ 2 * (g * |T| * p ^ 2) + 2 * g := by positivity
    linarith
  intro s t hs hst htT hh v
  have hd0 : 0 ≤ t - s := sub_nonneg.2 hst
  have hd : t - s ∈ Icc 0 T := ⟨hd0, by linarith⟩
  have mN := measurable_noise hX s t
  have lN := law_noise hW hX hs hst
  have LN := memLp_of_law mN lN
  have e : ∀ ω, (inner ℝ v (X t ω - X s ω) : ℝ)
      = inner ℝ (act (Phi A (t - s) - 1)ᵀ v) (X s ω) + inner ℝ v (noise A X s t ω) := by
    intro ω
    rw [← inner_act_left, ← inner_add_right]
    congr 1
    simp only [noise, sub_act, act_one]; abel
  simp_rw [e]
  refine (e2_peter (memLp_inner _ (memLp_X hW hX hs)) (memLp_inner _ LN) one_pos).trans ?_
  have b1 : ∫ ω, (inner ℝ (act (Phi A (t - s) - 1)ᵀ v) (X s ω) : ℝ) ^ 2 ∂P
      ≤ g * |T| * p ^ 2 * (t - s) * ‖v‖ ^ 2 := by
    refine (h1 s ⟨hs, hst.trans htT⟩ _).trans ?_
    have i1 : ‖act (Phi A (t - s) - 1)ᵀ v‖ ≤ p * (t - s) * ‖v‖ :=
      (act_transpose_le _ _).trans
        (mul_le_mul_of_nonneg_right (hp _ hd).2.1 (norm_nonneg _))
    have i2 : ‖act (Phi A (t - s) - 1)ᵀ v‖ ^ 2 ≤ p ^ 2 * (t - s) * ‖v‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) i1 2).trans ?_
      have : (t - s) ^ 2 ≤ t - s := by nlinarith
      calc (p * (t - s) * ‖v‖) ^ 2 = p ^ 2 * (t - s) ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ g * |T| * (p ^ 2 * (t - s) * ‖v‖ ^ 2) := by gcongr
      _ = _ := by ring
  have b2 : ∫ ω, (inner ℝ v (noise A X s t ω) : ℝ) ^ 2 ∂P ≤ g * (t - s) * ‖v‖ ^ 2 := by
    rw [e2_sec v LN, sec_of_law (Gram_psd A B hd0) mN lN]
    exact (hg _ hd v).1
  have b3 : 0 ≤ g * |T| * (t - s) * ‖v‖ ^ 2 := by positivity
  nlinarith

/-- the remainder of one step -/
theorem remainder (hW : IsWiener F P W) (hX : IsSource P A B W X) (M : Mat n) (T : ℝ) :
    ∃ a, 0 ≤ a ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → t - s ≤ 1 →
      MemLp (fun ω => act (Phi A (t - s) - 1 - (t - s) • A) (X s ω)
        - act M ((∫ r in s..t, X r ω) - (t - s) • X s ω)) 2 P ∧ ∀ v,
      ∫ ω, (inner ℝ v (act (Phi A (t - s) - 1 - (t - s) • A) (X s ω)
        - act M ((∫ r in s..t, X r ω) - (t - s) • X s ω)) : ℝ) ^ 2 ∂P
        ≤ a * (t - s) ^ 3 * ‖v‖ ^ 2 := by
  obtain ⟨m, hm0, hm, hm'⟩ := source_moments hW hX T
  obtain ⟨p, hp0, hp⟩ := Phi_bounds A T
  refine ⟨2 * (m * p ^ 2) + 2 * (m * ‖M‖ ^ 2), by positivity, fun s t hs hst htT hh => ?_⟩
  have hd0 : 0 ≤ t - s := sub_nonneg.2 hst
  have hd : t - s ∈ Icc 0 T := ⟨hd0, by linarith⟩
  have LX := memLp_X hW hX hs
  obtain ⟨LI, hI⟩ := int_err (P := P) hX.continuous hX.measurable (hX.measurable s) hs hst
    (fun r hr => (memLp_X hW hX (hs.trans hr.1)).sub LX) (c := fun v => m * (t - s) * ‖v‖ ^ 2)
    (fun v r hr => (hm' s r hs hr.1 (hr.2.trans htT) (by linarith [hr.2]) v).trans (by
      have := hr.2; gcongr))
  refine ⟨(memLp_act _ LX).sub (memLp_act M LI), fun v => ?_⟩
  set D := Phi A (t - s) - 1 - (t - s) • A with hD
  have e : ∀ ω, (inner ℝ v (act D (X s ω) - act M ((∫ r in s..t, X r ω) - (t - s) • X s ω)) : ℝ)
      = inner ℝ (act Dᵀ v) (X s ω)
        + inner ℝ (-(act Mᵀ v)) ((∫ r in s..t, X r ω) - (t - s) • X s ω) := fun ω => by
    rw [inner_sub_right, inner_act_left, inner_act_left, inner_neg_left]; ring
  simp_rw [e]
  refine (e2_peter (memLp_inner _ LX) (memLp_inner _ LI) one_pos).trans ?_
  have b1 : ∫ ω, (inner ℝ (act Dᵀ v) (X s ω) : ℝ) ^ 2 ∂P
      ≤ m * p ^ 2 * (t - s) ^ 3 * ‖v‖ ^ 2 := by
    refine (hm s ⟨hs, hst.trans htT⟩ _).trans ?_
    have i1 : ‖act Dᵀ v‖ ≤ p * (t - s) ^ 2 * ‖v‖ :=
      (act_transpose_le _ _).trans
        (mul_le_mul_of_nonneg_right (hp _ hd).2.2 (norm_nonneg _))
    have i2 : (t - s) ^ 4 ≤ (t - s) ^ 3 := by
      have : 0 ≤ (t - s) ^ 3 := by positivity
      nlinarith
    calc _ ≤ m * (p * (t - s) ^ 2 * ‖v‖) ^ 2 := by gcongr
      _ = m * p ^ 2 * (t - s) ^ 4 * ‖v‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b2 : ∫ ω, (inner ℝ (-(act Mᵀ v)) ((∫ r in s..t, X r ω) - (t - s) • X s ω) : ℝ) ^ 2 ∂P
      ≤ m * ‖M‖ ^ 2 * (t - s) ^ 3 * ‖v‖ ^ 2 := by
    refine (hI _).trans ?_
    rw [norm_neg]
    calc _ ≤ (t - s) ^ 2 * (m * (t - s) * (‖M‖ * ‖v‖) ^ 2) := by
          have := act_transpose_le M v; gcongr
      _ = _ := by ring
  linarith

/-! ## the error of the filter -/

theorem filt_memLp {L : Mat n} {t : ℕ → ℝ} {y : ℕ → Ω → Vec n} (hy : ∀ j, MemLp (y j) 2 P)
    (j : ℕ) : MemLp (fun ω => filt A C L t (fun i => y i ω) j) 2 P := by
  induction j with
  | zero => simpa only [filt] using memLp_const (0 : Vec n)
  | succ j h =>
    simp only [filt]
    generalize t (j + 1) - t j = d
    have h2 : MemLp (fun ω => d • act A (filt A C L t (fun i => y i ω) j)) 2 P :=
      (memLp_act A h).const_smul d
    have h3 : MemLp (fun ω => d • act C (filt A C L t (fun i => y i ω) j)) 2 P :=
      (memLp_act C h).const_smul d
    have h4 : MemLp (fun ω => y (j + 1) ω - y j ω) 2 P := (hy (j + 1)).sub (hy j)
    exact (h.add h2).add (memLp_act L (h4.sub h3))

theorem Y_memLp (hW : IsWiener F P W) (hV : IsWiener F P V) (hX : IsSource P A B W X)
    (hY : IsSensor P C X V Y) {t : ℝ} (ht : 0 ≤ t) : MemLp (Y t) 2 P := by
  obtain ⟨m, hm0, hm, -⟩ := source_moments hW hX t
  obtain ⟨LI, -⟩ := int_err (P := P) hX.continuous hX.measurable (u := fun _ => 0)
    measurable_const le_rfl ht (fun r hr => (memLp_X hW hX hr.1).sub (memLp_const 0))
    (c := fun v => m * ‖v‖ ^ 2) (fun v r hr => by simpa using hm r hr v)
  have LV := memLp_of_law ((hV.meas ht).sub (hV.meas le_rfl)) (hV.law 0 t le_rfl ht)
  refine ((memLp_act C LI).add LV).ae_eq ?_
  filter_upwards [hY.equation, hV.zero] with ω h h0
  have hi : IntervalIntegrable (fun s => X s ω) volume 0 t :=
    ContinuousOn.intervalIntegrable ((hX.continuous ω).mono fun s hs => by
      rw [uIcc_of_le ht] at hs; exact hs.1)
  have e : act C (∫ s in (0 : ℝ)..t, X s ω) = ∫ s in (0 : ℝ)..t, act C (X s ω) := by
    simp_rw [act_eq_clm]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm _ hi).symm
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [h t ht, smul_zero, sub_zero, e, h0, sub_zero]

/-- the observation over one step -/
theorem Y_step (hX : IsSource P A B W X) (hY : IsSensor P C X V Y) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : ∀ᵐ ω ∂P, Y t ω - Y s ω = act C (∫ r in s..t, X r ω) + (V t ω - V s ω) := by
  filter_upwards [hY.equation] with ω h
  have hi : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun s => X s ω) volume a b :=
    fun a b ha hb => ContinuousOn.intervalIntegrable ((hX.continuous ω).mono fun s hs =>
      (le_min ha hb).trans hs.1)
  have e : ∀ a b, 0 ≤ a → 0 ≤ b →
      act C (∫ s in a..b, X s ω) = ∫ s in a..b, act C (X s ω) := fun a b ha hb => by
    simp_rw [act_eq_clm]
    exact (ContinuousLinearMap.intervalIntegral_comp_comm _ (hi a b ha hb)).symm
  have ht := hs.trans hst
  rw [h t ht, h s hs, ← e 0 t le_rfl ht, ← e 0 s le_rfl hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 s le_rfl hs) (hi s t hs ht), act_add]
  abel

end TSU
