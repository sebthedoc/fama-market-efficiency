/-
  FiniteTimingValue.lean
  Wave 47 — 17th Lean 4 module extending Wave 45's `FiniteTimingSeparation.lean`
  to prove Astra v20's EXACT matching unrestricted minimax game values over ALL
  admissible strategies `AdmissibleStrategy T` and ALL admissible split-budget
  mechanisms `Mechanism T C z` (for all `T ≥ 2`, `C ≥ 0`, `z ≥ 0`):

  1. Exact unrestricted uniform audit value:
       R_unif_star T C z = max (2 * (T : ℝ) - z) 0
     - Lower bound (all `mech : Mechanism T C z`):
         flipping the current bit at every date (`flow = !b`, `mark = b`) preserves
         `flowLaw` identically, earns `2 * T`, and suffers at most `z` differential
         mark penalty; obedience earns `0`. Hence `max (2*T - z) 0 ≤ R_unif_all mech`.
     - Upper bound (explicit `unifMech T C z hC hz` with `F_flow = 0`, `F_mark = z · 1_{m ≠ q_s}`):
         every admissible `σ` satisfies `expectedGain σ ≤ 2 * T * p_unif(σ)` with
         `0 ≤ p_unif(σ) ≤ 1`, hence `unifNetPayoff unifMech σ ≤ (2*T - z) * p_unif(σ) ≤ max (2*T - z) 0`.
     - Attainment: `R_unif_all (unifMech T C z hC hz) = max (2 * (T : ℝ) - z) 0`.

  2. Exact unrestricted terminal audit value:
       R_term_star T hT C z = 2 * ((T : ℝ) - 1) + max (2 - z) 0
     - Lower bound (all `mech : Mechanism T C z`):
         `flipInteriorStrategy hT` (flipping strictly before the last date, `flow = !b`
         for `t < T - 1` and `flow = mark = b` at `t = T - 1`) preserves BOTH `flowLaw`
         AND `termJointLaw`, earning `2 * (T - 1)` identically; `flipAllStrategy T`
         preserves `flowLaw` and earns `2 * T`, giving at least `2*(T-1) + (2 - z)`.
     - Upper bound (explicit terminal mismatch mechanism `termMech T hT C z hC hz` with
         `F_flow = 0`, `F_mark(q, s, m) = z · 1_{s = T-1 ∧ m ≠ q_s}`):
         every admissible `σ` satisfies `periodPayoff ≤ 2` on the `T - 1` interior dates
         and `∫ periodPayoff (lastIdx hT) ≤ 2 * p_term(σ)` with `0 ≤ p_term(σ) ≤ 1`,
         hence `termNetPayoff termMech σ ≤ 2*(T-1) + (2 - z) * p_term(σ) ≤ 2*(T-1) + max (2 - z) 0`.
     - Attainment: `R_term_all hT (termMech T hT C z hC hz) = 2 * ((T : ℝ) - 1) + max (2 - z) 0`.

  3. Exact separation theorem (corrected shift):
       R_term_star T hT C z - R_unif_star T C z = min (max (z - 2) 0) (2 * ((T : ℝ) - 1))
     - Equals `0` for `0 ≤ z ≤ 2` (flipping last incurs full penalty `z` under both audits).
     - Equals `z - 2 > 0` for `2 < z < 2 * T`.
     - Equals `2 * (T - 1)` for all `z ≥ 2 * T`.
     Note: The true difference vanishes on `[0, 2]` and saturates at `z = 2 * T`, NOT `z = 2 * (T - 1)`.

  4. Concrete semantic witnesses at `(T=2, z=1)`, `(T=2, z=3)`, `(T=2, z=4)`, `(T=4, z=5)`,
     plus exact consistency check against Wave 45's `G_gain T`.
-/

import Mathlib

set_option autoImplicit false

namespace FiniteTimingValue

open MeasureTheory

/-! ### 1. State space, sign encoding, and probability measures -/

/-- Outcome space for horizon `T`: fundamental bits `b` and independent noise bits `u`. -/
abbrev Ω (T : ℕ) : Type := (Fin T → Bool) × (Fin T → Bool)

/-- Public order-flow path space. -/
abbrev Flow (T : ℕ) : Type := Fin T → Bool

/-- Terminal observation space: full public flow path and terminal mark. -/
abbrev TermObs (T : ℕ) : Type := Flow T × Bool

/-- Secret-audit observation space: full public flow path, audit date `S`, and mark `M_S`. -/
abbrev UnifObs (T : ℕ) : Type := Flow T × Fin T × Bool

/-- The terminal period index `T - 1` for horizon `T ≥ 2`. -/
def lastIdx {T : ℕ} (hT : 2 ≤ T) : Fin T :=
  ⟨T - 1, by omega⟩

/-- Binary sign encoding: `true ↦ 1`, `false ↦ -1`. -/
def sign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] lemma sign_true : sign true = 1 := rfl
@[simp] lemma sign_false : sign false = -1 := rfl

lemma sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

/-- Common uniform prior `P₀` on `Ω T`. -/
noncomputable def priorMeasure (T : ℕ) : Measure (Ω T) :=
  ((Fintype.card (Ω T) : ENNReal)⁻¹) • Measure.count

/-- Uniform secret-audit measure on `Fin T`. -/
noncomputable def auditMeasure (T : ℕ) : Measure (Fin T) :=
  ((T : ENNReal)⁻¹) • Measure.count

/-- Joint prior measure on `Ω T × Fin T` with independent secret audit date `S`. -/
noncomputable def jointPrior (T : ℕ) : Measure (Ω T × Fin T) :=
  (priorMeasure T).prod (auditMeasure T)

lemma card_Ω_pos (T : ℕ) : 0 < Fintype.card (Ω T) :=
  Fintype.card_pos_iff.mpr ⟨(fun _ => false, fun _ => false)⟩

lemma priorMeasure_univ (T : ℕ) : priorMeasure T Set.univ = 1 := by
  have hne : (Fintype.card (Ω T) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (card_Ω_pos T).ne'
  rw [priorMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

instance instIsProbPrior (T : ℕ) : IsProbabilityMeasure (priorMeasure T) :=
  ⟨priorMeasure_univ T⟩

lemma auditMeasure_univ (T : ℕ) [NeZero T] : auditMeasure T Set.univ = 1 := by
  have hne : (T : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  rw [auditMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

instance instIsProbAudit (T : ℕ) [NeZero T] : IsProbabilityMeasure (auditMeasure T) :=
  ⟨auditMeasure_univ T⟩

instance instIsProbJoint (T : ℕ) [NeZero T] : IsProbabilityMeasure (jointPrior T) := by
  unfold jointPrior
  infer_instance

/-- Any bijection on `Ω T` preserves the uniform prior `priorMeasure T`. -/
lemma map_perm_priorMeasure (T : ℕ) (e : Equiv.Perm (Ω T)) :
    Measure.map e (priorMeasure T) = priorMeasure T := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite e) hs]
  simp only [priorMeasure, smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply (measurable_of_finite e hs), Measure.count_apply hs]
  have himg : e '' (e ⁻¹' s) = s := e.image_preimage s
  have henc := e.injective.encard_image (e ⁻¹' s)
  rw [himg] at henc
  exact congrArg ENat.toENNReal henc.symm

/-- Integral with respect to `auditMeasure T` as a normalized finite sum. -/
lemma integral_audit (T : ℕ) (f : Fin T → ℝ) :
    ∫ s, f s ∂(auditMeasure T) = (T : ℝ)⁻¹ * ∑ s : Fin T, f s := by
  rw [auditMeasure, integral_smul_measure]
  have hsum : ∫ s, f s ∂Measure.count = ∑ s : Fin T, f s := by
    simp [integral_fintype]
  rw [hsum, smul_eq_mul]
  congr 1
  simp [ENNReal.toReal_inv]

/-- Product-measure integral formula on `jointPrior T`. -/
lemma integral_jointPrior (T : ℕ) [NeZero T] (f : Ω T × Fin T → ℝ) :
    ∫ p, f p ∂(jointPrior T) = (T : ℝ)⁻¹ * ∑ s : Fin T, ∫ ω, f (ω, s) ∂(priorMeasure T) := by
  unfold jointPrior
  rw [integral_prod f (Integrable.of_finite)]
  rw [show (∫ ω, ∫ s, f (ω, s) ∂auditMeasure T ∂priorMeasure T) =
      ∫ s, ∫ ω, f (ω, s) ∂priorMeasure T ∂auditMeasure T from
      integral_integral_swap (Integrable.of_finite)]
  rw [integral_audit]

/-! ### 2. Shared filtration and admissible strategies -/

/-- Prefix projection up to and including period `t`. -/
def prefixProj (T : ℕ) (t : Fin T) (ω : Ω T) :
    (Fin (t.val + 1) → Bool) × (Fin (t.val + 1) → Bool) :=
  (fun i => ω.1 ⟨i.val, by omega⟩, fun i => ω.2 ⟨i.val, by omega⟩)

/-- Shared filtration `ℱ_t`: σ-algebra generated by the history up to time `t`. -/
def timingFiltration (T : ℕ) : Filtration (Fin T) (inferInstance : MeasurableSpace (Ω T)) where
  seq t := MeasurableSpace.comap (prefixProj T t) inferInstance
  mono' t₁ t₂ hle := by
    dsimp only
    have hfactor : prefixProj T t₁ =
        (fun p : (Fin (t₂.val + 1) → Bool) × (Fin (t₂.val + 1) → Bool) =>
          (fun i : Fin (t₁.val + 1) => p.1 ⟨i.val, by omega⟩,
           fun i : Fin (t₁.val + 1) => p.2 ⟨i.val, by omega⟩)) ∘ prefixProj T t₂ := by
      funext ω
      rfl
    rw [hfactor, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
  le' t := (measurable_of_finite (prefixProj T t)).comap_le

/-- Coordinate `ω.1 t` is adapted to `timingFiltration T`. -/
lemma coord1_adapted (T : ℕ) (t : Fin T) :
    Measurable[(timingFiltration T) t] (fun ω : Ω T => ω.1 t) := by
  have h : (fun ω : Ω T => ω.1 t) =
      (fun p : (Fin (t.val + 1) → Bool) × (Fin (t.val + 1) → Bool) =>
        p.1 ⟨t.val, Nat.lt_succ_self t.val⟩) ∘ prefixProj T t := by
    funext ω; rfl
  rw [h]
  exact (measurable_of_finite _).comp (comap_measurable (prefixProj T t))

/-- Negated coordinate `!ω.1 t` is adapted to `timingFiltration T`. -/
lemma not_coord1_adapted (T : ℕ) (t : Fin T) :
    Measurable[(timingFiltration T) t] (fun ω : Ω T => !(ω.1 t)) :=
  (measurable_of_finite Bool.not).comp (coord1_adapted T t)

/-- An admissible causal strategy under the shared filtration `timingFiltration T`. -/
structure AdmissibleStrategy (T : ℕ) where
  /-- Public order flow submitted at period `t`. -/
  flow : Fin T → Ω T → Bool
  /-- Mark/position report exposed if audited at period `t`. -/
  mark : Fin T → Ω T → Bool
  /-- Flow is adapted to the shared filtration. -/
  flow_adapted : ∀ t, Measurable[(timingFiltration T) t] (flow t)
  /-- Mark is adapted to the shared filtration. -/
  mark_adapted : ∀ t, Measurable[(timingFiltration T) t] (mark t)

/-- Full public order-flow path generated by strategy `σ`. -/
def flowPath {T : ℕ} (σ : AdmissibleStrategy T) (ω : Ω T) : Flow T :=
  fun t => σ.flow t ω

/-- Terminal observation `(flow path, terminal mark)`. -/
def termObs {T : ℕ} (hT : 2 ≤ T) (σ : AdmissibleStrategy T) (ω : Ω T) : TermObs T :=
  (flowPath σ ω, σ.mark (lastIdx hT) ω)

/-- Secret-audit observation `(flow path, audit date S, mark at S)`. -/
def unifObs {T : ℕ} (σ : AdmissibleStrategy T) (p : Ω T × Fin T) : UnifObs T :=
  (flowPath σ p.1, p.2, σ.mark p.2 p.1)

/-- Law of the public order-flow path under `σ`. -/
noncomputable def flowLaw {T : ℕ} (σ : AdmissibleStrategy T) : Measure (Flow T) :=
  Measure.map (flowPath σ) (priorMeasure T)

/-- Joint law of `(flow path, terminal mark)` under `σ`. -/
noncomputable def termJointLaw {T : ℕ} (hT : 2 ≤ T) (σ : AdmissibleStrategy T) : Measure (TermObs T) :=
  Measure.map (termObs hT σ) (priorMeasure T)

/-- Joint law of `(flow path, S, mark_S)` under `σ` and secret uniform audit `S`. -/
noncomputable def unifJointLaw {T : ℕ} (σ : AdmissibleStrategy T) : Measure (UnifObs T) :=
  Measure.map (unifObs σ) (jointPrior T)

instance instIsProbFlowLaw {T : ℕ} (σ : AdmissibleStrategy T) :
    IsProbabilityMeasure (flowLaw σ) :=
  ⟨by rw [flowLaw, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ]; simp⟩

instance instIsProbTermLaw {T : ℕ} (hT : 2 ≤ T) (σ : AdmissibleStrategy T) :
    IsProbabilityMeasure (termJointLaw hT σ) :=
  ⟨by rw [termJointLaw, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ]; simp⟩

instance instIsProbUnifLaw {T : ℕ} [NeZero T] (σ : AdmissibleStrategy T) :
    IsProbabilityMeasure (unifJointLaw σ) :=
  ⟨by rw [unifJointLaw, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ]; simp⟩

/-! ### 3. Payoffs, split-budget mechanisms, and unrestricted minimax values -/

/-- Period trading gain from exploiting private information not disclosed in public flow. -/
def periodPayoff {T : ℕ} (σ : AdmissibleStrategy T) (t : Fin T) (ω : Ω T) : ℝ :=
  (sign (σ.mark t ω) - sign (σ.flow t ω)) * sign (ω.1 t)

/-- Total expected trading gain across horizon `T`. -/
noncomputable def expectedGain {T : ℕ} (σ : AdmissibleStrategy T) : ℝ :=
  ∑ t : Fin T, ∫ ω, periodPayoff σ t ω ∂(priorMeasure T)

/-- Pointwise dominance: trading gain is bounded by `2` times the mark–flow mismatch indicator. -/
lemma periodPayoff_le_two_mismatch {T : ℕ} (σ : AdmissibleStrategy T) (t : Fin T) (ω : Ω T) :
    periodPayoff σ t ω ≤ if σ.mark t ω ≠ σ.flow t ω then (2 : ℝ) else 0 := by
  unfold periodPayoff
  by_cases h : σ.mark t ω = σ.flow t ω
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    cases hm : σ.mark t ω <;> cases hf : σ.flow t ω <;> cases hb : ω.1 t <;>
      simp [sign] at h ⊢ <;> norm_num

/-- Universal pointwise upper bound: `periodPayoff σ t ω ≤ 2`. -/
lemma periodPayoff_le_two {T : ℕ} (σ : AdmissibleStrategy T) (t : Fin T) (ω : Ω T) :
    periodPayoff σ t ω ≤ 2 := by
  have h := periodPayoff_le_two_mismatch σ t ω
  split_ifs at h <;> linarith

/-- Split-budget mechanism `F = F_flow + F_mark` with `0 ≤ F_flow ≤ C` and `0 ≤ F_mark ≤ z`. -/
structure Mechanism (T : ℕ) (C z : ℝ) where
  /-- Public-flow-only penalty (`F_flow` depends solely on `q : Flow T`). -/
  F_flow : Flow T → ℝ
  /-- Audit-dependent mark penalty (`F_mark` depends on `(q, S, m_S)`). -/
  F_mark : Flow T → Fin T → Bool → ℝ
  /-- Flow penalty budget constraint. -/
  flow_bounds : ∀ q, 0 ≤ F_flow q ∧ F_flow q ≤ C
  /-- Mark penalty budget constraint. -/
  mark_bounds : ∀ q s m, 0 ≤ F_mark q s m ∧ F_mark q s m ≤ z

/-- The obedient strategy: reveal `b_t` in both flow and mark at every period. -/
def obeyStrategy (T : ℕ) : AdmissibleStrategy T where
  flow t ω := ω.1 t
  mark t ω := ω.1 t
  flow_adapted t := coord1_adapted T t
  mark_adapted t := coord1_adapted T t

/-- Net payoff (regret) of strategy `σ` against mechanism `mech` under terminal audit `S = T - 1`. -/
noncomputable def termNetPayoff {T : ℕ} (hT : 2 ≤ T) {C z : ℝ}
    (mech : Mechanism T C z) (σ : AdmissibleStrategy T) : ℝ :=
  expectedGain σ
    - (∫ q, mech.F_flow q ∂(flowLaw σ) - ∫ q, mech.F_flow q ∂(flowLaw (obeyStrategy T)))
    - (∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT σ)
        - ∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT (obeyStrategy T)))

/-- Net payoff (regret) of strategy `σ` against mechanism `mech` under secret uniform audit. -/
noncomputable def unifNetPayoff {T : ℕ} {C z : ℝ}
    (mech : Mechanism T C z) (σ : AdmissibleStrategy T) : ℝ :=
  expectedGain σ
    - (∫ q, mech.F_flow q ∂(flowLaw σ) - ∫ q, mech.F_flow q ∂(flowLaw (obeyStrategy T)))
    - (∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw σ)
        - ∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw (obeyStrategy T)))

/-- Unrestricted worst-case secret-uniform regret over ALL `AdmissibleStrategy T`. -/
noncomputable def R_unif_all {T : ℕ} {C z : ℝ} (mech : Mechanism T C z) : ℝ :=
  sSup (Set.range (unifNetPayoff mech))

/-- Unrestricted worst-case terminal regret over ALL `AdmissibleStrategy T`. -/
noncomputable def R_term_all {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (mech : Mechanism T C z) : ℝ :=
  sSup (Set.range (termNetPayoff hT mech))

/-- Exact minimax value under secret uniform audit across ALL mechanisms `Mechanism T C z`. -/
noncomputable def R_unif_star (T : ℕ) (C z : ℝ) : ℝ :=
  sInf (Set.range (fun mech : Mechanism T C z => R_unif_all mech))

/-- Exact minimax value under terminal audit across ALL mechanisms `Mechanism T C z`. -/
noncomputable def R_term_star (T : ℕ) (hT : 2 ≤ T) (C z : ℝ) : ℝ :=
  sInf (Set.range (fun mech : Mechanism T C z => R_term_all hT mech))

/-- Expected trading gain of obedience is `0`. -/
theorem obey_expectedGain (T : ℕ) : expectedGain (obeyStrategy T) = 0 := by
  simp [expectedGain, periodPayoff, obeyStrategy]

/-- Net payoff of obedience is `0` under any mechanism (uniform audit). -/
theorem obey_unifNetPayoff {T : ℕ} {C z : ℝ} (mech : Mechanism T C z) :
    unifNetPayoff mech (obeyStrategy T) = 0 := by
  unfold unifNetPayoff
  rw [obey_expectedGain]
  ring

/-- Net payoff of obedience is `0` under any mechanism (terminal audit). -/
theorem obey_termNetPayoff {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (mech : Mechanism T C z) :
    termNetPayoff hT mech (obeyStrategy T) = 0 := by
  unfold termNetPayoff
  rw [obey_expectedGain]
  ring

/-- Uniform upper bound on `expectedGain σ` over ALL strategies: `expectedGain σ ≤ 2 * T`. -/
lemma expectedGain_le_two_T {T : ℕ} (σ : AdmissibleStrategy T) :
    expectedGain σ ≤ 2 * (T : ℝ) := by
  unfold expectedGain
  calc ∑ t : Fin T, ∫ ω, periodPayoff σ t ω ∂(priorMeasure T)
      ≤ ∑ _t : Fin T, ∫ _ω : Ω T, (2 : ℝ) ∂(priorMeasure T) :=
        Finset.sum_le_sum (fun t _ =>
          integral_mono (Integrable.of_finite) (Integrable.of_finite) (periodPayoff_le_two σ t))
    _ = 2 * (T : ℝ) := by
        simp [mul_comm]

/-- `unifNetPayoff mech` is bounded above over ALL admissible strategies. -/
lemma unifNetPayoff_bddAbove {T : ℕ} [NeZero T] {C z : ℝ} (mech : Mechanism T C z) :
    BddAbove (Set.range (unifNetPayoff mech)) := by
  refine ⟨2 * (T : ℝ) + C + z, ?_⟩
  rintro _ ⟨σ, rfl⟩
  unfold unifNetPayoff
  have hg := expectedGain_le_two_T σ
  have hf_lo : 0 ≤ ∫ q, mech.F_flow q ∂(flowLaw σ) :=
    integral_nonneg (fun q => (mech.flow_bounds q).1)
  have hf_hi : ∫ q, mech.F_flow q ∂(flowLaw (obeyStrategy T)) ≤ C := by
    calc ∫ q, mech.F_flow q ∂(flowLaw (obeyStrategy T))
        ≤ ∫ _, C ∂(flowLaw (obeyStrategy T)) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite) (fun q => (mech.flow_bounds q).2)
      _ = C := by simp
  have hm_lo : 0 ≤ ∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw σ) :=
    integral_nonneg (fun x => (mech.mark_bounds x.1 x.2.1 x.2.2).1)
  have hm_hi : ∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw (obeyStrategy T)) ≤ z := by
    calc ∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw (obeyStrategy T))
        ≤ ∫ _, z ∂(unifJointLaw (obeyStrategy T)) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite)
            (fun x => (mech.mark_bounds x.1 x.2.1 x.2.2).2)
      _ = z := by simp
  linarith

/-- `termNetPayoff hT mech` is bounded above over ALL admissible strategies. -/
lemma termNetPayoff_bddAbove {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (mech : Mechanism T C z) :
    BddAbove (Set.range (termNetPayoff hT mech)) := by
  refine ⟨2 * (T : ℝ) + C + z, ?_⟩
  rintro _ ⟨σ, rfl⟩
  unfold termNetPayoff
  have hg := expectedGain_le_two_T σ
  have hf_lo : 0 ≤ ∫ q, mech.F_flow q ∂(flowLaw σ) :=
    integral_nonneg (fun q => (mech.flow_bounds q).1)
  have hf_hi : ∫ q, mech.F_flow q ∂(flowLaw (obeyStrategy T)) ≤ C := by
    calc ∫ q, mech.F_flow q ∂(flowLaw (obeyStrategy T))
        ≤ ∫ _, C ∂(flowLaw (obeyStrategy T)) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite) (fun q => (mech.flow_bounds q).2)
      _ = C := by simp
  have hm_lo : 0 ≤ ∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT σ) :=
    integral_nonneg (fun x => (mech.mark_bounds x.1 (lastIdx hT) x.2).1)
  have hm_hi : ∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT (obeyStrategy T)) ≤ z := by
    calc ∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT (obeyStrategy T))
        ≤ ∫ _, z ∂(termJointLaw hT (obeyStrategy T)) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite)
            (fun x => (mech.mark_bounds x.1 (lastIdx hT) x.2).2)
      _ = z := by simp
  linarith

/-! ### 4. Bit-flip strategies achieving the unrestricted lower bounds -/

/-- Flip the current fundamental bit at every date in flow while reporting the true bit as mark. -/
def flipAllStrategy (T : ℕ) : AdmissibleStrategy T where
  flow t ω := !(ω.1 t)
  mark t ω := ω.1 t
  flow_adapted t := not_coord1_adapted T t
  mark_adapted t := coord1_adapted T t

/-- Involution flipping `b_t` at every date `t`, preserving `priorMeasure T`. -/
def flipAllInvolution (T : ℕ) : Equiv.Perm (Ω T) where
  toFun ω := (fun t => !(ω.1 t), ω.2)
  invFun ω := (fun t => !(ω.1 t), ω.2)
  left_inv ω := by ext t <;> simp
  right_inv ω := by ext t <;> simp

/-- `flipAllStrategy` preserves the public-flow law identically. -/
theorem flipAll_flowLaw_eq (T : ℕ) :
    flowLaw (flipAllStrategy T) = flowLaw (obeyStrategy T) := by
  have hcomp : flowPath (flipAllStrategy T) = flowPath (obeyStrategy T) ∘ flipAllInvolution T := by
    funext ω t
    rfl
  unfold flowLaw
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      map_perm_priorMeasure]

/-- `flipAllStrategy` earns exactly `2 * T`. -/
theorem flipAll_expectedGain (T : ℕ) :
    expectedGain (flipAllStrategy T) = 2 * (T : ℝ) := by
  unfold expectedGain
  have hterm : ∀ t : Fin T,
      ∫ ω, periodPayoff (flipAllStrategy T) t ω ∂(priorMeasure T) = 2 := by
    intro t
    have hpt : (fun ω : Ω T => periodPayoff (flipAllStrategy T) t ω) = fun _ => (2 : ℝ) := by
      funext ω
      simp only [periodPayoff, flipAllStrategy, sign_not]
      have hsq := sign_sq (ω.1 t)
      linarith
    rw [hpt, integral_const]
    simp
  simp_rw [hterm]
  simp [mul_comm]

/-- For ANY mechanism `mech : Mechanism T C z`, `flipAllStrategy` nets at least `2 * T - z`
    under secret uniform audit (`F_flow` cancels identically). -/
theorem flipAll_unifNetPayoff_ge {T : ℕ} [NeZero T] {C z : ℝ} (mech : Mechanism T C z) :
    2 * (T : ℝ) - z ≤ unifNetPayoff mech (flipAllStrategy T) := by
  unfold unifNetPayoff
  rw [flipAll_expectedGain, flipAll_flowLaw_eq]
  have hm_hi : ∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw (flipAllStrategy T)) ≤ z := by
    calc ∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw (flipAllStrategy T))
        ≤ ∫ _, z ∂(unifJointLaw (flipAllStrategy T)) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite)
            (fun x => (mech.mark_bounds x.1 x.2.1 x.2.2).2)
      _ = z := by simp
  have hm_lo : 0 ≤ ∫ x, mech.F_mark x.1 x.2.1 x.2.2 ∂(unifJointLaw (obeyStrategy T)) :=
    integral_nonneg (fun x => (mech.mark_bounds x.1 x.2.1 x.2.2).1)
  linarith

/-- For ANY mechanism `mech : Mechanism T C z`, `flipAllStrategy` nets at least `2 * (T - 1) + (2 - z)`
    under terminal audit (`F_flow` cancels identically). -/
theorem flipAll_termNetPayoff_ge {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (mech : Mechanism T C z) :
    2 * ((T : ℝ) - 1) + (2 - z) ≤ termNetPayoff hT mech (flipAllStrategy T) := by
  unfold termNetPayoff
  rw [flipAll_expectedGain, flipAll_flowLaw_eq]
  have hm_hi : ∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT (flipAllStrategy T)) ≤ z := by
    calc ∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT (flipAllStrategy T))
        ≤ ∫ _, z ∂(termJointLaw hT (flipAllStrategy T)) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite)
            (fun x => (mech.mark_bounds x.1 (lastIdx hT) x.2).2)
      _ = z := by simp
  have hm_lo : 0 ≤ ∫ x, mech.F_mark x.1 (lastIdx hT) x.2 ∂(termJointLaw hT (obeyStrategy T)) :=
    integral_nonneg (fun x => (mech.mark_bounds x.1 (lastIdx hT) x.2).1)
  linarith

/-- Flip the current fundamental bit strictly before the last date; obey at `t = T - 1`. -/
def flipInteriorStrategy {T : ℕ} (_hT : 2 ≤ T) : AdmissibleStrategy T where
  flow t ω := if t.val + 1 < T then !(ω.1 t) else ω.1 t
  mark t ω := ω.1 t
  flow_adapted t := by
    by_cases h : t.val + 1 < T
    · simpa [h] using not_coord1_adapted T t
    · simpa [h] using coord1_adapted T t
  mark_adapted t := coord1_adapted T t

/-- Involution flipping `b_t` on interior dates `t < T - 1` and fixing `t = T - 1`. -/
def flipInteriorInvolution (T : ℕ) : Equiv.Perm (Ω T) where
  toFun ω := (fun t => if t.val + 1 < T then !(ω.1 t) else ω.1 t, ω.2)
  invFun ω := (fun t => if t.val + 1 < T then !(ω.1 t) else ω.1 t, ω.2)
  left_inv ω := by
    ext t <;> by_cases h : t.val + 1 < T <;> simp [h]
  right_inv ω := by
    ext t <;> by_cases h : t.val + 1 < T <;> simp [h]

/-- `flipInteriorStrategy` preserves the public-flow law identically. -/
theorem flipInterior_flowLaw_eq {T : ℕ} (hT : 2 ≤ T) :
    flowLaw (flipInteriorStrategy hT) = flowLaw (obeyStrategy T) := by
  have hcomp : flowPath (flipInteriorStrategy hT) = flowPath (obeyStrategy T) ∘ flipInteriorInvolution T := by
    funext ω t
    rfl
  unfold flowLaw
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      map_perm_priorMeasure]

/-- `flipInteriorStrategy` preserves the joint terminal `(flow, mark_{T-1})` law identically. -/
theorem flipInterior_termJointLaw_eq {T : ℕ} (hT : 2 ≤ T) :
    termJointLaw hT (flipInteriorStrategy hT) = termJointLaw hT (obeyStrategy T) := by
  have hcomp : termObs hT (flipInteriorStrategy hT) =
      termObs hT (obeyStrategy T) ∘ flipInteriorInvolution T := by
    funext ω
    apply Prod.ext
    · funext t; rfl
    · simp [termObs, flipInteriorStrategy, obeyStrategy, flipInteriorInvolution, lastIdx,
            show ¬(T - 1 + 1 < T) by omega]
  unfold termJointLaw
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      map_perm_priorMeasure]

/-- `flipInteriorStrategy` earns exactly `2 * (T - 1)`. -/
theorem flipInterior_expectedGain {T : ℕ} (hT : 2 ≤ T) :
    expectedGain (flipInteriorStrategy hT) = 2 * ((T : ℝ) - 1) := by
  unfold expectedGain
  have hterm : ∀ t : Fin T,
      ∫ ω, periodPayoff (flipInteriorStrategy hT) t ω ∂(priorMeasure T) =
        if t.val + 1 < T then (2 : ℝ) else 0 := by
    intro t
    by_cases h : t.val + 1 < T
    · simp only [h, ↓reduceIte]
      have hpt : (fun ω : Ω T => periodPayoff (flipInteriorStrategy hT) t ω) = fun _ => (2 : ℝ) := by
        funext ω
        simp only [periodPayoff, flipInteriorStrategy, h, ↓reduceIte, sign_not]
        have hsq := sign_sq (ω.1 t)
        linarith
      rw [hpt, integral_const]
      simp
    · simp [h, periodPayoff, flipInteriorStrategy]
  simp_rw [hterm]
  have hcard : (Finset.univ.filter (fun t : Fin T => t.val + 1 < T)).card = T - 1 := by
    have hbij : (Finset.univ.filter (fun t : Fin T => t.val + 1 < T)).card =
        (Finset.range (T - 1)).card := by
      apply Finset.card_bij (fun t _ => t.val)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_range]
        omega
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro n hn
        simp only [Finset.mem_range] at hn
        refine ⟨⟨n, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    simpa using hbij
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ T)]
  push_cast
  ring

/-- Under terminal audit, `flipInteriorStrategy` cancels BOTH `F_flow` and `F_mark` identically. -/
theorem flipInterior_termNetPayoff_eq {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (mech : Mechanism T C z) :
    termNetPayoff hT mech (flipInteriorStrategy hT) = 2 * ((T : ℝ) - 1) := by
  unfold termNetPayoff
  rw [flipInterior_expectedGain hT, flipInterior_flowLaw_eq hT, flipInterior_termJointLaw_eq hT]
  ring

/-! ### 5. Exact unrestricted uniform audit minimax value -/

/-- The mismatch event detected by a secret audit: `M_S ≠ Q_S`. -/
def mismatchEvent (T : ℕ) : Set (UnifObs T) :=
  {x | x.2.2 ≠ x.1 x.2.1}

/-- Under obedience, the uniform-audit mismatch event has probability `0`. -/
lemma obey_mismatch_prob {T : ℕ} [NeZero T] :
    (unifJointLaw (obeyStrategy T) (mismatchEvent T)).toReal = 0 := by
  unfold unifJointLaw
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
  have hempty : unifObs (obeyStrategy T) ⁻¹' mismatchEvent T = ∅ := by
    ext ⟨ω, s⟩
    simp [unifObs, mismatchEvent, flowPath, obeyStrategy]
  simp [hempty]

/-- Exact mismatch probability identity under secret uniform audit. -/
lemma unif_mismatch_prob_eq {T : ℕ} [NeZero T] (σ : AdmissibleStrategy T) :
    (unifJointLaw σ (mismatchEvent T)).toReal =
      (T : ℝ)⁻¹ * ∑ s : Fin T, (priorMeasure T {ω | σ.mark s ω ≠ σ.flow s ω}).toReal := by
  have hI : ∫ x, (mismatchEvent T).indicator (fun _ => (1 : ℝ)) x ∂(unifJointLaw σ) =
      (unifJointLaw σ (mismatchEvent T)).toReal := by
    rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [← hI, unifJointLaw,
      integral_map (measurable_of_finite _).aemeasurable (Integrable.of_finite).aestronglyMeasurable,
      integral_jointPrior]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have hfun : (fun ω : Ω T => (mismatchEvent T).indicator (fun _ => (1 : ℝ)) (unifObs σ (ω, s))) =
      ({ω : Ω T | σ.mark s ω ≠ σ.flow s ω}).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : σ.mark s ω = σ.flow s ω <;>
      simp [Set.indicator, mismatchEvent, unifObs, flowPath, h]
  rw [hfun, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- General gain–mismatch inequality for ANY admissible strategy `σ`. -/
theorem expectedGain_le_two_T_mismatch {T : ℕ} [NeZero T] (σ : AdmissibleStrategy T) :
    expectedGain σ ≤ 2 * (T : ℝ) * (unifJointLaw σ (mismatchEvent T)).toReal := by
  rw [unif_mismatch_prob_eq]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hcancel : 2 * (T : ℝ) * ((T : ℝ)⁻¹ * ∑ s : Fin T, (priorMeasure T {ω | σ.mark s ω ≠ σ.flow s ω}).toReal) =
      ∑ s : Fin T, 2 * (priorMeasure T {ω | σ.mark s ω ≠ σ.flow s ω}).toReal := by
    rw [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hTne, mul_one, Finset.mul_sum]
  rw [hcancel]
  unfold expectedGain
  apply Finset.sum_le_sum
  intro t _
  calc ∫ ω, periodPayoff σ t ω ∂(priorMeasure T)
      ≤ ∫ ω, (if σ.mark t ω ≠ σ.flow t ω then (2 : ℝ) else 0) ∂(priorMeasure T) :=
        integral_mono (Integrable.of_finite) (Integrable.of_finite) (periodPayoff_le_two_mismatch σ t)
    _ = 2 * (priorMeasure T {ω | σ.mark t ω ≠ σ.flow t ω}).toReal := by
        have hfun : (fun ω : Ω T => if σ.mark t ω ≠ σ.flow t ω then (2 : ℝ) else 0) =
            ({ω : Ω T | σ.mark t ω ≠ σ.flow t ω}).indicator (fun _ => (2 : ℝ)) := by
          ext ω; simp [Set.indicator]
        rw [hfun, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_comm]
        rfl

/-- Explicit uniform mismatch mechanism: `F_flow = 0`, `F_mark(q, s, m) = z · 1_{m ≠ q_s}`. -/
def unifMech (T : ℕ) (C z : ℝ) (hC : 0 ≤ C) (hz : 0 ≤ z) : Mechanism T C z where
  F_flow _ := 0
  F_mark q s m := if m ≠ q s then z else 0
  flow_bounds _ := ⟨le_rfl, hC⟩
  mark_bounds q s m := by
    by_cases h : m ≠ q s <;> simp [h, hz]

/-- Exact evaluation of `unifNetPayoff` under `unifMech`. -/
lemma unifNetPayoff_unifMech {T : ℕ} [NeZero T] {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z)
    (σ : AdmissibleStrategy T) :
    unifNetPayoff (unifMech T C z hC hz) σ =
      expectedGain σ - z * (unifJointLaw σ (mismatchEvent T)).toReal := by
  unfold unifNetPayoff unifMech
  simp only [integral_zero, sub_zero]
  have hfun : (fun x : UnifObs T => if x.2.2 ≠ x.1 x.2.1 then z else 0) =
      (mismatchEvent T).indicator (fun _ => z) := by
    funext x
    by_cases h : x.2.2 = x.1 x.2.1 <;> simp [Set.indicator, mismatchEvent, h]
  have hobey : ∫ x, (if x.2.2 ≠ x.1 x.2.1 then z else 0) ∂(unifJointLaw (obeyStrategy T)) = 0 := by
    rw [hfun, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul]
    change (unifJointLaw (obeyStrategy T) (mismatchEvent T)).toReal * z = 0
    rw [obey_mismatch_prob, zero_mul]
  have hsig : ∫ x, (if x.2.2 ≠ x.1 x.2.1 then z else 0) ∂(unifJointLaw σ) =
      z * (unifJointLaw σ (mismatchEvent T)).toReal := by
    rw [hfun, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  rw [hobey, hsig, sub_zero]

/-- Universal lower bound: EVERY admissible mechanism under uniform audit has
    unrestricted regret at least `max (2 * T - z) 0`. -/
theorem unif_all_lower_bound {T : ℕ} [NeZero T] {C z : ℝ} (mech : Mechanism T C z) :
    max (2 * (T : ℝ) - z) 0 ≤ R_unif_all mech := by
  apply max_le
  · calc 2 * (T : ℝ) - z
        ≤ unifNetPayoff mech (flipAllStrategy T) := flipAll_unifNetPayoff_ge mech
      _ ≤ R_unif_all mech := le_csSup (unifNetPayoff_bddAbove mech) ⟨flipAllStrategy T, rfl⟩
  · calc (0 : ℝ)
        = unifNetPayoff mech (obeyStrategy T) := (obey_unifNetPayoff mech).symm
      _ ≤ R_unif_all mech := le_csSup (unifNetPayoff_bddAbove mech) ⟨obeyStrategy T, rfl⟩

/-- Exact attainment: `unifMech` achieves unrestricted regret `≤ max (2 * T - z) 0`. -/
theorem unifMech_all_upper_bound {T : ℕ} [NeZero T] {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) :
    R_unif_all (unifMech T C z hC hz) ≤ max (2 * (T : ℝ) - z) 0 := by
  have hne : (Set.range (unifNetPayoff (unifMech T C z hC hz))).Nonempty :=
    ⟨unifNetPayoff (unifMech T C z hC hz) (obeyStrategy T), obeyStrategy T, rfl⟩
  apply csSup_le hne
  rintro _ ⟨σ, rfl⟩
  rw [unifNetPayoff_unifMech hC hz σ]
  have h1 := expectedGain_le_two_T_mismatch σ
  have hp0 : 0 ≤ (unifJointLaw σ (mismatchEvent T)).toReal := ENNReal.toReal_nonneg
  have hp1 : (unifJointLaw σ (mismatchEvent T)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (measure_ne_top (unifJointLaw σ) Set.univ)
      (measure_mono (Set.subset_univ (mismatchEvent T)))
  by_cases hpos : 0 ≤ 2 * (T : ℝ) - z
  · calc expectedGain σ - z * (unifJointLaw σ (mismatchEvent T)).toReal
        ≤ (2 * (T : ℝ) - z) * (unifJointLaw σ (mismatchEvent T)).toReal := by linarith
      _ ≤ (2 * (T : ℝ) - z) * 1 := mul_le_mul_of_nonneg_left hp1 hpos
      _ = 2 * (T : ℝ) - z := mul_one _
      _ ≤ max (2 * (T : ℝ) - z) 0 := le_max_left _ _
  · push Not at hpos
    calc expectedGain σ - z * (unifJointLaw σ (mismatchEvent T)).toReal
        ≤ (2 * (T : ℝ) - z) * (unifJointLaw σ (mismatchEvent T)).toReal := by linarith
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpos.le hp0
      _ ≤ max (2 * (T : ℝ) - z) 0 := le_max_right _ _

/-- **Main Theorem 1 (Exact Unrestricted Uniform Audit Value):**
    For all `T ≥ 2`, `C ≥ 0`, `z ≥ 0`, the exact minimax value across ALL admissible
    strategies and ALL admissible split-budget mechanisms is `max (2 * T - z) 0`,
    and it is attained by `unifMech`. -/
theorem exact_unif_value {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) :
    R_unif_star T C z = max (2 * (T : ℝ) - z) 0 ∧
    R_unif_all (unifMech T C z hC hz) = max (2 * (T : ℝ) - z) 0 := by
  have : NeZero T := ⟨by omega⟩
  have hatt : R_unif_all (unifMech T C z hC hz) = max (2 * (T : ℝ) - z) 0 :=
    le_antisymm (unifMech_all_upper_bound hC hz) (unif_all_lower_bound (unifMech T C z hC hz))
  refine ⟨?_, hatt⟩
  apply le_antisymm
  · have hbdd : BddBelow (Set.range (fun mech : Mechanism T C z => R_unif_all mech)) :=
      ⟨max (2 * (T : ℝ) - z) 0, by rintro _ ⟨m, rfl⟩; exact unif_all_lower_bound m⟩
    calc R_unif_star T C z
        ≤ R_unif_all (unifMech T C z hC hz) := csInf_le hbdd ⟨unifMech T C z hC hz, rfl⟩
      _ = max (2 * (T : ℝ) - z) 0 := hatt
  · have hne : (Set.range (fun mech : Mechanism T C z => R_unif_all mech)).Nonempty :=
      ⟨R_unif_all (unifMech T C z hC hz), unifMech T C z hC hz, rfl⟩
    apply le_csInf hne
    rintro _ ⟨m, rfl⟩
    exact unif_all_lower_bound m

/-! ### 6. Exact unrestricted terminal audit minimax value -/

/-- Terminal mismatch event: `M_{T-1} ≠ Q_{T-1}`. -/
def termMismatchEvent {T : ℕ} (hT : 2 ≤ T) : Set (TermObs T) :=
  {x | x.2 ≠ x.1 (lastIdx hT)}

/-- Under obedience, the terminal mismatch event has probability `0`. -/
lemma obey_term_mismatch_prob {T : ℕ} (hT : 2 ≤ T) :
    (termJointLaw hT (obeyStrategy T) (termMismatchEvent hT)).toReal = 0 := by
  unfold termJointLaw
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
  have hempty : termObs hT (obeyStrategy T) ⁻¹' termMismatchEvent hT = ∅ := by
    ext ω
    simp [termObs, termMismatchEvent, flowPath, obeyStrategy]
  simp [hempty]

/-- Exact terminal mismatch probability under `termJointLaw`. -/
lemma term_mismatch_prob_eq {T : ℕ} (hT : 2 ≤ T) (σ : AdmissibleStrategy T) :
    (termJointLaw hT σ (termMismatchEvent hT)).toReal =
      (priorMeasure T {ω | σ.mark (lastIdx hT) ω ≠ σ.flow (lastIdx hT) ω}).toReal := by
  unfold termJointLaw
  rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
  rfl

/-- Explicit terminal mismatch mechanism:
    `F_flow = 0`, `F_mark(q, s, m) = z` iff `s = T - 1` and `m ≠ q_s`. -/
def termMech (T : ℕ) (hT : 2 ≤ T) (C z : ℝ) (hC : 0 ≤ C) (hz : 0 ≤ z) : Mechanism T C z where
  F_flow _ := 0
  F_mark q s m := if s = lastIdx hT ∧ m ≠ q s then z else 0
  flow_bounds _ := ⟨le_rfl, hC⟩
  mark_bounds q s m := by
    by_cases h : s = lastIdx hT ∧ m ≠ q s
    · rcases h with ⟨rfl, hne⟩
      simp [hne, hz]
    · simp [h, hz]

/-- Exact evaluation of `termNetPayoff` under `termMech`. -/
lemma termNetPayoff_termMech {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z)
    (σ : AdmissibleStrategy T) :
    termNetPayoff hT (termMech T hT C z hC hz) σ =
      expectedGain σ - z * (termJointLaw hT σ (termMismatchEvent hT)).toReal := by
  unfold termNetPayoff termMech
  simp only [integral_zero, sub_zero, true_and]
  have hfun : (fun x : TermObs T => if x.2 ≠ x.1 (lastIdx hT) then z else 0) =
      (termMismatchEvent hT).indicator (fun _ => z) := by
    funext x
    by_cases h : x.2 = x.1 (lastIdx hT) <;> simp [Set.indicator, termMismatchEvent, h]
  have hobey : ∫ x, (if x.2 ≠ x.1 (lastIdx hT) then z else 0) ∂(termJointLaw hT (obeyStrategy T)) = 0 := by
    rw [hfun, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul]
    change (termJointLaw hT (obeyStrategy T) (termMismatchEvent hT)).toReal * z = 0
    rw [obey_term_mismatch_prob hT, zero_mul]
  have hsig : ∫ x, (if x.2 ≠ x.1 (lastIdx hT) then z else 0) ∂(termJointLaw hT σ) =
      z * (termJointLaw hT σ (termMismatchEvent hT)).toReal := by
    rw [hfun, integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  rw [hobey, hsig, sub_zero]

/-- Universal split bound on `expectedGain σ`:
    `expectedGain σ ≤ 2 * (T - 1) + 2 * P_σ(M_{T-1} ≠ Q_{T-1})`. -/
theorem expectedGain_le_interior_plus_term_mismatch {T : ℕ} (hT : 2 ≤ T)
    (σ : AdmissibleStrategy T) :
    expectedGain σ ≤
      2 * ((T : ℝ) - 1) + 2 * (termJointLaw hT σ (termMismatchEvent hT)).toReal := by
  rw [term_mismatch_prob_eq hT σ]
  unfold expectedGain
  rw [← Finset.add_sum_erase Finset.univ (fun t : Fin T => ∫ ω, periodPayoff σ t ω ∂(priorMeasure T))
      (Finset.mem_univ (lastIdx hT))]
  have hlast : ∫ ω, periodPayoff σ (lastIdx hT) ω ∂(priorMeasure T) ≤
      2 * (priorMeasure T {ω | σ.mark (lastIdx hT) ω ≠ σ.flow (lastIdx hT) ω}).toReal := by
    calc ∫ ω, periodPayoff σ (lastIdx hT) ω ∂(priorMeasure T)
        ≤ ∫ ω, (if σ.mark (lastIdx hT) ω ≠ σ.flow (lastIdx hT) ω then (2 : ℝ) else 0)
            ∂(priorMeasure T) :=
          integral_mono (Integrable.of_finite) (Integrable.of_finite)
            (periodPayoff_le_two_mismatch σ (lastIdx hT))
      _ = 2 * (priorMeasure T {ω | σ.mark (lastIdx hT) ω ≠ σ.flow (lastIdx hT) ω}).toReal := by
          have hfun : (fun ω : Ω T =>
                if σ.mark (lastIdx hT) ω ≠ σ.flow (lastIdx hT) ω then (2 : ℝ) else 0) =
              ({ω : Ω T | σ.mark (lastIdx hT) ω ≠ σ.flow (lastIdx hT) ω}).indicator
                (fun _ => (2 : ℝ)) := by
            ext ω; simp [Set.indicator]
          rw [hfun, integral_indicator (MeasurableSet.of_discrete), setIntegral_const,
              smul_eq_mul, mul_comm]
          rfl
  have hrest : ∑ t ∈ Finset.univ.erase (lastIdx hT),
      ∫ ω, periodPayoff σ t ω ∂(priorMeasure T) ≤ 2 * ((T : ℝ) - 1) := by
    calc ∑ t ∈ Finset.univ.erase (lastIdx hT), ∫ ω, periodPayoff σ t ω ∂(priorMeasure T)
        ≤ ∑ _t ∈ Finset.univ.erase (lastIdx hT), ∫ _ω : Ω T, (2 : ℝ) ∂(priorMeasure T) :=
          Finset.sum_le_sum (fun t _ =>
            integral_mono (Integrable.of_finite) (Integrable.of_finite) (periodPayoff_le_two σ t))
      _ = ((Finset.univ.erase (lastIdx hT)).card : ℝ) * 2 := by
          simp
      _ = 2 * ((T : ℝ) - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by omega : 1 ≤ T)]
          push_cast
          ring
  linarith

/-- Universal lower bound: EVERY admissible mechanism under terminal audit has
    unrestricted regret at least `2 * (T - 1) + max (2 - z) 0`. -/
theorem term_all_lower_bound {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (mech : Mechanism T C z) :
    2 * ((T : ℝ) - 1) + max (2 - z) 0 ≤ R_term_all hT mech := by
  have h_all : 2 * ((T : ℝ) - 1) + (2 - z) ≤ R_term_all hT mech :=
    le_trans (flipAll_termNetPayoff_ge hT mech)
      (le_csSup (termNetPayoff_bddAbove hT mech) ⟨flipAllStrategy T, rfl⟩)
  have h_int : 2 * ((T : ℝ) - 1) ≤ R_term_all hT mech := by
    calc 2 * ((T : ℝ) - 1)
        = termNetPayoff hT mech (flipInteriorStrategy hT) := (flipInterior_termNetPayoff_eq hT mech).symm
      _ ≤ R_term_all hT mech := le_csSup (termNetPayoff_bddAbove hT mech) ⟨flipInteriorStrategy hT, rfl⟩
  by_cases h : 0 ≤ 2 - z
  · rw [max_eq_left h]; exact h_all
  · push Not at h; rw [max_eq_right h.le, add_zero]; exact h_int

/-- Exact attainment: `termMech` achieves unrestricted terminal regret `≤ 2 * (T - 1) + max (2 - z) 0`. -/
theorem termMech_all_upper_bound {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) :
    R_term_all hT (termMech T hT C z hC hz) ≤ 2 * ((T : ℝ) - 1) + max (2 - z) 0 := by
  have hne : (Set.range (termNetPayoff hT (termMech T hT C z hC hz))).Nonempty :=
    ⟨termNetPayoff hT (termMech T hT C z hC hz) (obeyStrategy T), obeyStrategy T, rfl⟩
  apply csSup_le hne
  rintro _ ⟨σ, rfl⟩
  rw [termNetPayoff_termMech hT hC hz σ]
  have h1 := expectedGain_le_interior_plus_term_mismatch hT σ
  have hp0 : 0 ≤ (termJointLaw hT σ (termMismatchEvent hT)).toReal := ENNReal.toReal_nonneg
  have hp1 : (termJointLaw hT σ (termMismatchEvent hT)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (measure_ne_top (termJointLaw hT σ) Set.univ)
      (measure_mono (Set.subset_univ (termMismatchEvent hT)))
  by_cases hpos : 0 ≤ 2 - z
  · calc expectedGain σ - z * (termJointLaw hT σ (termMismatchEvent hT)).toReal
        ≤ 2 * ((T : ℝ) - 1) + (2 - z) * (termJointLaw hT σ (termMismatchEvent hT)).toReal := by
          linarith
      _ ≤ 2 * ((T : ℝ) - 1) + (2 - z) * 1 := by
          linarith [mul_le_mul_of_nonneg_left hp1 hpos]
      _ = 2 * ((T : ℝ) - 1) + (2 - z) := by ring
      _ ≤ 2 * ((T : ℝ) - 1) + max (2 - z) 0 := by linarith [le_max_left (2 - z) 0]
  · push Not at hpos
    calc expectedGain σ - z * (termJointLaw hT σ (termMismatchEvent hT)).toReal
        ≤ 2 * ((T : ℝ) - 1) + (2 - z) * (termJointLaw hT σ (termMismatchEvent hT)).toReal := by
          linarith
      _ ≤ 2 * ((T : ℝ) - 1) + 0 := by
          linarith [mul_nonpos_of_nonpos_of_nonneg hpos.le hp0]
      _ ≤ 2 * ((T : ℝ) - 1) + max (2 - z) 0 := by linarith [le_max_right (2 - z) 0]

/-- **Main Theorem 2 (Exact Unrestricted Terminal Audit Value):**
    For all `T ≥ 2`, `C ≥ 0`, `z ≥ 0`, the exact minimax value across ALL admissible
    strategies and ALL admissible split-budget mechanisms is `2 * (T - 1) + max (2 - z) 0`,
    and it is attained by `termMech`. -/
theorem exact_term_value {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) :
    R_term_star T hT C z = 2 * ((T : ℝ) - 1) + max (2 - z) 0 ∧
    R_term_all hT (termMech T hT C z hC hz) = 2 * ((T : ℝ) - 1) + max (2 - z) 0 := by
  have hatt : R_term_all hT (termMech T hT C z hC hz) = 2 * ((T : ℝ) - 1) + max (2 - z) 0 :=
    le_antisymm (termMech_all_upper_bound hT hC hz)
      (term_all_lower_bound hT (termMech T hT C z hC hz))
  refine ⟨?_, hatt⟩
  apply le_antisymm
  · have hbdd : BddBelow (Set.range (fun mech : Mechanism T C z => R_term_all hT mech)) :=
      ⟨2 * ((T : ℝ) - 1) + max (2 - z) 0, by rintro _ ⟨m, rfl⟩; exact term_all_lower_bound hT m⟩
    calc R_term_star T hT C z
        ≤ R_term_all hT (termMech T hT C z hC hz) :=
          csInf_le hbdd ⟨termMech T hT C z hC hz, rfl⟩
      _ = 2 * ((T : ℝ) - 1) + max (2 - z) 0 := hatt
  · have hne : (Set.range (fun mech : Mechanism T C z => R_term_all hT mech)).Nonempty :=
      ⟨R_term_all hT (termMech T hT C z hC hz), termMech T hT C z hC hz, rfl⟩
    apply le_csInf hne
    rintro _ ⟨m, rfl⟩
    exact term_all_lower_bound hT m

/-! ### 7. Main Theorem 3: Exact Unrestricted Separation Theorem -/

/-- **Main Theorem 3 (Exact Unrestricted Verification-Timing Gap):**
    For ALL `T ≥ 2`, `C ≥ 0`, `z ≥ 0`:
      `R_term_star T hT C z - R_unif_star T C z = min (max (z - 2) 0) (2 * (T - 1))`.
    Explicitly:
    - zero for `0 ≤ z ≤ 2` (flipping at all `T` dates hits the penalty cap `z` under both audits);
    - strictly positive (`= z - 2`) for `2 < z < 2 * T`;
    - saturated at `2 * (T - 1)` for all `z ≥ 2 * T`. -/
theorem exact_value_separation {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z) :
    R_term_star T hT C z - R_unif_star T C z = min (max (z - 2) 0) (2 * ((T : ℝ) - 1)) := by
  have hu := (exact_unif_value hT hC hz).1
  have ht := (exact_term_value hT hC hz).1
  rw [hu, ht]
  have hTge : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  by_cases h1 : z ≤ 2
  · rw [max_eq_left (by linarith : 0 ≤ 2 * (T : ℝ) - z),
        max_eq_left (by linarith : 0 ≤ 2 - z),
        max_eq_right (by linarith : z - 2 ≤ 0),
        min_eq_left (by linarith : (0 : ℝ) ≤ 2 * ((T : ℝ) - 1))]
    ring
  · push Not at h1
    by_cases h2 : z ≤ 2 * (T : ℝ)
    · rw [max_eq_left (by linarith : 0 ≤ 2 * (T : ℝ) - z),
          max_eq_right (by linarith : 2 - z ≤ 0),
          max_eq_left (by linarith : 0 ≤ z - 2),
          min_eq_left (by linarith : z - 2 ≤ 2 * ((T : ℝ) - 1))]
      ring
    · push Not at h2
      rw [max_eq_right (by linarith : 2 * (T : ℝ) - z ≤ 0),
          max_eq_right (by linarith : 2 - z ≤ 0),
          max_eq_left (by linarith : 0 ≤ z - 2),
          min_eq_right (by linarith : 2 * ((T : ℝ) - 1) ≤ z - 2)]
      ring

/-- Strict separation holds iff `z > 2` (and in particular whenever `2 < z`). -/
theorem exact_value_separation_pos {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (hC : 0 ≤ C) (hz : 2 < z) :
    0 < R_term_star T hT C z - R_unif_star T C z := by
  rw [exact_value_separation hT hC (by linarith)]
  have hTge : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  exact lt_min (by linarith [le_max_left (z - 2) 0]) (by linarith)

/-- Exact saturation at `2 * (T - 1)` for all `z ≥ 2 * T`. -/
theorem exact_value_separation_sat {T : ℕ} (hT : 2 ≤ T) {C z : ℝ} (hC : 0 ≤ C)
    (hz : 2 * (T : ℝ) ≤ z) :
    R_term_star T hT C z - R_unif_star T C z = 2 * ((T : ℝ) - 1) := by
  have hTge : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  rw [exact_value_separation hT hC (by linarith)]
  rw [max_eq_left (by linarith : 0 ≤ z - 2),
      min_eq_right (by linarith : 2 * ((T : ℝ) - 1) ≤ z - 2)]

/-! ### 8. Concrete semantic witnesses -/

/-- Witness 1: `T = 2, C = 1, z = 1` (low penalty regime `z ≤ 2`: gap is exactly `0`). -/
theorem witness_T2_z1 :
    R_unif_star 2 1 1 = 3 ∧
    R_term_star 2 (by omega) 1 1 = 3 ∧
    R_term_star 2 (by omega) 1 1 - R_unif_star 2 1 1 = 0 := by
  have hu := (exact_unif_value (T := 2) (by omega) (C := 1) (z := 1) (by norm_num) (by norm_num)).1
  have ht := (exact_term_value (T := 2) (by omega) (C := 1) (z := 1) (by norm_num) (by norm_num)).1
  norm_num at hu ht
  refine ⟨hu, ht, ?_⟩; linarith

/-- Witness 2: `T = 2, C = 1, z = 3` (interior regime `2 < z < 2*T`: gap is `z - 2 = 1`). -/
theorem witness_T2_z3 :
    R_unif_star 2 1 3 = 1 ∧
    R_term_star 2 (by omega) 1 3 = 2 ∧
    R_term_star 2 (by omega) 1 3 - R_unif_star 2 1 3 = 1 := by
  have hu := (exact_unif_value (T := 2) (by omega) (C := 1) (z := 3) (by norm_num) (by norm_num)).1
  have ht := (exact_term_value (T := 2) (by omega) (C := 1) (z := 3) (by norm_num) (by norm_num)).1
  norm_num at hu ht
  refine ⟨hu, ht, ?_⟩; linarith

/-- Witness 3: `T = 2, C = 1, z = 4` (saturation boundary `z = 2*T`: gap is `2*(T-1) = 2`). -/
theorem witness_T2_z4 :
    R_unif_star 2 1 4 = 0 ∧
    R_term_star 2 (by omega) 1 4 = 2 ∧
    R_term_star 2 (by omega) 1 4 - R_unif_star 2 1 4 = 2 := by
  have hu := (exact_unif_value (T := 2) (by omega) (C := 1) (z := 4) (by norm_num) (by norm_num)).1
  have ht := (exact_term_value (T := 2) (by omega) (C := 1) (z := 4) (by norm_num) (by norm_num)).1
  norm_num at hu ht
  refine ⟨hu, ht, ?_⟩; linarith

/-- Witness 4: `T = 4, C = 1/2, z = 5` (interior regime `2 < 5 < 8`: `R_unif^* = 3`, `R_term^* = 6`, gap = `3`). -/
theorem witness_T4_z5 :
    R_unif_star 4 (1 / 2) 5 = 3 ∧
    R_term_star 4 (by omega) (1 / 2) 5 = 6 ∧
    R_term_star 4 (by omega) (1 / 2) 5 - R_unif_star 4 (1 / 2) 5 = 3 := by
  have hu := (exact_unif_value (T := 4) (by omega) (C := 1 / 2) (z := 5) (by norm_num) (by norm_num)).1
  have ht := (exact_term_value (T := 4) (by omega) (C := 1 / 2) (z := 5) (by norm_num) (by norm_num)).1
  norm_num at hu ht
  refine ⟨hu, ht, ?_⟩; linarith

end FiniteTimingValue
