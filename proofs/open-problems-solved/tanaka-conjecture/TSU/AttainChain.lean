import TSU.AttainGolden

/-! # Section 8 (v): the information in finitely many observations with independent noise -/

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Matrix
open scoped ENNReal Topology

namespace TSU

/-- `k` successive vectors -/
def Dat (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Dat n k × Vec n

instance instMeasurableSpaceDat (n : ℕ) : ∀ k, MeasurableSpace (Dat n k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceDat n k) _

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Θ : Type*} [MeasurableSpace Θ]

/-- the first `k` terms of a sequence of random vectors -/
def datum (ξ : ℕ → Ω → Vec n) : ∀ k, Ω → Dat n k
  | 0 => fun _ => ()
  | k + 1 => fun ω => (datum ξ k ω, ξ k ω)

theorem measurable_datum {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → Vec n} :
    ∀ {k : ℕ}, (∀ j < k, Measurable (ξ j)) → Measurable (datum ξ k)
  | 0, _ => measurable_const
  | k + 1, h => (measurable_datum fun j hj => h j (hj.trans (Nat.lt_succ_self k))).prodMk
      (h k (Nat.lt_succ_self k))

/-- observations from the signal and the noises -/
def conv (a : ℕ → Θ → Vec n) : ∀ k, Θ × Dat n k → Dat n k
  | 0 => fun _ => ()
  | k + 1 => fun p => (conv a k (p.1, p.2.1), a k p.1 + p.2.2)

theorem measurable_conv {a : ℕ → Θ → Vec n} (ha : ∀ k, Measurable (a k)) :
    ∀ k, Measurable (conv a k)
  | 0 => measurable_const
  | k + 1 => by
    have h1 : Measurable fun p : Θ × (Dat n k × Vec n) => (p.1, p.2.1) := by fun_prop
    have h2 : Measurable fun p : Θ × (Dat n k × Vec n) => a k p.1 + p.2.2 :=
      ((ha k).comp measurable_fst).add (measurable_snd.comp measurable_snd)
    exact ((measurable_conv ha k).comp h1).prodMk h2

theorem conv_datum (a : ℕ → Θ → Vec n) (U : Ω → Θ) (N : ℕ → Ω → Vec n) (ω : Ω) :
    ∀ k, conv a k (U ω, datum N k ω) = datum (fun j ω => a j (U ω) + N j ω) k ω
  | 0 => rfl
  | k + 1 => by
    change (conv a k (U ω, datum N k ω), _) = (_, _)
    rw [conv_datum a U N ω k]
    rfl

/-- the reference law of the observations -/
noncomputable def refLaw (h : ℕ → ℝ) (b : ∀ k, Dat n k → Vec n) : ∀ k, Measure (Dat n k)
  | 0 => Measure.dirac (() : Unit)
  | k + 1 => ((refLaw h b k).prod (gam n (h k))).map fun q => (q.1, b k q.1 + q.2)

theorem refLaw_prob {h : ℕ → ℝ} {b : ∀ k, Dat n k → Vec n} (hb : ∀ k, Measurable (b k)) :
    ∀ k, IsProbabilityMeasure (refLaw h b k)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac (() : Unit)))
  | k + 1 => by
    have := refLaw_prob (h := h) hb k
    have hbk := hb k
    exact isProb_map (by fun_prop : Measurable fun q : Dat n k × Vec n =>
      (q.1, b k q.1 + q.2)).aemeasurable

/-- cost of one observation -/
def StepCost (P : Measure Ω) (U : Ω → Θ) {k : ℕ} (D : Ω → Dat n k) (h : ℝ) (a : Θ → Vec n)
    (b : Dat n k → Vec n) (c : ℝ) : Prop :=
  ((∀ θ, a θ = 0) ∧ ∀ d, b d = 0) ∨
    (0 < h ∧ Integrable (fun ω => ‖a (U ω) - b (D ω)‖ ^ 2) P ∧
      (∫ ω, ‖a (U ω) - b (D ω)‖ ^ 2 ∂P) / (2 * h) ≤ c)

theorem klDiv_chain {U : Ω → Θ} (hU : Measurable U) {N : ℕ → Ω → Vec n}
    (hN : ∀ k, Measurable (N k)) {h : ℕ → ℝ} (law : ∀ k, P.map (N k) = gam n (h k))
    (ind : ∀ k, IndepFun (fun ω => (U ω, datum N k ω)) (N k) P)
    {a : ℕ → Θ → Vec n} (ha : ∀ k, Measurable (a k)) {b : ∀ k, Dat n k → Vec n}
    (hb : ∀ k, Measurable (b k)) {c : ℕ → ℝ} {m : ℕ}
    (hc : ∀ k < m, StepCost P U (datum (fun j ω => a j (U ω) + N j ω) k) (h k) (a k) (b k) (c k)) :
    klDiv (P.map fun ω => (U ω, datum (fun j ω => a j (U ω) + N j ω) m ω))
      ((P.map U).prod (refLaw h b m)) ≤ ∑ k ∈ Finset.range m, ENNReal.ofReal (c k) := by
  have pU : IsProbabilityMeasure (P.map U) := isProb_map hU.aemeasurable
  set ξ : ℕ → Ω → Vec n := fun j ω => a j (U ω) + N j ω with hξ
  have mξ : ∀ j, Measurable (ξ j) := fun j => ((ha j).comp hU).add (hN j)
  induction m with
  | zero =>
    have e : (P.map U).prod (refLaw h b 0) = P.map fun ω => (U ω, datum ξ 0 ω) := by
      change (P.map U).prod (Measure.dirac (() : Unit)) = _
      rw [Measure.prod_dirac, Measure.map_map (by fun_prop) hU]; rfl
    have : IsProbabilityMeasure (P.map fun ω => (U ω, datum ξ 0 ω)) :=
      isProb_map (hU.prodMk (measurable_datum fun j _ => mξ j)).aemeasurable
    rw [e, klDiv_self]; exact zero_le
  | succ k ih =>
    have ih := ih fun j hj => hc j (hj.trans (Nat.lt_succ_self k))
    have pQ := refLaw_prob (h := h) hb k
    have mD : Measurable (datum ξ k) := measurable_datum fun j _ => mξ j
    have mUD : Measurable fun ω => (U ω, datum ξ k ω) := hU.prodMk mD
    set J := P.map fun ω => (U ω, datum ξ k ω) with hJ
    have pJ : IsProbabilityMeasure J := isProb_map mUD.aemeasurable
    have ha' : Measurable fun p : Θ × Dat n k => a k p.1 := (ha k).comp measurable_fst
    have hb' : Measurable fun p : Θ × Dat n k => b k p.2 := (hb k).comp measurable_snd
    have hbk := hb k
    have i1 : IndepFun (fun ω => (U ω, datum ξ k ω)) (N k) P := by
      have := (ind k).comp (φ := fun p : Θ × Dat n k => (p.1, conv a k p)) (ψ := id)
        (measurable_fst.prodMk (measurable_conv ha k)) measurable_id
      refine this.congr (Eventually.of_forall fun ω => ?_) .rfl
      simp only [Function.comp, conv_datum]; rfl
    have l1 : P.map (fun ω => ((U ω, datum ξ k ω), N k ω)) = J.prod (gam n (h k)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map mUD.aemeasurable (hN k).aemeasurable).1 i1, law k]
    have mA : Measurable (MeasurableEquiv.prodAssoc : (Θ × Dat n k) × Vec n ≃ᵐ Θ × (Dat n k × Vec n)) :=
      MeasurableEquiv.measurable _
    have ma1 : Measurable fun q : (Θ × Dat n k) × Vec n => (q.1, a k q.1.1 + q.2) := by fun_prop
    have mb1 : Measurable fun q : (Θ × Dat n k) × Vec n => (q.1, b k q.1.2 + q.2) := by fun_prop
    have e1 : (P.map fun ω => (U ω, datum ξ (k + 1) ω))
        = ((J.prod (gam n (h k))).map fun q => (q.1, a k q.1.1 + q.2)).map
          MeasurableEquiv.prodAssoc := by
      rw [← l1, Measure.map_map ma1 (mUD.prodMk (hN k)), Measure.map_map mA (ma1.comp
        (mUD.prodMk (hN k)))]
      rfl
    have e2 : (P.map U).prod (refLaw h b (k + 1))
        = ((((P.map U).prod (refLaw h b k)).prod (gam n (h k))).map
          fun q => (q.1, b k q.1.2 + q.2)).map MeasurableEquiv.prodAssoc := by
      have mφ : Measurable fun q : Dat n k × Vec n => (q.1, b k q.1 + q.2) := by fun_prop
      have h1 := Measure.map_prod_map (P.map U) ((refLaw h b k).prod (gam n (h k)))
        measurable_id mφ
      rw [Measure.map_id, ← Measure.prodAssoc_prod,
        Measure.map_map (measurable_id.prodMap mφ) mA] at h1
      rw [Measure.map_map mA mb1]
      exact h1
    have p1 : IsProbabilityMeasure ((J.prod (gam n (h k))).map fun q => (q.1, a k q.1.1 + q.2)) :=
      isProb_map ma1.aemeasurable
    have p2 : IsProbabilityMeasure ((((P.map U).prod (refLaw h b k)).prod (gam n (h k))).map
          fun q => (q.1, b k q.1.2 + q.2)) := isProb_map mb1.aemeasurable
    rw [e1, e2, Finset.sum_range_succ]
    refine (klDiv_map_le _ _ mA).trans ?_
    rcases hc k (Nat.lt_succ_self k) with ⟨ha0, hb0⟩ | ⟨hh, hi, hle⟩
    · have ea : (fun q : (Θ × Dat n k) × Vec n => (q.1, a k q.1.1 + q.2))
          = fun q => (q.1, (fun _ => (0 : Vec n)) q.1 + q.2) := by funext q; rw [ha0]
      have eb : (fun q : (Θ × Dat n k) × Vec n => (q.1, b k q.1.2 + q.2))
          = fun q => (q.1, (fun _ => (0 : Vec n)) q.1 + q.2) := by funext q; rw [hb0]
      rw [ea, eb, klDiv_step_same J _ measurable_const]
      exact ih.trans le_self_add
    · have mn : Measurable fun p : Θ × Dat n k => ‖a k p.1 - b k p.2‖ ^ 2 := by fun_prop
      have hi' : Integrable (fun p : Θ × Dat n k => ‖a k p.1 - b k p.2‖ ^ 2) J :=
        (integrable_map_measure mn.aestronglyMeasurable mUD.aemeasurable).2 hi
      refine (klDiv_step hh J _ ha' hb' hi').trans (add_le_add ih (ENNReal.ofReal_le_ofReal ?_))
      rw [hJ, integral_map mUD.aemeasurable mn.aestronglyMeasurable]
      exact hle

/-- (v), with the product of the marginal laws -/
theorem klDiv_chain' {U : Ω → Θ} (hU : Measurable U) {N : ℕ → Ω → Vec n}
    (hN : ∀ k, Measurable (N k)) {h : ℕ → ℝ} (law : ∀ k, P.map (N k) = gam n (h k))
    (ind : ∀ k, IndepFun (fun ω => (U ω, datum N k ω)) (N k) P)
    {a : ℕ → Θ → Vec n} (ha : ∀ k, Measurable (a k)) {b : ∀ k, Dat n k → Vec n}
    (hb : ∀ k, Measurable (b k)) {c : ℕ → ℝ} {m : ℕ}
    (hc : ∀ k < m, StepCost P U (datum (fun j ω => a j (U ω) + N j ω) k) (h k) (a k) (b k) (c k)) :
    klDiv (P.map fun ω => (U ω, datum (fun j ω => a j (U ω) + N j ω) m ω))
      ((P.map U).prod (P.map (datum (fun j ω => a j (U ω) + N j ω) m)))
      ≤ ∑ k ∈ Finset.range m, ENNReal.ofReal (c k) := by
  have pU : IsProbabilityMeasure (P.map U) := isProb_map hU.aemeasurable
  have pQ := refLaw_prob (h := h) hb m
  have mD : Measurable (datum (fun j ω => a j (U ω) + N j ω) m) :=
    measurable_datum fun j _ => ((ha j).comp hU).add (hN j)
  have pJ : IsProbabilityMeasure
      (P.map fun ω => (U ω, datum (fun j ω => a j (U ω) + N j ω) m ω)) :=
    isProb_map (hU.prodMk mD).aemeasurable
  have := klDiv_golden (μ := P.map fun ω => (U ω, datum (fun j ω => a j (U ω) + N j ω) m ω))
    (P.map U) (refLaw h b m)
  rw [Measure.map_map measurable_snd (hU.prodMk mD)] at this
  exact this.trans (klDiv_chain hU hN law ind ha hb hc)

end TSU
