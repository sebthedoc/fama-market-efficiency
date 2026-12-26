import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

/-!
# End-to-End Lean 4.36 Proof of Reader 5's Hub Theorem (`STATEMENT_CHECK.md` §6)

**Theorem (`hub_no_limit_indifference`).**
For every finite network `G : Network n` (`n ≥ 1`) with a hub agent `k : Fin n` observing everybody
(`G.nbrs k = Finset.univ`), every Borel-measurable pure strategy profile `q : Strat G`, every
non-atomic signal law `ν₀ : Measure ℝ` with `∫⁻ x, ENNReal.ofReal (exp x) ∂ν₀ = 1` (inducing the
game law `P = (1/2) δ_false ⊗ ν₀^n + (1/2) δ_true ⊗ (ν₀^n).withDensity (exp ∘ ∑)`), and every
event `E` determined by the full action history `H`:

> If on `E` almost surely every agent `j : Fin n` has `P[S = true | F_∞^j] = 1/2`, then `P E = 0`.

NO equilibrium assumption is needed (combining with MST 2015 Theorems 5.1, 5.2, and E.3 yields
`P[B_∞^i = {0, 1}] = 0` for every equilibrium of any finite strongly connected network with a hub).
General no-hub networks (e.g., directed 3-cycle, `C_4`) and countably infinite graphs remain open.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace MSTHubTheorem

/-- A finite directed graph on `Fin n` with self-loops (`i ∈ nbrs i`). -/
structure Network (n : ℕ) where
  nbrs : Fin n → Finset (Fin n)
  self_loop : ∀ i : Fin n, i ∈ nbrs i

/-- Agent `j`'s neighbor history up to time `t` (automatically `Fintype` and `DiscreteMeasurableSpace`). -/
abbrev NbrHist {n : ℕ} (G : Network n) (j : Fin n) (t : ℕ) :=
  Fin t → {m : Fin n // m ∈ G.nbrs j} → Bool

/-- A pure strategy profile on `G : Network n` (MST 2015 §4.3). -/
def Strat {n : ℕ} (G : Network n) : Type :=
  ∀ (i : Fin n) (t : ℕ), ℝ → NbrHist G i t → Bool

/-- Strong-recursion action of agent `i` at time `t` under private LLRs `L`. -/
def action {n : ℕ} (G : Network n) (q : Strat G) (L : Fin n → ℝ) : ℕ → Fin n → Bool
  | t, i => q i t (L i) (fun s m => action G q L s.val m.val)
termination_by t _ => t
decreasing_by exact s.isLt

/-- Decoupled action where agent `j`'s actions are replaced by a deterministic sequence `hj`. -/
def actionFix {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (hj : ℕ → Bool)
    (L : Fin n → ℝ) : ℕ → Fin n → Bool
  | t, i =>
    if i = j then hj t
    else q i t (L i) (fun s m => actionFix G q j hj L s.val m.val)
termination_by t _ => t
decreasing_by exact s.isLt

/-- `actionFix` does not depend on `L j`. -/
lemma actionFix_indep {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (hj : ℕ → Bool)
    (L₁ L₂ : Fin n → ℝ) (hother : ∀ i : Fin n, i ≠ j → L₁ i = L₂ i) :
    ∀ t i, actionFix G q j hj L₁ t i = actionFix G q j hj L₂ t i := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    rw [actionFix, actionFix]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      rw [hother i hij]
      congr 1
      funext s m
      exact ih s.val s.isLt m.val

/-- Full history of all agents' actions across all times. -/
def fullHist {n : ℕ} (G : Network n) (q : Strat G) (L : Fin n → ℝ) : ℕ → Fin n → Bool :=
  action G q L

/-- Measurability of `action` from Borel-measurability of each `q i t · h`. -/
lemma action_measurable {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h)) :
    ∀ t i, Measurable (fun L : Fin n → ℝ => action G q L t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    have hprev : Measurable (fun L : Fin n → ℝ =>
        (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs i}) => action G q L s.val m.val)) :=
      Measurable.of_eval (fun s => Measurable.of_eval (fun m => ih s.val s.isLt m.val))
    have hfn : (fun L : Fin n → ℝ => action G q L t i) =
        fun L => q i t (L i) (fun s m => action G q L s.val m.val) := by
      funext L; rw [action]
    rw [hfn]
    have hpair : Measurable (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) := by
      intro s hs
      have : (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) ⁻¹' s =
          ⋃ h : NbrHist G i t, ((fun x : ℝ => q i t x h) ⁻¹' s) ×ˢ {h} := by
        ext ⟨x, h'⟩; simp
      rw [this]
      exact MeasurableSet.iUnion (fun h => (hq i t h hs).prod (measurableSet_singleton h))
    exact hpair.comp ((measurable_pi_apply i).prodMk hprev)

/-- Measurability of `actionFix` from Borel-measurability of each `q i t · h`. -/
lemma actionFix_measurable {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
    (j : Fin n) (hj : ℕ → Bool) :
    ∀ t i, Measurable (fun L : Fin n → ℝ => actionFix G q j hj L t i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i
    have hfn : (fun L : Fin n → ℝ => actionFix G q j hj L t i) =
        if i = j then (fun _ => hj t)
        else (fun L => q i t (L i) (fun s m => actionFix G q j hj L s.val m.val)) := by
      funext L; rw [actionFix]; split_ifs <;> rfl
    rw [hfn]
    split_ifs with hij
    · exact measurable_const
    · have hprev : Measurable (fun L : Fin n → ℝ =>
          (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs i}) => actionFix G q j hj L s.val m.val)) :=
        Measurable.of_eval (fun s => Measurable.of_eval (fun m => ih s.val s.isLt m.val))
      have hpair : Measurable (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) := by
        intro s hs
        have : (fun p : ℝ × NbrHist G i t => q i t p.1 p.2) ⁻¹' s =
            ⋃ h : NbrHist G i t, ((fun x : ℝ => q i t x h) ⁻¹' s) ×ˢ {h} := by
          ext ⟨x, h'⟩; simp
        rw [this]
        exact MeasurableSet.iUnion (fun h => (hq i t h hs).prod (measurableSet_singleton h))
      exact hpair.comp ((measurable_pi_apply i).prodMk hprev)

/-- Game outcome space: state `S : Bool` and vector of private LLRs `L : Fin n → ℝ`. -/
abbrev Ω (n : ℕ) := Bool × (Fin n → ℝ)

/-- State indicator `1_{S = true} : Ω n → ℝ`. -/
def indS {n : ℕ} (ω : Ω n) : ℝ := if ω.1 then 1 else 0

/-- Signal distribution under `S = false`: i.i.d. `ν₀`. -/
def sigLaw0 {n : ℕ} (ν₀ : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ν₀)

/-- Signal distribution under `S = true`: `(ν₀^n).withDensity (exp ∘ ∑)`. -/
def sigLaw1 {n : ℕ} (ν₀ : Measure ℝ) : Measure (Fin n → ℝ) :=
  (sigLaw0 ν₀).withDensity (fun x => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)))

/-- Full game probability law with uniform prior `P[S = true] = P[S = false] = 1/2`. -/
def gameLaw {n : ℕ} (ν₀ : Measure ℝ) : Measure (Ω n) :=
  (1 / 2 : ENNReal) • (Measure.dirac false).prod (sigLaw0 ν₀) +
  (1 / 2 : ENNReal) • (Measure.dirac true).prod (sigLaw1 ν₀)

/-- Observe agent `j`'s neighbor history up to time `t`. -/
def obsNbr {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (t : ℕ) (ω : Ω n) : NbrHist G j t :=
  fun s m => action G q ω.2 s.val m.val

/-- Extract agent `j`'s own action sequence from a neighbor history `h : NbrHist G j t`. -/
def selfSeq {n : ℕ} (G : Network n) (j : Fin n) (t : ℕ) (h : NbrHist G j t) (s : ℕ) : Bool :=
  if hs : s < t then h ⟨s, hs⟩ ⟨j, G.self_loop j⟩ else false

/-- Restrict a finite neighbor history `h : NbrHist G j t` to time `s < t`. -/
def prefixNbr {n : ℕ} (G : Network n) (j : Fin n) {t : ℕ} (h : NbrHist G j t) (s : Fin t) :
    NbrHist G j s.val :=
  fun r m => h ⟨r.val, lt_trans r.isLt s.isLt⟩ m

/-- **Exact pointwise factorization of a finite-time neighbor history event.** -/
lemma obsNbr_eq_iff_factor {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (t : ℕ)
    (L : Fin n → ℝ) (h : NbrHist G j t) :
    (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}) => action G q L s.val m.val) = h ↔
      (∀ s : Fin t, q j s.val (L j) (prefixNbr G j h s) = h s ⟨j, G.self_loop j⟩) ∧
      (∀ (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}),
        actionFix G q j (selfSeq G j t h) L s.val m.val = h s m) := by
  constructor
  · intro heq
    have hact_eq : ∀ (r : ℕ) (hr : r < t) (m : {u : Fin n // u ∈ G.nbrs j}),
        action G q L r m.val = h ⟨r, hr⟩ m := fun r hr m =>
      congr_fun (congr_fun heq ⟨r, hr⟩) m
    have hfix_eq : ∀ (r : ℕ) (hr : r < t) (m : Fin n),
        actionFix G q j (selfSeq G j t h) L r m = action G q L r m := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr m
        rw [actionFix, action]
        by_cases hmj : m = j
        · subst hmj
          simp only [ite_true, selfSeq, hr, dite_true]
          rw [← hact_eq r hr ⟨m, G.self_loop m⟩, action]
        · simp only [hmj, ite_false]
          congr 1
          funext s u
          exact ih s.val s.isLt (lt_trans s.isLt hr) u.val
    constructor
    · intro s
      have := hact_eq s.val s.isLt ⟨j, G.self_loop j⟩
      rw [action] at this
      have hpref : (fun (r : Fin s.val) (u : {u : Fin n // u ∈ G.nbrs j}) => action G q L r.val u.val) =
          prefixNbr G j h s := by
        funext r u
        exact hact_eq r.val (lt_trans r.isLt s.isLt) u
      rwa [hpref] at this
    · intro s m
      rw [hfix_eq s.val s.isLt m.val, hact_eq s.val s.isLt m]
  · rintro ⟨hself, hfix⟩
    have hagree : ∀ (r : ℕ) (hr : r < t) (m : Fin n),
        action G q L r m = actionFix G q j (selfSeq G j t h) L r m := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr m
        rw [action, actionFix]
        by_cases hmj : m = j
        · subst hmj
          simp only [ite_true, selfSeq, hr, dite_true]
          have hpref : (fun (s : Fin r) (u : {u : Fin n // u ∈ G.nbrs m}) => action G q L s.val u.val) =
              prefixNbr G m h ⟨r, hr⟩ := by
            funext s u
            rw [ih s.val s.isLt (lt_trans s.isLt hr) u.val]
            exact hfix ⟨s.val, lt_trans s.isLt hr⟩ u
          rw [hpref]
          exact hself ⟨r, hr⟩
        · simp only [hmj, ite_false]
          congr 1
          funext s u
          exact ih s.val s.isLt (lt_trans s.isLt hr) u.val
    funext s m
    rw [hagree s.val s.isLt m.val, hfix s m]

/-- Finite-time `σ`-algebra `F_t^j = σ(L_j, A_{[0,t)}^{N(j)})`. -/
@[instance_reducible]
def F_t {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) (t : ℕ) : MeasurableSpace (Ω n) :=
  MeasurableSpace.comap (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) inferInstance

/-- Limit `σ`-algebra `F_∞^j = ⨆ t, F_t^j`. -/
@[instance_reducible]
def F_inf {n : ℕ} (G : Network n) (q : Strat G) (j : Fin n) : MeasurableSpace (Ω n) :=
  ⨆ t : ℕ, F_t G q j t

/-- Full-history `σ`-algebra `H_∞ = σ(fullHist)`. -/
@[instance_reducible]
def H_meas {n : ℕ} (G : Network n) (q : Strat G) : MeasurableSpace (Ω n) :=
  MeasurableSpace.comap (fun ω : Ω n => fullHist G q ω.2) inferInstance

/-- `F_t` as a genuine `MeasureTheory.Filtration`. -/
def F_filt {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h)) (j : Fin n) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω n)) where
  seq := F_t G q j
  mono' t₁ t₂ hle := by
    intro s hs
    rcases hs with ⟨u, hu, rfl⟩
    let proj : (ℝ × NbrHist G j t₂) → (ℝ × NbrHist G j t₁) :=
      fun p => (p.1, fun s m => p.2 ⟨s.val, lt_of_lt_of_le s.isLt hle⟩ m)
    have hpm : Measurable proj := by
      refine measurable_fst.prodMk ?_
      exact Measurable.of_eval (fun s => Measurable.of_eval (fun m =>
        (measurable_pi_apply m).comp
          ((measurable_pi_apply (⟨s.val, lt_of_lt_of_le s.isLt hle⟩ : Fin t₂)).comp measurable_snd)))
    exact Exists.intro (proj ⁻¹' u) (And.intro (hpm hu) (by ext ω; rfl))
  le' t := by
    intro s hs
    rcases hs with ⟨u, hu, rfl⟩
    have hm : Measurable (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk
        (Measurable.of_eval fun r => Measurable.of_eval fun m =>
          (action_measurable G q hq r.val m.val).comp measurable_snd)
    exact hm hu

/-- `H_meas G q ≤ F_inf G q k` when `k` is a hub (`G.nbrs k = Finset.univ`). -/
lemma H_meas_le_F_inf_hub {n : ℕ} (G : Network n) (q : Strat G) (k : Fin n)
    (hhub : G.nbrs k = Finset.univ) :
    H_meas G q ≤ F_inf G q k := by
  intro s hs
  rcases hs with ⟨u, hu, rfl⟩
  have hcoord : ∀ t m, Measurable[F_inf G q k] (fun ω : Ω n => fullHist G q ω.2 t m) := by
    intro t m v hv
    have hmem : m ∈ G.nbrs k := by rw [hhub]; exact Finset.mem_univ m
    have hle : F_t G q k (t + 1) ≤ F_inf G q k := le_iSup (F_t G q k) (t + 1)
    let f : ℝ × NbrHist G k (t + 1) → Bool := fun p => p.2 ⟨t, Nat.lt_succ_self t⟩ ⟨m, hmem⟩
    have hm_proj : Measurable f := by
      have hp1 : Measurable (fun p : ℝ × NbrHist G k (t + 1) => p.2 ⟨t, Nat.lt_succ_self t⟩) :=
        (measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp measurable_snd
      exact (measurable_pi_apply (⟨m, hmem⟩ : {u : Fin n // u ∈ G.nbrs k})).comp hp1
    have hmem_Ft : MeasurableSet[F_t G q k (t + 1)]
        ((fun ω : Ω n => (ω.2 k, obsNbr G q k (t + 1) ω)) ⁻¹' (f ⁻¹' v)) :=
      Exists.intro (f ⁻¹' v) (And.intro (hm_proj hv) rfl)
    exact hle _ hmem_Ft
  let : MeasurableSpace (Ω n) := F_inf G q k
  have hm : Measurable (fun ω : Ω n => fullHist G q ω.2) :=
    Measurable.of_eval (fun t => Measurable.of_eval (fun m => hcoord t m))
  exact hm hu

/-- Product lintegral of `exp (∑ i, x i)` equals `∏ i, ∫⁻ exp x ∂ν₀`. -/
lemma lintegral_pi_exp_sum {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 (n := n) ν₀) =
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀) ^ n := by
  induction n with
  | zero =>
    unfold sigLaw0
    simp
  | succ m ih =>
    unfold sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hm_f : Measurable (fun x : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i, x i))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
    rw [← hmp.symm.lintegral_comp hm_f]
    have hsplit : (fun p : ℝ × (Fin m → ℝ) => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm p i))) =
        fun p => ENNReal.ofReal (Real.exp p.1) * ENNReal.ofReal (Real.exp (∑ i : Fin m, p.2 i)) := by
      funext ⟨x0, y⟩
      rw [Fin.sum_univ_succ]
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
      rw [Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      simp only [cast_eq]
    rw [hsplit]
    have hm1 : Measurable (fun x0 : ℝ => ENNReal.ofReal (Real.exp x0)) :=
      ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
    have hm2 : Measurable (fun y : Fin m → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
    change (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂ν₀) *
      (∫⁻ y, ENNReal.ofReal (Real.exp (∑ i : Fin m, y i)) ∂sigLaw0 (n := m) ν₀) = _
    rw [ih, pow_succ']

/-- `sigLaw1 ν₀` is a probability measure whenever `∫⁻ exp ∂ν₀ = 1`. -/
lemma isProb_sigLaw1 {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) :
    IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := by
  constructor
  unfold sigLaw1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_pi_exp_sum, hexp1, one_pow]

/-- `gameLaw ν₀` is a probability measure. -/
lemma isProb_gameLaw {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) :
    IsProbabilityMeasure (gameLaw (n := n) ν₀) := by
  have : IsProbabilityMeasure (sigLaw0 (n := n) ν₀) := by unfold sigLaw0; infer_instance
  have : IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := isProb_sigLaw1 (n := n) ν₀ hexp1
  constructor
  unfold gameLaw
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [show (Set.univ : Set (Ω n)) = Set.univ ×ˢ Set.univ by ext; simp]
  rw [Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Non-atomic product sum-zero vanishing for `n ≥ 1`. -/
theorem pi_sum_zero_null {n : ℕ} (hn : 0 < n) (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hno : ∀ x : ℝ, ν₀ {x} = 0) :
    sigLaw0 (n := n) ν₀ {x : Fin n → ℝ | ∑ i : Fin n, x i = 0} = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    unfold sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    set S : Set (Fin (m + 1) → ℝ) := {x | ∑ i : Fin (m + 1), x i = 0}
    have hSm : MeasurableSet S :=
      measurableSet_eq_fun (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))
        measurable_const
    have hT : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hSm
    rw [← hmp.symm.measure_preimage hSm.nullMeasurableSet]
    rw [Measure.prod_apply_symm hT]
    have hzero : ∀ y : Fin m → ℝ, ν₀ {x0 : ℝ | (x0, y) ∈ e.symm ⁻¹' S} = 0 := by
      intro y
      have hset : {x0 : ℝ | (x0, y) ∈ e.symm ⁻¹' S} = {-∑ i : Fin m, y i} := by
        ext x0
        simp only [mem_ofPred_eq, mem_preimage, S, mem_singleton_iff, e]
        rw [Fin.sum_univ_succ]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
        change x0 + ∑ i : Fin m, y i = 0 ↔ x0 = -∑ i : Fin m, y i
        constructor <;> intro h <;> linarith
      rw [hset, hno]
    have hcongr : (fun y : Fin m → ℝ => ν₀ ((fun x => (x, y)) ⁻¹' e.symm ⁻¹' S)) = fun _ => 0 :=
      funext hzero
    rw [hcongr, lintegral_zero]

/-- Product-splitting formula for `sigLaw0` on `{L | L j ∈ V ∧ L ∈ F}` when `F` is independent of `L j`. -/
lemma sigLaw0_factor_inter {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] (j : Fin n)
    (V : Set ℝ) (hVm : MeasurableSet V) (F : Set (Fin n → ℝ)) (hFm : MeasurableSet F)
    (hind : ∀ L₁ L₂ : Fin n → ℝ, (∀ i, i ≠ j → L₁ i = L₂ i) → (L₁ ∈ F ↔ L₂ ∈ F)) :
    sigLaw0 ν₀ ({L | L j ∈ V} ∩ F) = ν₀ V * sigLaw0 ν₀ F := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    unfold sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ F}
    have hF'm : MeasurableSet F' := by
      have hm : Measurable (fun y : Fin m → ℝ => e.symm (0, y)) :=
        e.symm.measurable.comp (measurable_const.prodMk measurable_id)
      exact hm hFm
    have hpreF : e.symm ⁻¹' F = Set.univ ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, F', mem_ofPred_eq]
      apply hind
      intro i hij
      have hne : i ≠ j := hij
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpreV : e.symm ⁻¹' ({L | L j ∈ V} ∩ F) = V ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, F']
      constructor
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (0, y)) (e.symm (x0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
    have hnull_m : MeasurableSet ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ F) :=
      (hVm.preimage (measurable_pi_apply j)).inter hFm
    rw [← hmp.symm.measure_preimage hnull_m.nullMeasurableSet]
    rw [← hmp.symm.measure_preimage hFm.nullMeasurableSet]
    rw [hpreV, hpreF, Measure.prod_prod, Measure.prod_prod]
    simp

/-- Product-splitting formula for `sigLaw1` on `{L | L j ∈ V ∧ L ∈ F}` when `F` is independent of `L j`. -/
lemma sigLaw1_factor_inter {n : ℕ} (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1) (j : Fin n)
    (V : Set ℝ) (hVm : MeasurableSet V) (F : Set (Fin n → ℝ)) (hFm : MeasurableSet F)
    (hind : ∀ L₁ L₂ : Fin n → ℝ, (∀ i, i ≠ j → L₁ i = L₂ i) → (L₁ ∈ F ↔ L₂ ∈ F)) :
    sigLaw1 ν₀ ({L | L j ∈ V} ∩ F) =
      (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀) * sigLaw1 ν₀ F := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    unfold sigLaw1 sigLaw0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ F}
    have hF'm : MeasurableSet F' :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hFm
    have hpreF : e.symm ⁻¹' F = Set.univ ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, F', mem_ofPred_eq]
      apply hind
      intro i hij
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hpreV : e.symm ⁻¹' ({L | L j ∈ V} ∩ F) = V ×ˢ F' := by
      ext ⟨x0, y⟩
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_prod, F']
      constructor
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
      · rintro ⟨hV, hF⟩
        refine ⟨by simpa [e] using hV, ?_⟩
        exact (hind (e.symm (0, y)) (e.symm (x0, y)) (fun i hij => by
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])).mp hF
    have hcalc : ∀ (A : Set ℝ), MeasurableSet A →
        ∫⁻ x in A ×ˢ F', ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm x i))
          ∂(ν₀.prod (Measure.pi fun _ : Fin m => ν₀)) =
        (∫⁻ x0 in A, ENNReal.ofReal (Real.exp x0) ∂ν₀) *
          (∫⁻ y in F', ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))
            ∂(Measure.pi fun _ : Fin m => ν₀)) := by
      intro A hAm
      have hsplit : (fun p : ℝ × (Fin m → ℝ) =>
            ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm p i))) =
          fun p => ENNReal.ofReal (Real.exp p.1) * ENNReal.ofReal (Real.exp (∑ i : Fin m, p.2 i)) := by
        funext ⟨x0, y⟩
        have hsum : ∑ i : Fin (m + 1), e.symm (x0, y) i = x0 + ∑ i : Fin m, y i := by
          rw [Fin.sum_univ_succAbove _ j]
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hsum, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
      rw [hsplit, ← Measure.prod_restrict]
      have hm1 : Measurable (fun x0 : ℝ => ENNReal.ofReal (Real.exp x0)) :=
        ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
      have hm2 : Measurable (fun y : Fin m → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
      exact lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable
    have hwd : ∀ (S : Set (Fin (m + 1) → ℝ)), MeasurableSet S →
        ∫⁻ x in S, ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), x i))
          ∂(Measure.pi fun _ : Fin (m + 1) => ν₀) =
        ∫⁻ p in e.symm ⁻¹' S, ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), e.symm p i))
          ∂(ν₀.prod (Measure.pi fun _ : Fin m => ν₀)) := by
      intro S hSm
      rw [← lintegral_indicator hSm, ← lintegral_indicator (e.symm.measurable hSm)]
      have hm_ind : Measurable (S.indicator fun x : Fin (m + 1) → ℝ =>
          ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), x i))) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator hSm
      rw [← hmp.symm.lintegral_comp hm_ind]
      rfl
    have hnull_m : MeasurableSet ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ F) :=
      (hVm.preimage (measurable_pi_apply j)).inter hFm
    rw [withDensity_apply _ hnull_m]
    rw [withDensity_apply _ hFm]
    rw [hwd _ hnull_m, hwd _ hFm]
    rw [hpreV, hpreF, hcalc V hVm, hcalc Set.univ MeasurableSet.univ]
    rw [Measure.restrict_univ, hexp1, one_mul]

/-- **Helper (Steps 1 & 2 of Reader 5):**
Under `gameLaw ν₀`, for every agent `j : Fin n`, on any event `E` where `P[indS | F_inf j] = 1/2`
a.s., there exists an `H_meas`-measurable `L'j : Ω n → ℝ` such that `L'j ω = ω.2 j` a.s. on `E`. -/
lemma agent_signal_revealed_on_E {n : ℕ} (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h)) (j : Fin n)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (E : Set (Ω n))
    (h_indiff_j : ∀ᵐ ω ∂(gameLaw ν₀), ω ∈ E → (gameLaw ν₀)[indS | F_inf G q j] ω = (1 / 2 : ℝ)) :
    ∃ L'j : Ω n → ℝ, Measurable[H_meas G q] L'j ∧ (∀ᵐ ω ∂(gameLaw ν₀), ω ∈ E → L'j ω = ω.2 j) := by
  set P := gameLaw (n := n) ν₀ with hP_def
  have : IsProbabilityMeasure (sigLaw0 (n := n) ν₀) := by unfold sigLaw0; infer_instance
  have : IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := isProb_sigLaw1 (n := n) ν₀ hexp1
  have : IsProbabilityMeasure P := isProb_gameLaw (n := n) ν₀ hexp1
  have hact := action_measurable G q hq
  let Fneg (t : ℕ) (h : NbrHist G j t) : Set (Fin n → ℝ) :=
    {L | ∀ (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}),
      actionFix G q j (selfSeq G j t h) L s.val m.val = h s m}
  have hFneg_meas : ∀ t h, MeasurableSet (Fneg t h) := by
    intro t h
    have : Fneg t h = ⋂ s : Fin t, ⋂ m : {u : Fin n // u ∈ G.nbrs j},
        {L | actionFix G q j (selfSeq G j t h) L s.val m.val = h s m} := by
      ext L; simp [Fneg]
    rw [this]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun m =>
      measurableSet_eq_fun (actionFix_measurable G q hq j (selfSeq G j t h) s.val m.val) measurable_const
  have hFneg_ind : ∀ t h L₁ L₂, (∀ i, i ≠ j → L₁ i = L₂ i) → (L₁ ∈ Fneg t h ↔ L₂ ∈ Fneg t h) := by
    intro t h L₁ L₂ hother
    simp only [Fneg, mem_ofPred_eq]
    constructor <;> intro H s m <;> rw [← H s m]
    · exact actionFix_indep G q j (selfSeq G j t h) L₂ L₁ (fun i hi => (hother i hi).symm) s.val m.val
    · exact actionFix_indep G q j (selfSeq G j t h) L₁ L₂ hother s.val m.val
  let c0 (t : ℕ) (h : NbrHist G j t) : ℝ := (sigLaw0 ν₀ (Fneg t h)).toReal
  let c1 (t : ℕ) (h : NbrHist G j t) : ℝ := (sigLaw1 ν₀ (Fneg t h)).toReal
  let Y (t : ℕ) (ω : Ω n) : ℝ := Real.log (c1 t (obsNbr G q j t ω) / c0 t (obsNbr G q j t ω))
  let g (t : ℕ) (ω : Ω n) : ℝ :=
    let h := obsNbr G q j t ω
    Real.exp (ω.2 j) * c1 t h / (Real.exp (ω.2 j) * c1 t h + c0 t h)
  have hY_meas : ∀ t : ℕ, Measurable[H_meas G q] (Y t) := by
    intro t
    let : MeasurableSpace (Ω n) := H_meas G q
    have hobs_H : Measurable (obsNbr G q j t) := by
      refine Measurable.of_eval fun s => Measurable.of_eval fun m => ?_
      intro v hv
      have hp : Measurable (fun f : ℕ → Fin n → Bool => f s.val m.val) :=
        (measurable_pi_apply m.val).comp (measurable_pi_apply s.val)
      exact ⟨(fun f : ℕ → Fin n → Bool => f s.val m.val) ⁻¹' v, hp hv, rfl⟩
    exact (Measurable.of_discrete (f := fun h : NbrHist G j t => Real.log (c1 t h / c0 t h))).comp hobs_H
  let ℱ := F_filt G q hq j
  have hg_meas : ∀ t : ℕ, StronglyMeasurable[ℱ t] (g t) := by
    intro t
    have hpair : Measurable[F_t G q j t] (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) :=
      Measurable.of_comap_le le_rfl
    have hf : Measurable (fun p : ℝ × NbrHist G j t =>
        Real.exp p.1 * c1 t p.2 / (Real.exp p.1 * c1 t p.2 + c0 t p.2)) :=
      ((Real.continuous_exp.measurable.comp measurable_fst).mul
        ((Measurable.of_discrete (f := c1 t)).comp measurable_snd)).div
        (((Real.continuous_exp.measurable.comp measurable_fst).mul
          ((Measurable.of_discrete (f := c1 t)).comp measurable_snd)).add
          ((Measurable.of_discrete (f := c0 t)).comp measurable_snd))
    exact (hf.comp hpair).stronglyMeasurable
  -- Show `P[indS | ℱ t] =ᵐ[P] g t` via `ae_eq_condExp_of_forall_setIntegral_eq`
  have hg_cond : ∀ t : ℕ, P[indS | ℱ t] =ᵐ[P] g t := by
    intro t
    have hind_int : Integrable indS P :=
      Integrable.of_bound
        (measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by unfold indS; split_ifs <;> norm_num)
    have hg_int : Integrable (g t) P :=
      Integrable.of_bound ((hg_meas t).mono (ℱ.le t)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        dsimp only [g]
        have hc0 : 0 ≤ c0 t (obsNbr G q j t ω) := ENNReal.toReal_nonneg
        have hc1 : 0 ≤ c1 t (obsNbr G q j t ω) := ENNReal.toReal_nonneg
        have he : 0 ≤ Real.exp (ω.2 j) := le_of_lt (Real.exp_pos _)
        have hden : 0 ≤ Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω) := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hden)]
        by_cases hz : Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω) = 0
        · rw [hz, div_zero]; norm_num
        · exact (div_le_one (lt_of_le_of_ne hden (Ne.symm hz))).mpr (by linarith))
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hind_int
      (fun s _ _ => hg_int.integrableOn) ?_ (hg_meas t).aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨U, hU, rfl⟩
    -- Split `s` into the finite disjoint union over `h : NbrHist G j t`
    let slice (h : NbrHist G j t) : Set (Ω n) :=
      {ω : Ω n | (ω.2 j, h) ∈ U ∧ obsNbr G q j t ω = h}
    have hdisj : Pairwise (fun h₁ h₂ : NbrHist G j t => Disjoint (slice h₁) (slice h₂)) := by
      intro h₁ h₂ hne
      rw [Set.disjoint_left]
      intro ω ⟨_, e1⟩ ⟨_, e2⟩
      exact hne (e1.symm.trans e2)
    have hsm : ∀ h, MeasurableSet (slice h) := by
      intro h
      have hUm : MeasurableSet {x : ℝ | (x, h) ∈ U} :=
        (measurable_id.prodMk measurable_const) hU
      have hobs_m : Measurable (obsNbr G q j t) :=
        Measurable.of_eval fun r => Measurable.of_eval fun m => (hact r.val m.val).comp measurable_snd
      exact (hUm.preimage ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_eq_fun hobs_m measurable_const)
    have hunion : (fun ω : Ω n => (ω.2 j, obsNbr G q j t ω)) ⁻¹' U = ⋃ h : NbrHist G j t, slice h := by
      ext ω; simp [slice]
    rw [hunion, integral_iUnion hsm hdisj hg_int.integrableOn, integral_iUnion hsm hdisj hind_int.integrableOn]
    congr 1; funext h
    -- Prove `∫ ω in slice h, g t ω ∂P = ∫ ω in slice h, indS ω ∂P`
    let V : Set ℝ := {x : ℝ | (x, h) ∈ U ∧ ∀ r : Fin t, q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩}
    have hVm : MeasurableSet V := by
      have h1 : MeasurableSet {x : ℝ | (x, h) ∈ U} := (measurable_id.prodMk measurable_const) hU
      have h2 : MeasurableSet {x : ℝ | ∀ r : Fin t, q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩} := by
        have : {x : ℝ | ∀ r : Fin t, q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩} =
            ⋂ r : Fin t, {x : ℝ | q j r.val x (prefixNbr G j h r) = h r ⟨j, G.self_loop j⟩} := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun r => measurableSet_eq_fun (hq j r.val (prefixNbr G j h r)) measurable_const
      exact h1.inter h2
    have hslice_eq : slice h = (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h) := by
      ext ω
      simp only [slice, mem_ofPred_eq, mem_preimage, mem_inter_iff, V, Fneg]
      have hfac := obsNbr_eq_iff_factor G q j t ω.2 h
      change ((ω.2 j, h) ∈ U ∧
        (fun (s : Fin t) (m : {u : Fin n // u ∈ G.nbrs j}) => action G q ω.2 s.val m.val) = h) ↔ _
      rw [hfac]
      tauto
    -- RHS: `∫ ω in slice h, indS ω ∂P = (1/2) * (∫⁻ x in V, exp x ∂ν₀).toReal * c1 t h`
    have hRHS : ∫ ω in slice h, indS ω ∂P =
        (1 / 2 : ℝ) * (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀).toReal * c1 t h := by
      have hind_eq : indS = Set.indicator {ω : Ω n | ω.1 = true} (fun _ => (1 : ℝ)) := by
        funext ω; unfold indS; by_cases ht : ω.1 = true <;> simp [ht]
      rw [hind_eq, setIntegral_indicator (measurableSet_eq_fun measurable_fst measurable_const)]
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rw [hslice_eq]
      have hset : slice h ∩ {ω : Ω n | ω.1 = true} = {true} ×ˢ ({L | L j ∈ V} ∩ Fneg t h) := by
        rw [hslice_eq]; ext ω; simp [and_comm]
      rw [← hslice_eq, hset, hP_def]
      unfold gameLaw
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.prod_prod]
      have hdir : Measure.dirac false ({true} : Set Bool) = 0 := by simp
      have hdir1 : Measure.dirac true ({true} : Set Bool) = 1 := by simp
      rw [hdir, hdir1, zero_mul, mul_zero, zero_add, one_mul]
      rw [sigLaw1_factor_inter ν₀ hexp1 j V hVm (Fneg t h) (hFneg_meas t h) (hFneg_ind t h)]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
      dsimp only [c1]
      norm_num; ring
    -- LHS: `∫ ω in slice h, g t ω ∂P = (1/2) * ∫⁻ x in V, exp x dν₀ * c1 t h`
    have hLHS : ∫ ω in slice h, g t ω ∂P =
        (1 / 2 : ℝ) * (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀).toReal * c1 t h := by
      -- On `slice h`, `g t ω = φ (ω.2 j)` where `φ x = e^x c1 / (e^x c1 + c0)`
      let φ (x : ℝ) : ℝ := Real.exp x * c1 t h / (Real.exp x * c1 t h + c0 t h)
      have hcongr : Set.EqOn (g t) (fun ω => φ (ω.2 j)) (slice h) := by
        intro ω hω; dsimp only [g, φ]; rw [hω.2]
      rw [setIntegral_congr_fun (hsm h) hcongr]
      rw [hslice_eq, hP_def]
      -- Expand `∫` against `gameLaw = (1/2) δ_false ⊗ sigLaw0 + (1/2) δ_true ⊗ sigLaw1`
      have hφm : Measurable φ :=
        (Real.continuous_exp.measurable.mul measurable_const).div
          ((Real.continuous_exp.measurable.mul measurable_const).add measurable_const)
      have hφ_nn : ∀ x, 0 ≤ φ x := by
        intro x; dsimp only [φ]
        have hc0 : 0 ≤ c0 t h := ENNReal.toReal_nonneg
        have hc1 : 0 ≤ c1 t h := ENNReal.toReal_nonneg
        have he : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos _)
        exact div_nonneg (by positivity) (by positivity)
      have hφ_le1 : ∀ x, φ x ≤ 1 := by
        intro x; dsimp only [φ]
        have hc0 : 0 ≤ c0 t h := ENNReal.toReal_nonneg
        have hc1 : 0 ≤ c1 t h := ENNReal.toReal_nonneg
        have he : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos _)
        have hd : 0 ≤ Real.exp x * c1 t h + c0 t h := by positivity
        by_cases hz : Real.exp x * c1 t h + c0 t h = 0
        · rw [hz, div_zero]; norm_num
        · exact (div_le_one (lt_of_le_of_ne hd (Ne.symm hz))).mpr (by linarith)
      have hφ_int0 : Integrable (fun ω : Ω n => φ (ω.2 j)) ((Measure.dirac false).prod (sigLaw0 ν₀)) :=
        Integrable.of_bound (hφm.comp ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
          1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
      have hφ_int1 : Integrable (fun ω : Ω n => φ (ω.2 j)) ((Measure.dirac true).prod (sigLaw1 ν₀)) :=
        Integrable.of_bound (hφm.comp ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
          1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
      -- Use `integral_eq_lintegral_of_nonneg_ae` so we get exact cancellation via `sigLaw0_factor_inter` + `sigLaw1_factor_inter`!
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hφ_nn _)
        (hφm.comp ((measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable]
      have hlin_sum : ∫⁻ ω in (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h),
            ENNReal.ofReal (φ (ω.2 j)) ∂(gameLaw ν₀) =
          (1 / 2 : ENNReal) * (∫⁻ x in V, ENNReal.ofReal (φ x) ∂ν₀) * sigLaw0 ν₀ (Fneg t h) +
          (1 / 2 : ENNReal) * (∫⁻ x in V, ENNReal.ofReal (φ x * Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) := by
        -- Split `gameLaw` add + smul
        unfold gameLaw
        rw [Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, Measure.restrict_smul,
          lintegral_smul_measure, lintegral_smul_measure]
        -- Each term factors via `sigLaw0_factor_inter` / `sigLaw1_factor_inter`
        have hm_S : MeasurableSet ({L : Fin n → ℝ | L j ∈ V} ∩ Fneg t h) :=
          (hVm.preimage (measurable_pi_apply j)).inter (hFneg_meas t h)
        have hterm0 : ∫⁻ ω in (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h),
              ENNReal.ofReal (φ (ω.2 j)) ∂((Measure.dirac false).prod (sigLaw0 ν₀)) =
            (∫⁻ x in V, ENNReal.ofReal (φ x) ∂ν₀) * sigLaw0 ν₀ (Fneg t h) := by
          have hpre : (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h) =
              Set.univ ×ˢ ({L | L j ∈ V} ∩ Fneg t h) := by ext ω; simp
          rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ]
          have hm_φj : Measurable (fun ω : Bool × (Fin n → ℝ) => ENNReal.ofReal (φ (ω.2 j))) :=
            ENNReal.measurable_ofReal.comp (hφm.comp ((measurable_pi_apply j).comp measurable_snd))
          rw [lintegral_prod _ hm_φj.aemeasurable]
          simp only [lintegral_dirac]
          -- Now `∫⁻ L in ({L | L j ∈ V} ∩ Fneg), ofReal (φ (L j)) ∂sigLaw0`
          rw [← lintegral_indicator hm_S]
          cases n with
          | zero => exact j.elim0
          | succ m =>
            unfold sigLaw0
            have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
            set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
            set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ Fneg t h}
            have hF'm : MeasurableSet F' :=
              (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) (hFneg_meas t h)
            have hm_ind : Measurable (({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                fun L => ENNReal.ofReal (φ (L j))) :=
              (ENNReal.measurable_ofReal.comp (hφm.comp (measurable_pi_apply j))).indicator hm_S
            rw [← hmp.symm.lintegral_comp hm_ind]
            have hfun : (fun p : ℝ × (Fin m → ℝ) =>
                ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                  (fun L => ENNReal.ofReal (φ (L j))) (e.symm p)) =
                fun p => (V.indicator (fun x => ENNReal.ofReal (φ x)) p.1) *
                  (F'.indicator (fun _ => (1 : ENNReal)) p.2) := by
              funext ⟨x0, y⟩
              have hmem_F : e.symm (x0, y) ∈ Fneg t h ↔ y ∈ F' :=
                hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
              have hcoord : e.symm (x0, y) j = x0 := by simp [e]
              by_cases hV : x0 ∈ V <;> by_cases hF : y ∈ F' <;>
                simp [Set.indicator, hmem_F, hcoord, hV, hF]
            rw [hfun]
            rw [lintegral_prod_mul
              (f := V.indicator (fun x => ENNReal.ofReal (φ x)))
              (g := F'.indicator (fun _ => (1 : ENNReal)))
              ((ENNReal.measurable_ofReal.comp hφm).indicator hVm).aemeasurable
              (measurable_const.indicator hF'm).aemeasurable]
            rw [lintegral_indicator hVm, lintegral_indicator hF'm, setLIntegral_one]
            congr 1
            rw [← hmp.symm.measure_preimage (hFneg_meas t h).nullMeasurableSet]
            have hpreF : e.symm ⁻¹' Fneg t h = Set.univ ×ˢ F' := by
              ext ⟨x0, y⟩; simp only [mem_preimage, mem_prod, mem_univ, true_and, F', mem_ofPred_eq]
              exact hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
            rw [hpreF, Measure.prod_prod]; simp
        have hterm1 : ∫⁻ ω in (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h),
              ENNReal.ofReal (φ (ω.2 j)) ∂((Measure.dirac true).prod (sigLaw1 ν₀)) =
            (∫⁻ x in V, ENNReal.ofReal (φ x * Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) := by
          have hpre : (fun ω : Ω n => ω.2) ⁻¹' ({L | L j ∈ V} ∩ Fneg t h) =
              Set.univ ×ˢ ({L | L j ∈ V} ∩ Fneg t h) := by ext ω; simp
          rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ]
          have hm_φj : Measurable (fun ω : Bool × (Fin n → ℝ) => ENNReal.ofReal (φ (ω.2 j))) :=
            ENNReal.measurable_ofReal.comp (hφm.comp ((measurable_pi_apply j).comp measurable_snd))
          rw [lintegral_prod _ hm_φj.aemeasurable]
          simp only [lintegral_dirac]
          unfold sigLaw1
          have hm_e : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))
          have hm_φ : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (φ (y j))) :=
            ENNReal.measurable_ofReal.comp (hφm.comp (measurable_pi_apply j))
          rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hm_e hm_φ hm_S]
          rw [← lintegral_indicator hm_S]
          cases n with
          | zero => exact j.elim0
          | succ m =>
            unfold sigLaw0
            have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν₀) j
            set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
            set F' : Set (Fin m → ℝ) := {y | e.symm (0, y) ∈ Fneg t h}
            have hF'm : MeasurableSet F' :=
              (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) (hFneg_meas t h)
            have hm_ind : Measurable (({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                ((fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) *
                 (fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (φ (L j))))) :=
              ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).mul
                (ENNReal.measurable_ofReal.comp (hφm.comp (measurable_pi_apply j)))).indicator hm_S
            rw [← hmp.symm.lintegral_comp hm_ind]
            have hfun : (fun p : ℝ × (Fin m → ℝ) =>
                ({L : Fin (m + 1) → ℝ | L j ∈ V} ∩ Fneg t h).indicator
                  ((fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) *
                   (fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (φ (L j))))
                  (e.symm p)) =
                fun p => (V.indicator (fun x => ENNReal.ofReal (φ x * Real.exp x)) p.1) *
                  (F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) p.2) := by
              funext ⟨x0, y⟩
              have hmem_F : e.symm (x0, y) ∈ Fneg t h ↔ y ∈ F' :=
                hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
              have hcoord : e.symm (x0, y) j = x0 := by simp [e]
              have hsum : ∑ i : Fin (m + 1), e.symm (x0, y) i = x0 + ∑ i : Fin m, y i := by
                rw [Fin.sum_univ_succAbove _ j]
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              by_cases hV : x0 ∈ V <;> by_cases hF : y ∈ F' <;>
                simp only [Set.indicator, Pi.mul_apply, mem_inter_iff, mem_ofPred_eq, hmem_F, hcoord, hV, hF,
                  and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
              rw [hsum, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
                ENNReal.ofReal_mul (hφ_nn _)]
              ring
            rw [hfun]
            rw [lintegral_prod_mul
              (f := V.indicator (fun x => ENNReal.ofReal (φ x * Real.exp x)))
              (g := F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))))
              ((ENNReal.measurable_ofReal.comp (hφm.mul Real.continuous_exp.measurable)).indicator hVm).aemeasurable
              ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator hF'm).aemeasurable]
            rw [lintegral_indicator hVm, lintegral_indicator hF'm]
            congr 1
            rw [withDensity_apply _ (hFneg_meas t h), ← lintegral_indicator (hFneg_meas t h)]
            have hm_indF : Measurable ((Fneg t h).indicator
                fun L : Fin (m + 1) → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) :=
              (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator (hFneg_meas t h)
            rw [← hmp.symm.lintegral_comp hm_indF]
            have hfunF : (fun p : ℝ × (Fin m → ℝ) =>
                (Fneg t h).indicator (fun L : Fin (m + 1) → ℝ =>
                  ENNReal.ofReal (Real.exp (∑ i : Fin (m + 1), L i))) (e.symm p)) =
                fun p => ENNReal.ofReal (Real.exp p.1) *
                  F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))) p.2 := by
              funext ⟨x0, y⟩
              have hmem_F : e.symm (x0, y) ∈ Fneg t h ↔ y ∈ F' :=
                hFneg_ind t h (e.symm (x0, y)) (e.symm (0, y)) (fun i hij => by
                  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
                  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
              have hsum : ∑ i : Fin (m + 1), e.symm (x0, y) i = x0 + ∑ i : Fin m, y i := by
                rw [Fin.sum_univ_succAbove _ j]
                simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
              by_cases hF : y ∈ F' <;> simp only [Set.indicator, hmem_F, hF, ↓reduceIte, mul_zero]
              rw [hsum, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
            rw [hfunF]
            rw [lintegral_prod_mul
              (f := fun x => ENNReal.ofReal (Real.exp x))
              (g := F'.indicator (fun y => ENNReal.ofReal (Real.exp (∑ i : Fin m, y i))))
              (ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable).aemeasurable
              ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)))).indicator hF'm).aemeasurable]
            rw [hexp1, one_mul, lintegral_indicator hF'm]
        rw [hterm0, hterm1, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
      rw [hlin_sum]
      -- Combine the two terms: `φ(x) * c0 + φ(x) * exp(x) * c1 = exp(x) * c1`!
      have hcombine : (∫⁻ x in V, ENNReal.ofReal (φ x) ∂ν₀) * sigLaw0 ν₀ (Fneg t h) +
          (∫⁻ x in V, ENNReal.ofReal (φ x * Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) =
          (∫⁻ x in V, ENNReal.ofReal (Real.exp x) ∂ν₀) * sigLaw1 ν₀ (Fneg t h) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (sigLaw0 ν₀) (Fneg t h))]
        rw [← ENNReal.ofReal_toReal (measure_ne_top (sigLaw1 ν₀) (Fneg t h))]
        have hm_φe : Measurable (fun x : ℝ => ENNReal.ofReal (φ x)) := ENNReal.measurable_ofReal.comp hφm
        have hm_φexpe : Measurable (fun x : ℝ => ENNReal.ofReal (φ x * Real.exp x)) :=
          ENNReal.measurable_ofReal.comp (hφm.mul Real.continuous_exp.measurable)
        have hm_expe : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) :=
          ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
        rw [← lintegral_mul_const _ hm_φe]
        rw [← lintegral_mul_const _ hm_φexpe]
        rw [← lintegral_add_left (hm_φe.mul_const _)]
        rw [← lintegral_mul_const _ hm_expe]
        apply setLIntegral_congr_fun hVm
        intro x _
        change ENNReal.ofReal (φ x) * ENNReal.ofReal (sigLaw0 ν₀ (Fneg t h)).toReal +
            ENNReal.ofReal (φ x * Real.exp x) * ENNReal.ofReal (sigLaw1 ν₀ (Fneg t h)).toReal =
          ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (sigLaw1 ν₀ (Fneg t h)).toReal
        rw [← ENNReal.ofReal_mul (hφ_nn x), ← ENNReal.ofReal_mul (mul_nonneg (hφ_nn x) (le_of_lt (Real.exp_pos x)))]
        rw [← ENNReal.ofReal_add (mul_nonneg (hφ_nn x) ENNReal.toReal_nonneg)
          (mul_nonneg (mul_nonneg (hφ_nn x) (le_of_lt (Real.exp_pos x))) ENNReal.toReal_nonneg)]
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos x))]
        congr 1
        dsimp only [φ, c0, c1]
        by_cases hz : Real.exp x * (sigLaw1 ν₀ (Fneg t h)).toReal + (sigLaw0 ν₀ (Fneg t h)).toReal = 0
        · have h1z : Real.exp x * (sigLaw1 ν₀ (Fneg t h)).toReal = 0 := by
            have := ENNReal.toReal_nonneg (a := sigLaw0 ν₀ (Fneg t h))
            have := ENNReal.toReal_nonneg (a := sigLaw1 ν₀ (Fneg t h))
            have := le_of_lt (Real.exp_pos x)
            nlinarith
          simp [h1z]
        · field_simp [hz]; ring
      rw [mul_assoc (1 / 2 : ENNReal), mul_assoc (1 / 2 : ENNReal), ← mul_add, hcombine]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
      dsimp only [c1]
      simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ring
    rw [hLHS, hRHS]
  -- Step 2: `ℱ.tendsto_ae_condExp` gives `g t ω → P[indS | F_inf G q j] ω` a.s.
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => g t ω) atTop (𝓝 (P[indS | F_inf G q j] ω)) := by
    have ht : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => P[indS | ℱ t] ω) atTop (𝓝 (P[indS | ⨆ t, ℱ t] ω)) :=
      MeasureTheory.tendsto_ae_condExp (ℱ := ℱ) indS
    have hae_eq : ∀ᵐ ω ∂P, ∀ t : ℕ, P[indS | ℱ t] ω = g t ω := ae_all_iff.mpr hg_cond
    filter_upwards [ht, hae_eq] with ω hω heq
    exact hω.congr heq
  let L'j (ω : Ω n) : ℝ := -(Filter.liminf (fun t : ℕ => Y t ω) atTop)
  refine ⟨L'j, (Measurable.liminf hY_meas).neg, ?_⟩
  filter_upwards [hconv, h_indiff_j] with ω hω hhalf hE
  rw [hhalf hE] at hω
  have hlog_tend : Tendsto (fun t : ℕ => Real.log (g t ω / (1 - g t ω))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℕ => g t ω / (1 - g t ω)) atTop (𝓝 ((1 / 2 : ℝ) / (1 - 1 / 2))) :=
      hω.div (tendsto_const_nhds.sub hω) (by norm_num)
    have h1 : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [h1] at hdiv
    have hc : Tendsto (fun t : ℕ => Real.log (g t ω / (1 - g t ω))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hdiv
    simpa using hc
  have hev : ∀ᶠ t : ℕ in atTop, Real.log (g t ω / (1 - g t ω)) = ω.2 j + Y t ω := by
    have hpos : ∀ᶠ t : ℕ in atTop, 0 < g t ω := hω.eventually (Ioi_mem_nhds (by norm_num))
    have hlt1 : ∀ᶠ t : ℕ in atTop, g t ω < 1 := hω.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hpos, hlt1] with t hp hl
    dsimp only [g, Y] at hp hl ⊢
    have hc0_ne : c0 t (obsNbr G q j t ω) ≠ 0 := by
      intro hz; rw [hz, add_zero] at hl
      by_cases h1z : Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) = 0
      · rw [h1z, zero_div] at hp; linarith
      · rw [div_self h1z] at hl; linarith
    have hc1_ne : c1 t (obsNbr G q j t ω) ≠ 0 := by
      intro hz; rw [hz, mul_zero, zero_div] at hp; linarith
    have hc0_pos : 0 < c0 t (obsNbr G q j t ω) :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc0_ne)
    have hc1_pos : 0 < c1 t (obsNbr G q j t ω) :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc1_ne)
    have he_pos : 0 < Real.exp (ω.2 j) := Real.exp_pos _
    have hden_pos : 0 < Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω) :=
      by positivity
    have hrat : (Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) /
        (Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω))) /
        (1 - Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) /
        (Real.exp (ω.2 j) * c1 t (obsNbr G q j t ω) + c0 t (obsNbr G q j t ω))) =
        Real.exp (ω.2 j) * (c1 t (obsNbr G q j t ω) / c0 t (obsNbr G q j t ω)) := by
      field_simp [ne_of_gt hden_pos, ne_of_gt hc0_pos]
      ring
    rw [hrat, Real.log_mul (ne_of_gt he_pos) (ne_of_gt (div_pos hc1_pos hc0_pos)), Real.log_exp]
  have hY_tend : Tendsto (fun t : ℕ => Y t ω) atTop (𝓝 (-ω.2 j)) := by
    have hsum : Tendsto (fun t : ℕ => ω.2 j + Y t ω) atTop (𝓝 0) := hlog_tend.congr' hev
    have := hsum.sub (tendsto_const_nhds (x := ω.2 j))
    simpa using this
  dsimp only [L'j]
  rw [hY_tend.liminf_eq]
  ring

/-- **Main Hub Theorem (Reader 5, `STATEMENT_CHECK.md` §6, Steps 1–4):**
For every finite network `G : Network n` (`n ≥ 1`) with a hub agent `k : Fin n` (`G.nbrs k = Finset.univ`),
every Borel-measurable pure strategy profile `q : Strat G`, every non-atomic signal law `ν₀` with
`∫⁻ exp ∂ν₀ = 1`, and every `H_∞`-measurable event `E`:
if on `E` almost surely every agent `j : Fin n` has `P[S = true | F_∞^j] = 1/2`, then `P E = 0`. -/
theorem hub_no_limit_indifference {n : ℕ} (hn : 0 < n) (G : Network n) (q : Strat G)
    (hq : ∀ i t h, Measurable (fun x : ℝ => q i t x h))
    (k : Fin n) (hhub : G.nbrs k = Finset.univ)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hno : ∀ x : ℝ, ν₀ {x} = 0)
    (hexp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂ν₀ = 1)
    (E : Set (Ω n)) (hEm : MeasurableSet[H_meas G q] E)
    (h_indiff : ∀ j : Fin n, ∀ᵐ ω ∂(gameLaw ν₀),
      ω ∈ E → (gameLaw ν₀)[indS | F_inf G q j] ω = (1 / 2 : ℝ)) :
    gameLaw ν₀ E = 0 := by
  set P := gameLaw (n := n) ν₀ with hP_def
  have : IsProbabilityMeasure (sigLaw0 (n := n) ν₀) := by unfold sigLaw0; infer_instance
  have : IsProbabilityMeasure (sigLaw1 (n := n) ν₀) := isProb_sigLaw1 (n := n) ν₀ hexp1
  have : IsProbabilityMeasure P := isProb_gameLaw (n := n) ν₀ hexp1
  have hact := action_measurable G q hq
  -- Steps 1 & 2
  have hL_reveal := fun j => agent_signal_revealed_on_E G q hq j ν₀ hexp1 E (h_indiff j)
  choose L' hL'_meas hL'_eq using hL_reveal
  let Lvec (ω : Ω n) : Fin n → ℝ := fun j => L' j ω
  have hLvec_meas : Measurable[H_meas G q] Lvec := by
    let : MeasurableSpace (Ω n) := H_meas G q
    exact Measurable.of_eval hL'_meas
  have hLvec_eq : ∀ᵐ ω ∂P, ω ∈ E → Lvec ω = ω.2 := by
    have : ∀ᵐ ω ∂P, ∀ j : Fin n, ω ∈ E → L' j ω = ω.2 j := ae_all_iff.mpr hL'_eq
    filter_upwards [this] with ω hω hE
    funext j; exact hω j hE
  -- Step 3: Hub observability
  have hhub_le : H_meas G q ≤ F_inf G q k := H_meas_le_F_inf_hub G q k hhub
  have hinf_le : F_inf G q k ≤ (inferInstance : MeasurableSpace (Ω n)) :=
    iSup_le (fun t => (F_filt G q hq k).le t)
  have hstep3 : ∀ (B : Set (Fin n → ℝ)), MeasurableSet B →
      P ({ω | ω.1 = true} ∩ E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
      (1 / 2 : ENNReal) * P (E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) := by
    intro B hBm
    set A := E ∩ (fun ω : Ω n => ω.2) ⁻¹' B
    set A' := E ∩ Lvec ⁻¹' B
    have hA'_H : MeasurableSet[H_meas G q] A' := hEm.inter (hLvec_meas hBm)
    have hA'_k : MeasurableSet[F_inf G q k] A' := hhub_le _ hA'_H
    have hA'_amb : MeasurableSet A' := hinf_le _ hA'_k
    have hAA' : A =ᵐ[P] A' := by
      filter_upwards [hLvec_eq] with ω hω
      refine ⟨fun ⟨hE, hB⟩ => ⟨hE, ?_⟩, fun ⟨hE, hB⟩ => ⟨hE, ?_⟩⟩
      · show Lvec ω ∈ B; rw [hω hE]; exact hB
      · show ω.2 ∈ B; rw [← hω hE]; exact hB
    have hS_AA' : ({ω : Ω n | ω.1 = true} ∩ A) =ᵐ[P] ({ω : Ω n | ω.1 = true} ∩ A') := by
      filter_upwards [hAA'] with ω hω
      exact and_congr_right (fun _ => hω)
    have hind_int : Integrable indS P :=
      Integrable.of_bound
        (measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by unfold indS; split_ifs <;> norm_num)
    have hreal : (P ({ω : Ω n | ω.1 = true} ∩ A')).toReal = (1 / 2 : ℝ) * (P A').toReal := by
      have h1 : ∫ ω in A', indS ω ∂P = (P ({ω : Ω n | ω.1 = true} ∩ A')).toReal := by
        have hind_eq : indS = Set.indicator {ω : Ω n | ω.1 = true} (fun _ => (1 : ℝ)) := by
          funext ω; unfold indS; by_cases h : ω.1 = true <;> simp [h]
        rw [hind_eq, setIntegral_indicator (measurableSet_eq_fun measurable_fst measurable_const)]
        simp [Measure.real_def, Set.inter_comm]
      have h2 : ∫ ω in A', indS ω ∂P = ∫ ω in A', P[indS | F_inf G q k] ω ∂P :=
        (setIntegral_condExp hinf_le hind_int hA'_k).symm
      have h3 : ∫ ω in A', P[indS | F_inf G q k] ω ∂P = ∫ _ω in A', (1 / 2 : ℝ) ∂P := by
        apply setIntegral_congr_ae hA'_amb
        filter_upwards [h_indiff k] with ω hω hmem
        exact hω hmem.1
      rw [← h1, h2, h3, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    rw [show {ω : Ω n | ω.1 = true} ∩ E ∩ (fun ω : Ω n => ω.2) ⁻¹' B = {ω | ω.1 = true} ∩ A by
      ext ω; simp [A, and_assoc]]
    rw [measure_congr hS_AA', measure_congr hAA']
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)), hreal, ENNReal.toReal_mul]
    norm_num
  -- Step 4
  rcases hEm with ⟨U, hU, hEU⟩
  set E₀ : Set (Fin n → ℝ) := (fullHist G q) ⁻¹' U
  have hE₀m : MeasurableSet E₀ :=
    (Measurable.of_eval fun s => Measurable.of_eval fun m => hact s m) hU
  have hE_eq : E = (fun ω : Ω n => ω.2) ⁻¹' E₀ := by rw [← hEU]; ext ω; rfl
  have hlaw_eq : ∀ (B : Set (Fin n → ℝ)), MeasurableSet B →
      sigLaw1 ν₀ (E₀ ∩ B) = sigLaw0 ν₀ (E₀ ∩ B) := by
    intro B hBm
    have h := hstep3 B hBm
    have hS1 : P ({ω : Ω n | ω.1 = true} ∩ E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
        (1 / 2 : ENNReal) * sigLaw1 ν₀ (E₀ ∩ B) := by
      rw [hE_eq, hP_def]; unfold gameLaw
      have hset : ({ω : Ω n | ω.1 = true} ∩ (fun ω : Ω n => ω.2) ⁻¹' E₀ ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
          {true} ×ˢ (E₀ ∩ B) := by ext ω; simp [and_assoc]
      rw [hset]; simp [Measure.prod_prod]
    have hTot : P (E ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
        (1 / 2 : ENNReal) * sigLaw0 ν₀ (E₀ ∩ B) + (1 / 2 : ENNReal) * sigLaw1 ν₀ (E₀ ∩ B) := by
      rw [hE_eq, hP_def]; unfold gameLaw
      have hset : ((fun ω : Ω n => ω.2) ⁻¹' E₀ ∩ (fun ω : Ω n => ω.2) ⁻¹' B) =
          Set.univ ×ˢ (E₀ ∩ B) := by ext ω; simp
      rw [hset]; simp [Measure.prod_prod]
    rw [hS1, hTot, mul_add] at h
    have h2 := congr_arg ENNReal.toReal h
    have hhalf_ne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    have h2i_ne : (2⁻¹ : ENNReal) ≠ ⊤ := by simp
    simp only [ENNReal.toReal_add
      (ENNReal.mul_ne_top hhalf_ne (ENNReal.mul_ne_top hhalf_ne (measure_ne_top _ _)))
      (ENNReal.mul_ne_top hhalf_ne (ENNReal.mul_ne_top hhalf_ne (measure_ne_top _ _))),
      ENNReal.toReal_mul] at h2
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h2
    have htr : (sigLaw1 ν₀ (E₀ ∩ B)).toReal = (sigLaw0 ν₀ (E₀ ∩ B)).toReal := by linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htr
  have hm_sum : Measurable (fun x : Fin n → ℝ => ∑ i : Fin n, x i) :=
    Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
  have hpos0 : sigLaw0 ν₀ (E₀ ∩ {x : Fin n → ℝ | 0 < ∑ i : Fin n, x i}) = 0 := by
    set A := E₀ ∩ {x : Fin n → ℝ | 0 < ∑ i : Fin n, x i}
    have hAm : MeasurableSet A := hE₀m.inter (measurableSet_lt measurable_const hm_sum)
    have hmeas : ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) =
        ∫⁻ _x in A, (1 : ENNReal) ∂(sigLaw0 ν₀) := by
      have h1 := hlaw_eq {x | 0 < ∑ i : Fin n, x i} (measurableSet_lt measurable_const hm_sum)
      unfold sigLaw1 at h1
      rw [withDensity_apply _ hAm] at h1
      rw [h1]; simp [A]
    have hadd : ∫⁻ x in A, (1 + ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1)) ∂(sigLaw0 ν₀) =
        ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) := by
      apply setLIntegral_congr_fun hAm; intro x hx; dsimp only
      have he : 1 ≤ Real.exp (∑ i : Fin n, x i) := le_of_lt (Real.one_lt_exp_iff.mpr hx.2)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by linarith)]; ring_nf
    rw [← hadd, lintegral_add_left measurable_const] at hmeas
    have hdiff_zero : ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1) ∂(sigLaw0 ν₀) = 0 := by
      have : (∫⁻ _x in A, (1 : ENNReal) ∂(sigLaw0 ν₀)) +
          ∫⁻ x in A, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1) ∂(sigLaw0 ν₀) =
          (∫⁻ _x in A, (1 : ENNReal) ∂(sigLaw0 ν₀)) + 0 := by rwa [add_zero]
      exact (ENNReal.add_right_inj (by simp)).mp this
    have hm_d : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i) - 1)) :=
      ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp hm_sum).sub measurable_const)
    have hnull : ((sigLaw0 ν₀).restrict A) A = 0 :=
      measure_mono_null (fun x hx => ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx.2))))
        (ae_iff.mp ((lintegral_eq_zero_iff hm_d).mp hdiff_zero))
    rwa [Measure.restrict_apply hAm, Set.inter_self] at hnull
  have hneg0 : sigLaw0 ν₀ (E₀ ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i < 0}) = 0 := by
    set B := E₀ ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i < 0}
    have hBm : MeasurableSet B := hE₀m.inter (measurableSet_lt hm_sum measurable_const)
    have hmeas : ∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) =
        ∫⁻ _x in B, (1 : ENNReal) ∂(sigLaw0 ν₀) := by
      have h1 := hlaw_eq {x | ∑ i : Fin n, x i < 0} (measurableSet_lt hm_sum measurable_const)
      unfold sigLaw1 at h1
      rw [withDensity_apply _ hBm] at h1
      rw [h1]; simp [B]
    have hadd : ∫⁻ x in B, (ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) +
        ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i))) ∂(sigLaw0 ν₀) =
        ∫⁻ _x in B, (1 : ENNReal) ∂(sigLaw0 ν₀) := by
      apply setLIntegral_congr_fun hBm; intro x hx; dsimp only
      have he : Real.exp (∑ i : Fin n, x i) ≤ 1 := le_of_lt (Real.exp_lt_one_iff.mpr hx.2)
      rw [← ENNReal.ofReal_add (le_of_lt (Real.exp_pos _)) (by linarith)]; simp
    have hfin : (∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀)) ≠ ⊤ := by
      rw [hmeas]; simp
    have hm_exp : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (Real.exp (∑ i : Fin n, x i))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hm_sum)
    rw [← hadd, lintegral_add_left hm_exp] at hmeas
    have hdiff_zero : ∫⁻ x in B, ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) = 0 := by
      have : (∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀)) +
          ∫⁻ x in B, ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀) =
          (∫⁻ x in B, ENNReal.ofReal (Real.exp (∑ i : Fin n, x i)) ∂(sigLaw0 ν₀)) + 0 := by
        rw [add_zero]; exact hmeas.symm
      exact (ENNReal.add_right_inj hfin).mp this
    have hm_d : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (1 - Real.exp (∑ i : Fin n, x i))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.continuous_exp.measurable.comp hm_sum))
    have hnull : ((sigLaw0 ν₀).restrict B) B = 0 :=
      measure_mono_null (fun x hx => ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr hx.2))))
        (ae_iff.mp ((lintegral_eq_zero_iff hm_d).mp hdiff_zero))
    rwa [Measure.restrict_apply hBm, Set.inter_self] at hnull
  have hzero0 : sigLaw0 ν₀ (E₀ ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i = 0}) = 0 :=
    measure_mono_null Set.inter_subset_right (pi_sum_zero_null hn ν₀ hno)
  have hE₀_zero : sigLaw0 ν₀ E₀ = 0 := by
    have hcov : E₀ ⊆ (E₀ ∩ {x | 0 < ∑ i, x i}) ∪ (E₀ ∩ {x | ∑ i, x i < 0}) ∪
        (E₀ ∩ {x | ∑ i, x i = 0}) := by
      intro x hx
      rcases lt_trichotomy (∑ i : Fin n, x i) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    exact measure_mono_null hcov (measure_union_null (measure_union_null hpos0 hneg0) hzero0)
  have hE₀_one : sigLaw1 ν₀ E₀ = 0 := by
    simpa [hE₀_zero] using hlaw_eq Set.univ MeasurableSet.univ
  rw [hE_eq, hP_def]; unfold gameLaw
  have hset : (fun ω : Ω n => ω.2) ⁻¹' E₀ = Set.univ ×ˢ E₀ := by ext ω; simp
  rw [hset]; simp [Measure.prod_prod, hE₀_zero, hE₀_one]

/-! ## Concrete non-vacuous instance: `P_3` (`0 ↔ 1 ↔ 2`, hub `k = 1`, symmetric density on `[-1, 1]`) -/

/-- Undirected path graph `P_3` (**not** a complete graph; hub `1` observes `{0, 1, 2}`). -/
def pathP3 : Network 3 where
  nbrs
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 1, 2}
    | ⟨2, _⟩ => {1, 2}
  self_loop i := by fin_cases i <;> decide

lemma pathP3_hub : pathP3.nbrs 1 = Finset.univ := by
  ext j; fin_cases j <;> simp [pathP3]

/-- Concrete Borel-measurable pure strategy on `P_3`. -/
def pathP3Strat : Strat pathP3 :=
  fun i t Li prev =>
    match t with
    | 0 => decide (0 ≤ Li)
    | t' + 1 =>
      if h : (1 : Fin 3) ∈ pathP3.nbrs i then
        prev ⟨t', Nat.lt_succ_self t'⟩ ⟨1, h⟩
      else
        prev ⟨t', Nat.lt_succ_self t'⟩ ⟨i, pathP3.self_loop i⟩

lemma pathP3Strat_meas : ∀ i t h, Measurable (fun x : ℝ => pathP3Strat i t x h) := by
  intro i t h
  cases t with
  | zero =>
    change Measurable (fun x : ℝ => decide (0 ≤ x))
    intro s _
    open Classical in
    have hset : (fun x : ℝ => decide (0 ≤ x)) ⁻¹' s =
        (if true ∈ s then Set.Ici (0 : ℝ) else (∅ : Set ℝ)) ∪
        (if false ∈ s then Set.Iio (0 : ℝ) else (∅ : Set ℝ)) := by
      ext x
      by_cases hx : 0 ≤ x
      · simp [hx]
      · simp [hx, lt_of_not_ge hx]
    open Classical in
    rw [hset]
    open Classical in
    apply MeasurableSet.union
    · by_cases ht : true ∈ s <;> simp [ht, measurableSet_Ici]
    · by_cases hf : false ∈ s <;> simp [hf, measurableSet_Iio]
  | succ t' =>
    exact measurable_const

/-- Normalization constant `Z = 2 * (exp (1/2) - exp (-1/2)) > 0`. -/
def normZ : ℝ := 2 * (Real.exp (1 / 2) - Real.exp (-1 / 2))

lemma normZ_pos : 0 < normZ := by
  unfold normZ
  have : Real.exp (-1 / 2) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Symmetric non-atomic signal law on `[-1, 1]`: `dν₀(x) = Z⁻¹ exp(-x/2) dx`,
so `dν₁(x) = exp(x) dν₀(x) = Z⁻¹ exp(x/2) dx` (exact mirror image!). -/
def symLaw0 : Measure ℝ :=
  (volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2)))

lemma integral_exp_half (a : ℝ) (ha : a = 1 / 2 ∨ a = -1 / 2) :
    ∫⁻ x in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (Real.exp (a * x)) ∂volume =
      ENNReal.ofReal normZ := by
  have hint : ∫ x in (-1 : ℝ)..1, Real.exp (a * x) = normZ := by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ => a⁻¹ * Real.exp (a * t)) (Real.exp (a * x)) x := by
      intro x _
      have ha_ne : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
      have h1 : HasDerivAt (fun t : ℝ => a * t) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have h2 := (Real.hasDerivAt_exp (a * x)).comp x h1
      have h3 := h2.const_mul a⁻¹
      exact h3.congr_deriv (by field_simp [ha_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    rcases ha with rfl | rfl <;> unfold normZ <;> ring_nf
  have hIcc : ∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (a * x) ∂volume = normZ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hint]
  have hcont : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Set.Icc (-1 : ℝ) 1) volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hcont (ae_of_all _ fun x => le_of_lt (Real.exp_pos _)), hIcc]

lemma isProb_symLaw0 : IsProbabilityMeasure symLaw0 := by
  constructor
  unfold symLaw0
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (fun x : ℝ => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2))) =
      fun x => ENNReal.ofReal (normZ)⁻¹ * ENNReal.ofReal (Real.exp ((-1 / 2) * x)) := by
    funext x
    rw [ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
    congr 2; ring
  have hm_e : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((-1 / 2) * x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  rw [heq, lintegral_const_mul _ hm_e]
  rw [integral_exp_half (-1 / 2) (Or.inr rfl), ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
  rw [inv_mul_cancel₀ (ne_of_gt normZ_pos), ENNReal.ofReal_one]

lemma symLaw0_noAtoms : ∀ x : ℝ, symLaw0 {x} = 0 := by
  intro x
  unfold symLaw0
  rw [withDensity_apply _ (measurableSet_singleton x)]
  have h0 : (volume.restrict (Set.Icc (-1 : ℝ) 1)) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  simp [Measure.restrict_eq_zero.mpr h0]

lemma symLaw0_exp1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂symLaw0 = 1 := by
  unfold symLaw0
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.continuous_exp.measurable.comp (measurable_neg.div_const 2)))
  have hm2 : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp x)) :=
    ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  have heq : ((fun x : ℝ => ENNReal.ofReal ((normZ)⁻¹ * Real.exp (-x / 2))) *
        fun x : ℝ => ENNReal.ofReal (Real.exp x)) =
      fun x => ENNReal.ofReal (normZ)⁻¹ * ENNReal.ofReal (Real.exp ((1 / 2) * x)) := by
    funext x
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (inv_pos.mpr normZ_pos)) (le_of_lt (Real.exp_pos _)))]
    rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hm_e : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((1 / 2) * x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  rw [heq, lintegral_const_mul _ hm_e]
  rw [integral_exp_half (1 / 2) (Or.inl rfl), ← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr normZ_pos))]
  rw [inv_mul_cancel₀ (ne_of_gt normZ_pos), ENNReal.ofReal_one]

/-- **Concrete non-vacuous instance of `hub_no_limit_indifference` on `P_3` (`0 ↔ 1 ↔ 2`, hub `k = 1`).** -/
theorem concrete_P3_hub_theorem (E : Set (Ω 3)) (hEm : MeasurableSet[H_meas pathP3 pathP3Strat] E)
    (h_indiff : ∀ j : Fin 3, ∀ᵐ ω ∂(gameLaw symLaw0),
      ω ∈ E → (gameLaw symLaw0)[indS | F_inf pathP3 pathP3Strat j] ω = (1 / 2 : ℝ)) :
    gameLaw symLaw0 E = 0 := by
  have : IsProbabilityMeasure symLaw0 := isProb_symLaw0
  exact hub_no_limit_indifference (by norm_num) pathP3 pathP3Strat pathP3Strat_meas 1 pathP3_hub
    symLaw0 symLaw0_noAtoms symLaw0_exp1 E hEm h_indiff

#print axioms hub_no_limit_indifference
#print axioms concrete_P3_hub_theorem

end MSTHubTheorem
