import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
namespace MSRI

/-! ## The market scoring rule game without discounting (Ostrovsky 2012, Sections 2.2 and A.2.1, β = 1);
the set `Y` of allowed predictions is any subset of the line, an interval for instance -/

structure Game (n : ℕ) (Ω S : Type) where
  P : Ω → ℝ
  sig : Fin n → Ω → S
  X : Ω → ℝ
  y0 : ℝ
  Y : Set ℝ
  s : ℝ → ℝ → ℝ

/-- A history: the predictions made so far, the newest first, followed by `y0` for ever. So `h 0` is the standing price. -/
abbrev Hist := ℕ → ℝ
def cons (y : ℝ) (h : Hist) : Hist := fun k => Nat.casesOn k y h
def tail (h : Hist) : Hist := fun k => h (k+1)
/-- traders move in turn -/
def mover (n : ℕ) [NeZero n] (t : ℕ) : Fin n := Fin.ofNat n t

/-- law of the history after `t` moves, when move `t` is drawn from `κ t` given the history -/
noncomputable def law (y0 : ℝ) (κ : ℕ → Kernel Hist ℝ) : ℕ → Measure Hist
  | 0 => Measure.dirac fun _ => y0
  | t+1 => ((law y0 κ t) ⊗ₘ κ t).map fun q => cons q.2 q.1
/-- what trader `i` has been paid in `t` moves when the security is worth `x` -/
def gain (n : ℕ) [NeZero n] (s : ℝ → ℝ → ℝ) (i : Fin n) (x : ℝ) : ℕ → Hist → ℝ
  | 0, _ => 0
  | t+1, h => gain n s i x t (tail h) + if mover n t = i then s (h 0) x - s (h 1) x else 0

section game
variable {n : ℕ} [NeZero n] {Ω S : Type} [Fintype Ω] (G : Game n Ω S)
/-- a behaviour strategy: after every signal and history, measurably, a probability on `Y` -/
def Game.IsStrategy (τ : S → ℕ → Kernel Hist ℝ) : Prop :=
  ∀ a t, IsMarkovKernel (τ a t) ∧ ∀ h, ∀ᵐ y ∂(τ a t h), y ∈ G.Y
/-- expected payment of trader `i` over the first `t` moves -/
noncomputable def Game.U (σ : Fin n → S → ℕ → Kernel Hist ℝ) (i : Fin n) (t : ℕ) : ℝ :=
  ∑ ω, G.P ω * ∫ h, gain n G.s i (G.X ω) t h ∂(law G.y0 (fun t => σ (mover n t) (G.sig (mover n t) ω) t) t)
/-- Nash equilibrium for β = 1, (6) and (7) of the paper -/
def Game.IsNash (σ : Fin n → S → ℕ → Kernel Hist ℝ) : Prop :=
  (∀ i, G.IsStrategy (σ i)) ∧ ∀ i, ∃ L, Tendsto (G.U σ i) atTop (𝓝 L) ∧
    ∀ τ, G.IsStrategy τ → ∀ L', Tendsto (G.U (Function.update σ i τ) i) atTop (𝓝 L') → L' ≤ L
end game

/-! ## Laws -/
lemma meas_cons : Measurable fun q : Hist × ℝ => cons q.2 q.1 := by
  refine measurable_pi_iff.mpr fun k => ?_
  cases k with
  | zero => exact measurable_snd
  | succ k => exact (measurable_pi_apply k).comp measurable_fst
lemma meas_tail : Measurable tail := measurable_pi_iff.mpr fun k => measurable_pi_apply (k+1)
@[simp] lemma tail_cons (y : ℝ) (h : Hist) : tail (cons y h) = h := rfl
@[simp] lemma cons_zero (y : ℝ) (h : Hist) : cons y h 0 = y := rfl
@[simp] lemma cons_one (y : ℝ) (h : Hist) : cons y h 1 = h 0 := rfl

/-- all predictions, and the first price, lie in Y -/
def Good (Y : Set ℝ) (h : Hist) : Prop := ∀ k, h k ∈ Y
/-- moves are probabilities on Y -/
def Prob (Y : Set ℝ) (κ : ℕ → Kernel Hist ℝ) : Prop := ∀ t, IsMarkovKernel (κ t) ∧ ∀ h, ∀ᵐ y ∂(κ t h), y ∈ Y

/-- measurable, and bounded along good histories -/
structure Nice (Y : Set ℝ) (f : Hist → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, ∀ h, Good Y h → |f h| ≤ C

section nice
variable {Y : Set ℝ} {f g : Hist → ℝ}
lemma Nice.const (c : ℝ) : Nice Y fun _ => c := ⟨measurable_const, |c|, fun _ _ => le_rfl⟩
lemma Nice.add (hf : Nice Y f) (hg : Nice Y g) : Nice Y fun h => f h + g h := by
  obtain ⟨C, hC⟩ := hf.bdd; obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, C+D, fun h H => (abs_add_le _ _).trans (add_le_add (hC h H) (hD h H))⟩
lemma Nice.mul (hf : Nice Y f) (hg : Nice Y g) : Nice Y fun h => f h * g h := by
  obtain ⟨C, hC⟩ := hf.bdd; obtain ⟨D, hD⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, C*D, fun h H => ?_⟩
  rw [abs_mul]; exact mul_le_mul (hC h H) (hD h H) (abs_nonneg _) ((abs_nonneg _).trans (hC h H))
lemma Nice.sub (hf : Nice Y f) (hg : Nice Y g) : Nice Y fun h => f h - g h := by
  have := hf.add ((Nice.const (-1)).mul hg); simpa [sub_eq_add_neg] using this
lemma Nice.sq (hf : Nice Y f) : Nice Y fun h => f h ^ 2 := by simpa [_root_.sq] using hf.mul hf
lemma Nice.ite {A : Hist → Prop} [DecidablePred A] (hA : MeasurableSet {h | A h}) (hf : Nice Y f) (hg : Nice Y g) :
    Nice Y fun h => if A h then f h else g h := by
  obtain ⟨C, hC⟩ := hf.bdd; obtain ⟨D, hD⟩ := hg.bdd
  refine ⟨Measurable.ite hA hf.meas hg.meas, max C D, fun h H => ?_⟩
  by_cases hh : A h
  · simp only [hh, if_true]; exact (hC h H).trans (le_max_left _ _)
  · simp only [hh, if_false]; exact (hD h H).trans (le_max_right _ _)
lemma Nice.tail (hf : Nice Y f) : Nice Y fun h => f (tail h) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.comp meas_tail, C, fun h H => hC _ fun k => H (k+1)⟩
lemma Nice.coord {R : ℝ} (hR : ∀ y ∈ Y, |y| ≤ R) (k : ℕ) : Nice Y fun h => h k :=
  ⟨measurable_pi_apply k, R, fun h H => hR _ (H k)⟩
end nice

section laws
variable {Y : Set ℝ} {y0 : ℝ} {κ κ' : ℕ → Kernel Hist ℝ}

lemma law_congr {t : ℕ} (h : ∀ s < t, κ s = κ' s) : law y0 κ t = law y0 κ' t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [law]; rw [ih fun s hs => h s (by omega), h t (by omega)]
lemma law_prob (hκ : Prob Y κ) (t : ℕ) : IsProbabilityMeasure (law y0 κ t) := by
  induction t with
  | zero => simp only [law]; infer_instance
  | succ t ih =>
    have := (hκ t).1
    constructor
    simp only [law]; rw [Measure.map_apply meas_cons MeasurableSet.univ, Set.preimage_univ, measure_univ]
lemma good_meas (hY : MeasurableSet Y) : MeasurableSet {h | Good Y h} := by
  have : {h | Good Y h} = ⋂ k, (fun h : Hist => h k) ⁻¹' Y := by ext h; simp [Good]
  rw [this]; exact MeasurableSet.iInter fun k => measurable_pi_apply k hY
lemma law_good (hY : MeasurableSet Y) (h0 : y0 ∈ Y) (hκ : Prob Y κ) (t : ℕ) : ∀ᵐ h ∂(law y0 κ t), Good Y h := by
  induction t with
  | zero => simp only [law]; exact (ae_dirac_iff (good_meas hY)).mpr fun _ => h0
  | succ t ih =>
    have := (hκ t).1; have := law_prob (y0 := y0) hκ t
    simp only [law]
    rw [ae_map_iff meas_cons.aemeasurable (good_meas hY)]
    refine (Measure.ae_compProd_iff (meas_cons (good_meas hY))).mpr ?_
    filter_upwards [ih] with h hh
    filter_upwards [(hκ t).2 h] with y hy
    intro k; cases k with
    | zero => exact hy
    | succ k => exact hh k
lemma Nice.int {f : Hist → ℝ} (hf : Nice Y f) (hY : MeasurableSet Y) (h0 : y0 ∈ Y) (hκ : Prob Y κ) (t : ℕ) :
    Integrable f (law y0 κ t) := by
  have := law_prob (y0 := y0) hκ t
  obtain ⟨C, hC⟩ := hf.bdd
  refine Integrable.of_bound hf.meas.aestronglyMeasurable C ?_
  filter_upwards [law_good hY h0 hκ t] with h hh using hC h hh
/-- one more move -/
lemma law_step {f : Hist → ℝ} (hf : Nice Y f) (hY : MeasurableSet Y) (h0 : y0 ∈ Y) (hκ : Prob Y κ) (t : ℕ) :
    ∫ h, f h ∂(law y0 κ (t+1)) = ∫ h, ∫ y, f (cons y h) ∂(κ t h) ∂(law y0 κ t) := by
  have := (hκ t).1; have := law_prob (y0 := y0) hκ t
  have hi := hf.int hY h0 hκ (t+1)
  simp only [law] at hi ⊢
  rw [integrable_map_measure hf.meas.aestronglyMeasurable meas_cons.aemeasurable] at hi
  have hi' : Integrable (fun q : Hist × ℝ => f (cons q.2 q.1)) ((law y0 κ t) ⊗ₘ κ t) := hi
  rw [integral_map meas_cons.aemeasurable hf.meas.aestronglyMeasurable, Measure.integral_compProd hi']
lemma law_tail {f : Hist → ℝ} (hf : Nice Y f) (hY : MeasurableSet Y) (h0 : y0 ∈ Y) (hκ : Prob Y κ) (t : ℕ) :
    ∫ h, f (tail h) ∂(law y0 κ (t+1)) = ∫ h, f h ∂(law y0 κ t) := by
  have := (hκ t).1
  rw [law_step hf.tail hY h0 hκ]; simp
/-- a move that is a function of the history -/
lemma law_det {f : Hist → ℝ} (hf : Nice Y f) (hY : MeasurableSet Y) (h0 : y0 ∈ Y) (hκ : Prob Y κ) {t : ℕ} {g : Hist → ℝ}
    (hg : Measurable g) (h : κ t = Kernel.deterministic g hg) :
    ∫ h, f h ∂(law y0 κ (t+1)) = ∫ h, f (cons (g h) h) ∂(law y0 κ t) := by
  rw [law_step hf hY h0 hκ, h]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have : Measurable fun y => f (cons y k) := hf.meas.comp (meas_cons.comp (measurable_const.prodMk measurable_id))
  show ∫ y, f (cons y k) ∂(Kernel.deterministic g hg k) = _
  rw [Kernel.deterministic_apply, integral_dirac' _ _ this.stronglyMeasurable]
end laws

/-! ## The market: three traders, X = a₁a₂a₃, quadratic rule, first price 1/4 -/
open Finset
abbrev St := Fin 3 → Bool
noncomputable def Xv (ω : St) : ℝ := if ∀ i, ω i = true then 1 else 0
/-- signals fair and independent; the value is 1 if all three signals are 1, else 0 -/
noncomputable def G3 (Y : Set ℝ) : Game 3 St Bool where
  P := fun _ => 1/8
  sig := fun i ω => ω i
  X := Xv
  y0 := 1/4
  Y := Y
  s := fun y x => -(x-y)^2
def top : St := fun _ => true
noncomputable abbrev g3 (i : Fin 3) (x : ℝ) (t : ℕ) : Hist → ℝ := gain 3 (fun y x => -(x-y)^2) i x t
abbrev Prof := Fin 3 → Bool → ℕ → Kernel Hist ℝ
/-- the moves in state ω -/
def mv (σ : Prof) (ω : St) (t : ℕ) : Kernel Hist ℝ := σ (mover 3 t) (ω (mover 3 t)) t
/-- expectation in state ω after t moves -/
noncomputable def E (σ : Prof) (ω : St) (t : ℕ) (f : Hist → ℝ) : ℝ := ∫ h, f h ∂(law (1/4) (mv σ ω) t)

lemma X_top : Xv top = 1 := by simp [Xv, top]
lemma X_of_ne {ω : St} (h : ω ≠ top) : Xv ω = 0 := by
  unfold Xv; rw [if_neg]; intro H; exact h (funext H)
lemma X_of_false {ω : St} {i : Fin 3} (h : ω i = false) : Xv ω = 0 :=
  X_of_ne fun e => by rw [e] at h; simp [top] at h

/-- the payments together telescope -/
lemma gain_sum (x : ℝ) (t : ℕ) (h : Hist) : ∑ i, g3 i x t h = (x - h t)^2 - (x - h 0)^2 := by
  induction t generalizing h with
  | zero => simp [gain]
  | succ t ih =>
    have := ih (tail h)
    simp only [gain, sum_add_distrib] at this ⊢
    rw [this]; simp only [sum_ite_eq, mem_univ, if_true]; simp only [tail]; ring
def Late (Y : Set ℝ) (σ : Prof) (L : Fin 3 → ℝ) (e : ℝ) (t : ℕ) : Prop := ∀ i, |(G3 Y).U σ i t - L i| ≤ e
def Opt (Y : Set ℝ) (σ : Prof) (L : Fin 3 → ℝ) : Prop :=
  ∀ i τ, (G3 Y).IsStrategy τ → ∀ L', Tendsto ((G3 Y).U (Function.update σ i τ) i) atTop (𝓝 L') → L' ≤ L i

noncomputable def hold (Y : Set ℝ) (h : Hist) : ℝ := by classical exact if h 0 ∈ Y then h 0 else 1/4
lemma hold_meas {Y : Set ℝ} (hY : MeasurableSet Y) : Measurable (hold Y) := by
  classical exact Measurable.ite (measurable_pi_apply 0 hY) (measurable_pi_apply 0) measurable_const
lemma hold_mem {Y : Set ℝ} (h4 : (1/4:ℝ) ∈ Y) (h : Hist) : hold Y h ∈ Y := by unfold hold; split_ifs <;> assumption
lemma hold_eq {Y : Set ℝ} {h : Hist} (H : Good Y h) : hold Y h = h 0 := by unfold hold; rw [if_pos (H 0)]

/-- play `base`, at move `T` predict `g`, then hold -/
noncomputable def dev {Y : Set ℝ} (hY : MeasurableSet Y) (base : Bool → ℕ → Kernel Hist ℝ) (T : ℕ) (g : Bool → Hist → ℝ)
    (hg : ∀ a, Measurable (g a)) : Bool → ℕ → Kernel Hist ℝ := fun a t =>
  if t < T then base a t else if t = T then Kernel.deterministic (g a) (hg a) else Kernel.deterministic (hold Y) (hold_meas hY)

section proof
variable {Y : Set ℝ} {σ : Prof} {R : ℝ}
lemma det_ok {g : Hist → ℝ} (hg : Measurable g) (h : ∀ k, g k ∈ Y) :
    IsMarkovKernel (Kernel.deterministic g hg) ∧ ∀ k, ∀ᵐ y ∂(Kernel.deterministic g hg k), y ∈ Y := by
  refine ⟨inferInstance, fun k => ?_⟩
  rw [Kernel.deterministic_apply, ae_dirac_eq]; exact h k

variable (hY : MeasurableSet Y) (hR : ∀ y ∈ Y, |y| ≤ R) (h4 : (1/4:ℝ) ∈ Y)
include hY h4 in
lemma dev_strat {base : Bool → ℕ → Kernel Hist ℝ} (hb : (G3 Y).IsStrategy base) (T : ℕ) {g : Bool → Hist → ℝ}
    (hg : ∀ a, Measurable (g a)) (hm : ∀ a h, g a h ∈ Y) : (G3 Y).IsStrategy (dev hY base T g hg) := by
  intro a t; unfold dev
  split_ifs
  · exact hb a t
  · exact det_ok _ (hm a)
  · exact det_ok _ (hold_mem h4)
include hR in
lemma gain_nice (i : Fin 3) (x : ℝ) (t : ℕ) : Nice Y (g3 i x t) := by
  induction t with
  | zero => exact Nice.const 0
  | succ t ih =>
    have c : ∀ k, Nice Y fun h : Hist => (x - h k)^2 := fun k => ((Nice.const x).sub (Nice.coord hR k)).sq
    by_cases hm : mover 3 t = i
    · have : g3 i x (t+1) = fun h => g3 i x t (tail h) + ((x - h 1)^2 - (x - h 0)^2) := by
        ext h; simp only [g3, gain, hm, if_true]; ring
      rw [this]; exact ih.tail.add ((c 1).sub (c 0))
    · have : g3 i x (t+1) = fun h => g3 i x t (tail h) := by ext h; simp only [g3, gain, hm, if_false, add_zero]
      rw [this]; exact ih.tail

include hY hR h4 in
lemma gain_hold {κ : ℕ → Kernel Hist ℝ} (hκ : Prob Y κ) {i : Fin 3} {T : ℕ}
    (hh : ∀ t, T ≤ t → mover 3 t = i → κ t = Kernel.deterministic (hold Y) (hold_meas hY)) (x : ℝ) {t : ℕ} (ht : T ≤ t) :
    ∫ h, g3 i x t h ∂(law (1/4) κ t) = ∫ h, g3 i x T h ∂(law (1/4) κ T) := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih]
    by_cases hm : mover 3 t = i
    · rw [law_det (gain_nice hR i x (t+1)) hY h4 hκ _ (hh t ht hm)]
      refine integral_congr_ae ?_
      filter_upwards [law_good hY h4 hκ t] with h H
      simp only [g3, gain, hm, if_true, tail_cons, cons_zero, cons_one, hold_eq H]; ring
    · rw [← law_tail (gain_nice hR i x t) hY h4 hκ]
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      simp only [g3, gain, hm, if_false, add_zero]

variable (hσ : ∀ i, (G3 Y).IsStrategy (σ i)) {L : Fin 3 → ℝ} (hO : Opt Y σ L)
include hσ in
lemma pP (ω : St) : Prob Y (mv σ ω) := fun t => hσ _ _ t
lemma U_eq (i : Fin 3) (t : ℕ) : 8 * (G3 Y).U σ i t = ∑ ω, E σ ω t (g3 i (Xv ω) t) := by
  unfold Game.U; rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_
  show 8 * (1/8 * _) = _
  rw [← mul_assoc]; norm_num; rfl
include hY hσ h4 in
lemma E_congr (ω : St) {t : ℕ} {f g : Hist → ℝ} (h : ∀ h, Good Y h → f h = g h) : E σ ω t f = E σ ω t g := by
  refine integral_congr_ae ?_
  filter_upwards [law_good hY h4 (pP hσ ω) t] with k H using h k H
include hY hσ h4 in
lemma E_add (ω : St) (t : ℕ) {f g : Hist → ℝ} (hf : Nice Y f) (hg : Nice Y g) :
    E σ ω t (fun h => f h + g h) = E σ ω t f + E σ ω t g :=
  integral_add (hf.int hY h4 (pP hσ ω) t) (hg.int hY h4 (pP hσ ω) t)
lemma E_mul (ω : St) (t : ℕ) (c : ℝ) (f : Hist → ℝ) : E σ ω t (fun h => c * f h) = c * E σ ω t f := integral_const_mul _ _
include hY hσ h4 in
lemma E_monoG (ω : St) {t : ℕ} {f g : Hist → ℝ} (hf : Nice Y f) (hg : Nice Y g) (h : ∀ h, Good Y h → f h ≤ g h) :
    E σ ω t f ≤ E σ ω t g := by
  refine integral_mono_ae (hf.int hY h4 (pP hσ ω) t) (hg.int hY h4 (pP hσ ω) t) ?_
  filter_upwards [law_good hY h4 (pP hσ ω) t] with k H using h k H
include hY hσ h4 in
lemma E_mono (ω : St) {t : ℕ} {f g : Hist → ℝ} (hf : Nice Y f) (hg : Nice Y g) (h : ∀ h, f h ≤ g h) :
    E σ ω t f ≤ E σ ω t g := E_monoG hY h4 hσ ω hf hg fun k _ => h k
include hσ in
lemma E_const (ω : St) (t : ℕ) (c : ℝ) : E σ ω t (fun _ => c) = c := by
  have := law_prob (y0 := 1/4) (pP hσ ω) t
  show ∫ _, c ∂_ = c
  rw [integral_const, probReal_univ, one_smul]
include hY hσ h4 in
lemma E_tail (ω : St) (t : ℕ) {f : Hist → ℝ} (hf : Nice Y f) : E σ ω (t+1) (fun h => f (tail h)) = E σ ω t f :=
  law_tail hf hY h4 (pP hσ ω) t

include hY hR h4 hσ hO

/-- value of a deviation -/
lemma opt_dev {i : Fin 3} {base : Bool → ℕ → Kernel Hist ℝ} (hb : (G3 Y).IsStrategy base) {T : ℕ} (hT : mover 3 T = i)
    {g : Bool → Hist → ℝ} (hg : ∀ a, Measurable (g a)) (hm : ∀ a h, g a h ∈ Y) :
    ∑ ω, E (Function.update σ i base) ω T (fun h => g3 i (Xv ω) T h + ((Xv ω - h 0)^2 - (Xv ω - g (ω i) h)^2)) ≤ 8 * L i := by
  have hd := dev_strat hY h4 hb T hg hm
  have hall : ∀ j, (G3 Y).IsStrategy (Function.update σ i (dev hY base T g hg) j) := fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hd
    · simpa [hj] using hσ j
  have val : ∀ t, T + 1 ≤ t → 8 * (G3 Y).U (Function.update σ i (dev hY base T g hg)) i t =
      ∑ ω, E (Function.update σ i base) ω T (fun h => g3 i (Xv ω) T h + ((Xv ω - h 0)^2 - (Xv ω - g (ω i) h)^2)) := fun t ht => by
    rw [U_eq]
    refine sum_congr rfl fun ω _ => ?_
    unfold E
    have hP := pP hall ω
    rw [gain_hold hY hR h4 (T := T+1) hP (fun s hs hms => ?_) _ ht,
      law_det (gain_nice hR i _ (T+1)) hY h4 hP (hg (ω i)) (by simp [mv, hT, dev]),
      law_congr (κ' := mv (Function.update σ i base) ω) (fun s hs => ?_)]
    · refine integral_congr_ae (ae_of_all _ fun h => ?_)
      simp only [g3, gain, hT, if_true, tail_cons, cons_zero, cons_one]; ring
    · by_cases hj : mover 3 s = i
      · simp [mv, hj, dev, hs]
      · simp [mv, hj]
    · simp [mv, hms, dev, show ¬ s < T by omega, show ¬ s = T by omega]
  have h := hO i _ hd ((∑ ω, E (Function.update σ i base) ω T (fun h => g3 i (Xv ω) T h + ((Xv ω - h 0)^2 - (Xv ω - g (ω i) h)^2)))/8)
    (tendsto_atTop_of_eventually_const (i₀ := T+1) fun t ht => by rw [← val t ht]; ring)
  linarith

omit hO hσ h4 in
lemma sq_nice (x : ℝ) (k : ℕ) : Nice Y fun h : Hist => (x - h k)^2 := ((Nice.const x).sub (Nice.coord hR k)).sq
omit hO hσ h4 in
lemma p2_nice (k : ℕ) : Nice Y fun h : Hist => (h k)^2 := (Nice.coord hR k).sq
omit hO hσ in
lemma hold_nice : Nice Y (hold Y) := by
  classical exact Nice.ite (measurable_pi_apply 0 hY) (Nice.coord hR 0) (Nice.const _)

/-! ### Step 1: late gains are small -/
lemma late_gain {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {g : Bool → Hist → ℝ} (hg : ∀ a, Nice Y (g a)) (hm : ∀ a h, g a h ∈ Y) :
    ∑ ω, E σ ω T (fun h => (Xv ω - h 0)^2 - (Xv ω - g (ω (mover 3 T)) h)^2) ≤ 8*e := by
  have h := opt_dev hY hR h4 hσ hO (T := T) (i := mover 3 T) (hσ (mover 3 T)) rfl (fun a => (hg a).meas) hm
  rw [Function.update_eq_self] at h
  have e1 : ∀ ω, E σ ω T (fun h => g3 (mover 3 T) (Xv ω) T h + ((Xv ω - h 0)^2 - (Xv ω - g (ω (mover 3 T)) h)^2)) =
    E σ ω T (g3 (mover 3 T) (Xv ω) T) + E σ ω T (fun h => (Xv ω - h 0)^2 - (Xv ω - g (ω (mover 3 T)) h)^2) := fun ω =>
      E_add hY h4 hσ ω T (gain_nice hR _ _ _) ((sq_nice hY hR _ 0).sub ((Nice.const _).sub (hg _)).sq)
  simp_rw [e1, sum_add_distrib] at h
  rw [← U_eq] at h
  have := (abs_le.mp (hl (mover 3 T))).1; linarith

lemma late_zero (h0 : (0:ℝ) ∈ Y) {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {ω : St} (hω : ω (mover 3 T) = false) :
    E σ ω T (fun h => h 0 ^2) ≤ 8*e := by
  have hn : ∀ a : Bool, Nice Y (fun h => if a = true then hold Y h else 0) := fun a => by
    cases a
    · simpa using Nice.const 0
    · simpa using hold_nice hY hR h4
  have h := late_gain hY hR h4 hσ hO hl (g := fun a h => if a = true then hold Y h else 0) hn
    (fun a h => by cases a <;> simp [h0, hold_mem h4])
  refine le_trans ?_ h
  have nn : ∀ ω' : St, 0 ≤ E σ ω' T (fun h => (Xv ω' - h 0)^2 - (Xv ω' - (if ω' (mover 3 T) = true then hold Y h else 0))^2) := fun ω' => by
    refine (E_const hσ ω' T 0).symm.le.trans (E_monoG hY h4 hσ ω' (Nice.const _)
      ((sq_nice hY hR _ 0).sub ((Nice.const _).sub (hn _)).sq) fun h hv => ?_)
    cases hb : ω' (mover 3 T)
    · rw [X_of_false hb]; simp only [Bool.false_eq_true, if_false]; nlinarith [sq_nonneg (h 0)]
    · simp [hold_eq hv]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun ω' _ => nn ω') (mem_univ ω))
  refine congrArg (E σ ω T) (funext fun h => ?_); rw [hω, X_of_false hω]; simp

lemma late_one {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) (A : Hist → Prop) [DecidablePred A] (hA : MeasurableSet {h | A h})
    {γ : ℝ} (hγ : γ ∈ Y) {c : ℝ}
    (hc : ∀ ω, ω ≠ top → ω (mover 3 T) = true → -c ≤ E σ ω T (fun h => if A h then h 0^2 - γ^2 else 0)) (hc0 : 0 ≤ c) :
    E σ top T (fun h => if A h then (1 - h 0)^2 - (1-γ)^2 else 0) ≤ 7*c + 8*e := by
  have hn : ∀ a : Bool, Nice Y (fun h => if a = true ∧ A h then γ else hold Y h) := fun a => by
    cases a
    · simpa using hold_nice hY hR h4
    · simpa using Nice.ite hA (Nice.const γ) (hold_nice hY hR h4)
  have h := late_gain hY hR h4 hσ hO hl (g := fun a h => if a = true ∧ A h then γ else hold Y h) hn
    (fun a h => by by_cases H : a = true ∧ A h <;> simp [H, hγ, hold_mem h4])
  rw [← add_sum_erase univ _ (mem_univ top)] at h
  have e1 : E σ top T (fun h => (Xv top - h 0)^2 - (Xv top - (if top (mover 3 T) = true ∧ A h then γ else hold Y h))^2)
      = E σ top T (fun h => if A h then (1 - h 0)^2 - (1-γ)^2 else 0) := by
    refine E_congr hY h4 hσ _ fun h hv => ?_
    rw [X_top, hold_eq hv]; by_cases H : A h <;> simp [H, top]
  have e2 : -(7*c) ≤ ∑ ω ∈ univ.erase top, E σ ω T (fun h => (Xv ω - h 0)^2 - (Xv ω - (if ω (mover 3 T) = true ∧ A h then γ else hold Y h))^2) := by
    have : ∑ ω ∈ univ.erase top, (-c) = -(7*c) := by
      rw [sum_const, card_erase_of_mem (mem_univ _)]; simp
    rw [← this]
    refine sum_le_sum fun ω hω => ?_
    have hne := ne_of_mem_erase hω
    cases hb : ω (mover 3 T)
    · have : E σ ω T (fun h => (Xv ω - h 0)^2 - (Xv ω - (if false = true ∧ A h then γ else hold Y h))^2) = 0 := by
        refine (E_congr hY h4 hσ _ fun h hv => ?_).trans (E_const hσ ω T 0)
        simp [hold_eq hv]
      rw [this]; linarith
    · refine (hc ω hne hb).trans (le_of_eq (E_congr hY h4 hσ _ fun h hv => ?_))
      rw [X_of_ne hne, hold_eq hv]; by_cases H : A h <;> simp [H]
  rw [e1] at h; linarith

/-! ### Step 2: late prices in state 111 -/
noncomputable def low (h : Hist) : ℝ := by classical exact if h 0 < 1/400 then 1 else 0
noncomputable def high (h : Hist) : ℝ := by classical exact if h 0 < 1/400 then 0 else 1
omit hY hR h4 hσ hO in
lemma lt_meas (k : ℕ) : MeasurableSet {h : Hist | h k < 1/400} := measurableSet_lt (measurable_pi_apply k) measurable_const
omit hY hR h4 hσ hO in
lemma low_nice : Nice Y low := by classical exact Nice.ite (lt_meas 0) (Nice.const 1) (Nice.const 0)
omit hY hR h4 hσ hO in
lemma high_nice : Nice Y high := by classical exact Nice.ite (lt_meas 0) (Nice.const 0) (Nice.const 1)
omit hY hR h4 hσ hO in
lemma c_mul_nice {f : Hist → ℝ} (c : ℝ) (hf : Nice Y f) : Nice Y fun h => c * f h := (Nice.const c).mul hf

lemma low_top (hd : (1/200:ℝ) ∈ Y) {e : ℝ} (he : 8*e ≤ 1/1000000) {T : ℕ} (hl : Late Y σ L e T) :
    E σ top T low ≤ 9/250 := by
  classical
  have h := late_one hY hR h4 hσ hO hl (fun h => h 0 < 1/400) (lt_meas 0) hd (c := 1/40000) (fun ω _ _ => by
    refine (E_const hσ ω T (-(1/40000))).symm.le.trans (E_mono hY h4 hσ ω (Nice.const _)
      (Nice.ite (lt_meas 0) ((p2_nice hY hR 0).sub (Nice.const _)) (Nice.const 0)) fun h => ?_)
    split_ifs
    · nlinarith [sq_nonneg (h 0)]
    · norm_num) (by norm_num)
  have h2 : E σ top T (fun h => 797/160000 * low h) ≤ E σ top T (fun h => if h 0 < 1/400 then (1 - h 0)^2 - (1-1/200)^2 else 0) := by
    refine E_mono hY h4 hσ top (c_mul_nice _ low_nice)
      (Nice.ite (lt_meas 0) ((sq_nice hY hR 1 0).sub (Nice.const _)) (Nice.const 0)) fun h => ?_
    unfold low; split_ifs with H
    · nlinarith
    · norm_num
  rw [E_mul] at h2; linarith

lemma high_zero (h0 : (0:ℝ) ∈ Y) {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {ω : St} (hω : ω (mover 3 T) = false) :
    E σ ω T high ≤ 1280000*e := by
  have h := late_zero hY hR h4 hσ hO h0 hl hω
  have h2 : E σ ω T (fun h => 1/160000 * high h) ≤ E σ ω T (fun h => h 0 ^2) := by
    refine E_mono hY h4 hσ ω (c_mul_nice _ high_nice) (p2_nice hY hR 0) fun h => ?_
    unfold high; split_ifs with H
    · nlinarith [sq_nonneg (h 0)]
    · have := not_lt.mp H; nlinarith
  rw [E_mul] at h2; linarith

omit hY hR h4 hσ hO in
lemma movers (T : ℕ) (j : Fin 3) : mover 3 T = j ∨ mover 3 (T+1) = j ∨ mover 3 (T+2) = j := by
  simp only [mover, Fin.ext_iff, Fin.val_ofNat]; omega

lemma near_one (h0 : (0:ℝ) ∈ Y) (hd : (1/200:ℝ) ∈ Y) (h1 : (1:ℝ) ∈ Y) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1/10000000000) {T : ℕ}
    (l0 : Late Y σ L e T) (l1 : Late Y σ L e (T+1)) (l2 : Late Y σ L e (T+2)) :
    79/100 ≤ E σ top (T+2) (fun h => h 0 ^2) := by
  classical
  let A : Hist → Prop := fun h => ¬ h 0 < 1/400 ∧ ¬ h 1 < 1/400 ∧ ¬ h 2 < 1/400
  have hA : MeasurableSet {h | A h} := (lt_meas 0).compl.inter ((lt_meas 1).compl.inter (lt_meas 2).compl)
  have hn : ∀ h, 0 ≤ high h := fun h => by unfold high; split_ifs <;> norm_num
  have h := late_one hY hR h4 hσ hO l2 A hA h1 (c := 1280000*e) (fun ω hne _ => by
    obtain ⟨j, hj⟩ : ∃ j, ω j = false := by
      by_contra H; push Not at H; exact hne (funext fun j => by simpa [top] using H j)
    have key : ∀ F : Hist → ℝ, Nice Y F → (∀ h, A h → F h = 1) → (∀ h, 0 ≤ F h) → E σ ω (T+2) F ≤ 1280000*e →
        -(1280000*e) ≤ E σ ω (T+2) (fun h => if A h then h 0^2 - 1^2 else 0) := fun F nF f1 f0 hF => by
      have : E σ ω (T+2) (fun h => (-1) * F h) ≤ E σ ω (T+2) (fun h => if A h then h 0^2 - 1^2 else 0) := by
        refine E_mono hY h4 hσ ω (c_mul_nice _ nF) (Nice.ite hA ((p2_nice hY hR 0).sub (Nice.const _)) (Nice.const 0)) fun h => ?_
        split_ifs with H
        · rw [f1 h H]; nlinarith [sq_nonneg (h 0)]
        · linarith [f0 h]
      rw [E_mul] at this; linarith
    rcases movers T j with m | m | m
    · refine key (fun h => high (tail (tail h))) high_nice.tail.tail (fun h H => by unfold high; exact if_neg H.2.2) (fun h => hn _) ?_
      rw [E_tail hY h4 hσ ω (T+1) (f := fun h => high (tail h)) high_nice.tail, E_tail hY h4 hσ ω T high_nice]
      exact high_zero hY hR h4 hσ hO h0 l0 (by rw [m]; exact hj)
    · refine key (fun h => high (tail h)) high_nice.tail (fun h H => by unfold high; exact if_neg H.2.1) (fun h => hn _) ?_
      rw [E_tail hY h4 hσ ω (T+1) high_nice]
      exact high_zero hY hR h4 hσ hO h0 l1 (by rw [m]; exact hj)
    · exact key high high_nice (fun h H => by unfold high; exact if_neg H.1) hn (high_zero hY hR h4 hσ hO h0 l2 (by rw [m]; exact hj)))
    (by positivity)
  have he8 : 8*e ≤ 1/1000000 := by linarith
  have b0 := low_top hY hR h4 hσ hO hd he8 l0
  have b1 := low_top hY hR h4 hσ hO hd he8 l1
  have b2 := low_top hY hR h4 hσ hO hd he8 l2
  rw [← E_tail hY h4 hσ top T low_nice, ← E_tail hY h4 hσ top (T+1) (f := fun h => low (tail h)) low_nice.tail] at b0
  rw [← E_tail hY h4 hσ top (T+1) low_nice] at b1
  have nA : Nice Y (fun h => if A h then (1 - h 0)^2 - (1-1)^2 else 0) :=
    Nice.ite hA ((sq_nice hY hR 1 0).sub (Nice.const _)) (Nice.const 0)
  have n3 : Nice Y (fun h => low (tail h) + low (tail (tail h))) := low_nice.tail.add low_nice.tail.tail
  have n4 : Nice Y (fun h => low h + (low (tail h) + low (tail (tail h)))) := low_nice.add n3
  have m : E σ top (T+2) (fun h => 9/10 + ((-10) * (if A h then (1 - h 0)^2 - (1-1)^2 else 0) +
      (-(9/10)) * (low h + (low (tail h) + low (tail (tail h)))))) ≤ E σ top (T+2) (fun h => h 0 ^2) := by
    refine E_mono hY h4 hσ top ((Nice.const _).add ((c_mul_nice _ nA).add (c_mul_nice _ n4))) (p2_nice hY hR 0) fun h => ?_
    have ln : ∀ h, 0 ≤ low h := fun h => by unfold low; split_ifs <;> norm_num
    have n0 := ln h; have n1 := ln (tail h); have n2 := ln (tail (tail h))
    split_ifs with H
    · nlinarith [sq_nonneg (11*(1 - h 0) - 1), sq_nonneg (h 0)]
    · have : 1 ≤ low h + (low (tail h) + low (tail (tail h))) := by
        by_cases H0 : h 0 < 1/400
        · have : low h = 1 := if_pos H0
          linarith
        by_cases H1 : h 1 < 1/400
        · have : low (tail h) = 1 := if_pos H1
          linarith
        by_cases H2 : h 2 < 1/400
        · have : low (tail (tail h)) = 1 := if_pos H2
          linarith
        exact absurd ⟨H0, H1, H2⟩ H
      nlinarith [sq_nonneg (h 0)]
  rw [E_add hY h4 hσ _ _ (Nice.const _) ((c_mul_nice _ nA).add (c_mul_nice _ n4)), E_add hY h4 hσ _ _ (c_mul_nice _ nA) (c_mul_nice _ n4),
    E_const hσ, E_mul, E_mul, E_add hY h4 hσ _ _ low_nice n3, E_add hY h4 hσ _ _ low_nice.tail low_nice.tail.tail] at m
  linarith

/-! ### Step 3: imitation -/
omit hY hR h4 hσ hO in
lemma split (i : Fin 3) (F : St → ℝ) : ∑ ω, F ω = ∑ ω with ω i = true, F ω + ∑ ω with ω i = true, F (Function.update ω i false) := by
  rw [← sum_filter_add_sum_filter_not univ (fun ω : St => ω i = true)]
  congr 1
  refine sum_nbij' (fun ω => Function.update ω i true) (fun ω => Function.update ω i false) ?_ ?_ ?_ ?_ ?_ <;>
    intro ω hω <;> simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true] at hω ⊢ <;> simp [← hω]

lemma w_low {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {i : Fin 3} (hT : mover 3 T = i) :
    -(8*e) ≤ ∑ ω with ω i = true, E σ ω T (g3 i (Xv ω) T) := by
  classical
  let base : Bool → ℕ → Kernel Hist ℝ := fun a t => if a = true then Kernel.deterministic (hold Y) (hold_meas hY) else σ i a t
  have hb : (G3 Y).IsStrategy base := fun a t => by
    cases a
    · simpa [base] using hσ i false t
    · simp only [base, if_true]; exact det_ok (hold_meas hY) (hold_mem h4)
  have h := opt_dev hY hR h4 hσ hO hb hT (g := fun _ => hold Y) (fun _ => hold_meas hY) (fun _ => hold_mem h4)
  have hall : ∀ j, (G3 Y).IsStrategy (Function.update σ i base j) := fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hb
    · simpa [hj] using hσ j
  have e1 : ∀ ω : St, E (Function.update σ i base) ω T (fun h => g3 i (Xv ω) T h + ((Xv ω - h 0)^2 - (Xv ω - hold Y h)^2))
      = if ω i = true then 0 else E σ ω T (g3 i (Xv ω) T) := fun ω => by
    have a1 : E (Function.update σ i base) ω T (fun h => g3 i (Xv ω) T h + ((Xv ω - h 0)^2 - (Xv ω - hold Y h)^2))
        = E (Function.update σ i base) ω T (g3 i (Xv ω) T) := E_congr hY h4 hall _ fun h hv => by
      rw [hold_eq hv]; ring
    rw [a1]
    split_ifs with hω
    · refine (gain_hold hY hR h4 (i := i) (T := 0) (pP hall ω) (fun t _ hm => ?_) (Xv ω) (Nat.zero_le T)).trans ?_
      · simp [mv, hm, hω, base]
      · simp [g3, gain]
    · unfold E; congr 1
      refine law_congr fun s _ => ?_
      by_cases hj : mover 3 s = i
      · simp [mv, hj, hω, base]
      · simp [mv, hj]
  simp_rw [e1] at h
  have h2 := U_eq (Y := Y) (σ := σ) i T
  have h3 := (abs_le.mp (hl i)).1
  rw [sum_ite, sum_const_zero, zero_add] at h
  rw [← sum_filter_add_sum_filter_not univ (fun ω : St => ω i = true)] at h2
  linarith

lemma imitate (h0 : (0:ℝ) ∈ Y) {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {i : Fin 3} (hT : mover 3 T = i) :
    E σ top T (fun h => h 0^2) + (E σ top T (g3 i 0 T) - E σ top T (g3 i 1 T)) - 16*e ≤ 8 * L i := by
  classical
  have h := opt_dev hY hR h4 hσ hO (base := fun _ => σ i true) (fun _ t => hσ i true t) hT
    (g := fun a h => if a = true then hold Y h else 0) (fun a => by
      cases a
      · simp
      · simpa using hold_meas hY) (fun a h => by cases a <;> simp [h0, hold_mem h4])
  rw [split i] at h
  have w := w_low hY hR h4 hσ hO hl hT
  have q : ∀ ω : St, ω i = true → mv (Function.update σ i (fun _ => σ i true)) ω = mv σ ω := fun ω hω => by
    ext1 t; by_cases hj : mover 3 t = i
    · simp [mv, hj, hω]
    · simp [mv, hj]
  have q' : ∀ ω : St, ω i = true → mv (Function.update σ i (fun _ => σ i true)) (Function.update ω i false) = mv σ ω := fun ω hω => by
    ext1 t; by_cases hj : mover 3 t = i
    · simp [mv, hj, hω]
    · simp [mv, hj]
  have t1 : ∀ ω ∈ univ.filter (fun ω : St => ω i = true), E (Function.update σ i fun _ => σ i true) ω T (fun h => g3 i (Xv ω) T h +
      ((Xv ω - h 0)^2 - (Xv ω - (if ω i = true then hold Y h else 0))^2)) = E σ ω T (g3 i (Xv ω) T) := fun ω hω => by
    have hω := (mem_filter.mp hω).2
    unfold E; rw [q ω hω]
    refine E_congr hY h4 hσ ω fun h hv => ?_
    rw [if_pos hω, hold_eq hv]; ring
  have t2 : ∀ ω ∈ univ.filter (fun ω : St => ω i = true), E (Function.update σ i fun _ => σ i true) (Function.update ω i false) T
      (fun h => g3 i (Xv (Function.update ω i false)) T h + ((Xv (Function.update ω i false) - h 0)^2 -
      (Xv (Function.update ω i false) - (if Function.update ω i false i = true then hold Y h else 0))^2))
      = E σ ω T (g3 i 0 T) + E σ ω T (fun h => h 0^2) := fun ω hω => by
    have hω := (mem_filter.mp hω).2
    rw [← E_add hY h4 hσ _ _ (gain_nice hR _ _ _) (p2_nice hY hR 0)]; unfold E; rw [q' ω hω, X_of_false (i := i) (by simp)]
    refine integral_congr_ae (ae_of_all _ fun h => ?_); simp
  rw [sum_congr rfl t1, sum_congr rfl t2] at h
  have t3 : ∑ ω with ω i = true, E σ ω T (g3 i (Xv ω) T) + (E σ top T (fun h => h 0^2) + (E σ top T (g3 i 0 T) - E σ top T (g3 i 1 T)))
      ≤ ∑ ω with ω i = true, (E σ ω T (g3 i 0 T) + E σ ω T (fun h => h 0^2)) := by
    have mt : top ∈ univ.filter (fun ω : St => ω i = true) := by simp [top]
    rw [← add_sum_erase _ _ mt, ← add_sum_erase _ (fun ω => E σ ω T (g3 i 0 T) + E σ ω T (fun h => h 0^2)) mt, X_top]
    have : ∑ ω ∈ (univ.filter (fun ω : St => ω i = true)).erase top, E σ ω T (g3 i (Xv ω) T) ≤
        ∑ ω ∈ (univ.filter (fun ω : St => ω i = true)).erase top, (E σ ω T (g3 i 0 T) + E σ ω T (fun h => h 0^2)) := by
      refine sum_le_sum fun ω hω => ?_
      rw [X_of_ne (ne_of_mem_erase hω)]
      have := E_mono hY h4 hσ ω (t := T) (Nice.const 0) (p2_nice hY hR 0) (fun h => sq_nonneg _)
      rw [E_const hσ] at this; linarith
    linarith
  linarith

/-! ### Step 4: the sum -/
omit hO in
lemma no_move {t : ℕ} {i : Fin 3} (h : mover 3 t ≠ i) (ω : St) (x : ℝ) : E σ ω (t+1) (g3 i x (t+1)) = E σ ω t (g3 i x t) := by
  rw [← E_tail hY h4 hσ ω t (gain_nice hR i x t)]
  refine congrArg (E σ ω (t+1)) (funext fun k => ?_)
  simp only [g3, gain, if_neg h, add_zero]

omit hO in
lemma sum_nice (x : ℝ) (t : ℕ) (ω : St) : ∑ i, E σ ω t (g3 i x t) = E σ ω t (fun h => (x - h t)^2 - (x - h 0)^2) := by
  rw [Fin.sum_univ_three, ← E_add hY h4 hσ _ _ (gain_nice hR _ _ _) (gain_nice hR _ _ _),
    ← E_add hY h4 hσ _ _ ((gain_nice hR _ _ _).add (gain_nice hR _ _ _)) (gain_nice hR _ _ _)]
  refine congrArg (E σ ω t) (funext fun h => ?_)
  rw [← gain_sum, Fin.sum_univ_three]
omit hO in
lemma first (ω : St) (t : ℕ) {f : ℝ → ℝ} (hf : Nice Y fun h => f (h 0)) (hk : ∀ k, Nice Y fun h => f (h k)) :
    E σ ω t (fun h => f (h t)) = f (1/4) := by
  induction t with
  | zero =>
    show ∫ h, f (h 0) ∂(Measure.dirac fun _ => (1/4:ℝ)) = _
    rw [integral_dirac' _ _ hf.meas.stronglyMeasurable]
  | succ t ih => rw [← ih]; exact E_tail hY h4 hσ ω t (hk t)

omit hO in
lemma pay_total (t : ℕ) : ∑ i, 8 * (G3 Y).U σ i t ≤ 1 := by
  simp_rw [U_eq]; rw [sum_comm]
  have e1 : ∀ ω : St, ∑ i, E σ ω t (g3 i (Xv ω) t) ≤ (Xv ω - 1/4)^2 := fun ω => by
    rw [sum_nice hY hR h4 hσ, ← first hY hR h4 hσ ω t (f := fun y => (Xv ω - y)^2) (sq_nice hY hR _ 0) (sq_nice hY hR _)]
    exact E_mono hY h4 hσ ω ((sq_nice hY hR _ _).sub (sq_nice hY hR _ _)) (sq_nice hY hR _ _) fun h => by
      linarith [sq_nonneg (Xv ω - h 0)]
  refine (sum_le_sum fun ω _ => e1 ω).trans ?_
  rw [← add_sum_erase univ _ (mem_univ top), X_top,
    sum_congr rfl fun ω hω => by rw [X_of_ne (ne_of_mem_erase hω)], sum_const, card_erase_of_mem (mem_univ _)]
  simp; norm_num

lemma contradiction (h0 : (0:ℝ) ∈ Y) (hd : (1/200:ℝ) ∈ Y) (h1 : (1:ℝ) ∈ Y)
    (hL : ∀ i, Tendsto ((G3 Y).U σ i) atTop (𝓝 (L i))) : False := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ t ≥ N, Late Y σ L (1/10000000000) t := by
    have : ∀ i, ∀ᶠ t in atTop, |(G3 Y).U σ i t - L i| ≤ 1/10000000000 := fun i =>
      ((Metric.tendsto_nhds.mp (hL i)) (1/10000000000) (by norm_num)).mono fun t ht => by rw [Real.dist_eq] at ht; exact ht.le
    exact eventually_atTop.mp (eventually_all.mpr this)
  set t := 3*(N+1) with ht
  have near : ∀ s ≥ N, 79/100 ≤ E σ top (s+2) (fun h => h 0 ^2) := fun s hs =>
    near_one hY hR h4 hσ hO h0 hd h1 (by norm_num) le_rfl (hN s hs) (hN _ (by omega)) (hN _ (by omega))
  have m0 : mover 3 t = 0 := by simp only [mover, Fin.ext_iff, Fin.val_ofNat]; simp; omega
  have m1 : mover 3 (t+1) = 1 := by simp only [mover, Fin.ext_iff, Fin.val_ofNat]; simp; omega
  have m2 : mover 3 (t+2) = 2 := by simp only [mover, Fin.ext_iff, Fin.val_ofNat]; simp; omega
  have i0 := imitate hY hR h4 hσ hO h0 (hN t (by omega)) m0
  have i1 := imitate hY hR h4 hσ hO h0 (hN (t+1) (by omega)) m1
  have i2 := imitate hY hR h4 hσ hO h0 (hN (t+2) (by omega)) m2
  have n1 := near (t-1) (by omega)
  have n2 := near t (by omega)
  rw [show t - 1 + 2 = t + 1 by omega] at n1
  rw [no_move hY hR h4 hσ (by rw [m0]; decide), no_move hY hR h4 hσ (by rw [m0]; decide)] at i1
  rw [no_move hY hR h4 hσ (t := t+1) (by rw [m1]; decide), no_move hY hR h4 hσ (t := t+1) (by rw [m1]; decide),
    no_move hY hR h4 hσ (by rw [m0]; decide), no_move hY hR h4 hσ (by rw [m0]; decide)] at i2
  have tot := pay_total hY hR h4 hσ t
  rw [Fin.sum_univ_three] at tot
  have l := hN t (by omega)
  have l0 := (abs_le.mp (l 0)).1; have l1 := (abs_le.mp (l 1)).1; have l2 := (abs_le.mp (l 2)).1
  have key : (-1/2 : ℝ) ≤ E σ top t (fun h => h 0^2) + (∑ i, E σ top t (g3 i 0 t) + (-1) * ∑ i, E σ top t (g3 i 1 t)) := by
    have s := fun x => sum_nice hY hR h4 hσ x t top
    have ns := fun x : ℝ => (sq_nice hY hR x t).sub (sq_nice hY hR x 0)
    have f0 := first hY hR h4 hσ top t (f := fun y => (0 - y)^2) (sq_nice hY hR _ 0) (sq_nice hY hR _)
    have f1 := first hY hR h4 hσ top t (f := fun y => (1 - y)^2) (sq_nice hY hR _ 0) (sq_nice hY hR _)
    have a : ∀ x : ℝ, E σ top t (fun h => (x - h t)^2 - (x - h 0)^2) =
        E σ top t (fun h => (x - h t)^2) - E σ top t (fun h => (x - h 0)^2) := fun x =>
      integral_sub ((sq_nice hY hR x t).int hY h4 (pP hσ top) t) ((sq_nice hY hR x 0).int hY h4 (pP hσ top) t)
    have b : E σ top t (fun h => (0 - h 0)^2) = E σ top t (fun h => h 0^2) := congrArg (E σ top t) (funext fun h => by ring)
    have c := E_const hσ top t 0
    have d := E_mono hY h4 hσ top (t := t) (Nice.const 0) (sq_nice hY hR 1 0) (fun h => sq_nonneg _)
    rw [s, s, a, a, f0, f1, b]; rw [c] at d; norm_num; linarith
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at key
  linarith
end proof

/-- **A market scoring rule game without discounting that has no Nash equilibrium**, whatever bounded Borel set of
predictions is allowed, as long as it contains 0, 1/200, 1/4 and 1. -/
theorem no_equilibrium (Y : Set ℝ) (hY : MeasurableSet Y) (hb : Bornology.IsBounded Y) (h0 : (0:ℝ) ∈ Y)
    (hd : (1/200:ℝ) ∈ Y) (h4 : (1/4:ℝ) ∈ Y) (h1 : (1:ℝ) ∈ Y) : ¬ ∃ σ, (G3 Y).IsNash σ := by
  rintro ⟨σ, hσ, hN⟩
  choose L hL hO using hN
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  exact contradiction hY hR h4 hσ (L := L) hO h0 hd h1 hL

/-- The original model: any prediction in an interval [l, u] containing [0, 1]. -/
theorem no_equilibrium_interval (l u : ℝ) (hl : l ≤ 0) (hu : 1 ≤ u) : ¬ ∃ σ, (G3 (Set.Icc l u)).IsNash σ :=
  no_equilibrium _ measurableSet_Icc (Metric.isBounded_Icc l u) ⟨hl, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, hu⟩
end MSRI
#print axioms MSRI.no_equilibrium
#print axioms MSRI.no_equilibrium_interval
