/-
# Law I: finite-state conditional / bundled participation

Companion to the Law I chapter of the monograph (Theorem M and the remark "the cost of exit").

Setting: a finite state space with a full-support law, finitely many dates, buyers
and assets; information is a partition (`Setoid`) of the states.

* `projection`              : quadratic-value projection identity.
* `quadratic_value`         : the instrumental gain `τ |δ^u|² / 2` of the quadratic problem.
* `Market.datewise`         : separable purchases, date-by-date bound.
* `Market.datewise_condFee` : the same with fees that satisfy participation in conditional mean.
* `Market.bundled_ex_ante`  : access over the horizon, ex ante participation.
* `Market.bundled_tail`     : continuation participation gives the bound on every
                              remaining horizon, conditional on public information.
* `Market.bundled_of_optimal_exit` : both bounds derived from an optimal irreversible
                              exit plan (quitting forfeits all later access).
* `Market.bundled_slack`, `Market.bundled_eq_iff` : slack decomposition and equality case.
* namespace `Counterexample`: all hypotheses of the bundled theorem hold, the
                              date-by-date inequality is false at the first date, and
                              under separate sales the first fee is never paid.
-/
import Mathlib

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

noncomputable section

namespace LawI

/-! ## Finite probability, partitions, conditional expectation -/

variable {Ω : Type*} [Fintype Ω]

/-- A full-support law on a finite state space. "Almost surely" is then "everywhere". -/
structure Law (Ω : Type*) [Fintype Ω] where
  P : Ω → ℝ
  pos : ∀ ω, 0 < P ω
  sum_one : ∑ ω, P ω = 1

variable (μ : Law Ω)

/-- Expectation. -/
def E (f : Ω → ℝ) : ℝ := ∑ ω, μ.P ω * f ω

/-- `f` is measurable for the partition `G`: constant on every cell. -/
def Meas {α : Type*} (G : Setoid Ω) (f : Ω → α) : Prop := ∀ ω ω', G.r ω ω' → f ω = f ω'

/-- Indicator of the cell of `ω`. -/
def cell (G : Setoid Ω) (ω : Ω) : Ω → ℝ := fun ω' => if G.r ω ω' then 1 else 0

/-- Conditional expectation given the partition `G`. -/
def CE (G : Setoid Ω) (f : Ω → ℝ) : Ω → ℝ :=
  fun ω => E μ (fun ω' => cell G ω ω' * f ω') / E μ (cell G ω)

lemma E_add (f g : Ω → ℝ) : E μ (fun ω => f ω + g ω) = E μ f + E μ g := by
  simp [E, mul_add, sum_add_distrib]

lemma E_sub (f g : Ω → ℝ) : E μ (fun ω => f ω - g ω) = E μ f - E μ g := by
  simp [E, mul_sub, sum_sub_distrib]

lemma E_const_mul (c : ℝ) (f : Ω → ℝ) : E μ (fun ω => c * f ω) = c * E μ f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma E_sum {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) :
    E μ (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, E μ (f k) := by
  simp only [E, mul_sum]; exact sum_comm

lemma E_const (c : ℝ) : E μ (fun _ => c) = c := by
  simp [E, ← sum_mul, μ.sum_one]

lemma E_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : E μ f ≤ E μ g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.pos ω).le

lemma E_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ E μ f :=
  sum_nonneg fun ω _ => mul_nonneg (μ.pos ω).le (h ω)

lemma E_eq_zero_iff {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : E μ f = 0 ↔ ∀ ω, f ω = 0 := by
  unfold E
  rw [sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (μ.pos ω).le (h ω)]
  simp [fun ω => (μ.pos ω).ne']

lemma cell_self (G : Setoid Ω) (ω : Ω) : cell G ω ω = 1 := by
  simp [cell]

lemma cell_nonneg (G : Setoid Ω) (ω ω' : Ω) : 0 ≤ cell G ω ω' := by
  unfold cell; split <;> norm_num

lemma mass_pos (G : Setoid Ω) (ω : Ω) : 0 < E μ (cell G ω) := by
  unfold E
  refine sum_pos' (fun ω' _ => mul_nonneg (μ.pos ω').le (cell_nonneg G ω ω')) ⟨ω, mem_univ _, ?_⟩
  rw [cell_self, mul_one]; exact μ.pos ω

lemma cell_congr {G : Setoid Ω} {ω ω' : Ω} (h : G.r ω ω') : cell G ω = cell G ω' := by
  funext x
  have : G.r ω x ↔ G.r ω' x :=
    ⟨fun hx => G.iseqv.trans (G.iseqv.symm h) hx, fun hx => G.iseqv.trans h hx⟩
  simp [cell, this]

/-- A cell of a coarse partition is measurable for every finer partition. -/
lemma cell_meas {F G : Setoid Ω} (hGF : G ≤ F) (ω : Ω) : Meas G (cell F ω) := by
  intro a b hab
  have hF : F.r a b := hGF hab
  have : F.r ω a ↔ F.r ω b :=
    ⟨fun h => F.iseqv.trans h hF, fun h => F.iseqv.trans h (F.iseqv.symm hF)⟩
  simp [cell, this]

lemma CE_meas (G : Setoid Ω) (f : Ω → ℝ) : Meas G (CE μ G f) := by
  intro a b hab
  simp only [CE, cell_congr hab]

lemma CE_of_meas {G : Setoid Ω} {f : Ω → ℝ} (hf : Meas G f) : CE μ G f = f := by
  funext ω
  have : (fun ω' => cell G ω ω' * f ω') = fun ω' => f ω * cell G ω ω' := by
    funext ω'
    by_cases h : G.r ω ω'
    · rw [← hf ω ω' h]; ring
    · simp [cell, h]
  unfold CE
  rw [this, E_const_mul, mul_div_cancel_right₀ _ (mass_pos μ G ω).ne']

/-- Pull-out plus tower: `E[h · E[f|G]] = E[h f]` for `G`-measurable `h`. -/
lemma E_mul_CE {G : Setoid Ω} {h : Ω → ℝ} (hh : Meas G h) (f : Ω → ℝ) :
    E μ (fun ω => h ω * CE μ G f ω) = E μ (fun ω => h ω * f ω) := by
  have key : ∀ ω', (∑ ω, μ.P ω * h ω * (μ.P ω' * (cell G ω ω' * f ω')) / E μ (cell G ω))
      = μ.P ω' * (h ω' * f ω') := by
    intro ω'
    have step : ∀ ω, μ.P ω * h ω * (μ.P ω' * (cell G ω ω' * f ω')) / E μ (cell G ω)
        = (μ.P ω * cell G ω' ω) * (μ.P ω' * (h ω' * f ω') / E μ (cell G ω')) := by
      intro ω
      by_cases hr : G.r ω ω'
      · have hr' : G.r ω' ω := G.iseqv.symm hr
        rw [hh ω ω' hr, cell_congr hr]
        simp only [cell, hr', G.iseqv.refl ω', ite_true]
        ring
      · have hr' : ¬ G.r ω' ω := fun k => hr (G.iseqv.symm k)
        simp [cell, hr, hr']
    rw [sum_congr rfl fun ω _ => step ω, ← sum_mul]
    change E μ (cell G ω') * _ = _
    rw [mul_div_cancel₀ _ (mass_pos μ G ω').ne']
  calc E μ (fun ω => h ω * CE μ G f ω)
      = ∑ ω, ∑ ω', μ.P ω * h ω * (μ.P ω' * (cell G ω ω' * f ω')) / E μ (cell G ω) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [← sum_div, ← mul_sum]
        change μ.P ω * (h ω * (E μ (fun ω' => cell G ω ω' * f ω') / E μ (cell G ω))) =
          μ.P ω * h ω * E μ (fun ω' => cell G ω ω' * f ω') / E μ (cell G ω)
        ring
    _ = E μ (fun ω => h ω * f ω) := by
        rw [sum_comm]; exact sum_congr rfl fun ω' _ => key ω'

lemma CE_le_of_cell {G : Setoid Ω} {f g : Ω → ℝ} {ω : Ω}
    (h : E μ (fun x => cell G ω x * f x) ≤ E μ (fun x => cell G ω x * g x)) :
    CE μ G f ω ≤ CE μ G g ω :=
  div_le_div_of_nonneg_right h (mass_pos μ G ω).le

lemma CE_mono (G : Setoid Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) (ω : Ω) :
    CE μ G f ω ≤ CE μ G g ω :=
  CE_le_of_cell μ (E_mono μ fun x => mul_le_mul_of_nonneg_left (h x) (cell_nonneg G ω x))

lemma CE_const_mul (G : Setoid Ω) (c : ℝ) (f : Ω → ℝ) (ω : Ω) :
    CE μ G (fun x => c * f x) ω = c * CE μ G f ω := by
  have : (fun x => cell G ω x * (c * f x)) = fun x => c * (cell G ω x * f x) := by
    funext x; ring
  simp only [CE, this, E_const_mul, mul_div_assoc]

/-! ## Forecast increments -/

variable {ι : Type*} [Fintype ι]

/-- Squared Euclidean norm (identity return covariance). -/
def sq (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

lemma sq_nonneg' (v : ι → ℝ) : 0 ≤ sq v := sum_nonneg fun _ _ => sq_nonneg _

lemma sq_eq_zero_iff (v : ι → ℝ) : sq v = 0 ↔ ∀ i, v i = 0 := by
  unfold sq
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp

/-- Componentwise conditional expectation of a vector. -/
def CEv (G : Setoid Ω) (X : Ω → ι → ℝ) : Ω → ι → ℝ := fun ω i => CE μ G (fun x => X x i) ω

/-- Projection identity `E[h|δ|²] = E[h|δ^u|²] + E[h|δ-δ^u|²]` for `G`-measurable `h`. -/
theorem projection {G : Setoid Ω} {h : Ω → ℝ} (hh : Meas G h) (δ : Ω → ι → ℝ) :
    E μ (fun ω => h ω * sq (δ ω)) =
      E μ (fun ω => h ω * sq (CEv μ G δ ω)) +
      E μ (fun ω => h ω * sq (fun i => δ ω i - CEv μ G δ ω i)) := by
  have cross : E μ (fun ω => ∑ i, (h ω * CEv μ G δ ω i) * (δ ω i - CEv μ G δ ω i)) = 0 := by
    rw [E_sum]
    refine sum_eq_zero fun i _ => ?_
    have hm : Meas G (fun ω => h ω * CEv μ G δ ω i) := by
      intro a b hab
      show h a * CE μ G (fun x => δ x i) a = h b * CE μ G (fun x => δ x i) b
      rw [hh a b hab, CE_meas μ G _ a b hab]
    have := E_mul_CE μ hm (fun x => δ x i)
    simp only [mul_sub]
    rw [E_sub]
    exact sub_eq_zero.mpr this.symm
  have expand : ∀ ω, h ω * sq (δ ω) =
      h ω * sq (CEv μ G δ ω) + h ω * sq (fun i => δ ω i - CEv μ G δ ω i)
        + 2 * ∑ i, (h ω * CEv μ G δ ω i) * (δ ω i - CEv μ G δ ω i) := by
    intro ω
    simp only [sq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [expand]
  rw [E_add, E_add, E_const_mul, cross]; ring

/-- Quadratic problem without hedging demand: `q(θ,z) = θ·z - |θ|²/(2τ)`. -/
def q (τ : ℝ) (θ z : ι → ℝ) : ℝ := (∑ i, θ i * z i) - sq θ / (2 * τ)

/-- Completing the square: the optimum is `τ z`, and relative to the public portfolio
`τ m⁰` the gain from the forecast `z = m⁰ + d` is `τ |d|² / 2`. -/
theorem quadratic_value {τ : ℝ} (hτ : 0 < τ) (m0 d : ι → ℝ) :
    (∀ θ, q τ θ (fun i => m0 i + d i) ≤ q τ (fun i => τ * (m0 i + d i)) (fun i => m0 i + d i)) ∧
    q τ (fun i => τ * (m0 i + d i)) (fun i => m0 i + d i)
      - q τ (fun i => τ * m0 i) (fun i => m0 i + d i) = τ * sq d / 2 := by
  have square : ∀ θ z : ι → ℝ, q τ θ z = τ * sq z / 2 - sq (fun i => θ i - τ * z i) / (2 * τ) := by
    intro θ z
    have : sq (fun i => θ i - τ * z i)
        = sq θ - 2 * τ * (∑ i, θ i * z i) + τ ^ 2 * sq z := by
      simp only [sq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [q, this]; field_simp; ring
  have zero : sq (fun i => τ * (m0 i + d i) - τ * (m0 i + d i)) = 0 := by
    simp [sq]
  have loss : sq (fun i => τ * m0 i - τ * (m0 i + d i)) = τ ^ 2 * sq d := by
    simp only [sq, mul_sum]; exact sum_congr rfl fun i _ => by ring
  refine ⟨fun θ => ?_, ?_⟩
  · rw [square θ, square (fun i => τ * (m0 i + d i)), zero]
    have := div_nonneg (sq_nonneg' (fun i => θ i - τ * (m0 i + d i))) (by positivity : (0:ℝ) ≤ 2 * τ)
    simp; linarith
  · rw [square, square, zero, loss]; field_simp; ring

/-! ## The market -/

variable {U : Type*} [Fintype U] {H : ℕ}

/-- Primitive data. `g u t`, `p u t` are the gain and fee of unit `u` at date `t`
*if it participates*; `R`, `C` are receipts and production cost. -/
structure Market (Ω ι U : Type*) [Fintype Ω] (H : ℕ) where
  F : Fin H → Setoid Ω
  G : U → Fin H → Setoid Ω
  m : Fin H → Ω → ι → ℝ
  τ : U → Fin H → Ω → ℝ
  g : U → Fin H → Ω → ℝ
  p : U → Fin H → Ω → ℝ
  R : Fin H → Ω → ℝ
  C : Fin H → Ω → ℝ
  /-- every unit knows the public information -/
  G_le_F : ∀ u t, G u t ≤ F t
  /-- unit information only gets finer over time -/
  G_mono : ∀ u s t, s ≤ t → G u t ≤ G u s
  τ_pos : ∀ u t ω, 0 < τ u t ω
  τ_meas : ∀ u t, Meas (G u t) (τ u t)

/-- Indicator of a participation decision. -/
def I (x : Bool) : ℝ := if x then 1 else 0

lemma I_nonneg (x : Bool) : 0 ≤ I x := by cases x <;> simp [I]

namespace Market

variable (M : Market Ω ι U H)

/-- Unforecast drift `δ = m - E[m|F]`. -/
def δ (t : Fin H) : Ω → ι → ℝ := fun ω i => M.m t ω i - CE μ (M.F t) (fun x => M.m t x i) ω

/-- The part of `δ` seen by unit `u`. -/
def δu (u : U) (t : Fin H) : Ω → ι → ℝ := CEv μ (M.G u t) (M.δ μ t)

/-- A participation profile (`true` = buys at that date). -/
abbrev Plan (Ω : Type*) (U : Type*) (H : ℕ) := U → Fin H → Ω → Bool

/-- Participation is decided on the unit's own information. -/
def Adapted (b : Plan Ω U H) : Prop := ∀ u t, Meas (M.G u t) (b u t)

/-- Effective tolerance `w = b τ`. -/
def w (b : Plan Ω U H) (u : U) (t : Fin H) (ω : Ω) : ℝ := I (b u t ω) * M.τ u t ω

/-- Aggregate effective tolerance `T^I`. -/
def T (b : Plan Ω U H) (t : Fin H) (ω : Ω) : ℝ := ∑ u, M.w b u t ω

/-- Instrumental value: the gain is at most `τ |δ^u|² / 2` when participating. -/
def ValueBound (b : Plan Ω U H) : Prop :=
  ∀ u t ω, b u t ω = true → M.g u t ω ≤ M.τ u t ω * sq (M.δu μ u t ω) / 2

/-- Fees paid cover receipts, and receipts cover cost. -/
def Financing (b : Plan Ω U H) : Prop :=
  ∀ t ω, M.R t ω ≤ (∑ u, I (b u t ω) * M.p u t ω) ∧ M.C t ω ≤ M.R t ω

lemma w_meas {b : Plan Ω U H} (hb : M.Adapted b) (u : U) (t : Fin H) :
    Meas (M.G u t) (M.w b u t) := by
  intro x y h
  simp only [w, hb u t x y h, M.τ_meas u t x y h]

lemma w_nonneg (b : Plan Ω U H) (u : U) (t : Fin H) (ω : Ω) : 0 ≤ M.w b u t ω :=
  mul_nonneg (I_nonneg _) (M.τ_pos u t ω).le

/-- `E[h w |δ|²] = E[h w |δ^u|²] + E[h w |δ - δ^u|²]` for `h` known to the unit. -/
lemma E_projection {b : Plan Ω U H} (hb : M.Adapted b) (u : U) (t : Fin H) {h : Ω → ℝ}
    (hh : Meas (M.G u t) h) :
    E μ (fun ω => h ω * M.w b u t ω * sq (M.δ μ t ω)) =
      E μ (fun ω => h ω * M.w b u t ω * sq (M.δu μ u t ω)) +
      E μ (fun ω => h ω * M.w b u t ω * sq (fun i => M.δ μ t ω i - M.δu μ u t ω i)) := by
  refine projection μ (G := M.G u t) (h := fun ω => h ω * M.w b u t ω) ?_ (M.δ μ t)
  intro x y hxy
  show h x * _ = h y * _
  rw [hh x y hxy, M.w_meas hb u t x y hxy]

/-- The value bound in tolerance form, valid also for non-participants. -/
lemma two_gain_le {b : Plan Ω U H} (hv : M.ValueBound μ b) (u : U) (t : Fin H) (ω : Ω) :
    2 * (I (b u t ω) * M.g u t ω) ≤ M.w b u t ω * sq (M.δu μ u t ω) := by
  unfold w
  cases hbu : b u t ω
  · simp [I]
  · have := hv u t ω hbu
    simp [I]; linarith

/-! ### Separable purchases, date by date -/

/-- **Theorem M, separable purchases.** -/
theorem datewise {b : Plan Ω U H} (hb : M.Adapted b) (hv : M.ValueBound μ b)
    (hf : M.Financing b) (t : Fin H)
    (hIR : ∀ u ω, b u t ω = true → M.p u t ω ≤ M.g u t ω) :
    (∀ ω, 2 * M.C t ω ≤ ∑ u, M.w b u t ω * sq (M.δu μ u t ω)) ∧
    (∀ ω, 2 * CE μ (M.F t) (M.C t) ω
        ≤ CE μ (M.F t) (fun x => M.T b t x * sq (M.δ μ t x)) ω) := by
  have first : ∀ ω, 2 * M.C t ω ≤ ∑ u, M.w b u t ω * sq (M.δu μ u t ω) := by
    intro ω
    have h1 : ∀ u, 2 * (I (b u t ω) * M.p u t ω) ≤ M.w b u t ω * sq (M.δu μ u t ω) := by
      intro u
      refine le_trans ?_ (M.two_gain_le μ hv u t ω)
      cases hbu : b u t ω
      · simp [I]
      · simpa [I] using hIR u ω hbu
    have h2 := sum_le_sum fun u (_ : u ∈ univ) => h1 u
    rw [← mul_sum] at h2
    linarith [(hf t ω).1, (hf t ω).2]
  refine ⟨first, fun ω => ?_⟩
  rw [← CE_const_mul]
  refine CE_le_of_cell μ (le_trans
    (E_mono μ fun x => mul_le_mul_of_nonneg_left (first x) (cell_nonneg _ ω x)) ?_)
  have e1 : (fun x => cell (M.F t) ω x * ∑ u, M.w b u t x * sq (M.δu μ u t x))
      = fun x => ∑ u, cell (M.F t) ω x * M.w b u t x * sq (M.δu μ u t x) := by
    funext x; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have e2 : (fun x => cell (M.F t) ω x * (M.T b t x * sq (M.δ μ t x)))
      = fun x => ∑ u, cell (M.F t) ω x * M.w b u t x * sq (M.δ μ t x) := by
    funext x; rw [T, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, e2, E_sum, E_sum]
  refine sum_le_sum fun u _ => ?_
  rw [M.E_projection μ hb u t (cell_meas (M.G_le_F u t) ω)]
  exact le_add_of_nonneg_right (E_nonneg μ fun x =>
    mul_nonneg (mul_nonneg (cell_nonneg _ _ _) (M.w_nonneg b u t x)) (sq_nonneg' _))

/-- Realized fees may depend on unobserved states, as long as `E[p^u|G^u] ≤ g^u`. -/
theorem datewise_condFee {b : Plan Ω U H} (hb : M.Adapted b) (hv : M.ValueBound μ b)
    (hf : M.Financing b) (t : Fin H)
    (hIR : ∀ u ω, b u t ω = true → CE μ (M.G u t) (M.p u t) ω ≤ M.g u t ω) (ω : Ω) :
    2 * CE μ (M.F t) (M.C t) ω ≤ CE μ (M.F t) (fun x => M.T b t x * sq (M.δ μ t x)) ω := by
  rw [← CE_const_mul]
  refine CE_le_of_cell μ ?_
  have e0 : E μ (fun x => cell (M.F t) ω x * (2 * M.C t x))
      ≤ ∑ u, 2 * E μ (fun x => (cell (M.F t) ω x * I (b u t x)) * M.p u t x) := by
    have : ∑ u, 2 * E μ (fun x => (cell (M.F t) ω x * I (b u t x)) * M.p u t x)
        = E μ (fun x => cell (M.F t) ω x * (2 * ∑ u, I (b u t x) * M.p u t x)) := by
      simp only [← E_const_mul]
      rw [← E_sum]
      congr 1; funext x
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]
    exact E_mono μ fun x => mul_le_mul_of_nonneg_left
      (by linarith [(hf t x).1, (hf t x).2]) (cell_nonneg _ ω x)
  have e2 : (fun x => cell (M.F t) ω x * (M.T b t x * sq (M.δ μ t x)))
      = fun x => ∑ u, cell (M.F t) ω x * M.w b u t x * sq (M.δ μ t x) := by
    funext x; rw [T, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e2, E_sum]
  refine le_trans e0 (sum_le_sum fun u _ => ?_)
  have hm : Meas (M.G u t) (fun x => cell (M.F t) ω x * I (b u t x)) := by
    intro x y h
    show _ * _ = _ * _
    rw [cell_meas (M.G_le_F u t) ω x y h, hb u t x y h]
  rw [← E_mul_CE μ hm, M.E_projection μ hb u t (cell_meas (M.G_le_F u t) ω), ← E_const_mul]
  refine le_trans (E_mono μ fun x => ?_) (le_add_of_nonneg_right (E_nonneg μ fun x =>
    mul_nonneg (mul_nonneg (cell_nonneg _ _ _) (M.w_nonneg b u t x)) (sq_nonneg' _)))
  have key : 2 * (I (b u t x) * CE μ (M.G u t) (M.p u t) x)
      ≤ M.w b u t x * sq (M.δu μ u t x) := by
    refine le_trans ?_ (M.two_gain_le μ hv u t x)
    cases hbu : b u t x
    · simp [I]
    · simpa [I] using hIR u x hbu
  have := mul_le_mul_of_nonneg_left key (cell_nonneg (M.F t) ω x)
  nlinarith [this]

/-- With public tolerance the conditional right side is `T^I · E[|δ|²|F]`. -/
theorem public_tolerance (b : Plan Ω U H) (t : Fin H) (hT : Meas (M.F t) (M.T b t)) (ω : Ω) :
    CE μ (M.F t) (fun x => M.T b t x * sq (M.δ μ t x)) ω
      = M.T b t ω * CE μ (M.F t) (fun x => sq (M.δ μ t x)) ω := by
  have : (fun x => cell (M.F t) ω x * (M.T b t x * sq (M.δ μ t x)))
      = fun x => M.T b t ω * (cell (M.F t) ω x * sq (M.δ μ t x)) := by
    funext x
    by_cases h : (M.F t).r ω x
    · rw [← hT ω x h]; ring
    · simp [cell, h]
  simp only [CE, this, E_const_mul, mul_div_assoc]

/-! ### Bundled access -/

/-- Net surplus of unit `u` from date `t` on, under plan `b`. -/
def surplusFrom (b : Plan Ω U H) (u : U) (t : Fin H) (ω : Ω) : ℝ :=
  ∑ s ∈ Ici t, I (b u s ω) * (M.g u s ω - M.p u s ω)

/-- Aggregation over units on a set of dates, given participation in expectation on the
event `h` for each unit. -/
private lemma tail_core {b : Plan Ω U H} (hb : M.Adapted b) (hv : M.ValueBound μ b)
    (hf : M.Financing b) (S : Finset (Fin H)) (h : Ω → ℝ) (h0 : ∀ ω, 0 ≤ h ω)
    (hm : ∀ u, ∀ s ∈ S, Meas (M.G u s) h)
    (hIR : ∀ u, 0 ≤ E μ (fun ω => h ω * ∑ s ∈ S, I (b u s ω) * (M.g u s ω - M.p u s ω))) :
    E μ (fun ω => h ω * (2 * ∑ s ∈ S, M.C s ω))
      ≤ E μ (fun ω => h ω * ∑ s ∈ S, M.T b s ω * sq (M.δ μ s ω)) := by
  -- cost ≤ fees
  have h1 : E μ (fun ω => h ω * (2 * ∑ s ∈ S, M.C s ω))
      ≤ ∑ u, ∑ s ∈ S, 2 * E μ (fun ω => h ω * (I (b u s ω) * M.p u s ω)) := by
    have : ∑ u, ∑ s ∈ S, 2 * E μ (fun ω => h ω * (I (b u s ω) * M.p u s ω))
        = E μ (fun ω => h ω * (2 * ∑ s ∈ S, ∑ u, I (b u s ω) * M.p u s ω)) := by
      simp only [← E_const_mul, ← E_sum]
      congr 1; funext ω
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this]
    refine E_mono μ fun ω => mul_le_mul_of_nonneg_left ?_ (h0 ω)
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun s _ => le_trans (hf s ω).2 (hf s ω).1) (by norm_num)
  -- fees ≤ gains, unit by unit, summed over dates
  have h2 : ∀ u, ∑ s ∈ S, 2 * E μ (fun ω => h ω * (I (b u s ω) * M.p u s ω))
      ≤ ∑ s ∈ S, E μ (fun ω => h ω * M.w b u s ω * sq (M.δ μ s ω)) := by
    intro u
    have part : ∑ s ∈ S, E μ (fun ω => h ω * (I (b u s ω) * M.p u s ω))
        ≤ ∑ s ∈ S, E μ (fun ω => h ω * (I (b u s ω) * M.g u s ω)) := by
      have := hIR u
      simp only [mul_sum, mul_sub] at this
      rw [E_sum] at this
      simp only [E_sub, sum_sub_distrib] at this
      linarith
    have val : ∀ s ∈ S, 2 * E μ (fun ω => h ω * (I (b u s ω) * M.g u s ω))
        ≤ E μ (fun ω => h ω * M.w b u s ω * sq (M.δ μ s ω)) := by
      intro s hs
      rw [M.E_projection μ hb u s (hm u s hs), ← E_const_mul]
      refine le_trans (E_mono μ fun ω => ?_) (le_add_of_nonneg_right (E_nonneg μ fun ω =>
        mul_nonneg (mul_nonneg (h0 ω) (M.w_nonneg b u s ω)) (sq_nonneg' _)))
      have := mul_le_mul_of_nonneg_left (M.two_gain_le μ hv u s ω) (h0 ω)
      nlinarith [this]
    have := sum_le_sum val
    rw [← mul_sum] at this ⊢
    linarith
  have h3 : ∑ u, ∑ s ∈ S, E μ (fun ω => h ω * M.w b u s ω * sq (M.δ μ s ω))
      = E μ (fun ω => h ω * ∑ s ∈ S, M.T b s ω * sq (M.δ μ s ω)) := by
    simp only [← E_sum]
    congr 1; funext ω
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [T, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  exact le_trans h1 (le_trans (sum_le_sum fun u _ => h2 u) h3.le)

/-- **Theorem M, bundled access**: only ex ante individual rationality is assumed. -/
theorem bundled_ex_ante {b : Plan Ω U H} (hb : M.Adapted b) (hv : M.ValueBound μ b)
    (hf : M.Financing b)
    (hIR : ∀ u, E μ (fun ω => ∑ t, I (b u t ω) * M.p u t ω)
      ≤ E μ (fun ω => ∑ t, I (b u t ω) * M.g u t ω)) :
    2 * E μ (fun ω => ∑ t, M.C t ω) ≤ E μ (fun ω => ∑ t, M.T b t ω * sq (M.δ μ t ω)) := by
  have := M.tail_core μ hb hv hf univ (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ _ _ _ => rfl) (fun u => by
      simp only [one_mul, mul_sub, sum_sub_distrib]
      rw [E_sub]; linarith [hIR u])
  simpa only [one_mul, E_const_mul] using this

/-- Participation at every node: continuing is worth at least nothing on every event the
unit can observe at date `t`. (Exited units have zero continuation surplus.) -/
def ContinuationIR (b : Plan Ω U H) : Prop :=
  ∀ u t (A : Ω → Bool), Meas (M.G u t) A → 0 ≤ E μ (fun ω => I (A ω) * M.surplusFrom b u t ω)

/-- **Conditional bundled bound**: on every remaining horizon, conditional on the public
information at its start. -/
theorem bundled_tail {b : Plan Ω U H} (hb : M.Adapted b) (hv : M.ValueBound μ b)
    (hf : M.Financing b) (hIR : M.ContinuationIR μ b) (hF : ∀ s t, s ≤ t → M.F t ≤ M.F s)
    (t : Fin H) (ω : Ω) :
    2 * CE μ (M.F t) (fun x => ∑ s ∈ Ici t, M.C s x) ω
      ≤ CE μ (M.F t) (fun x => ∑ s ∈ Ici t, M.T b s x * sq (M.δ μ s x)) ω := by
  rw [← CE_const_mul]
  refine CE_le_of_cell μ ?_
  refine M.tail_core μ hb hv hf (Ici t) (cell (M.F t) ω) (cell_nonneg _ ω) ?_ ?_
  · intro u s hs
    exact cell_meas (le_trans (M.G_le_F u s) (hF t s (mem_Ici.mp hs))) ω
  · intro u
    have hA : Meas (M.G u t) (fun x => decide ((M.F t).r ω x)) := by
      intro x y h
      have hF' : (M.F t).r x y := M.G_le_F u t h
      have : (M.F t).r ω x ↔ (M.F t).r ω y :=
        ⟨fun k => (M.F t).iseqv.trans k hF',
         fun k => (M.F t).iseqv.trans k ((M.F t).iseqv.symm hF')⟩
      simp [this]
    have := hIR u t _ hA
    have e : ∀ x, I (decide ((M.F t).r ω x)) = cell (M.F t) ω x := by
      intro x; simp [I, cell]
    simpa only [e, surplusFrom] using this

/-! ### Irreversible exit -/

/-- An admissible access plan of one unit: adapted, and **quitting forfeits the future**
(once access is dropped it is never recovered). -/
structure ExitPlan (u : U) (b : Fin H → Ω → Bool) : Prop where
  adapted : ∀ t, Meas (M.G u t) (b t)
  irreversible : ∀ s t ω, s ≤ t → b t ω = true → b s ω = true

/-- Ex ante value of an access plan. -/
def value (u : U) (b : Fin H → Ω → Bool) : ℝ :=
  E μ (fun ω => ∑ t, I (b t ω) * (M.g u t ω - M.p u t ω))

/-- The plan is an optimal stopping plan. -/
def Optimal (u : U) (b : Fin H → Ω → Bool) : Prop :=
  M.ExitPlan u b ∧ ∀ b', M.ExitPlan u b' → M.value μ u b' ≤ M.value μ u b

lemma never_exitPlan (u : U) : M.ExitPlan u (fun _ _ => false) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ h => h⟩

/-- An optimal exit plan exists, so the optimality hypothesis is never void. -/
theorem exists_optimal (u : U) : ∃ b, M.Optimal μ u b := by
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image
    (univ.filter fun b : Fin H → Ω → Bool => M.ExitPlan u b) (M.value μ u)
    ⟨_, mem_filter.mpr ⟨mem_univ _, M.never_exitPlan u⟩⟩
  exact ⟨b, (mem_filter.mp hb).2, fun b' hb' => hmax b' (mem_filter.mpr ⟨mem_univ _, hb'⟩)⟩

/-- Optimal exit implies participation at every node. -/
theorem continuationIR_of_optimal {b : Plan Ω U H} (hopt : ∀ u, M.Optimal μ u (b u)) :
    M.ContinuationIR μ b := by
  intro u t A hA
  obtain ⟨hP, hmax⟩ := hopt u
  -- deviation: quit at date `t` on the event `A`
  let b' : Fin H → Ω → Bool := fun s ω => b u s ω && !(decide (t ≤ s) && A ω)
  have hP' : M.ExitPlan u b' := by
    constructor
    · intro s x y h
      simp only [b', hP.adapted s x y h]
      by_cases hts : t ≤ s
      · rw [hA x y (M.G_mono u t s hts h)]
      · simp [hts]
    · intro r s ω hrs h
      simp only [b', Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at h ⊢
      refine ⟨hP.irreversible r s ω hrs h.1, ?_⟩
      rcases h.2 with h2 | h2
      · exact Or.inl fun k => h2 (le_trans k hrs)
      · exact Or.inr h2
  have diff : M.value μ u (b u) - M.value μ u b'
      = E μ (fun ω => I (A ω) * M.surplusFrom b u t ω) := by
    unfold value surplusFrom
    rw [← E_sub]; congr 1; funext ω
    have hI : Ici t = univ.filter (fun s => t ≤ s) := by ext; simp
    rw [← sum_sub_distrib, mul_sum, hI, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hts : t ≤ s <;> cases hAω : A ω <;> cases hbs : b u s ω <;>
      simp [b', I, hts, hAω, hbs]
  linarith [hmax b' hP']

/-- **Law I for bundled access with irreversible exit.** If each unit's participation is an
optimal exit plan, the cost bound holds ex ante and on every remaining horizon conditional
on public information. No date-by-date participation is assumed. -/
theorem bundled_of_optimal_exit {b : Plan Ω U H} (hopt : ∀ u, M.Optimal μ u (b u))
    (hv : M.ValueBound μ b) (hf : M.Financing b) (hF : ∀ s t, s ≤ t → M.F t ≤ M.F s) :
    (2 * E μ (fun ω => ∑ t, M.C t ω) ≤ E μ (fun ω => ∑ t, M.T b t ω * sq (M.δ μ t ω))) ∧
    (∀ t ω, 2 * CE μ (M.F t) (fun x => ∑ s ∈ Ici t, M.C s x) ω
      ≤ CE μ (M.F t) (fun x => ∑ s ∈ Ici t, M.T b s x * sq (M.δ μ s x)) ω) := by
  have hb : M.Adapted b := fun u => (hopt u).1.adapted
  refine ⟨M.bundled_ex_ante μ hb hv hf fun u => ?_,
    fun t ω => M.bundled_tail μ hb hv hf (M.continuationIR_of_optimal μ hopt) hF t ω⟩
  have h := (hopt u).2 _ (M.never_exitPlan u)
  have h0 : M.value μ u (fun _ _ => false) = 0 := by simp [value, I, E]
  rw [h0] at h
  unfold value at h
  simp only [mul_sub, sum_sub_distrib] at h
  rw [E_sub] at h
  linarith

/-! ### Slack decomposition and equality -/

/-- The five sources of slack in the bundled bound. -/
theorem bundled_slack {b : Plan Ω U H} (hb : M.Adapted b) :
    E μ (fun ω => ∑ t, M.T b t ω * sq (M.δ μ t ω)) - 2 * E μ (fun ω => ∑ t, M.C t ω)
    = E μ (fun ω => ∑ t, ∑ u, M.w b u t ω * sq (fun i => M.δ μ t ω i - M.δu μ u t ω i))
    + E μ (fun ω => ∑ t, ∑ u, (M.w b u t ω * sq (M.δu μ u t ω) - 2 * (I (b u t ω) * M.g u t ω)))
    + 2 * (∑ u, E μ (fun ω => ∑ t, I (b u t ω) * (M.g u t ω - M.p u t ω)))
    + 2 * E μ (fun ω => ∑ t, ((∑ u, I (b u t ω) * M.p u t ω) - M.R t ω))
    + 2 * E μ (fun ω => ∑ t, (M.R t ω - M.C t ω)) := by
  have proj : E μ (fun ω => ∑ t, M.T b t ω * sq (M.δ μ t ω))
      = E μ (fun ω => ∑ t, ∑ u, M.w b u t ω * sq (M.δu μ u t ω))
      + E μ (fun ω => ∑ t, ∑ u, M.w b u t ω * sq (fun i => M.δ μ t ω i - M.δu μ u t ω i)) := by
    simp only [T, sum_mul]
    simp only [E_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    have := M.E_projection μ hb u t (h := fun _ => 1) (fun _ _ _ => rfl)
    simpa only [one_mul] using this
  have swap : (∑ u, E μ (fun ω => ∑ t, I (b u t ω) * (M.g u t ω - M.p u t ω)))
      = E μ (fun ω => ∑ t, ∑ u, I (b u t ω) * (M.g u t ω - M.p u t ω)) := by
    rw [← E_sum]; congr 1; funext ω; exact sum_comm
  rw [proj, swap]
  simp only [← E_const_mul, ← E_sub, ← E_add]
  congr 1; funext ω
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

/-- **Equality case** of the ex ante bundled bound: complete active reports, exact
instrumental value, binding participation, and no financing wedge. -/
theorem bundled_eq_iff {b : Plan Ω U H} (hb : M.Adapted b) (hv : M.ValueBound μ b)
    (hf : M.Financing b)
    (hIR : ∀ u, 0 ≤ E μ (fun ω => ∑ t, I (b u t ω) * (M.g u t ω - M.p u t ω))) :
    2 * E μ (fun ω => ∑ t, M.C t ω) = E μ (fun ω => ∑ t, M.T b t ω * sq (M.δ μ t ω)) ↔
      (∀ u t ω, b u t ω = true → ∀ i, M.δu μ u t ω i = M.δ μ t ω i) ∧
      (∀ u t ω, b u t ω = true → M.g u t ω = M.τ u t ω * sq (M.δu μ u t ω) / 2) ∧
      (∀ u, E μ (fun ω => ∑ t, I (b u t ω) * (M.g u t ω - M.p u t ω)) = 0) ∧
      (∀ t ω, (∑ u, I (b u t ω) * M.p u t ω) = M.R t ω) ∧
      (∀ t ω, M.R t ω = M.C t ω) := by
  -- an expectation of a double sum of nonnegative terms
  have dbl : ∀ (κ : Type _) [Fintype κ] (f : Fin H → κ → Ω → ℝ), (∀ t k ω, 0 ≤ f t k ω) →
      0 ≤ E μ (fun ω => ∑ t, ∑ k, f t k ω) ∧
      (E μ (fun ω => ∑ t, ∑ k, f t k ω) = 0 ↔ ∀ t k ω, f t k ω = 0) := by
    intro κ _ f hf0
    have n : ∀ ω, 0 ≤ ∑ t, ∑ k, f t k ω := fun ω =>
      sum_nonneg fun t _ => sum_nonneg fun k _ => hf0 t k ω
    refine ⟨E_nonneg μ n, (E_eq_zero_iff μ n).trans ?_⟩
    constructor
    · intro h t k ω
      have h1 := (sum_eq_zero_iff_of_nonneg fun t _ => sum_nonneg fun k _ => hf0 t k ω).mp
        (h ω) t (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg fun k _ => hf0 t k ω).mp h1 k (mem_univ _)
    · intro h ω
      exact sum_eq_zero fun t _ => sum_eq_zero fun k _ => h t k ω
  have sgl : ∀ (f : Fin H → Ω → ℝ), (∀ t ω, 0 ≤ f t ω) →
      0 ≤ E μ (fun ω => ∑ t, f t ω) ∧ (E μ (fun ω => ∑ t, f t ω) = 0 ↔ ∀ t ω, f t ω = 0) := by
    intro f hf0
    have n : ∀ ω, 0 ≤ ∑ t, f t ω := fun ω => sum_nonneg fun t _ => hf0 t ω
    refine ⟨E_nonneg μ n, (E_eq_zero_iff μ n).trans ?_⟩
    constructor
    · intro h t ω
      exact (sum_eq_zero_iff_of_nonneg fun t _ => hf0 t ω).mp (h ω) t (mem_univ _)
    · intro h ω; exact sum_eq_zero fun t _ => h t ω
  have A := dbl U (fun t u ω => M.w b u t ω * sq (fun i => M.δ μ t ω i - M.δu μ u t ω i))
    (fun t u ω => mul_nonneg (M.w_nonneg b u t ω) (sq_nonneg' _))
  have B := dbl U (fun t u ω => M.w b u t ω * sq (M.δu μ u t ω) - 2 * (I (b u t ω) * M.g u t ω))
    (fun t u ω => sub_nonneg.mpr (M.two_gain_le μ hv u t ω))
  have Cc : 0 ≤ ∑ u, E μ (fun ω => ∑ t, I (b u t ω) * (M.g u t ω - M.p u t ω)) :=
    sum_nonneg fun u _ => hIR u
  have Cz := sum_eq_zero_iff_of_nonneg (s := (univ : Finset U)) (fun u _ => hIR u)
  have D := sgl (fun t ω => (∑ u, I (b u t ω) * M.p u t ω) - M.R t ω)
    (fun t ω => sub_nonneg.mpr (hf t ω).1)
  have F := sgl (fun t ω => M.R t ω - M.C t ω) (fun t ω => sub_nonneg.mpr (hf t ω).2)
  have key := M.bundled_slack μ hb
  have hA : (∀ t u ω, M.w b u t ω * sq (fun i => M.δ μ t ω i - M.δu μ u t ω i) = 0) ↔
      (∀ u t ω, b u t ω = true → ∀ i, M.δu μ u t ω i = M.δ μ t ω i) := by
    have one : ∀ t u ω, M.w b u t ω * sq (fun i => M.δ μ t ω i - M.δu μ u t ω i) = 0 ↔
        (b u t ω = true → ∀ i, M.δu μ u t ω i = M.δ μ t ω i) := by
      intro t u ω
      unfold w
      cases b u t ω
      · simp [I]
      · simp only [I, ite_true, one_mul, true_implies, mul_eq_zero, (M.τ_pos u t ω).ne',
          false_or, sq_eq_zero_iff, sub_eq_zero]
        exact forall_congr' fun _ => eq_comm
    exact ⟨fun h u t ω => (one t u ω).mp (h t u ω), fun h t u ω => (one t u ω).mpr (h u t ω)⟩
  have hB : (∀ t u ω, M.w b u t ω * sq (M.δu μ u t ω) - 2 * (I (b u t ω) * M.g u t ω) = 0) ↔
      (∀ u t ω, b u t ω = true → M.g u t ω = M.τ u t ω * sq (M.δu μ u t ω) / 2) := by
    have one : ∀ t u ω,
        M.w b u t ω * sq (M.δu μ u t ω) - 2 * (I (b u t ω) * M.g u t ω) = 0 ↔
        (b u t ω = true → M.g u t ω = M.τ u t ω * sq (M.δu μ u t ω) / 2) := by
      intro t u ω
      unfold w
      cases b u t ω
      · simp [I]
      · simp only [I, ite_true, one_mul, true_implies]
        constructor <;> intro h <;> linarith
    exact ⟨fun h u t ω => (one t u ω).mp (h t u ω), fun h t u ω => (one t u ω).mpr (h u t ω)⟩
  have hD : (∀ t ω, (∑ u, I (b u t ω) * M.p u t ω) - M.R t ω = 0) ↔
      (∀ t ω, (∑ u, I (b u t ω) * M.p u t ω) = M.R t ω) := by
    simp only [sub_eq_zero]
  have hF : (∀ t ω, M.R t ω - M.C t ω = 0) ↔ (∀ t ω, M.R t ω = M.C t ω) := by
    simp only [sub_eq_zero]
  rw [← hA, ← hB, ← hD, ← hF, ← A.2, ← B.2, ← D.2, ← F.2]
  have hC : (∀ u, E μ (fun ω => ∑ t, I (b u t ω) * (M.g u t ω - M.p u t ω)) = 0) ↔
      (∑ u, E μ (fun ω => ∑ t, I (b u t ω) * (M.g u t ω - M.p u t ω))) = 0 := by
    rw [Cz]; simp
  rw [hC]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [A.1, B.1, D.1, F.1]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [h1, h2, h3, h4, h5] at key
    linarith

end Market

/-! ## The finite counterexample: bundling without date-by-date participation

Two dates, one unit, one asset, unit tolerance, four equiprobable states. Public
information is trivial. The drift is `±1` at the first date and `±2` at the second; the unit
learns each sign when it arrives. Fee = receipts = cost = 1 per date; gains are `1/2, 2`. -/

namespace Counterexample

abbrev S := Bool × Bool

def law : Law S where
  P := fun _ => 1 / 4
  pos := fun _ => by norm_num
  sum_one := by simp

def sign (x : Bool) : ℝ := if x then 1 else -1

/-- What the unit knows: the first sign at date 0, both signs at date 1. -/
def info (t : Fin 2) : Setoid S where
  r := fun x y => x.1 = y.1 ∧ (t = 1 → x.2 = y.2)
  iseqv :=
    ⟨fun _ => ⟨rfl, fun _ => rfl⟩,
     fun h => ⟨h.1.symm, fun k => (h.2 k).symm⟩,
     fun h h' => ⟨h.1.trans h'.1, fun k => (h.2 k).trans (h'.2 k)⟩⟩

def M : Market S Unit Unit 2 where
  F := fun _ => ⊤
  G := fun _ t => info t
  m := fun t ω _ => if t = 0 then sign ω.1 else 2 * sign ω.2
  τ := fun _ _ _ => 1
  g := fun _ t _ => if t = 0 then 1 / 2 else 2
  p := fun _ _ _ => 1
  R := fun _ _ => 1
  C := fun _ _ => 1
  G_le_F := fun _ _ _ _ _ => trivial
  G_mono := fun _ s t hst x y h => by
    refine ⟨h.1, fun hs => h.2 ?_⟩
    subst hs
    exact le_antisymm (Fin.le_last t) hst
  τ_pos := fun _ _ _ => by norm_num
  τ_meas := fun _ _ _ _ _ => rfl

/-- Stay at both dates. -/
def stay : Market.Plan S Unit 2 := fun _ _ _ => true

lemma delta_eq (t : Fin 2) (ω : S) : M.δ law t ω () = M.m t ω () := by
  have h0 : E law (fun x => M.m t x ()) = 0 := by
    fin_cases t <;>
      simp [E, law, M, sign, Fintype.sum_prod_type]
  have htop : cell (M.F t) ω = fun _ => (1 : ℝ) := by
    funext x
    have : (M.F t).r ω x := trivial
    simp [cell, this]
  simp only [Market.δ, CE, htop, one_mul, h0, zero_div, sub_zero]

/-- Reports are complete. -/
lemma deltau_eq (t : Fin 2) (ω : S) : M.δu law () t ω () = M.δ law t ω () := by
  have hm : Meas (M.G () t) (fun x => M.δ law t x ()) := by
    intro x y h
    change x.1 = y.1 ∧ (t = 1 → x.2 = y.2) at h
    simp only [delta_eq]
    fin_cases t
    · simp [M, h.1]
    · simp [M, h.2 rfl]
  exact congrFun (CE_of_meas law hm) ω

lemma sq_delta (t : Fin 2) (ω : S) :
    sq (M.δ law t ω) = if t = 0 then 1 else 4 := by
  have : sq (M.δ law t ω) = (M.m t ω ()) ^ 2 := by simp [sq, delta_eq]
  rw [this]
  obtain ⟨a, b⟩ := ω
  fin_cases t <;> cases a <;> cases b <;> norm_num [M, sign]

lemma sq_deltau (t : Fin 2) (ω : S) : sq (M.δu law () t ω) = if t = 0 then 1 else 4 := by
  have : M.δu law () t ω = M.δ law t ω := funext fun _ => deltau_eq t ω
  rw [this, sq_delta]

/-- The value bound binds at every date. -/
lemma gain_binds (t : Fin 2) (ω : S) :
    M.g () t ω = M.τ () t ω * sq (M.δu law () t ω) / 2 := by
  rw [sq_deltau]; fin_cases t <;> norm_num [M]

lemma valueBound : M.ValueBound law stay := fun _ t ω _ => (gain_binds t ω).le

lemma financing : M.Financing stay := by
  intro t ω; norm_num [M, stay, I]

lemma F_mono : ∀ s t : Fin 2, s ≤ t → M.F t ≤ M.F s := fun _ _ _ => le_refl _

lemma value_eq (b : Fin 2 → S → Bool) :
    M.value law () b = E law (fun ω => I (b 1 ω) - I (b 0 ω) / 2) := by
  unfold Market.value
  congr 1; funext ω
  norm_num [Fin.sum_univ_two, M]; ring

/-- With forfeiture, staying at both dates is an optimal exit plan. -/
theorem stay_optimal : M.Optimal law () (stay ()) := by
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun b' hb' => ?_⟩
  rw [value_eq, value_eq]
  refine E_mono law fun ω => ?_
  have h := hb'.irreversible 0 1 ω (Fin.zero_le _)
  cases h0 : b' 0 ω <;> cases h1 : b' 1 ω <;> simp_all [I, stay]; norm_num

/-- The bundled theorem applies to this example. -/
theorem bundled_holds :
    2 * E law (fun ω => ∑ t, M.C t ω)
      ≤ E law (fun ω => ∑ t, M.T stay t ω * sq (M.δ law t ω)) :=
  (M.bundled_of_optimal_exit law (b := stay) (fun _ => stay_optimal)
    valueBound financing F_mono).1

/-- Over the contract the comparison reads `4 ≤ 5`. -/
theorem bundled_numbers :
    2 * E law (fun ω => ∑ t, M.C t ω) = 4 ∧
    E law (fun ω => ∑ t, M.T stay t ω * sq (M.δ law t ω)) = 5 := by
  have e1 : (fun ω : S => ∑ t, M.C t ω) = fun _ => 2 := by
    funext ω; norm_num [M]
  have e2 : (fun ω => ∑ t, M.T stay t ω * sq (M.δ law t ω)) = fun _ => 5 := by
    funext ω
    rw [Fin.sum_univ_two, sq_delta, sq_delta]
    norm_num [Market.T, Market.w, stay, I, M]
  rw [e1, e2, E_const, E_const]; norm_num

/-- **The date-by-date bound is false** at the first date (`2 ≤ 1`), although every unit
participates optimally, reports are complete, the value bound binds and fees finance cost. -/
theorem datewise_fails (ω : S) :
    ¬ 2 * M.C 0 ω ≤ ∑ u, M.w stay u 0 ω * sq (M.δu law u 0 ω) := by
  have : (∑ u, M.w stay u 0 ω * sq (M.δu law u 0 ω)) = 1 := by
    rw [Fintype.sum_unique]
    show M.w stay () 0 ω * sq (M.δu law () 0 ω) = 1
    rw [sq_deltau]
    norm_num [Market.w, stay, I, M]
  rw [this]; norm_num [M]

/-- The conditional date-by-date bound is false as well. -/
theorem datewise_conditional_fails (ω : S) :
    ¬ 2 * CE law (M.F 0) (M.C 0) ω
        ≤ CE law (M.F 0) (fun x => M.T stay 0 x * sq (M.δ law 0 x)) ω := by
  have h1 : CE law (M.F 0) (M.C 0) = fun _ => (1 : ℝ) := CE_of_meas law fun _ _ _ => rfl
  have h2 : (fun x => M.T stay 0 x * sq (M.δ law 0 x)) = fun _ => (1 : ℝ) := by
    funext x; rw [sq_delta]; norm_num [Market.T, Market.w, stay, I, M]
  have h3 : CE law (M.F 0) (fun _ : S => (1 : ℝ)) = fun _ => 1 :=
    CE_of_meas law fun _ _ _ => rfl
  rw [h1, h2, h3]; norm_num

/-- The missing hypothesis: the first fee exceeds the first gain. -/
theorem datewise_participation_fails (ω : S) : ¬ M.p () 0 ω ≤ M.g () 0 ω := by
  norm_num [M]

/-- **Without bundling** (refusing one date keeps the others), every optimal adapted purchase
plan refuses the first date, so the first fee is not paid and the cost is not financed. -/
theorem unbundled_refuses (b : Fin 2 → S → Bool) (hb : ∀ t, Meas (M.G () t) (b t))
    (hopt : ∀ b' : Fin 2 → S → Bool, (∀ t, Meas (M.G () t) (b' t)) →
      M.value law () b' ≤ M.value law () b) (ω : S) :
    b 0 ω = false ∧ ∑ _u : Unit, I (b 0 ω) * M.p () 0 ω < M.C 0 ω := by
  have first : ∀ ω, b 0 ω = false := by
    have h := hopt (Function.update b 0 (fun _ => false)) (by
      intro t
      by_cases ht : t = 0
      · subst ht; rw [Function.update_self]; intro _ _ _; rfl
      · rw [Function.update_of_ne ht]; exact hb t)
    rw [value_eq, value_eq, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), E_sub, E_sub] at h
    have z : E law (fun ω => I false / 2) = 0 := by simp [I, E]
    have n : ∀ ω, 0 ≤ I (b 0 ω) / 2 := fun ω => div_nonneg (I_nonneg _) (by norm_num)
    have h0 : E law (fun ω => I (b 0 ω) / 2) = 0 :=
      le_antisymm (by linarith) (E_nonneg law n)
    intro ω
    have := (E_eq_zero_iff law n).mp h0 ω
    cases hbω : b 0 ω
    · rfl
    · norm_num [I, hbω] at this
  refine ⟨first ω, ?_⟩
  simp [first ω, I, M]

end Counterexample

end LawI

/-! ## Axiom audit -/

#print axioms LawI.projection
#print axioms LawI.quadratic_value
#print axioms LawI.Market.datewise
#print axioms LawI.Market.datewise_condFee
#print axioms LawI.Market.public_tolerance
#print axioms LawI.Market.bundled_ex_ante
#print axioms LawI.Market.bundled_tail
#print axioms LawI.Market.exists_optimal
#print axioms LawI.Market.continuationIR_of_optimal
#print axioms LawI.Market.bundled_of_optimal_exit
#print axioms LawI.Market.bundled_slack
#print axioms LawI.Market.bundled_eq_iff
#print axioms LawI.Counterexample.stay_optimal
#print axioms LawI.Counterexample.bundled_holds
#print axioms LawI.Counterexample.bundled_numbers
#print axioms LawI.Counterexample.datewise_fails
#print axioms LawI.Counterexample.datewise_conditional_fails
#print axioms LawI.Counterexample.datewise_participation_fails
#print axioms LawI.Counterexample.unbundled_refuses
