import Mathlib

/-!
# Malik and Mishra (2021), Remark 1: with two agents a desirable mechanism exists

Source: K. Malik and D. Mishra, "Pareto efficient combinatorial auctions: dichotomous preferences
without quasilinearity", JET 191 (2021), 105128; read in arXiv 2009.12114v1, p. 26: "We do not know if the
impossibility result holds for n = 2 or n = 3 when m > 2, but we conjecture that it does not."

This file is the case `n = 2`, for every finite set of at least two objects. There is a preference `R0`
that meets the assumptions of their Theorem 4 (classical, heterogeneous demand, strict decreasing marginal
WP, strict positive income effect) and a desirable mechanism on `(D^QL ∪ {R0})²`. The case `n = 3` is
not treated here.

`R0`: one object `o` is special. All bundles with `o` are alike, and all other nonempty bundles are alike.
Mechanism: for a bundle an agent pays the most the other agent would pay to add it when that agent already
has the remaining objects for nothing.
-/

open Finset

namespace MalikMishraTwo

variable {M : Type} [Fintype M] [DecidableEq M]

/-! ## Definitions of the paper -/

/-- an outcome of one agent: a bundle and a payment -/
abbrev Outcome (M : Type) := Finset M × ℝ

/-- a preference relation; `R x y` says that `x` is at least as good as `y` -/
abbrev Pref (M : Type) := Outcome M → Outcome M → Prop

/-- strict part -/
def Strict (R : Pref M) (x y : Outcome M) : Prop := R x y ∧ ¬ R y x

/-- indifference -/
def Indiff (R : Pref M) (x y : Outcome M) : Prop := R x y ∧ R y x

/-- Definition 1. The set of bundles is finite, so a set of outcomes is closed when its payments are, for
each bundle. -/
structure IsClassical (R : Pref M) : Prop where
  complete : ∀ x y, R x y ∨ R y x
  trans : ∀ x y z, R x y → R y z → R x z
  mono_pay : ∀ A t t', t < t' → Strict R (A, t) (A, t')
  mono_set : ∀ A A' t, A' ⊆ A → R (A, t) (A', t)
  closed_up : ∀ z A, IsClosed {t | R (A, t) z}
  closed_low : ∀ z A, IsClosed {t | R z (A, t)}
  finite : ∀ A A' t, ∃ t' t'', R (A', t') (A, t) ∧ R (A, t) (A', t'')

/-- `x` is the willingness to pay at `t` for the bundle `A` (unique by monotonicity) -/
def IsWP (R : Pref M) (A : Finset M) (t x : ℝ) : Prop := Indiff R (A, t + x) (∅, t)

/-- `D^QL`: classical, dichotomous (Definition 3), with a willingness to pay that does not depend on the
payment -/
def QLDichotomous (R : Pref M) : Prop :=
  IsClassical R ∧ ∃ (S : Set (Finset M)) (w : ℝ), S.Nonempty ∧ ∅ ∉ S ∧ 0 < w ∧
    (∀ A ∈ S, ∀ t, IsWP R A t w) ∧ ∀ A ∉ S, ∀ t, IsWP R A t 0

/-- Definition 7 -/
def HeterogeneousDemand (R : Pref M) : Prop :=
  ∃ a b x y, IsWP R {a} 0 x ∧ IsWP R {b} 0 y ∧ x ≠ y

/-- Definition 8, for two different objects -/
def StrictDecreasingMarginalWP (R : Pref M) : Prop :=
  ∀ a b, a ≠ b → ∀ x y z, IsWP R {a} 0 x → IsWP R {b} 0 y → IsWP R {a, b} 0 z → z < x + y

/-- Definition 9 -/
def StrictPositiveIncomeEffect (R : Pref M) : Prop :=
  ∀ a b t t', t < t' → Indiff R ({b}, t') ({a}, t) → ∀ δ, 0 < δ → Strict R ({b}, t' - δ) ({a}, t - δ)

/-- an outcome profile is feasible if no object is given twice -/
def Feasible {n : ℕ} (A : Fin n → Finset M) : Prop := ∀ i j, i ≠ j → Disjoint (A i) (A j)

/-- Pareto efficiency of an outcome profile, with the seller's revenue counted -/
def ParetoEfficient {n : ℕ} (R : Fin n → Pref M) (A : Fin n → Finset M) (t : Fin n → ℝ) : Prop :=
  ¬ ∃ (A' : Fin n → Finset M) (t' : Fin n → ℝ), Feasible A' ∧ (∀ i, R i (A' i, t' i) (A i, t i)) ∧
    ∑ i, t i ≤ ∑ i, t' i ∧ ((∃ i, Strict (R i) (A' i, t' i) (A i, t i)) ∨ ∑ i, t i < ∑ i, t' i)

/-- Definition 2: a desirable mechanism on `T^n` -/
structure Desirable (T : Set (Pref M)) {n : ℕ} (f : (Fin n → Pref M) → Fin n → Finset M)
    (p : (Fin n → Pref M) → Fin n → ℝ) : Prop where
  feasible : ∀ R : Fin n → Pref M, (∀ i, R i ∈ T) → Feasible (f R)
  dsic : ∀ R : Fin n → Pref M, (∀ i, R i ∈ T) → ∀ i, ∀ R' ∈ T,
    R i (f R i, p R i) (f (Function.update R i R') i, p (Function.update R i R') i)
  efficient : ∀ R : Fin n → Pref M, (∀ i, R i ∈ T) → ParetoEfficient R (f R) (p R)
  ir : ∀ R : Fin n → Pref M, (∀ i, R i ∈ T) → ∀ i, R i (f R i, p R i) (∅, 0)
  no_subsidy : ∀ R : Fin n → Pref M, (∀ i, R i ∈ T) → ∀ i, 0 ≤ p R i

/-- the assumptions of Theorem 4 on `R0` -/
structure Admissible (R : Pref M) : Prop where
  classical : IsClassical R
  heterogeneous : HeterogeneousDemand R
  decreasing : StrictDecreasingMarginalWP R
  income : StrictPositiveIncomeEffect R

/-! ## The preference `R0` -/

/-- a bundle with `o` at price `t` is as good as another nonempty bundle at price `k t` -/
noncomputable def k (t : ℝ) : ℝ := (3 * t - √(t ^ 2 + 2)) / 2

lemma sq_pos' (t : ℝ) : 0 < √(t ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)

lemma abs_lt_s (t : ℝ) : |t| < √(t ^ 2 + 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

/-- the income effect -/
lemma k_gap {t t' : ℝ} (h : t < t') : t' - t < k t' - k t := by
  have a := abs_lt_s t; have b := abs_lt_s t'
  have a' := (abs_lt.mp a).1; have b' := (abs_lt.mp b).2
  have e : (√(t' ^ 2 + 2) - √(t ^ 2 + 2)) * (√(t' ^ 2 + 2) + √(t ^ 2 + 2)) = (t' - t) * (t' + t) := by
    have h1 := Real.sq_sqrt (show 0 ≤ t ^ 2 + 2 by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ t' ^ 2 + 2 by positivity)
    linear_combination h2 - h1
  have p : 0 < √(t' ^ 2 + 2) + √(t ^ 2 + 2) := add_pos (sq_pos' _) (sq_pos' _)
  have q : √(t' ^ 2 + 2) - √(t ^ 2 + 2) < t' - t := by
    by_contra hc
    push Not at hc
    have h1 := mul_le_mul_of_nonneg_right hc p.le
    have h2 : (t' - t) * (t' + t) < (t' - t) * (√(t' ^ 2 + 2) + √(t ^ 2 + 2)) :=
      mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp a).2]) (by linarith)
    linarith
  simp only [k]; linarith

lemma k_mono : StrictMono k := fun t t' h => by linarith [k_gap h]

lemma k_lt (t : ℝ) : k t < t := by
  have := (abs_lt.mp (abs_lt_s t)).2; simp only [k]; linarith

lemma k_cont : Continuous k := by unfold k; fun_prop

lemma k_half : k (1 / 2) = 0 := by
  have : √((1 / 2 : ℝ) ^ 2 + 2) = 3 / 2 := by
    rw [show ((1 / 2 : ℝ) ^ 2 + 2) = (3 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simp only [k, this]; norm_num

lemma k_large (c : ℝ) : c ≤ k (|c| + 1) := by
  have h : √((|c| + 1) ^ 2 + 2) ≤ |c| + 1 + 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [abs_nonneg c]
  have := le_abs_self c; have := abs_nonneg c
  simp only [k]; linarith

lemma exists_V : ∃ V, k V = 1 := by
  have h := intermediate_value_Icc (show (1:ℝ) ≤ |1| + 1 by simp) k_cont.continuousOn
  obtain ⟨V, -, hV⟩ := h ⟨(k_lt 1).le, k_large 1⟩
  exact ⟨V, hV⟩

/-- willingness to pay for a bundle with `o` -/
noncomputable def V : ℝ := exists_V.choose
lemma k_V : k V = 1 := exists_V.choose_spec
lemma one_lt_V : 1 < V := by have := k_lt V; rwa [k_V] at this

/-- a utility function for `R0` -/
noncomputable def U0 (o : M) (A : Finset M) (t : ℝ) : ℝ :=
  if o ∈ A then -k t else if A = ∅ then -t - 1 else -t

lemma U0_o {o : M} {A : Finset M} (h : o ∈ A) (t : ℝ) : U0 o A t = -k t := by simp [U0, h]
lemma U0_e (o : M) (t : ℝ) : U0 o ∅ t = -t - 1 := by simp [U0]
lemma U0_n {o : M} {A : Finset M} (h : o ∉ A) (h' : A ≠ ∅) (t : ℝ) : U0 o A t = -t := by simp [U0, h, h']

/-- the three kinds of bundles -/
lemma U0_cases (o : M) (A : Finset M) : (o ∈ A ∧ ∀ t, U0 o A t = -k t) ∨
    (o ∉ A ∧ A = ∅ ∧ ∀ t, U0 o A t = -t - 1) ∨ (o ∉ A ∧ A ≠ ∅ ∧ ∀ t, U0 o A t = -t) := by
  by_cases h : o ∈ A
  · exact Or.inl ⟨h, U0_o h⟩
  · by_cases h' : A = ∅
    · subst h'; exact Or.inr (Or.inl ⟨h, rfl, U0_e o⟩)
    · exact Or.inr (Or.inr ⟨h, h', U0_n h h'⟩)

/-- the preference `R0` -/
def R0 (o : M) : Pref M := fun x y => U0 o y.1 y.2 ≤ U0 o x.1 x.2

lemma U0_anti (o : M) (A : Finset M) : StrictAnti (U0 o A) := by
  intro t t' h
  rcases U0_cases o A with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e, e]
  · linarith [k_mono h]
  · linarith
  · linarith

lemma U0_cont (o : M) (A : Finset M) : Continuous (U0 o A) := by
  rcases U0_cases o A with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [funext e]
  · exact k_cont.neg
  · fun_prop
  · fun_prop

lemma R0_classical (o : M) : IsClassical (R0 o) where
  complete x y := le_total _ _
  trans x y z h h' := le_trans h' h
  mono_pay A t t' h := ⟨(U0_anti o A h).le, not_le.mpr (U0_anti o A h)⟩
  mono_set A A' t h := by
    show U0 o A' t ≤ U0 o A t
    rcases U0_cases o A with ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, a', e⟩ <;>
    rcases U0_cases o A' with ⟨b, e'⟩ | ⟨b, b', e'⟩ | ⟨b, b', e'⟩ <;> rw [e, e']
    all_goals first
      | linarith [k_lt t]
      | exact absurd (h b) a
      | (exfalso; subst a'; exact b' (subset_empty.mp h))
  closed_up z A := isClosed_le continuous_const (U0_cont o A)
  closed_low z A := isClosed_le (U0_cont o A) continuous_const
  finite A A' t := by
    show ∃ t' t'', U0 o A t ≤ U0 o A' t' ∧ U0 o A' t'' ≤ U0 o A t
    generalize U0 o A t = c
    rcases U0_cases o A' with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> simp only [e]
    · exact ⟨-c, |-c| + 1, by linarith [k_lt (-c)], by linarith [k_large (-c)]⟩
    · exact ⟨-c - 1, -c - 1, by linarith, by linarith⟩
    · exact ⟨-c, -c, by linarith, by linarith⟩

lemma wp_o {o : M} {A : Finset M} (h : o ∈ A) : IsWP (R0 o) A 0 V := by
  constructor <;> simp [R0, U0_o h, U0_e, k_V]

lemma wp_n {o : M} {A : Finset M} (h : o ∉ A) (h' : A ≠ ∅) : IsWP (R0 o) A 0 1 := by
  constructor <;> simp [R0, U0_n h h', U0_e]

lemma wp_unique {R : Pref M} (h : IsClassical R) {A : Finset M} {t x y : ℝ} (hx : IsWP R A t x)
    (hy : IsWP R A t y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with l | l
  · exact (h.mono_pay A (t + x) (t + y) (by linarith)).2 (h.trans _ _ _ hy.1 hx.2)
  · exact (h.mono_pay A (t + y) (t + x) (by linarith)).2 (h.trans _ _ _ hx.1 hy.2)

lemma R0_admissible (hM : 2 ≤ Fintype.card M) (o : M) : Admissible (R0 o) where
  classical := R0_classical o
  heterogeneous := by
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card M by omega) o
    exact ⟨o, b, V, 1, wp_o (by simp), wp_n (by simp [hb.symm]) (by simp), one_lt_V.ne'⟩
  decreasing := by
    intro a b hab x y z hx hy hz
    have u := fun {A : Finset M} {x y : ℝ} => wp_unique (R0_classical o) (A := A) (t := 0) (x := x) (y := y)
    have v := one_lt_V
    by_cases ha : o = a
    · subst ha
      rw [u hx (wp_o (by simp)), u hy (wp_n (by simp [hab]) (by simp)), u hz (wp_o (by simp))]; linarith
    · by_cases hb : o = b
      · subst hb
        rw [u hx (wp_n (by simp [ha]) (by simp)), u hy (wp_o (by simp)), u hz (wp_o (by simp))]; linarith
      · rw [u hx (wp_n (by simp [ha]) (by simp)), u hy (wp_n (by simp [hb]) (by simp)),
          u hz (wp_n (by simp [ha, hb]) (by simp))]; norm_num
  income := by
    intro a b t t' h hI δ hδ
    have e : U0 o {b} t' = U0 o {a} t := le_antisymm hI.2 hI.1
    suffices hs : U0 o {a} (t - δ) < U0 o {b} (t' - δ) from ⟨hs.le, not_le.mpr hs⟩
    by_cases hb : o = b
    · by_cases ha : o = a
      · rw [U0_o (by simp [hb]), U0_o (by simp [ha])] at e
        exact absurd (k_mono h) (by linarith)
      · subst hb
        have h1 := fun r => U0_o (o := o) (A := {o}) (mem_singleton_self o) r
        have h2 := fun r => U0_n (o := o) (A := {a}) (by simpa using ha) (singleton_ne_empty a) r
        rw [h1, h2] at e ⊢
        have := k_gap (show t' - δ < t' by linarith)
        linarith
    · by_cases ha : o = a
      · rw [U0_n (by simp [hb]) (by simp), U0_o (by simp [ha])] at e
        linarith [k_lt t]
      · rw [U0_n (by simp [hb]) (by simp), U0_n (by simp [ha]) (by simp)] at e
        linarith

/-! ## Quasilinear dichotomous preferences -/

/-- value `w` on `S`, zero elsewhere -/
noncomputable def val (S : Set (Finset M)) (w : ℝ) (A : Finset M) : ℝ := by
  classical exact if A ∈ S then w else 0

lemma val_in {S : Set (Finset M)} {A : Finset M} (h : A ∈ S) (w : ℝ) : val S w A = w := by simp [val, h]
lemma val_out {S : Set (Finset M)} {A : Finset M} (h : A ∉ S) (w : ℝ) : val S w A = 0 := by simp [val, h]

structure Code (R : Pref M) (S : Set (Finset M)) (w : ℝ) : Prop where
  pos : 0 < w
  empty : ∅ ∉ S
  up : ∀ A B, A ⊆ B → A ∈ S → B ∈ S
  univ : univ ∈ S
  rel : ∀ A s B t, R (A, s) (B, t) ↔ val S w B - t ≤ val S w A - s

lemma exists_code {R : Pref M} (h : QLDichotomous R) : ∃ S w, Code R S w := by
  obtain ⟨hc, S, w, hS, he, hw, h1, h2⟩ := h
  have wp : ∀ A t, IsWP R A t (val S w A) := fun A t => by
    by_cases hA : A ∈ S
    · rw [val_in hA]; exact h1 A hA t
    · rw [val_out hA]; exact h2 A hA t
  have ind : ∀ A s, Indiff R (A, s) (∅, s - val S w A) := fun A s => by
    have := wp A (s - val S w A); rwa [IsWP, sub_add_cancel] at this
  have em : ∀ s t, R (∅, s) (∅, t) ↔ s ≤ t := fun s t => by
    constructor
    · intro hr; by_contra hl; exact (hc.mono_pay ∅ t s (not_le.mp hl)).2 hr
    · intro hl
      rcases hl.lt_or_eq with l | l
      · exact (hc.mono_pay ∅ s t l).1
      · rw [l]; exact (hc.complete _ _).elim id id
  have rel : ∀ A s B t, R (A, s) (B, t) ↔ val S w B - t ≤ val S w A - s := fun A s B t => by
    constructor
    · intro hr
      have := (em _ _).mp (hc.trans _ _ _ (ind A s).2 (hc.trans _ _ _ hr (ind B t).1)); linarith
    · intro hl
      exact hc.trans _ _ _ (ind A s).1 (hc.trans _ _ _ ((em _ _).mpr (by linarith)) (ind B t).2)
  have up : ∀ A B, A ⊆ B → A ∈ S → B ∈ S := fun A B hAB hA => by
    by_contra hB
    have := (rel _ _ _ _).mp (hc.mono_set B A 0 hAB)
    rw [val_in hA, val_out hB] at this; linarith
  obtain ⟨A, hA⟩ := hS
  exact ⟨S, w, hw, he, up, up A _ (subset_univ A) hA, rel⟩

lemma val_nonneg {R : Pref M} {S : Set (Finset M)} {w : ℝ} (c : Code R S w) (A : Finset M) :
    0 ≤ val S w A ∧ val S w A ≤ w := by
  by_cases h : A ∈ S
  · rw [val_in h]; exact ⟨c.pos.le, le_rfl⟩
  · rw [val_out h]; exact ⟨le_rfl, c.pos.le⟩

lemma val_mono {R : Pref M} {S : Set (Finset M)} {w : ℝ} (c : Code R S w) {A B : Finset M} (h : A ⊆ B) :
    val S w A ≤ val S w B := by
  by_cases hA : A ∈ S
  · rw [val_in hA, val_in (c.up A B h hA)]
  · rw [val_out hA]; exact (val_nonneg c B).1

/-! ## Prices -/

/-- the price of a bundle against `R0` -/
noncomputable def q0 (o : M) (A : Finset M) : ℝ := if o ∉ A then 0 else if A = univ then V else 1 / 2

lemma q0_out {o : M} {A : Finset M} (h : o ∉ A) : q0 o A = 0 := by simp [q0, h]
lemma q0_univ (o : M) : q0 o univ = V := by simp [q0]
lemma q0_in {o : M} {A : Finset M} (h : o ∈ A) (h' : A ≠ univ) : q0 o A = 1 / 2 := by simp [q0, h, h']
lemma q0_half {o : M} {A : Finset M} (h : o ∈ A) : 1 / 2 ≤ q0 o A := by
  by_cases h' : A = univ
  · subst h'; rw [q0_univ]; linarith [one_lt_V]
  · rw [q0_in h h']
lemma q0_nonneg (o : M) (A : Finset M) : 0 ≤ q0 o A := by
  by_cases h : o ∈ A
  · linarith [q0_half h]
  · rw [q0_out h]

/-- the price of a bundle against a dichotomous preference -/
noncomputable def qd (S : Set (Finset M)) (w : ℝ) (A : Finset M) : ℝ := w - val S w Aᶜ

/-- both agents get a best bundle at their prices, and no other division raises more -/
structure Good (R₁ R₂ : Pref M) (q₁ q₂ : Finset M → ℝ) (A₁ A₂ : Finset M) : Prop where
  disj : Disjoint A₁ A₂
  best₁ : ∀ B, R₁ (A₁, q₁ A₁) (B, q₁ B)
  best₂ : ∀ B, R₂ (A₂, q₂ A₂) (B, q₂ B)
  eff : ∀ B₁ B₂ s₁ s₂, Disjoint B₁ B₂ → R₁ (B₁, s₁) (A₁, q₁ A₁) → R₂ (B₂, s₂) (A₂, q₂ A₂) →
    s₁ + s₂ ≤ q₁ A₁ + q₂ A₂

lemma Good.symm {R₁ R₂ : Pref M} {q₁ q₂ : Finset M → ℝ} {A₁ A₂ : Finset M} (g : Good R₁ R₂ q₁ q₂ A₁ A₂) :
    Good R₂ R₁ q₂ q₁ A₂ A₁ :=
  ⟨g.disj.symm, g.best₂, g.best₁, fun B₁ B₂ s₁ s₂ d h h' => by
    have := g.eff B₂ B₁ s₂ s₁ d.symm h' h; linarith⟩

lemma good_dd {R₁ R₂ : Pref M} {S₁ S₂ : Set (Finset M)} {w₁ w₂ : ℝ} (c₁ : Code R₁ S₁ w₁)
    (c₂ : Code R₂ S₂ w₂) : ∃ A₁ A₂, Good R₁ R₂ (qd S₂ w₂) (qd S₁ w₁) A₁ A₂ := by
  obtain ⟨A, -, hA⟩ := exists_max_image (univ : Finset (Finset M))
    (fun A => val S₁ w₁ A + val S₂ w₂ Aᶜ) ⟨∅, mem_univ _⟩
  refine ⟨A, Aᶜ, disjoint_compl_right, fun B => ?_, fun B => ?_, fun B₁ B₂ s₁ s₂ d h h' => ?_⟩
  · rw [c₁.rel]; have := hA B (mem_univ _); simp only [qd]; linarith
  · rw [c₂.rel]; have := hA Bᶜ (mem_univ _); simp only [qd, compl_compl] at this ⊢; linarith
  · rw [c₁.rel] at h; rw [c₂.rel] at h'
    have h1 := hA B₁ (mem_univ _)
    have h2 := val_mono c₂ (show B₂ ⊆ B₁ᶜ from fun x hx => mem_compl.mpr (disjoint_right.mp d hx))
    linarith

lemma good_00 (hM : 2 ≤ Fintype.card M) (o : M) :
    ∃ A₁ A₂, Good (R0 o) (R0 o) (q0 o) (q0 o) A₁ A₂ := by
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card M by omega) o
  have n1 : ({o} : Finset M) ≠ univ := fun h => hb (by
    have : b ∈ ({o} : Finset M) := by rw [h]; exact mem_univ b
    exact mem_singleton.mp this)
  have n2 : ({o}ᶜ : Finset M) ≠ ∅ := fun h => by
    have : b ∈ ({o}ᶜ : Finset M) := by simp [hb]
    rw [h] at this; simp at this
  have e1 : U0 o {o} (q0 o {o}) = 0 := by rw [q0_in (by simp) n1, U0_o (by simp), k_half, neg_zero]
  have e2 : U0 o {o}ᶜ (q0 o {o}ᶜ) = 0 := by rw [q0_out (by simp), U0_n (by simp) n2, neg_zero]
  have top : ∀ B, U0 o B (q0 o B) ≤ 0 := fun B => by
    rcases U0_cases o B with ⟨a, e⟩ | ⟨a, -, e⟩ | ⟨a, -, e⟩ <;> rw [e]
    · have := k_mono.monotone (q0_half a); rw [k_half] at this; linarith
    · rw [q0_out a]; norm_num
    · rw [q0_out a]; norm_num
  have cap : ∀ B s, 0 ≤ U0 o B s → s ≤ 1 / 2 ∧ (o ∉ B → s ≤ 0) := fun B s h => by
    rcases U0_cases o B with ⟨a, e⟩ | ⟨a, -, e⟩ | ⟨a, -, e⟩ <;> rw [e] at h
    · refine ⟨?_, fun h' => absurd a h'⟩
      by_contra hc
      have := k_mono (not_le.mp hc); rw [k_half] at this; linarith
    · exact ⟨by linarith, fun _ => by linarith⟩
    · exact ⟨by linarith, fun _ => by linarith⟩
  refine ⟨{o}, {o}ᶜ, disjoint_compl_right, fun B => ?_, fun B => ?_, fun B₁ B₂ s₁ s₂ d h h' => ?_⟩
  · show U0 o B (q0 o B) ≤ _; rw [e1]; exact top B
  · show U0 o B (q0 o B) ≤ _; rw [e2]; exact top B
  · have h1 : 0 ≤ U0 o B₁ s₁ := by rw [← e1]; exact h
    have h2 : 0 ≤ U0 o B₂ s₂ := by rw [← e2]; exact h'
    rw [q0_in (by simp) n1, q0_out (by simp)]
    by_cases ho : o ∈ B₁
    · have := (cap _ _ h2).2 (disjoint_left.mp d ho); linarith [(cap _ _ h1).1]
    · linarith [(cap _ _ h1).2 ho, (cap _ _ h2).1]

lemma good_0d (o : M) {R : Pref M} {S : Set (Finset M)} {w : ℝ} (c : Code R S w) :
    ∃ A₁ A₂, Good (R0 o) R (qd S w) (q0 o) A₁ A₂ := by
  have hw := c.pos
  have qn : ∀ B, 0 ≤ qd S w B := fun B => by simp only [qd]; linarith [(val_nonneg c Bᶜ).2]
  have k_le : ∀ {s t}, k s ≤ k t → s ≤ t := fun h => k_mono.le_iff_le.mp h
  have kw := k_lt w
  -- the outcome in which `R0` gets everything
  have all : (∀ B, U0 o B (qd S w B) ≤ -k w) → (∀ B ∈ S, w ≤ q0 o B) →
      (∀ B ∈ S, ∀ B₁, Disjoint B₁ B → ∀ s, -k w ≤ U0 o B₁ s → s ≤ 0) →
      ∃ A₁ A₂, Good (R0 o) R (qd S w) (q0 o) A₁ A₂ := by
    intro h1 h2 h3
    have q1 : qd S w univ = w := by simp [qd, val_out c.empty]
    refine ⟨univ, ∅, disjoint_empty_right _, fun B => ?_, fun B => ?_, fun B₁ B₂ s₁ s₂ d h h' => ?_⟩
    · show U0 o B _ ≤ U0 o univ _; rw [q1, U0_o (mem_univ o)]; exact h1 B
    · rw [c.rel, val_out c.empty, q0_out (notMem_empty o)]
      by_cases hB : B ∈ S
      · rw [val_in hB]; linarith [h2 B hB]
      · rw [val_out hB]; linarith [q0_nonneg o B]
    · have h : -k w ≤ U0 o B₁ s₁ := by rw [← U0_o (mem_univ o), ← q1]; exact h
      rw [c.rel, val_out c.empty] at h'
      rw [q1]
      rw [q0_out (notMem_empty o)] at h' ⊢
      by_cases hB : B₂ ∈ S
      · rw [val_in hB] at h'; linarith [h3 B₂ hB B₁ d s₁ h]
      · rw [val_out hB] at h'
        have : s₁ ≤ w := by
          rcases U0_cases o B₁ with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h
          · exact k_le (by linarith)
          · linarith
          · linarith
        linarith
  by_cases ha : ∃ A ∈ S, o ∉ A
  · -- the dichotomous agent does not need `o`
    obtain ⟨A, hA, ho⟩ := ha
    have q1 : qd S w Aᶜ = 0 := by simp [qd, val_in hA]
    have o' : o ∈ Aᶜ := mem_compl.mpr ho
    have top : ∀ B s, 0 ≤ s → U0 o B s ≤ -k 0 := fun B s hs => by
      have := k_mono.monotone hs; have := k_lt 0
      rcases U0_cases o B with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith
    refine ⟨Aᶜ, A, disjoint_compl_left, fun B => ?_, fun B => ?_, fun B₁ B₂ s₁ s₂ d h h' => ?_⟩
    · show U0 o B _ ≤ U0 o Aᶜ _; rw [q1, U0_o o']; exact top B _ (qn B)
    · rw [c.rel, val_in hA, q0_out ho]; linarith [(val_nonneg c B).2, q0_nonneg o B]
    · have h : -k 0 ≤ U0 o B₁ s₁ := by rw [← U0_o o', ← q1]; exact h
      rw [c.rel, val_in hA] at h'
      rw [q1]
      rw [q0_out ho] at h' ⊢
      have : s₁ ≤ 0 := by
        have := k_lt 0
        rcases U0_cases o B₁ with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h
        · exact k_le (by linarith)
        · linarith
        · linarith
      linarith [(val_nonneg c B₂).2]
  push Not at ha
  by_cases hb : ∃ A ∈ S, A ≠ univ
  · obtain ⟨A, hA, hu⟩ := hb
    have oA := ha A hA
    have oc : o ∉ Aᶜ := by simp [oA]
    have ne : Aᶜ ≠ ∅ := fun h => hu (by simpa using h)
    rcases le_or_gt (1 / 2) w with hl | hl
    · -- the dichotomous agent wins at price 1/2
      have q1 : qd S w Aᶜ = 0 := by simp [qd, val_in hA]
      have kl := k_mono.monotone hl
      rw [k_half] at kl
      refine ⟨Aᶜ, A, disjoint_compl_left, fun B => ?_, fun B => ?_, fun B₁ B₂ s₁ s₂ d h h' => ?_⟩
      · show U0 o B _ ≤ U0 o Aᶜ _; rw [q1, U0_n oc ne]
        by_cases hB : Bᶜ ∈ S
        · have hoB : o ∉ B := mem_compl.mp (ha _ hB)
          have := qn B
          rcases U0_cases o B with ⟨a, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
          · exact absurd a hoB
          · rw [e]; linarith
          · rw [e]; linarith
        · have : qd S w B = w := by simp [qd, val_out hB]
          rw [this]
          rcases U0_cases o B with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith
      · rw [c.rel, val_in hA, q0_in oA hu]
        by_cases hB : B ∈ S
        · rw [val_in hB]; linarith [q0_half (ha B hB)]
        · rw [val_out hB]; linarith [q0_nonneg o B]
      · have h : -(0:ℝ) ≤ U0 o B₁ s₁ := by rw [← U0_n oc ne, ← q1]; exact h
        rw [c.rel, val_in hA] at h'
        rw [q1]
        rw [q0_in oA hu] at h' ⊢
        have cap : s₁ ≤ 1 / 2 ∧ (o ∉ B₁ → s₁ ≤ 0) := by
          rcases U0_cases o B₁ with ⟨a, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h
          · exact ⟨k_le (by rw [k_half]; linarith), fun h' => absurd a h'⟩
          · exact ⟨by linarith, fun _ => by linarith⟩
          · exact ⟨by linarith, fun _ => by linarith⟩
        by_cases hB : B₂ ∈ S
        · rw [val_in hB] at h'; linarith [cap.2 (disjoint_right.mp d (ha B₂ hB))]
        · rw [val_out hB] at h'; linarith [cap.1]
    · have kl := k_mono hl
      rw [k_half] at kl
      refine all (fun B => ?_) (fun B hB => hl.le.trans (q0_half (ha B hB))) (fun B hB B₁ d s h => ?_)
      · by_cases hB : Bᶜ ∈ S
        · have hoB : o ∉ B := mem_compl.mp (ha _ hB)
          have := qn B
          rcases U0_cases o B with ⟨a, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
          · exact absurd a hoB
          · rw [e]; linarith
          · rw [e]; linarith
        · have : qd S w B = w := by simp [qd, val_out hB]
          rw [this]
          rcases U0_cases o B with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith
      · have hoB : o ∉ B₁ := disjoint_right.mp d (ha B hB)
        rcases U0_cases o B₁ with ⟨a, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
        · exact absurd a hoB
        · rw [e] at h; linarith
        · rw [e] at h; linarith
  · -- the dichotomous agent needs everything
    push Not at hb
    have hu := c.univ
    have price : ∀ B, B ≠ ∅ → qd S w B = w := fun B hB => by
      have : Bᶜ ∉ S := fun h => hB (by simpa using hb _ h)
      simp [qd, val_out this]
    have pe : qd S w ∅ = 0 := by simp [qd, val_in hu]
    rcases le_or_gt V w with hl | hl
    · have kl := k_mono.monotone hl
      rw [k_V] at kl
      have v1 := one_lt_V
      refine ⟨∅, univ, disjoint_empty_left _, fun B => ?_, fun B => ?_, fun B₁ B₂ s₁ s₂ d h h' => ?_⟩
      · show U0 o B _ ≤ U0 o ∅ _; rw [pe, U0_e]
        by_cases hB : B = ∅
        · subst hB; rw [pe, U0_e]
        · rw [price B hB]
          rcases U0_cases o B with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith
      · rw [c.rel, val_in hu, q0_univ]
        by_cases hB : B ∈ S
        · rw [val_in hB, hb B hB, q0_univ]
        · rw [val_out hB]; linarith [q0_nonneg o B]
      · have h : -(0:ℝ) - 1 ≤ U0 o B₁ s₁ := by rw [← U0_e o, ← pe]; exact h
        rw [c.rel, val_in hu] at h'
        rw [pe]
        rw [q0_univ] at h' ⊢
        by_cases hB : B₂ ∈ S
        · rw [val_in hB] at h'
          have : B₁ = ∅ := by have := hb B₂ hB; subst this; exact eq_empty_of_forall_notMem fun x hx => disjoint_left.mp d hx (mem_univ x)
          rw [this, U0_e] at h; linarith
        · rw [val_out hB] at h'
          have : s₁ ≤ V := by
            rcases U0_cases o B₁ with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h
            · exact k_le (by rw [k_V]; linarith)
            · linarith
            · linarith
          linarith
    · have kl := k_mono hl
      rw [k_V] at kl
      refine all (fun B => ?_) (fun B hB => by rw [hb B hB, q0_univ]; exact hl.le) (fun B hB B₁ d s h => ?_)
      · by_cases hB : B = ∅
        · subst hB; rw [pe, U0_e]; linarith
        · rw [price B hB]
          rcases U0_cases o B with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith
      · have : B₁ = ∅ := by have := hb B hB; subst this; exact eq_empty_of_forall_notMem fun x hx => disjoint_left.mp d hx (mem_univ x)
        rw [this, U0_e] at h; linarith

/-! ## The mechanism -/

/-- the domain: quasilinear dichotomous preferences and `R0` -/
def Dom (o : M) : Set (Pref M) := {R | QLDichotomous R} ∪ {R0 o}

/-- the price of a bundle against the preference `R` -/
noncomputable def price (o : M) (R : Pref M) : Finset M → ℝ := by
  classical exact if h : R = R0 o then q0 o else
    if h' : QLDichotomous R then qd (exists_code h').choose (exists_code h').choose_spec.choose else fun _ => 0

lemma price_0 (o : M) : price o (R0 o) = q0 o := by simp [price]

lemma price_d (o : M) {R : Pref M} (h : R ≠ R0 o) (h' : QLDichotomous R) :
    ∃ S w, Code R S w ∧ price o R = qd S w :=
  ⟨_, _, (exists_code h').choose_spec.choose_spec, by simp [price, h, h']⟩

lemma good (hM : 2 ≤ Fintype.card M) (o : M) {R₁ R₂ : Pref M} (h₁ : R₁ ∈ Dom o) (h₂ : R₂ ∈ Dom o) :
    ∃ A₁ A₂, Good R₁ R₂ (price o R₂) (price o R₁) A₁ A₂ := by
  by_cases e₁ : R₁ = R0 o
  · by_cases e₂ : R₂ = R0 o
    · rw [e₁, e₂, price_0]; exact good_00 hM o
    · obtain ⟨S, w, c, e⟩ := price_d o e₂ (h₂.resolve_right e₂)
      rw [e₁, e, price_0]; exact good_0d o c
  · obtain ⟨S₁, w₁, c₁, e₁'⟩ := price_d o e₁ (h₁.resolve_right e₁)
    by_cases e₂ : R₂ = R0 o
    · rw [e₂, e₁', price_0]
      obtain ⟨A₁, A₂, g⟩ := good_0d o c₁
      exact ⟨A₂, A₁, g.symm⟩
    · obtain ⟨S₂, w₂, c₂, e₂'⟩ := price_d o e₂ (h₂.resolve_right e₂)
      rw [e₁', e₂']; exact good_dd c₁ c₂

lemma price_nonneg (o : M) {R : Pref M} (h : R ∈ Dom o) (A : Finset M) : 0 ≤ price o R A := by
  by_cases e : R = R0 o
  · rw [e, price_0]; exact q0_nonneg o A
  · obtain ⟨S, w, c, e'⟩ := price_d o e (h.resolve_right e)
    rw [e', qd]; linarith [(val_nonneg c Aᶜ).2]

lemma price_empty (o : M) {R : Pref M} (h : R ∈ Dom o) : price o R ∅ = 0 := by
  by_cases e : R = R0 o
  · rw [e, price_0]; exact q0_out (notMem_empty o)
  · obtain ⟨S, w, c, e'⟩ := price_d o e (h.resolve_right e)
    rw [e', qd, compl_empty, val_in c.univ, sub_self]

lemma dom_classical (o : M) {R : Pref M} (h : R ∈ Dom o) : IsClassical R := by
  rcases h with h | h
  · exact h.1
  · rw [h]; exact R0_classical o

/-- a strict improvement leaves room for a higher payment -/
lemma room {R : Pref M} (hc : IsClassical R) {A B : Finset M} {s t : ℝ} (h : Strict R (B, s) (A, t)) :
    ∃ s', s < s' ∧ R (B, s') (A, t) := by
  have ho : IsOpen {r | ¬ R (A, t) (B, r)} := (hc.closed_low (A, t) B).isOpen_compl
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp ho s h.2
  have : ¬ R (A, t) (B, s + ε / 2) := hb (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  exact ⟨s + ε / 2, by linarith, (hc.complete _ _).resolve_right this⟩

/-- **Two agents.** For every finite set of at least two objects there is a preference `R0` that meets the
assumptions of Theorem 4 of the paper and a desirable mechanism for two agents on the domain of all
quasilinear dichotomous preferences and `R0`. -/
theorem exists_desirable_two_agents (hM : 2 ≤ Fintype.card M) :
    ∃ R : Pref M, Admissible R ∧ ∃ (f : (Fin 2 → Pref M) → Fin 2 → Finset M)
      (p : (Fin 2 → Pref M) → Fin 2 → ℝ), Desirable ({R' | QLDichotomous R'} ∪ {R}) f p := by
  obtain ⟨o⟩ : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  refine ⟨R0 o, R0_admissible hM o, ?_⟩
  have ex : ∀ R : Fin 2 → Pref M, ∃ A : Fin 2 → Finset M, (∀ i, R i ∈ Dom o) →
      Good (R 0) (R 1) (price o (R 1)) (price o (R 0)) (A 0) (A 1) := fun R => by
    by_cases h : ∀ i, R i ∈ Dom o
    · obtain ⟨A₁, A₂, g⟩ := good hM o (h 0) (h 1)
      exact ⟨![A₁, A₂], fun _ => g⟩
    · exact ⟨fun _ => ∅, fun h' => absurd h' h⟩
  choose f hf using ex
  have best : ∀ R : Fin 2 → Pref M, (∀ i, R i ∈ Dom o) → ∀ i B, R i (f R i, price o (R (1 - i)) (f R i))
      (B, price o (R (1 - i)) B) := fun R h i B => by
    fin_cases i
    · exact (hf R h).best₁ B
    · exact (hf R h).best₂ B
  refine ⟨f, fun R i => price o (R (1 - i)) (f R i), ?_, ?_, ?_, ?_, ?_⟩
  · intro R h i j hij
    have := (hf R h).disj
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact this | exact this.symm
  · intro R h i R' hR'
    have e : Function.update R i R' (1 - i) = R (1 - i) :=
      Function.update_of_ne (by fin_cases i <;> decide) _ _
    simp only [e]
    exact best R h i _
  · rintro R h ⟨A', t', fe, hR, hs, hd⟩
    have g := hf R h
    have d := fe 0 1 (by decide)
    simp only [Fin.sum_univ_two] at hs hd
    have a := hR 0
    have b := hR 1
    have cap := fun s₁ s₂ => g.eff (A' 0) (A' 1) s₁ s₂ d
    rcases hd with ⟨i, hi⟩ | hd
    · obtain ⟨s, hs', hr⟩ := room (dom_classical o (h i)) hi
      fin_cases i
      · have := cap _ _ hr b
        change t' 0 < s at hs'
        change price o (R 1) (f R 0) + price o (R 0) (f R 1) ≤ _ at hs
        linarith
      · have := cap _ _ a hr
        change t' 1 < s at hs'
        change price o (R 1) (f R 0) + price o (R 0) (f R 1) ≤ _ at hs
        linarith
    · have := cap _ _ a b
      change price o (R 1) (f R 0) + price o (R 0) (f R 1) < _ at hd
      linarith
  · intro R h i
    have := best R h i ∅
    rwa [price_empty o (h _)] at this
  · intro R h i
    exact price_nonneg o (h _) _

/-- The statement of Theorem 4 with `n = 2` is false for every number `m ≥ 2` of objects: it is not true
that every admissible `R0` and every domain of classical preferences that contains the quasilinear
dichotomous ones and `R0` exclude a desirable mechanism. -/
theorem impossibility_fails_two_agents (hM : 2 ≤ Fintype.card M) :
    ¬ ∀ R : Pref M, Admissible R → ∀ T : Set (Pref M), (∀ R' ∈ T, IsClassical R') →
      {R' | QLDichotomous R'} ∪ {R} ⊆ T →
      ¬ ∃ (f : (Fin 2 → Pref M) → Fin 2 → Finset M) (p : (Fin 2 → Pref M) → Fin 2 → ℝ), Desirable T f p := by
  intro H
  obtain ⟨R, hR, h⟩ := exists_desirable_two_agents hM
  refine H R hR _ (fun R' h' => ?_) subset_rfl h
  rcases h' with h' | h'
  · exact h'.1
  · rw [h']; exact hR.classical

end MalikMishraTwo

#print axioms MalikMishraTwo.exists_desirable_two_agents
#print axioms MalikMishraTwo.impossibility_fails_two_agents
