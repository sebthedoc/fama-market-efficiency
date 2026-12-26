import Mathlib

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

open Finset MeasureTheory


namespace DoubleAuction

/-- Types lie in `[0,1]`. -/
abbrev I := unitInterval

/-- The agents: `nB` buyers (left) and `nS` sellers (right). -/
abbrev Agent (nB nS : ℕ) := Fin nB ⊕ Fin nS

variable {nB nS m : ℕ}

/-- `1` for a buyer, `-1` for a seller. -/
def sg : Agent nB nS → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The number of an agent on the own side of the market. -/
def idx : Agent nB nS → ℕ := Sum.elim (fun b => b.val) (fun s => s.val)

/-- How many agents are on the side of `i`. -/
def size : Agent nB nS → ℕ := Sum.elim (fun _ => nB) (fun _ => nS)

/-- The model of Section 2: `v i ℓ t` is the value (cost, for a seller) of the unit `ℓ` for agent `i` when the types of
all agents are `t`. It may depend on everybody's type. -/
structure Market (nB nS m : ℕ) where
  v : Agent nB nS → Fin m → (Agent nB nS → I) → ℝ
  nonneg : ∀ i ℓ t, 0 ≤ v i ℓ t
  le_one : ∀ i ℓ t, v i ℓ t ≤ 1
  mono : ∀ i ℓ, Monotone (v i ℓ)
  units_buyer : ∀ b t, Antitone fun ℓ => v (Sum.inl b) ℓ t
  units_seller : ∀ s t, Monotone fun ℓ => v (Sum.inr s) ℓ t

/-- A direct mechanism: how many units each agent trades, and what each agent pays (a seller's receipt is a negative
payment). -/
structure Mechanism (nB nS : ℕ) where
  trades : Agent nB nS → (Agent nB nS → I) → ℕ
  pay : Agent nB nS → (Agent nB nS → I) → ℝ

namespace Market
variable (E : Market nB nS m)

/-- Value (or cost) of the first `q` units for agent `i`. -/
noncomputable def worth (i : Agent nB nS) (q : ℕ) (t : Agent nB nS → I) : ℝ := ∑ ℓ : Fin m with ℓ.val < q, E.v i ℓ t

/-- Payoff of `i` with true types `t` when the reports are `r`. -/
noncomputable def payoff (M : Mechanism nB nS) (i : Agent nB nS) (t r : Agent nB nS → I) : ℝ :=
  sg i * E.worth i (M.trades i r) t - M.pay i r

/-- Truth is a best answer for everybody at every profile of types. -/
def ExPostIC (M : Mechanism nB nS) : Prop :=
  ∀ i t x, E.payoff M i t (Function.update t i x) ≤ E.payoff M i t t

/-- Nobody loses by taking part. -/
def IndividuallyRational (M : Mechanism nB nS) : Prop := ∀ i t, 0 ≤ E.payoff M i t t

end Market

/-- As many units are bought as are sold (feasible and non-wasteful), and nobody trades more than `m`. -/
def Mechanism.Clears (m : ℕ) (M : Mechanism nB nS) : Prop :=
  (∀ i t, M.trades i t ≤ m) ∧ ∀ t, ∑ b, M.trades (Sum.inl b) t = ∑ s, M.trades (Sum.inr s) t

/-- The organiser never pays in. -/
def Mechanism.NoDeficit (M : Mechanism nB nS) : Prop := ∀ t, 0 ≤ ∑ i, M.pay i t

/-! ### The mechanism -/

namespace Market
variable (E : Market nB nS m) (K : ℕ)

/-- The group of an agent. -/
def grp (i : Agent nB nS) : ℕ := idx i % K

/-- The reports, with those of group `k` replaced by `x`. -/
def fill (x : I) (k : ℕ) (t : Agent nB nS → I) : Agent nB nS → I := fun j => if grp K j = k then x else t j

/-- For a buyer the other members of the group count as type 0, for a seller as type 1. -/
def blankVal : Agent nB nS → I := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The profile at which the mechanism reads the demand of `i`: the own report, the reports of the other groups. -/
def seen (i : Agent nB nS) (t : Agent nB nS → I) : Agent nB nS → I :=
  Function.update (fill K (blankVal i) (grp K i) t) i (t i)

/-- The lowest price at which no more units are wanted than are offered, if the types are `s`. -/
noncomputable def clearing (s : Agent nB nS → I) : ℝ :=
  sInf {p | 0 ≤ p ∧ p ≤ 1 ∧ #{x : Fin nB × Fin m | p < E.v (Sum.inl x.1) x.2 s} ≤
    #{x : Fin nS × Fin m | E.v (Sum.inr x.1) x.2 s ≤ p}}

/-- The reference price of group `k`: made from the reports of the other groups only. -/
noncomputable def price (k : ℕ) (t : Agent nB nS → I) : ℝ := E.clearing (fill K 0 k t)

/-- Agent `i` wants to trade the unit `ℓ` at the reference price. -/
def wants (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) : Prop :=
  sg i * E.price K (grp K i) t ≤ sg i * E.v i ℓ (seen K i t)

open Classical in
/-- Number of units that `i` wants to trade. -/
noncomputable def demand (i : Agent nB nS) (t : Agent nB nS → I) : ℕ := #{ℓ | E.wants K i ℓ t}

/-- What the other side of the group offers and members of the own side with lower numbers leave. -/
noncomputable def room (i : Agent nB nS) (t : Agent nB nS → I) : ℕ :=
  (∑ j with j.isLeft ≠ i.isLeft ∧ grp K j = grp K i, E.demand K j t)
    - ∑ j with (j.isLeft = i.isLeft ∧ grp K j = grp K i) ∧ idx j < idx i, E.demand K j t

/-- Payment for the unit `ℓ`: the lowest value (highest cost) with which `i` would still have wanted it. -/
noncomputable def unitPay (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) : ℝ :=
  sInf {y | ∃ x, E.wants K i ℓ (Function.update t i x) ∧ y = sg i * E.v i ℓ (Function.update t i x)}

/-- The mechanism with `K` groups. -/
noncomputable def mech : Mechanism nB nS where
  trades i t := min (E.demand K i t) (E.room K i t)
  pay i t := ∑ ℓ : Fin m with ℓ.val < min (E.demand K i t) (E.room K i t), E.unitPay K i ℓ t

/-! ### Its properties -/

variable {E K}

lemma sg_cases (i : Agent nB nS) : sg i = 1 ∨ sg i = -1 := by cases i <;> simp [sg]

lemma units (i : Agent nB nS) (t : Agent nB nS → I) : Antitone fun ℓ => sg i * E.v i ℓ t := by
  cases i with
  | inl b => simpa [sg] using E.units_buyer b t
  | inr s => intro a b h; simpa [sg] using E.units_seller s t h

lemma sv_le (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) :
    sg i * E.v i ℓ (seen K i t) ≤ sg i * E.v i ℓ t := by
  cases i with
  | inl b =>
    have : seen K (Sum.inl b) t ≤ t := by
      intro j; unfold seen
      by_cases h : j = Sum.inl b
      · subst h; simp
      · rw [Function.update_of_ne h]; unfold fill; split_ifs
        · exact unitInterval.nonneg'
        · exact le_rfl
    simpa [sg] using E.mono _ ℓ this
  | inr s =>
    have : t ≤ seen K (Sum.inr s) t := by
      intro j; unfold seen
      by_cases h : j = Sum.inr s
      · subst h; simp
      · rw [Function.update_of_ne h]; unfold fill; split_ifs
        · exact unitInterval.le_one'
        · exact le_rfl
    simpa [sg] using E.mono _ ℓ this

lemma fill_update (x y : I) (i : Agent nB nS) (t : Agent nB nS → I) :
    fill K y (grp K i) (Function.update t i x) = fill K y (grp K i) t := by
  funext j; unfold fill
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h]

lemma price_update (x : I) (i : Agent nB nS) (t : Agent nB nS → I) :
    E.price K (grp K i) (Function.update t i x) = E.price K (grp K i) t := by
  unfold price; rw [fill_update]

lemma seen_update_ne (x : I) {i j : Agent nB nS} (hij : j ≠ i) (hg : grp K j = grp K i) (t : Agent nB nS → I) :
    seen K j (Function.update t i x) = seen K j t := by
  unfold seen; rw [hg, fill_update, Function.update_of_ne hij]

lemma demand_update_ne (x : I) {i j : Agent nB nS} (hij : j ≠ i) (hg : grp K j = grp K i) (t : Agent nB nS → I) :
    E.demand K j (Function.update t i x) = E.demand K j t := by
  unfold demand wants; rw [seen_update_ne x hij hg, hg, price_update]

lemma room_update (x : I) (i : Agent nB nS) (t : Agent nB nS → I) :
    E.room K i (Function.update t i x) = E.room K i t := by
  unfold room
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hj).2
    exact demand_update_ne x (by rintro rfl; exact h1 rfl) h2 t
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨⟨_, h2⟩, h3⟩ := (mem_filter.1 hj).2
    exact demand_update_ne x (by rintro rfl; exact lt_irrefl _ h3) h2 t

lemma unitPay_update (x : I) (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) :
    E.unitPay K i ℓ (Function.update t i x) = E.unitPay K i ℓ t := by
  unfold unitPay; simp only [Function.update_idem]

/-- The units wanted are the first ones. -/
lemma lt_demand (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) : ℓ.val < E.demand K i t ↔ E.wants K i ℓ t := by
  classical
  have down : ∀ a b : Fin m, a ≤ b → E.wants K i b t → E.wants K i a t := fun a b h hb =>
    le_trans hb (units (E := E) i _ h)
  unfold demand
  constructor
  · intro h
    by_contra hn
    have : ({ℓ' | E.wants K i ℓ' t} : Finset (Fin m)) ⊆ Finset.Iio ℓ := by
      intro a ha
      rw [Finset.mem_Iio]
      by_contra hl
      exact hn (down ℓ a (not_lt.1 hl) (by simpa using ha))
    have := card_le_card this
    rw [Fin.card_Iio] at this
    have e : #{ℓ' | E.wants K i ℓ' t} = #({ℓ' | E.wants K i ℓ' t} : Finset (Fin m)) := rfl
    omega
  · intro h
    have : Finset.Iic ℓ ⊆ ({ℓ' | E.wants K i ℓ' t} : Finset (Fin m)) := by
      intro a ha
      simpa using down a ℓ (Finset.mem_Iic.1 ha) h
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega

lemma upd {i : Agent nB nS} {t : Agent nB nS → I} {x y : I} (h : x ≤ y) : Function.update t i x ≤ Function.update t i y := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa using h
  · simp [Function.update_of_ne hj]

/-- A type that wants the unit has a (signed) value at least as high as one that does not. -/
lemma wants_order (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) (x y : I)
    (hx : E.wants K i ℓ (Function.update t i x)) (hy : ¬ E.wants K i ℓ (Function.update t i y)) :
    sg i * E.v i ℓ (Function.update t i y) ≤ sg i * E.v i ℓ (Function.update t i x) := by
  have s : ∀ z, seen K i (Function.update t i z) = Function.update (fill K (blankVal i) (grp K i) t) i z := by
    intro z; unfold seen; rw [fill_update, Function.update_self]
  unfold wants at hx hy
  rw [price_update, s] at hx hy
  have hlt := (not_le.1 hy).trans_le hx
  cases i with
  | inl b =>
    simp only [sg, Sum.elim_inl, one_mul] at hlt ⊢
    refine E.mono _ ℓ (upd ?_)
    by_contra h
    exact absurd (E.mono (Sum.inl b) ℓ (upd (not_le.1 h).le)) (not_le.2 hlt)
  | inr b =>
    simp only [sg, Sum.elim_inr, neg_mul, one_mul, neg_lt_neg_iff, neg_le_neg_iff] at hlt ⊢
    refine E.mono _ ℓ (upd ?_)
    by_contra h
    exact absurd (E.mono (Sum.inr b) ℓ (upd (not_le.1 h).le)) (not_le.2 hlt)

lemma unitPay_bdd (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) :
    BddBelow {y | ∃ x, E.wants K i ℓ (Function.update t i x) ∧ y = sg i * E.v i ℓ (Function.update t i x)} := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  have h0 := E.nonneg i ℓ (Function.update t i x)
  have h1 := E.le_one i ℓ (Function.update t i x)
  rcases sg_cases i with h | h <;> rw [h] <;> linarith

lemma unitPay_le (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) (h : E.wants K i ℓ t) :
    E.unitPay K i ℓ t ≤ sg i * E.v i ℓ t :=
  csInf_le (unitPay_bdd i ℓ t) ⟨t i, by simpa using h, by simp⟩

lemma le_unitPay (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) (x : I) (h : ¬ E.wants K i ℓ t)
    (hx : E.wants K i ℓ (Function.update t i x)) : sg i * E.v i ℓ t ≤ E.unitPay K i ℓ t := by
  refine le_csInf ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have := wants_order i ℓ t y (t i) hy (by simpa using h)
  simpa using this

lemma price_le_unitPay (i : Agent nB nS) (ℓ : Fin m) (t : Agent nB nS → I) (h : E.wants K i ℓ t) :
    sg i * E.price K (grp K i) t ≤ E.unitPay K i ℓ t := by
  refine le_csInf ⟨_, t i, by simpa using h, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have := hy.trans (sv_le i ℓ _)
  rwa [price_update] at this

lemma payoff_eq (i : Agent nB nS) (t r : Agent nB nS → I) :
    E.payoff (E.mech K) i t r = ∑ ℓ : Fin m with ℓ.val < min (E.demand K i r) (E.room K i r),
      (sg i * E.v i ℓ t - E.unitPay K i ℓ r) := by
  rw [sum_sub_distrib, ← mul_sum]; rfl

theorem mech_ir : E.IndividuallyRational (E.mech K) := by
  intro i t
  rw [payoff_eq]
  refine sum_nonneg fun ℓ hℓ => sub_nonneg.2 (unitPay_le i ℓ t ?_)
  exact (lt_demand i ℓ t).1 (lt_of_lt_of_le (mem_filter.1 hℓ).2 (min_le_left _ _))

theorem mech_ic : E.ExPostIC (E.mech K) := by
  intro i t x
  rw [payoff_eq, payoff_eq, room_update]
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun ℓ _ => ?_
  have a := lt_demand (E := E) (K := K) i ℓ t
  have b := lt_demand (E := E) (K := K) i ℓ (Function.update t i x)
  rw [unitPay_update]
  by_cases c1 : ℓ.val < min (E.demand K i (Function.update t i x)) (E.room K i t) <;>
    by_cases c2 : ℓ.val < min (E.demand K i t) (E.room K i t) <;> simp only [c1, c2, ite_true, ite_false, le_refl]
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 c1
    exact sub_nonpos.2 (le_unitPay i ℓ t x (fun h => c2 (lt_min_iff.2 ⟨a.2 h, h2⟩)) (b.1 h1))
  · exact sub_nonneg.2 (unitPay_le i ℓ t (a.1 (lt_min_iff.1 c2).1))

/-- First come, first served hands out the lesser of what is wanted and what is there. -/
lemma ration (n : ℕ) (d : Fin n → ℕ) (S : ℕ) :
    ∑ i, min (d i) (S - ∑ j with j < i, d j) = min (∑ i, d i) S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin n, ∑ j with j < i.castSucc, d j = ∑ j with j < i, d j.castSucc := by
      intro i
      rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last i).not_gt]
    have h2 : ∑ j with j < Fin.last n, d j = ∑ j : Fin n, d j.castSucc := by
      rw [sum_filter, Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_last]
    simp only [h1, h2]
    rw [ih fun j => d j.castSucc]
    omega

/-- Units wanted by the buyers of group `k`. -/
noncomputable def dem (E : Market nB nS m) (K k : ℕ) (t : Agent nB nS → I) : ℕ :=
  ∑ b : Fin nB with grp K (Sum.inl b : Agent nB nS) = k, E.demand K (Sum.inl b) t
/-- Units offered by the sellers of group `k`. -/
noncomputable def sup (E : Market nB nS m) (K k : ℕ) (t : Agent nB nS → I) : ℕ :=
  ∑ s : Fin nS with grp K (Sum.inr s : Agent nB nS) = k, E.demand K (Sum.inr s) t

lemma room_inl (b : Fin nB) (t : Agent nB nS → I) : E.room K (Sum.inl b) t =
    E.sup K (grp K (Sum.inl b : Agent nB nS)) t - ∑ j : Fin nB with j < b,
      if grp K (Sum.inl j : Agent nB nS) = grp K (Sum.inl b : Agent nB nS) then E.demand K (Sum.inl j) t else 0 := by
  unfold room sup
  congr 1
  · rw [sum_filter, Fintype.sum_sum_type, sum_filter]; simp
  · rw [sum_filter, Fintype.sum_sum_type, sum_filter]
    simp only [Sum.isLeft_inl, Sum.isLeft_inr, true_and, Bool.false_eq_true, false_and, ite_false, sum_const_zero, add_zero]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : grp K (Sum.inl j : Agent nB nS) = grp K (Sum.inl b : Agent nB nS) <;>
      by_cases h2 : j < b <;> simp [h1, h2, idx]

lemma room_inr (b : Fin nS) (t : Agent nB nS → I) : E.room K (Sum.inr b) t =
    E.dem K (grp K (Sum.inr b : Agent nB nS)) t - ∑ j : Fin nS with j < b,
      if grp K (Sum.inr j : Agent nB nS) = grp K (Sum.inr b : Agent nB nS) then E.demand K (Sum.inr j) t else 0 := by
  unfold room dem
  congr 1
  · rw [sum_filter, Fintype.sum_sum_type, sum_filter]; simp
  · rw [sum_filter, Fintype.sum_sum_type, sum_filter]
    simp only [Sum.isLeft_inl, Sum.isLeft_inr, true_and, Bool.true_eq_false, false_and, ite_false, sum_const_zero, zero_add]
    refine sum_congr rfl fun j _ => ?_
    by_cases h1 : grp K (Sum.inr j : Agent nB nS) = grp K (Sum.inr b : Agent nB nS) <;>
      by_cases h2 : j < b <;> simp [h1, h2, idx]

lemma traded_buyers (k : ℕ) (t : Agent nB nS → I) :
    ∑ b : Fin nB with grp K (Sum.inl b : Agent nB nS) = k, (E.mech K).trades (Sum.inl b) t = min (E.dem K k t) (E.sup K k t) := by
  have := ration nB (fun b => if grp K (Sum.inl b : Agent nB nS) = k then E.demand K (Sum.inl b) t else 0) (E.sup K k t)
  rw [← sum_filter] at this
  rw [dem, ← this, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : grp K (Sum.inl b : Agent nB nS) = k
  · subst h; simp only [ite_true, mech, room_inl]
  · simp [h]

lemma traded_sellers (k : ℕ) (t : Agent nB nS → I) :
    ∑ b : Fin nS with grp K (Sum.inr b : Agent nB nS) = k, (E.mech K).trades (Sum.inr b) t = min (E.dem K k t) (E.sup K k t) := by
  have := ration nS (fun b => if grp K (Sum.inr b : Agent nB nS) = k then E.demand K (Sum.inr b) t else 0) (E.dem K k t)
  rw [← sum_filter] at this
  rw [min_comm, sup, ← this, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : grp K (Sum.inr b : Agent nB nS) = k
  · subst h; simp only [ite_true, mech, room_inr]
  · simp [h]

lemma by_group (hK : 0 < K) {M : Type} [AddCommMonoid M] {n : ℕ} (e : Fin n → Agent nB nS) (f : Fin n → M) :
    ∑ b, f b = ∑ k ∈ range K, ∑ b with grp K (e b) = k, f b :=
  (sum_fiberwise_of_maps_to (fun b _ => mem_range.2 (Nat.mod_lt _ hK)) f).symm

theorem mech_clears (hK : 0 < K) : (E.mech K).Clears m := by
  constructor
  · intro i t
    refine (min_le_left _ _).trans ?_
    unfold demand
    exact (card_le_univ _).trans (by simp)
  · intro t
    rw [by_group hK Sum.inl, by_group hK Sum.inr]
    exact sum_congr rfl fun k _ => (traded_buyers k t).trans (traded_sellers k t).symm

theorem mech_no_deficit (hK : 0 < K) : (E.mech K).NoDeficit := by
  intro t
  have key : ∀ i : Agent nB nS, sg i * E.price K (grp K i) t * (E.mech K).trades i t ≤ (E.mech K).pay i t := by
    intro i
    have hm : (E.mech K).trades i t ≤ m := (mech_clears hK).1 i t
    have hc : #{ℓ : Fin m | ℓ.val < (E.mech K).trades i t} = (E.mech K).trades i t := by
      rw [Fin.card_filter_val_lt]; exact min_eq_right hm
    calc sg i * E.price K (grp K i) t * (E.mech K).trades i t
        = ∑ ℓ : Fin m with ℓ.val < (E.mech K).trades i t, sg i * E.price K (grp K i) t := by
          rw [sum_const, hc, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun ℓ hℓ => price_le_unitPay i ℓ t
          ((lt_demand i ℓ t).1 (lt_of_lt_of_le (mem_filter.1 hℓ).2 (min_le_left _ _)))
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => key i)
  rw [Fintype.sum_sum_type, by_group hK Sum.inl, by_group hK Sum.inr, ← sum_add_distrib]
  refine (sum_eq_zero fun k _ => ?_).symm
  have h1 : ∑ b : Fin nB with grp K (Sum.inl b : Agent nB nS) = k,
      sg (Sum.inl b : Agent nB nS) * E.price K (grp K (Sum.inl b : Agent nB nS)) t * ((E.mech K).trades (Sum.inl b) t : ℝ)
      = E.price K k t * (min (E.dem K k t) (E.sup K k t) : ℕ) := by
    rw [← traded_buyers, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [(mem_filter.1 hb).2]; simp [sg]
  have h2 : ∑ b : Fin nS with grp K (Sum.inr b : Agent nB nS) = k,
      sg (Sum.inr b : Agent nB nS) * E.price K (grp K (Sum.inr b : Agent nB nS)) t * ((E.mech K).trades (Sum.inr b) t : ℝ)
      = -(E.price K k t * (min (E.dem K k t) (E.sup K k t) : ℕ)) := by
    rw [← traded_sellers, Nat.cast_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [(mem_filter.1 hb).2]; simp [sg]
  rw [h1, h2]; ring

end Market
end DoubleAuction


namespace DoubleAuction

/-! ### Counts of independent types in intervals -/
section Counts
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Number of agents of `A` with a type in `J`, less its mean. -/
noncomputable def dev (μ : Measure I) (A : Finset ι) (J : Set I) (t : ι → I) : ℝ :=
  ∑ i ∈ A, (J.indicator (fun _ => (1:ℝ)) (t i) - μ.real J)

/-- The dyadic cell `[j/2^l, (j+1)/2^l)`. -/
def cell (l j : ℕ) : Set I := {x | (j:ℝ) / 2^l ≤ x ∧ (x:ℝ) < (j+1) / 2^l}
/-- The ray below `j/2^l`. -/
def ray (l j : ℕ) : Set I := {x | (x:ℝ) < j / 2^l}

lemma cell_meas (l j : ℕ) : MeasurableSet (cell l j) :=
  (measurableSet_le measurable_const measurable_subtype_coe).inter (measurableSet_lt measurable_subtype_coe measurable_const)
lemma ray_meas (l j : ℕ) : MeasurableSet (ray l j) := measurableSet_lt measurable_subtype_coe measurable_const

/-- Size of the deviations at level `l`. -/
noncomputable def lev (μ : Measure I) (A : Finset ι) (l : ℕ) (t : ι → I) : ℝ :=
  √(∑ j ∈ range (2^l + 1), dev μ A (cell l j) t ^ 2)

lemma dev_union (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι) {J J' : Set I} (hJ' : MeasurableSet J')
    (hd : Disjoint J J') (t : ι → I) : dev μ A (J ∪ J') t = dev μ A J t + dev μ A J' t := by
  unfold dev
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [measureReal_union hd hJ', Set.indicator_union_of_disjoint hd]
  ring

lemma dev_cell_le (μ : Measure I) (A : Finset ι) (l j : ℕ) (hj : j ≤ 2^l) (t : ι → I) :
    |dev μ A (cell l j) t| ≤ lev μ A l t := by
  unfold lev
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (single_le_sum (f := fun j => dev μ A (cell l j) t ^ 2) (fun _ _ => sq_nonneg _) ?_)
  exact mem_range.2 (by omega)

lemma lev_nonneg (μ : Measure I) (A : Finset ι) (l : ℕ) (t : ι → I) : 0 ≤ lev μ A l t := Real.sqrt_nonneg _

lemma ray_succ (l j : ℕ) : ray l (j+1) = ray l j ∪ cell l j := by
  ext x
  simp only [ray, cell, Set.mem_union, Set.mem_ofPred_eq]
  have : (j:ℝ) / 2^l ≤ (j+1) / 2^l := by gcongr; linarith
  push_cast
  constructor
  · intro h; rcases lt_or_ge (x:ℝ) (j / 2^l) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h⟩
  · rintro (h | h)
    · linarith
    · exact h.2

lemma ray_disj (l j : ℕ) : Disjoint (ray l j) (cell l j) := by
  rw [Set.disjoint_left]; intro x h1 h2
  exact absurd h2.1 (not_le.2 h1)

lemma ray_double (l j : ℕ) : ray (l+1) (2*j) = ray l j := by
  ext x; simp only [ray, Set.mem_ofPred_eq]
  have : ((2*j : ℕ) : ℝ) / 2^(l+1) = j / 2^l := by push_cast; rw [pow_succ]; field_simp
  rw [this]

lemma dev_empty (μ : Measure I) (A : Finset ι) (t : ι → I) : dev μ A ∅ t = 0 := by simp [dev]
lemma dev_univ (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι) (t : ι → I) : dev μ A Set.univ t = 0 := by simp [dev]

lemma ray_zero (l : ℕ) : ray l 0 = ∅ := by
  ext x; simp only [ray, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  simpa using x.2.1

lemma dev_ray (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι) (t : ι → I) :
    ∀ L j, j ≤ 2^L → |dev μ A (ray L j) t| ≤ ∑ l ∈ range (L+1), lev μ A l t := by
  intro L
  induction L with
  | zero =>
    intro j hj
    have h0 : 0 ≤ ∑ l ∈ range (0+1), lev μ A l t := sum_nonneg fun l _ => lev_nonneg μ A l t
    interval_cases j
    · rw [ray_zero, dev_empty, abs_zero]; exact h0
    · rw [show (1:ℕ) = 0 + 1 from rfl, ray_succ, dev_union μ A (cell_meas _ _) (ray_disj _ _), ray_zero, dev_empty, zero_add]
      simpa using dev_cell_le μ A 0 0 (by simp) t
  | succ L ih =>
    intro j hj
    rw [sum_range_succ]
    have hn := lev_nonneg μ A (L+1) t
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · rw [ray_double]
      have := ih i (by rw [pow_succ] at hj; omega)
      linarith
    · rw [ray_succ, dev_union μ A (cell_meas _ _) (ray_disj _ _), ray_double]
      have h1 := ih i (by rw [pow_succ] at hj; omega)
      have h2 := dev_cell_le μ A (L+1) (2*i) (by omega) t
      exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The bound for all intervals at once. -/
noncomputable def Rdev (μ : Measure I) (M : ℝ) (A : Finset ι) (L : ℕ) (t : ι → I) : ℝ :=
  2 * ∑ l ∈ range (L+1), lev μ A l t + 2 * M * #A / 2^L

lemma dev_ray' (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι) (t : ι → I) (L j : ℕ) (hj : j ≤ 2^L + 1) :
    |dev μ A (ray L j) t| ≤ ∑ l ∈ range (L+1), lev μ A l t := by
  rcases Nat.lt_or_ge j (2^L + 1) with h | h
  · exact dev_ray μ A t L j (by omega)
  · have : ray L j = Set.univ := by
      ext x; simp only [ray, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [lt_div_iff₀ (by positivity)]
      have : ((2:ℝ)^L + 1) ≤ j := by exact_mod_cast h
      have hx := x.2.2
      have : (0:ℝ) < 2^L := by positivity
      nlinarith
    rw [this, dev_univ, abs_zero]; exact sum_nonneg fun l _ => lev_nonneg μ A l t

lemma Rdev_nonneg (μ : Measure I) {M : ℝ} (hM : 0 ≤ M) (A : Finset ι) (L : ℕ) (t : ι → I) : 0 ≤ Rdev μ M A L t := by
  have : 0 ≤ ∑ l ∈ range (L+1), lev μ A l t := sum_nonneg fun l _ => lev_nonneg μ A l t
  unfold Rdev; positivity

lemma dev_mono (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι) {J J' : Set I} (h : J ⊆ J') (t : ι → I) :
    dev μ A J t ≤ dev μ A J' t + #A * (μ.real J' - μ.real J) := by
  unfold dev
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) (t i) (f := fun _ => (1:ℝ))
  linarith

theorem dev_interval (μ : Measure I) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ a b : I, a ≤ b → μ.real (Set.Icc a b) ≤ M * (b - a)) (A : Finset ι) (L : ℕ) (t : ι → I)
    (J : Set I) (hJ : J.OrdConnected) : |dev μ A J t| ≤ Rdev μ M A L t := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rw [dev_empty, abs_zero]; exact Rdev_nonneg μ hM A L t
  have p2 : (0:ℝ) < 2^L := by positivity
  let fl : I → ℕ := fun x => ⌊(x:ℝ) * 2^L⌋₊
  have flr : ∀ x j, x ∈ ray L j ↔ fl x < j := by
    intro x j
    simp only [ray, Set.mem_ofPred_eq, fl]
    rw [Nat.floor_lt (mul_nonneg x.2.1 p2.le), lt_div_iff₀ p2]
  have flb : ∀ x, fl x ≤ 2^L := by
    intro x
    refine Nat.floor_le_of_le ?_
    push_cast
    nlinarith [x.2.2]
  have hS : (fl '' J).Nonempty := hne.image _
  have hB : BddAbove (fl '' J) := ⟨2^L, by rintro _ ⟨x, _, rfl⟩; exact flb x⟩
  obtain ⟨xa, hxa, ha⟩ := Nat.sInf_mem hS
  obtain ⟨xb, hxb, hb⟩ := Nat.sSup_mem hS hB
  set a := sInf (fl '' J) with hadef
  set b := sSup (fl '' J) with hbdef
  have ab : a ≤ b := csInf_le_csSup hS (OrderBot.bddBelow _) hB
  have hb2 : b ≤ 2^L := hb ▸ flb xb
  -- the outer set
  set out : Set I := ray L (b+1) \ ray L a with hout
  set inn : Set I := ray L b \ ray L (a+1) with hinn
  have o1 : J ⊆ out := by
    intro x hx
    rw [hout, Set.mem_sdiff, flr, flr]
    have h1 : fl x ≤ b := le_csSup hB ⟨x, hx, rfl⟩
    have h2 : a ≤ fl x := csInf_le (OrderBot.bddBelow _) ⟨x, hx, rfl⟩
    omega
  have i1 : inn ⊆ J := by
    intro x hx
    rw [hinn, Set.mem_sdiff, flr, flr] at hx
    have m1 : ∀ x y : I, fl x < fl y → x ≤ y := by
      intro x y h
      by_contra hc
      have : (y:ℝ) * 2^L ≤ x * 2^L := mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 hc)) p2.le
      exact absurd (Nat.floor_le_floor this) (not_le.2 h)
    exact hJ.out hxa hxb ⟨m1 _ _ (by omega), m1 _ _ (by omega)⟩
  have rm : ∀ i j, i ≤ j → ray L i ⊆ ray L j := by
    intro i j h x hx; rw [flr] at hx ⊢; omega
  have ds : ∀ i j, i ≤ j → dev μ A (ray L j \ ray L i) t = dev μ A (ray L j) t - dev μ A (ray L i) t := by
    intro i j h
    have := dev_union μ A (J := ray L i) (J' := ray L j \ ray L i) ((ray_meas _ _).diff (ray_meas _ _)) Set.disjoint_sdiff_right t
    rw [Set.union_sdiff_cancel (rm i j h)] at this
    linarith
  have ms : ∀ i j, i ≤ j → μ.real (ray L j \ ray L i) = μ.real (ray L j) - μ.real (ray L i) := by
    intro i j h; exact measureReal_sdiff (rm i j h) (ray_meas _ _)
  have mc : ∀ j, μ.real (ray L (j+1)) - μ.real (ray L j) ≤ M / 2^L := by
    intro j
    rw [ray_succ, measureReal_union (ray_disj _ _) (cell_meas _ _), add_sub_cancel_left]
    rcases (cell L j).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; simp; positivity
    have h1 : (j:ℝ) / 2^L ≤ 1 := hx.1.trans x.2.2
    have h0 : 0 ≤ (j:ℝ) / 2^L := by positivity
    let u : I := ⟨j / 2^L, h0, h1⟩
    let w : I := ⟨min 1 ((j+1) / 2^L), by positivity, min_le_left _ _⟩
    have huw : u ≤ w := by
      refine Subtype.coe_le_coe.1 ?_
      show (j:ℝ) / 2^L ≤ min 1 (((j:ℝ)+1) / 2^L)
      exact le_min h1 (by gcongr; linarith)
    have hs : cell L j ⊆ Set.Icc u w := fun y hy => ⟨hy.1, le_min y.2.2 hy.2.le⟩
    refine (measureReal_mono hs).trans ((hμ u w huw).trans ?_)
    have : (w:ℝ) - u ≤ 1 / 2^L := by
      change min 1 (((j:ℝ)+1) / 2^L) - j / 2^L ≤ 1 / 2^L
      have := min_le_right 1 (((j:ℝ)+1) / 2^L)
      have e : ((j:ℝ)+1) / 2^L - j / 2^L = 1 / 2^L := by ring
      linarith
    calc M * ((w:ℝ) - u) ≤ M * (1 / 2^L) := mul_le_mul_of_nonneg_left this hM
      _ = M / 2^L := by ring
  set Q := ∑ l ∈ range (L+1), lev μ A l t with hQ
  have r1 := abs_le.1 (dev_ray' μ A t L (b+1) (by omega))
  have r2 := abs_le.1 (dev_ray' μ A t L a (by omega))
  have r3 := abs_le.1 (dev_ray' μ A t L b (by omega))
  have r4 := abs_le.1 (dev_ray' μ A t L (a+1) (by omega))
  have hA : (0:ℝ) ≤ #A := Nat.cast_nonneg _
  have mb := mc b
  have ma := mc a
  have mJo := measureReal_mono (μ := μ) o1
  have mJi := measureReal_mono (μ := μ) i1
  have hR : Rdev μ M A L t = 2 * Q + #A * (2 * (M / 2^L)) := by unfold Rdev; ring
  rw [hR, abs_le]
  have up := dev_mono μ A o1 t
  have lo := dev_mono μ A i1 t
  rw [ds a (b+1) (by omega)] at up
  have mo := ms a (b+1) (by omega)
  rcases Nat.lt_or_ge a b with hab | hab
  · rw [ds (a+1) b (by omega)] at lo
    have mi := ms (a+1) b (by omega)
    have g1 : μ.real out - μ.real J ≤ 2 * (M / 2^L) := by rw [mo]; rw [mi] at mJi; linarith
    have g2 : μ.real J - μ.real inn ≤ 2 * (M / 2^L) := by rw [mi]; rw [mo] at mJo; linarith
    have k1 := mul_le_mul_of_nonneg_left g1 hA
    have k2 := mul_le_mul_of_nonneg_left g2 hA
    constructor <;> linarith
  · have e : a = b := le_antisymm ab hab
    have mq : 0 ≤ M / 2^L := by positivity
    have g1 : μ.real out - μ.real J ≤ 2 * (M / 2^L) := by
      rw [mo, e]; have := measureReal_nonneg (μ := μ) (s := J); linarith
    have g2 : μ.real J ≤ 2 * (M / 2^L) := by rw [mo, e] at mJo; linarith
    have k1 := mul_le_mul_of_nonneg_left g1 hA
    have k2 := mul_le_mul_of_nonneg_left g2 hA
    have lo' : -(#A * μ.real J) ≤ dev μ A J t := by
      unfold dev; rw [← nsmul_eq_mul, ← sum_const, ← sum_neg_distrib]
      refine sum_le_sum fun i _ => ?_
      have : 0 ≤ J.indicator (fun _ => (1:ℝ)) (t i) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith
    have q0 : 0 ≤ Q := sum_nonneg fun l _ => lev_nonneg μ A l t
    constructor <;> linarith

/-! ### Means -/

lemma dev_meas (μ : Measure I) (A : Finset ι) {J : Set I} (hJ : MeasurableSet J) : Measurable (dev μ A J) := by
  unfold dev
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_const.indicator hJ).comp (measurable_pi_apply i)).sub_const _

lemma dev_abs_le (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι) (J : Set I) (t : ι → I) : |dev μ A J t| ≤ #A := by
  unfold dev
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_one, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  have h1 := measureReal_nonneg (μ := μ) (s := J)
  have h2 := measureReal_le_one (μ := μ) (s := J)
  by_cases h : t i ∈ J <;> simp only [h, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true] <;>
    rw [abs_le] <;> constructor <;> linarith

lemma ind_abs (μ : Measure I) [IsProbabilityMeasure μ] (J : Set I) (x : I) :
    |J.indicator (fun _ => (1:ℝ)) x - μ.real J| ≤ 1 := by
  have h1 := measureReal_nonneg (μ := μ) (s := J)
  have h2 := measureReal_le_one (μ := μ) (s := J)
  by_cases h : x ∈ J <;> simp only [h, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true] <;>
    rw [abs_le] <;> constructor <;> linarith

lemma pull (ν : ι → Measure I) [∀ i, IsProbabilityMeasure (ν i)] (i : ι) (g : I → ℝ) (hg : Measurable g) :
    ∫ t, g (t i) ∂(Measure.pi ν) = ∫ x, g x ∂(ν i) := by
  have e := measurePreserving_eval ν i
  have h := integral_map (μ := Measure.pi ν) (φ := Function.eval i) e.measurable.aemeasurable (f := g) hg.aestronglyMeasurable
  rw [e.map_eq] at h
  exact h.symm

lemma mean_zero (μ : Measure I) [IsProbabilityMeasure μ] {J : Set I} (hJ : MeasurableSet J) :
    ∫ x, (J.indicator (fun _ => (1:ℝ)) x - μ.real J) ∂μ = 0 := by
  rw [integral_sub ((integrable_const (1:ℝ)).indicator hJ) (integrable_const _), integral_indicator_const _ hJ]
  simp

lemma mean_sq (μ : Measure I) [IsProbabilityMeasure μ] {J : Set I} (hJ : MeasurableSet J) :
    ∫ x, (J.indicator (fun _ => (1:ℝ)) x - μ.real J) ^ 2 ∂μ ≤ μ.real J := by
  have e2 : ∀ x, (J.indicator (fun _ => (1:ℝ)) x - μ.real J) ^ 2 = J.indicator (fun _ => 1 - 2 * μ.real J) x + μ.real J ^ 2 := by
    intro x
    by_cases h : x ∈ J
    · simp only [h, Set.indicator_of_mem]; ring
    · simp only [h, Set.indicator_of_notMem, not_false_eq_true]; ring
  simp only [e2]
  rw [integral_add ((integrable_const _).indicator hJ) (integrable_const _), integral_indicator_const _ hJ]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg (μ.real J)]

lemma dev_sq (ν : ι → Measure I) [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure I) [IsProbabilityMeasure μ]
    (A : Finset ι) (hA : ∀ i ∈ A, ν i = μ) {J : Set I} (hJ : MeasurableSet J) :
    ∫ t, dev μ A J t ^ 2 ∂(Measure.pi ν) ≤ #A * μ.real J := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : I → ℝ, g = fun x => J.indicator (fun _ => (1:ℝ)) x - μ.real J := ⟨_, rfl⟩
  have hgm : Measurable g := by rw [hg]; exact (measurable_const.indicator hJ).sub_const _
  have hg1 : ∀ x, |g x| ≤ 1 := by intro x; rw [hg]; exact ind_abs μ J x
  have hXm : ∀ i, Measurable fun t : ι → I => g (t i) := fun i => hgm.comp (measurable_pi_apply i)
  have hi : ∀ i ∈ A, ∫ t, g (t i) ∂(Measure.pi ν) = 0 := by
    intro i hiA
    rw [pull ν i g hgm, hA i hiA, hg]; exact mean_zero μ hJ
  have hsq : ∀ i ∈ A, ∫ t, g (t i) * g (t i) ∂(Measure.pi ν) ≤ μ.real J := by
    intro i hiA
    rw [pull ν i (fun x => g x * g x) (hgm.mul hgm), hA i hiA, hg]
    simpa [sq] using mean_sq μ hJ
  have hind : ProbabilityTheory.iIndepFun (fun i (t : ι → I) => g (t i)) (Measure.pi ν) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => g) fun _ => hgm.aemeasurable
  have hcross : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∫ t, g (t i) * g (t j) ∂(Measure.pi ν) = 0 := by
    intro i hiA j _ hij
    have := (hind.indepFun hij).integral_fun_mul_eq_mul_integral (hXm i).aestronglyMeasurable (hXm j).aestronglyMeasurable
    rw [this, hi i hiA, zero_mul]
  have hint : ∀ i j, Integrable (fun t : ι → I => g (t i) * g (t j)) (Measure.pi ν) := fun i j =>
    Integrable.of_bound ((hXm i).mul (hXm j)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (hg1 _) (abs_nonneg _) (hg1 _))
  have e : ∀ t, dev μ A J t ^ 2 = ∑ i ∈ A, ∑ j ∈ A, g (t i) * g (t j) := by
    intro t; rw [sq, dev, sum_mul_sum, hg]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hiA => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, sum_eq_single_of_mem i hiA fun j hj hji => hcross i hiA j hj (Ne.symm hji)]
  exact hsq i hiA

lemma lev_meas (μ : Measure I) (A : Finset ι) (l : ℕ) : Measurable (lev μ A l) := by
  unfold lev
  exact (Finset.measurable_sum _ fun j _ => (dev_meas μ A (cell_meas l j)).pow_const 2).sqrt

lemma lev_int (ν : ι → Measure I) [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι)
    (l : ℕ) : Integrable (lev μ A l) (Measure.pi ν) := by
  refine Integrable.of_bound (lev_meas μ A l).aestronglyMeasurable (√(∑ j ∈ range (2^l + 1), (#A:ℝ)^2)) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lev_nonneg μ A l t)]
  refine Real.sqrt_le_sqrt (sum_le_sum fun j _ => ?_)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (dev_abs_le μ A _ t) 2

lemma cells_sum (μ : Measure I) [IsProbabilityMeasure μ] (l : ℕ) : ∑ j ∈ range (2^l + 1), μ.real (cell l j) ≤ 1 := by
  have : ∀ n, ∑ j ∈ range n, μ.real (cell l j) = μ.real (ray l n) := by
    intro n
    induction n with
    | zero => simp [ray_zero]
    | succ n ih => rw [sum_range_succ, ih, ray_succ, measureReal_union (ray_disj _ _) (cell_meas _ _)]
  rw [this]; exact measureReal_le_one

lemma lev_mean (ν : ι → Measure I) [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure I) [IsProbabilityMeasure μ] (A : Finset ι)
    (hA : ∀ i ∈ A, ν i = μ) (l : ℕ) : ∫ t, lev μ A l t ∂(Measure.pi ν) ≤ √(#A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [lev, dev]
  have hc : 0 < √(#A : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hne.card_pos)
  set c := √(#A : ℝ) with hcd
  have hcc : c * c = #A := Real.mul_self_sqrt (Nat.cast_nonneg _)
  set S : (ι → I) → ℝ := fun t => ∑ j ∈ range (2^l + 1), dev μ A (cell l j) t ^ 2 with hS
  have hdi : ∀ j, Integrable (fun t => dev μ A (cell l j) t ^ 2) (Measure.pi ν) := fun j => by
    refine Integrable.of_bound ((dev_meas μ A (cell_meas l j)).pow_const 2).aestronglyMeasurable ((#A:ℝ)^2) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (dev_abs_le μ A _ t) 2
  have hSi : Integrable S (Measure.pi ν) := integrable_finsetSum _ fun j _ => hdi j
  have hSm : ∫ t, S t ∂(Measure.pi ν) ≤ c * c := by
    rw [hS, integral_finsetSum _ fun j _ => hdi j, hcc]
    calc _ ≤ ∑ j ∈ range (2^l+1), (#A:ℝ) * μ.real (cell l j) := sum_le_sum fun j _ => dev_sq ν μ A hA (cell_meas l j)
      _ ≤ #A * 1 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (cells_sum μ l) (Nat.cast_nonneg _)
      _ = #A := mul_one _
  have pt : ∀ t, lev μ A l t ≤ (1 / (2*c)) * S t + c / 2 := by
    intro t
    have s0 : 0 ≤ S t := sum_nonneg fun _ _ => sq_nonneg _
    have e : lev μ A l t * lev μ A l t = S t := Real.mul_self_sqrt s0
    rw [← e]
    have : (1 / (2*c)) * (lev μ A l t * lev μ A l t) + c / 2 - lev μ A l t = (lev μ A l t - c)^2 / (2*c) := by field_simp; ring
    have : 0 ≤ (lev μ A l t - c)^2 / (2*c) := by positivity
    linarith
  calc _ ≤ ∫ t, ((1 / (2*c)) * S t + c / 2) ∂(Measure.pi ν) :=
        integral_mono (lev_int ν μ A l) ((hSi.const_mul _).add (integrable_const _)) pt
    _ = (1 / (2*c)) * ∫ t, S t ∂(Measure.pi ν) + c / 2 := by
        rw [integral_add (hSi.const_mul _) (integrable_const _), integral_const_mul]; simp
    _ ≤ (1 / (2*c)) * (c * c) + c / 2 := by gcongr
    _ = c := by field_simp; ring

lemma Rdev_int (ν : ι → Measure I) [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure I) [IsProbabilityMeasure μ] (M : ℝ)
    (A : Finset ι) (L : ℕ) : Integrable (Rdev μ M A L) (Measure.pi ν) :=
  ((integrable_finsetSum _ fun l _ => lev_int ν μ A l).const_mul 2).add (integrable_const _)

theorem Rdev_mean (ν : ι → Measure I) [∀ i, IsProbabilityMeasure (ν i)] (μ : Measure I) [IsProbabilityMeasure μ] (M : ℝ)
    (A : Finset ι) (hA : ∀ i ∈ A, ν i = μ) (L : ℕ) :
    ∫ t, Rdev μ M A L t ∂(Measure.pi ν) ≤ 2 * (L+1) * √(#A) + 2 * M * #A / 2^L := by
  unfold Rdev
  rw [integral_add ((integrable_finsetSum _ fun l _ => lev_int ν μ A l).const_mul 2) (integrable_const _),
    integral_const_mul, integral_finsetSum _ fun l _ => lev_int ν μ A l]
  have : ∑ l ∈ range (L+1), ∫ t, lev μ A l t ∂(Measure.pi ν) ≤ (L+1) * √(#A) := by
    calc _ ≤ ∑ l ∈ range (L+1), √(#A) := sum_le_sum fun l _ => lev_mean ν μ A hA l
      _ = _ := by simp
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

end Counts
end DoubleAuction

namespace DoubleAuction
namespace Market
variable {nB nS m : ℕ}

/-! ### The assumptions of Sections 2 and 4 -/

/-- Symmetry, single crossing, Assumption 1 with constant `α` and the lower half of Assumption 2 with constant `β`. -/
structure Regular (E : Market nB nS m) (α β : ℝ) : Prop where
  /-- Agents of one side have the same value function, and it does not matter who has which type. -/
  symm : ∀ (π : Equiv.Perm (Fin nB)) (ρ : Equiv.Perm (Fin nS)) i ℓ t,
    E.v (Sum.map π ρ i) ℓ t = E.v i ℓ (t ∘ Sum.map π ρ)
  /-- Single crossing. -/
  cross : ∀ i j ℓ t (x : I), i ≠ j → t i < x → E.v j ℓ t ≤ E.v i ℓ t →
    E.v j ℓ (Function.update t i x) < E.v i ℓ (Function.update t i x)
  /-- Assumption 1: one agent's type moves another's value by at most `α` over the size of the side. -/
  small : ∀ i j ℓ t (x : I), i ≠ j → |E.v i ℓ (Function.update t j x) - E.v i ℓ t| ≤ α / size j
  /-- Assumption 2 (the part that is needed). -/
  apart : ∀ i j ℓ t, i ≠ j → i.isLeft = j.isLeft → β * |(t i : ℝ) - t j| ≤ |E.v i ℓ t - E.v j ℓ t|

/-- `q` is the allocation of a competitive mechanism: demand and supply are equal, and at every profile of types there is
a price at which `q i t` units are best for every agent `i`. -/
def Competitive (E : Market nB nS m) (q : Agent nB nS → (Agent nB nS → I) → ℕ) : Prop :=
  ∀ t, (∀ i, q i t ≤ m) ∧ ∑ b, q (Sum.inl b) t = ∑ s, q (Sum.inr s) t ∧
    ∃ p : ℝ, ∀ i, ∀ q' ≤ m, sg i * (E.worth i q' t - p * q') ≤ sg i * (E.worth i (q i t) t - p * q i t)

variable {E : Market nB nS m} {α β : ℝ} {K : ℕ}

lemma order (hE : E.Regular α β) {i j : Agent nB nS} (hs : i.isLeft = j.isLeft) (ℓ : Fin m) (t : Agent nB nS → I)
    (h : t i ≤ t j) : E.v i ℓ t + β * ((t j : ℝ) - t i) ≤ E.v j ℓ t := by
  by_cases hij : i = j
  · subst hij; simp
  have sw : ∀ s : Agent nB nS → I, s i = s j → E.v i ℓ s = E.v j ℓ s := by
    intro s hsij
    rcases i with a | a <;> rcases j with b | b <;> simp at hs
    · have := hE.symm (Equiv.swap a b) 1 (Sum.inl b) ℓ s
      simp only [Sum.map_inl, Equiv.swap_apply_right] at this
      rw [this]; congr 1; funext z
      rcases z with z | z
      · simp only [Function.comp, Sum.map_inl]
        rcases em (z = a) with hz | hz
        · subst hz; simp [hsij]
        · by_cases hz2 : z = b
          · subst hz2; simp [hsij]
          · rw [Equiv.swap_apply_of_ne_of_ne hz hz2]
      · simp
    · have := hE.symm 1 (Equiv.swap a b) (Sum.inr b) ℓ s
      simp only [Sum.map_inr, Equiv.swap_apply_right] at this
      rw [this]; congr 1; funext z
      rcases z with z | z
      · simp
      · simp only [Function.comp, Sum.map_inr]
        rcases em (z = a) with hz | hz
        · subst hz; simp [hsij]
        · by_cases hz2 : z = b
          · subst hz2; simp [hsij]
          · rw [Equiv.swap_apply_of_ne_of_ne hz hz2]
  rcases h.eq_or_lt with h | h
  · rw [sw t h, h]; simp
  · have h1 := sw (Function.update t j (t i)) (by rw [Function.update_of_ne hij, Function.update_self])
    have h2 := hE.cross j i ℓ (Function.update t j (t i)) (t j) (Ne.symm hij) (by simpa using h) h1.le
    simp only [Function.update_idem, Function.update_eq_self] at h2
    have h3 := hE.apart j i ℓ t (Ne.symm hij) hs.symm
    have h4 : (t i : ℝ) < t j := h
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
    linarith

/-! ### Counting units -/

/-- One side of the market. -/
def As (nB nS : ℕ) (s : Bool) : Finset (Agent nB nS) := {i | i.isLeft = s}
/-- One side of the group `k`. -/
def Ak (nB nS K : ℕ) (s : Bool) (k : ℕ) : Finset (Agent nB nS) := {i | i.isLeft = s ∧ grp K i = k}

open Classical in
/-- Number of units of the agents in `A` with the property `P`. -/
noncomputable def Num (A : Finset (Agent nB nS)) (P : Agent nB nS → Fin m → Prop) : ℝ :=
  ∑ i ∈ A, ∑ ℓ, if P i ℓ then (1:ℝ) else 0

lemma Num_nonneg (A : Finset (Agent nB nS)) (P : Agent nB nS → Fin m → Prop) : 0 ≤ Num A P := by
  unfold Num; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma Num_or (A : Finset (Agent nB nS)) (P Q R : Agent nB nS → Fin m → Prop) (h : ∀ i ∈ A, ∀ ℓ, P i ℓ → Q i ℓ ∨ R i ℓ) :
    Num A P ≤ Num A Q + Num A R := by
  unfold Num; rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun ℓ _ => ?_
  have := h i hi ℓ
  by_cases h1 : P i ℓ <;> by_cases h2 : Q i ℓ <;> by_cases h3 : R i ℓ <;> simp [h1, h2, h3] at this ⊢

lemma Num_mono {A A' : Finset (Agent nB nS)} (hA : A ⊆ A') (P Q : Agent nB nS → Fin m → Prop) (h : ∀ i ∈ A, ∀ ℓ, P i ℓ → Q i ℓ) :
    Num A P ≤ Num A' Q := by
  unfold Num
  refine (sum_le_sum fun i hi => sum_le_sum fun ℓ _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hA
    fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have := h i hi ℓ
  by_cases h1 : P i ℓ <;> by_cases h2 : Q i ℓ <;> simp [h1, h2] at this ⊢

lemma Num_le (A : Finset (Agent nB nS)) (P : Agent nB nS → Fin m → Prop) : Num A P ≤ m * #A := by
  unfold Num
  calc _ ≤ ∑ i ∈ A, ∑ ℓ : Fin m, (1:ℝ) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = _ := by simp [mul_comm]

lemma Num_disj (A : Finset (Agent nB nS)) (P Q R : Agent nB nS → Fin m → Prop) (h : ∀ i ∈ A, ∀ ℓ, P i ℓ ↔ Q i ℓ ∨ R i ℓ)
    (hd : ∀ i ∈ A, ∀ ℓ, ¬ (Q i ℓ ∧ R i ℓ)) : Num A P = Num A Q + Num A R := by
  unfold Num; rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ℓ _ => ?_
  have := h i hi ℓ; have := hd i hi ℓ
  by_cases h1 : P i ℓ <;> by_cases h2 : Q i ℓ <;> by_cases h3 : R i ℓ <;> simp_all

lemma Num_sides (P : Agent nB nS → Fin m → Prop) : Num univ P = Num (As nB nS true) P + Num (As nB nS false) P := by
  unfold Num As
  rw [← sum_filter_add_sum_filter_not univ fun i : Agent nB nS => i.isLeft = true]
  simp

lemma Num_groups (hK : 0 < K) (s : Bool) (P : Agent nB nS → Fin m → Prop) :
    Num (As nB nS s) P = ∑ k ∈ range K, Num (Ak nB nS K s k) P := by
  unfold Num As Ak
  rw [← sum_fiberwise_of_maps_to (t := range K) (g := fun i => grp K i) fun i _ => mem_range.2 (Nat.mod_lt _ hK)]
  simp [filter_filter]

/-- Units that are traded at the price `p`: values above it, costs not above it. -/
def Ref (E : Market nB nS m) (t : Agent nB nS → I) (p : ℝ) (i : Agent nB nS) (ℓ : Fin m) : Prop :=
  if i.isLeft then p < E.v i ℓ t else E.v i ℓ t ≤ p
/-- Units with a value in `J`. -/
def In (E : Market nB nS m) (t : Agent nB nS → I) (J : Set ℝ) (i : Agent nB nS) (ℓ : Fin m) : Prop := E.v i ℓ t ∈ J

noncomputable def Dem (E : Market nB nS m) (t : Agent nB nS → I) (p : ℝ) : ℝ := Num (As nB nS true) (E.Ref t p)
noncomputable def Sup (E : Market nB nS m) (t : Agent nB nS → I) (p : ℝ) : ℝ := Num (As nB nS false) (E.Ref t p)

lemma mem_As {s : Bool} {i : Agent nB nS} : i ∈ As nB nS s ↔ i.isLeft = s := by simp [As]
lemma mem_Ak {s : Bool} {k : ℕ} {i : Agent nB nS} : i ∈ Ak nB nS K s k ↔ i.isLeft = s ∧ grp K i = k := by simp [Ak]

lemma gap (t : Agent nB nS → I) {a b : ℝ} (hab : a ≤ b) :
    Num univ (E.In t (Set.Ioc a b)) = E.Dem t a - E.Dem t b + E.Sup t b - E.Sup t a := by
  have h1 : E.Dem t a = E.Dem t b + Num (As nB nS true) (E.In t (Set.Ioc a b)) := by
    refine Num_disj _ _ _ _ (fun i hi ℓ => ?_) fun i hi ℓ => ?_ <;> have := mem_As.1 hi <;>
      simp only [Ref, In, this, if_true, Set.mem_Ioc]
    · constructor
      · intro h; rcases le_or_gt (E.v i ℓ t) b with h' | h'
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl h'
      · rintro (h | h)
        · linarith
        · exact h.1
    · rintro ⟨h, h'⟩; linarith [h'.2]
  have h2 : E.Sup t b = E.Sup t a + Num (As nB nS false) (E.In t (Set.Ioc a b)) := by
    refine Num_disj _ _ _ _ (fun i hi ℓ => ?_) fun i hi ℓ => ?_ <;> have := mem_As.1 hi <;>
      simp only [Ref, In, this, Bool.false_eq_true, if_false, Set.mem_Ioc]
    · constructor
      · intro h; rcases le_or_gt (E.v i ℓ t) a with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', h⟩
      · rintro (h | h)
        · linarith
        · exact h.2
    · rintro ⟨h, h'⟩; linarith [h'.1]
  rw [Num_sides]; linarith

lemma card_dem (t : Agent nB nS → I) (p : ℝ) : (#{x : Fin nB × Fin m | p < E.v (Sum.inl x.1) x.2 t} : ℝ) = E.Dem t p := by
  classical
  unfold Dem Num As Ref
  rw [sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, if_true, Bool.false_eq_true, if_false, sum_const_zero, add_zero]
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp
lemma card_sup (t : Agent nB nS → I) (p : ℝ) : (#{x : Fin nS × Fin m | E.v (Sum.inr x.1) x.2 t ≤ p} : ℝ) = E.Sup t p := by
  classical
  unfold Sup Num As Ref
  rw [sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false, sum_const_zero, zero_add]
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp

lemma clearing_set (t : Agent nB nS → I) : {p | 0 ≤ p ∧ p ≤ 1 ∧ #{x : Fin nB × Fin m | p < E.v (Sum.inl x.1) x.2 t} ≤
    #{x : Fin nS × Fin m | E.v (Sum.inr x.1) x.2 t ≤ p}} = {p | 0 ≤ p ∧ p ≤ 1 ∧ E.Dem t p ≤ E.Sup t p} := by
  ext p; simp only [Set.mem_ofPred_eq, ← card_dem, ← card_sup, Nat.cast_le]

lemma one_mem (t : Agent nB nS → I) : (1:ℝ) ∈ {p | 0 ≤ p ∧ p ≤ 1 ∧ E.Dem t p ≤ E.Sup t p} := by
  refine ⟨zero_le_one, le_rfl, ?_⟩
  have : E.Dem t 1 = 0 := by
    unfold Dem Num
    refine sum_eq_zero fun i hi => sum_eq_zero fun ℓ _ => ?_
    simp [Ref, mem_As.1 hi, E.le_one i ℓ t]
  rw [this]; exact Num_nonneg _ _

lemma clearing_hi (t : Agent nB nS → I) {p : ℝ} (h : E.clearing t < p) : E.Dem t p ≤ E.Sup t p := by
  unfold clearing at h; rw [clearing_set] at h
  obtain ⟨q, hq, hqp⟩ := exists_lt_of_csInf_lt ⟨1, one_mem t⟩ h
  have := gap (E := E) t hqp.le
  have a : E.Dem t p ≤ E.Dem t q := Num_mono subset_rfl _ _ fun i hi ℓ => by
    simp only [Ref, mem_As.1 hi, if_true]; intro h; linarith
  have b : E.Sup t q ≤ E.Sup t p := Num_mono subset_rfl _ _ fun i hi ℓ => by
    simp only [Ref, mem_As.1 hi, Bool.false_eq_true, if_false]; intro h; linarith
  linarith [hq.2.2]

lemma clearing_lo (t : Agent nB nS → I) {p : ℝ} (h : p < E.clearing t) : E.Sup t p ≤ E.Dem t p := by
  rcases lt_or_ge p 0 with h0 | h0
  · have : E.Sup t p = 0 := by
      unfold Sup Num
      refine sum_eq_zero fun i hi => sum_eq_zero fun ℓ _ => ?_
      have := E.nonneg i ℓ t
      simp only [Ref, mem_As.1 hi, Bool.false_eq_true, if_false]
      rw [if_neg]; linarith
    rw [this]; exact Num_nonneg _ _
  · unfold clearing at h; rw [clearing_set] at h
    have bd : BddBelow {p | 0 ≤ p ∧ p ≤ 1 ∧ E.Dem t p ≤ E.Sup t p} := ⟨0, fun _ h => h.1⟩
    have h1 : p ≤ 1 := h.le.trans (csInf_le bd (one_mem t))
    by_contra hc
    exact absurd (csInf_le bd ⟨h0, h1, (not_le.1 hc).le⟩) (not_le.2 h)

/-! ### Counts and types -/

/-- The agents of one side with values in an interval are those with types in an interval. -/
lemma hull (hE : E.Regular α β) (hβ : 0 < β) (s : Bool) (ℓ : Fin m) (t : Agent nB nS → I) (J : Set ℝ) (hJ : J.OrdConnected)
    (μ : Measure I) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ a b : I, a ≤ b → μ.real (Set.Icc a b) ≤ M * (b - a)) :
    ∃ T : Set I, T.OrdConnected ∧ (∀ i, i.isLeft = s → (t i ∈ T ↔ E.v i ℓ t ∈ J)) ∧
      ∀ x h : ℝ, 0 ≤ h → J ⊆ Set.Icc x (x + h) → μ.real T ≤ M * h / β := by
  classical
  let F : Finset (Agent nB nS) := {i | i.isLeft = s ∧ E.v i ℓ t ∈ J}
  have hF : ∀ i, i ∈ F ↔ i.isLeft = s ∧ E.v i ℓ t ∈ J := fun i => by simp [F]
  rcases F.eq_empty_or_nonempty with h0 | h0
  · refine ⟨∅, Set.ordConnected_empty, fun i hi => ?_, fun x h hh _ => by simp; positivity⟩
    simp only [Set.mem_empty_iff_false, false_iff]
    intro h; have := (hF i).2 ⟨hi, h⟩; rw [h0] at this; simp at this
  · obtain ⟨a, ha, hamin⟩ := F.exists_min_image t h0
    obtain ⟨b, hb, hbmax⟩ := F.exists_max_image t h0
    have ha' := (hF a).1 ha
    have hb' := (hF b).1 hb
    have mono : ∀ i j, i.isLeft = s → j.isLeft = s → t i ≤ t j → E.v i ℓ t ≤ E.v j ℓ t := by
      intro i j hi hj h
      have := order hE (hi.trans hj.symm) ℓ t h
      have h' : (t i : ℝ) ≤ t j := h
      nlinarith [mul_nonneg hβ.le (sub_nonneg.2 h')]
    refine ⟨Set.Icc (t a) (t b), Set.ordConnected_Icc, fun i hi => ⟨fun h => ?_, fun h => ?_⟩, fun x h hh hs => ?_⟩
    · exact hJ.out ha'.2 hb'.2 ⟨mono _ _ ha'.1 hi h.1, mono _ _ hi hb'.1 h.2⟩
    · have := (hF i).2 ⟨hi, h⟩; exact ⟨hamin i this, hbmax i this⟩
    · have hab := hamin b hb
      refine (hμ _ _ hab).trans ?_
      have := order hE (ha'.1.trans hb'.1.symm) ℓ t hab
      have h1 := hs ha'.2
      have h2 := hs hb'.2
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM
      rw [le_div_iff₀ hβ]
      linarith [h1.1, h2.2]

lemma count_dev (μ : Measure I) (A : Finset (Agent nB nS)) (T : Set I) (t : Agent nB nS → I) :
    ∑ i ∈ A, T.indicator (fun _ => (1:ℝ)) (t i) = #A * μ.real T + dev μ A T t := by
  unfold dev; rw [sum_sub_distrib]; simp

section Bounds
variable (hE : E.Regular α β) (hβ : 0 < β) (μ : Bool → Measure I) [∀ s, IsProbabilityMeasure (μ s)] {M : ℝ} (hM : 0 ≤ M)
  (hμ : ∀ s, ∀ a b : I, a ≤ b → (μ s).real (Set.Icc a b) ≤ M * (b - a)) (L : ℕ)
include hE hβ hM hμ

lemma window (s : Bool) (t : Agent nB nS → I) (J : Set ℝ) (hJ : J.OrdConnected) (x h : ℝ) (hh : 0 ≤ h) (hs : J ⊆ Set.Icc x (x + h)) :
    Num (As nB nS s) (E.In t J) ≤ m * (#(As nB nS s) * (M * h / β) + Rdev (μ s) M (As nB nS s) L t) := by
  classical
  unfold Num; rw [sum_comm]
  calc _ ≤ ∑ ℓ : Fin m, (#(As nB nS s) * (M * h / β) + Rdev (μ s) M (As nB nS s) L t) := sum_le_sum fun ℓ _ => ?_
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨T, hT, hi, hw⟩ := hull hE hβ s ℓ t J hJ (μ s) hM (hμ s)
  have e : ∑ i ∈ As nB nS s, (if E.In t J i ℓ then (1:ℝ) else 0) = ∑ i ∈ As nB nS s, T.indicator (fun _ => (1:ℝ)) (t i) := by
    refine sum_congr rfl fun i hi' => ?_
    have := hi i (mem_As.1 hi')
    by_cases h : t i ∈ T
    · rw [if_pos (show E.In t J i ℓ from this.1 h), Set.indicator_of_mem h]
    · rw [if_neg (show ¬ E.In t J i ℓ from fun q => h (this.2 q)), Set.indicator_of_notMem h]
  rw [e, count_dev (μ s)]
  have a := abs_le.1 (dev_interval (μ s) hM (hμ s) (As nB nS s) L t T hT)
  have b := mul_le_mul_of_nonneg_left (hw x h hh hs) (Nat.cast_nonneg (α := ℝ) #(As nB nS s))
  linarith

/-- A group holds its share of the units with values in an interval, up to the deviations. -/
lemma share (s : Bool) (k : ℕ) (t : Agent nB nS → I) (J : Set ℝ) (hJ : J.OrdConnected) (hn : 0 < #(As nB nS s)) :
    |Num (Ak nB nS K s k) (E.In t J) - #(Ak nB nS K s k) / #(As nB nS s) * Num (As nB nS s) (E.In t J)| ≤
      m * (#(Ak nB nS K s k) / #(As nB nS s) * Rdev (μ s) M (As nB nS s) L t + Rdev (μ s) M (Ak nB nS K s k) L t) := by
  classical
  have hn' : (0:ℝ) < #(As nB nS s) := by exact_mod_cast hn
  unfold Num; rw [sum_comm, sum_comm (s := As nB nS s), mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ ℓ : Fin m, (#(Ak nB nS K s k) / #(As nB nS s) * Rdev (μ s) M (As nB nS s) L t + Rdev (μ s) M (Ak nB nS K s k) L t) :=
        sum_le_sum fun ℓ _ => ?_
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨T, hT, hi, -⟩ := hull hE hβ s ℓ t J hJ (μ s) hM (hμ s)
  have e : ∀ A : Finset (Agent nB nS), (∀ i ∈ A, i.isLeft = s) →
      ∑ i ∈ A, (if E.In t J i ℓ then (1:ℝ) else 0) = #A * (μ s).real T + dev (μ s) A T t := by
    intro A hA
    rw [← count_dev]
    refine sum_congr rfl fun i hi' => ?_
    have := hi i (hA i hi')
    by_cases h : t i ∈ T
    · rw [if_pos (show E.In t J i ℓ from this.1 h), Set.indicator_of_mem h]
    · rw [if_neg (show ¬ E.In t J i ℓ from fun q => h (this.2 q)), Set.indicator_of_notMem h]
  rw [e _ fun i h => (mem_Ak.1 h).1, e _ fun i h => mem_As.1 h]
  have a := dev_interval (μ s) hM (hμ s) (As nB nS s) L t T hT
  have b := dev_interval (μ s) hM (hμ s) (Ak nB nS K s k) L t T hT
  set r : ℝ := #(Ak nB nS K s k) / #(As nB nS s) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrn : (#(Ak nB nS K s k) : ℝ) = r * #(As nB nS s) := by rw [hr]; field_simp
  have e2 : #(Ak nB nS K s k) * (μ s).real T + dev (μ s) (Ak nB nS K s k) T t - r * (#(As nB nS s) * (μ s).real T + dev (μ s) (As nB nS s) T t)
      = dev (μ s) (Ak nB nS K s k) T t - r * dev (μ s) (As nB nS s) T t := by rw [hrn]; ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hr0]
  have := mul_le_mul_of_nonneg_left a hr0
  linarith

end Bounds

/-! ### Small changes of values -/

lemma card_As (s : Bool) : #(As nB nS s) = if s then nB else nS := by
  classical
  cases s
  · have : As nB nS false = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext i; rcases i with i | i <;> simp [As]
    rw [this, card_map, card_univ, Fintype.card_fin]; simp
  · have : As nB nS true = univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext i; rcases i with i | i <;> simp [As]
    rw [this, card_map, card_univ, Fintype.card_fin]; simp

lemma size_eq (j : Agent nB nS) : (size j : ℝ) = #(As nB nS j.isLeft) := by
  rw [card_As]; cases j <;> simp [size]

lemma change (hE : E.Regular α β) (i : Agent nB nS) (ℓ : Fin m) (t t' : Agent nB nS → I) (F : Finset (Agent nB nS)) :
    i ∉ F → (∀ j, j ∉ F → t' j = t j) → |E.v i ℓ t' - E.v i ℓ t| ≤ ∑ j ∈ F, α / size j := by
  classical
  induction F using Finset.induction generalizing t' with
  | empty =>
    intro _ h
    have : t' = t := funext fun j => h j (by simp)
    simp [this]
  | insert a F ha ih =>
    intro hi h
    rw [sum_insert ha]
    have h1 := ih (Function.update t' a (t a)) (fun h' => hi (mem_insert_of_mem h')) (by
      intro j hj
      by_cases hja : j = a
      · subst hja; simp
      · rw [Function.update_of_ne hja]; exact h j (by simp [hja, hj]))
    have h2 := hE.small i a ℓ (Function.update t' a (t a)) (t' a) (by rintro rfl; exact hi (mem_insert_self _ _))
    simp only [Function.update_idem, Function.update_eq_self] at h2
    calc _ = |(E.v i ℓ t' - E.v i ℓ (Function.update t' a (t a))) + (E.v i ℓ (Function.update t' a (t a)) - E.v i ℓ t)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 h1)

lemma change_group (hE : E.Regular α β) (hα : 0 ≤ α) {ρ : ℝ} (hn : ∀ s, 0 < #(As nB nS s))
    (hρ : ∀ s k, (#(Ak nB nS K s k) : ℝ) ≤ ρ * #(As nB nS s))
    (i : Agent nB nS) (ℓ : Fin m) (t t' : Agent nB nS → I) (k : ℕ) (hi : t' i = t i) (h : ∀ j, grp K j ≠ k → t' j = t j) :
    |E.v i ℓ t' - E.v i ℓ t| ≤ 2 * α * ρ := by
  classical
  refine (change hE i ℓ t t' ({j | grp K j = k ∧ j ≠ i} : Finset (Agent nB nS)) (by simp) fun j hj => ?_).trans ?_
  · by_cases hji : j = i
    · rw [hji, hi]
    · exact h j fun hk => hj (by simp [hk, hji])
  have side : ∀ s, ∑ j ∈ Ak nB nS K s k, α / size j ≤ α * ρ := by
    intro s
    have hn' : (0:ℝ) < #(As nB nS s) := by exact_mod_cast hn s
    have : ∑ j ∈ Ak nB nS K s k, α / size j = #(Ak nB nS K s k) * (α / #(As nB nS s)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun j hj => by rw [size_eq, (mem_Ak.1 hj).1]
    rw [this, mul_div_assoc', div_le_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_left (hρ s k) hα]
  calc _ ≤ ∑ j ∈ Ak nB nS K true k ∪ Ak nB nS K false k, α / size j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by positivity
        intro j hj
        have hj := (mem_filter.1 hj).2
        rw [mem_union, mem_Ak, mem_Ak]
        cases j <;> simp [hj.1]
    _ ≤ ∑ j ∈ Ak nB nS K true k, α / size j + ∑ j ∈ Ak nB nS K false k, α / size j := by
        rw [sum_union]
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (mem_Ak.1 h1).1.symm.trans (mem_Ak.1 h2).1; simp at this
    _ ≤ _ := by linarith [side true, side false]

end Market
end DoubleAuction

namespace DoubleAuction
namespace Market
variable {nB nS m : ℕ} {E : Market nB nS m} {α β : ℝ} {K : ℕ}

/-! ### Competitive allocations -/

lemma best_units {x : ℝ} {u : Fin m → ℝ} (hu : Antitone u) {q : ℕ} (hq : q ≤ m)
    (hb : ∀ q' ≤ m, (∑ ℓ : Fin m, if ℓ.val < q' then u ℓ - x else 0) ≤ ∑ ℓ : Fin m, if ℓ.val < q then u ℓ - x else 0) (ℓ : Fin m) :
    (x < u ℓ → ℓ.val < q) ∧ (ℓ.val < q → x ≤ u ℓ) := by
  constructor
  · intro h; by_contra hl
    refine absurd (hb (ℓ.val + 1) ℓ.2) (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨ℓ, mem_univ _, ?_⟩))
    · by_cases h1 : j.val < q
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]; split_ifs with h2
        · have := hu (show j ≤ ℓ from Fin.le_def.2 (by omega)); linarith
        · exact le_rfl
    · rw [if_neg hl, if_pos (by omega)]; linarith
  · intro h; by_contra hl
    push Not at hl
    refine absurd (hb ℓ.val ℓ.2.le) (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨ℓ, mem_univ _, ?_⟩))
    · by_cases h1 : j.val < ℓ.val
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]; split_ifs with h2
        · have := hu (show ℓ ≤ j from Fin.le_def.2 (by omega)); linarith
        · exact le_rfl
    · rw [if_neg (lt_irrefl _), if_pos h]; linarith

lemma sum_lt_eq {a : ℕ} (ha : a ≤ m) : (∑ ℓ : Fin m, if ℓ.val < a then (1:ℝ) else 0) = a := by
  have : #{ℓ : Fin m | ℓ.val < a} = a := by rw [Fin.card_filter_val_lt]; exact min_eq_right ha
  rw [← sum_filter, sum_const, this]; simp

lemma comp_units {q : Agent nB nS → (Agent nB nS → I) → ℕ} (hq : E.Competitive q) (t : Agent nB nS → I) :
    ∃ p : ℝ, ∀ i ℓ, (sg i * p < sg i * E.v i ℓ t → ℓ.val < q i t) ∧ (ℓ.val < q i t → sg i * p ≤ sg i * E.v i ℓ t) := by
  obtain ⟨hm, -, p, hp⟩ := hq t
  refine ⟨p, fun i => best_units (units i t) (hm i) fun q' hq' => ?_⟩
  have e : ∀ a ≤ m, (∑ ℓ : Fin m, if ℓ.val < a then sg i * E.v i ℓ t - sg i * p else 0) = sg i * (E.worth i a t - p * a) := by
    intro a ha
    rw [← sum_lt_eq ha, worth, sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> ring
  rw [e _ hq', e _ (hm i)]; exact hp i q' hq'

lemma sum_As_true (f : Agent nB nS → ℝ) : ∑ i ∈ As nB nS true, f i = ∑ b, f (Sum.inl b) := by
  unfold As; rw [sum_filter, Fintype.sum_sum_type]; simp
lemma sum_As_false (f : Agent nB nS → ℝ) : ∑ i ∈ As nB nS false, f i = ∑ b, f (Sum.inr b) := by
  unfold As; rw [sum_filter, Fintype.sum_sum_type]; simp
lemma sum_Ak_true (k : ℕ) (f : Agent nB nS → ℝ) :
    ∑ i ∈ Ak nB nS K true k, f i = ∑ b with grp K (Sum.inl b : Agent nB nS) = k, f (Sum.inl b) := by
  unfold Ak; rw [sum_filter, Fintype.sum_sum_type, sum_filter]; simp
lemma sum_Ak_false (k : ℕ) (f : Agent nB nS → ℝ) :
    ∑ i ∈ Ak nB nS K false k, f i = ∑ b with grp K (Sum.inr b : Agent nB nS) = k, f (Sum.inr b) := by
  unfold Ak; rw [sum_filter, Fintype.sum_sum_type, sum_filter]; simp

lemma Num_lt (A : Finset (Agent nB nS)) (q : Agent nB nS → ℕ) (hq : ∀ i, q i ≤ m) :
    Num A (fun i (ℓ : Fin m) => ℓ.val < q i) = ∑ i ∈ A, (q i : ℝ) := by
  unfold Num
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_lt_eq (hq i)]
  exact sum_congr rfl fun ℓ _ => by congr

lemma demand_le (i : Agent nB nS) (t : Agent nB nS → I) : E.demand K i t ≤ m := by
  unfold demand; exact (card_le_univ _).trans (by simp)

lemma Num_wants (A : Finset (Agent nB nS)) (t : Agent nB nS → I) :
    Num A (fun i ℓ => E.wants K i ℓ t) = ∑ i ∈ A, (E.demand K i t : ℝ) := by
  rw [← Num_lt A (fun i => E.demand K i t) fun i => demand_le i t]
  unfold Num
  refine sum_congr rfl fun i _ => sum_congr rfl fun ℓ _ => ?_
  have := lt_demand (E := E) (K := K) i ℓ t
  by_cases h : E.wants K i ℓ t
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg fun h' => h (this.1 h')]

/-- Units left over in a group: the difference of demand and supply there. -/
lemma left_over (k : ℕ) (t : Agent nB nS → I) :
    Num (Ak nB nS K true k) (fun i ℓ => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t)) +
      Num (Ak nB nS K false k) (fun i ℓ => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t)) =
    |Num (Ak nB nS K true k) (fun i ℓ => E.wants K i ℓ t) - Num (Ak nB nS K false k) (fun i ℓ => E.wants K i ℓ t)| := by
  have tr : ∀ i, (E.mech K).trades i t ≤ E.demand K i t := fun i => min_le_left _ _
  have e : ∀ A : Finset (Agent nB nS), Num A (fun i ℓ => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t)) =
      Num A (fun i ℓ => E.wants K i ℓ t) - ∑ i ∈ A, ((E.mech K).trades i t : ℝ) := by
    intro A
    rw [← Num_lt A (fun i => (E.mech K).trades i t) fun i => (tr i).trans (demand_le i t), eq_sub_iff_add_eq, eq_comm]
    refine Num_disj _ _ _ _ (fun i _ ℓ => ?_) fun i _ ℓ => ?_ <;>
      have h1 := lt_demand (E := E) (K := K) i ℓ t <;> have h2 := tr i
    · by_cases h : ℓ.val < (E.mech K).trades i t
      · simp [h, h1.1 (h.trans_le h2)]
      · simp [h]
    · by_cases h : ℓ.val < (E.mech K).trades i t
      · simp [h, h1.1 (h.trans_le h2)]
      · simp [h]
  rw [e, e, Num_wants, Num_wants]
  have a1 := traded_buyers (E := E) (K := K) k t
  have a2 := traded_sellers (E := E) (K := K) k t
  have b1 : ∑ i ∈ Ak nB nS K true k, ((E.mech K).trades i t : ℝ) = (min (E.dem K k t) (E.sup K k t) : ℕ) := by
    rw [sum_Ak_true, ← a1]; push_cast; rfl
  have b2 : ∑ i ∈ Ak nB nS K false k, ((E.mech K).trades i t : ℝ) = (min (E.dem K k t) (E.sup K k t) : ℕ) := by
    rw [sum_Ak_false, ← a2]; push_cast; rfl
  have b3 : ∑ i ∈ Ak nB nS K true k, (E.demand K i t : ℝ) = E.dem K k t := by rw [sum_Ak_true, dem]; push_cast; rfl
  have b4 : ∑ i ∈ Ak nB nS K false k, (E.demand K i t : ℝ) = E.sup K k t := by rw [sum_Ak_false, sup]; push_cast; rfl
  rw [b1, b2, b3, b4, Nat.cast_min]
  rcases le_total (E.dem K k t : ℝ) (E.sup K k t) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- Deviations of the types on both sides together. -/
noncomputable def RR (μ : Bool → Measure I) (M : ℝ) (L : ℕ) (t : Agent nB nS → I) : ℝ :=
  Rdev (μ true) M (As nB nS true) L t + Rdev (μ false) M (As nB nS false) L t
/-- Deviations of the types in the group `k`. -/
noncomputable def Rk (μ : Bool → Measure I) (M : ℝ) (L K k : ℕ) (t : Agent nB nS → I) : ℝ :=
  Rdev (μ true) M (Ak nB nS K true k) L t + Rdev (μ false) M (Ak nB nS K false k) L t
/-- Bound for the number of units with values in an interval of length at most `8δ`. -/
noncomputable def WW (m : ℕ) (β : ℝ) (μ : Bool → Measure I) (M : ℝ) (L : ℕ) (δ : ℝ) (t : Agent nB nS → I) : ℝ :=
  m * ((#(As nB nS true) + #(As nB nS false)) * (M * (8 * δ) / β) + RR μ M L t)

/-- The values between the clearing price and the price of group `k`, with a margin. -/
noncomputable def JJ (E : Market nB nS m) (K : ℕ) (δ : ℝ) (k : ℕ) (t : Agent nB nS → I) : Set ℝ :=
  Set.Icc (min (E.clearing t) (E.price K k t) - 2 * δ) (max (E.clearing t) (E.price K k t) + 2 * δ)

section Bounds
variable (hE : E.Regular α β) (hβ : 0 < β) (μ : Bool → Measure I) [∀ s, IsProbabilityMeasure (μ s)] {M : ℝ} (hM : 0 ≤ M)
  (hμ : ∀ s, ∀ a b : I, a ≤ b → (μ s).real (Set.Icc a b) ≤ M * (b - a)) (L : ℕ) {δ : ℝ} (hδ : 0 < δ)
include hE hβ hM hμ hδ

lemma win_all (t : Agent nB nS → I) (P : Agent nB nS → Fin m → Prop) (x h : ℝ) (hh : 0 ≤ h) (h8 : h ≤ 8 * δ)
    (hP : ∀ i ℓ, P i ℓ → E.v i ℓ t ∈ Set.Icc x (x + h)) : Num univ P ≤ WW m β μ M L δ t := by
  have hs : Set.Icc x (x + h) ⊆ Set.Icc x (x + 8 * δ) := Set.Icc_subset_Icc le_rfl (by linarith)
  have a := window hE hβ μ hM hμ L true t _ Set.ordConnected_Icc x (8 * δ) (by linarith) hs
  have b := window hE hβ μ hM hμ L false t _ Set.ordConnected_Icc x (8 * δ) (by linarith) hs
  have c := Num_mono (subset_refl univ) P (E.In t (Set.Icc x (x + h))) fun i _ ℓ h => hP i ℓ h
  rw [Num_sides (E.In t _)] at c
  unfold WW RR; linarith

lemma ref_comp {q : Agent nB nS → (Agent nB nS → I) → ℕ} (hq : E.Competitive q) (t : Agent nB nS → I) :
    Num univ (fun i (ℓ : Fin m) => ¬ (E.Ref t (E.clearing t) i ℓ ↔ ℓ.val < q i t)) ≤ 2 * WW m β μ M L δ t := by
  obtain ⟨p, hp⟩ := comp_units hq t
  obtain ⟨hm, hQ, -⟩ := hq t
  set c := E.clearing t with hc
  have hQ' : Num (As nB nS true) (fun i (ℓ : Fin m) => ℓ.val < q i t) = Num (As nB nS false) (fun i (ℓ : Fin m) => ℓ.val < q i t) := by
    rw [Num_lt _ _ hm, Num_lt _ _ hm, sum_As_true, sum_As_false]; exact_mod_cast hQ
  have w0 : 0 ≤ WW m β μ M L δ t := (Num_nonneg univ _).trans
    (win_all hE hβ μ hM hμ L hδ t (fun _ _ => False) 0 0 le_rfl (by linarith) fun _ _ h => h.elim)
  have buy : ∀ i ℓ, i.isLeft = true → (p < E.v i ℓ t → ℓ.val < q i t) ∧ (ℓ.val < q i t → p ≤ E.v i ℓ t) := by
    intro i ℓ hi; have := hp i ℓ; rcases i with i | i <;> simp [sg] at this hi ⊢; exact this
  have sell : ∀ i ℓ, i.isLeft = false → (E.v i ℓ t < p → ℓ.val < q i t) ∧ (ℓ.val < q i t → E.v i ℓ t ≤ p) := by
    intro i ℓ hi; have := hp i ℓ; rcases i with i | i <;> simp [sg] at this hi ⊢; exact this
  rcases lt_or_ge (c + δ) p with h1 | h1
  · -- the competitive price is higher: nothing lies strictly between
    have z : Num univ (E.In t (Set.Ioo (c + δ) p)) ≤ 0 := by
      have a := clearing_hi (E := E) t (show E.clearing t < c + δ by linarith)
      have b1 : Num (As nB nS true) (E.In t (Set.Ioo (c + δ) p)) + Num (As nB nS true) (fun i (ℓ : Fin m) => ℓ.val < q i t ) ≤ E.Dem t (c + δ) + 
          0 := by
        rw [add_zero]
        have : Num (As nB nS true) (fun i (ℓ : Fin m) => E.In t (Set.Ioo (c + δ) p) i ℓ ∨ ℓ.val < q i t) =
            Num (As nB nS true) (E.In t (Set.Ioo (c + δ) p)) + Num (As nB nS true) (fun i (ℓ : Fin m) => ℓ.val < q i t) :=
          Num_disj _ _ _ _ (fun _ _ _ => Iff.rfl) fun i hi ℓ h => by
            have := (buy i ℓ (mem_As.1 hi)).2 h.2; linarith [h.1.2]
        rw [← this]
        refine Num_mono subset_rfl _ _ fun i hi ℓ h => ?_
        simp only [Ref, mem_As.1 hi, if_true]
        rcases h with h | h
        · exact h.1
        · linarith [(buy i ℓ (mem_As.1 hi)).2 h]
      have b2 : E.Sup t (c + δ) + Num (As nB nS false) (E.In t (Set.Ioo (c + δ) p)) ≤ Num (As nB nS false) (fun i (ℓ : Fin m) => ℓ.val < q i t) := by
        have : Num (As nB nS false) (fun i (ℓ : Fin m) => E.Ref t (c + δ) i ℓ ∨ E.In t (Set.Ioo (c + δ) p) i ℓ) =
            E.Sup t (c + δ) + Num (As nB nS false) (E.In t (Set.Ioo (c + δ) p)) :=
          Num_disj _ _ _ _ (fun _ _ _ => Iff.rfl) fun i hi ℓ h => by
            have h2 := h.1; simp only [Ref, mem_As.1 hi, Bool.false_eq_true, if_false] at h2; linarith [h.2.1]
        rw [← this]
        refine Num_mono subset_rfl _ _ fun i hi ℓ h => (sell i ℓ (mem_As.1 hi)).1 ?_
        simp only [Ref, mem_As.1 hi, Bool.false_eq_true, if_false] at h
        rcases h with h | h
        · linarith
        · exact h.2
      rw [Num_sides]; linarith
    have a1 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Icc c (c + δ))) c δ hδ.le (by linarith) fun _ _ h => h
    have a2 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Icc p (p + 0))) p 0 le_rfl (by linarith) fun _ _ h => h
    have s1 := Num_or univ (fun i (ℓ : Fin m) => ¬ (E.Ref t c i ℓ ↔ ℓ.val < q i t)) (fun i (ℓ : Fin m) => E.In t (Set.Icc c (c+δ)) i ℓ ∨ E.In t (Set.Icc p (p+0)) i ℓ)
      (E.In t (Set.Ioo (c + δ) p)) (by
        intro i _ ℓ h
        have key : c ≤ E.v i ℓ t ∧ E.v i ℓ t ≤ p := by
          by_contra hk
          apply h
          cases hs : i.isLeft
          · have s := sell i ℓ hs
            simp only [Ref, hs, Bool.false_eq_true, if_false]
            constructor
            · intro h'; exact s.1 (by linarith)
            · intro h'; by_contra h2; exact hk ⟨by linarith, s.2 h'⟩
          · have s := buy i ℓ hs
            simp only [Ref, hs, if_true]
            constructor
            · intro h'; by_contra h2; exact hk ⟨h'.le, not_lt.1 fun h3 => h2 (s.1 h3)⟩
            · intro h'; linarith [s.2 h']
        simp only [In, Set.mem_Icc, Set.mem_Ioo]
        rcases le_or_gt (E.v i ℓ t) (c + δ) with h2 | h2
        · exact Or.inl (Or.inl ⟨key.1, h2⟩)
        · rcases key.2.eq_or_lt with h3 | h3
          · exact Or.inl (Or.inr ⟨h3.ge, by linarith⟩)
          · exact Or.inr ⟨h2, h3⟩)
    have s2 := Num_or univ (fun i (ℓ : Fin m) => E.In t (Set.Icc c (c+δ)) i ℓ ∨ E.In t (Set.Icc p (p+0)) i ℓ) _ _ fun _ _ _ h => h
    linarith
  rcases lt_or_ge p (c - δ) with h2 | h2
  · have z : Num univ (E.In t (Set.Ioc p (c - δ))) ≤ 0 := by
      have a := clearing_lo (E := E) t (show c - δ < E.clearing t by linarith)
      rw [gap t h2.le]
      have b1 : E.Dem t p ≤ Num (As nB nS true) (fun i (ℓ : Fin m) => ℓ.val < q i t) := Num_mono subset_rfl _ _ fun i hi ℓ h => by
        simp only [Ref, mem_As.1 hi, if_true] at h; exact (buy i ℓ (mem_As.1 hi)).1 h
      have b2 : Num (As nB nS false) (fun i (ℓ : Fin m) => ℓ.val < q i t) ≤ E.Sup t p := Num_mono subset_rfl _ _ fun i hi ℓ h => by
        simp only [Ref, mem_As.1 hi, Bool.false_eq_true, if_false]; exact (sell i ℓ (mem_As.1 hi)).2 h
      linarith
    have a1 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Icc (c - δ) (c - δ + δ))) (c - δ) δ hδ.le (by linarith) fun _ _ h => h
    have a2 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Icc p (p + 0))) p 0 le_rfl (by linarith) fun _ _ h => h
    have s1 := Num_or univ (fun i (ℓ : Fin m) => ¬ (E.Ref t c i ℓ ↔ ℓ.val < q i t))
      (fun i (ℓ : Fin m) => E.In t (Set.Icc (c - δ) (c - δ + δ)) i ℓ ∨ E.In t (Set.Icc p (p+0)) i ℓ) (E.In t (Set.Ioc p (c - δ))) (by
        intro i _ ℓ h
        have key : p ≤ E.v i ℓ t ∧ E.v i ℓ t ≤ c := by
          by_contra hk
          apply h
          cases hs : i.isLeft
          · have s := sell i ℓ hs
            simp only [Ref, hs, Bool.false_eq_true, if_false]
            constructor
            · intro h'; by_contra h3; exact hk ⟨not_lt.1 fun h4 => h3 (s.1 h4), h'⟩
            · intro h'; linarith [s.2 h']
          · have s := buy i ℓ hs
            simp only [Ref, hs, if_true]
            constructor
            · intro h'; exact s.1 (by linarith)
            · intro h'; by_contra h3; exact hk ⟨s.2 h', not_lt.1 h3⟩
        simp only [In, Set.mem_Icc, Set.mem_Ioc]
        rcases le_or_gt (E.v i ℓ t) (c - δ) with h3 | h3
        · rcases key.1.eq_or_lt with h4 | h4
          · exact Or.inl (Or.inr ⟨h4.le, by linarith⟩)
          · exact Or.inr ⟨h4, h3⟩
        · exact Or.inl (Or.inl ⟨h3.le, by linarith [key.2]⟩))
    have s2 := Num_or univ (fun i (ℓ : Fin m) => E.In t (Set.Icc (c - δ) (c - δ + δ)) i ℓ ∨ E.In t (Set.Icc p (p+0)) i ℓ) _ _ fun _ _ _ h => h
    linarith
  · have := win_all hE hβ μ hM hμ L hδ t (fun i (ℓ : Fin m) => ¬ (E.Ref t c i ℓ ↔ ℓ.val < q i t)) (c - δ) (2 * δ) (by linarith) (by linarith) (by
      intro i ℓ h
      by_contra hk
      apply h
      have hk' : E.v i ℓ t < c - δ ∨ c + δ < E.v i ℓ t := by
        by_contra h3; push Not at h3; exact hk ⟨h3.1, by linarith [h3.2]⟩
      cases hs : i.isLeft
      · have s := sell i ℓ hs
        simp only [Ref, hs, Bool.false_eq_true, if_false]
        rcases hk' with h3 | h3
        · exact ⟨fun _ => s.1 (by linarith), fun _ => by linarith⟩
        · exact ⟨fun _ => by linarith, fun h4 => by linarith [s.2 h4]⟩
      · have s := buy i ℓ hs
        simp only [Ref, hs, if_true]
        rcases hk' with h3 | h3
        · exact ⟨fun _ => by linarith, fun h4 => by linarith [s.2 h4]⟩
        · exact ⟨fun _ => s.1 (by linarith), fun _ => by linarith⟩)
    linarith

/-- At the clearing price, demand and supply differ by few units. -/
lemma balance (t : Agent nB nS → I) : |E.Dem t (E.clearing t) - E.Sup t (E.clearing t)| ≤ WW m β μ M L δ t := by
  set c := E.clearing t with hc
  have a1 := clearing_hi (E := E) t (show E.clearing t < c + δ by linarith)
  have a2 := clearing_lo (E := E) t (show c - δ < E.clearing t by linarith)
  have g1 := gap (E := E) t (show c ≤ c + δ by linarith)
  have g2 := gap (E := E) t (show c - δ ≤ c by linarith)
  have w1 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Ioc c (c + δ))) c δ hδ.le (by linarith) fun _ _ h => ⟨h.1.le, h.2⟩
  have w2 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Ioc (c - δ) c)) (c - δ) δ hδ.le (by linarith) fun _ _ h => ⟨h.1.le, by linarith [h.2]⟩
  rw [abs_le]; constructor <;> linarith

variable (hα : 0 ≤ α) {ρ : ℝ} (hn : ∀ s, 0 < #(As nB nS s)) (hρ : ∀ s k, (#(Ak nB nS K s k) : ℝ) ≤ ρ * #(As nB nS s))
  (hδρ : 2 * α * ρ ≤ δ)
include hα hn hρ hδρ

lemma mid (k : ℕ) (t : Agent nB nS → I) :
    Num univ (E.In t (E.JJ K δ k t)) ≤ m * (#(Ak nB nS K true k) + #(Ak nB nS K false k)) + 2 * WW m β μ M L δ t := by
  set t' := fill K 0 k t with ht'
  have hc' : E.price K k t = E.clearing t' := rfl
  set c := E.clearing t with hc
  set p := E.price K k t with hp
  have w0 : 0 ≤ WW m β μ M L δ t := (Num_nonneg univ _).trans
    (win_all hE hβ μ hM hμ L hδ t (fun _ _ => False) 0 0 le_rfl (by linarith) fun _ _ h => h.elim)
  have ch : ∀ i ℓ, grp K i ≠ k → |E.v i ℓ t' - E.v i ℓ t| ≤ δ := fun i ℓ hi =>
    (change_group hE hα hn hρ i ℓ t t' k (by simp [ht', fill, hi]) fun j hj => by simp [ht', fill, hj]).trans hδρ
  -- all but the agents of the group
  have sp : ∀ (s : Bool) (P Q : Agent nB nS → Fin m → Prop), (∀ i ∈ As nB nS s, grp K i ≠ k → ∀ ℓ, P i ℓ → Q i ℓ) →
      Num (As nB nS s) P ≤ Num (As nB nS s) Q + m * #(Ak nB nS K s k) := by
    intro s P Q h
    have h1 := Num_or (As nB nS s) P Q (fun i _ => grp K i = k) fun i hi ℓ hP => by
      by_cases hk : grp K i = k
      · exact Or.inr hk
      · exact Or.inl (h i hi hk ℓ hP)
    have h2 : Num (As nB nS s) (fun i (_ : Fin m) => grp K i = k) = Num (Ak nB nS K s k) (fun i (_ : Fin m) => grp K i = k) := by
      unfold Num As Ak
      rw [← filter_filter, sum_filter (fun i => grp K i = k)]
      refine sum_congr rfl fun i _ => ?_
      by_cases hk : grp K i = k <;> simp [hk]
    have h3 := Num_le (Ak nB nS K s k) (fun i (_ : Fin m) => grp K i = k)
    linarith
  have d1 : ∀ x, E.Dem t (x + δ) ≤ E.Dem t' x + m * #(Ak nB nS K true k) := fun x => sp true _ _ fun i hi hk ℓ h => by
    simp only [Ref, mem_As.1 hi, if_true] at h ⊢; linarith [(abs_le.1 (ch i ℓ hk)).1]
  have d2 : ∀ x, E.Dem t' (x + δ) ≤ E.Dem t x + m * #(Ak nB nS K true k) := fun x => sp true _ _ fun i hi hk ℓ h => by
    simp only [Ref, mem_As.1 hi, if_true] at h ⊢; linarith [(abs_le.1 (ch i ℓ hk)).2]
  have s1 : ∀ x, E.Sup t' x ≤ E.Sup t (x + δ) + m * #(Ak nB nS K false k) := fun x => sp false _ _ fun i hi hk ℓ h => by
    simp only [Ref, mem_As.1 hi, Bool.false_eq_true, if_false] at h ⊢; linarith [(abs_le.1 (ch i ℓ hk)).1]
  have s2 : ∀ x, E.Sup t x ≤ E.Sup t' (x + δ) + m * #(Ak nB nS K false k) := fun x => sp false _ _ fun i hi hk ℓ h => by
    simp only [Ref, mem_As.1 hi, Bool.false_eq_true, if_false] at h ⊢; linarith [(abs_le.1 (ch i ℓ hk)).2]
  have fin : ∀ a b : ℝ, a - 2 * δ ≤ b - 2 * δ → (∀ x ∈ E.JJ K δ k t, x ∈ Set.Icc (a - 2 * δ) (b + 2 * δ)) →
      (a + 2 * δ < b - 2 * δ → Num univ (E.In t (Set.Ioc (a + 2 * δ) (b - 2 * δ))) ≤ m * (#(Ak nB nS K true k) + #(Ak nB nS K false k))) →
      Num univ (E.In t (E.JJ K δ k t)) ≤ m * (#(Ak nB nS K true k) + #(Ak nB nS K false k)) + 2 * WW m β μ M L δ t := by
    intro a b hab hJ hG
    have m0 : (0:ℝ) ≤ m * (#(Ak nB nS K true k) + #(Ak nB nS K false k)) := by positivity
    rcases lt_or_ge (a + 2 * δ) (b - 2 * δ) with h | h
    · have w1 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Icc (a - 2 * δ) (a - 2 * δ + 4 * δ))) _ (4 * δ) (by linarith) (by linarith) fun _ _ h => h
      have w2 := win_all hE hβ μ hM hμ L hδ t (E.In t (Set.Icc (b - 2 * δ) (b - 2 * δ + 4 * δ))) _ (4 * δ) (by linarith) (by linarith) fun _ _ h => h
      have q1 := Num_or univ (E.In t (E.JJ K δ k t)) (fun i ℓ => E.In t (Set.Icc (a - 2 * δ) (a - 2 * δ + 4 * δ)) i ℓ ∨
        E.In t (Set.Icc (b - 2 * δ) (b - 2 * δ + 4 * δ)) i ℓ) (E.In t (Set.Ioc (a + 2 * δ) (b - 2 * δ))) (by
          intro i _ ℓ hi
          have := hJ _ hi
          simp only [In, Set.mem_Icc, Set.mem_Ioc] at this ⊢
          rcases le_or_gt (E.v i ℓ t) (a + 2 * δ) with h3 | h3
          · exact Or.inl (Or.inl ⟨this.1, by linarith⟩)
          · rcases le_or_gt (E.v i ℓ t) (b - 2 * δ) with h4 | h4
            · exact Or.inr ⟨h3, h4⟩
            · exact Or.inl (Or.inr ⟨h4.le, by linarith [this.2]⟩))
      have q2 := Num_or univ (fun i ℓ => E.In t (Set.Icc (a - 2 * δ) (a - 2 * δ + 4 * δ)) i ℓ ∨
        E.In t (Set.Icc (b - 2 * δ) (b - 2 * δ + 4 * δ)) i ℓ) _ _ fun _ _ _ h => h
      have := hG h
      linarith
    · have := win_all hE hβ μ hM hμ L hδ t (E.In t (E.JJ K δ k t)) (a - 2 * δ) (b - a + 4 * δ) (by linarith) (by linarith) fun i ℓ hi => by
        have := hJ _ hi
        exact ⟨this.1, by linarith [this.2]⟩
      linarith
  rcases le_total c p with h | h
  · refine fin c p (by linarith) (fun x hx => by
      unfold JJ at hx; rw [← hc, ← hp, min_eq_left h, max_eq_right h] at hx; exact hx) fun hg => ?_
    have a := clearing_hi (E := E) t (show E.clearing t < c + 2 * δ by linarith)
    have b := clearing_lo (E := E) t' (show p - 2 * δ + δ < E.clearing t' by linarith)
    rw [gap t hg.le]
    linarith [d2 (p - 2 * δ), s2 (p - 2 * δ)]
  · refine fin p c (by linarith) (fun x hx => by
      unfold JJ at hx; rw [← hc, ← hp, min_eq_right h, max_eq_left h] at hx; exact hx) fun hg => ?_
    have a := clearing_lo (E := E) t (show c - 2 * δ < E.clearing t by linarith)
    have b := clearing_hi (E := E) t' (show E.clearing t' < p + δ by linarith)
    rw [gap t hg.le]
    have e : p + δ + δ = p + 2 * δ := by ring
    have x1 := d1 (p + δ); have x2 := s1 (p + δ); rw [e] at x1 x2
    linarith

omit hβ hM hμ in
lemma wants_ref (t : Agent nB nS → I) (i : Agent nB nS) (ℓ : Fin m)
    (h : ¬ (E.wants K i ℓ t ↔ E.Ref t (E.clearing t) i ℓ)) : E.In t (E.JJ K δ (grp K i) t) i ℓ := by
  have hs : |E.v i ℓ (seen K i t) - E.v i ℓ t| ≤ δ :=
    (change_group hE hα hn hρ i ℓ t (seen K i t) (grp K i) (by simp [seen]) fun j hj => by
      unfold seen
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; simp [fill, hj]).trans hδρ
  have hs := abs_le.1 hs
  unfold In JJ wants at *
  set c := E.clearing t
  set p := E.price K (grp K i) t
  have a1 := min_le_left c p; have a2 := min_le_right c p; have a3 := le_max_left c p; have a4 := le_max_right c p
  by_contra hk
  apply h
  have hk' : E.v i ℓ t < min c p - 2 * δ ∨ max c p + 2 * δ < E.v i ℓ t := by
    by_contra h3; push Not at h3; exact hk h3
  rcases i with i | i
  · simp only [sg, Sum.elim_inl, one_mul, Ref, Sum.isLeft_inl, if_true]
    rcases hk' with h3 | h3
    · exact ⟨fun _ => by linarith [hs.2], fun _ => by linarith [hs.2]⟩
    · exact ⟨fun _ => by linarith, fun _ => by linarith [hs.1]⟩
  · simp only [sg, Sum.elim_inr, neg_mul, one_mul, neg_le_neg_iff, Ref, Sum.isLeft_inr, Bool.false_eq_true, if_false]
    rcases hk' with h3 | h3
    · exact ⟨fun _ => by linarith, fun _ => by linarith [hs.2]⟩
    · exact ⟨fun _ => by linarith [hs.1], fun _ => by linarith [hs.1]⟩

end Bounds
end Market
end DoubleAuction

namespace DoubleAuction
namespace Market
variable {nB nS m : ℕ} {E : Market nB nS m} {α β : ℝ} {K : ℕ}

/-! ### All losses together -/

lemma worth_diff (i : Agent nB nS) (t : Agent nB nS → I) (a b : ℕ) :
    |E.worth i a t - E.worth i b t| ≤ ∑ ℓ : Fin m, if ¬ (ℓ.val < a ↔ ℓ.val < b) then (1:ℝ) else 0 := by
  unfold worth
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ℓ _ => ?_)
  have h0 := E.nonneg i ℓ t; have h1 := E.le_one i ℓ t
  by_cases h2 : ℓ.val < a <;> by_cases h3 : ℓ.val < b <;> simp [h2, h3, abs_of_nonneg h0, h1]

/-- Sum over all agents of the change in the payoff before money, against the competitive allocation `q`. -/
noncomputable def loss (E : Market nB nS m) (M : Mechanism nB nS) (q : Agent nB nS → (Agent nB nS → I) → ℕ)
    (t : Agent nB nS → I) : ℝ := ∑ i, |E.worth i (M.trades i t) t - E.worth i (q i t) t|

/-- The bound for the loss at a profile of types. -/
noncomputable def bound (nB nS m K : ℕ) (β : ℝ) (μ : Bool → Measure I) (M : ℝ) (L : ℕ) (δ ρ e : ℝ) (t : Agent nB nS → I) : ℝ :=
  K * (ρ * (2 * (m * (ρ * (#(As nB nS true) + #(As nB nS false)))) + 5 * WW m β μ M L δ t) + 3 * m * (ρ * RR μ M L t)
    + e * (m * (#(As nB nS true) + #(As nB nS false)))) + 3 * m * ∑ k ∈ range K, Rk μ M L K k t + 2 * WW m β μ M L δ t

lemma abs_Num (A : Finset (Agent nB nS)) (P Q R : Agent nB nS → Fin m → Prop) (h : ∀ i ∈ A, ∀ ℓ, ¬ (P i ℓ ↔ Q i ℓ) → R i ℓ) :
    |Num A P - Num A Q| ≤ Num A R := by
  have a := Num_or A P Q R fun i hi ℓ hP => by
    by_cases hQ : Q i ℓ
    · exact Or.inl hQ
    · exact Or.inr (h i hi ℓ fun hh => hQ (hh.1 hP))
  have b := Num_or A Q P R fun i hi ℓ hP => by
    by_cases hQ : P i ℓ
    · exact Or.inl hQ
    · exact Or.inr (h i hi ℓ fun hh => hQ (hh.2 hP))
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem loss_le (hE : E.Regular α β) (hβ : 0 < β) (μ : Bool → Measure I) [∀ s, IsProbabilityMeasure (μ s)] {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ s, ∀ a b : I, a ≤ b → (μ s).real (Set.Icc a b) ≤ M * (b - a)) (L : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hα : 0 ≤ α) {ρ e : ℝ} (hn : ∀ s, 0 < #(As nB nS s)) (hρ : ∀ s k, (#(Ak nB nS K s k) : ℝ) ≤ ρ * #(As nB nS s))
    (hδρ : 2 * α * ρ ≤ δ) (hK : 0 < K) (hρ0 : 0 ≤ ρ)
    (he : ∀ k < K, |(#(Ak nB nS K true k) : ℝ) / #(As nB nS true) - #(Ak nB nS K false k) / #(As nB nS false)| ≤ e)
    {q : Agent nB nS → (Agent nB nS → I) → ℕ} (hq : E.Competitive q) (t : Agent nB nS → I) :
    E.loss (E.mech K) q t ≤ bound nB nS m K β μ M L δ ρ e t := by
  classical
  set c := E.clearing t with hc
  set W := WW m β μ M L δ t with hW
  set n : ℝ := #(As nB nS true) + #(As nB nS false) with hnn
  have hn' : ∀ s, (0:ℝ) < #(As nB nS s) := fun s => by exact_mod_cast hn s
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have h1 : E.loss (E.mech K) q t ≤ Num univ (fun i (ℓ : Fin m) => ¬ (ℓ.val < (E.mech K).trades i t ↔ ℓ.val < q i t)) := by
    unfold loss Num
    refine sum_le_sum fun i _ => (worth_diff i t _ _).trans (le_of_eq (sum_congr rfl fun ℓ _ => by congr))
  have h2 := Num_or univ (fun i (ℓ : Fin m) => ¬ (ℓ.val < (E.mech K).trades i t ↔ ℓ.val < q i t))
    (fun i ℓ => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t) ∨ ¬ (E.wants K i ℓ t ↔ E.Ref t c i ℓ))
    (fun i ℓ => ¬ (E.Ref t c i ℓ ↔ ℓ.val < q i t)) (fun i _ ℓ h => by tauto)
  have h3 := Num_or univ (fun i (ℓ : Fin m) => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t) ∨ ¬ (E.wants K i ℓ t ↔ E.Ref t c i ℓ))
    _ _ (fun _ _ _ h => h)
  have h4 := ref_comp hE hβ μ hM hμ L hδ hq t
  have bal := balance hE hβ μ hM hμ L hδ t
  -- one group
  have gr : ∀ k ∈ range K,
      (Num (Ak nB nS K true k) (fun i (ℓ : Fin m) => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t)) +
       Num (Ak nB nS K false k) (fun i (ℓ : Fin m) => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t))) +
      (Num (Ak nB nS K true k) (fun i (ℓ : Fin m) => ¬ (E.wants K i ℓ t ↔ E.Ref t c i ℓ)) +
       Num (Ak nB nS K false k) (fun i (ℓ : Fin m) => ¬ (E.wants K i ℓ t ↔ E.Ref t c i ℓ))) ≤
      (ρ * (2 * (m * (ρ * n)) + 5 * W) + 3 * m * (ρ * RR μ M L t) + e * (m * n)) + 3 * m * Rk μ M L K k t := by
    intro k hk
    have hk := mem_range.1 hk
    set J := E.JJ K δ k t with hJ
    have wr : ∀ s, ∀ i ∈ Ak nB nS K s k, ∀ ℓ : Fin m, ¬ (E.wants K i ℓ t ↔ E.Ref t c i ℓ) → E.In t J i ℓ := by
      intro s i hi ℓ h
      have := wants_ref hE (δ := δ) hδ hα hn hρ hδρ t i ℓ h
      rwa [(mem_Ak.1 hi).2] at this
    have g1 : ∀ s, Num (Ak nB nS K s k) (fun i (ℓ : Fin m) => ¬ (E.wants K i ℓ t ↔ E.Ref t c i ℓ)) ≤ Num (Ak nB nS K s k) (E.In t J) :=
      fun s => Num_mono subset_rfl _ _ (wr s)
    have g2 : ∀ s, |Num (Ak nB nS K s k) (fun i ℓ => E.wants K i ℓ t) - Num (Ak nB nS K s k) (E.Ref t c)| ≤ Num (Ak nB nS K s k) (E.In t J) :=
      fun s => abs_Num _ _ _ _ (wr s)
    have rr : ∀ s, (#(Ak nB nS K s k) : ℝ) / #(As nB nS s) ≤ ρ := fun s => (div_le_iff₀ (hn' s)).2 (hρ s k)
    have r0 : ∀ s, 0 ≤ (#(Ak nB nS K s k) : ℝ) / #(As nB nS s) := fun s => by positivity
    have R0 : ∀ s, 0 ≤ Rdev (μ s) M (As nB nS s) L t := fun s => Rdev_nonneg _ hM _ _ _
    have g3 : ∀ s, Num (Ak nB nS K s k) (E.In t J) ≤ ρ * Num (As nB nS s) (E.In t J) +
        m * (ρ * Rdev (μ s) M (As nB nS s) L t + Rdev (μ s) M (Ak nB nS K s k) L t) := by
      intro s
      have a := (abs_le.1 (share (K := K) hE hβ μ hM hμ L s k t J Set.ordConnected_Icc (hn s))).2
      have b := mul_le_mul_of_nonneg_right (rr s) (Num_nonneg (As nB nS s) (E.In t J))
      have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (rr s) (R0 s)) m0
      linarith
    have cg : ∀ (A : Finset (Agent nB nS)) (s : Bool) (J' : Set ℝ), (∀ i ∈ A, i.isLeft = s) →
        (∀ i ℓ, i.isLeft = s → (E.Ref t c i ℓ ↔ E.In t J' i ℓ)) → Num A (E.Ref t c) = Num A (E.In t J') := by
      intro A s J' hA h
      exact le_antisymm (Num_mono subset_rfl _ _ fun i hi ℓ => (h i ℓ (hA i hi)).1) (Num_mono subset_rfl _ _ fun i hi ℓ => (h i ℓ (hA i hi)).2)
    have g4 : ∀ s, |Num (Ak nB nS K s k) (E.Ref t c) - #(Ak nB nS K s k) / #(As nB nS s) * Num (As nB nS s) (E.Ref t c)| ≤
        m * (ρ * Rdev (μ s) M (As nB nS s) L t + Rdev (μ s) M (Ak nB nS K s k) L t) := by
      intro s
      have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (rr s) (R0 s)) m0
      cases s
      · have h : ∀ i (ℓ : Fin m), i.isLeft = false → (E.Ref t c i ℓ ↔ E.In t (Set.Iic c) i ℓ) := fun i ℓ hi => by simp [Ref, In, hi]
        rw [cg _ false _ (fun i hi => (mem_Ak.1 hi).1) h, cg _ false _ (fun i hi => mem_As.1 hi) h]
        have := share (K := K) hE hβ μ hM hμ L false k t (Set.Iic c) Set.ordConnected_Iic (hn false)
        linarith
      · have h : ∀ i (ℓ : Fin m), i.isLeft = true → (E.Ref t c i ℓ ↔ E.In t (Set.Ioi c) i ℓ) := fun i ℓ hi => by simp [Ref, In, hi]
        rw [cg _ true _ (fun i hi => (mem_Ak.1 hi).1) h, cg _ true _ (fun i hi => mem_As.1 hi) h]
        have := share (K := K) hE hβ μ hM hμ L true k t (Set.Ioi c) Set.ordConnected_Ioi (hn true)
        linarith
    have g5 := mid hE hβ μ hM hμ L hδ hα hn hρ hδρ k t
    rw [Num_sides] at g5
    have ak : (#(Ak nB nS K true k) : ℝ) + #(Ak nB nS K false k) ≤ ρ * n := by
      have := hρ true k; have := hρ false k; rw [hnn]; linarith
    have g6 : Num (As nB nS true) (E.In t J) + Num (As nB nS false) (E.In t J) ≤ m * (ρ * n) + 2 * W :=
      g5.trans (by have := mul_le_mul_of_nonneg_left ak m0; linarith)
    have g7 := mul_le_mul_of_nonneg_left g6 hρ0
    have lo := left_over (E := E) (K := K) k t
    set rB : ℝ := #(Ak nB nS K true k) / #(As nB nS true)
    set rS : ℝ := #(Ak nB nS K false k) / #(As nB nS false)
    have g8 : |rB * E.Dem t c - rS * E.Sup t c| ≤ ρ * W + e * (m * n) := by
      have y0 : 0 ≤ E.Sup t c := Num_nonneg _ _
      have y1 : E.Sup t c ≤ m * n := (Num_le _ _).trans (mul_le_mul_of_nonneg_left (by rw [hnn]; linarith [hn' true]) m0)
      have eq : rB * E.Dem t c - rS * E.Sup t c = rB * (E.Dem t c - E.Sup t c) + (rB - rS) * E.Sup t c := by ring
      rw [eq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (r0 true)]
        exact mul_le_mul (rr true) bal (abs_nonneg _) hρ0
      · rw [abs_mul, abs_of_nonneg y0]
        exact mul_le_mul (he k hk) y1 y0 ((abs_nonneg _).trans (he k hk))
    have t1 := abs_le.1 (g2 true); have t2 := abs_le.1 (g2 false)
    have t3 := abs_le.1 (g4 true); have t4 := abs_le.1 (g4 false)
    have t5 := abs_le.1 g8
    have t6 := g3 true; have t7 := g3 false
    have t8 := g1 true; have t9 := g1 false
    have key : |Num (Ak nB nS K true k) (fun i ℓ => E.wants K i ℓ t) - Num (Ak nB nS K false k) (fun i ℓ => E.wants K i ℓ t)| ≤
        Num (Ak nB nS K true k) (E.In t J) + Num (Ak nB nS K false k) (E.In t J) + (ρ * W + e * (m * n)) +
        m * (ρ * RR μ M L t + Rk μ M L K k t) := by
      unfold RR Rk
      unfold Dem Sup at t5
      rw [abs_le]; constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]
    rw [lo]
    have t10 : Num (Ak nB nS K true k) (E.In t J) + Num (Ak nB nS K false k) (E.In t J) ≤
        ρ * (m * (ρ * n) + 2 * W) + m * (ρ * RR μ M L t + Rk μ M L K k t) := by unfold RR Rk; linarith
    linarith
  have tot := sum_le_sum gr
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← Num_groups hK] at tot
  rw [Num_sides (fun i (ℓ : Fin m) => ¬ (ℓ.val < (E.mech K).trades i t ↔ E.wants K i ℓ t)),
    Num_sides (fun i (ℓ : Fin m) => ¬ (E.wants K i ℓ t ↔ E.Ref t c i ℓ))] at h3
  unfold bound
  rw [← hW, ← hnn]
  linarith

/-! ### Sizes of the groups -/

lemma mod_card (n K k : ℕ) (hk : k < K) : n / K ≤ #{b : Fin n | b.val % K = k} ∧ #{b : Fin n | b.val % K = k} ≤ n / K + 1 := by
  have hK : 0 < K := by omega
  have e : #{b : Fin n | b.val % K = k} = #{b ∈ range n | b % K = k} := by
    rw [← card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨a, h, rfl⟩; exact ⟨a.2, h⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  rw [e]
  constructor
  · have := card_le_card_of_injOn (s := range (n / K)) (t := {b ∈ range n | b % K = k}) (fun j => K * j + k) (by
      intro j hj
      have hj := mem_range.1 (mem_coe.1 hj)
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]⟩
      have h1 : K * (j + 1) ≤ K * (n / K) := Nat.mul_le_mul_left K hj
      have h2 := Nat.mul_div_le n K
      rw [Nat.mul_add] at h1; omega) (by
      intro a _ b _ h
      have : K * a = K * b := by simpa using h
      exact Nat.eq_of_mul_eq_mul_left hK this)
    simpa using this
  · have := card_le_card_of_injOn (s := {b ∈ range n | b % K = k}) (t := range (n / K + 1)) (fun b => b / K) (by
      intro b hb
      have hb := mem_filter.1 (mem_coe.1 hb)
      have := Nat.div_le_div_right (c := K) (mem_range.1 hb.1).le
      simp only [coe_range, Set.mem_Iio]; omega) (by
      intro a ha b hb h
      have ha := (mem_filter.1 (mem_coe.1 ha)).2
      have hb := (mem_filter.1 (mem_coe.1 hb)).2
      have h : a / K = b / K := h
      rw [← Nat.div_add_mod a K, ← Nat.div_add_mod b K, h, ha, hb])
    simpa using this

lemma card_Ak (s : Bool) (k : ℕ) : #(Ak nB nS K s k) = #{b : Fin (if s then nB else nS) | b.val % K = k} := by
  classical
  cases s
  · have : Ak nB nS K false k = ({b : Fin nS | b.val % K = k} : Finset (Fin nS)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext i; rw [mem_Ak]; rcases i with i | i <;> simp [grp, idx]
    rw [this, card_map]; rfl
  · have : Ak nB nS K true k = ({b : Fin nB | b.val % K = k} : Finset (Fin nB)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext i; rw [mem_Ak]; rcases i with i | i <;> simp [grp, idx]
    rw [this, card_map]; rfl

lemma group_size (s : Bool) (k : ℕ) (hk : k < K) :
    (#(As nB nS s) : ℝ) / K - 1 ≤ #(Ak nB nS K s k) ∧ (#(Ak nB nS K s k) : ℝ) ≤ #(As nB nS s) / K + 1 := by
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  obtain ⟨h1, h2⟩ := mod_card (if s then nB else nS) K k hk
  rw [← card_Ak, ← card_As] at h1 h2
  set a := #(As nB nS s)
  have h3 : ((a / K : ℕ) : ℝ) ≤ a / K := Nat.cast_div_le
  have h4 : (a:ℝ) / K < (a / K : ℕ) + 1 := by
    rw [div_lt_iff₀ hK]
    have := Nat.lt_div_mul_add (a := a) (show 0 < K by omega)
    have h5 : a < (a / K + 1) * K := by rw [Nat.add_mul, one_mul]; exact this
    exact_mod_cast h5
  have h1' : ((a / K : ℕ) : ℝ) ≤ #(Ak nB nS K s k) := by exact_mod_cast h1
  have h2' : (#(Ak nB nS K s k) : ℝ) ≤ (a / K : ℕ) + 1 := by exact_mod_cast h2
  constructor <;> linarith

lemma group_empty (s : Bool) (k : ℕ) (hK : 0 < K) (hk : ¬ k < K) : #(Ak nB nS K s k) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro i hi
  exact hk ((mem_Ak.1 hi).2 ▸ Nat.mod_lt _ hK)

lemma group_facts (hK : 0 < K) (hKn : ∀ s, K ≤ #(As nB nS s)) :
    (∀ s k, (#(Ak nB nS K s k) : ℝ) ≤ 2 / K * #(As nB nS s)) ∧
    ∀ k < K, |(#(Ak nB nS K true k) : ℝ) / #(As nB nS true) - #(Ak nB nS K false k) / #(As nB nS false)| ≤
      1 / #(As nB nS true) + 1 / #(As nB nS false) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hKn' : ∀ s, (K:ℝ) ≤ #(As nB nS s) := fun s => by exact_mod_cast hKn s
  constructor
  · intro s k
    by_cases hk : k < K
    · have := (group_size (nB := nB) (nS := nS) s k hk).2
      have h1 : (1:ℝ) ≤ #(As nB nS s) / K := (one_le_div hK').2 (hKn' s)
      have e : 2 / K * (#(As nB nS s) : ℝ) = 2 * (#(As nB nS s) / K) := by ring
      rw [e]; linarith
    · rw [group_empty s k hK hk]; simp; positivity
  · intro k hk
    have side : ∀ s, |(#(Ak nB nS K s k) : ℝ) / #(As nB nS s) - 1 / K| ≤ 1 / #(As nB nS s) := by
      intro s
      have hs : (0:ℝ) < #(As nB nS s) := hK'.trans_le (hKn' s)
      obtain ⟨h1, h2⟩ := group_size (nB := nB) (nS := nS) s k hk
      have e : (#(Ak nB nS K s k) : ℝ) / #(As nB nS s) - 1 / K = (#(Ak nB nS K s k) - #(As nB nS s) / K) / #(As nB nS s) := by field_simp
      rw [e, abs_div, abs_of_pos hs]
      refine div_le_div_of_nonneg_right ?_ hs.le
      rw [abs_le]; constructor <;> linarith
    have a := abs_le.1 (side true); have b := abs_le.1 (side false)
    rw [abs_le]; constructor <;> linarith

end Market
end DoubleAuction

namespace DoubleAuction
namespace Market
variable {nB nS m : ℕ} {E : Market nB nS m} {α β : ℝ} {K : ℕ}

/-! ### Means of the deviations -/

section Means
variable (μ : Bool → Measure I) [∀ s, IsProbabilityMeasure (μ s)] {M : ℝ} (hM : 0 ≤ M) (L : ℕ)

/-- The law of a profile: independent types, one law for each side. -/
noncomputable def law (nB nS : ℕ) (μ : Bool → Measure I) : Measure (Agent nB nS → I) := Measure.pi fun i => μ i.isLeft

include hM in
lemma side_mean (s : Bool) (A : Finset (Agent nB nS)) (hA : ∀ i ∈ A, i.isLeft = s) {T : ℝ} (hT : (#A : ℝ) ≤ T) :
    ∫ t, Rdev (μ s) M A L t ∂(law nB nS μ) ≤ 2 * (L+1) * √T + 2 * M * T / 2^L := by
  refine (Rdev_mean (fun i : Agent nB nS => μ i.isLeft) (μ s) M A (fun i hi => by rw [hA i hi]) L).trans ?_
  have h1 := Real.sqrt_le_sqrt hT
  have h2 : (0:ℝ) ≤ 2 * (L+1) := by positivity
  have h3 : 2 * M * (#A : ℝ) / 2^L ≤ 2 * M * T / 2^L := by gcongr
  have := mul_le_mul_of_nonneg_left h1 h2
  linarith

lemma RR_int : Integrable (RR (nB := nB) (nS := nS) μ M L) (law nB nS μ) :=
  (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ true) M _ L).add (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ false) M _ L)

lemma Rk_int (K k : ℕ) : Integrable (Rk (nB := nB) (nS := nS) μ M L K k) (law nB nS μ) :=
  (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ true) M _ L).add (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ false) M _ L)

include hM in
lemma RR_mean {T : ℝ} (hT : ∀ s, (#(As nB nS s) : ℝ) ≤ T) :
    ∫ t, RR (nB := nB) (nS := nS) μ M L t ∂(law nB nS μ) ≤ 4 * (L+1) * √T + 4 * M * T / 2^L := by
  unfold RR
  have a := side_mean μ hM L true (As nB nS true) (fun i hi => mem_As.1 hi) (hT true)
  have b := side_mean μ hM L false (As nB nS false) (fun i hi => mem_As.1 hi) (hT false)
  have e : 4 * M * T / 2^L = 2 * M * T / 2^L + 2 * M * T / 2^L := by ring
  refine (integral_add (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ true) M _ L)
    (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ false) M _ L)).trans_le ?_
  unfold law at a b
  rw [e]; linarith

include hM in
lemma Rk_mean (K k : ℕ) {T : ℝ} (hT : ∀ s, (#(Ak nB nS K s k) : ℝ) ≤ T) :
    ∫ t, Rk (nB := nB) (nS := nS) μ M L K k t ∂(law nB nS μ) ≤ 4 * (L+1) * √T + 4 * M * T / 2^L := by
  unfold Rk
  have a := side_mean μ hM L true (Ak nB nS K true k) (fun i hi => (mem_Ak.1 hi).1) (hT true)
  have b := side_mean μ hM L false (Ak nB nS K false k) (fun i hi => (mem_Ak.1 hi).1) (hT false)
  have e : 4 * M * T / 2^L = 2 * M * T / 2^L + 2 * M * T / 2^L := by ring
  refine (integral_add (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ true) M _ L)
    (Rdev_int (fun i : Agent nB nS => μ i.isLeft) (μ false) M _ L)).trans_le ?_
  unfold law at a b
  rw [e]; linarith

omit [∀ s, IsProbabilityMeasure (μ s)] in
lemma bound_eq (hK : 0 < K) (δ e : ℝ) (t : Agent nB nS → I) :
    bound nB nS m K β μ M L δ (2 / K) e t =
      (m * (#(As nB nS true) + #(As nB nS false))) * (8 / K + 12 * (M * (8 * δ) / β) + K * e) + 18 * m * RR μ M L t
        + 3 * m * ∑ k ∈ range K, Rk μ M L K k t := by
  have h : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : (K:ℝ) * (2 / K) = 2 := by field_simp
  unfold bound WW
  generalize M * (8 * δ) / β = w
  generalize ∑ k ∈ range K, Rk μ M L K k t = R
  generalize RR μ M L t = r
  generalize (#(As nB nS true) + #(As nB nS false) : ℝ) = n
  have h2 : (8:ℝ) / K = 4 * (2 / K) := by ring
  rw [h2]
  generalize (2:ℝ) / K = p at *
  linear_combination (2 * m * p * n + 5 * m * (n * w + r) + 3 * m * r) * h1

lemma bound_int (hK : 0 < K) (δ e : ℝ) : Integrable (bound nB nS m K β μ M L δ (2 / K) e) (law nB nS μ) := by
  rw [show bound nB nS m K β μ M L δ (2 / K) e = _ from funext fun t => bound_eq μ L hK δ e t]
  haveI : IsProbabilityMeasure (law nB nS μ) := by unfold law; infer_instance
  exact ((integrable_const _).add ((RR_int μ L).const_mul _)).add ((integrable_finsetSum _ fun k _ => Rk_int μ L K k).const_mul _)

include hM in
lemma bound_mean (hK : 0 < K) (δ e : ℝ) {T : ℝ} (hT : ∀ s, (#(As nB nS s) : ℝ) ≤ T)
    (hT' : ∀ s k, (#(Ak nB nS K s k) : ℝ) ≤ 2 / K * #(As nB nS s)) :
    ∫ t, bound nB nS m K β μ M L δ (2 / K) e t ∂(law nB nS μ) ≤
      (m * (#(As nB nS true) + #(As nB nS false))) * (8 / K + 12 * (M * (8 * δ) / β) + K * e)
        + 18 * m * (4 * (L+1) * √T + 4 * M * T / 2^L)
        + 3 * m * (K * (4 * (L+1) * √(2 / K * T) + 4 * M * (2 / K * T) / 2^L)) := by
  haveI : IsProbabilityMeasure (law nB nS μ) := by unfold law; infer_instance
  simp_rw [bound_eq μ L hK δ e]
  have i1 := (RR_int (nB := nB) (nS := nS) μ (M := M) L).const_mul (18 * (m:ℝ))
  have i2 := (integrable_finsetSum (range K) fun k _ => Rk_int (nB := nB) (nS := nS) μ (M := M) L K k)
  have e1 := integral_add (f := fun t => (m * (#(As nB nS true) + #(As nB nS false))) * (8 / K + 12 * (M * (8 * δ) / β) + K * e)
      + 18 * m * RR μ M L t) (g := fun t => 3 * m * ∑ k ∈ range K, Rk μ M L K k t) ((integrable_const _).add i1) (i2.const_mul _)
  have e2 := integral_add (f := fun _ => (m * (#(As nB nS true) + #(As nB nS false))) * (8 / K + 12 * (M * (8 * δ) / β) + K * e))
      (g := fun t => 18 * m * RR μ M L t) (integrable_const _) i1
  beta_reduce at e1 e2
  have e3 : ∫ t : Agent nB nS → I, (m * (#(As nB nS true) + #(As nB nS false) : ℝ)) * (8 / K + 12 * (M * (8 * δ) / β) + K * e) ∂(law nB nS μ)
      = (m * (#(As nB nS true) + #(As nB nS false))) * (8 / K + 12 * (M * (8 * δ) / β) + K * e) := by
    rw [integral_const, probReal_univ, one_smul]
  have e4 : ∫ t, 18 * m * RR (nB := nB) (nS := nS) μ M L t ∂(law nB nS μ) = 18 * m * ∫ t, RR (nB := nB) (nS := nS) μ M L t ∂(law nB nS μ) :=
    integral_const_mul _ _
  have e5 : ∫ t, 3 * m * ∑ k ∈ range K, Rk (nB := nB) (nS := nS) μ M L K k t ∂(law nB nS μ)
      = 3 * m * ∑ k ∈ range K, ∫ t, Rk (nB := nB) (nS := nS) μ M L K k t ∂(law nB nS μ) := by
    rw [integral_const_mul]; congr 1
    exact integral_finsetSum _ fun k _ => Rk_int μ L K k
  rw [e1, e2, e3, e4, e5]
  have K0 : (0:ℝ) ≤ 2 / K := by positivity
  have a := RR_mean (nB := nB) (nS := nS) μ hM L hT
  have b : ∑ k ∈ range K, ∫ t, Rk (nB := nB) (nS := nS) μ M L K k t ∂(law nB nS μ) ≤
      K * (4 * (L+1) * √(2 / K * T) + 4 * M * (2 / K * T) / 2^L) := by
    refine (sum_le_sum fun k _ => Rk_mean μ hM L K k fun s => (hT' s k).trans (mul_le_mul_of_nonneg_left (hT s) K0)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have m1 : (0:ℝ) ≤ 18 * m := by positivity
  have m2 : (0:ℝ) ≤ 3 * m := by positivity
  have := mul_le_mul_of_nonneg_left a m1
  have := mul_le_mul_of_nonneg_left b m2
  linarith

end Means

/-! ### The rate -/

/-- The constant of the theorem. -/
noncomputable def Cst (m : ℕ) (α β M g G : ℝ) : ℝ :=
  m * (8 + 96 * M * (4 * α + 1) / β + 4 / g) + (18 * m * (16 * √G + 4 * M * G) + 3 * m * (32 * √G + 8 * M * G)) / (2 * g)

/-- Arithmetic of the rate, with `x = N^(1/3)`, `l = log N`. -/
lemma arith {m : ℕ} {α β M g G x l k L2 lam n δ e : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hM : 0 ≤ M) (hg : 0 < g) (hG : 0 < G)
    (hx : 1 ≤ x) (hl : 1 ≤ l) (hk : x ≤ k) (hk2 : k ≤ 2 * x) (hL : x^3 ≤ L2) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 4 * l)
    (hn : 2 * (g * x^3) ≤ n) (hδ : δ = (4 * α + 1) / k) (he0 : 0 ≤ e) (he : e ≤ 2 / (g * x^3)) :
    ((m * n) * (8 / k + 12 * (M * (8 * δ) / β) + k * e) + 18 * m * (4 * lam * √(G * x^3) + 4 * M * (G * x^3) / L2)
        + 3 * m * (k * (4 * lam * √(2 / k * (G * x^3)) + 4 * M * (2 / k * (G * x^3)) / L2))) / n ≤ Cst m α β M g G * (x⁻¹ * l) := by
  have x0 : 0 < x := by linarith
  have k0 : 0 < k := by linarith
  have x3 : 0 < x^3 := by positivity
  have L0 : 0 < L2 := by linarith
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have s0 := Real.sqrt_nonneg G
  have q1 : G * x^3 / L2 ≤ G := by
    rw [div_le_iff₀ L0]; exact mul_le_mul_of_nonneg_left hL hG.le
  have x2l : 1 ≤ l * x^2 := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hx)
  have r1 : √(G * x^3) ≤ √G * x^2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hG.le, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hG.le
  have r2 : k * √(2 / k * (G * x^3)) ≤ 2 * √G * x^2 := by
    have h : k * √(2 / k * (G * x^3)) = √(k * 2 * (G * x^3)) := by
      have h1 : k * 2 * (G * x^3) = k^2 * (2 / k * (G * x^3)) := by field_simp
      rw [h1, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq k0.le]
    rw [h]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hG.le]
    have h2 : k * 2 * (G * x^3) ≤ (2 * x) * 2 * (G * x^3) := by gcongr
    calc _ ≤ _ := h2
      _ = _ := by ring
  have p1 : 4 * lam * √(G * x^3) + 4 * M * (G * x^3) / L2 ≤ (16 * √G + 4 * M * G) * (l * x^2) := by
    have a : 4 * lam * √(G * x^3) ≤ 4 * (4 * l) * (√G * x^2) := by gcongr
    have b : 4 * M * (G * x^3) / L2 ≤ 4 * M * G * (l * x^2) := by
      have h : 4 * M * (G * x^3) / L2 = 4 * M * (G * x^3 / L2) := by ring
      rw [h]
      have c : 4 * M * (G * x^3 / L2) ≤ 4 * M * G := by gcongr
      have d : 4 * M * G * 1 ≤ 4 * M * G * (l * x^2) := by gcongr
      linarith
    calc _ ≤ _ := add_le_add a b
      _ = _ := by ring
  have p2 : k * (4 * lam * √(2 / k * (G * x^3)) + 4 * M * (2 / k * (G * x^3)) / L2) ≤ (32 * √G + 8 * M * G) * (l * x^2) := by
    have a : 4 * lam * (k * √(2 / k * (G * x^3))) ≤ 4 * (4 * l) * (2 * √G * x^2) := by gcongr
    have b : 8 * M * (G * x^3 / L2) ≤ 8 * M * G * (l * x^2) := by
      have c : 8 * M * (G * x^3 / L2) ≤ 8 * M * G := by gcongr
      have d : 8 * M * G * 1 ≤ 8 * M * G * (l * x^2) := by gcongr
      linarith
    have h : k * (4 * M * (2 / k * (G * x^3)) / L2) = 8 * M * (G * x^3 / L2) := by field_simp; ring
    calc _ = 4 * lam * (k * √(2 / k * (G * x^3))) + k * (4 * M * (2 / k * (G * x^3)) / L2) := by ring
      _ ≤ _ := add_le_add a (h.trans_le b)
      _ = _ := by ring
  have p3 : 8 / k + 12 * (M * (8 * δ) / β) + k * e ≤ (8 + 96 * M * (4 * α + 1) / β + 4 / g) * (x⁻¹ * l) := by
    have ki : k⁻¹ ≤ x⁻¹ := inv_anti₀ x0 hk
    have a : 8 / k ≤ 8 * x⁻¹ := by rw [div_eq_mul_inv]; gcongr
    have b : 12 * (M * (8 * δ) / β) ≤ 96 * M * (4 * α + 1) / β * x⁻¹ := by
      have h : 12 * (M * (8 * δ) / β) = 96 * M * (4 * α + 1) / β * k⁻¹ := by rw [hδ]; ring
      rw [h]; gcongr
    have c : k * e ≤ 4 / g * x⁻¹ := by
      have h1 : k * e ≤ 2 * x * (2 / (g * x^3)) := by gcongr
      have h2 : 2 * x * (2 / (g * x^3)) = 4 / g * x⁻¹ * x⁻¹ := by field_simp; ring
      have h3 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
      have h4 : 4 / g * x⁻¹ * x⁻¹ ≤ 4 / g * x⁻¹ * 1 := by gcongr
      linarith
    have d : (8 + 96 * M * (4 * α + 1) / β + 4 / g) * (x⁻¹ * 1) ≤ (8 + 96 * M * (4 * α + 1) / β + 4 / g) * (x⁻¹ * l) := by gcongr
    linarith
  rw [div_le_iff₀ n0]
  set P := 18 * m * (16 * √G + 4 * M * G) + 3 * m * (32 * √G + 8 * M * G) with hP
  have P0 : 0 ≤ P := by positivity
  have p4 : P * (l * x^2) ≤ P / (2 * g) * (x⁻¹ * l) * n := by
    have h : P * (l * x^2) = P / (2 * g) * (x⁻¹ * l) * (2 * (g * x^3)) := by field_simp
    rw [h]; gcongr
  have p5 := mul_le_mul_of_nonneg_left p3 (show 0 ≤ (m:ℝ) * n by positivity)
  have p6 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ 18 * (m:ℝ) by positivity)
  have p7 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 3 * (m:ℝ) by positivity)
  have h8 : Cst m α β M g G * (x⁻¹ * l) * n = (m * n) * ((8 + 96 * M * (4 * α + 1) / β + 4 / g) * (x⁻¹ * l)) + P / (2 * g) * (x⁻¹ * l) * n := by
    unfold Cst; rw [← hP]; ring
  rw [h8]
  have h9 : P * (l * x^2) = 18 * m * ((16 * √G + 4 * M * G) * (l * x^2)) + 3 * m * ((32 * √G + 8 * M * G) * (l * x^2)) := by rw [hP]; ring
  linarith

lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h : (3:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma clog_bound {N : ℕ} (hN : 3 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log N := by
  have h1 : 2 ^ (Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h0 : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have h2 : ((2:ℝ) ^ (Nat.clog 2 N - 1)) ≤ N := by exact_mod_cast h1.le
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Nat.cast_sub h0, Nat.cast_one] at h3
  have h4 := Real.log_two_gt_d9
  have h5 := one_le_log hN
  have h6 : (1:ℝ) ≤ Nat.clog 2 N := by exact_mod_cast h0
  nlinarith

/-- **A better rate.** Fix the number `m` of units per agent, the constants `α`, `β` of the assumptions, a bound `M` for the
densities of the types and bounds `g`, `G` for the sizes of the two sides relative to `N`. There are `C` and `N₀` such that for
every `N ≥ N₀` and every such market with interdependent values there is one mechanism which is ex post incentive compatible,
ex post individually rational, clears and never runs a deficit, and whose expected loss per agent against every competitive
allocation is at most `C N^(-1/3) log N`, for all independent types with such laws. The mechanism is not told `μ`. -/
theorem better_rate (m : ℕ) {α β M g G : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hM : 0 ≤ M) (hg : 0 < g) (hgG : g ≤ G) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ nB nS : ℕ, g * N ≤ nB → nB ≤ G * N → g * N ≤ nS → nS ≤ G * N →
      ∀ E : Market nB nS m, E.Regular α β →
      ∃ X : Mechanism nB nS, E.ExPostIC X ∧ E.IndividuallyRational X ∧ X.Clears m ∧ X.NoDeficit ∧
        ∀ q, E.Competitive q → ∀ μ : Bool → Measure I, (∀ s, IsProbabilityMeasure (μ s)) →
          (∀ s, ∀ a b : I, a ≤ b → (μ s).real (Set.Icc a b) ≤ M * (b - a)) →
          ∃ B : (Agent nB nS → I) → ℝ, Integrable B (Measure.pi fun i => μ i.isLeft) ∧
            (∀ t, (∑ i, |E.worth i (X.trades i t) t - E.worth i (q i t) t|) / (nB + nS) ≤ B t) ∧
            ∫ t, B t ∂(Measure.pi fun i => μ i.isLeft) ≤ C * ((N:ℝ) ^ (-(1/3) : ℝ) * Real.log N) := by
  have hG : 0 < G := hg.trans_le hgG
  refine ⟨Cst m α β M g G, max 3 ⌈(2 / g + 1)^3⌉₊, ?_⟩
  intro N hN nB nS b1 b2 s1 s2 E hE
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNg : (2 / g + 1)^3 ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have N0 : (0:ℝ) < N := by
    have : (3:ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (N:ℝ) ^ (1/3 : ℝ) := ⟨_, rfl⟩
  have x0 : 0 < x := hxdef ▸ Real.rpow_pos_of_pos N0 _
  have hx3 : x^3 = N := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]; norm_num
  have hxi : (N:ℝ) ^ (-(1/3) : ℝ) = x⁻¹ := by rw [Real.rpow_neg N0.le, hxdef]
  have g2 : 0 < 2 / g := by positivity
  have hxg : 2 / g + 1 ≤ x := by
    rw [← hx3] at hNg; exact le_of_pow_le_pow_left₀ (by norm_num) x0.le hNg
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈x⌉₊ := ⟨_, rfl⟩
  have k1 : x ≤ K := hKdef ▸ Nat.le_ceil x
  have k2 : (K:ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one x0.le; rw [← hKdef] at this; linarith
  have K0 : (0:ℝ) < K := by linarith
  have hK : 0 < K := by exact_mod_cast K0
  have big : 2 * x ≤ g * N := by
    rw [← hx3]
    have h1 : 2 ≤ g * x := by
      have h : 2 / g ≤ x := by linarith
      rw [div_le_iff₀ hg] at h; linarith
    have h2 : x ≤ x * x := by nlinarith
    calc 2 * x ≤ g * x * (x * x) := by gcongr
      _ = _ := by ring
  have cB : (#(As nB nS true) : ℝ) = nB := by rw [card_As]; simp
  have cS : (#(As nB nS false) : ℝ) = nS := by rw [card_As]; simp
  have hKn : ∀ s, K ≤ #(As nB nS s) := by
    intro s
    have h : (K:ℝ) ≤ #(As nB nS s) := by
      cases s
      · rw [cS]; linarith
      · rw [cB]; linarith
    exact_mod_cast h
  have hT : ∀ s, (#(As nB nS s) : ℝ) ≤ G * x^3 := by
    intro s; rw [hx3]
    cases s
    · rw [cS]; exact s2
    · rw [cB]; exact b2
  refine ⟨E.mech K, mech_ic, mech_ir, mech_clears hK, mech_no_deficit hK, ?_⟩
  intro q hq μ hμp hμ
  obtain ⟨f1, f2⟩ := group_facts (nB := nB) (nS := nS) hK hKn
  have n0 : (0:ℝ) < nB + nS := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * α + 1) / K := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / #(As nB nS true) + 1 / #(As nB nS false) := ⟨_, rfl⟩
  rw [← he] at f2
  have e0 : 0 ≤ e := by rw [he]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = Nat.clog 2 N := ⟨_, rfl⟩
  refine ⟨fun t => bound nB nS m K β μ M L δ (2 / K) e t / (nB + nS), (bound_int μ L hK δ e).div_const _, ?_, ?_⟩
  · intro t
    refine div_le_div_of_nonneg_right ?_ n0.le
    refine loss_le hE hβ μ hM hμ L δ0 hα (fun s => hK.trans_le (hKn s)) f1 ?_ hK (by positivity) f2 hq t
    have h : δ - 2 * α * (2 / K) = 1 / K := by rw [hδ]; ring
    have h' : (0:ℝ) < 1 / K := by positivity
    linarith
  · rw [integral_div, hxi]
    refine (div_le_div_of_nonneg_right (bound_mean μ hM L hK δ e hT f1) n0.le).trans ?_
    have gN : 0 < g * x^3 := by positivity
    have l2 : x^3 ≤ (2:ℝ)^L := by rw [hx3, hL]; exact_mod_cast Nat.le_pow_clog (by norm_num) N
    have he2 : e ≤ 2 / (g * x^3) := by
      have h1 : 1 / (nB:ℝ) ≤ 1 / (g * x^3) := one_div_le_one_div_of_le gN (by rw [hx3]; exact b1)
      have h2 : 1 / (nS:ℝ) ≤ 1 / (g * x^3) := one_div_le_one_div_of_le gN (by rw [hx3]; exact s1)
      rw [he, cB, cS]
      have h : 2 / (g * x^3) = 1 / (g * x^3) + 1 / (g * x^3) := by ring
      linarith
    have ar := arith (m := m) (lam := (L:ℝ) + 1) (n := (nB:ℝ) + nS) hα hβ hM hg hG hx1 (one_le_log hN3) k1 k2 l2
      (by positivity) (by rw [hL]; exact clog_bound hN3) (by rw [hx3]; linarith) hδ e0 he2
    rw [cB, cS]
    exact ar

/-- The assumptions can be met: one unit each, everybody's value is the own type. -/
def own (nB nS : ℕ) : Market nB nS 1 where
  v i _ t := t i
  nonneg i _ t := (t i).2.1
  le_one i _ t := (t i).2.2
  mono i _ _ _ h := h i
  units_buyer b t x y _ := by simp
  units_seller s t x y _ := by simp

theorem own_regular : (own nB nS).Regular 0 1 where
  symm π ρ i ℓ t := rfl
  cross i j ℓ t x h h1 h2 := by
    have h1 : t i < x := h1
    have h2 : (t j : ℝ) ≤ t i := h2
    change ((Function.update t i x j : I) : ℝ) < (Function.update t i x i : I)
    rw [Function.update_self, Function.update_of_ne h.symm]
    exact h2.trans_lt h1
  small i j ℓ t x h := by simp [own, Function.update_of_ne h]
  apart i j ℓ t h hs := by simp [own]

end Market
end DoubleAuction

#print axioms DoubleAuction.Market.better_rate
