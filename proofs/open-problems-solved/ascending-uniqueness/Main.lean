/-
Ausubel and Schwartz, "The Ascending Auction Paradox" (working paper, 5 July 1999), Section 7:
"We conjecture that, in our framework, the uniqueness result does generalize to more than two bidders."

Checked here: with three bidders it does not. Reserve price 0, increment 1, one divisible unit,
quantity restrictions 1, values 9/2, 5/2, 1/2. There are two subgame-perfect equilibria with
different paths and different payoffs, in the Unconstrained Eligibility Game and in the
Monotonic Eligibility Game, for every last round L ≥ 7.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace AscendingAuction

/-! ## The game

A history is the list of bids made so far, the latest first. Round `t = length + 1`; the price of
round `t` is `t`. Bidders 0, 1, 2 (the paper's order) bid cyclically. -/

/-- Constant marginal values of the three bidders. -/
noncomputable def V : Fin 3 → ℝ := ![9/2, 5/2, 1/2]

/-- Current round. -/
def rnd (h : List ℝ) : ℕ := h.length + 1
/-- Who bids after history `h`. -/
def mover (h : List ℝ) : Fin 3 := ⟨h.length % 3, Nat.mod_lt _ (by norm_num)⟩
/-- Standing bid made one round ago (the restriction 1 if there is none). -/
def y2 (h : List ℝ) : ℝ := h.getD 0 1
/-- Standing bid made two rounds ago. -/
def y1 (h : List ℝ) : ℝ := h.getD 1 1
/-- The mover's own previous bid. -/
def own (h : List ℝ) : ℝ := h.getD 2 1

/-- Largest quantity the mover may bid: her previous bid under monotonic eligibility, else 1. -/
def cap (mono : Bool) (h : List ℝ) : ℝ := if mono then own h else 1

/-- The bid `z` ends the auction: total demand is at most the unit, from round `r` on.
`r = 3`: no end before all three have bid. `r = 2`: the end is possible already in round 2. -/
def Ends (r : ℕ) (h : List ℝ) (z : ℝ) : Prop := r ≤ rnd h ∧ y1 h + y2 h + z ≤ 1

noncomputable instance (r h z) : Decidable (Ends r h z) := Classical.propDecidable _

/-- Payoffs when the bid `z` ends the auction in round `t`. The mover wins `z` at price `t` and the
rest of the unit at the price of her previous bid, `t - 3` (the reserve 0 if she had none); the two
others win their standing bids at the prices at which they made them. -/
noncomputable def pay (h : List ℝ) (z : ℝ) (j : Fin 3) : ℝ :=
  if j = mover h then
    z * (V j - (rnd h : ℝ)) + (1 - y1 h - y2 h - z) * (V j - ((rnd h - 3 : ℕ) : ℝ))
  else if j = mover h + 1 then y1 h * (V j - ((rnd h - 2 : ℕ) : ℝ))
  else y2 h * (V j - ((rnd h - 1 : ℕ) : ℝ))

/-- A strategy of one bidder: a bid after every history. -/
abbrev Strategy := List ℝ → ℝ

/-- Payoffs from history `h` if at most `n` more rounds are played (nothing is awarded if the
auction has not ended by then). -/
noncomputable def play (r : ℕ) (σ : Fin 3 → Strategy) : ℕ → List ℝ → Fin 3 → ℝ
  | 0, _ => fun _ => 0
  | n + 1, h =>
      if Ends r h (σ (mover h) h) then pay h (σ (mover h) h)
      else play r σ n (σ (mover h) h :: h)

/-- Histories that can occur: legal bids, and the auction has not ended. These are the subgames. -/
inductive Reach (r : ℕ) (mono : Bool) : List ℝ → Prop
  | nil : Reach r mono []
  | cons (h : List ℝ) (z : ℝ) : Reach r mono h → 0 ≤ z → z ≤ cap mono h → ¬ Ends r h z →
      Reach r mono (z :: h)

/-- A strategy obeys the rules in every subgame. -/
def Legal (r : ℕ) (mono : Bool) (s : Strategy) : Prop :=
  ∀ h, Reach r mono h → 0 ≤ s h ∧ s h ≤ cap mono h

/-- Subgame-perfect equilibrium of the game with last round `L`. -/
def IsSPE (r : ℕ) (mono : Bool) (L : ℕ) (σ : Fin 3 → Strategy) : Prop :=
  (∀ i, Legal r mono (σ i)) ∧
  ∀ h, Reach r mono h → ∀ (i : Fin 3) (s : Strategy), Legal r mono s →
    play r (Function.update σ i s) (L - h.length) h i ≤ play r σ (L - h.length) h i

/-! ## The two profiles

`B = false` is profile A, `B = true` is profile B. -/

/-- The quantity bidder 0 can offer bidder 1 in round 4. -/
noncomputable def M (mono : Bool) (a b c : ℝ) : ℝ :=
  if mono then (if c = 1 then 0 else if b + c < 1 then a else min a (1 - c)) else 1 - c

noncomputable def sig (mono B : Bool) : Strategy
  | [] => 1
  | [a] => if B then 1 - a else if mono then 1 - a / 7 else max (1 - a) (6/7)
  | [b, a] => if B then (if a + b ≤ 1 then 0 else 1) else 0
  | [c, b, a] =>
      if b + c ≤ 1 ∧ M mono a b c / 2 ≤ 7/2 * (1 - b - c) then 0 else M mono a b c
  | [d, c, b, _] =>
      if c < 1 ∧ c + d ≤ 1 then 0
      else if mono then (if 1 ≤ b + c then b else 0) else 1
  | [e, d, c, _, _] => if mono then (if 1 ≤ e + c then c else 0) else 1
  | [f, e, d, _, _, _] => if e + f < 1 then 0 else if mono then d else 1
  | h => if mono then own h else 1

/-! ## Values of the profiles -/

/-- Value in round 7, last two bids `e`, `f`. -/
noncomputable def W7 (e f : ℝ) : Fin 3 → ℝ :=
  if e + f < 1 then ![(1 - e - f) / 2, -(5/2) * e, -(11/2) * f] else 0

/-- Value in round 6: own previous bid `c`, standing bids `d`, `e`. -/
noncomputable def W6 (mono : Bool) (c d e : ℝ) : Fin 3 → ℝ :=
  if mono then
    if 1 ≤ e + c then 0
    else if d + e ≤ 1 then ![d / 2, -(5/2) * e, -(5/2) * (1 - d - e)]
    else ![(1 - e) / 2, -(5/2) * e, 0]
  else 0

/-- Value in round 5: own previous bid `b`, standing bids `c`, `d`. -/
noncomputable def W5 (mono : Bool) (b c d : ℝ) : Fin 3 → ℝ :=
  if c < 1 ∧ c + d ≤ 1 then ![d / 2, (1 - c - d) / 2, -(5/2) * c]
  else if mono then (if 1 ≤ b + c then 0 else ![d / 2, 0, -(5/2) * (1 - d)])
  else 0

/-- Value in round 4: own previous bid `a`, standing bids `b`, `c`. -/
noncomputable def W4 (mono : Bool) (a b c : ℝ) : Fin 3 → ℝ :=
  if b + c ≤ 1 ∧ M mono a b c / 2 ≤ 7/2 * (1 - b - c) then
    ![7/2 * (1 - b - c), b / 2, -(5/2) * c]
  else W5 mono b c (M mono a b c)

/-- Value after history `h`. -/
noncomputable def W (r : ℕ) (mono B : Bool) : List ℝ → Fin 3 → ℝ
  | [] =>
      let z := sig mono B []
      if Ends r [] z then pay [] z else
      let z2 := sig mono B [z]
      if Ends r [z] z2 then pay [z] z2 else
      let z3 := sig mono B [z2, z]
      if Ends r [z2, z] z3 then pay [z2, z] z3 else W4 mono z z2 z3
  | [a] =>
      let z2 := sig mono B [a]
      if Ends r [a] z2 then pay [a] z2 else
      let z3 := sig mono B [z2, a]
      if Ends r [z2, a] z3 then pay [z2, a] z3 else W4 mono a z2 z3
  | [b, a] =>
      let z3 := sig mono B [b, a]
      if Ends r [b, a] z3 then pay [b, a] z3 else W4 mono a b z3
  | [c, b, a] => W4 mono a b c
  | [d, c, b, _] => W5 mono b c d
  | [e, d, c, _, _] => W6 mono c d e
  | [f, e, _, _, _, _] => W7 e f
  | _ => 0

/-- One bid `z` after `h`, then the profile. -/
noncomputable def Q (r : ℕ) (mono B : Bool) (h : List ℝ) (z : ℝ) : Fin 3 → ℝ :=
  if Ends r h z then pay h z else W r mono B (z :: h)

/-! ## Facts on subgames -/

lemma cap_le_one {r mono h} (H : Reach r mono h) :
    (∀ x ∈ h, 0 ≤ x ∧ x ≤ 1) := by
  induction H with
  | nil => simp
  | cons h z _ h0 hc _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨h0, le_trans hc ?_⟩
      unfold cap own
      split
      · rcases h with _ | ⟨p, _ | ⟨q, _ | ⟨s, t⟩⟩⟩ <;> simp
        exact (ih s (by simp)).2
      · exact le_rfl
    · exact ih x hx

/-- From round 4 on, the three standing bids of an open auction exceed the unit. -/
lemma open_sum {r mono} (hr : r = 2 ∨ r = 3) {a b c : ℝ} {t : List ℝ}
    (H : Reach r mono (c :: b :: a :: t)) : 1 < a + b + c := by
  cases H with
  | cons _ _ _ _ _ he =>
    have : r ≤ rnd (b :: a :: t) := by simp [rnd]; omega
    simp only [Ends, this, true_and, not_le, y1, y2] at he
    simpa using he

lemma len_cases (h : List ℝ) :
    h = [] ∨ (∃ a, h = [a]) ∨ (∃ a b, h = [b, a]) ∨ (∃ a b c, h = [c, b, a]) ∨
    (∃ a b c d, h = [d, c, b, a]) ∨ (∃ a b c d e, h = [e, d, c, b, a]) ∨
    (∃ a b c d e f, h = [f, e, d, c, b, a]) ∨
    (∃ a b c t, h = c :: b :: a :: t ∧ 4 ≤ t.length) := by
  rcases h with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, t⟩⟩⟩⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    exact ⟨x3, x2, x1, x4 :: x5 :: x6 :: x7 :: t, rfl, by simp⟩

lemma W_long (r mono B) (h : List ℝ) (hl : 7 ≤ h.length) : W r mono B h = 0 := by
  rcases h with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  rfl

lemma sig_long (mono B) (h : List ℝ) (hl : 7 ≤ h.length) :
    sig mono B h = if mono then own h else 1 := by
  rcases h with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  rfl

/-! ## The profiles obey the rules -/

lemma sig_legal (r mono B) : Legal r mono (sig mono B) := by
  intro h H
  have hb := cap_le_one H
  rcases len_cases h with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
    ⟨a, b, c, d, e, rfl⟩ | ⟨a, b, c, d, e, f, rfl⟩ | ⟨a, b, c, t, rfl, ht⟩
  · cases mono <;> simp [sig, cap, own]
  · have ha := hb a (by simp)
    have hcap : cap mono [a] = 1 := by cases mono <;> simp [cap, own]
    have h67 : max (1 - a) (6/7 : ℝ) ≤ 1 := max_le (by linarith [ha.1]) (by norm_num)
    have h68 : (0:ℝ) ≤ max (1 - a) (6/7) := le_trans (by norm_num) (le_max_right _ _)
    rw [hcap]
    simp only [sig]
    split_ifs <;> constructor <;> linarith [ha.1, ha.2]
  · cases mono <;> cases B <;> simp [sig, cap, own] <;> split_ifs <;> norm_num
  · have ha := hb a (by simp)
    have hbb := hb b (by simp)
    have hc := hb c (by simp)
    have hm : 0 ≤ M mono a b c ∧ M mono a b c ≤ (if mono then a else 1) := by
      unfold M
      cases mono <;> simp only [Bool.false_eq_true, if_true, if_false]
      · constructor <;> linarith [hc.1, hc.2]
      · split_ifs
        · exact ⟨le_rfl, ha.1⟩
        · exact ⟨ha.1, le_rfl⟩
        · exact ⟨le_min ha.1 (by linarith [hc.2]), min_le_left _ _⟩
    have hc' : cap mono [c, b, a] = if mono then a else 1 := by
      cases mono <;> simp [cap, own]
    rw [hc']
    simp only [sig]
    split_ifs with h1 h2 h3
    all_goals first
      | (refine ⟨le_rfl, ?_⟩; linarith [ha.1])
      | (simp_all; done)
      | exact hm
  · have hbb := hb b (by simp)
    cases mono <;> simp [sig, cap, own] <;> split_ifs <;> norm_num <;> linarith [hbb.1, hbb.2]
  · have hcc := hb c (by simp)
    cases mono <;> simp [sig, cap, own] <;> split_ifs <;> norm_num <;> linarith [hcc.1, hcc.2]
  · have hd := hb d (by simp)
    cases mono <;> simp [sig, cap, own] <;> split_ifs <;> norm_num <;> linarith [hd.1, hd.2]
  · have hl : 7 ≤ (c :: b :: a :: t).length := by simp; omega
    have ha := hb a (by simp)
    rw [sig_long _ _ _ hl]
    cases mono <;> simp [cap, own]
    exact ha.1

/-! ## No bid does better than the profile's bid -/

/-- `W` is what the profile gets: it is the value of the profile's own bid. -/
lemma W_eq (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) (h : List ℝ) (H : Reach r mono h) :
    W r mono B h = Q r mono B h (sig mono B h) := by
  have hb := cap_le_one H
  have hr3 : r ≤ 3 := by omega
  rcases len_cases h with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
    ⟨a, b, c, d, e, rfl⟩ | ⟨a, b, c, d, e, f, rfl⟩ | ⟨a, b, c, t, rfl, ht⟩
  · rfl
  · rfl
  · rfl
  · -- round 4
    have ha := hb a (by simp)
    have hbb := hb b (by simp)
    have hc := hb c (by simp)
    have hsum : 1 ≤ b + c ∨ b + c < 1 := le_or_gt _ _
    have he : r ≤ 4 := by omega
    unfold Q
    simp only [W, W4]
    by_cases h1 : b + c ≤ 1 ∧ M mono a b c / 2 ≤ 7/2 * (1 - b - c)
    · have hz : sig mono B [c, b, a] = 0 := by simp only [sig]; rw [if_pos h1]
      rw [if_pos h1, hz]
      have : Ends r [c, b, a] 0 := ⟨by simpa [rnd] using he, by simpa [y1, y2] using h1.1⟩
      rw [if_pos this]
      funext j
      fin_cases j <;> norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff] <;> ring
    · have hz : sig mono B [c, b, a] = M mono a b c := by simp only [sig]; rw [if_neg h1]
      rw [if_neg h1, hz]
      have : ¬ Ends r [c, b, a] (M mono a b c) := by
        rintro ⟨-, hs⟩
        simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
        apply h1
        have hm0 : 0 ≤ M mono a b c := by
          unfold M
          split_ifs
          · exact le_rfl
          · exact ha.1
          · exact le_min ha.1 (by linarith [hc.2])
          · linarith [hc.2]
        refine ⟨by linarith, ?_⟩
        linarith
      rw [if_neg this]
  · -- round 5
    have ha := hb a (by simp)
    have hbb := hb b (by simp)
    have hc := hb c (by simp)
    have hd := hb d (by simp)
    have hs := open_sum hr H
    have he : r ≤ 5 := by omega
    unfold Q
    simp only [W, W5]
    by_cases h1 : c < 1 ∧ c + d ≤ 1
    · have hz : sig mono B [d, c, b, a] = 0 := by simp only [sig]; rw [if_pos h1]
      rw [if_pos h1, hz]
      have : Ends r [d, c, b, a] 0 := ⟨by simpa [rnd] using he, by simpa [y1, y2] using h1.2⟩
      rw [if_pos this]
      funext j
      fin_cases j <;> norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff] <;> ring
    · rw [if_neg h1]
      cases mono
      · have hz : sig false B [d, c, b, a] = 1 := by simp [sig, h1]
        rw [hz]
        have : ¬ Ends r [d, c, b, a] 1 := by
          rintro ⟨-, hs'⟩
          simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs'
          exact h1 ⟨by linarith [hd.1], by linarith⟩
        rw [if_neg this]
        simp [W, W6]
      · simp only [if_true]
        by_cases h2 : 1 ≤ b + c
        · have hz : sig true B [d, c, b, a] = b := by simp [sig, h1, h2]
          rw [if_pos h2, hz]
          have : ¬ Ends r [d, c, b, a] b := by
            rintro ⟨-, hs'⟩
            simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs'
            linarith
          rw [if_neg this]
          simp [W, W6, h2]
        · have hz : sig true B [d, c, b, a] = 0 := by simp [sig, h1, h2]
          rw [if_neg h2, hz]
          have hcd : 1 < c + d := by
            by_contra hh
            exact h1 ⟨by linarith [hbb.1, not_le.1 h2], not_lt.1 hh⟩
          have : ¬ Ends r [d, c, b, a] 0 := by
            rintro ⟨-, hs'⟩
            simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs'
            linarith
          rw [if_neg this]
          have h5 : ¬ (1:ℝ) ≤ 0 + c := by
            intro hh; exact h2 (by linarith [hbb.1])
          have h4 : d + 0 ≤ 1 := by linarith [hd.2]
          simp only [W, W6, if_true, if_neg h5, if_pos h4]
          funext j
          fin_cases j <;> simp <;> ring
  · -- round 6
    have ha := hb a (by simp)
    have hc := hb c (by simp)
    have hd := hb d (by simp)
    have he' := hb e (by simp)
    have hs := open_sum hr H
    have he : r ≤ 6 := by omega
    unfold Q
    simp only [W, W6]
    cases mono
    · have hz : sig false B [e, d, c, b, a] = 1 := by simp [sig]
      rw [hz]
      simp only [Bool.false_eq_true, if_false]
      have : ¬ Ends r [e, d, c, b, a] 1 := by
        rintro ⟨-, hs'⟩
        simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs'
        linarith [hd.1, he'.1, hc.2]
      rw [if_neg this]
      have h2 : ¬ e + 1 < 1 := by linarith [he'.1]
      simp only [W, W7, if_neg h2]
    · simp only [if_true]
      by_cases h1 : 1 ≤ e + c
      · have hz : sig true B [e, d, c, b, a] = c := by simp [sig, h1]
        rw [if_pos h1, hz]
        have : ¬ Ends r [e, d, c, b, a] c := by
          rintro ⟨-, hs'⟩
          simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs'
          linarith
        rw [if_neg this]
        have h2 : ¬ e + c < 1 := not_lt.2 h1
        simp only [W, W7, if_neg h2]
      · have hz : sig true B [e, d, c, b, a] = 0 := by simp [sig, h1]
        rw [if_neg h1, hz]
        by_cases h2 : d + e ≤ 1
        · have : Ends r [e, d, c, b, a] 0 :=
            ⟨by simpa [rnd] using he, by simpa [y1, y2] using h2⟩
          rw [if_pos this, if_pos h2]
          funext j
          fin_cases j <;> norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff] <;> ring
        · have : ¬ Ends r [e, d, c, b, a] 0 := by
            rintro ⟨-, hs'⟩
            simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs'
            exact h2 (by linarith)
          rw [if_neg this, if_neg h2]
          have h3 : e + 0 < 1 := by linarith [hc.1, not_le.1 h1]
          simp only [W, W7, if_pos h3]
          funext j
          fin_cases j <;> simp <;> ring
  · -- round 7
    have hd := hb d (by simp)
    have he' := hb e (by simp)
    have hf := hb f (by simp)
    have hs := open_sum hr H
    have he : r ≤ 7 := by omega
    unfold Q
    simp only [W, W7]
    by_cases h1 : e + f < 1
    · have hz : sig mono B [f, e, d, c, b, a] = 0 := by simp only [sig]; rw [if_pos h1]
      rw [if_pos h1, hz]
      have : Ends r [f, e, d, c, b, a] 0 :=
        ⟨by simpa [rnd] using he, by simpa [y1, y2] using h1.le⟩
      rw [if_pos this]
      funext j
      fin_cases j <;> norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff] <;> ring
    · have hz : sig mono B [f, e, d, c, b, a] = if mono then d else 1 := by
        simp only [sig]; rw [if_neg h1]
      rw [if_neg h1, hz]
      have : ¬ Ends r [f, e, d, c, b, a] (if mono then d else 1) := by
        rintro ⟨-, hs'⟩
        simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs'
        cases mono
        · simp at hs'; linarith [he'.1, hf.1]
        · simp at hs'; linarith
      rw [if_neg this]
  · -- round 8 and later
    have hl : 7 ≤ (c :: b :: a :: t).length := by simp; omega
    have ha := hb a (by simp)
    have hbb := hb b (by simp)
    have hc := hb c (by simp)
    have hs := open_sum hr H
    have : ¬ Ends r (c :: b :: a :: t) (sig mono B (c :: b :: a :: t)) := by
      rintro ⟨-, hs'⟩
      rw [sig_long _ _ _ hl] at hs'
      cases mono <;> simp [y1, y2, own] at hs' <;> linarith [hbb.1, hc.1, ha.2]
    unfold Q
    rw [if_neg this, W_long _ _ _ _ hl, W_long _ _ _ _ (by simp; omega)]

/-! Closed forms for the first three rounds. -/

lemma W4_zero (mono : Bool) (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    W4 mono a b 0 =
      if (if mono then a else 1) / 2 ≤ 7/2 * (1 - b) then ![7/2 * (1 - b), b / 2, 0]
      else ![(if mono then a else 1) / 2, (1 - (if mono then a else 1)) / 2, 0] := by
  have hM : M mono a b 0 = if mono then a else 1 := by
    unfold M
    cases mono
    · simp
    · have h0 : ¬ (0:ℝ) = 1 := by norm_num
      simp only [if_true, if_neg h0]
      split_ifs
      · rfl
      · rw [sub_zero]; exact min_eq_left ha.2
  have hm : (if mono then a else (1:ℝ)) ≤ 1 := by
    cases mono <;> simp [ha.2]
  unfold W4
  rw [hM]
  have h1 : b + 0 ≤ 1 := by linarith [hb.2]
  have h2 : (0:ℝ) < 1 ∧ 0 + (if mono then a else (1:ℝ)) ≤ 1 := ⟨by norm_num, by linarith⟩
  have h3 : 1 - b - 0 = 1 - b := sub_zero _
  by_cases h : (if mono then a else (1:ℝ)) / 2 ≤ 7/2 * (1 - b)
  · rw [if_pos ⟨h1, by rw [h3]; exact h⟩, if_pos h, h3]
    simp
  · rw [if_neg (by rw [h3]; exact fun x => h x.2), if_neg h]
    unfold W5
    rw [if_pos h2, sub_zero]
    simp

lemma W4_one (mono : Bool) (a b : ℝ) (hb : 0 < b) : W4 mono a b 1 = 0 := by
  have hM : M mono a b 1 = 0 := by
    unfold M; cases mono <;> simp
  unfold W4
  rw [hM, if_neg (by rintro ⟨h, -⟩; linarith)]
  unfold W5
  rw [if_neg (by rintro ⟨h, -⟩; linarith)]
  have : 1 ≤ b + 1 := by linarith
  cases mono <;> simp [this]

lemma W_two (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) (a b : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    W r mono B [b, a] =
      if a + b ≤ 1 then ![7/2 * a, b / 2, (1 - a - b) / 2]
      else if B then 0 else W4 mono a b 0 := by
  have he : r ≤ 3 := by omega
  simp only [W]
  by_cases h : a + b ≤ 1
  · have hz : sig mono B [b, a] = 0 := by
      cases B <;> simp [sig, h]
    have : Ends r [b, a] 0 := ⟨by simpa [rnd] using he, by simpa [y1, y2] using h⟩
    rw [if_pos h, hz, if_pos this]
    funext j
    fin_cases j <;> norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff] <;> ring
  · have hb0 : 0 < b := by linarith [ha.2, not_le.1 h]
    rw [if_neg h]
    cases B
    · have hz : sig mono false [b, a] = 0 := by simp [sig]
      have : ¬ Ends r [b, a] 0 := by
        rintro ⟨-, hs⟩
        simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
        exact h (by linarith)
      rw [hz, if_neg this]
      simp
    · have hz : sig mono true [b, a] = 1 := by simp [sig, h]
      have : ¬ Ends r [b, a] 1 := by
        rintro ⟨-, hs⟩
        simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
        linarith [ha.1]
      rw [hz, if_neg this, W4_one _ _ _ hb0]
      simp

/-- Value after the first bid `a`. -/
noncomputable def W2 (mono B : Bool) (a : ℝ) : Fin 3 → ℝ :=
  if B then ![7/2 * a, (1 - a) / 2, 0]
  else if mono then ![a / 2, (1 - a / 7) / 2, 0]
  else ![min (7/2 * a) (1/2), max (1 - a) (6/7) / 2, 0]

lemma W_one (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) :
    W r mono B [a] = W2 mono B a := by
  set b := sig mono B [a] with hbdef
  have hb : 0 ≤ b ∧ b ≤ 1 := by
    rw [hbdef]
    have h67 : max (1 - a) (6/7 : ℝ) ≤ 1 := max_le (by linarith [ha.1]) (by norm_num)
    have h68 : (0:ℝ) ≤ max (1 - a) (6/7) := le_trans (by norm_num) (le_max_right _ _)
    simp only [sig]
    split_ifs <;> constructor <;> linarith [ha.1, ha.2]
  have hstep : W r mono B [a] = if Ends r [a] b then pay [a] b else W r mono B [b, a] := by
    rw [W]
    simp only [← hbdef]
    rfl
  have hne : ¬ Ends r [a] b := by
    rintro ⟨-, hs⟩
    simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hs
    have ha0 : a = 0 := by linarith [ha.1, hb.1]
    have hb1 : b = 1 := by
      rw [hbdef, ha0]
      cases B <;> cases mono <;> norm_num [sig]
    linarith [ha.1]
  rw [hstep, if_neg hne, W_two r hr mono B a b ha hb]
  unfold W2
  cases B
  · cases mono
    · have hbv : b = max (1 - a) (6/7) := by rw [hbdef]; simp [sig]
      by_cases h : a ≤ 1/7
      · have hm : max (1 - a) (6/7 : ℝ) = 1 - a := max_eq_left (by linarith)
        have h1 : a + b ≤ 1 := by rw [hbv, hm]; linarith
        have h2 : min (7/2 * a) (1/2 : ℝ) = 7/2 * a := min_eq_left (by linarith)
        rw [if_pos h1, hbv, hm, h2]
        simp
      · have hm : max (1 - a) (6/7 : ℝ) = 6/7 := max_eq_right (by linarith [not_le.1 h])
        have h1 : ¬ a + b ≤ 1 := by rw [hbv, hm]; linarith [not_le.1 h]
        have h2 : min (7/2 * a) (1/2 : ℝ) = 1/2 := min_eq_right (by linarith [not_le.1 h])
        rw [if_neg h1, W4_zero false a b ha hb, hbv, hm, h2]
        norm_num
    · have hbv : b = 1 - a / 7 := by rw [hbdef]; simp [sig]
      by_cases h : a + b ≤ 1
      · have h0 : a = 0 := by rw [hbv] at h; linarith [ha.1]
        rw [if_pos h, hbv, h0]
        simp
      · rw [if_neg h, W4_zero true a b ha hb]
        have h1 : a / 2 ≤ 7/2 * (1 - b) := by rw [hbv]; linarith
        have h2 : 7/2 * (1 - b) = a / 2 := by rw [hbv]; ring
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [if_pos h1, h2, hbv]
  · have hbv : b = 1 - a := by rw [hbdef]; simp [sig]
    have h1 : a + b ≤ 1 := by rw [hbv]; linarith
    have h2 : 1 - a - b = 0 := by rw [hbv]; ring
    rw [if_pos h1, h2, hbv]
    simp

lemma W_nil (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) :
    W r mono B [] = if B then ![7/2, 0, 0] else ![1/2, 3/7, 0] := by
  have h := W_eq r hr mono B [] .nil
  have hz : sig mono B [] = 1 := by simp [sig]
  have hne : ¬ Ends r [] 1 := by
    rintro ⟨h1, -⟩
    simp [rnd] at h1
    omega
  rw [h]
  unfold Q
  rw [hz, if_neg hne, W_one r hr mono B 1 (by norm_num)]
  unfold W2
  cases B
  · cases mono
    · have h1 : min (7/2 * 1) (1/2 : ℝ) = 1/2 := by norm_num
      have h2 : max (1 - 1) (6/7 : ℝ) = 6/7 := by norm_num
      simp only [Bool.false_eq_true, if_false, h1, h2]
      norm_num
    · norm_num
  · norm_num

lemma M_le_one (mono : Bool) (a b c : ℝ) (ha : a ≤ 1) (hc : 0 ≤ c) : M mono a b c ≤ 1 := by
  unfold M
  split_ifs
  · norm_num
  · exact ha
  · exact le_trans (min_le_left _ _) ha
  · linarith

/-- No legal bid gives the mover more than the profile gives her. -/
lemma Q_le (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) (h : List ℝ) (H : Reach r mono h)
    (z : ℝ) (z0 : 0 ≤ z) (zc : z ≤ cap mono h) :
    Q r mono B h z (mover h) ≤ W r mono B h (mover h) := by
  have hb := cap_le_one H
  have z1 : z ≤ 1 := by
    refine le_trans zc ?_
    unfold cap own
    split
    · rcases h with _ | ⟨p, _ | ⟨q, _ | ⟨s, t⟩⟩⟩ <;> simp
      exact (hb s (by simp)).2
    · exact le_rfl
  rcases len_cases h with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
    ⟨a, b, c, d, e, rfl⟩ | ⟨a, b, c, d, e, f, rfl⟩ | ⟨a, b, c, t, rfl, ht⟩
  · -- round 1
    have hm : mover [] = 0 := Fin.ext (by simp [mover])
    have hne : ¬ Ends r [] z := by
      rintro ⟨h1, -⟩
      simp [rnd] at h1
      omega
    unfold Q
    rw [hm, if_neg hne, W_one r hr mono B z ⟨z0, z1⟩, W_nil r hr]
    unfold W2
    cases B
    · cases mono
      · simp
      · simp; linarith
    · simp; linarith
  · -- round 2
    have ha := hb a (by simp)
    have hm : mover [a] = 1 := Fin.ext (by simp [mover])
    rw [hm, W_one r hr mono B a ha]
    unfold Q
    by_cases he : Ends r [a] z
    · rw [if_pos he]
      have hs := he.2
      simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at hs
      have hz0 : z = 0 := by linarith [ha.1]
      have ha0 : a = 0 := by linarith [ha.1]
      subst hz0 ha0
      have h0 : pay [(0:ℝ)] 0 1 = 0 := by
        norm_num [pay, mover, y1, y2, Fin.ext_iff]
      rw [h0]
      unfold W2
      have h68 : (0:ℝ) ≤ max (1 - 0) (6/7) := le_trans (by norm_num) (le_max_right _ _)
      cases B <;> cases mono <;> norm_num
    · rw [if_neg he, W_two r hr mono B a z ha ⟨z0, z1⟩]
      have h68 : (6/7 : ℝ) ≤ max (1 - a) (6/7) := le_max_right _ _
      have h69 : 1 - a ≤ max (1 - a) (6/7 : ℝ) := le_max_left _ _
      by_cases h1 : a + z ≤ 1
      · rw [if_pos h1]
        unfold W2
        cases B
        · cases mono <;> simp <;> linarith [ha.1]
        · simp; linarith
      · rw [if_neg h1]
        unfold W2
        cases B
        · rw [W4_zero mono a z ha ⟨z0, z1⟩]
          cases mono
          · simp only [Bool.false_eq_true, if_false]
            split_ifs with h2
            · simp; linarith
            · simp; linarith
          · simp only [Bool.false_eq_true, if_false, if_true]
            split_ifs with h2
            · simp; linarith
            · simp; linarith [ha.1]
        · simp; linarith [ha.2]
  · -- round 3
    have ha := hb a (by simp)
    have hbb := hb b (by simp)
    have hm : mover [b, a] = 2 := Fin.ext (by simp [mover])
    have hW : W r mono B [b, a] 2 = if a + b ≤ 1 then (1 - a - b) / 2 else 0 := by
      rw [W_two r hr mono B a b ha hbb]
      split_ifs with h1 h2
      · simp
      · simp
      · rw [W4_zero mono a b ha hbb]
        split_ifs <;> simp
    rw [hm, hW]
    unfold Q
    by_cases he : Ends r [b, a] z
    · rw [if_pos he]
      have hs := he.2
      simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
      rw [if_pos (by linarith : a + b ≤ 1)]
      norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff]
      linarith
    · rw [if_neg he]
      have h0 : (0:ℝ) ≤ if a + b ≤ 1 then (1 - a - b) / 2 else 0 := by
        split_ifs <;> linarith
      refine le_trans ?_ h0
      have hM := M_le_one mono a b z ha.2 z0
      simp only [W, W4, W5]
      split_ifs <;> simp <;> linarith
  · -- round 4
    have ha := hb a (by simp)
    have hbb := hb b (by simp)
    have hc := hb c (by simp)
    have hm : mover [c, b, a] = 0 := Fin.ext (by simp [mover])
    have zM : z ≤ (if mono then a else 1) := by
      cases mono <;> simpa [cap, own] using zc
    set m := M mono a b c with hmdef
    have m0 : 0 ≤ m := by
      rw [hmdef]; unfold M
      split_ifs
      · exact le_rfl
      · exact ha.1
      · exact le_min ha.1 (by linarith [hc.2])
      · linarith [hc.2]
    have zm : c < 1 → c + z ≤ 1 → z ≤ m := by
      intro h1 h2
      rw [hmdef]; unfold M
      cases mono
      · simp; linarith
      · simp only [if_true] at zM ⊢
        rw [if_neg (ne_of_lt h1)]
        split_ifs
        · exact zM
        · exact le_min zM (by linarith)
    have zm' : mono = true → b + c < 1 → z ≤ m := by
      intro h1 h2
      subst h1
      rw [hmdef]; unfold M
      have : c ≠ 1 := by intro hh; linarith [hbb.1]
      simp only [if_true] at zM ⊢
      rw [if_neg this, if_pos h2]
      exact zM
    -- what the bid `m` is worth to bidder 0
    have hm5 : (b + c ≤ 1 → ¬ m / 2 ≤ 7/2 * (1 - b - c)) ∨ 1 < b + c →
        W5 mono b c m 0 = m / 2 := by
      intro hcase
      have key : (c < 1 ∧ c + m ≤ 1) ∨ (mono = true ∧ b + c < 1) ∨ (m = 0 ∧ 1 ≤ b + c) := by
        rcases eq_or_lt_of_le hc.2 with hc1 | hc1
        · have hm0 : m = 0 ∨ (mono = true ∧ b + c < 1) := by
            rw [hmdef, hc1]; unfold M
            cases mono <;> simp
          rcases hm0 with h0 | h0
          · rcases hcase with h1 | h1
            · right; right
              refine ⟨h0, ?_⟩
              linarith [hbb.1]
            · exact Or.inr (Or.inr ⟨h0, h1.le⟩)
          · exact Or.inr (Or.inl h0)
        · cases mono
          · left
            refine ⟨hc1, ?_⟩
            rw [hmdef]; simp [M]
          · by_cases h2 : b + c < 1
            · exact Or.inr (Or.inl ⟨rfl, h2⟩)
            · left
              refine ⟨hc1, ?_⟩
              have : m ≤ 1 - c := by
                rw [hmdef]; unfold M
                rw [if_pos rfl, if_neg (ne_of_lt hc1), if_neg h2]
                exact min_le_right _ _
              linarith
      unfold W5
      rcases key with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · rw [if_pos k]; simp
      · split_ifs with h1 h2 h3
        · simp
        · linarith
        · simp
      · split_ifs <;> simp [k1] <;> linarith
    have hW : W r mono B [c, b, a] = W4 mono a b c := rfl
    have hge : m / 2 ≤ W4 mono a b c 0 ∧
        (b + c ≤ 1 → 7/2 * (1 - b - c) ≤ W4 mono a b c 0) := by
      unfold W4
      rw [← hmdef]
      by_cases h1 : b + c ≤ 1 ∧ m / 2 ≤ 7/2 * (1 - b - c)
      · rw [if_pos h1]
        exact ⟨by simpa using h1.2, fun _ => by simp⟩
      · rw [if_neg h1]
        have hv : W5 mono b c m 0 = m / 2 := by
          apply hm5
          by_cases h2 : b + c ≤ 1
          · exact Or.inl fun _ h3 => h1 ⟨h2, h3⟩
          · exact Or.inr (not_le.1 h2)
        rw [hv]
        refine ⟨le_rfl, fun h2 => ?_⟩
        exact le_of_lt (not_le.1 fun h3 => h1 ⟨h2, h3⟩)
    rw [hm, hW]
    unfold Q
    by_cases he : Ends r [c, b, a] z
    · rw [if_pos he]
      have hs := he.2
      simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
      refine le_trans ?_ (hge.2 (by linarith))
      norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff]
      linarith
    · rw [if_neg he]
      have h0 : 0 ≤ W4 mono a b c 0 := le_trans (by linarith) hge.1
      have hz2 : z ≤ m → z / 2 ≤ W4 mono a b c 0 := fun h => le_trans (by linarith) hge.1
      change W5 mono b c z 0 ≤ _
      unfold W5
      split_ifs with h1 h2 h3
      · simpa using hz2 (zm h1.1 h1.2)
      · simpa using h0
      · simpa using hz2 (zm' h2 (not_le.1 h3))
      · simpa using h0
  · -- round 5
    have hc := hb c (by simp)
    have hd := hb d (by simp)
    have hm : mover [d, c, b, a] = 1 := Fin.ext (by simp [mover])
    have hW : W r mono B [d, c, b, a] 1 = if c < 1 ∧ c + d ≤ 1 then (1 - c - d) / 2 else 0 := by
      simp only [W, W5]
      split_ifs <;> simp
    rw [hm, hW]
    unfold Q
    by_cases he : Ends r [d, c, b, a] z
    · rw [if_pos he]
      have hs := he.2
      simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
      norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff]
      split_ifs with h1
      · linarith
      · have : ¬ c < 1 := fun h => h1 ⟨h, by linarith⟩
        linarith [hd.1, not_lt.1 this]
    · rw [if_neg he]
      have h0 : (0:ℝ) ≤ if c < 1 ∧ c + d ≤ 1 then (1 - c - d) / 2 else 0 := by
        split_ifs with h1
        · linarith [h1.2]
        · exact le_rfl
      refine le_trans ?_ h0
      simp only [W, W6]
      split_ifs <;> simp <;> linarith
  · -- round 6
    have hc := hb c (by simp)
    have hd := hb d (by simp)
    have he' := hb e (by simp)
    have hm : mover [e, d, c, b, a] = 2 := Fin.ext (by simp [mover])
    have zC : z ≤ (if mono then c else 1) := by
      cases mono <;> simpa [cap, own] using zc
    have hW : W r mono B [e, d, c, b, a] = W6 mono c d e := rfl
    have hnext : W r mono B (z :: [e, d, c, b, a]) = W7 e z := rfl
    rw [hm, hW]
    unfold Q
    by_cases he : Ends r [e, d, c, b, a] z
    · rw [if_pos he]
      have hs := he.2
      simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
      have hv : pay [e, d, c, b, a] z 2 = -(5/2) * (1 - d - e) - 3 * z := by
        norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff]
        ring
      rw [hv]
      unfold W6
      split_ifs <;> simp <;> linarith
    · rw [if_neg he, hnext]
      have h7 : W7 e z 2 ≤ 0 := by
        unfold W7; split_ifs <;> simp <;> linarith
      unfold W6
      split_ifs with h1 h2 h3
      · simpa using h7
      · have hz : ¬ d + e + z ≤ 1 := by
          intro hh
          exact he ⟨by simp [rnd]; omega, by simpa [y1, y2] using hh⟩
        rw [if_pos h1] at zC
        have h4 : e + z < 1 := by linarith [not_le.1 h2]
        unfold W7
        rw [if_pos h4]
        simp
        linarith [not_le.1 hz]
      · simpa using h7
      · simpa using h7
  · -- round 7
    have he' := hb e (by simp)
    have hf := hb f (by simp)
    have hm : mover [f, e, d, c, b, a] = 0 := Fin.ext (by simp [mover])
    have hW : W r mono B [f, e, d, c, b, a] = W7 e f := rfl
    rw [hm, hW]
    unfold Q
    by_cases he : Ends r [f, e, d, c, b, a] z
    · rw [if_pos he]
      have hs := he.2
      simp only [y1, y2, List.getD_cons_zero, List.getD_cons_succ] at hs
      have hv : pay [f, e, d, c, b, a] z 0 = (1 - e - f) / 2 - 3 * z := by
        norm_num [pay, mover, rnd, y1, y2, V, Fin.ext_iff]
        ring
      rw [hv]
      unfold W7
      split_ifs <;> simp <;> linarith
    · rw [if_neg he, W_long _ _ _ _ (by simp)]
      unfold W7
      split_ifs <;> simp <;> linarith
  · -- round 8 and later
    have hl : 7 ≤ (c :: b :: a :: t).length := by simp; omega
    unfold Q
    rw [W_long _ _ _ _ hl]
    by_cases he : Ends r (c :: b :: a :: t) z
    · rw [if_pos he]
      have hs := he.2
      unfold pay
      rw [if_pos rfl]
      have hV : V (mover (c :: b :: a :: t)) ≤ 9/2 := by
        generalize mover (c :: b :: a :: t) = i
        fin_cases i <;> norm_num [V]
      have h8 : 8 ≤ rnd (c :: b :: a :: t) := by simp [rnd]; omega
      have h8' : (8:ℝ) ≤ (rnd (c :: b :: a :: t) : ℝ) := by exact_mod_cast h8
      have h5 : (5:ℝ) ≤ ((rnd (c :: b :: a :: t) - 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 5 ≤ rnd (c :: b :: a :: t) - 3)
      have p1 := mul_nonpos_of_nonneg_of_nonpos z0
        (by linarith : V (mover (c :: b :: a :: t)) - (rnd (c :: b :: a :: t) : ℝ) ≤ 0)
      have p2 := mul_nonpos_of_nonneg_of_nonpos
        (by linarith : 0 ≤ 1 - y1 (c :: b :: a :: t) - y2 (c :: b :: a :: t) - z)
        (by linarith : V (mover (c :: b :: a :: t)) - ((rnd (c :: b :: a :: t) - 3 : ℕ) : ℝ) ≤ 0)
      simp only [Pi.zero_apply]
      linarith
    · rw [if_neg he, W_long _ _ _ _ (by simp; omega)]

/-! ## Equilibrium -/

lemma reach_next {r mono h z} (H : Reach r mono h) (s : Strategy) (hs : Legal r mono s)
    (hz : z = s h) (he : ¬ Ends r h z) : Reach r mono (z :: h) := by
  subst hz
  exact .cons h _ H (hs h H).1 (hs h H).2 he

lemma play_le (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) (i : Fin 3) (s : Strategy)
    (hs : Legal r mono s) :
    ∀ (n : ℕ) (h : List ℝ), Reach r mono h → 7 ≤ n + h.length →
      play r (Function.update (fun _ => sig mono B) i s) n h i ≤ W r mono B h i := by
  intro n
  induction n with
  | zero =>
    intro h _ hn
    rw [W_long _ _ _ _ (by omega)]
    simp [play]
  | succ n ih =>
    intro h H hn
    unfold play
    by_cases hi : mover h = i
    · have e1 : Function.update (fun _ => sig mono B) i s (mover h) = s := by
        rw [hi, Function.update_self]
      rw [e1]
      have key := Q_le r hr mono B h H (s h) (hs h H).1 (hs h H).2
      unfold Q at key
      rw [hi] at key
      by_cases he : Ends r h (s h)
      · rw [if_pos he] at key ⊢; exact key
      · rw [if_neg he] at key ⊢
        exact le_trans (ih _ (reach_next H s hs rfl he) (by simp; omega)) key
    · have e1 : Function.update (fun _ => sig mono B) i s (mover h) = sig mono B := by
        rw [Function.update_of_ne hi]
      rw [e1, W_eq r hr mono B h H]
      unfold Q
      by_cases he : Ends r h (sig mono B h)
      · rw [if_pos he, if_pos he]
      · rw [if_neg he, if_neg he]
        exact ih _ (reach_next H _ (sig_legal r mono B) rfl he) (by simp; omega)

lemma play_eq (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) :
    ∀ (n : ℕ) (h : List ℝ), Reach r mono h → 7 ≤ n + h.length →
      play r (fun _ => sig mono B) n h = W r mono B h := by
  intro n
  induction n with
  | zero =>
    intro h _ hn
    rw [W_long _ _ _ _ (by omega)]
    rfl
  | succ n ih =>
    intro h H hn
    unfold play
    rw [W_eq r hr mono B h H]
    unfold Q
    by_cases he : Ends r h (sig mono B h)
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg he]
      exact ih _ (reach_next H _ (sig_legal r mono B) rfl he) (by simp; omega)

theorem sig_isSPE (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) (L : ℕ) (hL : 7 ≤ L) :
    IsSPE r mono L (fun _ => sig mono B) := by
  refine ⟨fun _ => sig_legal r mono B, fun h H i s hs => ?_⟩
  have hn : 7 ≤ (L - h.length) + h.length := by omega
  rw [play_eq r hr mono B _ h H hn]
  exact play_le r hr mono B i s hs _ h H hn

/-- Payoffs of the whole game: A gives (1/2, 3/7, 0), B gives (7/2, 0, 0). -/
lemma outcome (r : ℕ) (hr : r = 2 ∨ r = 3) (mono B : Bool) (L : ℕ) (hL : 7 ≤ L) :
    play r (fun _ => sig mono B) L [] = if B then ![7/2, 0, 0] else ![1/2, 3/7, 0] := by
  rw [play_eq r hr mono B L [] .nil (by simpa using hL), W_nil r hr]

/-- **Three bidders: subgame-perfect equilibrium is not unique.** In both games (`mono`), with the
auction allowed to end from round 2 or only from round 3 (`r`), for every last round `L ≥ 7`: there
are two subgame-perfect equilibria in which bidder 0 opens with the whole unit, bidder 1 answers
with different quantities (6/7 and 0), and the payoffs are (1/2, 3/7, 0) and (7/2, 0, 0). -/
theorem ascending_auction_three_bidders_not_unique
    (mono : Bool) (r : ℕ) (hr : r = 2 ∨ r = 3) (L : ℕ) (hL : 7 ≤ L) :
    ∃ σ τ : Fin 3 → Strategy, IsSPE r mono L σ ∧ IsSPE r mono L τ ∧
      σ 0 [] = 1 ∧ τ 0 [] = 1 ∧ σ 1 [1] = 6/7 ∧ τ 1 [1] = 0 ∧
      play r σ L [] = ![1/2, 3/7, 0] ∧ play r τ L [] = ![7/2, 0, 0] := by
  refine ⟨fun _ => sig mono false, fun _ => sig mono true, sig_isSPE r hr mono false L hL,
    sig_isSPE r hr mono true L hL, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · cases mono <;> norm_num [sig]
  · simp [sig]
  · simpa using outcome r hr mono false L hL
  · simpa using outcome r hr mono true L hL

/-- The values are generic with respect to the price grid, and each pair satisfies the two-bidder
inequalities of the paper's Assumption 1. -/
theorem values_generic : V 0 > V 1 ∧ V 1 > V 2 ∧ (∀ i, ∀ t : ℕ, V i ≠ t) := by
  refine ⟨by norm_num [V], by norm_num [V], fun i t h => ?_⟩
  have key : ∀ k : ℕ, (2 * k + 1 : ℝ) / 2 ≠ t := by
    intro k h'
    have : 2 * k + 1 = 2 * t := by exact_mod_cast (by linarith : (2 * k + 1 : ℝ) = 2 * t)
    omega
  fin_cases i
  · exact key 4 (by norm_num [V] at h ⊢; linarith)
  · exact key 2 (by norm_num [V] at h ⊢; linarith)
  · exact key 0 (by norm_num [V] at h ⊢; linarith)

end AscendingAuction

#print axioms AscendingAuction.ascending_auction_three_bidders_not_unique
