/-
Ausubel and Schwartz, "The Ascending Auction Paradox" (working paper, 5 July 1999), Section 7:
"We conjecture that, in our framework, the uniqueness result does generalize to more than two bidders."

Checked here, with the increment small in the sense of the paper's Assumption 1 carried over to three
bidders: values 17/2, 13/2, 7/2, reserve 0, increment 1, one divisible unit, quantity restrictions 1,
Unconstrained Eligibility Game, every last round L ≥ 10. Two subgame-perfect equilibria with payoffs
(61/14, 8/5, 2/9) and (9/2, 9/5, 0).
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace AscendingAuctionFine

/-! ## The game

A history is the list of bids made so far, the latest first. Round `t = length + 1`; the price of round
`t` is `t`. Bidders 0, 1, 2 (the paper's order) bid cyclically. `a` is the standing bid made two
rounds ago and `b` the one made one round ago (the restriction 1 if there is none). -/

/-- Constant marginal values of the three bidders. -/
noncomputable def V : Fin 3 → ℝ := ![17/2, 13/2, 7/2]

/-- Who bids in round `t`. -/
def mv (t : ℕ) : Fin 3 := ⟨(t - 1) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The bid `z` ends the auction: total demand is at most the unit, from round `r` on.
`r = 3`: no end before all three have bid. `r = 2`: the end is possible already in round 2. -/
def Ends (r t : ℕ) (a b z : ℝ) : Prop := r ≤ t ∧ a + b + z ≤ 1

noncomputable instance (r t a b z) : Decidable (Ends r t a b z) := Classical.propDecidable _

/-- Payoffs when the bid `z` ends the auction in round `t`. The mover wins `z` at price `t` and the
rest of the unit at the price of her previous bid, `t - 3` (the reserve 0 if she had none); the two
others win their standing bids at the prices at which they made them. -/
noncomputable def pay (t : ℕ) (a b z : ℝ) (j : Fin 3) : ℝ :=
  if j = mv t then z * (V j - (t : ℝ)) + (1 - a - b - z) * (V j - ((t - 3 : ℕ) : ℝ))
  else if j = mv t + 1 then a * (V j - ((t - 2 : ℕ) : ℝ))
  else b * (V j - ((t - 1 : ℕ) : ℝ))

def y2 (h : List ℝ) : ℝ := h.getD 0 1
def y1 (h : List ℝ) : ℝ := h.getD 1 1

/-- A strategy of one bidder: a bid after every history. -/
abbrev Strategy := List ℝ → ℝ

/-- Payoffs from history `h` if at most `n` more rounds are played (nothing is awarded if the
auction has not ended by then). -/
noncomputable def play (r : ℕ) (σ : Fin 3 → Strategy) : ℕ → List ℝ → Fin 3 → ℝ
  | 0, _ => fun _ => 0
  | n + 1, h =>
      let z := σ (mv (h.length + 1)) h
      if Ends r (h.length + 1) (y1 h) (y2 h) z then pay (h.length + 1) (y1 h) (y2 h) z
      else play r σ n (z :: h)

/-- Histories that can occur: bids between 0 and the restriction 1, and the auction has not ended.
These are the subgames. -/
inductive Reach (r : ℕ) : List ℝ → Prop
  | nil : Reach r []
  | cons (h : List ℝ) (z : ℝ) : Reach r h → 0 ≤ z → z ≤ 1 →
      ¬ Ends r (h.length + 1) (y1 h) (y2 h) z → Reach r (z :: h)

/-- A strategy obeys the rules in every subgame. -/
def Legal (r : ℕ) (s : Strategy) : Prop := ∀ h, Reach r h → 0 ≤ s h ∧ s h ≤ 1

/-- Subgame-perfect equilibrium of the Unconstrained Eligibility Game with last round `L`. -/
def IsSPE (r L : ℕ) (σ : Fin 3 → Strategy) : Prop :=
  (∀ i, Legal r (σ i)) ∧
  ∀ h, Reach r h → ∀ (i : Fin 3) (s : Strategy), Legal r s →
    play r (Function.update σ i s) (L - h.length) h i ≤ play r σ (L - h.length) h i

/-! ## The two profiles (`B = false` is A), as functions of round and the two standing bids -/

noncomputable def sg (B : Bool) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, _ => if B then 1 else 61/105
  | 2, _, b => if B then (if b ≤ 3/5 then 1 - b else 2/5)
      else (if b ≤ 61/105 then 59/63 - b else 16/45)
  | 3, a, b =>
      if B then
        (if b ≤ 2/5 then (if a ≤ (33 - 30 * b) / 35 then 0 else 2/5 - b)
         else (if a + b ≤ 1 then 0 else 1))
      else (if b ≤ 16/45 then (if (4/5 - b) / 2 ≤ 7/2 * (1 - a - b) then 0 else 4/5 - b)
            else (if 2/9 ≤ 7/2 * (1 - a - b) then 0 else 4/9))
  | 4, a, b =>
      if B then (if a + b ≤ 2/5 then 0 else 1)
      else (if b ≤ 4/9 then (if 7/2 - 9/2 * b ≤ 15/2 * (1 - a - b) then 0 else 7/9 - b)
            else (if 3/2 ≤ 15/2 * (1 - a - b) then 0 else 1/3))
  | 5, a, b =>
      if B then (if 3 * a ≤ 2 * (1 - b) then 0 else 1 - b)
      else (if b ≤ 1/3 then (if 1 - b ≤ 3 * (1 - a - b) then 0 else 1 - b)
            else (if 2/3 ≤ 3 * (1 - a - b) then 0 else 2/3))
  | 6, a, b => if B then (if a + b ≤ 1 then 0 else 1) else 0
  | 7, a, b =>
      if B then (if a + b ≤ 2/3 then 0 else 1)
      else (if 3 * a ≤ 2 * (1 - b) then 0 else 1 - b)
  | 8, a, b => if B then 0 else (if a + b ≤ 1 then 0 else 1)
  | 9, a, b => if B then (if a + b < 1 then 1 else 0) else 1
  | 10, a, b => if a + b < 1 then 0 else 1
  | _, _, _ => 1

/-! ## Values of the profiles (to bidders 0, 1, 2) -/

noncomputable def W (B : Bool) : ℕ → ℝ → ℝ → Fin 3 → ℝ
  | 0, _, _ => 0
  | 1, _, _ => if B then ![9/2, 9/5, 0] else ![61/14, 8/5, 2/9]
  | 2, _, b =>
      if B then (if b ≤ 3/5 then ![15/2 * b, 9/2 * (1 - b), 0] else ![9/2, 9/5, 0])
      else (if b ≤ 61/105 then ![15/2 * b, 9/2 * (59/63 - b), 2/9] else ![3/2, 8/5, 2/9])
  | 3, a, b =>
      if B then
        (if b ≤ 2/5 then
          (if a ≤ (33 - 30 * b) / 35 then ![15/2 * a, 9/2 * b, 7/2 * (1 - a - b)]
           else ![9/2, 9/2 * b, (2/5 - b) / 2])
         else (if a + b ≤ 1 then ![15/2 * a, 9/2 * b, 7/2 * (1 - a - b)] else ![9/2, 0, 0]))
      else
        (if b ≤ 16/45 then
          (if (4/5 - b) / 2 ≤ 7/2 * (1 - a - b) then ![15/2 * a, 9/2 * b, 7/2 * (1 - a - b)]
           else ![3/2, 9/2 * b, (4/5 - b) / 2])
         else (if 2/9 ≤ 7/2 * (1 - a - b) then ![15/2 * a, 9/2 * b, 7/2 * (1 - a - b)]
           else ![3/2, 1, 2/9]))
  | 4, a, b =>
      if B then
        (if a + b ≤ 2/5 then ![15/2 * (1 - a - b), 9/2 * a, b / 2] else ![9/2, 0, 0])
      else
        (if b ≤ 4/9 then
          (if 7/2 - 9/2 * b ≤ 15/2 * (1 - a - b) then ![15/2 * (1 - a - b), 9/2 * a, b / 2]
           else ![7/2 - 9/2 * b, 1, b / 2])
         else (if 3/2 ≤ 15/2 * (1 - a - b) then ![15/2 * (1 - a - b), 9/2 * a, b / 2]
           else ![3/2, 1, 0]))
  | 5, a, b =>
      if B then
        (if 3 * a ≤ 2 * (1 - b) then ![9/2 * b, 9/2 * (1 - a - b), a / 2]
         else ![9/2 * b, 3/2 * (1 - b), 0])
      else
        (if b ≤ 1/3 then
          (if 1 - b ≤ 3 * (1 - a - b) then ![9/2 * b, 9/2 * (1 - a - b), a / 2]
           else ![9/2 * b, 3/2 * (1 - b), 0])
         else (if 2/3 ≤ 3 * (1 - a - b) then ![9/2 * b, 9/2 * (1 - a - b), a / 2]
           else ![3/2, 1, 0]))
  | 6, a, b =>
      if a + b ≤ 1 then ![9/2 * a, 3/2 * b, (1 - a - b) / 2]
      else if B then ![3/2, 0, 0]
      else (if b ≤ 2/3 then ![9/2 * (1 - b), 3/2 * b, 0] else ![3/2, 0, 0])
  | 7, a, b =>
      if B then
        (if a + b ≤ 2/3 then ![9/2 * (1 - a - b), 3/2 * a, -(5/2) * b] else ![3/2, 0, 0])
      else
        (if 3 * a ≤ 2 * (1 - b) then ![9/2 * (1 - a - b), 3/2 * a, -(5/2) * b]
         else ![3/2 * (1 - b), 0, -(5/2) * b])
  | 8, a, b =>
      if a + b ≤ 1 then ![3/2 * b, 3/2 * (1 - a - b), -(5/2) * a]
      else if B then (if b < 1 then 0 else ![3/2, 0, 0]) else 0
  | 9, a, b =>
      if B then
        (if a + b < 1 then 0
         else if a + b ≤ 1 ∨ b < 1 then ![3/2 * (1 - b), -(3/2) * b, 0] else 0)
      else 0
  | 10, a, b =>
      if a + b < 1 then ![3/2 * (1 - a - b), -(3/2) * a, -(11/2) * b] else 0
  | _, _, _ => 0

/-! ## One step

`st` holds in every subgame: bids lie in [0, 1], and from round 4 on the two standing bids are not
both zero. -/

structure St (t : ℕ) (a b : ℝ) : Prop where
  pos : 1 ≤ t
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  r1 : t = 1 → a = 1 ∧ b = 1
  r2 : t = 2 → a = 1
  sum : 4 ≤ t → 0 < a + b

lemma sg_legal (B : Bool) {t a b} (h : St t a b) : 0 ≤ sg B t a b ∧ sg B t a b ≤ 1 := by
  obtain ⟨p, a0, a1, b0, b1, -, -, -⟩ := h
  unfold sg
  split <;> (try split_ifs) <;> constructor <;> linarith

lemma W_long (B : Bool) (t : ℕ) (a b : ℝ) (h : 11 ≤ t) : W B t a b = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 11 := ⟨t - 11, by omega⟩
  rfl

lemma sg_long (B : Bool) (t : ℕ) (a b : ℝ) (h : 11 ≤ t) : sg B t a b = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 11 := ⟨t - 11, by omega⟩
  rfl

/-- One bid `z` in round `t`, then the profile. -/
noncomputable def Q (r : ℕ) (B : Bool) (t : ℕ) (a b z : ℝ) : Fin 3 → ℝ :=
  if Ends r t a b z then pay t a b z else W B (t + 1) b z

lemma Q_end {r B t a b z} (h1 : r ≤ t) (h2 : a + b + z ≤ 1) : Q r B t a b z = pay t a b z :=
  if_pos ⟨h1, h2⟩

lemma Q_go {r B t a b z} (h : 1 < a + b + z) : Q r B t a b z = W B (t + 1) b z :=
  if_neg fun e => absurd e.2 (not_le.2 h)

/-! The value is what the profile's own bid gives (`eqT`), and no bid gives the mover more
(`leT`). One pair of lemmas per round. -/

syntax "vec" : tactic
macro_rules
  | `(tactic| vec) => `(tactic|
      (funext j; fin_cases j <;> norm_num [pay, mv, V, Fin.ext_iff] <;> linarith))

lemma eq3 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 3 a b) :
    W B 3 a b = Q r B 3 a b (sg B 3 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  clear hs
  have hE : ∀ z, Ends r 3 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le3 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 3 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 3 a b z (mv 3) ≤ W B 3 a b (mv 3) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  clear hs
  have hE : Ends r 3 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 3 = 2 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq4 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 4 a b) :
    W B 4 a b = Q r B 4 a b (sg B 4 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : ∀ z, Ends r 4 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le4 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 4 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 4 a b z (mv 4) ≤ W B 4 a b (mv 4) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : Ends r 4 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 4 = 0 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq5 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 5 a b) :
    W B 5 a b = Q r B 5 a b (sg B 5 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : ∀ z, Ends r 5 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le5 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 5 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 5 a b z (mv 5) ≤ W B 5 a b (mv 5) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : Ends r 5 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 5 = 1 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq6 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 6 a b) :
    W B 6 a b = Q r B 6 a b (sg B 6 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : ∀ z, Ends r 6 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le6 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 6 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 6 a b z (mv 6) ≤ W B 6 a b (mv 6) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : Ends r 6 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 6 = 2 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq7 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 7 a b) :
    W B 7 a b = Q r B 7 a b (sg B 7 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : ∀ z, Ends r 7 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le7 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 7 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 7 a b z (mv 7) ≤ W B 7 a b (mv 7) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : Ends r 7 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 7 = 0 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq8 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 8 a b) :
    W B 8 a b = Q r B 8 a b (sg B 8 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : ∀ z, Ends r 8 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le8 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 8 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 8 a b z (mv 8) ≤ W B 8 a b (mv 8) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : Ends r 8 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 8 = 1 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq9 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 9 a b) :
    W B 9 a b = Q r B 9 a b (sg B 9 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : ∀ z, Ends r 9 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le9 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 9 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 9 a b z (mv 9) ≤ W B 9 a b (mv 9) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : Ends r 9 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 9 = 2 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq10 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b : ℝ) (h : St 10 a b) :
    W B 10 a b = Q r B 10 a b (sg B 10 a b) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : ∀ z, Ends r 10 a b z ↔ a + b + z ≤ 1 := fun z =>
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  cases B <;> simp only [Q, hE, W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;> (try rfl) <;>
    first
    | vec
    | (exfalso; linarith)
    | (exfalso; rcases ‹_ ∨ _› with h | h <;> linarith)

lemma le10 (r : ℕ) (hr : r ≤ 3) (B : Bool) (a b z : ℝ) (h : St 10 a b) (z0 : 0 ≤ z)
    (z1 : z ≤ 1) : Q r B 10 a b z (mv 10) ≤ W B 10 a b (mv 10) := by
  obtain ⟨-, a0, a1, b0, b1, -, -, hs⟩ := h
  have hs := hs (by norm_num)
  have hE : Ends r 10 a b z ↔ a + b + z ≤ 1 :=
    ⟨And.right, fun h => ⟨by omega, h⟩⟩
  have hm : mv 10 = 0 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try simp only [not_or] at *) <;>
    norm_num [pay, mv, V, Fin.ext_iff] <;> (try linarith)

lemma eq1 (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (a b : ℝ) :
    W B 1 a b = Q r B 1 a b (sg B 1 a b) := by
  have hE : ∀ z, ¬ Ends r 1 a b z := fun z h => by have := h.1; omega
  cases B <;> simp only [Q, if_neg (hE _), W, sg, Bool.false_eq_true, if_true, if_false,
    Nat.reduceAdd] <;> norm_num

lemma le1 (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (a b z : ℝ) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    Q r B 1 a b z (mv 1) ≤ W B 1 a b (mv 1) := by
  have hE : ¬ Ends r 1 a b z := fun h => by have := h.1; omega
  have hm : mv 1 = 0 := Fin.ext (by norm_num [mv])
  rw [hm]
  cases B <;> simp only [Q, if_neg hE, W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> norm_num <;> (try linarith)

lemma eq2 (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    W B 2 1 b = Q r B 2 1 b (sg B 2 1 b) := by
  have hz : 0 < b + sg B 2 1 b := by
    cases B <;> simp only [sg, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> linarith
  have hE : ¬ Ends r 2 1 b (sg B 2 1 b) := fun h => by have := h.2; linarith
  unfold Q
  rw [if_neg hE]
  cases B <;> simp only [W, sg, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
    split_ifs <;> (try rfl) <;>
    first
    | (congr 1 <;> (try ring_nf) <;> done)
    | vec
    | (exfalso; linarith)

lemma le2 (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (b z : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) : Q r B 2 1 b z (mv 2) ≤ W B 2 1 b (mv 2) := by
  have hm : mv 2 = 1 := Fin.ext (by norm_num [mv])
  rw [hm]
  have h0 : 0 ≤ W B 2 1 b 1 := by
    cases B <;> simp only [W, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;>
      norm_num <;> linarith
  unfold Q
  by_cases he : Ends r 2 1 b z
  · rw [if_pos he]
    have h2 := he.2
    have hz : z = 0 := by linarith
    have hb : b = 0 := by linarith
    refine le_trans (le_of_eq ?_) h0
    subst hz hb
    norm_num [pay, mv, Fin.ext_iff]
  · rw [if_neg he]
    cases B <;> simp only [W, Bool.false_eq_true, if_true, if_false, Nat.reduceAdd] <;>
      split_ifs <;> norm_num <;> (try linarith)

lemma eq_long (r : ℕ) (B : Bool) (t : ℕ) (a b : ℝ) (ht : 11 ≤ t) (h : St t a b) :
    W B t a b = Q r B t a b (sg B t a b) := by
  have hs := h.sum (by omega)
  rw [sg_long B t a b ht, W_long B t a b ht]
  unfold Q
  have hE : ¬ Ends r t a b 1 := fun e => by have := e.2; linarith
  rw [if_neg hE, W_long B _ _ _ (by omega)]

lemma le_long (r : ℕ) (B : Bool) (t : ℕ) (a b z : ℝ) (ht : 11 ≤ t) (h : St t a b) (z0 : 0 ≤ z) :
    Q r B t a b z (mv t) ≤ W B t a b (mv t) := by
  rw [W_long B t a b ht]
  unfold Q
  by_cases he : Ends r t a b z
  · rw [if_pos he]
    have h2 := he.2
    have hV : V (mv t) ≤ ((t - 3 : ℕ) : ℝ) := by
      by_cases h11 : t = 11
      · subst h11
        have hm : mv 11 = 1 := Fin.ext (by norm_num [mv])
        rw [hm]; norm_num [V]
      · have h9 : (9:ℝ) ≤ ((t - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ t - 3)
        have : V (mv t) ≤ 17/2 := by
          generalize mv t = i
          fin_cases i <;> norm_num [V]
        linarith
    have htt : ((t - 3 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 3
    unfold pay
    rw [if_pos rfl]
    have p1 := mul_nonpos_of_nonneg_of_nonpos z0 (by linarith : V (mv t) - (t:ℝ) ≤ 0)
    have p2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - a - b - z)
      (by linarith : V (mv t) - ((t - 3 : ℕ) : ℝ) ≤ 0)
    simp only [Pi.zero_apply]
    linarith
  · rw [if_neg he, W_long B _ _ _ (by omega)]

lemma step_eq (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (t : ℕ) (a b : ℝ) (h : St t a b) :
    W B t a b = Q r B t a b (sg B t a b) := by
  have hr3 : r ≤ 3 := by omega
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
      t = 10 ∨ 11 ≤ t by have := h.pos; omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht
  · exact eq1 r hr B a b
  · obtain rfl := h.r2 rfl
    exact eq2 r hr B b h.b0 h.b1
  · exact eq3 r hr3 B a b h
  · exact eq4 r hr3 B a b h
  · exact eq5 r hr3 B a b h
  · exact eq6 r hr3 B a b h
  · exact eq7 r hr3 B a b h
  · exact eq8 r hr3 B a b h
  · exact eq9 r hr3 B a b h
  · exact eq10 r hr3 B a b h
  · exact eq_long r B t a b ht h

lemma step_le (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (t : ℕ) (a b z : ℝ) (h : St t a b)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) : Q r B t a b z (mv t) ≤ W B t a b (mv t) := by
  have hr3 : r ≤ 3 := by omega
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
      t = 10 ∨ 11 ≤ t by have := h.pos; omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ht
  · exact le1 r hr B a b z z0 z1
  · obtain rfl := h.r2 rfl
    exact le2 r hr B b z h.b0 h.b1 z0 z1
  · exact le3 r hr3 B a b z h z0 z1
  · exact le4 r hr3 B a b z h z0 z1
  · exact le5 r hr3 B a b z h z0 z1
  · exact le6 r hr3 B a b z h z0 z1
  · exact le7 r hr3 B a b z h z0 z1
  · exact le8 r hr3 B a b z h z0 z1
  · exact le9 r hr3 B a b z h z0 z1
  · exact le10 r hr3 B a b z h z0 z1
  · exact le_long r B t a b z ht h z0

/-! ## From one step to the whole game -/

/-- The profile as strategies: every bidder bids by round and standing bids. -/
noncomputable def sig (B : Bool) : Strategy := fun h => sg B (h.length + 1) (y1 h) (y2 h)

/-- Value of the profile after history `h`. -/
noncomputable def WH (B : Bool) (h : List ℝ) : Fin 3 → ℝ := W B (h.length + 1) (y1 h) (y2 h)

lemma st_of_reach {r : ℕ} (hr : r = 2 ∨ r = 3) {h : List ℝ} (H : Reach r h) :
    St (h.length + 1) (y1 h) (y2 h) := by
  induction H with
  | nil => constructor <;> simp [y1, y2]
  | cons h z _ z0 z1 he ih =>
    have e1 : y1 (z :: h) = y2 h := by simp [y1, y2]
    have e2 : y2 (z :: h) = z := by simp [y2]
    rw [e1, e2, List.length_cons]
    refine ⟨by omega, ih.b0, ih.b1, z0, z1, by omega, ?_, ?_⟩
    · intro h2
      have : h = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; simp [y2]
    · intro h4
      have : ¬ y1 h + y2 h + z ≤ 1 := fun x => he ⟨by omega, x⟩
      linarith [ih.a1]

lemma WH_cons (B : Bool) (h : List ℝ) (z : ℝ) : WH B (z :: h) = W B (h.length + 1 + 1) (y2 h) z := by
  simp [WH, y1, y2]

lemma WH_long (B : Bool) (h : List ℝ) (hl : 10 ≤ h.length) : WH B h = 0 :=
  W_long B _ _ _ (by omega)

lemma sig_legal {r : ℕ} (hr : r = 2 ∨ r = 3) (B : Bool) : Legal r (sig B) :=
  fun _ H => sg_legal B (st_of_reach hr H)

lemma WH_eq (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (h : List ℝ) (H : Reach r h) :
    WH B h = if Ends r (h.length + 1) (y1 h) (y2 h) (sig B h) then
      pay (h.length + 1) (y1 h) (y2 h) (sig B h)
    else WH B (sig B h :: h) := by
  rw [WH_cons]
  exact step_eq r hr B _ _ _ (st_of_reach hr H)

lemma play_le (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (i : Fin 3) (s : Strategy)
    (hs : Legal r s) :
    ∀ (n : ℕ) (h : List ℝ), Reach r h → 10 ≤ n + h.length →
      play r (Function.update (fun _ => sig B) i s) n h i ≤ WH B h i := by
  intro n
  induction n with
  | zero =>
    intro h _ hn
    rw [WH_long _ _ (by omega)]
    simp [play]
  | succ n ih =>
    intro h H hn
    have hst := st_of_reach hr H
    unfold play
    by_cases hi : mv (h.length + 1) = i
    · have e1 : Function.update (fun _ => sig B) i s (mv (h.length + 1)) = s := by
        rw [hi, Function.update_self]
      simp only [e1]
      have key := step_le r hr B _ _ _ (s h) hst (hs h H).1 (hs h H).2
      unfold Q at key
      rw [hi] at key
      by_cases he : Ends r (h.length + 1) (y1 h) (y2 h) (s h)
      · rw [if_pos he] at key ⊢; exact key
      · rw [if_neg he] at key ⊢
        refine le_trans (ih _ (.cons h _ H (hs h H).1 (hs h H).2 he) (by simp; omega)) ?_
        rw [WH_cons]; exact key
    · have e1 : Function.update (fun _ => sig B) i s (mv (h.length + 1)) = sig B := by
        rw [Function.update_of_ne hi]
      simp only [e1]
      have hl := sig_legal hr B h H
      rw [WH_eq r hr B h H]
      by_cases he : Ends r (h.length + 1) (y1 h) (y2 h) (sig B h)
      · rw [if_pos he, if_pos he]
      · rw [if_neg he, if_neg he]
        exact ih _ (.cons h _ H hl.1 hl.2 he) (by simp; omega)

lemma play_eq (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) :
    ∀ (n : ℕ) (h : List ℝ), Reach r h → 10 ≤ n + h.length →
      play r (fun _ => sig B) n h = WH B h := by
  intro n
  induction n with
  | zero =>
    intro h _ hn
    rw [WH_long _ _ (by omega)]
    rfl
  | succ n ih =>
    intro h H hn
    have hl := sig_legal hr B h H
    unfold play
    rw [WH_eq r hr B h H]
    by_cases he : Ends r (h.length + 1) (y1 h) (y2 h) (sig B h)
    · simp only [if_pos he]
    · simp only [if_neg he]
      exact ih _ (.cons h _ H hl.1 hl.2 he) (by simp; omega)

theorem sig_isSPE (r : ℕ) (hr : r = 2 ∨ r = 3) (B : Bool) (L : ℕ) (hL : 10 ≤ L) :
    IsSPE r L (fun _ => sig B) := by
  refine ⟨fun _ => sig_legal hr B, fun h H i s hs => ?_⟩
  have hn : 10 ≤ (L - h.length) + h.length := by omega
  rw [play_eq r hr B _ h H hn]
  exact play_le r hr B i s hs _ h H hn

/-- **Three bidders, small increment: subgame-perfect equilibrium is not unique.** In the
Unconstrained Eligibility Game, whether the auction may end from round 2 or only from round 3 (`r`),
for every last round `L ≥ 10`: two subgame-perfect equilibria, with opening bids 61/105 and 1 and
payoffs (61/14, 8/5, 2/9) and (9/2, 9/5, 0). -/
theorem three_bidders_not_unique_small_increment (r : ℕ) (hr : r = 2 ∨ r = 3) (L : ℕ)
    (hL : 10 ≤ L) :
    ∃ σ τ : Fin 3 → Strategy, IsSPE r L σ ∧ IsSPE r L τ ∧ σ 0 [] = 61/105 ∧ τ 0 [] = 1 ∧
      play r σ L [] = ![61/14, 8/5, 2/9] ∧ play r τ L [] = ![9/2, 9/5, 0] := by
  refine ⟨fun _ => sig false, fun _ => sig true, sig_isSPE r hr false L hL,
    sig_isSPE r hr true L hL, by simp [sig, sg], by simp [sig, sg], ?_, ?_⟩
  · rw [play_eq r hr false L [] .nil (by simpa using hL)]
    simp [WH, W]
  · rw [play_eq r hr true L [] .nil (by simpa using hL)]
    simp [WH, W]

/-- Assumption 1 of the paper carried over to three bidders: for every pair of bidders there is a
round `S` in which the lower one moves, with `P_S < V_low < P_(S+3) < V_high`. -/
theorem small_increment :
    (mv 5 = 1 ∧ (5:ℝ) < V 1 ∧ V 1 < 8 ∧ (8:ℝ) < V 0) ∧
    (mv 3 = 2 ∧ (3:ℝ) < V 2 ∧ V 2 < 6 ∧ (6:ℝ) < V 1) ∧
    (mv 3 = 2 ∧ (3:ℝ) < V 2 ∧ V 2 < 6 ∧ (6:ℝ) < V 0) := by
  have m5 : mv 5 = 1 := Fin.ext (by norm_num [mv])
  have m3 : mv 3 = 2 := Fin.ext (by norm_num [mv])
  norm_num [m5, m3, V]

end AscendingAuctionFine

#print axioms AscendingAuctionFine.three_bidders_not_unique_small_increment
