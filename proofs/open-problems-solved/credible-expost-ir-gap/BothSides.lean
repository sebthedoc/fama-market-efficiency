import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Credibility and ex post participation: one example for two readings

J. Tucker-Foltz and R. Zeckhauser, "Cheap Talk in Bilateral Trade" (arXiv 2606.01250v1, 31 May 2026),
footnote 3: "we do not know if the combination of credibility and ex post IR constraints can reduce the
seller's optimal utility relative to their commitment profit. Computational experiments failed to find
any such examples."

This file covers two readings of "ex post IR": it protects both sides, or it protects the buyer only.
Two goods; two equally likely buyer types with values (3, 7) and (7, 4); two equally likely seller types
with costs (2, 5) and (1, 6). With commitment the seller earns 33/8 while neither side ever ends with a
loss (`commitment_both`). No credible protocol in which the buyer never ends with a loss gives her more
than 65/16, whether or not she is protected too (`credible_le`). `gap_both` and `gap_buyer` state the two
readings; `bound_reached` shows that 65/16 is attained.
The reading in which the seller alone is protected is not treated here.

The definition of a protocol is that of `Main.lean`. The example was found by another reader of that file.
-/

open Finset
namespace CredibleBothSides
noncomputable section

/-- Shares (or chances) of the two goods, and what the buyer pays. -/
structure Outcome where
  x : Fin 2 → ℝ
  p : ℝ
  hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1

/-- Values of the buyer types and costs of the seller types, for goods 0 and 1. -/
def v : Fin 2 → Fin 2 → ℝ := ![![3, 7], ![7, 4]]
def c : Fin 2 → Fin 2 → ℝ := ![![2, 5], ![1, 6]]

def buyerU (i : Fin 2) (o : Outcome) : ℝ := o.x 0 * v i 0 + o.x 1 * v i 1 - o.p
def sellerU (k : Fin 2) (o : Outcome) : ℝ := o.p - (o.x 0 * c k 0 + o.x 1 * c k 1)

/-- Any finite protocol between the two, however many rounds it has, written by its strategies: `B` are
the buyer's complete plans, `D` the seller's, `Ω` the draws of chance (also those of mixed plans), `out`
what happens. `b i` and `s k` are the plans that the protocol prescribes to buyer type `i` and seller
type `k`. -/
structure Protocol where
  B : Type
  D : Type
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum : ∑ ω, w ω = 1
  out : B → D → Ω → Outcome
  b : Fin 2 → B
  s : Fin 2 → D

attribute [instance] Protocol.fin

/-- Expectation over the draws of chance. -/
def Protocol.E (P : Protocol) (f : P.Ω → ℝ) : ℝ := ∑ ω, P.w ω * f ω

/-- Expected payoff of buyer type `i` with the plan `β`, when the seller, whose type the buyer does not
know, keeps to the protocol. -/
def Protocol.buyerEU (P : Protocol) (i : Fin 2) (β : P.B) : ℝ :=
  ∑ k, (1 / 2 : ℝ) * P.E fun ω => buyerU i (P.out β (P.s k) ω)

/-- Expected payoff of seller type `k` with the plan `δ`, when the buyer keeps to the protocol. -/
def Protocol.sellerEU (P : Protocol) (k : Fin 2) (δ : P.D) : ℝ :=
  ∑ i, (1 / 2 : ℝ) * P.E fun ω => sellerU k (P.out (P.b i) δ ω)

/-- The buyer's plan is a best one for each type. -/
def Protocol.BuyerIC (P : Protocol) : Prop := ∀ i β, P.buyerEU i β ≤ P.buyerEU i (P.b i)

/-- Ex post participation: the buyer never ends with a loss. -/
def Protocol.ExPostIR (P : Protocol) : Prop :=
  ∀ i k ω, 0 < P.w ω → 0 ≤ buyerU i (P.out (P.b i) (P.s k) ω)

/-- Ex post participation of the seller: she never ends with a loss either. -/
def Protocol.SellerExPostIR (P : Protocol) : Prop :=
  ∀ i k ω, 0 < P.w ω → 0 ≤ sellerU k (P.out (P.b i) (P.s k) ω)

/-- Credibility, in its weakest meaning: no seller type gains by playing, from beginning to end, the plan
of the other type. The buyer cannot detect that, since the seller's type is not seen. Every stronger
meaning, in which more deviations go undetected, implies this one. -/
def Protocol.Credible (P : Protocol) : Prop := ∀ k h, P.sellerEU k (P.s h) ≤ P.sellerEU k (P.s k)

/-- The seller's expected profit. -/
def Protocol.profit (P : Protocol) : ℝ := ∑ k, (1 / 2 : ℝ) * P.sellerEU k (P.s k)

lemma Protocol.E_nonneg (P : Protocol) (f : P.Ω → ℝ) (h : ∀ ω, 0 < P.w ω → 0 ≤ f ω) : 0 ≤ P.E f := by
  refine sum_nonneg fun ω _ => ?_
  rcases (P.w_nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  · exact mul_nonneg h0.le (h ω h0)

lemma Protocol.E_le_one (P : Protocol) (f : P.Ω → ℝ) (h : ∀ ω, f ω ≤ 1) : P.E f ≤ 1 := by
  rw [← P.w_sum]
  exact sum_le_sum fun ω _ => mul_le_of_le_one_right (P.w_nonneg ω) (h ω)

lemma Protocol.E_buyer (P : Protocol) (i : Fin 2) (o : P.Ω → Outcome) :
    P.E (fun ω => buyerU i (o ω)) = P.E (fun ω => (o ω).x 0) * v i 0 + P.E (fun ω => (o ω).x 1) * v i 1
      - P.E fun ω => (o ω).p := by
  simp only [Protocol.E, buyerU, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

lemma Protocol.E_seller (P : Protocol) (k : Fin 2) (o : P.Ω → Outcome) :
    P.E (fun ω => sellerU k (o ω)) = (P.E fun ω => (o ω).p) - (P.E (fun ω => (o ω).x 0) * c k 0
      + P.E (fun ω => (o ω).x 1) * c k 1) := by
  simp only [Protocol.E, sellerU, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

/-- **Upper bound.** In every finite protocol that is credible, in which the buyer's plan is a best one
and the buyer never ends with a loss, the seller's expected profit is at most `65/16`.
The seller need not be protected for this. -/
theorem credible_le (P : Protocol) (hB : P.BuyerIC) (hIR : P.ExPostIR) (hC : P.Credible) :
    P.profit ≤ 65 / 16 := by
  -- expected shares and payments, by buyer type and seller type
  let X : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i k j => P.E fun ω => (P.out (P.b i) (P.s k) ω).x j
  let T : Fin 2 → Fin 2 → ℝ := fun i k => P.E fun ω => (P.out (P.b i) (P.s k) ω).p
  have x0 : ∀ i k j, 0 ≤ X i k j := fun i k j => P.E_nonneg _ fun ω _ => ((P.out _ _ ω).hx j).1
  have x1 : ∀ i k j, X i k j ≤ 1 := fun i k j => P.E_le_one _ fun ω => ((P.out _ _ ω).hx j).2
  have ir : ∀ i k, 0 ≤ X i k 0 * v i 0 + X i k 1 * v i 1 - T i k := fun i k => by
    rw [← P.E_buyer i fun ω => P.out (P.b i) (P.s k) ω]; exact P.E_nonneg _ (hIR i k)
  have ic0 := hB 0 (P.b 1)
  have ic1 := hB 1 (P.b 0)
  have sc0 := hC 0 1
  have sc1 := hC 1 0
  simp only [Protocol.buyerEU, Protocol.sellerEU, Protocol.profit, Protocol.E_buyer,
    Protocol.E_seller, Fin.sum_univ_two] at ic0 ic1 sc0 sc1 ⊢
  have i00 := ir 0 0
  have i01 := ir 0 1
  have i10 := ir 1 0
  have i11 := ir 1 1
  have l000 := x0 0 0 0
  have l001 := x0 0 0 1
  have l010 := x0 0 1 0
  have l011 := x0 0 1 1
  have l100 := x0 1 0 0
  have l101 := x0 1 0 1
  have l110 := x0 1 1 0
  have l111 := x0 1 1 1
  have u000 := x1 0 0 0
  have u001 := x1 0 0 1
  have u010 := x1 0 1 0
  have u011 := x1 0 1 1
  have u100 := x1 1 0 0
  have u101 := x1 1 0 1
  have u110 := x1 1 1 0
  have u111 := x1 1 1 1
  clear hB hIR hC ir x0 x1
  simp only [X, T, v, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
  linarith

/-- A protocol without chance in which each side names a type and `o i k` is carried out. -/
def direct (o : Fin 2 → Fin 2 → Outcome) : Protocol where
  B := Fin 2
  D := Fin 2
  Ω := Unit
  w _ := 1
  w_nonneg _ := zero_le_one
  w_sum := by simp
  out i k _ := o i k
  b := id
  s := id

lemma direct_E (o : Fin 2 → Fin 2 → Outcome) (f : Unit → ℝ) : (direct o).E f = f () := by
  change ∑ _ω : Unit, (1 : ℝ) * f _ω = f ()
  simp

lemma direct_buyer (o : Fin 2 → Fin 2 → Outcome) (i β : Fin 2) :
    (direct o).buyerEU i β = 1 / 2 * buyerU i (o β 0) + 1 / 2 * buyerU i (o β 1) := by
  refine (Fin.sum_univ_two _).trans ?_
  exact congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) (direct_E o _) (direct_E o _)

lemma direct_seller (o : Fin 2 → Fin 2 → Outcome) (k δ : Fin 2) :
    (direct o).sellerEU k δ = 1 / 2 * sellerU k (o 0 δ) + 1 / 2 * sellerU k (o 1 δ) := by
  refine (Fin.sum_univ_two _).trans ?_
  exact congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) (direct_E o _) (direct_E o _)

/-- The first buyer type gets half of good 0 and all of good 1 for 17/2 from the first seller type, and
both goods for 10 from the second. The second buyer type gets good 0 for 7. -/
def oCommit (i k : Fin 2) : Outcome where
  x := if i = 0 then (if k = 0 then ![1 / 2, 1] else ![1, 1]) else ![1, 0]
  p := if i = 0 then (if k = 0 then 17 / 2 else 10) else 7
  hx j := by fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num

/-- **Commitment.** A seller who is bound to the rules can earn 33/8, and neither side ever ends with a
loss. -/
theorem commitment_both :
    ∃ P : Protocol, P.BuyerIC ∧ P.ExPostIR ∧ P.SellerExPostIR ∧ P.profit = 33 / 8 := by
  refine ⟨direct oCommit, ?_, ?_, ?_, ?_⟩
  · intro i β
    change Fin 2 at β
    refine (direct_buyer oCommit i β).trans_le (le_of_le_of_eq ?_ (direct_buyer oCommit i i).symm)
    fin_cases i <;> fin_cases β <;> norm_num [oCommit, buyerU, v]
  · intro i k ω _
    change 0 ≤ buyerU i (oCommit i k)
    fin_cases i <;> fin_cases k <;> norm_num [oCommit, buyerU, v]
  · intro i k ω _
    change 0 ≤ sellerU k (oCommit i k)
    fin_cases i <;> fin_cases k <;> norm_num [oCommit, sellerU, c]
  · rw [Protocol.profit, Fin.sum_univ_two]
    refine (congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) (direct_seller oCommit 0 0)
      (direct_seller oCommit 1 1)).trans ?_
    norm_num [oCommit, sellerU, c]

/-- **Both sides protected.** Some protocol with commitment, in which neither side ever ends with a loss,
earns at least `1/16` more than every credible protocol in which neither side ever ends with a loss. -/
theorem gap_both : ∃ P : Protocol, P.BuyerIC ∧ P.ExPostIR ∧ P.SellerExPostIR ∧
    ∀ Q : Protocol, Q.BuyerIC → Q.ExPostIR → Q.SellerExPostIR → Q.Credible →
      Q.profit + 1 / 16 ≤ P.profit := by
  obtain ⟨P, h1, h2, h3, h4⟩ := commitment_both
  refine ⟨P, h1, h2, h3, fun Q hB hI _ hC => ?_⟩
  rw [h4]; linarith [credible_le Q hB hI hC]

/-- **The buyer alone protected.** The same example, without the seller's condition on either side. -/
theorem gap_buyer : ∃ P : Protocol, P.BuyerIC ∧ P.ExPostIR ∧
    ∀ Q : Protocol, Q.BuyerIC → Q.ExPostIR → Q.Credible → Q.profit + 1 / 16 ≤ P.profit := by
  obtain ⟨P, h1, h2, _, h4⟩ := commitment_both
  refine ⟨P, h1, h2, fun Q hB hI hC => ?_⟩
  rw [h4]; linarith [credible_le Q hB hI hC]

/-- A menu that does not depend on the seller's type: three quarters of good 0 and all of good 1 for 37/4,
or good 0 for 7. -/
def oMenu (i _k : Fin 2) : Outcome where
  x := if i = 0 then ![3 / 4, 1] else ![1, 0]
  p := if i = 0 then 37 / 4 else 7
  hx j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The bound `65/16` is reached by that menu, with both sides protected, so it cannot be lowered. -/
theorem bound_reached : ∃ P : Protocol,
    P.BuyerIC ∧ P.ExPostIR ∧ P.SellerExPostIR ∧ P.Credible ∧ P.profit = 65 / 16 := by
  refine ⟨direct oMenu, ?_, ?_, ?_, ?_, ?_⟩
  · intro i β
    change Fin 2 at β
    refine (direct_buyer oMenu i β).trans_le (le_of_le_of_eq ?_ (direct_buyer oMenu i i).symm)
    fin_cases i <;> fin_cases β <;> norm_num [oMenu, buyerU, v]
  · intro i k ω _
    change 0 ≤ buyerU i (oMenu i k)
    fin_cases i <;> fin_cases k <;> norm_num [oMenu, buyerU, v]
  · intro i k ω _
    change 0 ≤ sellerU k (oMenu i k)
    fin_cases i <;> fin_cases k <;> norm_num [oMenu, sellerU, c]
  · intro k h
    exact ((direct_seller oMenu k h).trans (direct_seller oMenu k k).symm).le
  · rw [Protocol.profit, Fin.sum_univ_two]
    refine (congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) (direct_seller oMenu 0 0)
      (direct_seller oMenu 1 1)).trans ?_
    norm_num [oMenu, sellerU, c]

end
end CredibleBothSides
#print axioms CredibleBothSides.credible_le
#print axioms CredibleBothSides.commitment_both
#print axioms CredibleBothSides.gap_both
#print axioms CredibleBothSides.gap_buyer
#print axioms CredibleBothSides.bound_reached
