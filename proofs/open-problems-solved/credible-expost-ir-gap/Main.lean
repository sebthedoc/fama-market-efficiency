import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Credibility and the right to walk away can together cost the seller

J. Tucker-Foltz and R. Zeckhauser, "Cheap Talk in Bilateral Trade" (arXiv 2606.01250v1, 31 May 2026),
footnote 3: "we do not know if the combination of credibility and ex post IR constraints can reduce the
seller's optimal utility relative to their commitment profit. Computational experiments failed to find
any such examples."

Answer: it can. Two goods, two equally likely buyer types with values (6, 2) and (4, 4), two equally
likely seller types with costs (2, 7) and (3, 5). With commitment the seller earns 2, even when the
buyer may walk away at the end (`commitment_two`). No credible protocol with that right gives her more
than 11/6 (`credible_le`).
-/

open Finset
namespace CredibleIR
noncomputable section

/-- Shares (or chances) of the two goods, and what the buyer pays. -/
structure Outcome where
  x : Fin 2 → ℝ
  p : ℝ
  hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1

/-- Values of the buyer types and costs of the seller types, for goods 0 and 1. -/
def v : Fin 2 → Fin 2 → ℝ := ![![6, 2], ![4, 4]]
def c : Fin 2 → Fin 2 → ℝ := ![![2, 7], ![3, 5]]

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
and the buyer never ends with a loss, the seller's expected profit is at most `11/6`. -/
theorem credible_le (P : Protocol) (hB : P.BuyerIC) (hIR : P.ExPostIR) (hC : P.Credible) :
    P.profit ≤ 11 / 6 := by
  -- expected shares and payments, by buyer type and seller type
  let X : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i k j => P.E fun ω => (P.out (P.b i) (P.s k) ω).x j
  let T : Fin 2 → Fin 2 → ℝ := fun i k => P.E fun ω => (P.out (P.b i) (P.s k) ω).p
  have x0 : ∀ i k j, 0 ≤ X i k j := fun i k j => P.E_nonneg _ fun ω _ => ((P.out _ _ ω).hx j).1
  have x1 : ∀ i k j, X i k j ≤ 1 := fun i k j => P.E_le_one _ fun ω => ((P.out _ _ ω).hx j).2
  have ir : ∀ i k, 0 ≤ X i k 0 * v i 0 + X i k 1 * v i 1 - T i k := fun i k => by
    rw [← P.E_buyer i fun ω => P.out (P.b i) (P.s k) ω]; exact P.E_nonneg _ (hIR i k)
  have ic := hB 0 (P.b 1)
  have sc := hC 1 0
  simp only [Protocol.buyerEU, Protocol.sellerEU, Protocol.profit, Protocol.E_buyer,
    Protocol.E_seller, Fin.sum_univ_two] at ic sc ⊢
  have i01 := ir 0 1
  have i10 := ir 1 0
  have i11 := ir 1 1
  have a1 := x1 0 0 0
  have a2 := x1 0 1 0
  have a3 := x1 1 0 0
  have b1 := x0 0 0 1
  have b2 := x0 0 1 1
  have b3 := x0 1 0 1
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

/-- Good 0 for 6 to the first buyer type. To the second, for 4, good 0 from the first seller type and
good 1 from the second, although it costs her 5. -/
def oCommit (i k : Fin 2) : Outcome where
  x := if i = 1 ∧ k = 1 then ![0, 1] else ![1, 0]
  p := if i = 0 then 6 else 4
  hx j := by fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num

/-- **Commitment.** A seller who is bound to the rules can earn 2, and the buyer never ends with a loss. -/
theorem commitment_two : ∃ P : Protocol, P.BuyerIC ∧ P.ExPostIR ∧ P.profit = 2 := by
  refine ⟨direct oCommit, ?_, ?_, ?_⟩
  · intro i β
    change Fin 2 at β
    refine (direct_buyer oCommit i β).trans_le (le_of_le_of_eq ?_ (direct_buyer oCommit i i).symm)
    change _ ≤ 1 / 2 * buyerU i (oCommit i 0) + 1 / 2 * buyerU i (oCommit i 1)
    fin_cases i <;> fin_cases β <;> norm_num [oCommit, buyerU, v]
  · intro i k ω _
    change 0 ≤ buyerU i (oCommit i k)
    fin_cases i <;> fin_cases k <;> norm_num [oCommit, buyerU, v]
  · rw [Protocol.profit, Fin.sum_univ_two]
    refine (congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) (direct_seller oCommit 0 0)
      (direct_seller oCommit 1 1)).trans ?_
    change 1 / 2 * (1 / 2 * sellerU 0 (oCommit 0 0) + 1 / 2 * sellerU 0 (oCommit 1 0)) +
      1 / 2 * (1 / 2 * sellerU 1 (oCommit 0 1) + 1 / 2 * sellerU 1 (oCommit 1 1)) = _
    norm_num [oCommit, sellerU, c]

/-- **The answer.** The commitment profit under ex post participation is above what every credible
protocol with ex post participation gives, by at least `1/6`. -/
theorem credibility_costs : ∃ P : Protocol, P.BuyerIC ∧ P.ExPostIR ∧
    ∀ Q : Protocol, Q.BuyerIC → Q.ExPostIR → Q.Credible → Q.profit + 1 / 6 ≤ P.profit := by
  obtain ⟨P, h1, h2, h3⟩ := commitment_two
  refine ⟨P, h1, h2, fun Q hB hI hC => ?_⟩
  rw [h3]; linarith [credible_le Q hB hI hC]

/-- The seller names a type; the buyer pays as in the table. -/
def oBest (i k : Fin 2) : Outcome where
  x := if i = 1 ∧ k = 1 then ![0, 1 / 3] else ![1, 0]
  p := if i = 0 then (if k = 0 then 14 / 3 else 6) else (if k = 0 then 4 else 4 / 3)
  hx j := by fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num

/-- The bound `11/6` is reached under the weakest meaning of credibility, so it cannot be lowered there. -/
theorem bound_reached : ∃ P : Protocol, P.BuyerIC ∧ P.ExPostIR ∧ P.Credible ∧ P.profit = 11 / 6 := by
  refine ⟨direct oBest, ?_, ?_, ?_, ?_⟩
  · intro i β
    change Fin 2 at β
    refine (direct_buyer oBest i β).trans_le (le_of_le_of_eq ?_ (direct_buyer oBest i i).symm)
    change _ ≤ 1 / 2 * buyerU i (oBest i 0) + 1 / 2 * buyerU i (oBest i 1)
    fin_cases i <;> fin_cases β <;> norm_num [oBest, buyerU, v]
  · intro i k ω _
    change 0 ≤ buyerU i (oBest i k)
    fin_cases i <;> fin_cases k <;> norm_num [oBest, buyerU, v]
  · intro k h
    refine (direct_seller oBest k h).trans_le (le_of_le_of_eq ?_ (direct_seller oBest k k).symm)
    change 1 / 2 * sellerU k (oBest 0 h) + 1 / 2 * sellerU k (oBest 1 h) ≤
      1 / 2 * sellerU k (oBest 0 k) + 1 / 2 * sellerU k (oBest 1 k)
    fin_cases k <;> fin_cases h <;> norm_num [oBest, sellerU, c]
  · rw [Protocol.profit, Fin.sum_univ_two]
    refine (congrArg₂ (fun a b => 1 / 2 * a + 1 / 2 * b) (direct_seller oBest 0 0)
      (direct_seller oBest 1 1)).trans ?_
    change 1 / 2 * (1 / 2 * sellerU 0 (oBest 0 0) + 1 / 2 * sellerU 0 (oBest 1 0)) +
      1 / 2 * (1 / 2 * sellerU 1 (oBest 0 1) + 1 / 2 * sellerU 1 (oBest 1 1)) = _
    norm_num [oBest, sellerU, c]

end
end CredibleIR
#print axioms CredibleIR.credibility_costs
#print axioms CredibleIR.bound_reached
