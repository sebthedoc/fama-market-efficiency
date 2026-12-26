import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.Function
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum

/-!
# Disproof of Conjecture 3.8 of Amir, Baldasso, Beilin (arXiv:1911.08613v2)

The conjecture: under asynchronous majority dynamics (independent rate-one clocks; at a ring the
vertex takes the majority opinion of its neighbours, itself included when its degree is even) started
from i.i.d. Bernoulli(p) opinions, `p ↦ P[ξ_t^p(x) = 1]` is convex on [0, 1/2].

Counterexample: the clique K₄, one of whose vertices x is joined to one vertex in each of four
copies of the clique K₁₂₁ (488 vertices). Convexity fails at p = 0.47, 0.485, 0.5 for all large t.
The final theorem is `not_conjecture38` at the end of the file.
-/

open Finset Filter Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace MedianConvexity

/-! ## 1. The process -/

section Chain
variable {S V : Type*} [Fintype V]

/-- Expectation of `g` after one ring of a uniformly chosen clock. -/
noncomputable def step (u : V → S → S) (g : S → ℝ) : S → ℝ :=
  fun s => (∑ v, g (u v s)) / Fintype.card V

/-- Expectation of `f` after `k` rings, started at the state. -/
noncomputable def iter (u : V → S → S) (f : S → ℝ) (k : ℕ) : S → ℝ := (step u)^[k] f

lemma iter_succ (u : V → S → S) (f : S → ℝ) (k : ℕ) (s : S) :
    iter u f (k + 1) s = (∑ v, iter u f k (u v s)) / Fintype.card V := by
  simp only [iter, Function.iterate_succ_apply', step]

end Chain

/-- Average of `a k` with `k` Poisson distributed with mean `lam`. -/
noncomputable def mix (lam : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-lam) * (lam ^ k / k.factorial) * a k

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices polled by `v`: its neighbours, and `v` itself when the degree is even. -/
def poll (v : V) : Finset V :=
  if Even (G.degree v) then insert v (G.neighborFinset v) else G.neighborFinset v

/-- The clock of `v` rings: `v` takes the majority opinion among the polled vertices. -/
def upd (v : V) (s : V → Bool) : V → Bool :=
  Function.update s v (decide ((poll G v).card < 2 * ((poll G v).filter fun w => s w = true).card))

/-- Probability of the initial configuration `s` under independent Bernoulli(p) opinions. -/
def weight (p : ℝ) (s : V → Bool) : ℝ := ∏ v, if s v then p else 1 - p

/-- Indicator that `x` has opinion 1. -/
def ind (x : V) (s : V → Bool) : ℝ := if s x then 1 else 0

/-- `P[ξ_t^p(x) = 1]`: independent rate-one Poisson clocks on the vertices are one Poisson
process of rate `card V` each of whose events picks a vertex uniformly at random. -/
noncomputable def prob (x : V) (t p : ℝ) : ℝ :=
  mix (Fintype.card V * t) fun k => ∑ s : V → Bool, weight p s * iter (upd G) (ind x) k s

/-- Conjecture 3.8, for finite graphs only (finite graphs are locally finite, so the negation of
this statement refutes the printed conjecture). -/
def Conjecture38 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (t : ℝ), 0 ≤ t → ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (prob G x t)

/-! ## 2. Poisson mixtures -/

lemma hasSum_exp' (x : ℝ) : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma mix_le (lam C r u B : ℝ) (a : ℕ → ℝ) (hl : 0 ≤ lam) (hB : ∀ k, |a k| ≤ B)
    (ha : ∀ k, a k ≤ u + C * r ^ k) :
    mix lam a ≤ u + C * Real.exp (-(lam * (1 - r))) := by
  set w : ℕ → ℝ := fun k => Real.exp (-lam) * (lam ^ k / k.factorial) with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    simp only [hw]; exact mul_nonneg (Real.exp_nonneg _) (by positivity)
  have hw1 : HasSum w 1 := by
    have := (hasSum_exp' lam).mul_left (Real.exp (-lam))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have hb : HasSum (fun k => w k * (u + C * r ^ k)) (u + C * Real.exp (-(lam * (1 - r)))) := by
    have h2 := (hasSum_exp' (lam * r)).mul_left (Real.exp (-lam) * C)
    have e : Real.exp (-lam) * C * Real.exp (lam * r) = C * Real.exp (-(lam * (1 - r))) := by
      rw [mul_comm (Real.exp (-lam)) C, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e] at h2
    have h1 := hw1.mul_right u
    rw [one_mul] at h1
    refine (h1.add h2).congr_fun fun k => ?_
    simp only [hw, mul_pow]
    ring
  have hs : Summable (fun k => w k * a k) := by
    refine Summable.of_norm_bounded (hw1.mul_right B).summable fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 k)]
    exact mul_le_mul_of_nonneg_left (hB k) (hw0 k)
  have : mix lam a = ∑' k, w k * a k := rfl
  rw [this, ← hb.tsum_eq]
  exact hs.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (ha k) (hw0 k)) hb.summable

lemma mix_neg (lam : ℝ) (a : ℕ → ℝ) : mix lam (fun k => -a k) = -mix lam a := by
  unfold mix
  rw [← tsum_neg]
  exact tsum_congr fun k => by ring

lemma err_tendsto (N : ℝ) (hN : 0 < N) (C r : ℝ) (hr : r < 1) :
    Tendsto (fun t : ℝ => C * Real.exp (-(N * t * (1 - r)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => N * t * (1 - r)) atTop atTop :=
    (tendsto_id.const_mul_atTop hN).atTop_mul_const (by linarith)
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul C

/-! ## 3. Reading the certificate -/

/-- Binary tree used as a lookup table. -/
inductive Tree | z | l (v : ℕ) | n (a b : Tree)

def Tree.get : Tree → ℕ → ℕ
  | .z, _ => 0
  | .l v, _ => v
  | .n a b, k => if k % 2 == 0 then a.get (k / 2) else b.get (k / 2)


/-! ## 4. The graph -/

/-- `inl 0` is x, `inl 1,2,3` the rest of K₄; `inr (i, none)` is the vertex of the i-th copy of
K₁₂₁ joined to x, `inr (i, some j)` its other 120 vertices. -/
abbrev W := Fin 4 ⊕ (Fin 4 × Option (Fin 120))

def R : W → W → Bool
  | .inl a, .inl b => decide (a ≠ b)
  | .inl a, .inr (_, u) => decide (a = 0 ∧ u = none)
  | .inr (_, u), .inl a => decide (a = 0 ∧ u = none)
  | .inr (i, u), .inr (j, v) => decide (i = j ∧ u ≠ v)

lemma R_symm (a b : W) : R a b = R b a := by
  rcases a with a | ⟨i, u⟩ <;> rcases b with b | ⟨j, v⟩ <;> simp [R, eq_comm]

def Gr : SimpleGraph W where
  Adj a b := R a b = true
  symm := ⟨fun a b h => by rwa [R_symm]⟩
  loopless := ⟨fun a h => by
    rcases a with a | ⟨i, u⟩ <;> simp [R] at h⟩

instance : DecidableRel Gr.Adj := fun a b => inferInstanceAs (Decidable (R a b = true))

/-! ### Who polls whom -/

def b2n (b : Bool) : ℕ := if b then 1 else 0

lemma nbr (v : W) : Gr.neighborFinset v = univ.filter fun u => R v u = true := by
  ext u; rw [SimpleGraph.mem_neighborFinset, mem_filter]; exact (and_iff_right (mem_univ u)).symm

lemma card_filter_W (P : W → Prop) [DecidablePred P] :
    (univ.filter P).card = (∑ a : Fin 4, if P (.inl a) then 1 else 0)
      + ∑ i : Fin 4, ((if P (.inr (i, none)) then 1 else 0)
          + ∑ j : Fin 120, if P (.inr (i, some j)) then 1 else 0) := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_option]

/-- Number of 1s among the 120 inner vertices of copy `i`. -/
def m (s : W → Bool) (i : Fin 4) : ℕ := ∑ j : Fin 120, b2n (s (.inr (i, some j)))

/-- Number of 1s among the three vertices of K₄ other than x. -/
def kk (s : W → Bool) : ℕ := ∑ a : Fin 3, b2n (s (.inl a.succ))

/-- Number of 1s among the four vertices of the copies joined to x. -/
def ys (s : W → Bool) : ℕ := ∑ i : Fin 4, b2n (s (.inr (i, none)))

lemma maj (s : W → Bool) (v : W) (d c : ℕ) (hd : (poll Gr v).card = d)
    (hc : ((poll Gr v).filter fun w => s w = true).card = c) :
    upd Gr v s = Function.update s v (decide (d < 2 * c)) := by
  unfold upd; rw [hd, hc]

lemma ite_succ (i : Fin 3) : (i.succ = (0 : Fin 4)) = False := by simp [Fin.succ_ne_zero]

lemma poll_x : poll Gr (.inl 0) = univ.filter fun u => R (.inl 0) u = true := by
  have hd : Gr.degree (.inl 0) = 7 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [-sum_boole]
  rw [poll, hd, if_neg (by decide), nbr]

lemma poll_a (a : Fin 3) : poll Gr (.inl a.succ) = univ.filter fun u => R (.inl a.succ) u = true := by
  have hd : Gr.degree (.inl a.succ) = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases a <;> simp [-sum_boole]
  rw [poll, hd, if_neg (by decide), nbr]

lemma sum_one_ne (j : Fin 120) : (∑ k : Fin 120, if j = k then 0 else 1) = 119 := by
  simp only [← ite_not (j = _)]
  rw [← card_filter, filter_ne, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

lemma poll_y (i : Fin 4) :
    poll Gr (.inr (i, none)) = univ.filter fun u => R (.inr (i, none)) u = true := by
  have hd : Gr.degree (.inr (i, none)) = 121 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases i <;> simp [-sum_boole]
  rw [poll, hd, if_neg (by decide), nbr]

/-- An inner vertex polls its whole copy. -/
lemma poll_w (i : Fin 4) (j : Fin 120) : poll Gr (.inr (i, some j)) =
    univ.filter fun u => R (.inr (i, some j)) u = true ∨ u = .inr (i, some j) := by
  have hd : Gr.degree (.inr (i, some j)) = 120 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr, card_filter_W]
    have h := sum_one_ne j
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases i <;> simp [-sum_boole, h]
  rw [poll, hd, if_pos (by decide), nbr]
  ext u; simp [or_comm]

/-! ### The four kinds of update -/

lemma upd_x (s : W → Bool) : upd Gr (.inl 0) s
    = Function.update s (.inl 0) (decide (4 ≤ kk s + ys s)) := by
  have hd : (poll Gr (.inl 0)).card = 7 := by
    rw [poll_x, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [-sum_boole]
  have hc : ((poll Gr (.inl 0)).filter fun w => s w = true).card = kk s + ys s := by
    rw [poll_x, filter_filter, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [-sum_boole, kk, ys, b2n, Fin.sum_univ_four, Fin.sum_univ_three]
  rw [maj s _ _ _ hd hc]
  congr 1
  rw [decide_eq_decide]; omega

lemma upd_a (s : W → Bool) (a : Fin 3) : upd Gr (.inl a.succ) s = Function.update s (.inl a.succ)
    (decide (2 + b2n (s (.inl a.succ)) ≤ b2n (s (.inl 0)) + kk s)) := by
  have hd : (poll Gr (.inl a.succ)).card = 3 := by
    rw [poll_a, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases a <;> simp [-sum_boole]
  have hc : ((poll Gr (.inl a.succ)).filter fun w => s w = true).card
      + b2n (s (.inl a.succ)) = b2n (s (.inl 0)) + kk s := by
    rw [poll_a, filter_filter, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases a <;> simp [-sum_boole, kk, b2n, Fin.sum_univ_three] <;> omega
  rw [maj s _ _ _ hd rfl]
  congr 1
  rw [decide_eq_decide]; omega

lemma upd_y (s : W → Bool) (i : Fin 4) : upd Gr (.inr (i, none)) s
    = Function.update s (.inr (i, none)) (decide (61 ≤ m s i + b2n (s (.inl 0)))) := by
  have hd : (poll Gr (.inr (i, none))).card = 121 := by
    rw [poll_y, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases i <;> simp [-sum_boole]
  have hc : ((poll Gr (.inr (i, none))).filter fun w => s w = true).card
      = m s i + b2n (s (.inl 0)) := by
    rw [poll_y, filter_filter, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases i <;> simp [-sum_boole, m, b2n, add_comm]
  rw [maj s _ _ _ hd hc]
  congr 1
  rw [decide_eq_decide]; omega

lemma upd_w (s : W → Bool) (i : Fin 4) (j : Fin 120) : upd Gr (.inr (i, some j)) s
    = Function.update s (.inr (i, some j)) (decide (61 ≤ m s i + b2n (s (.inr (i, none))))) := by
  have h1 : ∀ k : Fin 120, ((¬ j = k) ∨ k = j) = True := fun k => by
    simp only [eq_iff_iff, iff_true]
    by_cases h : j = k
    · exact Or.inr h.symm
    · exact Or.inl h
  have hd : (poll Gr (.inr (i, some j))).card = 121 := by
    rw [poll_w, card_filter_W]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases i <;> simp [-sum_boole, h1]
  have hc : ((poll Gr (.inr (i, some j))).filter fun w => s w = true).card
      = m s i + b2n (s (.inr (i, none))) := by
    rw [poll_w, filter_filter, card_filter_W]
    have h2 : ∀ k : Fin 120, (((¬ j = k) ∨ k = j) ∧ s (.inr (i, some k)) = true)
        = (s (.inr (i, some k)) = true) := fun k => by rw [h1 k, true_and]
    simp only [R, decide_eq_true_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases i <;> simp [-sum_boole, m, b2n, add_comm] <;>
      exact sum_congr rfl fun k _ => if_congr (iff_of_eq (h2 k)) rfl rfl
  rw [maj s _ _ _ hd hc]
  congr 1
  rw [decide_eq_decide]; omega

/-! ## 5. The lumped chain -/

/-- 0: the inner vertices are bound for 0; 1: bound for 1; 2: tied (60 against 60). -/
def com (n : ℕ) : ℕ := if n < 60 then 0 else if 60 < n then 1 else 2

/-- Class of copy `i`: `2 * com + opinion of the joining vertex`. -/
def cls (s : W → Bool) (i : Fin 4) : Fin 6 :=
  ⟨2 * com (m s i) + b2n (s (.inr (i, none))), by
    have h1 : com (m s i) ≤ 2 := by unfold com; split_ifs <;> omega
    have h2 : b2n (s (.inr (i, none))) ≤ 1 := by unfold b2n; split <;> omega
    omega⟩

/-- How many copies are in each class, written in base 5. -/
def code (cl : Fin 4 → Fin 6) : ℕ := ∑ i, 5 ^ (cl i).val

/-- Sum of `φ` over one ring of each of the 121 clocks of a copy of class `j`. -/
def copy (φ : ℕ → ℕ → ℕ → ℕ) (x k c j : ℕ) : ℕ :=
  φ x k (c + 5 ^ (2 * (j / 2) + if j / 2 < 2 then j / 2 else x) - 5 ^ j)
    + if j / 2 < 2 then 120 * φ x k c
      else 60 * φ x k c + 60 * φ x k (c + 5 ^ (3 * (j % 2)) - 5 ^ j)

/-- Sum of `φ` over one ring of each of the 488 clocks, on lumped states
(opinion of x, number of 1s on the rest of K₄, classes of the copies). -/
def trans (φ : ℕ → ℕ → ℕ → ℕ) (x k : ℕ) (cl : Fin 4 → Fin 6) : ℕ :=
  φ (if 4 ≤ k + ∑ i, (cl i).val % 2 then 1 else 0) k (code cl)
  + (k * φ x (k - 1 + if 2 ≤ x + k - 1 then 1 else 0) (code cl)
     + (3 - k) * φ x (k + if 2 ≤ x + k then 1 else 0) (code cl))
  + ∑ i, copy φ x k (code cl) (cl i).val

def lump (φ : ℕ → ℕ → ℕ → ℕ) (s : W → Bool) : ℕ := φ (b2n (s (.inl 0))) (kk s) (code (cls s))

/-! ### The lumping is exact -/

lemma b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

lemma b2n_decide (p : Prop) [Decidable p] : b2n (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h, b2n]

lemma code_update (cl : Fin 4 → Fin 6) (i : Fin 4) (c : Fin 6) :
    code (Function.update cl i c) = code cl + 5 ^ c.val - 5 ^ (cl i).val := by
  have h1 : code (Function.update cl i c) + 5 ^ (cl i).val = code cl + 5 ^ c.val := by
    unfold code
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun i => 5 ^ (cl i).val) (mem_univ i),
      Function.update_self]
    have : ∑ x ∈ univ.erase i, 5 ^ (Function.update cl i c x).val
        = ∑ x ∈ univ.erase i, 5 ^ (cl x).val :=
      sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
    rw [this]; ring
  omega

lemma cls_val (s : W → Bool) (i : Fin 4) :
    (cls s i).val = 2 * com (m s i) + b2n (s (.inr (i, none))) := rfl

lemma cls_div (s : W → Bool) (i : Fin 4) : (cls s i).val / 2 = com (m s i) := by
  have := b2n_le (s (.inr (i, none))); rw [cls_val]; omega

lemma cls_mod (s : W → Bool) (i : Fin 4) : (cls s i).val % 2 = b2n (s (.inr (i, none))) := by
  have := b2n_le (s (.inr (i, none))); rw [cls_val]; omega

variable (φ : ℕ → ℕ → ℕ → ℕ) (s : W → Bool)

lemma lump_x : lump φ (upd Gr (.inl 0) s)
    = φ (if 4 ≤ kk s + ys s then 1 else 0) (kk s) (code (cls s)) := by
  rw [upd_x]
  have h1 : kk (Function.update s (.inl 0) (decide (4 ≤ kk s + ys s))) = kk s := by
    unfold kk
    exact sum_congr rfl fun a _ => by
      rw [Function.update_of_ne (by simp [Fin.succ_ne_zero])]
  have h2 : cls (Function.update s (.inl 0) (decide (4 ≤ kk s + ys s))) = cls s := by
    funext i; apply Fin.ext
    simp [cls_val, m, Function.update_of_ne]
  unfold lump
  rw [h1, h2, Function.update_self, b2n_decide]

lemma lump_a (a : Fin 3) : lump φ (upd Gr (.inl a.succ) s)
    = if s (.inl a.succ) then
        φ (b2n (s (.inl 0))) (kk s - 1 + if 2 ≤ b2n (s (.inl 0)) + kk s - 1 then 1 else 0)
          (code (cls s))
      else φ (b2n (s (.inl 0))) (kk s + if 2 ≤ b2n (s (.inl 0)) + kk s then 1 else 0)
          (code (cls s)) := by
  rw [upd_a]
  set b := decide (2 + b2n (s (.inl a.succ)) ≤ b2n (s (.inl 0)) + kk s) with hb
  have h0 : Function.update s (.inl a.succ) b (.inl 0) = s (.inl 0) :=
    Function.update_of_ne (by simp [(Fin.succ_ne_zero a).symm]) _ _
  have h2 : cls (Function.update s (.inl a.succ) b) = cls s := by
    funext i; apply Fin.ext
    simp [cls_val, m, Function.update_of_ne]
  have h1 : kk (Function.update s (.inl a.succ) b) + b2n (s (.inl a.succ)) = kk s + b2n b := by
    unfold kk
    rw [← add_sum_erase _ _ (mem_univ a),
      ← add_sum_erase _ (fun a : Fin 3 => b2n (s (.inl a.succ))) (mem_univ a), Function.update_self]
    have : ∑ x ∈ univ.erase a, b2n (Function.update s (.inl a.succ) b (.inl x.succ))
        = ∑ x ∈ univ.erase a, b2n (s (.inl x.succ)) :=
      sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (by simpa [Fin.succ_inj] using ne_of_mem_erase hx)]
    rw [this]; ring
  have hle : b2n (s (.inl a.succ)) ≤ kk s :=
    single_le_sum (f := fun a : Fin 3 => b2n (s (.inl a.succ))) (fun _ _ => Nat.zero_le _)
      (mem_univ a)
  unfold lump
  have hbn : b2n b = if 2 + b2n (s (.inl a.succ)) ≤ b2n (s (.inl 0)) + kk s then 1 else 0 := by
    rw [hb, b2n_decide]
  rw [h0, h2]
  rw [hbn] at h1
  cases hs : s (.inl a.succ)
  · have e : b2n (s (.inl a.succ)) = 0 := by rw [hs]; rfl
    rw [e] at h1
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    all_goals (split_ifs at h1 ⊢ <;> omega)
  · have e : b2n (s (.inl a.succ)) = 1 := by rw [hs]; rfl
    rw [e] at h1 hle
    simp only [↓reduceIte]
    congr 1
    all_goals (split_ifs at h1 ⊢ <;> omega)

lemma sum_a : ∑ a : Fin 3, lump φ (upd Gr (.inl a.succ) s)
    = kk s * φ (b2n (s (.inl 0))) (kk s - 1 + if 2 ≤ b2n (s (.inl 0)) + kk s - 1 then 1 else 0)
          (code (cls s))
      + (3 - kk s) * φ (b2n (s (.inl 0))) (kk s + if 2 ≤ b2n (s (.inl 0)) + kk s then 1 else 0)
          (code (cls s)) := by
  simp only [lump_a]
  have h : ∀ (b : Fin 3 → Bool) (A B : ℕ), ∑ a, (if b a then A else B)
      = (∑ a, b2n (b a)) * A + (3 - ∑ a, b2n (b a)) * B := by
    intro b A B
    have h1 : ∀ a, (if b a then A else B) = b2n (b a) * A + (1 - b2n (b a)) * B := fun a => by
      cases b a <;> simp [b2n]
    have h2 : ∑ a, (1 - b2n (b a)) + ∑ a, b2n (b a) = 3 := by
      rw [← sum_add_distrib, sum_congr rfl fun a _ => Nat.sub_add_cancel (b2n_le (b a))]
      simp
    simp only [h1, sum_add_distrib, ← sum_mul]
    congr 2
    omega
  exact h (fun a => s (.inl a.succ)) _ _

lemma lump_y (i : Fin 4) : lump φ (upd Gr (.inr (i, none)) s)
    = φ (b2n (s (.inl 0))) (kk s) (code (cls s)
        + 5 ^ (2 * com (m s i) + if com (m s i) < 2 then com (m s i) else b2n (s (.inl 0)))
        - 5 ^ (cls s i).val) := by
  rw [upd_y]
  set b := decide (61 ≤ m s i + b2n (s (.inl 0))) with hb
  have hn : b2n b = if com (m s i) < 2 then com (m s i) else b2n (s (.inl 0)) := by
    have := b2n_le (s (.inl 0))
    rw [hb, b2n_decide]
    unfold com
    split_ifs <;> omega
  have h0 : Function.update s (.inr (i, none)) b (.inl 0) = s (.inl 0) :=
    Function.update_of_ne (by simp) _ _
  have h1 : kk (Function.update s (.inr (i, none)) b) = kk s := by
    unfold kk; exact sum_congr rfl fun a _ => by rw [Function.update_of_ne (by simp)]
  have hm : ∀ l, m (Function.update s (.inr (i, none)) b) l = m s l := fun l => by
    unfold m; exact sum_congr rfl fun a _ => by rw [Function.update_of_ne (by simp)]
  have hlt : 2 * com (m s i) + b2n b < 6 := by
    have h1 : com (m s i) ≤ 2 := by unfold com; split_ifs <;> omega
    have := b2n_le b
    omega
  have h2 : cls (Function.update s (.inr (i, none)) b)
      = Function.update (cls s) i ⟨2 * com (m s i) + b2n b, hlt⟩ := by
    funext l; apply Fin.ext
    by_cases hl : l = i
    · subst hl; rw [Function.update_self, cls_val, hm, Function.update_self]
    · rw [Function.update_of_ne hl, cls_val, cls_val, hm, Function.update_of_ne (by simp [hl])]
  unfold lump
  rw [h0, h1, h2, code_update]
  simp only [hn]

lemma lump_w (i : Fin 4) (j : Fin 120) : lump φ (upd Gr (.inr (i, some j)) s)
    = if com (m s i) < 2 ∨ s (.inr (i, some j)) = s (.inr (i, none)) then
        φ (b2n (s (.inl 0))) (kk s) (code (cls s))
      else φ (b2n (s (.inl 0))) (kk s)
        (code (cls s) + 5 ^ (3 * ((cls s i).val % 2)) - 5 ^ (cls s i).val) := by
  rw [upd_w]
  set y := s (.inr (i, none)) with hy
  set b := decide (61 ≤ m s i + b2n y) with hb
  set o := s (.inr (i, some j)) with ho
  have h0 : Function.update s (.inr (i, some j)) b (.inl 0) = s (.inl 0) :=
    Function.update_of_ne (by simp) _ _
  have h1 : kk (Function.update s (.inr (i, some j)) b) = kk s := by
    unfold kk; exact sum_congr rfl fun a _ => by rw [Function.update_of_ne (by simp)]
  have hyy : ∀ l, Function.update s (.inr (i, some j)) b (.inr (l, none)) = s (.inr (l, none)) :=
    fun l => Function.update_of_ne (by simp) _ _
  have hm : ∀ l, l ≠ i → m (Function.update s (.inr (i, some j)) b) l = m s l := fun l hl => by
    unfold m; exact sum_congr rfl fun a _ => by rw [Function.update_of_ne (by simp [hl])]
  have hmi : m (Function.update s (.inr (i, some j)) b) i + b2n o = m s i + b2n b := by
    unfold m
    rw [← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun k : Fin 120 => b2n (s (.inr (i, some k)))) (mem_univ j),
      Function.update_self]
    have : ∑ x ∈ univ.erase j, b2n (Function.update s (.inr (i, some j)) b (.inr (i, some x)))
        = ∑ x ∈ univ.erase j, b2n (s (.inr (i, some x))) :=
      sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (by simpa using ne_of_mem_erase hx)]
    rw [this, ← ho]; ring
  have hle : b2n o ≤ m s i :=
    single_le_sum (f := fun k : Fin 120 => b2n (s (.inr (i, some k))))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hub : m s i + 1 ≤ 120 + b2n o := by
    have h2 : ∑ k ∈ univ.erase j, b2n (s (.inr (i, some k))) ≤ ∑ k ∈ univ.erase j, 1 :=
      sum_le_sum fun _ _ => b2n_le _
    have h3 : m s i = b2n o + ∑ k ∈ univ.erase j, b2n (s (.inr (i, some k))) :=
      (add_sum_erase _ (fun k : Fin 120 => b2n (s (.inr (i, some k)))) (mem_univ j)).symm
    simp at h2
    omega
  have hyl := b2n_le y
  have hol := b2n_le o
  have hbv : b2n b = if 61 ≤ m s i + b2n y then 1 else 0 := by rw [hb, b2n_decide]
  set m' := m (Function.update s (.inr (i, some j)) b) i with hm'
  by_cases hc : com (m s i) < 2 ∨ o = y
  · rw [if_pos hc]
    have hcom : com m' = com (m s i) := by
      rcases hc with hc | hc
      · unfold com at hc ⊢
        split_ifs at hc ⊢ <;> split_ifs at hbv <;> omega
      · have h' : b2n o = b2n y := by rw [hc]
        unfold com; split_ifs at hbv ⊢ <;> omega
    have h2 : cls (Function.update s (.inr (i, some j)) b) = cls s := by
      funext l; apply Fin.ext
      rw [cls_val, cls_val, hyy]
      by_cases hl : l = i
      · subst hl; rw [← hm', hcom]
      · rw [hm l hl]
    unfold lump; rw [h0, h1, h2]
  · rw [if_neg hc]
    have htie : m s i = 60 := by
      have : ¬ com (m s i) < 2 := fun h => hc (Or.inl h)
      unfold com at this
      split_ifs at this <;> omega
    have hne : o ≠ y := fun h => hc (Or.inr h)
    have hcom : com m' = b2n y := by
      have h01 : b2n o + b2n y = 1 := by
        revert hne; cases o <;> cases y <;> simp [b2n]
      have hbn : b2n b = b2n y := by rw [hbv, htie]; split_ifs <;> omega
      have hm2 : m' + b2n o = 60 + b2n y := by rw [hm', hmi, htie, hbn]
      unfold com; split_ifs <;> omega
    have hlt : 3 * b2n y < 6 := by omega
    have h2 : cls (Function.update s (.inr (i, some j)) b)
        = Function.update (cls s) i ⟨3 * b2n y, hlt⟩ := by
      funext l; apply Fin.ext
      by_cases hl : l = i
      · subst hl; rw [Function.update_self, cls_val, hyy, ← hm', hcom, ← hy]; simp only []; omega
      · rw [Function.update_of_ne hl, cls_val, cls_val, hyy, hm l hl]
    unfold lump
    rw [h0, h1, h2, code_update, cls_mod]

lemma sum_copy (i : Fin 4) : lump φ (upd Gr (.inr (i, none)) s)
      + ∑ j : Fin 120, lump φ (upd Gr (.inr (i, some j)) s)
    = copy φ (b2n (s (.inl 0))) (kk s) (code (cls s)) (cls s i).val := by
  unfold copy
  rw [lump_y, cls_div]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [lump_w]
  by_cases hc : com (m s i) < 2
  · simp [hc]
  · rw [if_neg hc]
    simp only [hc, false_or]
    set A := φ (b2n (s (.inl 0))) (kk s) (code (cls s))
    set B := φ (b2n (s (.inl 0))) (kk s)
      (code (cls s) + 5 ^ (3 * ((cls s i).val % 2)) - 5 ^ (cls s i).val)
    have htie : m s i = 60 := by unfold com at hc; split_ifs at hc <;> omega
    have key : ∑ j : Fin 120, (if s (.inr (i, some j)) = s (.inr (i, none)) then 1 else 0) = 60 := by
      cases hy : s (.inr (i, none))
      · have h1 : ∀ j : Fin 120, (if s (.inr (i, some j)) = false then 1 else 0)
            + b2n (s (.inr (i, some j))) = 1 := fun j => by
          cases s (.inr (i, some j)) <;> simp [b2n]
        have h2 := sum_add_distrib (s := (univ : Finset (Fin 120)))
          (f := fun j => if s (.inr (i, some j)) = false then 1 else 0)
          (g := fun j => b2n (s (.inr (i, some j))))
        rw [sum_congr rfl fun j _ => h1 j] at h2
        unfold m at htie
        rw [htie] at h2
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2 ⊢
        omega
      · unfold m b2n at htie
        exact htie
    have h3 : ∀ j : Fin 120, (if s (.inr (i, some j)) = s (.inr (i, none)) then A else B)
        + (if s (.inr (i, some j)) = s (.inr (i, none)) then 1 else 0) * B
        = (if s (.inr (i, some j)) = s (.inr (i, none)) then 1 else 0) * A + B := fun j => by
      split <;> simp
    have h4 := sum_congr (s₁ := (univ : Finset (Fin 120))) rfl fun j _ => h3 j
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, key, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at h4
    omega

lemma ys_cls : ∑ i, (cls s i).val % 2 = ys s := by
  simp only [cls_mod, ys]

theorem lump_step : ∑ v, lump φ (upd Gr v s) = trans φ (b2n (s (.inl 0))) (kk s) (cls s) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, sum_copy]
  rw [Fin.sum_univ_succ, sum_a, lump_x]
  unfold trans
  rw [ys_cls]

/-! ### The certificate (integers), generated by solving the lumped chain -/

def cS : ℕ := 2 ^ 40

def cL0 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1099511626800) (.l 2163278424203)) (.l 1099511626311)) .z)) (.n (.n (.n (.l 1099511627776) (.l 2180998478996)) (.l 1099511625986)) .z)) (.n (.l 1099511626311) (.l 1099511626799))) (.n (.n (.n (.l 1099511626312) (.l 1099511626311)) (.n (.n (.n (.l 1099511625932) (.l 1099511627746)) .z) (.l 1099511627751))) (.n (.l 1099511627751) (.l 1099511626799)))) (.n (.n (.n (.n (.l 1099511625986) (.l 1099511627742)) (.n (.l 1099511626311) (.l 2199023253600))) (.n (.n (.n (.n (.l 1099511625620) (.l 1099511626799)) .z) .z) (.n (.l 1099511626071) (.l 1099511627746)))) (.n (.n (.n .z (.n (.n (.l 1099511626799) (.l 1099511627759)) .z)) (.n (.n (.l 1099511626312) (.l 1099511626311)) .z)) (.n (.n (.l 1099511626799) (.l 1099511626799)) (.l 1099511627759))))) (.n (.n (.n (.n (.n (.l 1099511626800) (.l 1099511626799)) (.n (.n (.n (.n (.l 1099511626312) (.l 1099511626075)) .z) .z) (.l 1099511627742))) (.n (.l 2181003161900) (.l 2199023252786))) (.n (.n (.n (.l 1099511625722) (.l 1099511626799)) (.n (.n .z (.n (.l 1099511625986) (.l 1099511627751))) .z)) (.n (.l 1099511626311) (.n (.n (.n (.l 1099511627751) (.l 1099511626799)) .z) (.l 1099511627759))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1099511626068) (.l 1099511627746)) .z) .z) .z)) (.l 1099511626800)) (.n (.n (.l 1099511625933) (.n .z (.n (.l 1099511627746) (.l 1099511626799)))) (.l 1099511626311))) (.n (.n (.n (.n (.n (.l 1099511625986) (.l 1099511627759)) .z) .z) (.n (.n (.n .z (.n (.l 2145844199400) (.l 1099511626799))) .z) .z)) (.n (.n (.l 1099511626799) (.n (.n (.l 1099511627776) (.l 1099511626799)) .z)) (.l 1099511626311)))))) (.n (.n (.n (.n (.n (.n (.l 1099511627776) (.l 1099511626149)) (.n (.n (.n (.n (.l 1099511626800) (.l 1099511626799)) .z) .z) (.l 1099511626799))) (.n (.l 1099511625906) (.n (.l 1099511626311) (.l 1099511627742)))) (.n (.n (.n (.l 1099511625986) (.l 1099511627751)) (.n (.n (.l 1099511626334) (.l 1099511626311)) .z)) (.n (.n (.l 2199023252542) (.n (.n (.l 2163843496255) (.l 1099511626799)) .z)) (.n (.n (.n .z (.n (.l 1099511627751) (.l 2180998621203))) .z) .z)))) (.n (.n (.n (.n (.l 1099511625693) (.n (.n (.l 1099511626800) (.l 1099511626311)) .z)) (.n (.l 1099511625986) (.l 1099511627746))) (.n (.n (.l 1099511626311) (.l 1099511627746)) (.l 2129798443393))) (.n (.n (.n (.l 1099511626312) (.l 1099511626319)) (.n (.n (.n (.l 1099511625824) (.l 1099511627759)) .z) .z)) (.n (.n (.n (.l 1099511626154) (.l 1099511627759)) .z) (.n (.n .z (.n (.n (.l 1099511626799) (.l 1099511626799)) .z)) (.l 2199023254576)))))) (.n (.n (.n (.n (.n (.l 1099511626312) (.l 1099511626311)) (.n (.n (.l 1099511625905) (.l 1099511626799)) .z)) (.n (.n (.l 1099511625986) (.l 1099511627742)) (.l 1099511626799))) (.n (.n (.l 2199023253112) (.n (.l 1099511626799) (.l 2181289196078))) (.n (.n (.n (.n (.l 1099511627751) (.l 1099511625826)) .z) (.n .z (.n (.l 1099511627759) (.l 1099511626799)))) (.n (.n (.n (.l 1099511626326) (.l 1099511626311)) .z) .z)))) (.n (.n (.n (.n (.l 1099511626800) (.n (.n (.l 1099511626799) (.l 2146681453607)) .z)) (.n (.n (.n (.n (.l 1099511626312) (.l 2163269472939)) .z) .z) .z)) (.n .z (.n (.l 1099511627746) (.l 1099511627751)))) (.n (.n (.n (.n (.n (.l 1099511625715) (.l 1099511626799)) .z) (.l 1099511626799)) (.n (.n (.l 1099511626151) (.l 1099511625986)) .z)) (.n (.n (.l 1099511626311) (.l 1099511626312)) (.n (.n (.n (.l 1099511627776) (.l 1099511626799)) .z) .z))))))) .z) .z)
def cL1 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1328576548704) (.l 2169646273308)) (.l 1099511625986)) .z)) (.n (.n (.n (.l 1099511626800) (.l 2182500878177)) (.l 1099667744407)) .z)) (.n (.l 1239046229717) (.l 1099511626311))) (.n (.n (.n (.l 1099511625986) (.l 1221679634156)) (.n (.n (.n (.l 1319583628951) (.l 1448842908457)) .z) (.l 1460294027611))) (.n (.l 1099511626799) (.l 1321487221602)))) (.n (.n (.n (.n (.l 1099511625642) (.l 1448937406372)) (.n (.l 1099511625986) (.l 2199023253559))) (.n (.n (.n (.n (.l 1230720012998) (.l 1099511626311)) .z) .z) (.n (.l 1410949910140) (.l 1099511626799)))) (.n (.n (.n .z (.n (.n (.l 1099511626311) (.l 1460197980724)) .z)) (.n (.n (.l 1221679584573) (.l 1239083711056)) .z)) (.n (.n (.l 1321475536109) (.l 1328588424709)) (.l 1099511626799))))) (.n (.n (.n (.n (.n (.l 1099511626312) (.l 1099511626311)) (.n (.n (.n (.n (.l 1241226457969) (.l 1407234866063)) .z) .z) (.l 1099511626799))) (.n (.l 2184238913555) (.l 2199023252766))) (.n (.n (.n (.l 1245724232981) (.l 1325009189522)) (.n (.n .z (.n (.l 1137689118698) (.l 1099511626799))) .z)) (.n (.l 1219676925766) (.n (.n (.n (.l 1454474289883) (.l 1099511626311)) .z) (.l 1466112336719))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1414704959065) (.l 1099511626799)) .z) .z) .z)) (.l 1099511626312)) (.n (.n (.l 1316711184183) (.n .z (.n (.l 1454569558058) (.l 1099511626311)))) (.l 1219676974641))) (.n (.n (.n (.n (.n (.l 1137689112807) (.l 1099511626799)) .z) .z) (.n (.n (.n .z (.n (.l 2155243007058) (.l 1324997409291))) .z) .z)) (.n (.n (.l 1099511626311) (.n (.n (.l 1466015502562) (.l 1099511626311)) .z)) (.l 1241264241577)))))) (.n (.n (.n (.n (.n (.n (.l 1099511626800) (.l 1392714726612)) (.n (.n (.n (.n (.l 1099511626312) (.l 1276810520703)) .z) .z) (.l 1282765126033))) (.n (.l 1305156838349) (.n (.l 1174617815808) (.l 1099511626799)))) (.n (.n (.n (.l 1134940333738) (.l 1099511626799)) (.n (.n (.l 1459240042888) (.l 1099511625986)) .z)) (.n (.n (.l 2199023252526) (.n (.n (.l 2175293914044) (.l 1099511626311)) .z)) (.n (.n (.n .z (.n (.l 1099511626799) (.l 2183008613540))) .z) .z)))) (.n (.n (.n (.n (.l 1099511625381) (.n (.n (.l 1282763564192) (.l 1099511625986)) .z)) (.n (.l 1134940924106) (.l 1099511626799))) (.n (.n (.l 1174617629592) (.l 1099511626799)) (.l 2151966644538))) (.n (.n (.n (.l 1099511625986) (.l 1463777305051)) (.n (.n (.n (.l 1287650281888) (.l 1099511626799)) .z) .z)) (.n (.n (.n (.l 1387839486646) (.l 1099511626799)) .z) (.n (.n .z (.n (.n (.l 1099511626311) (.l 1276812044602)) .z)) (.l 2199023254088)))))) (.n (.n (.n (.n (.n (.l 1099511625986) (.l 1175866788625)) (.n (.n (.l 1308418834948) (.l 1099511626311)) .z)) (.n (.n (.l 1191137594683) (.l 1099511626799)) (.l 1279762461657))) (.n (.n (.l 2199023253084) (.n (.l 1099511626311) (.l 2187108254470))) (.n (.n (.n (.n (.l 1099511626799) (.l 1285196836967)) .z) (.n .z (.n (.l 1099511626799) (.l 1099511626311)))) (.n (.n (.n (.l 1461518402226) (.l 1099511625986)) .z) .z)))) (.n (.n (.n (.n (.l 1099511626312) (.n (.n (.l 1099511626311) (.l 2163580096808)) .z)) (.n (.n (.n (.n (.l 1175866600117) (.l 2167223596741)) .z) .z) .z)) (.n .z (.n (.l 1099511626799) (.l 1099511626799)))) (.n (.n (.n (.n (.n (.l 1202811421651) (.l 1099511626311)) .z) (.l 1279764004399)) (.n (.n (.l 1390274591783) (.l 1191137597006)) .z)) (.n (.n (.l 1099511625986) (.l 1466015501911)) (.n (.n (.n (.l 1099511626800) (.l 1099511626311)) .z) .z))))))) .z) .z)
def cL2 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1740893409010) (.l 2184673509017)) (.l 1488007151745)) .z)) (.n (.n (.n (.l 1466015502399) (.l 2188875533250)) (.l 1099778369689)) .z)) (.n (.l 1642916786245) (.l 1511080298156))) (.n (.n (.n (.l 1488005734251) (.l 1632163929935)) (.n (.n (.n (.l 1726470802270) (.l 1823536628025)) .z) (.l 1829524106332))) (.n (.l 1466015502399) (.l 1735516340575)))) (.n (.n (.n (.n (.l 1099511625389) (.l 1823539545134)) (.n (.l 1488006444571) (.l 2199023253681))) (.n (.n (.n (.n (.l 1636940941570) (.l 1511080298156)) .z) .z) (.n (.l 1800785355855) (.l 1466015502399)))) (.n (.n (.n .z (.n (.n (.l 1511080298156) (.l 1829521117069)) .z)) (.n (.n (.l 1632163925499) (.l 1642951356321)) .z)) (.n (.n (.l 1735515264379) (.l 1740893774425)) (.l 1466015502399))))) (.n (.n (.n (.n (.n (.l 1099511626190) (.l 1511828486544)) (.n (.n (.n (.n (.l 1651710798910) (.l 1798370060480)) .z) .z) (.l 1460011784678))) (.n (.l 2191820551767) (.l 2199023253019))) (.n (.n (.n (.l 1651945161485) (.l 1738244767974)) (.n (.n .z (.n (.l 1544576860027) (.l 1460011784678))) .z)) (.n (.l 1629745774602) (.n (.n (.n (.l 1826527186476) (.l 1099520689372)) .z) (.l 1832522404392))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1803199067554) (.l 1460011784678)) .z) .z) .z)) (.l 1511828486545)) (.n (.n (.l 1724227235576) (.n .z (.n (.l 1826530139422) (.l 1099525191823)))) (.l 1629745778971))) (.n (.n (.n (.n (.n (.l 1544576286059) (.l 1460011784678)) .z) .z) (.n (.n (.n .z (.n (.l 2177582009762) (.l 1738244043665))) .z) .z)) (.n (.n (.l 1099516167542) (.n (.n (.l 1832519378324) (.l 1511828486544)) .z)) (.l 1651743686299)))))) (.n (.n (.n (.n (.n (.n (.l 1099511626800) (.l 1777543796298)) (.n (.n (.n (.n (.l 1575966664835) (.l 1751499393462)) .z) .z) (.l 1759218697393))) (.n (.l 1687386915436) (.n (.l 1651805714789) (.l 1099511626799)))) (.n (.n (.n (.l 1586787254902) (.l 1646448179857)) (.n (.n (.l 1827958741593) (.l 1484340695536)) .z)) (.n (.n (.l 2199023252775) (.n (.n (.l 2187062398741) (.l 1576058613159)) .z)) (.n (.n (.n .z (.n (.l 1099511626799) (.l 2189869611461))) .z) .z)))) (.n (.n (.n (.n (.l 1099511625132) (.n (.n (.l 1759218602781) (.l 1484340695536)) .z)) (.n (.l 1586824403166) (.l 1646448179857))) (.n (.n (.l 1651786920463) (.l 1099511626799)) (.l 2175295944495))) (.n (.n (.n (.l 1484340695536) (.l 1831017858802)) (.n (.n (.n (.l 1739497203204) (.l 1646448179857)) .z) .z)) (.n (.n (.n (.l 1773375635620) (.l 1099511626799)) .z) (.n (.n .z (.n (.n (.l 1576012835644) (.l 1751499485401)) .z)) (.l 2199023254088)))))) (.n (.n (.n (.n (.n (.l 1099511625724) (.l 1654376706405)) (.n (.n (.l 1696912943381) (.l 1466015501911)) .z)) (.n (.n (.l 1579631703054) (.l 1643576083773)) (.l 1755333896985))) (.n (.n (.l 2199023253346) (.n (.l 1568433959877) (.l 2193018164103))) (.n (.n (.n (.n (.l 1643576083773) (.l 1736452006179)) .z) (.n .z (.n (.l 1649267440443) (.l 1466015501911)))) (.n (.n (.n (.l 1829497977089) (.l 1100004300433)) .z) .z)))) (.n (.n (.n (.n (.l 1466015501911) (.n (.n (.l 1568479427533) (.l 2181155234724)) .z)) (.n (.n (.n (.n (.l 1654357771361) (.l 2180825669151)) .z) .z) .z)) (.n .z (.n (.l 1643576083773) (.l 1649267440443)))) (.n (.n (.n (.n (.n (.l 1655307966178) (.l 1568388100867)) .z) (.l 1755333990251)) (.n (.n (.l 1775514257338) (.l 1579631703326)) .z)) (.n (.n (.l 1099758884124) (.l 1832519377869)) (.n (.n (.n (.l 1649267440444) (.l 1466015501911)) .z) .z))))))) .z) .z)
def cL3 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 2199023254088) (.l 2199023254087)) (.l 2199023253518)) .z)) (.n (.n (.n (.l 2199023254576) (.l 2199023253517)) (.l 1099807106039)) .z)) (.n (.l 2181293953979) (.l 2199023254080))) (.n (.n (.n (.l 2199023253518) (.l 2199023253762)) (.n (.n (.n (.l 2199023253518) (.l 2199018553074)) .z) (.l 2199023254575))) (.n (.l 2199023254575) (.l 2198735032945)))) (.n (.n (.n (.n (.l 1099511625254) (.l 2199018553074)) (.n (.l 2199023253518) (.l 2199023254088))) (.n (.n (.n (.n (.l 2199023253303) (.l 2199023254080)) .z) .z) (.n (.l 2199023253762) (.l 2199023254575)))) (.n (.n (.n .z (.n (.n (.l 2199023254080) (.l 2199023254575)) .z)) (.n (.n (.l 2199023253762) (.l 2181296353794)) .z)) (.n (.n (.l 2198735007617) (.l 2199023254087)) (.l 2199023254575))))) (.n (.n (.n (.n (.n (.l 1099511626312) (.l 2199023254087)) (.n (.n (.n (.n (.l 2199023253762) (.l 2199023253762)) .z) .z) (.l 2181289196077))) (.n (.l 2199023254087) (.l 2199023253518))) (.n (.n (.n (.l 2199023253201) (.l 2199023254087)) (.n (.n .z (.n (.l 2199023253464) (.l 2181289196077))) .z)) (.n (.l 2199023253760) (.n (.n (.n (.l 2199023254575) (.l 1100090498658)) .z) (.l 2199023254575))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2199023253762) (.l 2181289196077)) .z) .z) .z)) (.l 2199023254088)) (.n (.n (.l 2199023253516) (.n .z (.n (.l 2199023254575) (.l 1100376330029)))) (.l 2199023253760))) (.n (.n (.n (.n (.n (.l 2199023253464) (.l 2181289196078)) .z) .z) (.n (.n (.n .z (.n (.l 2199023254087) (.l 2199023254087))) .z) .z)) (.n (.n (.l 1099802272951) (.n (.n (.l 2199023254576) (.l 2199023254087)) .z)) (.l 2199023253762)))))) (.n (.n (.n (.n (.n (.n (.l 1099511627776) (.l 2199023253762)) (.n (.n (.n (.n (.l 2199023254088) (.l 2199023254087)) .z) .z) (.l 2199023254087))) (.n (.l 2181293960489) (.n (.l 2199023253758) (.l 1099511627742)))) (.n (.n (.n (.l 2199023253356) (.l 2199023254575)) (.n (.n (.l 2199018554817) (.l 2199023253599)) .z)) (.n (.n (.l 2199023253274) (.n (.n (.l 2199023254575) (.l 2199023254087)) .z)) (.n (.n (.n .z (.n (.l 1099511627751) (.l 2199023253762))) .z) .z)))) (.n (.n (.n (.n (.l 1099511624961) (.n (.n (.l 2199023254088) (.l 2199023253599)) .z)) (.n (.l 2199023253356) (.l 2199023254575))) (.n (.n (.l 2199023253758) (.l 1099511627746)) (.l 2199023177815))) (.n (.n (.n (.l 2199023253600) (.l 2199023254087)) (.n (.n (.n (.l 2199023253518) (.l 2199023254575)) .z) .z)) (.n (.n (.n (.l 2198735011419) (.l 1099511627759)) .z) (.n (.n .z (.n (.n (.l 2199023254087) (.l 2199023254087)) .z)) (.l 2199023254576)))))) (.n (.n (.n (.n (.n (.l 1099511625661) (.l 2199023253762)) (.n (.n (.l 2199023253518) (.l 2199023253599)) .z)) (.n (.n (.l 2199023253437) (.l 2198734895899)) (.l 2199023254087))) (.n (.n (.l 2199023253762) (.n (.l 2181296152312) (.l 2199023254575))) (.n (.n (.n (.n (.l 2198734895899) (.l 2199023253517)) .z) (.n .z (.n (.l 2199023254575) (.l 2199023253599)))) (.n (.n (.n (.l 2199023254087) (.l 1100099848282)) .z) .z)))) (.n (.n (.n (.n (.l 2199023253600) (.n (.n (.l 2181298482527) (.l 2199023254575)) .z)) (.n (.n (.n (.n (.l 2199023253762) (.l 2199023253762)) .z) .z) .z)) (.n .z (.n (.l 2198734895899) (.l 2199023254575)))) (.n (.n (.n (.n (.n (.l 2199023253296) (.l 2181293809014)) .z) (.l 2199023254087)) (.n (.n (.l 2199023253762) (.l 2199023253437)) .z)) (.n (.n (.l 1099806957807) (.l 2199023254088)) (.n (.n (.n (.l 2199023254576) (.l 2199023253599)) .z) .z))))))) .z) .z)
def cL4 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1099511626312) (.l 2198444381741)) (.l 1099511625986)) .z)) (.n (.n (.n (.l 1099511626800) (.l 2198727772244)) (.l 1099511625741)) .z)) (.n (.l 1099511625986) (.l 1099511626311))) (.n (.n (.n (.l 1099511625986) (.l 1117240925758)) (.n (.n (.n (.l 1099511625688) (.l 1099511626799)) .z) (.l 1117245685326))) (.n (.l 1099511626799) (.l 1099511626304)))) (.n (.n (.n (.n (.l 1099511625742) (.l 1117245685326)) (.n (.l 1099511625986) (.l 2199023254088))) (.n (.n (.n (.n (.l 1099511625425) (.l 1099511626311)) .z) .z) (.n (.l 1099511625742) (.l 1099516328299)))) (.n (.n (.n .z (.n (.n (.l 1099799847452) (.l 1099511626799)) .z)) (.n (.n (.l 1099511625986) (.l 1099511625984)) .z)) (.n (.n (.l 1099511626311) (.l 1099511626304)) (.l 1099511626799))))) (.n (.n (.n (.n (.n (.l 1099511626312) (.l 1099511626311)) (.n (.n (.n (.n (.l 1099511625986) (.l 1099511625742)) .z) .z) (.l 1099516328299))) (.n (.l 2198732607446) (.l 2199023253030))) (.n (.n (.n (.l 1099511625527) (.l 1099511626304)) (.n (.n .z (.n (.l 1099511625740) (.l 1099511626799))) .z)) (.n (.l 1099511625986) (.n (.n (.n (.l 1099511626799) (.l 1099511626311)) .z) (.l 1117245685327))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1099511625742) (.l 1099511626799)) .z) .z) .z)) (.l 1099511626312)) (.n (.n (.l 1099511625688) (.n .z (.n (.l 1117245685326) (.l 1099511626311)))) (.l 1117238525943))) (.n (.n (.n (.n (.n (.l 1099511625742) (.l 1099511626799)) .z) .z) (.n (.n (.n .z (.n (.l 2198158550370) (.l 1099511626311))) .z) .z)) (.n (.n (.l 1099511626311) (.n (.n (.l 1099511626800) (.l 1099799872780)) .z)) (.l 1099511625984)))))) (.n (.n (.n (.n (.n (.n (.l 1099511626800) (.l 1099511625824)) (.n (.n (.n (.n (.l 1099511626312) (.l 1099511626311)) .z) .z) (.l 1117241071385))) (.n (.l 1099511625661) (.n (.l 1099511625982) (.l 1099511703558)))) (.n (.n (.n (.l 1099511625742) (.l 1099511626799)) (.n (.n (.l 1099511625823) (.l 1099511625986)) .z)) (.n (.n (.l 2199023252737) (.n (.n (.l 2199023255527) (.l 1099511626311)) .z)) (.n (.n (.n .z (.n (.l 1099511626799) (.l 2198727921290))) .z) .z)))) (.n (.n (.n (.n (.l 1099511625498) (.n (.n (.l 1099511626312) (.l 1099799868328)) .z)) (.n (.l 1099511625741) (.l 1099799985474))) (.n (.n (.l 1099511625986) (.l 1099511626799)) (.l 2199023255518))) (.n (.n (.n (.l 1099511625986) (.l 1099511625823)) (.n (.n (.n (.l 1099511625580) (.l 1099511626799)) .z) .z)) (.n (.n (.n (.l 1099511625823) (.l 1099511626799)) .z) (.n (.n .z (.n (.n (.l 1099511626311) (.l 1117236397872)) .z)) (.l 2199023255552)))))) (.n (.n (.n (.n (.n (.l 1099511625986) (.l 1099511625982)) (.n (.n (.l 1099511625661) (.l 1099511626311)) .z)) (.n (.n (.l 1099511625742) (.l 1099799985474)) (.l 1099511626311))) (.n (.n (.l 2199023253437) (.n (.l 1099511626311) (.l 2199023255535))) (.n (.n (.n (.n (.l 1099511626799) (.l 1099511625580)) .z) (.n .z (.n (.l 1099511626799) (.l 1099516325580)))) (.n (.n (.n (.l 1099511625823) (.l 1099511625986)) .z) .z)))) (.n (.n (.n (.n (.l 1099511626312) (.n (.n (.l 1099511626311) (.l 2199023255522)) .z)) (.n (.n (.n (.n (.l 1099511625986) (.l 2198435030815)) .z) .z) .z)) (.n .z (.n (.l 1099511626799) (.l 1099799985474)))) (.n (.n (.n (.n (.n (.l 1099511625520) (.l 1099511626311)) .z) (.l 1117238728087)) (.n (.n (.l 1099511625823) (.l 1117240918754)) .z)) (.n (.n (.l 1099511625986) (.l 1099511625824)) (.n (.n (.n (.l 1099511626800) (.l 1099511626311)) .z) .z))))))) .z) .z)
def cL5 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1786706393489) (.l 2199014190781)) (.l 1500164818857)) .z)) (.n (.n (.n (.l 1466015502399) (.l 2198756508864)) (.l 1109659345023)) .z)) (.n (.l 1666370949482) (.l 1560290112083))) (.n (.n (.n (.l 1495335811777) (.l 1655618093226)) (.n (.n (.n (.l 1753958592954) (.l 1832519378324)) .z) (.l 1838523096055))) (.n (.l 1472007694253) (.l 1787454581871)))) (.n (.n (.n (.n (.l 1099511625243) (.l 1838523096055)) (.n (.l 1497749523480) (.l 2199023253966))) (.n (.n (.n (.n (.l 1646589717094) (.l 1557641105632)) .z) .z) (.n (.l 1810528434746) (.l 1474998252706)))) (.n (.n (.n .z (.n (.n (.l 1563018539480) (.l 1832519378324)) .z)) (.n (.n (.l 1646824080565) (.l 1668789100446)) .z)) (.n (.n (.l 1786706393488) (.l 1787454581871)) (.l 1469013763656))))) (.n (.n (.n (.n (.n (.l 1099511625905) (.l 1560290836392)) (.n (.n (.n (.n (.l 1666370953918) (.l 1810527727572)) .z) .z) (.l 1474995335597))) (.n (.l 2199018712611) (.l 2199023253165))) (.n (.n (.n (.l 1661593936979) (.l 1787454581871)) (.n (.n .z (.n (.l 1574307643459) (.l 1469010774393))) .z)) (.n (.l 1646791193176) (.n (.n (.n (.l 1832519378324) (.l 1113861370582)) .z) (.l 1838523096055))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1810529145066) (.l 1472004741307)) .z) .z) .z)) (.l 1557641471047)) (.n (.n (.l 1753958018986) (.n .z (.n (.l 1838523096055) (.l 1120952869843)))) (.l 1655583523150))) (.n (.n (.n (.n (.n (.l 1572064076765) (.l 1466012476331)) .z) .z) (.n (.n (.n .z (.n (.l 2199009688330) (.l 1786706393488))) .z) .z)) (.n (.n (.l 1106714327824) (.n (.n (.l 1832519378324) (.l 1563019615676)) .z)) (.l 1668789104815)))))) (.n (.n (.n (.n (.n (.n (.l 1099511626312) (.l 1814194183869)) (.n (.n (.n (.n (.l 1539316277226) (.l 1722476266882)) .z) .z) (.l 1730146779176))) (.n (.l 1718903175633) (.n (.l 1646729164708) (.l 1123238935924)))) (.n (.n (.n (.l 1559037675725) (.l 1652086701026)) (.n (.n (.l 1832519377836) (.l 1523020622111)) .z)) (.n (.n (.l 2199023252908) (.n (.n (.l 2199023254575) (.l 1547035486547)) .z)) (.n (.n (.n .z (.n (.l 1111472481668) (.l 2198775995099))) .z) .z)))) (.n (.n (.n (.n (.l 1099511624999) (.n (.n (.l 1722568215206) (.l 1525159243829)) .z)) (.n (.l 1562082872750) (.l 1654958797108))) (.n (.n (.l 1644158173096) (.l 1117379645689)) (.l 2199023254575))) (.n (.n (.n (.l 1520991083151) (.l 1832519377836)) (.n (.n (.n (.l 1711747624027) (.l 1649267440443)) .z) .z)) (.n (.n (.n (.l 1814194183869) (.l 1105516716300)) .z) (.n (.n .z (.n (.n (.l 1543200983024) (.l 1730055452510)) .z)) (.l 2199023254576)))))) (.n (.n (.n (.n (.n (.l 1099511625570) (.l 1646747959034)) (.n (.n (.l 1718903175905) (.l 1467517021015)) .z)) (.n (.n (.l 1601621935640) (.l 1654958797108)) (.l 1722522044397))) (.n (.n (.l 2199023253500) (.n (.l 1543200889758) (.l 2199023254575))) (.n (.n (.n (.n (.l 1649267440443) (.l 1711710475763)) .z) (.n .z (.n (.l 1652086701026) (.l 1470576138232)))) (.n (.n (.n (.l 1832519377836) (.l 1117709209782)) .z) .z)))) (.n (.n (.n (.n (.l 1466015501944) (.n (.n (.l 1547035394608) (.l 2199023254575)) .z)) (.n (.n (.n (.n (.l 1644177108140) (.l 2198530578790)) .z) .z) .z)) (.n .z (.n (.l 1652086701026) (.l 1654958797108)))) (.n (.n (.n (.n (.n (.l 1643226912491) (.l 1539316182614)) .z) (.l 1730100920166)) (.n (.n (.l 1814194183869) (.l 1611147963577)) .z)) (.n (.n (.l 1108665267464) (.l 1832519377836)) (.n (.n (.n (.l 1649267440444) (.l 1469036902732)) .z) .z))))))) .z) .z)
def cL6 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 2199023254088) (.l 2199023254087)) (.l 1891300013264)) .z)) (.n (.n (.n (.l 1832519378487) (.l 2198867134652)) (.l 1116033999600)) .z)) (.n (.l 2076855245483) (.l 1973525690755))) (.n (.n (.n (.l 1883829920250) (.l 2059488649950)) (.n (.n (.n (.l 2160845766432) (.l 2199023254575)) .z) (.l 2199023254575))) (.n (.l 1844060591174) (.l 2199023254087)))) (.n (.n (.n (.n (.l 1099511624990) (.l 2199023254575)) (.n (.l 1887584969181) (.l 2199023254088))) (.n (.n (.n (.n (.l 2052810645794) (.l 1969946455566)) .z) .z) (.n (.l 2199023253762) (.l 1849691972606)))) (.n (.n (.n .z (.n (.n (.l 1977047658677) (.l 2199023254575)) .z)) (.n (.n (.l 2057308421696) (.l 2078857905000)) .z)) (.n (.n (.l 2199023254087) (.l 2199023254087)) (.l 1838336900329))))) (.n (.n (.n (.n (.n (.l 1099511625783) (.l 1973537470987)) (.n (.n (.n (.n (.l 2076855295066) (.l 2199023253762)) .z) .z) (.l 1849597474691))) (.n (.l 2199023254087) (.l 2199023253418))) (.n (.n (.n (.l 2067814865611) (.l 2199023254087)) (.n (.n .z (.n (.l 1981823694946) (.l 1838240853442))) .z)) (.n (.l 2057270638088) (.n (.n (.n (.l 2199023254575) (.l 1128888606061)) .z) (.l 2199023254575))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2199023253762) (.l 1843965322999)) .z) .z) .z)) (.l 1969958331573)) (.n (.n (.l 2160845760541) (.n .z (.n (.l 2199023254575) (.l 1143291872327)))) (.l 2059451168611))) (.n (.n (.n (.n (.n (.l 1978951250176) (.l 1832422544330)) .z) .z) (.n (.n (.n .z (.n (.l 2199023254087) (.l 2199023254087))) .z) .z)) (.n (.n (.l 1114295965800) (.n (.n (.l 2199023254576) (.l 1977059344170)) .z)) (.l 2078857953875)))))) (.n (.n (.n (.n (.n (.n (.l 1099511626312) (.l 2199023253762)) (.n (.n (.n (.n (.l 2015771316043) (.l 2199023254087)) .z) .z) (.l 2199023254087))) (.n (.l 2107397282171) (.n (.l 2123917063899) (.l 1146568235903)))) (.n (.n (.n (.l 2010884597047) (.l 2199023254575)) (.n (.n (.l 2199023254087) (.l 1908260287738)) .z)) (.n (.n (.l 2199023253157) (.n (.n (.l 2199023254575) (.l 2021724359538)) .z)) (.n (.n (.n .z (.n (.l 1123240966375) (.l 2199023253762))) .z) .z)))) (.n (.n (.n (.n (.l 1099511624750) (.n (.n (.l 2199023254088) (.l 1910695392879)) .z)) (.n (.l 2013338041972) (.l 2199023254575))) (.n (.n (.l 2122668091082) (.l 1134954783623)) (.l 2199023254575))) (.n (.n (.n (.l 1905820152907) (.l 2199023254087)) (.n (.n (.n (.l 2163594545501) (.l 2199023254575)) .z) .z)) (.n (.n (.n (.l 2199023253762) (.l 1111426625939)) .z) (.n (.n .z (.n (.n (.l 2018772418580) (.l 2199023254087)) .z)) (.l 2199023254576)))))) (.n (.n (.n (.n (.n (.l 1099511625308) (.l 2123917250115)) (.n (.n (.l 2107397284496) (.l 1834757574704)) .z)) (.n (.n (.l 1990116044169) (.l 2199023254575)) (.l 2199023254087))) (.n (.n (.l 2199023253762) (.n (.l 2018770875838) (.l 2199023254575))) (.n (.n (.n (.n (.l 2199023254575) (.l 2163593955133)) .z) (.n .z (.n (.l 2199023254575) (.l 1839294836885)))) (.n (.n (.n (.l 2199023254087) (.l 1131311281692)) .z) .z)))) (.n (.n (.n (.n (.l 1832519377836) (.n (.n (.l 2021722835639) (.l 2199023254575)) .z)) (.n (.n (.n (.n (.l 2122668279590) (.l 2199023253762)) .z) .z) .z)) (.n .z (.n (.l 2199023254575) (.l 2199023254575)))) (.n (.n (.n (.n (.n (.l 2095723457146) (.l 2015769754202)) .z) (.l 2199023254087)) (.n (.n (.l 2199023253762) (.l 1993378040768)) .z)) (.n (.n (.l 1115526264873) (.l 2199023254088)) (.n (.n (.n (.l 2199023254576) (.l 1837016477539)) .z) .z))))))) .z) .z)
def cL7 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 2199023254576) (.l 2199023254575)) (.l 2199023253851)) .z)) (.n (.n (.n (.l 2199023255552) (.l 2199023253762)) (.l 1117536398831)) .z)) (.n (.l 2199023254087) (.l 2199023254575))) (.n (.n (.n (.l 2199023253844) (.l 2199023254087)) (.n (.n (.n (.l 2199023253762) (.l 2199023255522)) .z) (.l 2199023255527))) (.n (.l 2199023255527) (.l 2199023254575)))) (.n (.n (.n (.n (.l 1099511625010) (.l 2199023255518)) (.n (.l 2199023253847) (.l 2199023254576))) (.n (.n (.n (.n (.l 2199023253498) (.l 2199023254575)) .z) .z) (.n (.l 2199023254087) (.l 2199023255522)))) (.n (.n (.n .z (.n (.n (.l 2199023254575) (.l 2199023255535)) .z)) (.n (.n (.l 2199023254088) (.l 2199023254087)) .z)) (.n (.n (.l 2199023254575) (.l 2199023254575)) (.l 2199023255535))))) (.n (.n (.n (.n (.n (.l 1099511625824) (.l 2199023254575)) (.n (.n (.n (.n (.l 2199023254088) (.l 2199023254087)) .z) .z) (.l 2199023255518))) (.n (.l 2199023254575) (.l 2199023253762))) (.n (.n (.n (.l 2199023253396) (.l 2199023254575)) (.n (.n .z (.n (.l 2199023253709) (.l 2199023255527))) .z)) (.n (.l 2199023254087) (.n (.n (.n (.l 2199023255527) (.l 1135256455282)) .z) (.l 2199023255535))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2199023254088) (.l 2199023255522)) .z) .z) .z)) (.l 2199023254576)) (.n (.n (.l 2199023253762) (.n .z (.n (.l 2199023255522) (.l 1152690680117)))) (.l 2199023254087))) (.n (.n (.n (.n (.n (.l 2199023253708) (.l 2199023255535)) .z) .z) (.n (.n (.n .z (.n (.l 2199023254575) (.l 2199023254575))) .z) .z)) (.n (.n (.l 1117531717553) (.n (.n (.l 2199023255552) (.l 2199023254575)) .z)) (.l 2199023254087)))))) (.n (.n (.n (.n (.n (.n (.l 1099511626800) (.l 2199023254088)) (.n (.n (.n (.n (.l 2199023254576) (.l 2199023254575)) .z) .z) (.l 2199023254575))) (.n (.l 2199023253762) (.n (.l 2199023254087) (.l 1168736438100)))) (.n (.n (.n (.l 2199023253600) (.l 2199023255527)) (.n (.n (.l 2199023254575) (.l 2199023253927)) .z)) (.n (.n (.l 2199023253469) (.n (.n (.l 2199023255527) (.l 2199023254575)) .z)) (.n (.n (.n .z (.n (.l 1134691385180) (.l 2199023254087))) .z) .z)))) (.n (.n (.n (.n (.l 1099511624766) (.n (.n (.l 2199023254576) (.l 2199023253930)) .z)) (.n (.l 2199023253602) (.l 2199023255522))) (.n (.n (.l 2199023254087) (.l 1151853427856)) (.l 2199023255518))) (.n (.n (.n (.l 2199023253925) (.l 2199023254575)) (.n (.n (.n (.l 2199023253762) (.l 2199023255535)) .z) .z)) (.n (.n (.n (.l 2199023254087) (.l 1117245685327)) .z) (.n (.n .z (.n (.n (.l 2199023254575) (.l 2199023254575)) .z)) (.l 2199023255552)))))) (.n (.n (.n (.n (.n (.l 1099511625336) (.l 2199023254087)) (.n (.n (.l 2199023253762) (.l 2199023254095)) .z)) (.n (.n (.l 2199023253681) (.l 2199023255518)) (.l 2199023254575))) (.n (.n (.l 2199023254088) (.n (.l 2199023254575) (.l 2199023255535))) (.n (.n (.n (.n (.l 2199023255527) (.l 2199023253762)) .z) (.n .z (.n (.l 2199023255535) (.l 2199023254110)))) (.n (.n (.n (.l 2199023254575) (.l 1135265405570)) .z) .z)))) (.n (.n (.n (.n (.l 2199023254088) (.n (.n (.l 2199023254575) (.l 2199023255522)) .z)) (.n (.n (.n (.n (.l 2199023254088) (.l 2199023254087)) .z) .z) .z)) (.n .z (.n (.l 2199023255522) (.l 2199023255527)))) (.n (.n (.n (.n (.n (.l 2199023253491) (.l 2199023254575)) .z) (.l 2199023254575)) (.n (.n (.l 2199023254087) (.l 2199023253682)) .z)) (.n (.n (.l 1117536257274) (.l 2199023254576)) (.n (.n (.n (.l 2199023255552) (.l 2199023254102)) .z) .z))))))) .z) .z)
def cL : Tree := .n (.n (.n cL0 cL4) (.n cL2 cL6)) (.n (.n cL1 cL5) (.n cL3 cL7))
def cU0 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1099511628752) (.l 2163278428046)) (.l 1099511629241)) .z)) (.n (.n (.n (.l 1099511627776) (.l 2180998484497)) (.l 1099511629566)) .z)) (.n (.l 1099511629241) (.l 1099511628753))) (.n (.n (.n (.l 1099511629240) (.l 1099511629241)) (.n (.n (.n (.l 1099511629620) (.l 1099511627806)) .z) (.l 1099511627801))) (.n (.l 1099511627801) (.l 1099511628753)))) (.n (.n (.n (.n (.l 1099511629566) (.l 1099511627810)) (.n (.l 1099511629241) (.l 2199023257504))) (.n (.n (.n (.n (.l 1099511629932) (.l 1099511628753)) .z) .z) (.n (.l 1099511629481) (.l 1099511627806)))) (.n (.n (.n .z (.n (.n (.l 1099511628753) (.l 1099511627793)) .z)) (.n (.n (.l 1099511629240) (.l 1099511629241)) .z)) (.n (.n (.l 1099511628753) (.l 1099511628753)) (.l 1099511627793))))) (.n (.n (.n (.n (.n (.l 1099511628752) (.l 1099511628753)) (.n (.n (.n (.n (.l 1099511629240) (.l 1099511629477)) .z) .z) (.l 1099511627810))) (.n (.l 2181003165775) (.l 2199023258318))) (.n (.n (.n (.l 1099511629830) (.l 1099511628753)) (.n (.n .z (.n (.l 1099511629566) (.l 1099511627801))) .z)) (.n (.l 1099511629241) (.n (.n (.n (.l 1099511627801) (.l 1099511628753)) .z) (.l 1099511627793))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1099511629484) (.l 1099511627806)) .z) .z) .z)) (.l 1099511628752)) (.n (.n (.l 1099511629619) (.n .z (.n (.l 1099511627806) (.l 1099511628753)))) (.l 1099511629241))) (.n (.n (.n (.n (.n (.l 1099511629566) (.l 1099511627793)) .z) .z) (.n (.n (.n .z (.n (.l 2145844203211) (.l 1099511628753))) .z) .z)) (.n (.n (.l 1099511628753) (.n (.n (.l 1099511627776) (.l 1099511628753)) .z)) (.l 1099511629241)))))) (.n (.n (.n (.n (.n (.n (.l 1099511627776) (.l 1099511629403)) (.n (.n (.n (.n (.l 1099511628752) (.l 1099511628753)) .z) .z) (.l 1099511628753))) (.n (.l 1099511629646) (.n (.l 1099511629241) (.l 1099511627810)))) (.n (.n (.n (.l 1099511629566) (.l 1099511627801)) (.n (.n (.l 1099511629218) (.l 1099511629241)) .z)) (.n (.n (.l 2199023258562) (.n (.n (.l 2163843498148) (.l 1099511628753)) .z)) (.n (.n (.n .z (.n (.l 1099511627801) (.l 2180998626054))) .z) .z)))) (.n (.n (.n (.n (.l 1099511629859) (.n (.n (.l 1099511628752) (.l 1099511629241)) .z)) (.n (.l 1099511629566) (.l 1099511627806))) (.n (.n (.l 1099511629241) (.l 1099511627806)) (.l 2129798445228))) (.n (.n (.n (.l 1099511629240) (.l 1099511629233)) (.n (.n (.n (.l 1099511629728) (.l 1099511627793)) .z) .z)) (.n (.n (.n (.l 1099511629398) (.l 1099511627793)) .z) (.n (.n .z (.n (.n (.l 1099511628753) (.l 1099511628753)) .z)) (.l 2199023256528)))))) (.n (.n (.n (.n (.n (.l 1099511629240) (.l 1099511629241)) (.n (.n (.l 1099511629647) (.l 1099511628753)) .z)) (.n (.n (.l 1099511629566) (.l 1099511627810)) (.l 1099511628753))) (.n (.n (.l 2199023257992) (.n (.l 1099511628753) (.l 2181289198001))) (.n (.n (.n (.n (.l 1099511627801) (.l 1099511629726)) .z) (.n .z (.n (.l 1099511627793) (.l 1099511628753)))) (.n (.n (.n (.l 1099511629226) (.l 1099511629241)) .z) .z)))) (.n (.n (.n (.n (.l 1099511628752) (.n (.n (.l 1099511628753) (.l 2146681455472)) .z)) (.n (.n (.n (.n (.l 1099511629240) (.l 2163269477758)) .z) .z) .z)) (.n .z (.n (.l 1099511627806) (.l 1099511627801)))) (.n (.n (.n (.n (.n (.l 1099511629837) (.l 1099511628753)) .z) (.l 1099511628753)) (.n (.n (.l 1099511629401) (.l 1099511629566)) .z)) (.n (.n (.l 1099511629241) (.l 1099511629240)) (.n (.n (.n (.l 1099511627776) (.l 1099511628753)) .z) .z))))))) .z) .z)
def cU1 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1328576551755) (.l 2169646277267)) (.l 1099511629566)) .z)) (.n (.n (.n (.l 1099511628752) (.l 2182500883728)) (.l 1099667748676)) .z)) (.n (.l 1239046233378) (.l 1099511629241))) (.n (.n (.n (.l 1099511629566) (.l 1221679637845)) (.n (.n (.n (.l 1319583633152) (.l 1448842910722)) .z) (.l 1460294029886))) (.n (.l 1099511628753) (.l 1321487224651)))) (.n (.n (.n (.n (.l 1099511629910) (.l 1448937408637)) (.n (.l 1099511629566) (.l 2199023257545))) (.n (.n (.n (.n (.l 1230720017717) (.l 1099511629241)) .z) .z) (.n (.l 1410949914147) (.l 1099511628753)))) (.n (.n (.n .z (.n (.n (.l 1099511629241) (.l 1460197982999)) .z)) (.n (.n (.l 1221679588262) (.l 1239083714717)) .z)) (.n (.n (.l 1321475539158) (.l 1328588427762)) (.l 1099511628753))))) (.n (.n (.n (.n (.n (.l 1099511629240) (.l 1099511629241)) (.n (.n (.n (.n (.l 1241226461632) (.l 1407234870064)) .z) .z) (.l 1099511628753))) (.n (.l 2184238917528) (.l 2199023258338))) (.n (.n (.n (.l 1245724237534) (.l 1325009192573)) (.n (.n .z (.n (.l 1137689122787) (.l 1099511628753))) .z)) (.n (.l 1219676929453) (.n (.n (.n (.l 1454474292154) (.l 1099511629241)) .z) (.l 1466112338998))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1414704963078) (.l 1099511628753)) .z) .z) .z)) (.l 1099511629240)) (.n (.n (.l 1316711188382) (.n .z (.n (.l 1454569560329) (.l 1099511629241)))) (.l 1219676978328))) (.n (.n (.n (.n (.n (.l 1137689116896) (.l 1099511628753)) .z) .z) (.n (.n (.n .z (.n (.l 2155243011001) (.l 1324997412341))) .z) .z)) (.n (.n (.l 1099511629241) (.n (.n (.l 1466015504841) (.l 1099511629241)) .z)) (.l 1241264245240)))))) (.n (.n (.n (.n (.n (.n (.l 1099511628752) (.l 1392714730421)) (.n (.n (.n (.n (.l 1099511629240) (.l 1276810523790)) .z) .z) (.l 1282765129126))) (.n (.l 1305156842560) (.n (.l 1174617819429) (.l 1099511628753)))) (.n (.n (.n (.l 1134940337827) (.l 1099511628753)) (.n (.n (.l 1459240046443) (.l 1099511629566)) .z)) (.n (.n (.l 2199023258578) (.n (.n (.l 2175293916953) (.l 1099511629241)) .z)) (.n (.n (.n .z (.n (.l 1099511628753) (.l 2183008618455))) .z) .z)))) (.n (.n (.n (.n (.l 1099511630171) (.n (.n (.l 1282763567285) (.l 1099511629566)) .z)) (.n (.l 1134940928195) (.l 1099511628753))) (.n (.n (.l 1174617633213) (.l 1099511628753)) (.l 2151966647425))) (.n (.n (.n (.l 1099511629566) (.l 1463777308624)) (.n (.n (.n (.l 1287650286281) (.l 1099511628753)) .z) .z)) (.n (.n (.n (.l 1387839490449) (.l 1099511628753)) .z) (.n (.n .z (.n (.n (.l 1099511629241) (.l 1276812047689)) .z)) (.l 2199023257016)))))) (.n (.n (.n (.n (.n (.l 1099511629566) (.l 1175866792246)) (.n (.n (.l 1308418839159) (.l 1099511629241)) .z)) (.n (.n (.l 1191137598832) (.l 1099511628753)) (.l 1279762464748))) (.n (.n (.l 2199023258020) (.n (.l 1099511629241) (.l 2187108257389))) (.n (.n (.n (.n (.l 1099511628753) (.l 1285196841356)) .z) (.n .z (.n (.l 1099511628753) (.l 1099511629241)))) (.n (.n (.n (.l 1461518405789) (.l 1099511629566)) .z) .z)))) (.n (.n (.n (.n (.l 1099511629240) (.n (.n (.l 1099511629241) (.l 2163580099705)) .z)) (.n (.n (.n (.n (.l 1175866603738) (.l 2167223601636)) .z) .z) .z)) (.n .z (.n (.l 1099511628753) (.l 1099511628753)))) (.n (.n (.n (.n (.n (.l 1202811426182) (.l 1099511629241)) .z) (.l 1279764007490)) (.n (.n (.l 1390274595590) (.l 1191137601157)) .z)) (.n (.n (.l 1099511629566) (.l 1466015505492)) (.n (.n (.n (.l 1099511628752) (.l 1099511629241)) .z) .z))))))) .z) .z)
def cU2 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1740893412281) (.l 2184673512746)) (.l 1488007155756)) .z)) (.n (.n (.n (.l 1466015505004) (.l 2188875538305)) (.l 1099778374464)) .z)) (.n (.l 1642916790102) (.l 1511080301457))) (.n (.n (.n (.l 1488005738262) (.l 1632163933846)) (.n (.n (.n (.l 1726470806563) (.l 1823536630622)) .z) (.l 1829524108935))) (.n (.l 1466015505004) (.l 1735516343848)))) (.n (.n (.n (.n (.l 1099511630163) (.l 1823539547731)) (.n (.l 1488006448582) (.l 2199023257423))) (.n (.n (.n (.n (.l 1636940946349) (.l 1511080301457)) .z) .z) (.n (.l 1800785359848) (.l 1466015505004)))) (.n (.n (.n .z (.n (.n (.l 1511080301457) (.l 1829521119672)) .z)) (.n (.n (.l 1632163929410) (.l 1642951360178)) .z)) (.n (.n (.l 1735515267652) (.l 1740893777696)) (.l 1466015505004))))) (.n (.n (.n (.n (.n (.l 1099511629362) (.l 1511828489840)) (.n (.n (.n (.n (.l 1651710802763) (.l 1798370064471)) .z) .z) (.l 1460011787273))) (.n (.l 2191820555504) (.l 2199023258085))) (.n (.n (.n (.l 1651945166234) (.l 1738244771245)) (.n (.n .z (.n (.l 1544576864342) (.l 1460011787273))) .z)) (.n (.l 1629745778513) (.n (.n (.n (.l 1826527189075) (.l 1099520692547)) .z) (.l 1832522406997))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1803199071551) (.l 1460011787273)) .z) .z) .z)) (.l 1511828489839)) (.n (.n (.l 1724227239869) (.n .z (.n (.l 1826530142021) (.l 1099525194998)))) (.l 1629745782882))) (.n (.n (.n (.n (.n (.l 1544576290374) (.l 1460011787273)) .z) .z) (.n (.n (.n .z (.n (.l 2177582013485) (.l 1738244046936))) .z) .z)) (.n (.n (.l 1099516170717) (.n (.n (.l 1832519380929) (.l 1511828489840)) .z)) (.l 1651743690152)))))) (.n (.n (.n (.n (.n (.n (.l 1099511628752) (.l 1777543800177)) (.n (.n (.n (.n (.l 1575966668122) (.l 1751499396781)) .z) .z) (.l 1759218700714))) (.n (.l 1687386919751) (.n (.l 1651805718620) (.l 1099511628753)))) (.n (.n (.n (.l 1586787259301) (.l 1646448182302)) (.n (.n (.l 1827958745096) (.l 1484340699459)) .z)) (.n (.n (.l 2199023258329) (.n (.n (.l 2187062401660) (.l 1576058616446)) .z)) (.n (.n (.n .z (.n (.l 1099511628753) (.l 2189869615864))) .z) .z)))) (.n (.n (.n (.n (.l 1099511630420) (.n (.n (.l 1759218606102) (.l 1484340699459)) .z)) (.n (.l 1586824407565) (.l 1646448182302))) (.n (.n (.l 1651786924294) (.l 1099511628753)) (.l 2175295947404))) (.n (.n (.n (.l 1484340699459) (.l 1831017862313)) (.n (.n (.n (.l 1739497207603) (.l 1646448182302)) .z) .z)) (.n (.n (.n (.l 1773375639499) (.l 1099511628753)) .z) (.n (.n .z (.n (.n (.l 1576012838931) (.l 1751499488720)) .z)) (.l 2199023257016)))))) (.n (.n (.n (.n (.n (.l 1099511629828) (.l 1654376710232)) (.n (.n (.l 1696912947688) (.l 1466015505492)) .z)) (.n (.n (.l 1579631707423) (.l 1643576086220)) (.l 1755333900304))) (.n (.n (.l 2199023257758) (.n (.l 1568433963162) (.l 2193018167028))) (.n (.n (.n (.n (.l 1643576086220) (.l 1736452010578)) .z) (.n .z (.n (.l 1649267442885) (.l 1466015505492)))) (.n (.n (.n (.l 1829497980596) (.l 1100004304538)) .z) .z)))) (.n (.n (.n (.n (.l 1466015505492) (.n (.n (.l 1568479430818) (.l 2181155237639)) .z)) (.n (.n (.n (.n (.l 1654357775188) (.l 2180825673546)) .z) .z) .z)) (.n .z (.n (.l 1643576086220) (.l 1649267442885)))) (.n (.n (.n (.n (.n (.l 1655307970837) (.l 1568388104152)) .z) (.l 1755333993570)) (.n (.n (.l 1775514261217) (.l 1579631707695)) .z)) (.n (.n (.l 1099758888229) (.l 1832519381384)) (.n (.n (.n (.l 1649267442884) (.l 1466015505492)) .z) .z))))))) .z) .z)
def cU3 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 2199023257016) (.l 2199023257017)) (.l 2199023257586)) .z)) (.n (.n (.n (.l 2199023256528) (.l 2199023257587)) (.l 1099807111084)) .z)) (.n (.l 2181293957570) (.l 2199023257024))) (.n (.n (.n (.l 2199023257586) (.l 2199023257342)) (.n (.n (.n (.l 2199023257586) (.l 2199018555029)) .z) (.l 2199023256529))) (.n (.l 2199023256529) (.l 2198735035876)))) (.n (.n (.n (.n (.l 1099511630298) (.l 2199018555029)) (.n (.l 2199023257586) (.l 2199023257016))) (.n (.n (.n (.n (.l 2199023257801) (.l 2199023257024)) .z) .z) (.n (.l 2199023257342) (.l 2199023256529)))) (.n (.n (.n .z (.n (.n (.l 2199023257024) (.l 2199023256529)) .z)) (.n (.n (.l 2199023257342) (.l 2181296357385)) .z)) (.n (.n (.l 2198735010548) (.l 2199023257017)) (.l 2199023256529))))) (.n (.n (.n (.n (.n (.l 1099511629240) (.l 2199023257017)) (.n (.n (.n (.n (.l 2199023257342) (.l 2199023257342)) .z) .z) (.l 2181289198002))) (.n (.l 2199023257017) (.l 2199023257586))) (.n (.n (.n (.l 2199023257903) (.l 2199023257017)) (.n (.n .z (.n (.l 2199023257640) (.l 2181289198002))) .z)) (.n (.l 2199023257344) (.n (.n (.n (.l 2199023256529) (.l 1100090501587)) .z) (.l 2199023256529))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2199023257342) (.l 2181289198002)) .z) .z) .z)) (.l 2199023257016)) (.n (.n (.l 2199023257588) (.n .z (.n (.l 2199023256529) (.l 1100376332958)))) (.l 2199023257344))) (.n (.n (.n (.n (.n (.l 2199023257640) (.l 2181289198001)) .z) .z) (.n (.n (.n .z (.n (.l 2199023257017) (.l 2199023257017))) .z) .z)) (.n (.n (.l 1099802275882) (.n (.n (.l 2199023256528) (.l 2199023257017)) .z)) (.l 2199023257342)))))) (.n (.n (.n (.n (.n (.n (.l 1099511627776) (.l 2199023257342)) (.n (.n (.n (.n (.l 2199023257016) (.l 2199023257017)) .z) .z) (.l 2199023257017))) (.n (.l 2181293964574) (.n (.l 2199023257346) (.l 1099511627810)))) (.n (.n (.n (.l 2199023257748) (.l 2199023256529)) (.n (.n (.l 2199018557748) (.l 2199023257505)) .z)) (.n (.n (.l 2199023257830) (.n (.n (.l 2199023256529) (.l 2199023257017)) .z)) (.n (.n (.n .z (.n (.l 1099511627801) (.l 2199023257342))) .z) .z)))) (.n (.n (.n (.n (.l 1099511630591) (.n (.n (.l 2199023257016) (.l 2199023257505)) .z)) (.n (.l 2199023257748) (.l 2199023256529))) (.n (.n (.l 2199023257346) (.l 1099511627806)) (.l 2199023179770))) (.n (.n (.n (.l 2199023257504) (.l 2199023257017)) (.n (.n (.n (.l 2199023257586) (.l 2199023256529)) .z) .z)) (.n (.n (.n (.l 2198735015000) (.l 1099511627793)) .z) (.n (.n .z (.n (.n (.l 2199023257017) (.l 2199023257017)) .z)) (.l 2199023256528)))))) (.n (.n (.n (.n (.n (.l 1099511629891) (.l 2199023257342)) (.n (.n (.l 2199023257586) (.l 2199023257505)) .z)) (.n (.n (.l 2199023257667) (.l 2198734897854)) (.l 2199023257017))) (.n (.n (.l 2199023257342) (.n (.l 2181296155241) (.l 2199023256529))) (.n (.n (.n (.n (.l 2198734897854) (.l 2199023257587)) .z) (.n .z (.n (.l 2199023256529) (.l 2199023257505)))) (.n (.n (.n (.l 2199023257017) (.l 1100099852513)) .z) .z)))) (.n (.n (.n (.n (.l 2199023257504) (.n (.n (.l 2181298485456) (.l 2199023256529)) .z)) (.n (.n (.n (.n (.l 2199023257342) (.l 2199023257342)) .z) .z) .z)) (.n .z (.n (.l 2198734897854) (.l 2199023256529)))) (.n (.n (.n (.n (.n (.l 2199023257808) (.l 2181293811943)) .z) (.l 2199023257017)) (.n (.n (.l 2199023257342) (.l 2199023257667)) .z)) (.n (.n (.l 1099806962038) (.l 2199023257016)) (.n (.n (.n (.l 2199023256528) (.l 2199023257505)) .z) .z))))))) .z) .z)
def cU4 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1099511629240) (.l 2198444384670)) (.l 1099511629566)) .z)) (.n (.n (.n (.l 1099511628752) (.l 2198727777289)) (.l 1099511629811)) .z)) (.n (.l 1099511629566) (.l 1099511629241))) (.n (.n (.n (.l 1099511629566) (.l 1117240929349)) (.n (.n (.n (.l 1099511629864) (.l 1099511628753)) .z) (.l 1117245687251))) (.n (.l 1099511628753) (.l 1099511629248)))) (.n (.n (.n (.n (.l 1099511629810) (.l 1117245687251)) (.n (.l 1099511629566) (.l 2199023257016))) (.n (.n (.n (.n (.l 1099511630127) (.l 1099511629241)) .z) .z) (.n (.l 1099511629810) (.l 1099516330254)))) (.n (.n (.n .z (.n (.n (.l 1099799850383) (.l 1099511628753)) .z)) (.n (.n (.l 1099511629566) (.l 1099511629568)) .z)) (.n (.n (.l 1099511629241) (.l 1099511629248)) (.l 1099511628753))))) (.n (.n (.n (.n (.n (.l 1099511629240) (.l 1099511629241)) (.n (.n (.n (.n (.l 1099511629566) (.l 1099511629810)) .z) .z) (.l 1099516330254))) (.n (.l 2198732610377) (.l 2199023258074))) (.n (.n (.n (.l 1099511630025) (.l 1099511629248)) (.n (.n .z (.n (.l 1099511629812) (.l 1099511628753))) .z)) (.n (.l 1099511629566) (.n (.n (.n (.l 1099511628753) (.l 1099511629241)) .z) (.l 1117245687250))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1099511629810) (.l 1099511628753)) .z) .z) .z)) (.l 1099511629240)) (.n (.n (.l 1099511629864) (.n .z (.n (.l 1117245687251) (.l 1099511629241)))) (.l 1117238529534))) (.n (.n (.n (.n (.n (.l 1099511629810) (.l 1099511628753)) .z) .z) (.n (.n (.n .z (.n (.l 2198158553299) (.l 1099511629241))) .z) .z)) (.n (.n (.l 1099511629241) (.n (.n (.l 1099511628752) (.l 1099799875711)) .z)) (.l 1099511629568)))))) (.n (.n (.n (.n (.n (.n (.l 1099511628752) (.l 1099511629728)) (.n (.n (.n (.n (.l 1099511629240) (.l 1099511629241)) .z) .z) (.l 1117241074314))) (.n (.l 1099511629891) (.n (.l 1099511629570) (.l 1099511705513)))) (.n (.n (.n (.l 1099511629810) (.l 1099511628753)) (.n (.n (.l 1099511629729) (.l 1099511629566)) .z)) (.n (.n (.l 2199023258367) (.n (.n (.l 2199023255577) (.l 1099511629241)) .z)) (.n (.n (.n .z (.n (.l 1099511628753) (.l 2198727925521))) .z) .z)))) (.n (.n (.n (.n (.l 1099511630054) (.n (.n (.l 1099511629240) (.l 1099799871909)) .z)) (.n (.l 1099511629811) (.l 1099799987429))) (.n (.n (.l 1099511629566) (.l 1099511628753)) (.l 2199023255586))) (.n (.n (.n (.l 1099511629566) (.l 1099511629729)) (.n (.n (.n (.l 1099511629972) (.l 1099511628753)) .z) .z)) (.n (.n (.n (.l 1099511629729) (.l 1099511628753)) .z) (.n (.n .z (.n (.n (.l 1099511629241) (.l 1117236400801)) .z)) (.l 2199023255552)))))) (.n (.n (.n (.n (.n (.l 1099511629566) (.l 1099511629570)) (.n (.n (.l 1099511629891) (.l 1099511629241)) .z)) (.n (.n (.l 1099511629810) (.l 1099799987429)) (.l 1099511629241))) (.n (.n (.l 2199023257667) (.n (.l 1099511629241) (.l 2199023255569))) (.n (.n (.n (.n (.l 1099511628753) (.l 1099511629972)) .z) (.n .z (.n (.l 1099511628753) (.l 1099516328511)))) (.n (.n (.n (.l 1099511629729) (.l 1099511629566)) .z) .z)))) (.n (.n (.n (.n (.l 1099511629240) (.n (.n (.l 1099511629241) (.l 2199023255582)) .z)) (.n (.n (.n (.n (.l 1099511629566) (.l 2198435035046)) .z) .z) .z)) (.n .z (.n (.l 1099511628753) (.l 1099799987429)))) (.n (.n (.n (.n (.n (.l 1099511630032) (.l 1099511629241)) .z) (.l 1117238731016)) (.n (.n (.l 1099511629729) (.l 1117240922839)) .z)) (.n (.n (.l 1099511629566) (.l 1099511629728)) (.n (.n (.n (.l 1099511628752) (.l 1099511629241)) .z) .z))))))) .z) .z)
def cU5 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1786706396783) (.l 2199014193956)) (.l 1500164822848)) .z)) (.n (.n (.n (.l 1466015505004) (.l 2198756513639)) (.l 1109659350078)) .z)) (.n (.l 1666370953393) (.l 1560290115354))) (.n (.n (.n (.l 1495335815774) (.l 1655618097083)) (.n (.n (.n (.l 1753958597269) (.l 1832519380929)) .z) (.l 1838523098650))) (.n (.l 1472007696852) (.l 1787454585172)))) (.n (.n (.n (.n (.l 1099511630309) (.l 1838523098650)) (.n (.l 1497749527473) (.l 2199023257138))) (.n (.n (.n (.n (.l 1646589721843) (.l 1557641108903)) .z) .z) (.n (.l 1810528438757) (.l 1474998255303)))) (.n (.n (.n .z (.n (.n (.l 1563018542753) (.l 1832519380929)) .z)) (.n (.n (.l 1646824084418) (.l 1668789104357)) .z)) (.n (.n (.l 1786706396784) (.l 1787454585172)) (.l 1469013766259))))) (.n (.n (.n (.n (.n (.l 1099511629647) (.l 1560290839663)) (.n (.n (.n (.n (.l 1666370957829) (.l 1810527731583)) .z) .z) (.l 1474995338194))) (.n (.l 2199018715786) (.l 2199023257939))) (.n (.n (.n (.l 1661593941758) (.l 1787454585172)) (.n (.n .z (.n (.l 1574307647752) (.l 1469010776996))) .z)) (.n (.l 1646791197029) (.n (.n (.n (.l 1832519380929) (.l 1113861374311)) .z) (.l 1838523098650))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1810529149077) (.l 1472004743906)) .z) .z) .z)) (.l 1557641474318)) (.n (.n (.l 1753958023301) (.n .z (.n (.l 1838523098650) (.l 1120952873566)))) (.l 1655583527007))) (.n (.n (.n (.n (.n (.l 1572064081058) (.l 1466012478936)) .z) .z) (.n (.n (.n .z (.n (.l 2199009691505) (.l 1786706396784))) .z) .z)) (.n (.n (.l 1106714331561) (.n (.n (.l 1832519380929) (.l 1563019618949)) .z)) (.l 1668789108726)))))) (.n (.n (.n (.n (.n (.n (.l 1099511629240) (.l 1814194187792)) (.n (.n (.n (.n (.l 1539316280547) (.l 1722476270169)) .z) .z) (.l 1730146782461))) (.n (.l 1718903180002) (.n (.l 1646729168539) (.l 1123238938833)))) (.n (.n (.n (.l 1559037680124) (.l 1652086703471)) (.n (.n (.l 1832519381417) (.l 1523020625990)) .z)) (.n (.n (.l 2199023258196) (.n (.n (.l 2199023256529) (.l 1547035489866)) .z)) (.n (.n (.n .z (.n (.l 1111472484587) (.l 2198775999204))) .z) .z)))) (.n (.n (.n (.n (.l 1099511630553) (.n (.n (.l 1722568218493) (.l 1525159247708)) .z)) (.n (.l 1562082877149) (.l 1654958799555))) (.n (.n (.l 1644158176923) (.l 1117379648604)) (.l 2199023256529))) (.n (.n (.n (.l 1520991087030) (.l 1832519381417)) (.n (.n (.n (.l 1711747628426) (.l 1649267442885)) .z) .z)) (.n (.n (.n (.l 1814194187792) (.l 1105516719225)) .z) (.n (.n .z (.n (.n (.l 1543200986343) (.l 1730055455795)) .z)) (.l 2199023256528)))))) (.n (.n (.n (.n (.n (.l 1099511629982) (.l 1646747962865)) (.n (.n (.l 1718903180274) (.l 1467517024526)) .z)) (.n (.n (.l 1601621939947) (.l 1654958799555)) (.l 1722522047684))) (.n (.n (.l 2199023257604) (.n (.l 1543200893077) (.l 2199023256529))) (.n (.n (.n (.n (.l 1649267442885) (.l 1711710480162)) .z) (.n .z (.n (.l 1652086703471) (.l 1470576141735)))) (.n (.n (.n (.l 1832519381417) (.l 1117709214177)) .z) .z)))) (.n (.n (.n (.n (.l 1466015505459) (.n (.n (.l 1547035397927) (.l 2199023256529)) .z)) (.n (.n (.n (.n (.l 1644177111967) (.l 2198530582895)) .z) .z) .z)) (.n .z (.n (.l 1652086703471) (.l 1654958799555)))) (.n (.n (.n (.n (.n (.l 1643226917150) (.l 1539316185935)) .z) (.l 1730100923451)) (.n (.n (.l 1814194187792) (.l 1611147967892)) .z)) (.n (.n (.l 1108665271867) (.l 1832519381417)) (.n (.n (.n (.l 1649267442884) (.l 1469036906239)) .z) .z))))))) .z) .z)
def cU6 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 2199023257016) (.l 2199023257017)) (.l 1891300017265)) .z)) (.n (.n (.n (.l 1832519380766) (.l 2198867138921)) (.l 1116034005151)) .z)) (.n (.l 2076855249172) (.l 1973525693806))) (.n (.n (.n (.l 1883829924263) (.l 2059488653611)) (.n (.n (.n (.l 2160845770521) (.l 2199023256529)) .z) (.l 2199023256529))) (.n (.l 1844060593445) (.l 2199023257017)))) (.n (.n (.n (.n (.l 1099511630562) (.l 2199023256529)) (.n (.l 1887584973188) (.l 2199023257016))) (.n (.n (.n (.n (.l 2052810650347) (.l 1969946458619)) .z) .z) (.n (.l 2199023257342) (.l 1849691974871)))) (.n (.n (.n .z (.n (.n (.l 1977047661726) (.l 2199023256529)) .z)) (.n (.n (.l 2057308425359) (.l 2078857908687)) .z)) (.n (.n (.l 2199023257017) (.l 2199023257017)) (.l 1838336902604))))) (.n (.n (.n (.n (.n (.l 1099511629769) (.l 1973537474037)) (.n (.n (.n (.n (.l 2076855298755) (.l 2199023257342)) .z) .z) (.l 1849597476956))) (.n (.l 2199023257017) (.l 2199023257686))) (.n (.n (.n (.l 2067814870330) (.l 2199023257017)) (.n (.n .z (.n (.l 1981823699145) (.l 1838240855717))) .z)) (.n (.l 2057270641751) (.n (.n (.n (.l 2199023256529) (.l 1128888610020)) .z) (.l 2199023256529))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2199023257342) (.l 1843965325270)) .z) .z) .z)) (.l 1969958334624)) (.n (.n (.l 2160845764630) (.n .z (.n (.l 2199023256529) (.l 1143291876270)))) (.l 2059451172272))) (.n (.n (.n (.n (.n (.l 1978951254377) (.l 1832422546609)) .z) .z) (.n (.n (.n .z (.n (.l 2199023257017) (.l 2199023257017))) .z) .z)) (.n (.n (.l 1114295969773) (.n (.n (.l 2199023256528) (.l 1977059347219)) .z)) (.l 2078857957562)))))) (.n (.n (.n (.n (.n (.n (.l 1099511629240) (.l 2199023257342)) (.n (.n (.n (.n (.l 2015771319136) (.l 2199023257017)) .z) .z) (.l 2199023257017))) (.n (.l 2107397286322) (.n (.l 2123917067520) (.l 1146568238790)))) (.n (.n (.n (.l 2010884601440) (.l 2199023256529)) (.n (.n (.l 2199023257017) (.l 1908260291545)) .z)) (.n (.n (.l 2199023257947) (.n (.n (.l 2199023256529) (.l 2021724362625)) .z)) (.n (.n (.n .z (.n (.l 1123240969284) (.l 2199023257342))) .z) .z)))) (.n (.n (.n (.n (.l 1099511630802) (.n (.n (.l 2199023257016) (.l 1910695396682)) .z)) (.n (.l 2013338046361) (.l 2199023256529))) (.n (.n (.l 2122668094703) (.l 1134954786520)) (.l 2199023256529))) (.n (.n (.n (.l 1905820156716) (.l 2199023257017)) (.n (.n (.n (.l 2163594549590) (.l 2199023256529)) .z) .z)) (.n (.n (.n (.l 2199023257342) (.l 1111426628858)) .z) (.n (.n .z (.n (.n (.l 2018772421671) (.l 2199023257017)) .z)) (.l 2199023256528)))))) (.n (.n (.n (.n (.n (.l 1099511630244) (.l 2123917253736)) (.n (.n (.l 2107397288645) (.l 1834757578277)) .z)) (.n (.n (.l 1990116048380) (.l 2199023256529)) (.l 2199023257017))) (.n (.n (.l 2199023257342) (.n (.l 2018770878929) (.l 2199023256529))) (.n (.n (.n (.n (.l 2199023256529) (.l 2163593959222)) .z) (.n .z (.n (.l 2199023256529) (.l 1839294840440)))) (.n (.n (.n (.l 2199023257017) (.l 1131311286587)) .z) .z)))) (.n (.n (.n (.n (.l 1832519381417) (.n (.n (.l 2021722838726) (.l 2199023256529)) .z)) (.n (.n (.n (.n (.l 2122668283211) (.l 2199023257342)) .z) .z) .z)) (.n .z (.n (.l 2199023256529) (.l 2199023256529)))) (.n (.n (.n (.n (.n (.l 2095723461677) (.l 2015769757295)) .z) (.l 2199023257017)) (.n (.n (.l 2199023257342) (.l 1993378044979)) .z)) (.n (.n (.l 1115526269788) (.l 2199023257016)) (.n (.n (.n (.l 2199023256528) (.l 1837016481102)) .z) .z))))))) .z) .z)
def cU7 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 2199023256528) (.l 2199023256529)) (.l 2199023257253)) .z)) (.n (.n (.n (.l 2199023255552) (.l 2199023257342)) (.l 1117536404332)) .z)) (.n (.l 2199023257017) (.l 2199023256529))) (.n (.n (.n (.l 2199023257260) (.l 2199023257017)) (.n (.n (.n (.l 2199023257342) (.l 2199023255582)) .z) (.l 2199023255577))) (.n (.l 2199023255577) (.l 2199023256529)))) (.n (.n (.n (.n (.l 1099511630542) (.l 2199023255586)) (.n (.l 2199023257257) (.l 2199023256528))) (.n (.n (.n (.n (.l 2199023257606) (.l 2199023256529)) .z) .z) (.n (.l 2199023257017) (.l 2199023255582)))) (.n (.n (.n .z (.n (.n (.l 2199023256529) (.l 2199023255569)) .z)) (.n (.n (.l 2199023257016) (.l 2199023257017)) .z)) (.n (.n (.l 2199023256529) (.l 2199023256529)) (.l 2199023255569))))) (.n (.n (.n (.n (.n (.l 1099511629728) (.l 2199023256529)) (.n (.n (.n (.n (.l 2199023257016) (.l 2199023257017)) .z) .z) (.l 2199023255586))) (.n (.l 2199023256529) (.l 2199023257342))) (.n (.n (.n (.l 2199023257708) (.l 2199023256529)) (.n (.n .z (.n (.l 2199023257395) (.l 2199023255577))) .z)) (.n (.l 2199023257017) (.n (.n (.n (.l 2199023255577) (.l 1135256459125)) .z) (.l 2199023255569))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2199023257016) (.l 2199023255582)) .z) .z) .z)) (.l 2199023256528)) (.n (.n (.l 2199023257342) (.n .z (.n (.l 2199023255582) (.l 1152690683928)))) (.l 2199023257017))) (.n (.n (.n (.n (.n (.l 2199023257396) (.l 2199023255569)) .z) .z) (.n (.n (.n .z (.n (.l 2199023256529) (.l 2199023256529))) .z) .z)) (.n (.n (.l 1117531721428) (.n (.n (.l 2199023255552) (.l 2199023256529)) .z)) (.l 2199023257017)))))) (.n (.n (.n (.n (.n (.n (.l 1099511628752) (.l 2199023257016)) (.n (.n (.n (.n (.l 2199023256528) (.l 2199023256529)) .z) .z) (.l 2199023256529))) (.n (.l 2199023257342) (.n (.l 2199023257017) (.l 1168736439935)))) (.n (.n (.n (.l 2199023257504) (.l 2199023255577)) (.n (.n (.l 2199023256529) (.l 2199023257177)) .z)) (.n (.n (.l 2199023257635) (.n (.n (.l 2199023255577) (.l 2199023256529)) .z)) (.n (.n (.n .z (.n (.l 1134691387073) (.l 2199023257017))) .z) .z)))) (.n (.n (.n (.n (.l 1099511630786) (.n (.n (.l 2199023256528) (.l 2199023257174)) .z)) (.n (.l 2199023257502) (.l 2199023255582))) (.n (.n (.l 2199023257017) (.l 1151853429721)) (.l 2199023255586))) (.n (.n (.n (.l 2199023257179) (.l 2199023256529)) (.n (.n (.n (.l 2199023257342) (.l 2199023255569)) .z) .z)) (.n (.n (.n (.l 2199023257017) (.l 1117245687250)) .z) (.n (.n .z (.n (.n (.l 2199023256529) (.l 2199023256529)) .z)) (.l 2199023255552)))))) (.n (.n (.n (.n (.n (.l 1099511630216) (.l 2199023257017)) (.n (.n (.l 2199023257342) (.l 2199023257009)) .z)) (.n (.n (.l 2199023257423) (.l 2199023255586)) (.l 2199023256529))) (.n (.n (.l 2199023257016) (.n (.l 2199023256529) (.l 2199023255569))) (.n (.n (.n (.n (.l 2199023255577) (.l 2199023257342)) .z) (.n .z (.n (.l 2199023255569) (.l 2199023256994)))) (.n (.n (.n (.l 2199023256529) (.l 1135265410389)) .z) .z)))) (.n (.n (.n (.n (.l 2199023257016) (.n (.n (.l 2199023256529) (.l 2199023255582)) .z)) (.n (.n (.n (.n (.l 2199023257016) (.l 2199023257017)) .z) .z) .z)) (.n .z (.n (.l 2199023255582) (.l 2199023255577)))) (.n (.n (.n (.n (.n (.l 2199023257613) (.l 2199023256529)) .z) (.l 2199023256529)) (.n (.n (.l 2199023257017) (.l 2199023257422)) .z)) (.n (.n (.l 1117536262125) (.l 2199023256528)) (.n (.n (.n (.l 2199023255552) (.l 2199023257002)) .z) .z))))))) .z) .z)
def cU : Tree := .n (.n (.n cU0 cU4) (.n cU2 cU6)) (.n (.n cU1 cU5) (.n cU3 cU7))
def cP0 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 976) (.l 1921)) (.l 1465)) .z)) (.n (.n (.n (.l 0) (.l 2750)) (.l 1790)) .z)) (.n (.l 1465) (.l 977))) (.n (.n (.n (.l 1464) (.l 1465)) (.n (.n (.n (.l 1844) (.l 30)) .z) (.l 25))) (.n (.l 25) (.l 977)))) (.n (.n (.n (.n (.l 1790) (.l 34)) (.n (.l 1465) (.l 1952))) (.n (.n (.n (.n (.l 2156) (.l 977)) .z) .z) (.n (.l 1705) (.l 30)))) (.n (.n (.n .z (.n (.n (.l 977) (.l 17)) .z)) (.n (.n (.l 1464) (.l 1465)) .z)) (.n (.n (.l 977) (.l 977)) (.l 17))))) (.n (.n (.n (.n (.n (.l 976) (.l 977)) (.n (.n (.n (.n (.l 1464) (.l 1701)) .z) .z) (.l 34))) (.n (.l 1937) (.l 2766))) (.n (.n (.n (.l 2054) (.l 977)) (.n (.n .z (.n (.l 1790) (.l 25))) .z)) (.n (.l 1465) (.n (.n (.n (.l 25) (.l 977)) .z) (.l 17))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1708) (.l 30)) .z) .z) .z)) (.l 976)) (.n (.n (.l 1843) (.n .z (.n (.l 30) (.l 977)))) (.l 1465))) (.n (.n (.n (.n (.n (.l 1790) (.l 17)) .z) .z) (.n (.n (.n .z (.n (.l 1905) (.l 977))) .z) .z)) (.n (.n (.l 977) (.n (.n (.l 0) (.l 977)) .z)) (.l 1465)))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 1627)) (.n (.n (.n (.n (.l 976) (.l 977)) .z) .z) (.l 977))) (.n (.l 1870) (.n (.l 1465) (.l 34)))) (.n (.n (.n (.l 1790) (.l 25)) (.n (.n (.l 1442) (.l 1465)) .z)) (.n (.n (.l 3010) (.n (.n (.l 946) (.l 977)) .z)) (.n (.n (.n .z (.n (.l 25) (.l 2425))) .z) .z)))) (.n (.n (.n (.n (.l 2083) (.n (.n (.l 976) (.l 1465)) .z)) (.n (.l 1790) (.l 30))) (.n (.n (.l 1465) (.l 30)) (.l 917))) (.n (.n (.n (.l 1464) (.l 1457)) (.n (.n (.n (.l 1952) (.l 17)) .z) .z)) (.n (.n (.n (.l 1622) (.l 17)) .z) (.n (.n .z (.n (.n (.l 977) (.l 977)) .z)) (.l 976)))))) (.n (.n (.n (.n (.n (.l 1464) (.l 1465)) (.n (.n (.l 1871) (.l 977)) .z)) (.n (.n (.l 1790) (.l 34)) (.l 977))) (.n (.n (.l 2440) (.n (.l 977) (.l 961))) (.n (.n (.n (.n (.l 25) (.l 1950)) .z) (.n .z (.n (.l 17) (.l 977)))) (.n (.n (.n (.l 1450) (.l 1465)) .z) .z)))) (.n (.n (.n (.n (.l 976) (.n (.n (.l 977) (.l 932)) .z)) (.n (.n (.n (.n (.l 1464) (.l 2409)) .z) .z) .z)) (.n .z (.n (.l 30) (.l 25)))) (.n (.n (.n (.n (.n (.l 2061) (.l 977)) .z) (.l 977)) (.n (.n (.l 1625) (.l 1790)) .z)) (.n (.n (.l 1465) (.l 1464)) (.n (.n (.n (.l 0) (.l 977)) .z) .z))))))) .z) .z)
def cP1 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1525) (.l 1979)) (.l 1790)) .z)) (.n (.n (.n (.l 976) (.l 2775)) (.l 2134)) .z)) (.n (.l 1830) (.l 1465))) (.n (.n (.n (.l 1790) (.l 1844)) (.n (.n (.n (.l 2100) (.l 1132)) .z) (.l 1137))) (.n (.l 977) (.l 1524)))) (.n (.n (.n (.n (.l 2134) (.l 1132)) (.n (.l 1790) (.l 1993))) (.n (.n (.n (.n (.l 2359) (.l 1465)) .z) .z) (.n (.l 2003) (.l 977)))) (.n (.n (.n .z (.n (.n (.l 1465) (.l 1137)) .z)) (.n (.n (.l 1844) (.l 1830)) .z)) (.n (.n (.l 1524) (.l 1526)) (.l 977))))) (.n (.n (.n (.n (.n (.l 1464) (.l 1465)) (.n (.n (.n (.n (.l 1831) (.l 2000)) .z) .z) (.l 977))) (.n (.l 1986) (.l 2786))) (.n (.n (.n (.l 2276) (.l 1525)) (.n (.n .z (.n (.l 2044) (.l 977))) .z)) (.n (.l 1843) (.n (.n (.n (.l 1135) (.l 1465)) .z) (.l 1139))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2006) (.l 977)) .z) .z) .z)) (.l 1464)) (.n (.n (.l 2099) (.n .z (.n (.l 1135) (.l 1465)))) (.l 1843))) (.n (.n (.n (.n (.n (.l 2044) (.l 977)) .z) .z) (.n (.n (.n .z (.n (.l 1971) (.l 1525))) .z) .z)) (.n (.n (.l 1465) (.n (.n (.l 1139) (.l 1465)) .z)) (.l 1831)))))) (.n (.n (.n (.n (.n (.n (.l 976) (.l 1904)) (.n (.n (.n (.n (.l 1464) (.l 1543)) .z) .z) (.l 1546))) (.n (.l 2105) (.n (.l 1810) (.l 977)))) (.n (.n (.n (.l 2044) (.l 977)) (.n (.n (.l 1777) (.l 1790)) .z)) (.n (.n (.l 3026) (.n (.n (.l 1454) (.l 1465)) .z)) (.n (.n (.n .z (.n (.l 977) (.l 2457))) .z) .z)))) (.n (.n (.n (.n (.l 2395) (.n (.n (.l 1546) (.l 1790)) .z)) (.n (.l 2044) (.l 977))) (.n (.n (.l 1810) (.l 977)) (.l 1443))) (.n (.n (.n (.l 1790) (.l 1786)) (.n (.n (.n (.l 2196) (.l 977)) .z) .z)) (.n (.n (.n (.l 1901) (.l 977)) .z) (.n (.n .z (.n (.n (.l 1465) (.l 1543)) .z)) (.l 1464)))))) (.n (.n (.n (.n (.n (.l 1790) (.l 1810)) (.n (.n (.l 2105) (.l 1465)) .z)) (.n (.n (.l 2074) (.l 977)) (.l 1545))) (.n (.n (.l 2468) (.n (.l 1465) (.l 1459))) (.n (.n (.n (.n (.l 977) (.l 2194)) .z) (.n .z (.n (.l 977) (.l 1465)))) (.n (.n (.n (.l 1781) (.l 1790)) .z) .z)))) (.n (.n (.n (.n (.l 1464) (.n (.n (.l 1465) (.l 1448)) .z)) (.n (.n (.n (.n (.l 1810) (.l 2447)) .z) .z) .z)) (.n .z (.n (.l 977) (.l 977)))) (.n (.n (.n (.n (.n (.l 2265) (.l 1465)) .z) (.l 1545)) (.n (.n (.l 1903) (.l 2075)) .z)) (.n (.n (.l 1790) (.l 1790)) (.n (.n (.n (.l 976) (.l 1465)) .z) .z))))))) .z) .z)
def cP2 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1635) (.l 1864)) (.l 2005)) .z)) (.n (.n (.n (.l 1302) (.l 2527)) (.l 2387)) .z)) (.n (.l 1928) (.l 1650))) (.n (.n (.n (.l 2005) (.l 1955)) (.n (.n (.n (.l 2146) (.l 1298)) .z) (.l 1301))) (.n (.l 1302) (.l 1636)))) (.n (.n (.n (.n (.l 2387) (.l 1298)) (.n (.l 2005) (.l 1871))) (.n (.n (.n (.n (.l 2389) (.l 1650)) .z) .z) (.n (.l 1996) (.l 1302)))) (.n (.n (.n .z (.n (.n (.l 1650) (.l 1301)) .z)) (.n (.n (.l 1955) (.l 1928)) .z)) (.n (.n (.l 1636) (.l 1635)) (.l 1302))))) (.n (.n (.n (.n (.n (.l 1586) (.l 1648)) (.n (.n (.n (.n (.l 1926) (.l 1995)) .z) .z) (.l 1297))) (.n (.l 1868) (.l 2533))) (.n (.n (.n (.l 2374) (.l 1635)) (.n (.n .z (.n (.l 2157) (.l 1297))) .z)) (.n (.l 1955) (.n (.n (.n (.l 1299) (.l 1587)) .z) (.l 1302))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1998) (.l 1297)) .z) .z) .z)) (.l 1647)) (.n (.n (.l 2146) (.n .z (.n (.l 1299) (.l 1587)))) (.l 1955))) (.n (.n (.n (.n (.n (.l 2157) (.l 1297)) .z) .z) (.n (.n (.n .z (.n (.l 1861) (.l 1635))) .z) .z)) (.n (.n (.l 1587) (.n (.n (.l 1302) (.l 1648)) .z)) (.l 1926)))))) (.n (.n (.n (.n (.n (.n (.l 976) (.l 1939)) (.n (.n (.n (.n (.l 1643) (.l 1659)) .z) .z) (.l 1660))) (.n (.l 2157) (.n (.l 1915) (.l 977)))) (.n (.n (.n (.l 2199) (.l 1222)) (.n (.n (.l 1751) (.l 1961)) .z)) (.n (.n (.l 2777) (.n (.n (.l 1459) (.l 1643)) .z)) (.n (.n (.n .z (.n (.l 977) (.l 2201))) .z) .z)))) (.n (.n (.n (.n (.l 2644) (.n (.n (.l 1660) (.l 1961)) .z)) (.n (.l 2199) (.l 1222))) (.n (.n (.l 1915) (.l 977)) (.l 1454))) (.n (.n (.n (.l 1961) (.l 1755)) (.n (.n (.n (.l 2199) (.l 1222)) .z) .z)) (.n (.n (.n (.l 1939) (.l 977)) .z) (.n (.n .z (.n (.n (.l 1643) (.l 1659)) .z)) (.l 1464)))))) (.n (.n (.n (.n (.n (.l 2052) (.l 1913)) (.n (.n (.l 2153) (.l 1790)) .z)) (.n (.n (.l 2184) (.l 1223)) (.l 1659))) (.n (.n (.l 2206) (.n (.l 1642) (.l 1462))) (.n (.n (.n (.n (.l 1223) (.l 2199)) .z) (.n .z (.n (.l 1221) (.l 1790)))) (.n (.n (.n (.l 1753) (.l 2052)) .z) .z)))) (.n (.n (.n (.n (.l 1790) (.n (.n (.l 1642) (.l 1457)) .z)) (.n (.n (.n (.n (.l 1913) (.l 2197)) .z) .z) .z)) (.n .z (.n (.l 1223) (.l 1221)))) (.n (.n (.n (.n (.n (.l 2329) (.l 1642)) .z) (.l 1659)) (.n (.n (.l 1939) (.l 2184)) .z)) (.n (.n (.l 2052) (.l 1757)) (.n (.n (.n (.l 1220) (.l 1790)) .z) .z))))))) .z) .z)
def cP3 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1464) (.l 1465)) (.l 2034)) .z)) (.n (.n (.n (.l 976) (.l 2035)) (.l 2522)) .z)) (.n (.l 1795) (.l 1472))) (.n (.n (.n (.l 2034) (.l 1790)) (.n (.n (.n (.l 2034) (.l 977)) .z) (.l 977))) (.n (.l 977) (.l 1465)))) (.n (.n (.n (.n (.l 2522) (.l 977)) (.n (.l 2034) (.l 1464))) (.n (.n (.n (.n (.l 2249) (.l 1472)) .z) .z) (.n (.l 1790) (.l 977)))) (.n (.n (.n .z (.n (.n (.l 1472) (.l 977)) .z)) (.n (.n (.l 1790) (.l 1795)) .z)) (.n (.n (.l 1465) (.l 1465)) (.l 977))))) (.n (.n (.n (.n (.n (.l 1464) (.l 1465)) (.n (.n (.n (.n (.l 1790) (.l 1790)) .z) .z) (.l 962))) (.n (.l 1465) (.l 2034))) (.n (.n (.n (.l 2351) (.l 1465)) (.n (.n .z (.n (.l 2088) (.l 962))) .z)) (.n (.l 1792) (.n (.n (.n (.l 977) (.l 1464)) .z) (.l 977))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1790) (.l 962)) .z) .z) .z)) (.l 1464)) (.n (.n (.l 2036) (.n .z (.n (.l 977) (.l 1464)))) (.l 1792))) (.n (.n (.n (.n (.n (.l 2088) (.l 961)) .z) .z) (.n (.n (.n .z (.n (.l 1465) (.l 1465))) .z) .z)) (.n (.n (.l 1465) (.n (.n (.l 976) (.l 1465)) .z)) (.l 1790)))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 1790)) (.n (.n (.n (.n (.l 1464) (.l 1465)) .z) .z) (.l 1465))) (.n (.l 2042) (.n (.l 1794) (.l 34)))) (.n (.n (.n (.l 2196) (.l 977)) (.n (.n (.l 1465) (.l 1953)) .z)) (.n (.n (.l 2278) (.n (.n (.l 977) (.l 1465)) .z)) (.n (.n (.n .z (.n (.l 25) (.l 1790))) .z) .z)))) (.n (.n (.n (.n (.l 2815) (.n (.n (.l 1464) (.l 1953)) .z)) (.n (.l 2196) (.l 977))) (.n (.n (.l 1794) (.l 30)) (.l 977))) (.n (.n (.n (.l 1952) (.l 1465)) (.n (.n (.n (.l 2034) (.l 977)) .z) .z)) (.n (.n (.n (.l 1790) (.l 17)) .z) (.n (.n .z (.n (.n (.l 1465) (.l 1465)) .z)) (.l 976)))))) (.n (.n (.n (.n (.n (.l 2115) (.l 1790)) (.n (.n (.l 2034) (.l 1953)) .z)) (.n (.n (.l 2115) (.l 977)) (.l 1465))) (.n (.n (.l 1790) (.n (.l 1464) (.l 977))) (.n (.n (.n (.n (.l 977) (.l 2035)) .z) (.n .z (.n (.l 977) (.l 1953)))) (.n (.n (.n (.l 1465) (.l 2115)) .z) .z)))) (.n (.n (.n (.n (.l 1952) (.n (.n (.l 1464) (.l 977)) .z)) (.n (.n (.n (.n (.l 1790) (.l 1790)) .z) .z) .z)) (.n .z (.n (.l 977) (.l 977)))) (.n (.n (.n (.n (.n (.l 2256) (.l 1464)) .z) (.l 1465)) (.n (.n (.l 1790) (.l 2115)) .z)) (.n (.n (.l 2115) (.l 1464)) (.n (.n (.n (.l 976) (.l 1953)) .z) .z))))))) .z) .z)
def cP4 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1464) (.l 1464)) (.l 1790)) .z)) (.n (.n (.n (.l 976) (.l 2522)) (.l 2035)) .z)) (.n (.l 1790) (.l 1465))) (.n (.n (.n (.l 1790) (.l 1795)) (.n (.n (.n (.l 2088) (.l 977)) .z) (.l 962))) (.n (.l 977) (.l 1472)))) (.n (.n (.n (.n (.l 2034) (.l 962)) (.n (.l 1790) (.l 1464))) (.n (.n (.n (.n (.l 2351) (.l 1465)) .z) .z) (.n (.l 2034) (.l 977)))) (.n (.n (.n .z (.n (.n (.l 1465) (.l 977)) .z)) (.n (.n (.l 1790) (.l 1792)) .z)) (.n (.n (.l 1465) (.l 1472)) (.l 977))))) (.n (.n (.n (.n (.n (.l 1464) (.l 1465)) (.n (.n (.n (.n (.l 1790) (.l 2034)) .z) .z) (.l 977))) (.n (.l 1465) (.l 2522))) (.n (.n (.n (.l 2249) (.l 1472)) (.n (.n .z (.n (.l 2036) (.l 977))) .z)) (.n (.l 1790) (.n (.n (.n (.l 977) (.l 1465)) .z) (.l 961))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2034) (.l 977)) .z) .z) .z)) (.l 1464)) (.n (.n (.l 2088) (.n .z (.n (.l 962) (.l 1465)))) (.l 1795))) (.n (.n (.n (.n (.n (.l 2034) (.l 977)) .z) .z) (.n (.n (.n .z (.n (.l 1464) (.l 1465))) .z) .z)) (.n (.n (.l 1465) (.n (.n (.l 976) (.l 1465)) .z)) (.l 1792)))))) (.n (.n (.n (.n (.n (.n (.l 976) (.l 1952)) (.n (.n (.n (.n (.l 1464) (.l 1465)) .z) .z) (.l 1464))) (.n (.l 2115) (.n (.l 1794) (.l 977)))) (.n (.n (.n (.l 2034) (.l 977)) (.n (.n (.l 1953) (.l 1790)) .z)) (.n (.n (.l 2815) (.n (.n (.l 25) (.l 1465)) .z)) (.n (.n (.n .z (.n (.l 977) (.l 2115))) .z) .z)))) (.n (.n (.n (.n (.l 2278) (.n (.n (.l 1464) (.l 1790)) .z)) (.n (.l 2035) (.l 977))) (.n (.n (.l 1790) (.l 977)) (.l 34))) (.n (.n (.n (.l 1790) (.l 1953)) (.n (.n (.n (.l 2196) (.l 977)) .z) .z)) (.n (.n (.n (.l 1953) (.l 977)) .z) (.n (.n .z (.n (.n (.l 1465) (.l 1464)) .z)) (.l 0)))))) (.n (.n (.n (.n (.n (.l 1790) (.l 1794)) (.n (.n (.l 2115) (.l 1465)) .z)) (.n (.n (.l 2034) (.l 977)) (.l 1465))) (.n (.n (.l 2115) (.n (.l 1465) (.l 17))) (.n (.n (.n (.n (.l 977) (.l 2196)) .z) (.n .z (.n (.l 977) (.l 1465)))) (.n (.n (.n (.l 1953) (.l 1790)) .z) .z)))) (.n (.n (.n (.n (.l 1464) (.n (.n (.l 1465) (.l 30)) .z)) (.n (.n (.n (.n (.l 1790) (.l 2115)) .z) .z) .z)) (.n .z (.n (.l 977) (.l 977)))) (.n (.n (.n (.n (.n (.l 2256) (.l 1465)) .z) (.l 1464)) (.n (.n (.l 1953) (.l 2042)) .z)) (.n (.n (.l 1790) (.l 1952)) (.n (.n (.n (.l 976) (.l 1465)) .z) .z))))))) .z) .z)
def cP5 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1647) (.l 1587)) (.l 1995)) .z)) (.n (.n (.n (.l 1302) (.l 2387)) (.l 2527)) .z)) (.n (.l 1955) (.l 1635))) (.n (.n (.n (.l 1998) (.l 1928)) (.n (.n (.n (.l 2157) (.l 1302)) .z) (.l 1297))) (.n (.l 1299) (.l 1650)))) (.n (.n (.n (.n (.l 2533) (.l 1297)) (.n (.l 1996) (.l 1586))) (.n (.n (.n (.n (.l 2374) (.l 1635)) .z) .z) (.n (.l 2005) (.l 1298)))) (.n (.n (.n .z (.n (.n (.l 1636) (.l 1302)) .z)) (.n (.n (.l 1926) (.l 1955)) .z)) (.n (.n (.l 1648) (.l 1650)) (.l 1301))))) (.n (.n (.n (.n (.n (.l 1871) (.l 1635)) (.n (.n (.n (.n (.l 1955) (.l 2005)) .z) .z) (.l 1298))) (.n (.l 1587) (.l 2387))) (.n (.n (.n (.l 2389) (.l 1650)) (.n (.n .z (.n (.l 2146) (.l 1301))) .z)) (.n (.l 1926) (.n (.n (.n (.l 1302) (.l 1864)) .z) (.l 1297))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 2005) (.l 1299)) .z) .z) .z)) (.l 1635)) (.n (.n (.l 2157) (.n .z (.n (.l 1297) (.l 1861)))) (.l 1928))) (.n (.n (.n (.n (.n (.l 2146) (.l 1302)) .z) .z) (.n (.n (.n .z (.n (.l 1587) (.l 1648))) .z) .z)) (.n (.n (.l 1868) (.n (.n (.l 1302) (.l 1636)) .z)) (.l 1955)))))) (.n (.n (.n (.n (.n (.n (.l 1464) (.l 1961)) (.n (.n (.n (.n (.l 1660) (.l 1643)) .z) .z) (.l 1642))) (.n (.l 2184) (.n (.l 1915) (.l 1454)))) (.n (.n (.n (.l 2199) (.l 1222)) (.n (.n (.l 1790) (.l 1939)) .z)) (.n (.n (.l 2644) (.n (.n (.l 977) (.l 1659)) .z)) (.n (.n (.n .z (.n (.l 1459) (.l 2052))) .z) .z)))) (.n (.n (.n (.n (.l 2777) (.n (.n (.l 1643) (.l 1939)) .z)) (.n (.l 2199) (.l 1223))) (.n (.n (.l 1913) (.l 1457)) (.l 977))) (.n (.n (.n (.l 1939) (.l 1790)) (.n (.n (.n (.l 2199) (.l 1221)) .z) .z)) (.n (.n (.n (.l 1961) (.l 1462)) .z) (.n (.n .z (.n (.n (.l 1659) (.l 1642)) .z)) (.l 976)))))) (.n (.n (.n (.n (.n (.l 2206) (.l 1915)) (.n (.n (.l 2184) (.l 1755)) .z)) (.n (.n (.l 2153) (.l 1223)) (.l 1643))) (.n (.n (.l 2052) (.n (.l 1659) (.l 977))) (.n (.n (.n (.n (.l 1221) (.l 2199)) .z) (.n .z (.n (.l 1222) (.l 1751)))) (.n (.n (.n (.l 1790) (.l 2197)) .z) .z)))) (.n (.n (.n (.n (.l 1757) (.n (.n (.l 1659) (.l 977)) .z)) (.n (.n (.n (.n (.l 1913) (.l 2052)) .z) .z) .z)) (.n .z (.n (.l 1222) (.l 1223)))) (.n (.n (.n (.n (.n (.l 2329) (.l 1660)) .z) (.l 1642)) (.n (.n (.l 1961) (.l 2157)) .z)) (.n (.n (.l 2201) (.l 1790)) (.n (.n (.n (.l 1220) (.l 1753)) .z) .z))))))) .z) .z)
def cP6 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 1464) (.l 1465)) (.l 2000)) .z)) (.n (.n (.n (.l 1139) (.l 2134)) (.l 2775)) .z)) (.n (.l 1844) (.l 1525))) (.n (.n (.n (.l 2006) (.l 1830)) (.n (.n (.n (.l 2044) (.l 977)) .z) (.l 977))) (.n (.l 1135) (.l 1465)))) (.n (.n (.n (.n (.l 2786) (.l 977)) (.n (.l 2003) (.l 1464))) (.n (.n (.n (.n (.l 2276) (.l 1526)) .z) .z) (.n (.l 1790) (.l 1132)))) (.n (.n (.n .z (.n (.n (.l 1524) (.l 977)) .z)) (.n (.n (.l 1831) (.l 1843)) .z)) (.n (.n (.l 1465) (.l 1465)) (.l 1137))))) (.n (.n (.n (.n (.n (.l 1993) (.l 1525)) (.n (.n (.n (.n (.l 1844) (.l 1790)) .z) .z) (.l 1132))) (.n (.l 1465) (.l 2134))) (.n (.n (.n (.l 2359) (.l 1465)) (.n (.n .z (.n (.l 2099) (.l 1137))) .z)) (.n (.l 1831) (.n (.n (.n (.l 977) (.l 1979)) .z) (.l 977))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1790) (.l 1135)) .z) .z) .z)) (.l 1525)) (.n (.n (.l 2044) (.n .z (.n (.l 977) (.l 1971)))) (.l 1830))) (.n (.n (.n (.n (.n (.l 2100) (.l 1139)) .z) .z) (.n (.n (.n .z (.n (.l 1465) (.l 1465))) .z) .z)) (.n (.n (.l 1986) (.n (.n (.l 976) (.l 1524)) .z)) (.l 1843)))))) (.n (.n (.n (.n (.n (.n (.l 1464) (.l 1790)) (.n (.n (.n (.n (.l 1546) (.l 1465)) .z) .z) (.l 1465))) (.n (.l 2075) (.n (.l 1810) (.l 1443)))) (.n (.n (.n (.l 2196) (.l 977)) (.n (.n (.l 1465) (.l 1903)) .z)) (.n (.n (.l 2395) (.n (.n (.l 977) (.l 1543)) .z)) (.n (.n (.n .z (.n (.l 1454) (.l 1790))) .z) .z)))) (.n (.n (.n (.n (.l 3026) (.n (.n (.l 1464) (.l 1901)) .z)) (.n (.l 2194) (.l 977))) (.n (.n (.l 1810) (.l 1448)) (.l 977))) (.n (.n (.n (.l 1904) (.l 1465)) (.n (.n (.n (.l 2044) (.l 977)) .z) .z)) (.n (.n (.n (.l 1790) (.l 1459)) .z) (.n (.n .z (.n (.n (.l 1545) (.l 1465)) .z)) (.l 976)))))) (.n (.n (.n (.n (.n (.l 2468) (.l 1810)) (.n (.n (.l 2074) (.l 1786)) .z)) (.n (.n (.l 2105) (.l 977)) (.l 1465))) (.n (.n (.l 1790) (.n (.l 1545) (.l 977))) (.n (.n (.n (.n (.l 977) (.l 2044)) .z) (.n .z (.n (.l 977) (.l 1777)))) (.n (.n (.n (.l 1465) (.l 2447)) .z) .z)))) (.n (.n (.n (.n (.l 1790) (.n (.n (.l 1543) (.l 977)) .z)) (.n (.n (.n (.n (.l 1810) (.l 1790)) .z) .z) .z)) (.n .z (.n (.l 977) (.l 977)))) (.n (.n (.n (.n (.n (.l 2265) (.l 1546)) .z) (.l 1465)) (.n (.n (.l 1790) (.l 2105)) .z)) (.n (.n (.l 2457) (.l 1464)) (.n (.n (.n (.l 976) (.l 1781)) .z) .z))))))) .z) .z)
def cP7 : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n .z (.n (.n (.n (.l 976) (.l 977)) (.l 1701)) .z)) (.n (.n (.n (.l 0) (.l 1790)) (.l 2750)) .z)) (.n (.l 1465) (.l 977))) (.n (.n (.n (.l 1708) (.l 1465)) (.n (.n (.n (.l 1790) (.l 30)) .z) (.l 25))) (.n (.l 25) (.l 977)))) (.n (.n (.n (.n (.l 2766) (.l 34)) (.n (.l 1705) (.l 976))) (.n (.n (.n (.n (.l 2054) (.l 977)) .z) .z) (.n (.l 1465) (.l 30)))) (.n (.n (.n .z (.n (.n (.l 977) (.l 17)) .z)) (.n (.n (.l 1464) (.l 1465)) .z)) (.n (.n (.l 977) (.l 977)) (.l 17))))) (.n (.n (.n (.n (.n (.l 1952) (.l 977)) (.n (.n (.n (.n (.l 1464) (.l 1465)) .z) .z) (.l 34))) (.n (.l 977) (.l 1790))) (.n (.n (.n (.l 2156) (.l 977)) (.n (.n .z (.n (.l 1843) (.l 25))) .z)) (.n (.l 1465) (.n (.n (.n (.l 25) (.l 1921)) .z) (.l 17))))) (.n (.n (.n (.n .z (.n (.n (.n (.n (.l 1464) (.l 30)) .z) .z) .z)) (.l 976)) (.n (.n (.l 1790) (.n .z (.n (.l 30) (.l 1905)))) (.l 1465))) (.n (.n (.n (.n (.n (.l 1844) (.l 17)) .z) .z) (.n (.n (.n .z (.n (.l 977) (.l 977))) .z) .z)) (.n (.n (.l 1937) (.n (.n (.l 0) (.l 977)) .z)) (.l 1465)))))) (.n (.n (.n (.n (.n (.n (.l 976) (.l 1464)) (.n (.n (.n (.n (.l 976) (.l 977)) .z) .z) (.l 977))) (.n (.l 1790) (.n (.l 1465) (.l 917)))) (.n (.n (.n (.l 1952) (.l 25)) (.n (.n (.l 977) (.l 1625)) .z)) (.n (.n (.l 2083) (.n (.n (.l 25) (.l 977)) .z)) (.n (.n (.n .z (.n (.l 946) (.l 1465))) .z) .z)))) (.n (.n (.n (.n (.l 3010) (.n (.n (.l 976) (.l 1622)) .z)) (.n (.l 1950) (.l 30))) (.n (.n (.l 1465) (.l 932)) (.l 34))) (.n (.n (.n (.l 1627) (.l 977)) (.n (.n (.n (.l 1790) (.l 17)) .z) .z)) (.n (.n (.n (.l 1465) (.l 961)) .z) (.n (.n .z (.n (.n (.l 977) (.l 977)) .z)) (.l 0)))))) (.n (.n (.n (.n (.n (.l 2440) (.l 1465)) (.n (.n (.l 1790) (.l 1457)) .z)) (.n (.n (.l 1871) (.l 34)) (.l 977))) (.n (.n (.l 1464) (.n (.l 977) (.l 17))) (.n (.n (.n (.n (.l 25) (.l 1790)) .z) (.n .z (.n (.l 17) (.l 1442)))) (.n (.n (.n (.l 977) (.l 2409)) .z) .z)))) (.n (.n (.n (.n (.l 1464) (.n (.n (.l 977) (.l 30)) .z)) (.n (.n (.n (.n (.l 1464) (.l 1465)) .z) .z) .z)) (.n .z (.n (.l 30) (.l 25)))) (.n (.n (.n (.n (.n (.l 2061) (.l 977)) .z) (.l 977)) (.n (.n (.l 1465) (.l 1870)) .z)) (.n (.n (.l 2425) (.l 976)) (.n (.n (.n (.l 0) (.l 1450)) .z) .z))))))) .z) .z)
def cP : Tree := .n (.n (.n cP0 cP4) (.n cP2 cP6)) (.n (.n cP1 cP5) (.n cP3 cP7))
def P94 : List ℕ := [100738650563858280572234310174067656605978205317536196973151815321585563443203952933943513918688553924580214878717316624204523183113010413038228660162893606517145457860693456977087480171623704924618487953035739623371099373061053946371540157089175156648183979192393772367381266432, 89334275028327154469717218456248676612848597168381155806379911700273990223218599771610285927893623291608869798107809081841746973703990366279183906182188669930298802253822499583454935246534228895416394977220372873555503217620179914706837497796060987971031075887594477382394707968, 31911051806345552798599788686003083156850887009556576517860872980052575345248686084280705335775891739956526473266307319204525337159036545591752584106245805240646622523770060942202331089947471776589197081299168250409953674420508786039885143795989801151689547074127990882337554432, 28298479903740395878003586193248017139094182819795454647914359057782472475975249923796097184555979467508617815915404603822880959367447502694573046282897223515290401105984771024217161532594927801880986090963413354137128730146488923469332108649273974606215258726113501348488019968, 8248465182997249156969449529645785293170907672907226508987311698361861211547360981775780745535554335463258648016376056590951479727953041370018755730860588242207919615536482080710188738428823298792314965665092126218946952518437267588574699114835042200126473733478236750281179136, 7314676671714541705237059016855696392057220011823389545705729241943537300806150304593616887550397240882512385976786314335372066928562131026243047534914106554410796640192729392327903220870843302702618931816213772307368052233331161823830393554665037422753665386292021269117272064]
def P97 : List ℕ := [81341508461203215527782219804110228204619968166518972154982932796371801421971837244821706091169862263379168839715714418580238917296277867823805551341012053844006063178892610868283482109510781481354804035988644619399369440049572508312366722098412096866782388669597761244993346616, 76603168162492348603833740980569826561632397205362527175081014381049172212924934104346655250907540189784265800508973772837700727939213137659312024078428827406491146877209546157509687035170347608654524189232024544482901317328238187439801670325689062097843608747096920784119947784, 46140989485016713090631733548883948062765252117665885210970546307417337820490373237543718519526081835533789716901774971175938500411619523413489983602526769420776798425596232163402489070272261210652666659851149151695118945188598585376755662298943646074708170445661053269976834616, 43453164854821564755255127711084883127070188887510590926836339726402735617355011689725637829068251825696869927567690992272485772232301881272898334072282491590440285895949849707281955726372906188672899669956907453538121725080524881374226206242694501643171772167273030749395659784, 9427985619626406290678173855881315060614779715815142634046520896210860757537789517634575389304055901087041443382510610243822582292102608762704465056461176735217138395511156968314028820216957307992529304160206228905511614761828906310877615602644257058509440884741185485029818768, 8878782573822926312580416155538714183297413907126881898082645892548092169720054205927706920024207984518864271923335234889813499828484981067789641849288681003068567226840604135208357238456746202672576140811068001978976957591236931185972123431616436258984619085630048466484392432]
def P100 : List ℕ := [61630654347227627514995696037948596000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 61630654347227627514995696037948596000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 61630654347227627514995696037948596000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 61630654347227627514995696037948596000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 9661490884036332260389313952137265600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 9661490884036332260389313952137265600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def cM : ℕ := 3026

/-! ## 6. From the certificate to bounds on the expectation -/

lemma card_W : Fintype.card W = 488 := by simp

/-- The check of one lumped state. -/
def Good (tL tU tP : Tree) (M S x k : ℕ) (cl : Fin 4 → Fin 6) : Prop :=
  488 * tL.get (code cl * 8 + x * 4 + k) ≤ trans (fun x k c => tL.get (c * 8 + x * 4 + k)) x k cl
  ∧ trans (fun x k c => tU.get (c * 8 + x * 4 + k)) x k cl ≤ 488 * tU.get (code cl * 8 + x * 4 + k)
  ∧ M * trans (fun x k c => tP.get (c * 8 + x * 4 + k)) x k cl
      ≤ 488 * (M - 1) * tP.get (code cl * 8 + x * 4 + k)
  ∧ tL.get (code cl * 8 + x * 4 + k) ≤ S * (x + 1) + S * tP.get (code cl * 8 + x * 4 + k)
  ∧ S * (x + 1) ≤ tU.get (code cl * 8 + x * 4 + k) + S * tP.get (code cl * 8 + x * 4 + k)

instance (tL tU tP M S x k cl) : Decidable (Good tL tU tP M S x k cl) := by unfold Good; infer_instance

/-- The certificate, checked by the kernel on the states with sorted classes. -/
theorem good_sorted : ∀ x : Fin 2, ∀ k : Fin 4, ∀ a b c d : Fin 6, a ≤ b → b ≤ c → c ≤ d →
    Good cL cU cP cM cS x.val k.val ![a, b, c, d] := by
  decide +kernel

lemma good (x k : ℕ) (hx : x < 2) (hk : k < 4) (cl : Fin 4 → Fin 6) :
    Good cL cU cP cM cS x k cl := by
  set e := Tuple.sort cl
  have hmono : Monotone (cl ∘ e) := Tuple.monotone_sort cl
  have h := good_sorted ⟨x, hx⟩ ⟨k, hk⟩ ((cl ∘ e) 0) ((cl ∘ e) 1) ((cl ∘ e) 2) ((cl ∘ e) 3)
    (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
  have h4 : ![(cl ∘ e) 0, (cl ∘ e) 1, (cl ∘ e) 2, (cl ∘ e) 3] = cl ∘ e := by
    funext i; fin_cases i <;> rfl
  rw [h4] at h
  have hc : code (cl ∘ e) = code cl := Equiv.sum_comp e fun i => 5 ^ (cl i).val
  have ht : ∀ φ, trans φ x k (cl ∘ e) = trans φ x k cl := fun φ => by
    have h1 : ∑ i, ((cl ∘ e) i).val % 2 = ∑ i, (cl i).val % 2 :=
      Equiv.sum_comp e fun i => (cl i).val % 2
    have h2 : ∑ i, copy φ x k (code cl) ((cl ∘ e) i).val = ∑ i, copy φ x k (code cl) (cl i).val :=
      Equiv.sum_comp e fun i => copy φ x k (code cl) (cl i).val
    unfold trans; rw [h1, hc, h2]
  unfold Good at h ⊢
  simpa only [hc, ht] using h

def key (s : W → Bool) : ℕ := code (cls s) * 8 + b2n (s (.inl 0)) * 4 + kk s

lemma good_s (s : W → Bool) : Good cL cU cP cM cS (b2n (s (.inl 0))) (kk s) (cls s) := by
  refine good _ _ (by have := b2n_le (s (.inl 0)); omega) ?_ _
  have : kk s ≤ ∑ a : Fin 3, 1 := sum_le_sum fun _ _ => b2n_le _
  simp at this; omega

/- Sections 6 to 8 are stated for arbitrary tables; the certificate is put in at the very end. -/

lemma sum_tree (t : Tree) (s : W → Bool) :
    ∑ v, t.get (key (upd Gr v s))
      = trans (fun x k c => t.get (c * 8 + x * 4 + k)) (b2n (s (.inl 0))) (kk s) (cls s) :=
  lump_step (fun x k c => t.get (c * 8 + x * 4 + k)) s

noncomputable def val (t : Tree) (s : W → Bool) : ℝ := t.get (key s)

noncomputable def r (M : ℕ) : ℝ := 1 - 1 / M
lemma r_lt (M : ℕ) (hM : 1 ≤ M) : r M < 1 := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  unfold r; have := one_div_pos.mpr this; linarith
lemma r_nonneg (M : ℕ) (hM : 1 ≤ M) : 0 ≤ r M := by
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold r; have := (div_le_one (by linarith : (0 : ℝ) < M)).mpr this; linarith

lemma ind_val (s : W → Bool) : ind (.inl 0) s = (b2n (s (.inl 0)) : ℝ) := by
  unfold ind b2n; split <;> simp

lemma sum_L (tL tU tP : Tree) (M S : ℕ)
    (hg : ∀ s : W → Bool, Good tL tU tP M S (b2n (s (.inl 0))) (kk s) (cls s)) (s : W → Bool) : 488 * (val tL) s ≤ ∑ v, (val tL) (upd Gr v s) := by
  have h : 488 * tL.get (key s) ≤ ∑ v, tL.get (key (upd Gr v s)) := by
    rw [sum_tree]; exact (hg s).1
  unfold val; exact_mod_cast h

lemma sum_U (tL tU tP : Tree) (M S : ℕ)
    (hg : ∀ s : W → Bool, Good tL tU tP M S (b2n (s (.inl 0))) (kk s) (cls s)) (s : W → Bool) : ∑ v, (val tU) (upd Gr v s) ≤ 488 * (val tU) s := by
  have h : ∑ v, tU.get (key (upd Gr v s)) ≤ 488 * tU.get (key s) := by
    rw [sum_tree]; exact (hg s).2.1
  unfold val; exact_mod_cast h

lemma sum_P (tL tU tP : Tree) (M S : ℕ)
    (hg : ∀ s : W → Bool, Good tL tU tP M S (b2n (s (.inl 0))) (kk s) (cls s)) (hM : 1 ≤ M) (s : W → Bool) : ∑ v, (val tP) (upd Gr v s) ≤ 488 * (r M * (val tP) s) := by
  have h : M * ∑ v, tP.get (key (upd Gr v s)) ≤ 488 * (M - 1) * tP.get (key s) := by
    rw [sum_tree]; exact (hg s).2.2.1
  have h' : (M : ℝ) * ∑ v, (val tP) (upd Gr v s) ≤ 488 * ((M : ℝ) - 1) * (val tP) s := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hM, Nat.cast_one] at this
    unfold val; exact this
  have hM : (0 : ℝ) < M := by exact_mod_cast hM
  have e : 488 * (r M * (val tP) s) = (488 * ((M : ℝ) - 1) * (val tP) s) / M := by
    unfold r; field_simp
  rw [e, le_div_iff₀ hM, mul_comm]; exact h'

lemma bounds (tL tU tP : Tree) (M S : ℕ)
    (hg : ∀ s : W → Bool, Good tL tU tP M S (b2n (s (.inl 0))) (kk s) (cls s)) (hM : 1 ≤ M) (k : ℕ) : ∀ s,
    (val tL) s ≤ S * (iter (upd Gr) (ind (.inl 0)) k s + 1) + S * (val tP) s * (r M) ^ k
    ∧ S * (iter (upd Gr) (ind (.inl 0)) k s + 1) ≤ (val tU) s + S * (val tP) s * (r M) ^ k := by
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  induction k with
  | zero =>
    intro s
    have h := hg s
    refine ⟨?_, ?_⟩
    · have := (Nat.cast_le (α := ℝ)).mpr h.2.2.2.1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
      simpa [iter, ind_val, val, key] using this
    · have := (Nat.cast_le (α := ℝ)).mpr h.2.2.2.2
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
      simpa [iter, ind_val, val, key] using this
  | succ k ih =>
    intro s
    set I := iter (upd Gr) (ind (.inl 0)) k with hI
    have hsum : ∑ v, (S : ℝ) * (I (upd Gr v s) + 1)
        = 488 * (S * (iter (upd Gr) (ind (.inl 0)) (k + 1) s + 1)) := by
      rw [iter_succ, card_W, ← hI, ← mul_sum, sum_add_distrib]
      simp only [sum_const, card_univ, card_W, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hP : ∑ v, (S : ℝ) * (val tP) (upd Gr v s) * (r M) ^ k ≤ 488 * (S * (val tP) s * (r M) ^ (k + 1)) := by
      rw [← sum_mul, ← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_P tL tU tP M S hg hM s) hS)
        (pow_nonneg (r_nonneg M hM) k)) (le_of_eq ?_)
      ring
    refine ⟨?_, ?_⟩
    · have h1 := sum_le_sum fun v (_ : v ∈ univ) => (ih (upd Gr v s)).1
      rw [sum_add_distrib, hsum] at h1
      have h2 := sum_L tL tU tP M S hg s
      linarith
    · have h1 := sum_le_sum fun v (_ : v ∈ univ) => (ih (upd Gr v s)).2
      rw [sum_add_distrib, hsum] at h1
      have h2 := sum_U tL tU tP M S hg s
      linarith

lemma iter_abs (k : ℕ) : ∀ s, |iter (upd Gr) (ind (.inl 0)) k s| ≤ 1 := by
  induction k with
  | zero => intro s; simp only [iter, Function.iterate_zero, id_eq, ind]; split <;> simp
  | succ k ih =>
    intro s
    rw [iter_succ, card_W, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (488 : ℕ)),
      div_le_one (by norm_num)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => ih _).trans ?_)
    simp

/-! ## 7. The initial law -/

lemma push {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (f : α → β) (g : (ι → β) → ℝ) :
    ∑ C : ι → α, (∏ i, w (C i)) * g (fun i => f (C i))
      = ∑ cl : ι → β, (∏ i, ∑ a ∈ univ.filter (fun a => f a = cl i), w a) * g cl := by
  rw [← Fintype.sum_fiberwise (fun C : ι → α => fun i => f (C i))]
  refine sum_congr rfl fun cl _ => ?_
  rw [prod_univ_sum, sum_mul]
  refine sum_bij' (fun C _ => C.1) (fun C hC => ⟨C, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · funext i; exact (mem_filter.mp (Fintype.mem_piFinset.mp hC i)).2
  · intro C _
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, congrFun C.2 i⟩
  · intros; exact mem_univ _
  · intros; rfl
  · intros; rfl
  · intro C _; rw [C.2]

lemma count_law (p q : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    ∑ d : Fin n → Bool, (∏ j, if d j then p else q) * g (∑ j, b2n (d j))
      = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (p ^ j * q ^ (n - j) * g j) := by
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun t j => decide (j ∈ t)
      invFun := fun d => univ.filter fun j => d j = true
      left_inv := fun t => by ext; simp
      right_inv := fun d => by funext j; simp }
  rw [← Equiv.sum_comp e]
  have h : ∀ t : Finset (Fin n), (∏ j, if e t j then p else q) * g (∑ j, b2n (e t j))
      = (fun c => p ^ c * q ^ (n - c) * g c) t.card := by
    intro t
    have h1 : (∏ j, if e t j then p else q) = p ^ t.card * q ^ (n - t.card) := by
      simp only [e, Equiv.coe_fn_mk, decide_eq_true_eq]
      rw [prod_ite, prod_const, prod_const, filter_univ_mem, filter_not, filter_univ_mem,
        ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
    have h2 : ∑ j, b2n (e t j) = t.card := by
      simp only [e, Equiv.coe_fn_mk, b2n, decide_eq_true_eq]
      rw [sum_boole, filter_univ_mem, Nat.cast_id]
    rw [h1, h2]
  rw [sum_congr rfl fun t _ => h t, ← powerset_univ,
    sum_powerset_apply_card (fun c => p ^ c * q ^ (n - c) * g c), card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]

/-- Integer form of the law of the class of one copy at p = a / 200. -/
def PN (a j : ℕ) : ℕ :=
  (if j % 2 = 1 then a else 200 - a)
    * ∑ i ∈ range 121, if com i = j / 2 then
        (Nat.factorial 120 / (Nat.factorial i * Nat.factorial (120 - i))) * a ^ i * (200 - a) ^ (120 - i)
      else 0

lemma copy_law (a : ℕ) (ha : a ≤ 200) (j : Fin 6) :
    ∑ c ∈ univ.filter (fun c : Option (Fin 120) → Bool =>
        (⟨2 * com (∑ i, b2n (c (some i))) + b2n (c none), by
          have h1 : com (∑ i, b2n (c (some i))) ≤ 2 := by unfold com; split_ifs <;> omega
          have h2 := b2n_le (c none)
          omega⟩ : Fin 6) = j),
      (∏ u, if c u then (a : ℝ) / 200 else 1 - (a : ℝ) / 200)
    = (PN a j.val : ℝ) / 200 ^ 121 := by
  set p : ℝ := (a : ℝ) / 200 with hp
  set q : ℝ := 1 - p with hq
  let e : Bool × (Fin 120 → Bool) ≃ (Option (Fin 120) → Bool) :=
    { toFun := fun x o => o.elim x.1 x.2
      invFun := fun c => (c none, fun i => c (some i))
      left_inv := fun x => rfl
      right_inv := fun c => by funext o; cases o <;> rfl }
  rw [sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hcond : ∀ (y : Bool) (n : ℕ), (2 * com n + b2n y = j.val)
      ↔ (b2n y = j.val % 2 ∧ com n = j.val / 2) := fun y n => by
    have := b2n_le y; omega
  have h1 : ∀ (y : Bool), (∑ d : Fin 120 → Bool,
        if (⟨2 * com (∑ i, b2n (e (y, d) (some i))) + b2n (e (y, d) none), by
          have h1 : com (∑ i, b2n (e (y, d) (some i))) ≤ 2 := by unfold com; split_ifs <;> omega
          have h2 := b2n_le (e (y, d) none)
          omega⟩ : Fin 6) = j
        then ∏ u, (if e (y, d) u then p else q) else 0)
      = if b2n y = j.val % 2 then (if y then p else q)
          * ∑ i ∈ range 121, (Nat.choose 120 i : ℝ) * (p ^ i * q ^ (120 - i)
              * if com i = j.val / 2 then 1 else 0) else 0 := by
    intro y
    rw [← count_law p q (fun n => if com n = j.val / 2 then 1 else 0) 120]
    by_cases hy : b2n y = j.val % 2
    · rw [if_pos hy, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp only [e, Equiv.coe_fn_mk, Option.elim, Fin.ext_iff, hcond, Fintype.prod_option]
      cases y <;> simp [hy] <;> split_ifs <;> rfl
    · rw [if_neg hy]
      refine sum_eq_zero fun d _ => ?_
      simp only [e, Equiv.coe_fn_mk, Option.elim, Fin.ext_iff, hcond]
      simp [hy]
  rw [sum_congr rfl fun y _ => h1 y, Fintype.sum_bool]
  have hq' : q = ((200 - a : ℕ) : ℝ) / 200 := by
    rw [hq, hp, Nat.cast_sub ha]; push_cast; ring
  have hsum : ∑ i ∈ range 121, (Nat.choose 120 i : ℝ) * (p ^ i * q ^ (120 - i)
        * if com i = j.val / 2 then 1 else 0)
      = ((∑ i ∈ range 121, if com i = j.val / 2 then
          (Nat.factorial 120 / (Nat.factorial i * Nat.factorial (120 - i))) * a ^ i
            * (200 - a) ^ (120 - i) else 0 : ℕ) : ℝ) / 200 ^ 120 := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ 120 := by simpa [Nat.lt_succ_iff] using hi
    have h200 : (200 : ℝ) ^ 120 = 200 ^ i * 200 ^ (120 - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    split_ifs
    · rw [← Nat.choose_eq_factorial_div_factorial hi', hp, hq', h200, div_pow, div_pow]
      push_cast
      field_simp
    · simp
  have h121 : (200 : ℝ) ^ 121 = 200 * 200 ^ 120 := pow_succ' _ _
  rw [hsum]
  unfold PN
  rw [Nat.cast_mul, h121]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> rw [h]
  · simp only [b2n, ↓reduceIte, Bool.false_eq_true, zero_ne_one, one_ne_zero, zero_add]
    rw [hq']; ring
  · simp only [b2n, ↓reduceIte, Bool.false_eq_true, zero_ne_one, add_zero]
    rw [hp]; ring

/-- The expectation at time 0 as an integer, from the six class weights `P`. -/
def EN (a : ℕ) (P : List ℕ) (t : Tree) : ℕ :=
  ∑ x : Fin 2, ∑ y : Fin 2, ∑ z : Fin 2, ∑ w : Fin 2,
    ((if x = 1 then a else 200 - a) * (if y = 1 then a else 200 - a)
      * (if z = 1 then a else 200 - a) * (if w = 1 then a else 200 - a))
    * ∑ i : Fin 6, P.getD i 0 * ∑ j : Fin 6, P.getD j 0 * ∑ k : Fin 6, P.getD k 0
      * ∑ l : Fin 6, P.getD l 0
        * t.get ((5 ^ i.val + 5 ^ j.val + 5 ^ k.val + 5 ^ l.val) * 8 + x.val * 4
            + (y.val + z.val + w.val))

lemma sum4 {β : Type*} [Fintype β] (F : (Fin 4 → β) → ℝ) :
    ∑ c : Fin 4 → β, F c = ∑ i, ∑ j, ∑ k, ∑ l, F ![i, j, k, l] := by
  let e : β × β × β × β ≃ (Fin 4 → β) :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      invFun := fun c => (c 0, c 1, c 2, c 3)
      left_inv := fun x => rfl
      right_inv := fun c => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  rfl

theorem expect (a : ℕ) (ha : a ≤ 200) (P : List ℕ) (hP : ∀ j : Fin 6, P.getD j 0 = PN a j)
    (t : Tree) :
    ∑ s : W → Bool, weight ((a : ℝ) / 200) s * t.get (key s) = (EN a P t : ℝ) / 200 ^ 488 := by
  set p : ℝ := (a : ℝ) / 200 with hp
  let e : (Fin 4 → Bool) × (Fin 4 → Option (Fin 120) → Bool) ≃ (W → Bool) :=
    { toFun := fun x => Sum.elim x.1 fun v => x.2 v.1 v.2
      invFun := fun s => (fun a => s (.inl a), fun i o => s (.inr (i, o)))
      left_inv := fun x => rfl
      right_inv := fun s => by funext v; rcases v with a | ⟨i, o⟩ <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  let f : (Option (Fin 120) → Bool) → Fin 6 := fun c =>
    ⟨2 * com (∑ i, b2n (c (some i))) + b2n (c none), by
      have h1 : com (∑ i, b2n (c (some i))) ≤ 2 := by unfold com; split_ifs <;> omega
      have h2 := b2n_le (c none)
      omega⟩
  let wc : (Option (Fin 120) → Bool) → ℝ := fun c => ∏ u, if c u then p else 1 - p
  have h1 : ∀ b : Fin 4 → Bool, ∑ C : Fin 4 → Option (Fin 120) → Bool,
      weight p (e (b, C)) * (t.get (key (e (b, C))) : ℝ)
      = (∏ i, if b i then p else 1 - p) * ∑ cl : Fin 4 → Fin 6,
          (∏ i, (PN a (cl i).val : ℝ) / 200 ^ 121)
          * (t.get (code cl * 8 + b2n (b 0) * 4 + ∑ i : Fin 3, b2n (b i.succ)) : ℝ) := by
    intro b
    have h2 : ∀ C, weight p (e (b, C)) * (t.get (key (e (b, C))) : ℝ)
        = (∏ i, if b i then p else 1 - p) * ((∏ i, wc (C i))
          * (t.get (code (fun i => f (C i)) * 8 + b2n (b 0) * 4
              + ∑ i : Fin 3, b2n (b i.succ)) : ℝ)) := by
      intro C
      have hw : weight p (e (b, C)) = (∏ i, if b i then p else 1 - p) * ∏ i, wc (C i) := by
        unfold weight
        rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
        rfl
      have hk : key (e (b, C)) = code (fun i => f (C i)) * 8 + b2n (b 0) * 4
          + ∑ i : Fin 3, b2n (b i.succ) := rfl
      rw [hw, hk, mul_assoc]
    rw [sum_congr rfl fun C _ => h2 C, ← mul_sum]
    refine congrArg _ ?_
    rw [push wc f fun cl => (t.get (code cl * 8 + b2n (b 0) * 4
      + ∑ i : Fin 3, b2n (b i.succ)) : ℝ)]
    refine sum_congr rfl fun cl _ => ?_
    congr 1
    exact prod_congr rfl fun i _ => copy_law a ha (cl i)
  rw [sum_congr rfl fun b _ => h1 b, sum4]
  have hb : ∀ F : Bool → ℝ, ∑ i, F i = ∑ x : Fin 2, F (decide (x = 1)) := fun F => by
    rw [Fintype.sum_bool, Fin.sum_univ_two, add_comm]; rfl
  simp only [hb]
  have hw : ∀ x : Fin 2, (if x = 1 then p else 1 - p)
      = ((if x = 1 then a else 200 - a : ℕ) : ℝ) / 200 := fun x => by
    by_cases h : x = 1
    · simp [h, hp]
    · simp only [h, ↓reduceIte, hp, Nat.cast_sub ha]
      push_cast; ring
  have hx : ∀ x : Fin 2, b2n (decide (x = 1)) = x.val := by decide
  unfold EN
  simp only [Nat.cast_sum, Nat.cast_mul, sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun w _ => ?_
  rw [sum4]
  simp only [Fin.prod_univ_four, Fin.sum_univ_three, code, Fin.sum_univ_four (fun i => 5 ^ _),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw, hx, hP,
    show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl]
  simp only [mul_sum, sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  simp only [decide_eq_true_eq]
  rw [hw x, hw y, hw z, hw w]
  have h488 : (200 : ℝ) ^ 488 = 200 * 200 * 200 * 200 * 200 ^ 121 * 200 ^ 121 * 200 ^ 121
      * 200 ^ 121 := by
    rw [show (488 : ℕ) = 1 + 1 + 1 + 1 + 121 + 121 + 121 + 121 by norm_num]
    simp only [pow_add, pow_one]
  rw [h488]
  generalize (200 : ℝ) ^ 121 = D
  ring

/-! ## 8. Conclusion -/

/-- A certificate (tables, initial laws and the midpoint inequality) refutes the conjecture. -/
theorem of_certificate (tL tU tP : Tree) (M S : ℕ)
    (hg : ∀ s : W → Bool, Good tL tU tP M S (b2n (s (.inl 0))) (kk s) (cls s))
    (hM : 1 ≤ M) (S_pos : 0 < S) (L94 L97 L100 : List ℕ)
    (P94_ok : ∀ j : Fin 6, L94.getD j 0 = PN 94 j)
    (P97_ok : ∀ j : Fin 6, L97.getD j 0 = PN 97 j)
    (P100_ok : ∀ j : Fin 6, L100.getD j 0 = PN 100 j)
    (gap : EN 94 L94 tU + EN 100 L100 tU < 2 * EN 97 L97 tL) : ¬ Conjecture38 := by
  intro H
  have hW : Fintype.card W = 488 := card_W
  set a : ℝ → ℕ → ℝ := fun p k =>
    ∑ s : W → Bool, weight p s * iter (upd Gr) (ind (.inl 0)) k s with ha
  set E : ℝ → ((W → Bool) → ℝ) → ℝ := fun p v => ∑ s : W → Bool, weight p s * v s with hE
  have hprob : ∀ p t, prob Gr (.inl 0) t p = mix (488 * t) (a p) := fun p t => by
    unfold prob; rw [hW]; rfl
  have hS : (0 : ℝ) < S := by exact_mod_cast S_pos
  have hw0 : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ s : W → Bool, 0 ≤ weight p s := fun p h0 h1 s =>
    prod_nonneg fun v _ => by split <;> linarith
  have hab : ∀ p k, |a p k| ≤ ∑ s : W → Bool, |weight p s| := fun p k => by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (iter_abs k s)
  have hw1 : ∀ p : ℝ, ∑ s : W → Bool, weight p s = 1 := fun p => by
    have h := prod_univ_sum (fun _ : W => (univ : Finset Bool))
      (fun _ b => if b then p else 1 - p)
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
      prod_const_one, Fintype.piFinset_univ] at h
    exact h.symm
  clear_value a E
  -- bounds on the discrete chain, averaged over the initial law
  have low : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ k,
      -a p k ≤ -(E p (val tL) / S - 1) + E p (val tP) * (r M) ^ k := by
    intro p h0 h1 k
    have h := sum_le_sum fun s (_ : s ∈ univ) =>
      mul_le_mul_of_nonneg_left (bounds tL tU tP M S hg hM k s).1 (hw0 p h0 h1 s)
    have e : ∑ s : W → Bool, weight p s * (S * (iter (upd Gr) (ind (.inl 0)) k s + 1)
          + S * (val tP) s * (r M) ^ k) = S * (a p k + 1) + S * E p (val tP) * (r M) ^ k := by
      have : ∀ s : W → Bool, weight p s * (S * (iter (upd Gr) (ind (.inl 0)) k s + 1)
            + S * (val tP) s * (r M) ^ k)
          = S * (weight p s * iter (upd Gr) (ind (.inl 0)) k s) + S * weight p s
            + (S * (r M) ^ k) * (weight p s * (val tP) s) := fun s => by ring
      rw [sum_congr rfl fun s _ => this s, sum_add_distrib, sum_add_distrib, ← mul_sum,
        ← mul_sum, ← mul_sum, hw1]
      simp only [ha, hE]; ring
    rw [e] at h
    have h2 : E p (val tL) / S ≤ a p k + 1 + E p (val tP) * (r M) ^ k := by
      have h' : E p (val tL) = ∑ s : W → Bool, weight p s * val tL s := by rw [hE]
      rw [div_le_iff₀ hS, h']; calc _ ≤ _ := h
        _ = _ := by ring
    linarith
  have upp : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ k, a p k ≤ (E p (val tU) / S - 1) + E p (val tP) * (r M) ^ k := by
    intro p h0 h1 k
    have h := sum_le_sum fun s (_ : s ∈ univ) =>
      mul_le_mul_of_nonneg_left (bounds tL tU tP M S hg hM k s).2 (hw0 p h0 h1 s)
    have e1 : ∑ s : W → Bool, weight p s * (S * (iter (upd Gr) (ind (.inl 0)) k s + 1))
        = S * (a p k + 1) := by
      have : ∀ s : W → Bool, weight p s * (S * (iter (upd Gr) (ind (.inl 0)) k s + 1))
          = S * (weight p s * iter (upd Gr) (ind (.inl 0)) k s) + S * weight p s :=
        fun s => by ring
      rw [sum_congr rfl fun s _ => this s, sum_add_distrib, ← mul_sum, ← mul_sum, hw1]
      simp only [ha]; ring
    have e2 : ∑ s : W → Bool, weight p s * ((val tU) s + S * (val tP) s * (r M) ^ k)
        = E p (val tU) + S * E p (val tP) * (r M) ^ k := by
      have : ∀ s : W → Bool, weight p s * ((val tU) s + S * (val tP) s * (r M) ^ k)
          = weight p s * (val tU) s + (S * (r M) ^ k) * (weight p s * (val tP) s) := fun s => by ring
      rw [sum_congr rfl fun s _ => this s, sum_add_distrib, ← mul_sum]
      simp only [hE]; ring
    rw [e1, e2] at h
    have h2 : a p k + 1 ≤ E p (val tU) / S + E p (val tP) * (r M) ^ k := by
      have : E p (val tU) / S + E p (val tP) * (r M) ^ k = (E p (val tU) + S * E p (val tP) * (r M) ^ k) / S := by
        field_simp
      rw [this, le_div_iff₀ hS, mul_comm]; exact h
    linarith
  -- the three points
  set p0 : ℝ := ((94 : ℕ) : ℝ) / 200 with h0
  set p1 : ℝ := ((97 : ℕ) : ℝ) / 200 with h1
  set p2 : ℝ := ((100 : ℕ) : ℝ) / 200 with h2
  have hp0 : p0 ∈ Set.Icc (0 : ℝ) (1 / 2) := by rw [h0]; constructor <;> norm_num
  have hp2 : p2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by rw [h2]; constructor <;> norm_num
  have hmid : (1 / 2 : ℝ) * p0 + 1 / 2 * p2 = p1 := by rw [h0, h1, h2]; norm_num
  have num : (E p0 (val tU) / S - 1) + (E p2 (val tU) / S - 1) < 2 * (E p1 (val tL) / S - 1) := by
    have e0 : E p0 (val tU) = (EN 94 L94 tU : ℝ) / 200 ^ 488 := by
      simp only [hE, val]; exact expect 94 (by norm_num) L94 P94_ok tU
    have e1 : E p1 (val tL) = (EN 97 L97 tL : ℝ) / 200 ^ 488 := by
      simp only [hE, val]; exact expect 97 (by norm_num) L97 P97_ok tL
    have e2 : E p2 (val tU) = (EN 100 L100 tU : ℝ) / 200 ^ 488 := by
      simp only [hE, val]; exact expect 100 (by norm_num) L100 P100_ok tU
    have hD : (0 : ℝ) < 200 ^ 488 := by positivity
    have g : (EN 94 L94 tU : ℝ) + EN 100 L100 tU < 2 * EN 97 L97 tL := by exact_mod_cast gap
    have g' : E p0 (val tU) + E p2 (val tU) < 2 * E p1 (val tL) := by
      rw [e0, e1, e2, ← add_div, ← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right hD).mpr g
    have g'' : E p0 (val tU) / S + E p2 (val tU) / S < 2 * (E p1 (val tL) / S) := by
      rw [← add_div, ← mul_div_assoc]
      exact div_lt_div_of_pos_right g' hS
    linarith
  -- large times
  set err : ℝ → ℝ → ℝ := fun p t => E p (val tP) * Real.exp (-(488 * t * (1 - r M))) with herr
  have et : ∀ p, Tendsto (err p) atTop (𝓝 0) := fun p =>
    err_tendsto 488 (by norm_num) (E p (val tP)) (r M) (r_lt M hM)
  have key2 : ∀ᶠ t in atTop,
      (E p0 (val tU) / S - 1 + err p0 t) + (E p2 (val tU) / S - 1 + err p2 t)
        < 2 * (E p1 (val tL) / S - 1 - err p1 t) := by
    refine Tendsto.eventually_lt
      (((et p0).const_add _).add ((et p2).const_add _))
      ((((et p1).const_sub _).const_mul 2)) ?_
    simpa using num
  obtain ⟨t, ht, ht0⟩ := (key2.and (eventually_ge_atTop 0)).exists
  have hl : (0 : ℝ) ≤ 488 * t := by positivity
  have U0 : mix (488 * t) (a p0) ≤ E p0 (val tU) / S - 1 + err p0 t :=
    mix_le _ _ _ _ _ _ hl (hab p0) (upp p0 hp0.1 (le_trans hp0.2 (by norm_num)))
  have U2 : mix (488 * t) (a p2) ≤ E p2 (val tU) / S - 1 + err p2 t :=
    mix_le _ _ _ _ _ _ hl (hab p2) (upp p2 hp2.1 (le_trans hp2.2 (by norm_num)))
  have L1 : -mix (488 * t) (a p1) ≤ -(E p1 (val tL) / S - 1) + err p1 t := by
    rw [← mix_neg]
    refine mix_le _ _ _ _ (∑ s : W → Bool, |weight p1 s|) _ hl
      (fun k => by rw [abs_neg]; exact hab p1 k) (low p1 ?_ ?_)
    · rw [h1]; positivity
    · rw [h1]; norm_num
  have c := (H W Gr (.inl 0) t ht0).2 hp0 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at c
  rw [hmid, hprob, hprob, hprob] at c
  linarith

/-! ## 9. The certificate put in -/

lemma cP94_ok : ∀ j : Fin 6, P94.getD j 0 = PN 94 j := by decide +kernel
lemma cP97_ok : ∀ j : Fin 6, P97.getD j 0 = PN 97 j := by decide +kernel
lemma cP100_ok : ∀ j : Fin 6, P100.getD j 0 = PN 100 j := by decide +kernel
lemma cgap : EN 94 P94 cU + EN 100 P100 cU < 2 * EN 97 P97 cL := by decide +kernel
lemma cM_one : 1 ≤ cM := by decide +kernel
lemma cS_pos : 0 < cS := Nat.two_pow_pos 40

/-- **Conjecture 3.8 of Amir, Baldasso and Beilin is false.** -/
theorem not_conjecture38 : ¬ Conjecture38 :=
  of_certificate cL cU cP cM cS good_s cM_one cS_pos P94 P97 P100 cP94_ok cP97_ok cP100_ok cgap

#print axioms not_conjecture38

end MedianConvexity
