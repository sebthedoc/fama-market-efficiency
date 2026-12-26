import Mathlib.Data.Fintype.Pi
import Mathlib.Data.NNRat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 5000

/-!
# NP-hardness of `(1, β)`-Det for `n = 3` in the general non-monotone model

Formalization of `SPEC_general.md` for the open problem `loiseau-mauras-xu-rd-n3`
(Loiseau, Mauras, Xu, "Complexity of Auctions with Interdependence", arXiv:2603.18668v1,
Section 5.2, paper p. 27 / PDF p. 28).

Scope:
- General (non-monotone) model of the paper: `n = 3` agents, signals `[k]^3`,
  positive integer values `v_i(s)`, strict partial orders `σ_i(s_{-i}) = {(a,b) : v_i(a,s_{-i}) < v_i(b,s_{-i})}`.
- For every integer `c ≥ 4`, explicit polynomial-size construction `mkInstance φ c hc`
  from any 3-CNF formula `φ` to an `n = 3` instance on `[k]^3` with
  `k = n + 4m + 1` and all values in `1 .. c(3D + k)` (`D = n + 13m + 2`):
  - If `φ` is satisfiable, `R*_D(v) = 1`.
  - If `φ` is unsatisfiable, `R*_D(v) = c`.
  - Taking any integer `c > β` gives NP-hardness of `(1, β)`-Det for `n = 3` for all `β > 1`.
- NOT covered: increasing (monotone) valuations stay open.
-/

namespace LMX3

/-! ## Part 1: the finite wire pattern (no formula involved) -/

/-- `fv neg` = the axis `f` of a literal: 0 for a positive literal, 1 for a negated one. -/
def fv (neg : Bool) : Fin 3 := if neg then 1 else 0

/-- The five entries `e_1..e_5` (0-based index `t = 0..4`) of the wire pattern `e(a,f)` of the
specification, section 1.1: port `a`, literal sign `neg`. -/
def e (a : Fin 3) (neg : Bool) (t : ℕ) : Fin 3 :=
  if t = 0 then a else if t = 1 then a + 1 else if t = 2 then a + 2
  else if t = 3 then (if (fv neg - a).val = 0 then a + 1 else a)
  else (if (fv neg - a).val = 0 then a else if (fv neg - a).val = 1 then a + 1 else a + 2)

/-- Number of `m ∈ 1..j` with `e_m = g` (`j : Fin 6` is the wire position `P_j`). -/
def cnt (E : ℕ → Fin 3) (g : Fin 3) (j : Fin 6) : ℕ :=
  ((Finset.range 5).filter (fun m : ℕ => m < j.val ∧ E m = g)).card

inductive Kind | t | v | w
  deriving DecidableEq

/-- Kind of the label of `P_j` on axis `g`: clause-shared (`t`), variable-shared (`v`),
wire-private (`w`). -/
def kind (a : Fin 3) (neg : Bool) (j : Fin 6) (g : Fin 3) : Kind :=
  if cnt (e a neg) g j = 0 then Kind.t
  else if cnt (e a neg) g j = cnt (e a neg) g 5 then Kind.v else Kind.w

/-- Allowed agents of `P_j` (j=0: `T_C`, all three; j=5: `V_p`, agents 0,1;
j=1..4: `{e_j, e_{j+1}}`). -/
def Aab (a : Fin 3) (neg : Bool) (j : Fin 6) (g : Fin 3) : Bool :=
  if j.val = 0 then true
  else if j.val = 5 then decide (g.val ≤ 1)
  else decide (g = e a neg (j.val - 1) ∨ g = e a neg j.val)

/-- The edge axis of the wire edges `P0→P1 (e_1), P2→P1 (e_2), P2→P3 (e_3), P4→P3 (e_4),
P4→P5 (e_5)`. -/
def edgeAx (a : Fin 3) (neg : Bool) (j j' : Fin 6) : Option (Fin 3) :=
  if j.val = 0 ∧ j'.val = 1 then some (e a neg 0)
  else if j.val = 2 ∧ j'.val = 1 then some (e a neg 1)
  else if j.val = 2 ∧ j'.val = 3 then some (e a neg 2)
  else if j.val = 4 ∧ j'.val = 3 then some (e a neg 3)
  else if j.val = 4 ∧ j'.val = 5 then some (e a neg 4)
  else none

/-- When do two labels with kinds `k1`, `k2` coincide, given whether the clauses, variables,
ports coincide. -/
def eqv (k1 k2 : Kind) (cE pE aE : Bool) : Bool :=
  match k1, k2 with
  | Kind.t, Kind.t => cE
  | Kind.v, Kind.v => pE
  | Kind.w, Kind.w => cE && aE
  | _, _ => false

/-- Wire-level winner of the cell `P_j`. `chv` = the chosen port of the clause (for `T_C`),
`al` = the truth value of the variable, `L` is whether the literal of the wire is true. -/
def wab (a : Fin 3) (neg : Bool) (j : Fin 6) (chv : Fin 3) (al : Bool) : Fin 3 :=
  let L : Bool := decide (al = !neg)
  if j.val = 0 then chv
  else if j.val = 5 then (if al then 0 else 1)
  else if j.val = 1 then (if L then e a neg 0 else e a neg 1)
  else if j.val = 2 then (if L then e a neg 2 else e a neg 1)
  else if j.val = 3 then (if L then e a neg 2 else e a neg 3)
  else (if L then e a neg 4 else e a neg 3)

/-! Basic facts about the pattern, by exhaustive check. -/

theorem e_first (a : Fin 3) (neg : Bool) : e a neg 0 = a := by revert a neg; decide

theorem e_last (a : Fin 3) (neg : Bool) : e a neg 4 = fv neg := by revert a neg; decide

theorem e_ne (a : Fin 3) (neg : Bool) (t : Fin 4) :
    e a neg t.val ≠ e a neg (t.val + 1) := by
  revert a neg t; decide

/-- The labels of an edge's two ends agree off the edge axis. -/
theorem edge_agree (a : Fin 3) (neg : Bool) (j j' : Fin 6) (i : Fin 3)
    (h : edgeAx a neg j j' = some i) (g : Fin 3) (hg : g ≠ i) :
    kind a neg j g = kind a neg j' g := by
  revert a neg j j' i g; decide

theorem edge_cap (a : Fin 3) (neg : Bool) (j j' : Fin 6) (i : Fin 3)
    (h : edgeAx a neg j j' = some i) :
    Aab a neg j i = true ∧ Aab a neg j' i = true ∧ j.val % 2 = 0 ∧ j'.val % 2 = 1 := by
  revert a neg j j' i; decide

/-- (K1) Equal positions. -/
theorem K1 (a a' : Fin 3) (n n' : Bool) (cE pE : Bool) (j j' : Fin 6)
    (hcons : cE = true → a = a' → pE = true ∧ n = n')
    (h : ∀ g, eqv (kind a n j g) (kind a' n' j' g) cE pE (decide (a = a')) = true) :
    (j.val = 0 ∧ j'.val = 0 ∧ cE = true) ∨ (j.val = 5 ∧ j'.val = 5 ∧ pE = true) ∨
    (j = j' ∧ 1 ≤ j.val ∧ j.val ≤ 4 ∧ cE = true ∧ a = a') := by
  revert a a' n n' cE pE j j' hcons h; decide

/-- (K2) No accidental collinearity: two cells (source `j` even, sink `j'` odd) agreeing off
axis `i` are an edge of a wire, up to the identification of `T_C` and `V_p`. -/
theorem K2 (a a' : Fin 3) (n n' : Bool) (cE pE : Bool) (j j' : Fin 6) (i : Fin 3)
    (hcons : cE = true → a = a' → pE = true ∧ n = n')
    (hj : j.val % 2 = 0) (hj' : j'.val % 2 = 1)
    (h : ∀ g, g ≠ i → eqv (kind a n j g) (kind a' n' j' g) cE pE (decide (a = a')) = true) :
    (cE = true ∧ a = a' ∧ edgeAx a n j j' = some i) ∨
    (j.val = 0 ∧ cE = true ∧ edgeAx a' n' 0 j' = some i) ∨
    (j'.val = 5 ∧ pE = true ∧ edgeAx a n j 5 = some i) := by
  revert a a' n n' cE pE j j' i hcons hj hj' h; decide

/-- (K2_ss) Two sources agreeing off axis `i` are either the same cell, or two `P_4` cells
entering the same variable with the same literal sign `n = n'` on axis `i = fv n`. -/
theorem K2_ss (a a' : Fin 3) (n n' : Bool) (cE pE : Bool) (j j' : Fin 6) (i : Fin 3)
    (hcons : cE = true → a = a' → pE = true ∧ n = n')
    (hj : j.val % 2 = 0) (hj' : j'.val % 2 = 0)
    (h : ∀ g, g ≠ i → eqv (kind a n j g) (kind a' n' j' g) cE pE (decide (a = a')) = true) :
    (j.val = 0 ∧ j'.val = 0 ∧ cE = true) ∨
    (j = j' ∧ cE = true ∧ a = a') ∨
    (j.val = 4 ∧ j'.val = 4 ∧ pE = true ∧ n = n' ∧ i = fv n) := by
  revert a a' n n' cE pE j j' i hcons hj hj' h; decide

/-- (K2_tt) Two sinks agreeing off axis `i` are the same cell. -/
theorem K2_tt (a a' : Fin 3) (n n' : Bool) (cE pE : Bool) (j j' : Fin 6) (i : Fin 3)
    (hcons : cE = true → a = a' → pE = true ∧ n = n')
    (hj : j.val % 2 = 1) (hj' : j'.val % 2 = 1)
    (h : ∀ g, g ≠ i → eqv (kind a n j g) (kind a' n' j' g) cE pE (decide (a = a')) = true) :
    (j.val = 5 ∧ j'.val = 5 ∧ pE = true) ∨
    (j = j' ∧ cE = true ∧ a = a') := by
  revert a a' n n' cE pE j j' i hcons hj hj' h; decide

/-- edge propagation of the intended winners -/
theorem edge_w (a : Fin 3) (neg : Bool) (j j' : Fin 6) (i : Fin 3) (chv : Fin 3) (al : Bool)
    (h : edgeAx a neg j j' = some i)
    (hch : chv = a → decide (al = !neg) = true) :
    wab a neg j chv al = i → wab a neg j' chv al = i := by
  revert a neg j j' i chv al h hch; decide

theorem wab_four_eq_fv (a : Fin 3) (neg : Bool) (chv : Fin 3) (al : Bool) :
    wab a neg 4 chv al = fv neg ↔ decide (al = !neg) = true := by
  revert a neg chv al; decide

theorem wab_cap (a : Fin 3) (neg : Bool) (j : Fin 6) (chv : Fin 3) (al : Bool) :
    Aab a neg j (wab a neg j chv al) = true := by
  revert a neg j chv al; decide

theorem kind_zero (a : Fin 3) (neg : Bool) (g : Fin 3) : kind a neg 0 g = Kind.t := by
  revert a neg g; decide

theorem kind_five (a : Fin 3) (neg : Bool) (g : Fin 3) : kind a neg 5 g = Kind.v := by
  revert a neg g; decide

theorem Aab_ne (a : Fin 3) (neg : Bool) (j : Fin 6) : ∃ i, Aab a neg j i = true := by
  revert a neg j; decide

theorem Aab_zero (a : Fin 3) (neg : Bool) (i : Fin 3) : Aab a neg 0 i = true := by
  revert a neg i; decide

theorem Aab_five (a : Fin 3) (neg : Bool) (i : Fin 3) :
    Aab a neg 5 i = decide (i.val ≤ 1) := by
  revert a neg i; decide

theorem Aab_one (a : Fin 3) (neg : Bool) (g : Fin 3) (h : Aab a neg 1 g = true) :
    g = e a neg 0 ∨ g = e a neg 1 := by
  revert a neg g h; decide

theorem Aab_two (a : Fin 3) (neg : Bool) (g : Fin 3) (h : Aab a neg 2 g = true) :
    g = e a neg 1 ∨ g = e a neg 2 := by
  revert a neg g h; decide

theorem Aab_three (a : Fin 3) (neg : Bool) (g : Fin 3) (h : Aab a neg 3 g = true) :
    g = e a neg 2 ∨ g = e a neg 3 := by
  revert a neg g h; decide

theorem Aab_four (a : Fin 3) (neg : Bool) (g : Fin 3) (h : Aab a neg 4 g = true) :
    g = e a neg 3 ∨ g = e a neg 4 := by
  revert a neg g h; decide

/-! ## Part 2: Model, 3-CNF formulas, and gadget construction -/

/-- A deterministic allocation rule on `[k]^3` for 3 agents. -/
abbrev Rule (k : ℕ) := (Fin 3 → Fin k) → Fin 3

/-- A valuation profile on `[k]^3` for 3 agents with positive integer values. -/
structure Instance (k : ℕ) where
  v : Fin 3 → (Fin 3 → Fin k) → ℕ
  pos : ∀ i s, 0 < v i s

/-- Truthfulness (monotonicity) for the strict partial orders `σ_i(s_{-i})` induced by `v_i`:
    whenever `s` and `s'` agree on all axes except `i` and `v_i(s) < v_i(s')`,
    if agent `i` wins at `s` then agent `i` wins at `s'`. -/
def IsTruthful {k : ℕ} (inst : Instance k) (w : Rule k) : Prop :=
  ∀ (i : Fin 3) (s s' : Fin 3 → Fin k),
    (∀ g, g ≠ i → s g = s' g) →
    inst.v i s < inst.v i s' →
    w s = i → w s' = i

/-- Approximation ratio of a rule `w`: `max_s max_j v_j(s) / v_{w(s)}(s)`. -/
def ruleRatio {k : ℕ} (inst : Instance k) (w : Rule k) : ℚ≥0 :=
  Finset.univ.sup (fun s => Finset.univ.sup (fun j =>
    (inst.v j s : ℚ≥0) / (inst.v (w s) s : ℚ≥0)))

/-- The set of ratios achieved by truthful deterministic rules. -/
def truthfulRatios {k : ℕ} (inst : Instance k) : Set ℚ≥0 :=
  {r | ∃ w : Rule k, IsTruthful inst w ∧ ruleRatio inst w = r}

theorem one_le_ruleRatio {k : ℕ} (hk : 0 < k) (inst : Instance k) (w : Rule k) :
    (1 : ℚ≥0) ≤ ruleRatio inst w := by
  let s0 : Fin 3 → Fin k := fun _ => ⟨0, hk⟩
  have hpos : (0 : ℚ≥0) < (inst.v (w s0) s0 : ℚ≥0) := by
    exact_mod_cast inst.pos (w s0) s0
  have h1 : (1 : ℚ≥0) = (inst.v (w s0) s0 : ℚ≥0) / (inst.v (w s0) s0 : ℚ≥0) :=
    (div_self (ne_of_gt hpos)).symm
  rw [h1]
  refine le_trans (Finset.le_sup (f := fun j =>
    (inst.v j s0 : ℚ≥0) / (inst.v (w s0) s0 : ℚ≥0)) (Finset.mem_univ (w s0))) ?_
  exact Finset.le_sup (f := fun s => Finset.univ.sup (fun j =>
    (inst.v j s : ℚ≥0) / (inst.v (w s) s : ℚ≥0))) (Finset.mem_univ s0)

theorem const_zero_truthful {k : ℕ} (inst : Instance k) :
    IsTruthful inst (fun _ => 0) := by
  intro i s s' _ _ h
  exact h

/-- Reusable `c * M(s)` / `M(s)` valuation shape: agent `i` gets `c * M(s)` when allowed at `s`
    and `M(s)` otherwise. Shared between the general (non-monotone) instance below and any
    increasing-values instance (e.g. `M s = (2 * c) ^ (s 0 + s 1 + s 2)`). -/
def IsAllowedScaled {k : ℕ} (inst : Instance k) (c : ℕ)
    (A : (Fin 3 → Fin k) → Fin 3 → Bool) (M : (Fin 3 → Fin k) → ℕ) : Prop :=
  ∀ i s, inst.v i s = if A s i then c * M s else M s

/-- Generic allowed-set forcing: in any `IsAllowedScaled` instance where every signal has at least
    one allowed agent, any rule with ratio strictly below `c` picks an allowed agent everywhere. -/
theorem ratio_lt_imp_allowed {k : ℕ} {inst : Instance k} {c : ℕ}
    {A : (Fin 3 → Fin k) → Fin 3 → Bool} {M : (Fin 3 → Fin k) → ℕ}
    (hform : IsAllowedScaled inst c A M)
    (hne : ∀ s, ∃ j, A s j = true)
    {w : Rule k} (hr : ruleRatio inst w < (c : ℚ≥0)) :
    ∀ s, A s (w s) = true := by
  intro s
  by_contra hnot
  have hf : A s (w s) = false := Bool.eq_false_iff.mpr hnot
  obtain ⟨j, hj⟩ := hne s
  have hMpos_nat : 0 < M s := by
    have hpos := inst.pos (w s) s
    rw [hform (w s) s, ite_eq_right (by simp [hf])] at hpos
    exact hpos
  have hMpos : (0 : ℚ≥0) < (M s : ℚ≥0) := by exact_mod_cast hMpos_nat
  have hc_eq : (c : ℚ≥0) = (inst.v j s : ℚ≥0) / (inst.v (w s) s : ℚ≥0) := by
    rw [hform j s, hform (w s) s, ite_eq_left hj, ite_eq_right (by simp [hf])]
    push_cast
    exact (mul_div_cancel_right₀ (c : ℚ≥0) (ne_of_gt hMpos)).symm
  have hle : (c : ℚ≥0) ≤ ruleRatio inst w := by
    rw [hc_eq]
    refine le_trans (Finset.le_sup (f := fun j' =>
      (inst.v j' s : ℚ≥0) / (inst.v (w s) s : ℚ≥0)) (Finset.mem_univ j)) ?_
    exact Finset.le_sup (f := fun s' => Finset.univ.sup (fun j' =>
      (inst.v j' s' : ℚ≥0) / (inst.v (w s') s' : ℚ≥0))) (Finset.mem_univ s)
  exact not_lt_of_ge hle hr

/-- Generic ratio-1 certificate: in any `IsAllowedScaled` instance with `c ≥ 1` on a nonempty
    grid, any rule that always selects an allowed agent achieves ratio exactly `1`. -/
theorem allowed_imp_ratio_eq_one {k : ℕ} {inst : Instance k} {c : ℕ} (hc : 1 ≤ c) (hk : 0 < k)
    {A : (Fin 3 → Fin k) → Fin 3 → Bool} {M : (Fin 3 → Fin k) → ℕ}
    (hform : IsAllowedScaled inst c A M)
    {w : Rule k} (hall : ∀ s, A s (w s) = true) :
    ruleRatio inst w = 1 := by
  apply le_antisymm
  · unfold ruleRatio
    refine Finset.sup_le (fun s _ => Finset.sup_le (fun j _ => ?_))
    have hpos : (0 : ℚ≥0) < (inst.v (w s) s : ℚ≥0) := by exact_mod_cast inst.pos (w s) s
    rw [div_le_one hpos]
    have hle : inst.v j s ≤ inst.v (w s) s := by
      rw [hform j s, hform (w s) s, ite_eq_left (hall s)]
      split_ifs <;> nlinarith
    exact_mod_cast hle
  · exact one_le_ruleRatio hk inst w

/-- Generic bridge to coordinate monotonicity for increasing-value instances: if `M` satisfies
    `c * M s < M s'` whenever `s` and `s'` agree off axis `i` with `s i < s' i` (for instance,
    `M s = (2 * c) ^ (s 0 + s 1 + s 2)`), then `v_i` is strictly increasing along axis `i`, so
    `IsTruthful inst w` is equivalent to standard coordinate monotonicity (`w s = i → w s' = i`). -/
theorem isTruthful_iff_coordMonotone {k : ℕ} {inst : Instance k} {c : ℕ} (hc : 1 ≤ c)
    {A : (Fin 3 → Fin k) → Fin 3 → Bool} {M : (Fin 3 → Fin k) → ℕ}
    (hform : IsAllowedScaled inst c A M)
    (hM_inc : ∀ i s s', (∀ g, g ≠ i → s g = s' g) → s i < s' i → c * M s < M s')
    (w : Rule k) :
    IsTruthful inst w ↔
      ∀ (i : Fin 3) (s s' : Fin 3 → Fin k),
        (∀ g, g ≠ i → s g = s' g) → s i < s' i → w s = i → w s' = i := by
  have hv_lt : ∀ i s s', (∀ g, g ≠ i → s g = s' g) → s i < s' i → inst.v i s < inst.v i s' := by
    intro i s s' hline hlt
    have hm := hM_inc i s s' hline hlt
    rw [hform i s, hform i s']
    split_ifs <;> nlinarith
  constructor
  · intro ht i s s' hline hlt hw
    exact ht i s s' hline (hv_lt i s s' hline hlt) hw
  · intro hm i s s' hline hlt hw
    have hsi : s i < s' i := by
      rcases lt_trichotomy (s i) (s' i) with h | h | h
      · exact h
      · exfalso
        have heq : s = s' := funext fun g => by
          by_cases hg : g = i
          · subst hg; exact h
          · exact hline g hg
        subst heq; exact lt_irrefl _ hlt
      · exfalso
        have hgt := hv_lt i s' s (fun g hg => (hline g hg).symm) h
        exact lt_asymm hlt hgt
    exact hm i s s' hline hsi hw

/-- A literal over `n` Boolean variables (`neg = false` for `+var`, `neg = true` for `-var`). -/
structure Lit (n : ℕ) where
  var : Fin n
  neg : Bool
  deriving DecidableEq

def Lit.eval {n : ℕ} (α : Fin n → Bool) (l : Lit n) : Bool :=
  if l.neg then !α l.var else α l.var

theorem eval_eq_decide {n : ℕ} (α : Fin n → Bool) (l : Lit n) :
    decide (α l.var = !l.neg) = l.eval α := by
  unfold Lit.eval
  cases h1 : α l.var <;> cases h2 : l.neg <;> rfl

/-- A 3-CNF formula with `n` variables and `m` clauses of 3 literals each. -/
structure Formula where
  n : ℕ
  m : ℕ
  clause : Fin m → Fin 3 → Lit n

def Formula.satBy (φ : Formula) (α : Fin φ.n → Bool) : Prop :=
  ∀ C : Fin φ.m, ∃ a : Fin 3, (φ.clause C a).eval α = true

def Formula.SAT (φ : Formula) : Prop :=
  ∃ α : Fin φ.n → Bool, φ.satBy α

/-- Number of gadget cells `N = n + 13m`. -/
def N (φ : Formula) : ℕ := φ.n + 13 * φ.m

/-- Side length `k = n + 4m + 1` of `[k]^3` (always positive, polynomial in `n + m`). -/
def k (φ : Formula) : ℕ := φ.n + 4 * φ.m + 1

/-- Offset `D = N + 2` (so `k < D` unconditionally). -/
def D (φ : Formula) : ℕ := N φ + 2

theorem k_pos (φ : Formula) : 0 < k φ := by dsimp [k]; omega

theorem k_lt_D (φ : Formula) : k φ < D φ := by dsimp [k, D, N]; omega

/-- Gadget cells: variables `V_p`, clauses `T_C`, and interior wire cells `P_1..P_4`
(indexed by `j : Fin 4` representing `P_{j+1}`). -/
inductive Cell (φ : Formula) where
  | var (p : Fin φ.n)
  | cls (C : Fin φ.m)
  | mid (C : Fin φ.m) (a : Fin 3) (j : Fin 4)
  deriving DecidableEq

/-- Injective numbering of gadget cells into `0 .. N - 1`. -/
def cellIdx {φ : Formula} : Cell φ → ℕ
  | Cell.var p => p.val
  | Cell.cls C => φ.n + C.val
  | Cell.mid C a j => φ.n + φ.m + 12 * C.val + 4 * a.val + j.val

theorem cellIdx_lt {φ : Formula} (u : Cell φ) : cellIdx u < N φ := by
  cases u with
  | var p => dsimp [cellIdx, N]; omega
  | cls C => dsimp [cellIdx, N]; omega
  | mid C a j => dsimp [cellIdx, N]; omega

theorem cellIdx_inj {φ : Formula} {u u' : Cell φ} (h : cellIdx u = cellIdx u') : u = u' := by
  cases u <;> cases u' <;> dsimp [cellIdx] at h
  · congr; exact Fin.ext h
  · omega
  · omega
  · omega
  · congr; exact Fin.ext (by omega)
  · omega
  · omega
  · omega
  · congr 1
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)

/-- Sinks are `V_p`, `P_1` (`j=0`), `P_3` (`j=2`); sources are `T_C`, `P_2` (`j=1`), `P_4` (`j=3`). -/
def isSink {φ : Formula} : Cell φ → Bool
  | Cell.var _ => true
  | Cell.cls _ => false
  | Cell.mid _ _ j => decide (j.val % 2 = 0)

/-- The `j`-th cell `P_j` (`j : Fin 6`) of wire `(C, a)`. -/
def wireCell (φ : Formula) (C : Fin φ.m) (a : Fin 3) (j : Fin 6) : Cell φ :=
  if h0 : j.val = 0 then Cell.cls C
  else if h5 : j.val = 5 then Cell.var (φ.clause C a).var
  else Cell.mid C a ⟨j.val - 1, by omega⟩

theorem isSink_wireCell (φ : Formula) (C : Fin φ.m) (a : Fin 3) (j : Fin 6) :
    isSink (wireCell φ C a j) = decide (j.val % 2 = 1) := by
  unfold wireCell
  split_ifs with h0 h5
  · dsimp [isSink]; simp [h0]
  · dsimp [isSink]; simp [h5]
  · dsimp [isSink]; simp; omega

/-- Allowed agents of a gadget cell. -/
def cellAllowed (φ : Formula) (u : Cell φ) (g : Fin 3) : Bool :=
  match u with
  | Cell.var _ => decide (g.val ≤ 1)
  | Cell.cls _ => true
  | Cell.mid C a j => Aab a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g

theorem cellAllowed_wireCell (φ : Formula) (C : Fin φ.m) (a : Fin 3) (j : Fin 6) (g : Fin 3) :
    cellAllowed φ (wireCell φ C a j) g = Aab a (φ.clause C a).neg j g := by
  unfold wireCell
  split_ifs with h0 h5
  · have hj : j = 0 := Fin.ext h0
    subst hj; exact (Aab_zero a (φ.clause C a).neg g).symm
  · have hj : j = 5 := Fin.ext h5
    subst hj; exact (Aab_five a (φ.clause C a).neg g).symm
  · dsimp [cellAllowed]
    have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
    rw [hj_eq]

theorem cellAllowed_ne (φ : Formula) (u : Cell φ) : ∃ g : Fin 3, cellAllowed φ u g = true := by
  cases u with
  | var _ => exact ⟨0, by simp [cellAllowed]⟩
  | cls _ => exact ⟨0, rfl⟩
  | mid C a j => exact Aab_ne a (φ.clause C a).neg ⟨j.val + 1, by omega⟩

/-- Label index in `0 .. n + 4m - 1` of wire cell `P_j` on axis `g`. -/
def lblVal (φ : Formula) (C : Fin φ.m) (a : Fin 3) (j : Fin 6) (g : Fin 3) : ℕ :=
  match kind a (φ.clause C a).neg j g with
  | Kind.t => C.val
  | Kind.v => φ.m + (φ.clause C a).var.val
  | Kind.w => φ.m + φ.n + 3 * C.val + a.val

/-- Coordinate (label) of gadget cell `u` on axis `g`, in `Fin (k φ)`. -/
def cellLbl (φ : Formula) (u : Cell φ) (g : Fin 3) : Fin (k φ) :=
  match u with
  | Cell.cls C => ⟨C.val, by dsimp [k]; omega⟩
  | Cell.var p => ⟨φ.m + p.val, by dsimp [k]; omega⟩
  | Cell.mid C a j => ⟨lblVal φ C a ⟨j.val + 1, by omega⟩ g, by
      unfold lblVal; split <;> (dsimp [k]; omega)⟩

/-- Position of gadget cell `u` in `[k]^3`. -/
def cellPos (φ : Formula) (u : Cell φ) : Fin 3 → Fin (k φ) :=
  fun g => cellLbl φ u g

theorem cellLbl_wireCell (φ : Formula) (C : Fin φ.m) (a : Fin 3) (j : Fin 6) (g : Fin 3) :
    (cellLbl φ (wireCell φ C a j) g).val = lblVal φ C a j g := by
  unfold wireCell
  split_ifs with h0 h5
  · have hj : j = 0 := Fin.ext h0
    subst hj; unfold lblVal; rw [kind_zero]; rfl
  · have hj : j = 5 := Fin.ext h5
    subst hj; unfold lblVal; rw [kind_five]; rfl
  · dsimp [cellLbl]
    have : (⟨j.val - 1 + 1, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
    rw [this]

/-- Exact characterization of label equality in terms of `eqv`. -/
theorem lblVal_eq_iff (φ : Formula) (C C' : Fin φ.m) (a a' : Fin 3) (j j' : Fin 6) (g : Fin 3) :
    lblVal φ C a j g = lblVal φ C' a' j' g ↔
    eqv (kind a (φ.clause C a).neg j g) (kind a' (φ.clause C' a').neg j' g)
        (decide (C = C')) (decide ((φ.clause C a).var = (φ.clause C' a').var))
        (decide (a = a')) = true := by
  unfold lblVal
  cases h1 : kind a (φ.clause C a).neg j g <;>
  cases h2 : kind a' (φ.clause C' a').neg j' g <;>
  dsimp [eqv] <;>
  constructor <;> intro h
  · exact decide_eq_true (Fin.ext h)
  · have := of_decide_eq_true h; exact congrArg Fin.val this
  · omega
  · cases h
  · omega
  · cases h
  · omega
  · cases h
  · exact decide_eq_true (Fin.ext (by omega))
  · have := of_decide_eq_true h; have := congrArg Fin.val this; omega
  · omega
  · cases h
  · omega
  · cases h
  · omega
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> exact Fin.ext (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hC, ha⟩
    rw [hC, ha]

/-- Consistency hypothesis for `K1`/`K2`: same clause and port imply same variable and sign. -/
theorem hcons_clause (φ : Formula) (C C' : Fin φ.m) (a a' : Fin 3) :
    decide (C = C') = true → a = a' →
    decide ((φ.clause C a).var = (φ.clause C' a').var) = true ∧
    (φ.clause C a).neg = (φ.clause C' a').neg := by
  intro hC ha
  have hC' : C = C' := of_decide_eq_true hC
  subst hC'; subst ha
  exact ⟨decide_eq_true rfl, rfl⟩

/-- Labels along a wire edge agree off the edge axis. -/
theorem wire_edge_agree (φ : Formula) (C : Fin φ.m) (a : Fin 3) (j j' : Fin 6) (i : Fin 3)
    (h : edgeAx a (φ.clause C a).neg j j' = some i) (g : Fin 3) (hg : g ≠ i) :
    cellPos φ (wireCell φ C a j) g = cellPos φ (wireCell φ C a j') g := by
  apply Fin.ext
  dsimp [cellPos]
  rw [cellLbl_wireCell, cellLbl_wireCell]
  unfold lblVal
  rw [edge_agree a (φ.clause C a).neg j j' i h g hg]

/-! ### Helper lemmas for matching `var`/`cls` against `mid` using `K1`, `K2`, `K2_ss`, `K2_tt` -/

private theorem fin3_add_one_ne (i : Fin 3) : i + 1 ≠ i := by revert i; decide

private theorem var_eq_mid_eqv (φ : Formula) (p : Fin φ.n) (C' : Fin φ.m) (a' : Fin 3)
    (j' : Fin 4) (g : Fin 3)
    (h : cellLbl φ (Cell.var p) g = cellLbl φ (Cell.mid C' a' j') g) :
    eqv (kind 0 false 5 g) (kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g)
        false (decide (p = (φ.clause C' a').var)) (decide ((0 : Fin 3) = a')) = true := by
  have hv := congrArg Fin.val h
  dsimp [cellLbl] at hv
  unfold lblVal at hv
  rw [kind_five]
  cases hk : kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g <;>
  rw [hk] at hv <;> dsimp only at hv <;> dsimp [eqv]
  · omega
  · exact decide_eq_true (Fin.ext (by omega))
  · omega

private theorem cls_eq_mid_eqv (φ : Formula) (C C' : Fin φ.m) (a' : Fin 3)
    (j' : Fin 4) (g : Fin 3)
    (h : cellLbl φ (Cell.cls C) g = cellLbl φ (Cell.mid C' a' j') g) :
    eqv (kind 0 false 0 g) (kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g)
        (decide (C = C')) false (decide ((0 : Fin 3) = a')) = true := by
  have hv := congrArg Fin.val h
  dsimp [cellLbl] at hv
  unfold lblVal at hv
  rw [kind_zero]
  cases hk : kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g <;>
  rw [hk] at hv <;> dsimp only at hv <;> dsimp [eqv]
  · exact decide_eq_true (Fin.ext hv)
  · omega
  · omega

private theorem mid_eq_cls_eqv (φ : Formula) (C C' : Fin φ.m) (a : Fin 3)
    (j : Fin 4) (g : Fin 3)
    (h : cellLbl φ (Cell.mid C a j) g = cellLbl φ (Cell.cls C') g) :
    eqv (kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g) (kind 0 false 0 g)
        (decide (C = C')) false (decide (a = 0)) = true := by
  have hv := congrArg Fin.val h
  dsimp [cellLbl] at hv
  unfold lblVal at hv
  rw [kind_zero]
  cases hk : kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g <;>
  rw [hk] at hv <;> dsimp only at hv <;> dsimp [eqv]
  · exact decide_eq_true (Fin.ext hv)
  · omega
  · omega

private theorem mid_eq_var_eqv (φ : Formula) (C : Fin φ.m) (a : Fin 3)
    (j : Fin 4) (p' : Fin φ.n) (g : Fin 3)
    (h : cellLbl φ (Cell.mid C a j) g = cellLbl φ (Cell.var p') g) :
    eqv (kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g) (kind 0 false 5 g)
        false (decide ((φ.clause C a).var = p')) (decide (a = 0)) = true := by
  have hv := congrArg Fin.val h
  dsimp [cellLbl] at hv
  unfold lblVal at hv
  rw [kind_five]
  cases hk : kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g <;>
  rw [hk] at hv <;> dsimp only at hv <;> dsimp [eqv]
  · omega
  · exact decide_eq_true (Fin.ext (by omega))
  · omega

/-- No two distinct gadget cells share the same position in `[k]^3`. -/
theorem cellPos_inj (φ : Formula) {u u' : Cell φ} (h : cellPos φ u = cellPos φ u') : u = u' := by
  have hg : ∀ g, cellLbl φ u g = cellLbl φ u' g := fun g => congrFun h g
  cases u with
  | var p =>
    cases u' with
    | var p' =>
      have hv := congrArg Fin.val (hg 0); dsimp [cellLbl] at hv
      congr; exact Fin.ext (by omega)
    | cls C' =>
      have hv := congrArg Fin.val (hg 0); dsimp [cellLbl] at hv; omega
    | mid C' a' j' =>
      have hk := K1 0 a' false (φ.clause C' a').neg false (decide (p = (φ.clause C' a').var))
        5 ⟨j'.val + 1, by omega⟩ (by intro hc; cases hc)
        (fun g => var_eq_mid_eqv φ p C' a' j' g (hg g))
      rcases hk with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3, hc, _⟩ <;> simp at * <;> omega
  | cls C =>
    cases u' with
    | var p' =>
      have hv := congrArg Fin.val (hg 0); dsimp [cellLbl] at hv; omega
    | cls C' =>
      have hv := congrArg Fin.val (hg 0); dsimp [cellLbl] at hv
      congr; exact Fin.ext hv
    | mid C' a' j' =>
      have hk' := K1 a' a' (φ.clause C' a').neg (φ.clause C' a').neg
        (decide (C = C')) true 0 ⟨j'.val + 1, by omega⟩
        (fun _ _ => ⟨rfl, rfl⟩)
        (fun g => by
          have := cls_eq_mid_eqv φ C C' a' j' g (hg g)
          rw [kind_zero] at this ⊢
          cases hkg : kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> first | exact this | (dsimp [eqv] at this; cases this))
      rcases hk' with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨heq, h1, _, _, _⟩ <;> simp at * <;> omega
  | mid C a j =>
    cases u' with
    | var p' =>
      have hk := K1 a a (φ.clause C a).neg (φ.clause C a).neg
        false (decide ((φ.clause C a).var = p')) ⟨j.val + 1, by omega⟩ 5
        (by intro hc; cases hc)
        (fun g => by
          have := mid_eq_var_eqv φ C a j p' g (hg g)
          rw [kind_five] at this ⊢
          cases hkg : kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> first | exact this | (dsimp [eqv] at this; cases this))
      rcases hk with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h3, hc, _⟩ <;> simp at * <;> omega
    | cls C' =>
      have hk := K1 a a (φ.clause C a).neg (φ.clause C a).neg
        (decide (C = C')) true ⟨j.val + 1, by omega⟩ 0
        (fun _ _ => ⟨rfl, rfl⟩)
        (fun g => by
          have := mid_eq_cls_eqv φ C C' a j g (hg g)
          rw [kind_zero] at this ⊢
          cases hkg : kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> first | exact this | (dsimp [eqv] at this; cases this))
      rcases hk with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨heq, h1, _, _, _⟩ <;> simp at * <;> omega
    | mid C' a' j' =>
      have hk := K1 a a' (φ.clause C a).neg (φ.clause C' a').neg
        (decide (C = C')) (decide ((φ.clause C a).var = (φ.clause C' a').var))
        ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩
        (hcons_clause φ C C' a a')
        (fun g => (lblVal_eq_iff φ C C' a a' ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ g).mp
          (congrArg Fin.val (hg g)))
      rcases hk with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨heq, _, _, hC, ha⟩
      · simp at h1
      · simp at h1; exact (by omega : False).elim
      · have hC' : C = C' := of_decide_eq_true hC
        have hj' : j = j' := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        subst hC'; subst ha; subst hj'; rfl

/-- Lemma L (source → sink): a source and a sink agreeing off axis `i` form a wire edge on `i`. -/
private theorem wireCell_mid (φ : Formula) (C : Fin φ.m) (a : Fin 3) (j : Fin 4) :
    Cell.mid C a j = wireCell φ C a ⟨j.val + 1, by omega⟩ := by
  unfold wireCell
  have h0 : ¬((j.val + 1) = 0) := by omega
  have h5 : ¬((j.val + 1) = 5) := by omega
  rw [dif_neg h0, dif_neg h5]
  rfl

theorem lemmaL_src_snk (φ : Formula) {u u' : Cell φ} (i : Fin 3)
    (hu : isSink u = false) (hu' : isSink u' = true)
    (h : ∀ g, g ≠ i → cellPos φ u g = cellPos φ u' g) :
    ∃ (C : Fin φ.m) (a : Fin 3) (j j' : Fin 6),
      edgeAx a (φ.clause C a).neg j j' = some i ∧
      u = wireCell φ C a j ∧ u' = wireCell φ C a j' := by
  have hg : ∀ g, g ≠ i → cellLbl φ u g = cellLbl φ u' g := h
  cases u with
  | var _ => simp [isSink] at hu
  | cls C =>
    cases u' with
    | cls _ => simp [isSink] at hu'
    | var p' =>
      let g : Fin 3 := i + 1
      have hgi : g ≠ i := fin3_add_one_ne i
      have hv := congrArg Fin.val (hg g hgi); dsimp [cellLbl] at hv; omega
    | mid C' a' j' =>
      have hj' : (j'.val + 1) % 2 = 1 := by
        have := of_decide_eq_true hu'; omega
      have hk := K2 a' a' (φ.clause C' a').neg (φ.clause C' a').neg
        (decide (C = C')) true 0 ⟨j'.val + 1, by omega⟩ i
        (fun _ _ => ⟨rfl, rfl⟩) rfl hj'
        (fun g hgi => by
          have := cls_eq_mid_eqv φ C C' a' j' g (hg g hgi)
          rw [kind_zero] at this ⊢
          cases hkg : kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> exact this)
      rcases hk with ⟨hC, _, he⟩ | ⟨_, hC, he⟩ | ⟨h5, _, _⟩
      · have hC' : C = C' := of_decide_eq_true hC
        subst hC'
        exact ⟨C, a', 0, ⟨j'.val + 1, by omega⟩, he, by simp [wireCell], wireCell_mid φ C a' j'⟩
      · have hC' : C = C' := of_decide_eq_true hC
        subst hC'
        exact ⟨C, a', 0, ⟨j'.val + 1, by omega⟩, he, by simp [wireCell], wireCell_mid φ C a' j'⟩
      · simp at h5; omega
  | mid C a j =>
    have hj : (j.val + 1) % 2 = 0 := by
      have := of_decide_eq_false hu; omega
    cases u' with
    | cls _ => simp [isSink] at hu'
    | var p' =>
      have hk := K2 a a (φ.clause C a).neg (φ.clause C a).neg
        false (decide ((φ.clause C a).var = p')) ⟨j.val + 1, by omega⟩ 5 i
        (by intro hc; cases hc) hj rfl
        (fun g hgi => by
          have := mid_eq_var_eqv φ C a j p' g (hg g hgi)
          rw [kind_five] at this ⊢
          cases hkg : kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> exact this)
      rcases hk with ⟨hc, _, _⟩ | ⟨h0, hc, _⟩ | ⟨_, hp, he⟩
      · cases hc
      · cases hc
      · have hp' : (φ.clause C a).var = p' := of_decide_eq_true hp
        subst hp'
        exact ⟨C, a, ⟨j.val + 1, by omega⟩, 5, he, wireCell_mid φ C a j, by simp [wireCell]⟩
    | mid C' a' j' =>
      have hj' : (j'.val + 1) % 2 = 1 := by
        have := of_decide_eq_true hu'; omega
      have hk := K2 a a' (φ.clause C a).neg (φ.clause C' a').neg
        (decide (C = C')) (decide ((φ.clause C a).var = (φ.clause C' a').var))
        ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ i
        (hcons_clause φ C C' a a') hj hj'
        (fun g hgi =>
          (lblVal_eq_iff φ C C' a a' ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ g).mp
            (congrArg Fin.val (hg g hgi)))
      rcases hk with ⟨hC, ha, he⟩ | ⟨h0, _, _⟩ | ⟨h5, _, _⟩
      · have hC' : C = C' := of_decide_eq_true hC
        subst hC'; subst ha
        exact ⟨C, a, ⟨j.val + 1, by omega⟩, ⟨j'.val + 1, by omega⟩, he,
          wireCell_mid φ C a j, wireCell_mid φ C a j'⟩
      · simp at h0
      · simp at h5; omega

/-- Lemma L (source → source): two distinct sources agreeing off axis `i` are two `P_4` cells
entering the same variable with the same literal sign on axis `i = fv neg`. -/
theorem lemmaL_src_src (φ : Formula) {u u' : Cell φ} (i : Fin 3)
    (hu : isSink u = false) (hu' : isSink u' = false) (hne : u ≠ u')
    (h : ∀ g, g ≠ i → cellPos φ u g = cellPos φ u' g) :
    ∃ (C C' : Fin φ.m) (a a' : Fin 3),
      u = Cell.mid C a 3 ∧ u' = Cell.mid C' a' 3 ∧
      (φ.clause C a).var = (φ.clause C' a').var ∧
      (φ.clause C a).neg = (φ.clause C' a').neg ∧
      i = fv (φ.clause C a).neg := by
  have hg : ∀ g, g ≠ i → cellLbl φ u g = cellLbl φ u' g := h
  cases u with
  | var _ => simp [isSink] at hu
  | cls C =>
    cases u' with
    | var _ => simp [isSink] at hu'
    | cls C' =>
      let g : Fin 3 := i + 1
      have hgi : g ≠ i := fin3_add_one_ne i
      have hv := congrArg Fin.val (hg g hgi); dsimp [cellLbl] at hv
      exact (hne (by congr; exact Fin.ext hv)).elim
    | mid C' a' j' =>
      have hj' : (j'.val + 1) % 2 = 0 := by
        have := of_decide_eq_false hu'; omega
      have hk := K2_ss a' a' (φ.clause C' a').neg (φ.clause C' a').neg
        (decide (C = C')) true 0 ⟨j'.val + 1, by omega⟩ i
        (fun _ _ => ⟨rfl, rfl⟩) rfl hj'
        (fun g hgi => by
          have := cls_eq_mid_eqv φ C C' a' j' g (hg g hgi)
          rw [kind_zero] at this ⊢
          cases hkg : kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> exact this)
      rcases hk with ⟨_, h2, _⟩ | ⟨heq, _, _⟩ | ⟨h1, _, _, _, _⟩ <;> simp at * <;> omega
  | mid C a j =>
    have hj : (j.val + 1) % 2 = 0 := by
      have := of_decide_eq_false hu; omega
    cases u' with
    | var _ => simp [isSink] at hu'
    | cls C' =>
      have hk := K2_ss a a (φ.clause C a).neg (φ.clause C a).neg
        (decide (C = C')) true ⟨j.val + 1, by omega⟩ 0 i
        (fun _ _ => ⟨rfl, rfl⟩) hj rfl
        (fun g hgi => by
          have := mid_eq_cls_eqv φ C C' a j g (hg g hgi)
          rw [kind_zero] at this ⊢
          cases hkg : kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> exact this)
      rcases hk with ⟨h1, _, _⟩ | ⟨heq, _, _⟩ | ⟨_, h2, _, _, _⟩ <;> simp at * <;> omega
    | mid C' a' j' =>
      have hj' : (j'.val + 1) % 2 = 0 := by
        have := of_decide_eq_false hu'; omega
      have hk := K2_ss a a' (φ.clause C a).neg (φ.clause C' a').neg
        (decide (C = C')) (decide ((φ.clause C a).var = (φ.clause C' a').var))
        ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ i
        (hcons_clause φ C C' a a') hj hj'
        (fun g hgi =>
          (lblVal_eq_iff φ C C' a a' ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ g).mp
            (congrArg Fin.val (hg g hgi)))
      rcases hk with ⟨h1, _, _⟩ | ⟨heq, hC, ha⟩ | ⟨h4, h4', hp, hn, hi⟩
      · simp at h1
      · have hC' : C = C' := of_decide_eq_true hC
        have hj_eq : j = j' := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        subst hC'; subst ha; subst hj_eq; exact (hne rfl).elim
      · have hj3 : j = 3 := Fin.ext (by simp at h4; omega)
        have hj3' : j' = 3 := Fin.ext (by simp at h4'; omega)
        subst hj3; subst hj3'
        exact ⟨C, C', a, a', rfl, rfl, of_decide_eq_true hp, hn, hi⟩

/-- Lemma L (sink → sink): no two distinct sinks agree off any axis `i`. -/
theorem lemmaL_snk_snk (φ : Formula) {u u' : Cell φ} (i : Fin 3)
    (hu : isSink u = true) (hu' : isSink u' = true)
    (h : ∀ g, g ≠ i → cellPos φ u g = cellPos φ u' g) : u = u' := by
  have hg : ∀ g, g ≠ i → cellLbl φ u g = cellLbl φ u' g := h
  cases u with
  | cls _ => simp [isSink] at hu
  | var p =>
    cases u' with
    | cls _ => simp [isSink] at hu'
    | var p' =>
      let g : Fin 3 := i + 1
      have hgi : g ≠ i := fin3_add_one_ne i
      have hv := congrArg Fin.val (hg g hgi); dsimp [cellLbl] at hv
      congr; exact Fin.ext (by omega)
    | mid C' a' j' =>
      have hj' : (j'.val + 1) % 2 = 1 := by
        have := of_decide_eq_true hu'; omega
      have hk := K2_tt a' a' (φ.clause C' a').neg (φ.clause C' a').neg
        false (decide (p = (φ.clause C' a').var)) 5 ⟨j'.val + 1, by omega⟩ i
        (by intro hc; cases hc) rfl hj'
        (fun g hgi => by
          have := var_eq_mid_eqv φ p C' a' j' g (hg g hgi)
          rw [kind_five] at this ⊢
          cases hkg : kind a' (φ.clause C' a').neg ⟨j'.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> exact this)
      rcases hk with ⟨_, h2, _⟩ | ⟨heq, hc, _⟩ <;> simp at * <;> omega
  | mid C a j =>
    have hj : (j.val + 1) % 2 = 1 := by
      have := of_decide_eq_true hu; omega
    cases u' with
    | cls _ => simp [isSink] at hu'
    | var p' =>
      have hk := K2_tt a a (φ.clause C a).neg (φ.clause C a).neg
        false (decide ((φ.clause C a).var = p')) ⟨j.val + 1, by omega⟩ 5 i
        (by intro hc; cases hc) hj rfl
        (fun g hgi => by
          have := mid_eq_var_eqv φ C a j p' g (hg g hgi)
          rw [kind_five] at this ⊢
          cases hkg : kind a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ g <;>
          rw [hkg] at this <;> exact this)
      rcases hk with ⟨h1, _, _⟩ | ⟨heq, hc, _⟩ <;> simp at * <;> omega
    | mid C' a' j' =>
      have hj' : (j'.val + 1) % 2 = 1 := by
        have := of_decide_eq_true hu'; omega
      have hk := K2_tt a a' (φ.clause C a).neg (φ.clause C' a').neg
        (decide (C = C')) (decide ((φ.clause C a).var = (φ.clause C' a').var))
        ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ i
        (hcons_clause φ C C' a a') hj hj'
        (fun g hgi =>
          (lblVal_eq_iff φ C C' a a' ⟨j.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ g).mp
            (congrArg Fin.val (hg g hgi)))
      rcases hk with ⟨h1, _, _⟩ | ⟨heq, hC, ha⟩
      · simp at h1; omega
      · have hC' : C = C' := of_decide_eq_true hC
        have hj_eq : j = j' := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        subst hC'; subst ha; subst hj_eq; rfl

/-! ## Part 3: Values and the reduction instance -/

open Classical in
/-- Lookup the unique gadget cell at signal `s`, or `none` if `s` is background. -/
noncomputable def gadgetAt (φ : Formula) (s : Fin 3 → Fin (k φ)) : Option (Cell φ) :=
  if h : ∃ u : Cell φ, cellPos φ u = s then some h.choose else none

theorem gadgetAt_cellPos (φ : Formula) (u : Cell φ) :
    gadgetAt φ (cellPos φ u) = some u := by
  unfold gadgetAt
  have h : ∃ u' : Cell φ, cellPos φ u' = cellPos φ u := ⟨u, rfl⟩
  rw [dif_pos h]
  congr
  exact cellPos_inj φ h.choose_spec

theorem gadgetAt_eq_some_iff (φ : Formula) (s : Fin 3 → Fin (k φ)) (u : Cell φ) :
    gadgetAt φ s = some u ↔ cellPos φ u = s := by
  constructor
  · intro h
    unfold gadgetAt at h
    by_cases hx : ∃ u' : Cell φ, cellPos φ u' = s
    · rw [dif_pos hx] at h
      cases h
      exact hx.choose_spec
    · rw [dif_neg hx] at h
      cases h
  · intro h; subst h; exact gadgetAt_cellPos φ u

/-- Magnitude `M(s)` from Section 1.3. -/
noncomputable def Mval (φ : Formula) (s : Fin 3 → Fin (k φ)) : ℕ :=
  match gadgetAt φ s with
  | some u => if isSink u then 2 * D φ + cellIdx u else D φ + cellIdx u
  | none => 3 * D φ + 1 + (s 0).val

/-- Allowed set `A(s)` from Section 1.2 (`{0}` on background). -/
noncomputable def allowed (φ : Formula) (s : Fin 3 → Fin (k φ)) (i : Fin 3) : Bool :=
  match gadgetAt φ s with
  | some u => cellAllowed φ u i
  | none => decide (i = 0)

theorem allowed_ne (φ : Formula) (s : Fin 3 → Fin (k φ)) :
    ∃ i : Fin 3, allowed φ s i = true := by
  unfold allowed
  cases h : gadgetAt φ s with
  | some u => exact cellAllowed_ne φ u
  | none => exact ⟨0, rfl⟩

/-- The `n = 3` instance produced by the reduction for parameter `c ≥ 4`. -/
noncomputable def mkInstance (φ : Formula) (c : ℕ) (hc : 4 ≤ c) : Instance (k φ) where
  v i s := if allowed φ s i then c * Mval φ s else Mval φ s
  pos i s := by
    have hD : 0 < D φ := by dsimp [D]; omega
    have hM : 0 < Mval φ s := by
      unfold Mval
      cases gadgetAt φ s with
      | some u => dsimp only; split_ifs <;> omega
      | none => dsimp only; omega
    split_ifs <;> nlinarith

theorem Mval_bounds_bg (φ : Formula) (s : Fin 3 → Fin (k φ)) (h : gadgetAt φ s = none) :
    3 * D φ + 1 ≤ Mval φ s ∧ Mval φ s < 4 * D φ := by
  unfold Mval; rw [h]; dsimp only
  have hs : (s 0).val < k φ := (s 0).isLt
  have hkD : k φ < D φ := k_lt_D φ
  omega

theorem Mval_bounds_src (φ : Formula) (s : Fin 3 → Fin (k φ)) (u : Cell φ)
    (h : gadgetAt φ s = some u) (hs : isSink u = false) :
    D φ ≤ Mval φ s ∧ Mval φ s < 2 * D φ := by
  unfold Mval; rw [h]; dsimp; rw [if_neg (by simp [hs])]
  have := cellIdx_lt u; dsimp [D] at *; omega

theorem Mval_bounds_snk (φ : Formula) (s : Fin 3 → Fin (k φ)) (u : Cell φ)
    (h : gadgetAt φ s = some u) (hs : isSink u = true) :
    2 * D φ ≤ Mval φ s ∧ Mval φ s < 3 * D φ := by
  unfold Mval; rw [h]; dsimp; rw [if_pos hs]
  have := cellIdx_lt u; dsimp [D] at *; omega

theorem Mval_bounds_gadget (φ : Formula) (s : Fin 3 → Fin (k φ)) (u : Cell φ)
    (h : gadgetAt φ s = some u) :
    D φ ≤ Mval φ s ∧ Mval φ s < 3 * D φ := by
  cases hs : isSink u
  · have := Mval_bounds_src φ s u h hs; omega
  · have := Mval_bounds_snk φ s u h hs; omega

/-- Upper bound on all entries of `mkInstance φ c hc`: at most `c * (3D + k)`. -/
theorem mkInstance_le (φ : Formula) (c : ℕ) (hc : 4 ≤ c) (i : Fin 3) (s : Fin 3 → Fin (k φ)) :
    (mkInstance φ c hc).v i s ≤ c * (3 * D φ + k φ) := by
  dsimp [mkInstance]
  have hM : Mval φ s ≤ 3 * D φ + k φ := by
    unfold Mval
    cases gadgetAt φ s with
    | some u =>
      have hidx := cellIdx_lt u
      have hD : D φ = N φ + 2 := rfl
      dsimp only
      split_ifs <;> omega
    | none =>
      have := (s 0).isLt; dsimp only; omega
  split_ifs
  · exact Nat.mul_le_mul_left c hM
  · nlinarith

/-- Non-capable value is strictly less than every capable value. -/
theorem noncap_lt_cap (φ : Formula) (c : ℕ) (hc : 4 ≤ c)
    (i : Fin 3) (s s' : Fin 3 → Fin (k φ))
    (hs : allowed φ s i = false) (hs' : allowed φ s' i = true) :
    (mkInstance φ c hc).v i s < (mkInstance φ c hc).v i s' := by
  dsimp [mkInstance]
  rw [if_neg (by simp [hs]), if_pos hs']
  have h1 : Mval φ s < 4 * D φ := by
    cases hg : gadgetAt φ s with
    | some u => have := Mval_bounds_gadget φ s u hg; omega
    | none => exact (Mval_bounds_bg φ s hg).2
  have h2 : D φ ≤ Mval φ s' := by
    cases hg : gadgetAt φ s' with
    | some u => exact (Mval_bounds_gadget φ s' u hg).1
    | none => have := Mval_bounds_bg φ s' hg; omega
  nlinarith

/-- Every capable gadget cell has strictly smaller value than every capable background cell. -/
theorem gadget_lt_bg (φ : Formula) (c : ℕ) (hc : 4 ≤ c)
    (i : Fin 3) (s s' : Fin 3 → Fin (k φ)) (u : Cell φ)
    (h1 : gadgetAt φ s = some u) (h2 : gadgetAt φ s' = none)
    (hs : allowed φ s i = true) (hs' : allowed φ s' i = true) :
    (mkInstance φ c hc).v i s < (mkInstance φ c hc).v i s' := by
  dsimp [mkInstance]
  rw [if_pos hs, if_pos hs']
  have hm1 := (Mval_bounds_gadget φ s u h1).2
  have hm2 := (Mval_bounds_bg φ s' h2).1
  nlinarith

/-- Every wire edge is a strict `σ_i` pair. -/
theorem wire_edge_lt (φ : Formula) (c : ℕ) (hc : 4 ≤ c)
    (C : Fin φ.m) (a : Fin 3) (j j' : Fin 6) (i : Fin 3)
    (he : edgeAx a (φ.clause C a).neg j j' = some i) :
    (mkInstance φ c hc).v i (cellPos φ (wireCell φ C a j)) <
    (mkInstance φ c hc).v i (cellPos φ (wireCell φ C a j')) := by
  have hcap := edge_cap a (φ.clause C a).neg j j' i he
  have ha1 : allowed φ (cellPos φ (wireCell φ C a j)) i = true := by
    unfold allowed; rw [gadgetAt_cellPos]; dsimp only; rw [cellAllowed_wireCell]; exact hcap.1
  have ha2 : allowed φ (cellPos φ (wireCell φ C a j')) i = true := by
    unfold allowed; rw [gadgetAt_cellPos]; dsimp only; rw [cellAllowed_wireCell]; exact hcap.2.1
  have hs1 : isSink (wireCell φ C a j) = false := by
    rw [isSink_wireCell]; exact decide_eq_false (by omega)
  have hs2 : isSink (wireCell φ C a j') = true := by
    rw [isSink_wireCell]; exact decide_eq_true hcap.2.2.2
  have hm1 := (Mval_bounds_src φ _ _ (gadgetAt_cellPos φ _) hs1).2
  have hm2 := (Mval_bounds_snk φ _ _ (gadgetAt_cellPos φ _) hs2).1
  dsimp [mkInstance]
  rw [if_pos ha1, if_pos ha2]
  nlinarith

/-! ## Part 4: Soundness (`ratio < c → φ SAT`) -/

theorem soundness (φ : Formula) (c : ℕ) (hc : 4 ≤ c)
    (w : Rule (k φ)) (ht : IsTruthful (mkInstance φ c hc) w)
    (hr : ruleRatio (mkInstance φ c hc) w < (c : ℚ≥0)) : φ.SAT := by
  have hform : IsAllowedScaled (mkInstance φ c hc) c (allowed φ) (Mval φ) :=
    fun _ _ => rfl
  have hallow : ∀ s : Fin 3 → Fin (k φ), allowed φ s (w s) = true :=
    ratio_lt_imp_allowed hform (allowed_ne φ) hr
  have hcell_allow : ∀ u : Cell φ, cellAllowed φ u (w (cellPos φ u)) = true := by
    intro u
    have := hallow (cellPos φ u)
    unfold allowed at this
    rwa [gadgetAt_cellPos] at this
  have hstep : ∀ (C : Fin φ.m) (a : Fin 3) (j j' : Fin 6) (i : Fin 3),
      edgeAx a (φ.clause C a).neg j j' = some i →
      w (cellPos φ (wireCell φ C a j)) = i →
      w (cellPos φ (wireCell φ C a j')) = i := by
    intro C a j j' i he hw
    exact ht i _ _ (wire_edge_agree φ C a j j' i he) (wire_edge_lt φ c hc C a j j' i he) hw
  have hnot_eq : ∀ (C : Fin φ.m) (a : Fin 3) (j j' : Fin 6) (i : Fin 3),
      edgeAx a (φ.clause C a).neg j j' = some i →
      w (cellPos φ (wireCell φ C a j')) ≠ i →
      w (cellPos φ (wireCell φ C a j)) ≠ i := by
    intro C a j j' i he hne hw
    exact hne (hstep C a j j' i he hw)
  -- Define truth assignment: α(p) = true iff w(V_p) = 0
  let α : Fin φ.n → Bool := fun p => decide (w (cellPos φ (Cell.var p)) = 0)
  refine ⟨α, ?_⟩
  intro C
  let a : Fin 3 := w (cellPos φ (Cell.cls C))
  let neg : Bool := (φ.clause C a).neg
  refine ⟨a, ?_⟩
  have h_p0 : w (cellPos φ (wireCell φ C a 0)) = e a neg 0 := by
    have : wireCell φ C a 0 = Cell.cls C := by simp [wireCell]
    rw [this, e_first]
  have h_p1 : w (cellPos φ (wireCell φ C a 1)) = e a neg 0 :=
    hstep C a 0 1 (e a neg 0) (by dsimp [edgeAx]) h_p0
  have h_p1_ne : w (cellPos φ (wireCell φ C a 1)) ≠ e a neg 1 := by
    rw [h_p1]; exact e_ne a neg 0
  have h_p2_ne : w (cellPos φ (wireCell φ C a 2)) ≠ e a neg 1 :=
    hnot_eq C a 2 1 (e a neg 1) (by dsimp [edgeAx]) h_p1_ne
  have h_p2 : w (cellPos φ (wireCell φ C a 2)) = e a neg 2 := by
    have ha := hcell_allow (wireCell φ C a 2)
    rw [cellAllowed_wireCell] at ha
    rcases Aab_two a neg _ ha with h1 | h2
    · exact (h_p2_ne h1).elim
    · exact h2
  have h_p3 : w (cellPos φ (wireCell φ C a 3)) = e a neg 2 :=
    hstep C a 2 3 (e a neg 2) (by dsimp [edgeAx]) h_p2
  have h_p3_ne : w (cellPos φ (wireCell φ C a 3)) ≠ e a neg 3 := by
    rw [h_p3]; exact e_ne a neg 2
  have h_p4_ne : w (cellPos φ (wireCell φ C a 4)) ≠ e a neg 3 :=
    hnot_eq C a 4 3 (e a neg 3) (by dsimp [edgeAx]) h_p3_ne
  have h_p4 : w (cellPos φ (wireCell φ C a 4)) = e a neg 4 := by
    have ha := hcell_allow (wireCell φ C a 4)
    rw [cellAllowed_wireCell] at ha
    rcases Aab_four a neg _ ha with h1 | h2
    · exact (h_p4_ne h1).elim
    · exact h2
  have h_p5 : w (cellPos φ (wireCell φ C a 5)) = e a neg 4 :=
    hstep C a 4 5 (e a neg 4) (by dsimp [edgeAx]) h_p4
  have h_var : w (cellPos φ (Cell.var (φ.clause C a).var)) = fv neg := by
    have hw5 : wireCell φ C a 5 = Cell.var (φ.clause C a).var := by simp [wireCell]
    rw [hw5, e_last] at h_p5
    exact h_p5
  dsimp [Lit.eval, α]
  cases hn : (φ.clause C a).neg
  · have : fv neg = 0 := by dsimp [neg]; rw [hn]; rfl
    rw [this] at h_var
    simp [h_var]
  · have : fv neg = 1 := by dsimp [neg]; rw [hn]; rfl
    rw [this] at h_var
    simp [h_var]

/-! ## Part 5: Completeness (`φ SAT → ratio 1`) -/

open Classical in
/-- Intended winner on gadget cell `u` given satisfying assignment `α` and chosen ports `ch`. -/
noncomputable def satCellRule (φ : Formula) (α : Fin φ.n → Bool)
    (ch : Fin φ.m → Fin 3) (u : Cell φ) : Fin 3 :=
  match u with
  | Cell.var p => if α p then 0 else 1
  | Cell.cls C => ch C
  | Cell.mid C a j =>
    wab a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ (ch C) (α (φ.clause C a).var)

theorem satCellRule_wireCell (φ : Formula) (α : Fin φ.n → Bool)
    (ch : Fin φ.m → Fin 3) (C : Fin φ.m) (a : Fin 3) (j : Fin 6) :
    satCellRule φ α ch (wireCell φ C a j) =
    wab a (φ.clause C a).neg j (ch C) (α (φ.clause C a).var) := by
  unfold wireCell
  split_ifs with h0 h5
  · have hj : j = 0 := Fin.ext h0; subst hj; rfl
  · have hj : j = 5 := Fin.ext h5; subst hj; rfl
  · dsimp [satCellRule]
    have hj_eq : (⟨j.val - 1 + 1, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
    rw [hj_eq]

theorem satCellRule_allowed (φ : Formula) (α : Fin φ.n → Bool)
    (ch : Fin φ.m → Fin 3) (u : Cell φ) :
    cellAllowed φ u (satCellRule φ α ch u) = true := by
  cases u with
  | var p => dsimp [cellAllowed, satCellRule]; split_ifs <;> decide
  | cls C => rfl
  | mid C a j => exact wab_cap a (φ.clause C a).neg ⟨j.val + 1, by omega⟩ (ch C) _

open Classical in
/-- Intended rule on all of `[k]^3`: `satCellRule` on gadget cells, `0` on background. -/
noncomputable def satRule (φ : Formula) (α : Fin φ.n → Bool)
    (ch : Fin φ.m → Fin 3) (s : Fin 3 → Fin (k φ)) : Fin 3 :=
  match gadgetAt φ s with
  | some u => satCellRule φ α ch u
  | none => 0

theorem satRule_allowed (φ : Formula) (α : Fin φ.n → Bool)
    (ch : Fin φ.m → Fin 3) (s : Fin 3 → Fin (k φ)) :
    allowed φ s (satRule φ α ch s) = true := by
  unfold allowed satRule
  cases gadgetAt φ s with
  | some u => exact satCellRule_allowed φ α ch u
  | none => rfl

theorem completeness (φ : Formula) (c : ℕ) (hc : 4 ≤ c) (hsat : φ.SAT) :
    ∃ w : Rule (k φ), IsTruthful (mkInstance φ c hc) w ∧
      ruleRatio (mkInstance φ c hc) w = 1 := by
  obtain ⟨α, hα⟩ := hsat
  choose ch hch using hα
  let w := satRule φ α ch
  refine ⟨w, ?_, ?_⟩
  · -- Truthfulness
    intro i s s' hline hlt hw
    have hallow_s : allowed φ s i = true := by
      have := satRule_allowed φ α ch s
      change satRule φ α ch s = i at hw
      rwa [hw] at this
    have hallow_s' : allowed φ s' i = true := by
      cases hg : allowed φ s' i
      · exact absurd (noncap_lt_cap φ c hc i s' s hg hallow_s) (not_lt_of_gt hlt)
      · rfl
    cases hg' : gadgetAt φ s' with
    | none =>
      -- s' is capable background, so i = 0 and w s' = 0
      unfold allowed at hallow_s'
      rw [hg'] at hallow_s'
      have hi0 : i = 0 := of_decide_eq_true hallow_s'
      dsimp [w, satRule]
      rw [hg', hi0]
    | some u' =>
      cases hg : gadgetAt φ s with
      | none =>
        -- background cannot be strictly below gadget cell
        exact absurd (gadget_lt_bg φ c hc i s' s u' hg' hg hallow_s' hallow_s)
          (not_lt_of_gt hlt)
      | some u =>
        have hpos_u : cellPos φ u = s := (gadgetAt_eq_some_iff φ s u).mp hg
        have hpos_u' : cellPos φ u' = s' := (gadgetAt_eq_some_iff φ s' u').mp hg'
        have hne : u ≠ u' := by
          intro heq; subst heq; rw [← hpos_u, ← hpos_u'] at hlt; exact lt_irrefl _ hlt
        have hcol : ∀ g, g ≠ i → cellPos φ u g = cellPos φ u' g := by
          intro g hgi; rw [hpos_u, hpos_u']; exact hline g hgi
        have hw_u : satCellRule φ α ch u = i := by
          dsimp [w, satRule] at hw; rw [hg] at hw; exact hw
        change satRule φ α ch s' = i
        dsimp [satRule]; rw [hg']; dsimp only
        cases hs1 : isSink u <;> cases hs2 : isSink u'
        · -- source → source: both are P_4 cells into the same variable with same literal sign
          obtain ⟨C, C', a, a', hu_eq, hu'_eq, hvar, hneg, hi_eq⟩ :=
            lemmaL_src_src φ i hs1 hs2 hne hcol
          subst hu_eq; subst hu'_eq
          dsimp [satCellRule] at hw_u ⊢
          have hlit : decide (α (φ.clause C a).var = !(φ.clause C a).neg) = true := by
            rw [hi_eq] at hw_u
            exact (wab_four_eq_fv a (φ.clause C a).neg (ch C) _).mp hw_u
          rw [hi_eq, hneg]
          refine (wab_four_eq_fv a' (φ.clause C' a').neg (ch C') _).mpr ?_
          rw [← hvar, ← hneg]
          exact hlit
        · -- source → sink: wire edge
          obtain ⟨C, a, j, j', he, hu_eq, hu'_eq⟩ := lemmaL_src_snk φ i hs1 hs2 hcol
          subst hu_eq; subst hu'_eq
          rw [satCellRule_wireCell] at hw_u ⊢
          refine edge_w a (φ.clause C a).neg j j' i (ch C) (α (φ.clause C a).var) he ?_ hw_u
          intro hcha
          rw [eval_eq_decide]
          have := hch C
          rwa [hcha] at this
        · -- sink → source: impossible since M(source) < M(sink)
          have hm1 := (Mval_bounds_snk φ s u hg hs1).1
          have hm2 := (Mval_bounds_src φ s' u' hg' hs2).2
          dsimp [mkInstance] at hlt
          rw [if_pos hallow_s, if_pos hallow_s'] at hlt
          nlinarith
        · -- sink → sink: impossible since u ≠ u'
          exact (hne (lemmaL_snk_snk φ i hs1 hs2 hcol)).elim
  · -- Ratio = 1
    exact allowed_imp_ratio_eq_one (by omega) (k_pos φ) (fun _ _ => rfl) (satRule_allowed φ α ch)

/-! ## Part 6: Main Theorem -/

/-- For every 3-CNF formula `φ` and every integer `c ≥ 4`, the constructed `n = 3`
    instance `mkInstance φ c hc` satisfies:
    - If `φ` is satisfiable, the optimal deterministic truthful ratio `R*_D` equals `1`.
    - If `φ` is unsatisfiable, the optimal deterministic truthful ratio `R*_D` equals `c`.
    Taking `c > β` yields NP-hardness of `(1, β)`-Det for `n = 3` for all `β > 1`. -/
theorem main_gap_theorem (φ : Formula) (c : ℕ) (hc : 4 ≤ c) :
    (φ.SAT → IsLeast (truthfulRatios (mkInstance φ c hc)) 1) ∧
    (¬ φ.SAT → IsLeast (truthfulRatios (mkInstance φ c hc)) (c : ℚ≥0)) := by
  constructor
  · intro hsat
    constructor
    · exact completeness φ c hc hsat
    · rintro _ ⟨w, _, rfl⟩
      exact one_le_ruleRatio (k_pos φ) (mkInstance φ c hc) w
  · intro hunsat
    -- Since φ is unsatisfiable, there must be at least one clause (m ≥ 1).
    have hm : 0 < φ.m := by
      by_contra hm0
      have hm_eq : φ.m = 0 := by omega
      exact hunsat ⟨fun _ => false, fun C => (Nat.not_lt_zero C.val (hm_eq ▸ C.isLt)).elim⟩
    constructor
    · -- The constant rule w ≡ 0 is truthful and achieves ratio exactly c.
      refine ⟨fun _ => 0, const_zero_truthful _, ?_⟩
      apply le_antisymm
      · unfold ruleRatio
        refine Finset.sup_le (fun s _ => Finset.sup_le (fun j _ => ?_))
        have hpos : (0 : ℚ≥0) < ((mkInstance φ c hc).v 0 s : ℚ≥0) := by
          exact_mod_cast (mkInstance φ c hc).pos 0 s
        rw [div_le_iff₀ hpos]
        have hle : (mkInstance φ c hc).v j s ≤ c * (mkInstance φ c hc).v 0 s := by
          dsimp [mkInstance]
          split_ifs
          · exact Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left _ (by omega))
          · exact le_refl _
          · exact le_trans (Nat.le_mul_of_pos_left _ (by omega))
              (Nat.le_mul_of_pos_left _ (by omega))
          · exact Nat.le_mul_of_pos_left _ (by omega)
        rw [← Nat.cast_mul]; exact_mod_cast hle
      · -- Cell P_2 on clause 0, port 0 has allowed agents {1, 2}, so 0 is disallowed.
        let C0 : Fin φ.m := ⟨0, hm⟩
        let u0 : Cell φ := Cell.mid C0 0 1
        let s0 : Fin 3 → Fin (k φ) := cellPos φ u0
        have ha0 : allowed φ s0 0 = false := by
          unfold allowed; rw [gadgetAt_cellPos]; dsimp only [u0, cellAllowed, Aab]
          have he0 : e 0 (φ.clause C0 0).neg 1 = 1 := by
            cases (φ.clause C0 0).neg <;> rfl
          have he1 : e 0 (φ.clause C0 0).neg 2 = 2 := by
            cases (φ.clause C0 0).neg <;> rfl
          simp [he0, he1]
        have ha1 : allowed φ s0 1 = true := by
          unfold allowed; rw [gadgetAt_cellPos]; dsimp only [u0, cellAllowed, Aab]
          have he0 : e 0 (φ.clause C0 0).neg 1 = 1 := by
            cases (φ.clause C0 0).neg <;> rfl
          simp [he0]
        have hMpos : (0 : ℚ≥0) < (Mval φ s0 : ℚ≥0) := by
          have := (Mval_bounds_gadget φ s0 u0 (gadgetAt_cellPos φ u0)).1
          have hD : 0 < D φ := by dsimp [D]; omega
          exact_mod_cast (by omega : 0 < Mval φ s0)
        have hc_eq : (c : ℚ≥0) =
            ((mkInstance φ c hc).v 1 s0 : ℚ≥0) / ((mkInstance φ c hc).v 0 s0 : ℚ≥0) := by
          dsimp [mkInstance]
          rw [if_pos ha1, if_neg (by simp [ha0])]
          push_cast
          exact (mul_div_cancel_right₀ (c : ℚ≥0) (ne_of_gt hMpos)).symm
        rw [hc_eq]
        refine le_trans (Finset.le_sup (f := fun j' =>
          ((mkInstance φ c hc).v j' s0 : ℚ≥0) / ((mkInstance φ c hc).v 0 s0 : ℚ≥0))
          (Finset.mem_univ 1)) ?_
        exact Finset.le_sup (f := fun s' => Finset.univ.sup (fun j' =>
          ((mkInstance φ c hc).v j' s' : ℚ≥0) / ((mkInstance φ c hc).v 0 s' : ℚ≥0)))
          (Finset.mem_univ s0)
    · rintro _ ⟨w, ht, rfl⟩
      by_contra hlt
      push_neg at hlt
      exact hunsat (soundness φ c hc w ht hlt)

#print axioms main_gap_theorem
#print axioms ratio_lt_imp_allowed
#print axioms allowed_imp_ratio_eq_one
#print axioms isTruthful_iff_coordMonotone
#print axioms soundness
#print axioms completeness
#print axioms lemmaL_src_snk
#print axioms lemmaL_src_src
#print axioms lemmaL_snk_snk
#print axioms cellPos_inj
#print axioms mkInstance_le

end LMX3
