import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Cheap talk can multiply a seller's expected profit by any factor

J. Tucker-Foltz and R. Zeckhauser, "Cheap Talk in Bilateral Trade" (arXiv 2606.01250v1, 31 May 2026),
Section 7.2: "However, for the seller, we do not even know whether cheap talk can improve the expected
profit by a factor of, say, 2."

Answer (`cheap_talk_factor_unbounded`): for every number `C` there is a finite instance of their game,
with one message sent by the buyer before the seller posts a menu, and a pure equilibrium in which the
seller earns more than `C` times what any menus can earn without talk.

Part 1 states the game of their Section 4. Part 2 is the instance. Part 3 is the proof.
-/

set_option linter.unusedSectionVars false
open Finset
namespace CheapTalk
noncomputable section

/-! ## Part 1. The game -/

/-- One line of a menu: a bundle `x` (the share, or chance, of each good) and a price `p ≥ 0`.
The price `∞` of the paper means that the line is left out of the menu. -/
structure Offer (J : Type) where
  x : J → ℝ
  p : ℝ
  hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1
  hp : 0 ≤ p

/-- A menu is a finite list of offers, of any length. -/
structure Menu (J : Type) where
  N : ℕ
  offer : Fin N → Offer J

/-- Payoff of a buyer with values `v` who picks a line of the menu, or nothing (`none`). -/
def buyerU {J : Type} [Fintype J] (v : J → ℝ) (μ : Menu J) : Option (Fin μ.N) → ℝ
  | none => 0
  | some o => ∑ j, (μ.offer o).x j * v j - (μ.offer o).p

/-- Payoff of a seller with costs `c` when that line is picked. -/
def sellerU {J : Type} [Fintype J] (c : J → ℝ) (μ : Menu J) : Option (Fin μ.N) → ℝ
  | none => 0
  | some o => (μ.offer o).p - ∑ j, (μ.offer o).x j * c j

/-- An instance: goods `J`, buyer types `I`, seller types `S`, all finite; values and costs are
nonnegative; the two types are independent with common priors. -/
structure Setting (J I S : Type) [Fintype I] [Fintype S] where
  v : I → J → ℝ
  c : S → J → ℝ
  priorB : I → ℝ
  priorS : S → ℝ
  v_nonneg : ∀ i j, 0 ≤ v i j
  c_nonneg : ∀ s j, 0 ≤ c s j
  priorB_nonneg : ∀ i, 0 ≤ priorB i
  priorS_nonneg : ∀ s, 0 ≤ priorS s
  priorB_sum : ∑ i, priorB i = 1
  priorS_sum : ∑ s, priorS s = 1

/-- What each buyer type picks from each menu. -/
abbrev Choice (J I : Type) := I → (μ : Menu J) → Option (Fin μ.N)

variable {J I S M : Type} [Fintype J] [Fintype I] [Fintype S]

/-- The buyer picks a best line from every menu. -/
def Choice.Optimal (G : Setting J I S) (ch : Choice J I) : Prop :=
  ∀ i μ o, buyerU (G.v i) μ o ≤ buyerU (G.v i) μ (ch i μ)

/-- Expected profit of seller type `s` from the menu `μ`, when the buyer's type has weights `q`. -/
def profit (G : Setting J I S) (ch : Choice J I) (q : I → ℝ) (s : S) (μ : Menu J) : ℝ :=
  ∑ i, q i * sellerU (G.c s) μ (ch i μ)

/-- Pure strategies and beliefs in the game with one round of talk: the buyer sends a message, the
seller sees it and posts a menu, the buyer picks. -/
structure Profile (J I S M : Type) where
  msg : I → M
  menu : S → M → Menu J
  ch : Choice J I
  belief : M → I → ℝ

/-- Subgame-perfect Bayes-Nash equilibrium: the pick is best from every menu; after every message
every seller type posts a menu that is best against her belief; the message is best for every buyer
type, who does not know the seller's type; beliefs follow Bayes' rule. -/
structure Profile.IsEquilibrium [DecidableEq M] (G : Setting J I S) (E : Profile J I S M) : Prop where
  pick : E.ch.Optimal G
  menu_best : ∀ s m μ, profit G E.ch (E.belief m) s μ ≤ profit G E.ch (E.belief m) s (E.menu s m)
  msg_best : ∀ i m, ∑ s, G.priorS s * buyerU (G.v i) (E.menu s m) (E.ch i (E.menu s m)) ≤
    ∑ s, G.priorS s * buyerU (G.v i) (E.menu s (E.msg i)) (E.ch i (E.menu s (E.msg i)))
  belief_nonneg : ∀ m i, 0 ≤ E.belief m i
  belief_sum : ∀ m, ∑ i, E.belief m i = 1
  bayes : ∀ m i, E.belief m i * ∑ i', (if E.msg i' = m then G.priorB i' else 0) =
    if E.msg i = m then G.priorB i else 0

/-- The seller's expected profit in the game with talk. -/
def Profile.sellerProfit (G : Setting J I S) (E : Profile J I S M) : ℝ :=
  ∑ s, G.priorS s * ∑ i, G.priorB i * sellerU (G.c s) (E.menu s (E.msg i)) (E.ch i (E.menu s (E.msg i)))

/-- The seller's expected profit without talk, when type `s` posts the menu `σ s`. -/
def noTalkProfit (G : Setting J I S) (ch : Choice J I) (σ : S → Menu J) : ℝ :=
  ∑ s, G.priorS s * profit G ch G.priorB s (σ s)

/-! ## Part 2. The instance

`K = 2^L - 1` goods stand in a circle. Seen from a place `m`, the good at distance `a` has the class
`cls a = ⌊log₂ (a+1)⌋`, so there are `2^i` goods of class `i`, for `i < L`. A buyer has a place `m` and
a level `i`, and values at `2^i` each good whose class from `m` is at most `i`, the others at `0`. Level
`i` has weight proportional to `4^(-i)`; places are equally likely. There is one seller type for each
good: it costs her nothing, and every other good costs her `2^L`. -/

def cls {K : ℕ} (a : ZMod K) : ℕ := Nat.log 2 (a.val + 1)

/-- Weight of level `i`, before division by the sum `Z L`. -/
def w (i : ℕ) : ℝ := 3 / 4 * (1 / 4) ^ i
def Z (L : ℕ) : ℝ := 1 - (1 / 4) ^ L

lemma sum_w (L : ℕ) : ∑ i ∈ range L, w i = Z L := by
  induction L with
  | zero => simp [Z]
  | succ n ih => rw [sum_range_succ, ih]; simp only [Z, w, pow_succ]; ring

lemma Z_pos {L : ℕ} (hL : 0 < L) : 0 < Z L := by
  rw [← sum_w]
  exact sum_pos (fun i _ => by unfold w; positivity) ⟨0, by simpa using hL⟩

def value (L K : ℕ) (t : ZMod K × Fin L) (k : ZMod K) : ℝ :=
  if cls (k - t.1) ≤ t.2.val then 2 ^ t.2.val else 0

def cost (L K : ℕ) (s j : ZMod K) : ℝ := if j = s then 0 else 2 ^ L

def inst (L K : ℕ) [NeZero K] (hL : 0 < L) : Setting (ZMod K) (ZMod K × Fin L) (ZMod K) where
  v := value L K
  c := cost L K
  priorB t := (K : ℝ)⁻¹ * (w t.2.val / Z L)
  priorS _ := (K : ℝ)⁻¹
  v_nonneg i j := by unfold value; split_ifs <;> positivity
  c_nonneg i j := by unfold cost; split_ifs <;> positivity
  priorB_nonneg i := by have := Z_pos hL; unfold w; positivity
  priorS_nonneg i := by positivity
  priorB_sum := by
    have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_div, Fin.sum_univ_eq_sum_range (fun i => w i) L, sum_w,
      div_self (Z_pos hL).ne', sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  priorS_sum := by
    have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
    simp [ZMod.card, hK]

/-! ## Part 3. The proof -/

/-- What a buyer who values only good `s`, at `z`, can get from the menu. -/
def phi (μ : Menu J) (s : J) (z : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun o : Option (Fin μ.N) =>
    match o with
    | none => 0
    | some o => (μ.offer o).x s * z - (μ.offer o).p

lemma phi_nonneg (μ : Menu J) (s : J) (z : ℝ) : 0 ≤ phi μ s z :=
  le_sup' (f := fun o : Option (Fin μ.N) =>
    match o with
    | none => (0:ℝ)
    | some o => (μ.offer o).x s * z - (μ.offer o).p) (mem_univ none)

lemma le_phi (μ : Menu J) (s : J) (z : ℝ) (o : Fin μ.N) :
    (μ.offer o).x s * z - (μ.offer o).p ≤ phi μ s z :=
  le_sup' (f := fun o : Option (Fin μ.N) =>
    match o with
    | none => (0:ℝ)
    | some o => (μ.offer o).x s * z - (μ.offer o).p) (mem_univ (some o))

lemma phi_le (μ : Menu J) (s : J) (z b : ℝ) (hb : 0 ≤ b)
    (h : ∀ o, (μ.offer o).x s * z - (μ.offer o).p ≤ b) : phi μ s z ≤ b := by
  apply sup'_le
  rintro (_ | o) _
  · exact hb
  · exact h o

/-- The gain of that buyer when the value of the good doubles from `2^l`. -/
def d (μ : Menu J) (s : J) (l : ℕ) : ℝ := phi μ s (2 ^ (l + 1)) - phi μ s (2 ^ l)

lemma d_nonneg (μ : Menu J) (s : J) (l : ℕ) : 0 ≤ d μ s l := by
  have : phi μ s (2 ^ l) ≤ phi μ s (2 ^ (l + 1)) := by
    refine phi_le _ _ _ _ (phi_nonneg _ _ _) fun o => le_trans ?_ (le_phi μ s _ o)
    have h1 := ((μ.offer o).hx s).1
    have h2 : (0:ℝ) < 2 ^ l := by positivity
    rw [pow_succ]; nlinarith
  unfold d; linarith

lemma d_le (μ : Menu J) (s : J) (l : ℕ) : d μ s l ≤ 2 ^ l := by
  have h2 : (0:ℝ) < 2 ^ l := by positivity
  have : phi μ s (2 ^ (l + 1)) ≤ phi μ s (2 ^ l) + 2 ^ l := by
    refine phi_le _ _ _ _ (by linarith [phi_nonneg μ s (2 ^ l)]) fun o => ?_
    have h1 := ((μ.offer o).hx s).2
    have h3 := le_phi μ s (2 ^ l) o
    rw [pow_succ]; nlinarith
  unfold d; linarith

lemma sum_d_le (μ : Menu J) (s : J) (i : ℕ) : ∑ l ∈ range i, d μ s l ≤ phi μ s (2 ^ i) := by
  unfold d
  rw [sum_range_sub (fun l => phi μ s (2 ^ l))]
  linarith [phi_nonneg μ s (2 ^ 0)]

/-- What one buyer type can bring in: `d i` less all that the lower levels leave to the buyer. -/
def cap (δ : ℕ → ℝ) (i : ℕ) : ℝ := δ i - ∑ l ∈ range i, δ l

/-- The bound for one buyer type. Goods that cost more than twice what anybody pays for them do not
help the seller to tell buyers apart. -/
lemma sellerU_le [DecidableEq J] (v c : J → ℝ) (s : J) (V : ℝ) (hv0 : ∀ j, 0 ≤ v j) (hvV : ∀ j, v j ≤ V)
    (hcs : c s = 0) (hc : ∀ j, j ≠ s → c j = 2 * V) (μ : Menu J) (o : Option (Fin μ.N))
    (ho : ∀ o', buyerU v μ o' ≤ buyerU v μ o) :
    (∀ i : ℕ, v s = 2 ^ i → sellerU c μ o ≤ cap (d μ s) i) ∧ (v s = 0 → sellerU c μ o ≤ 0) := by
  -- the payoff is at least that of the buyer who values good `s` only
  have hphi : phi μ s (v s) ≤ buyerU v μ o := by
    refine phi_le _ _ _ _ (ho none) fun o' => le_trans ?_ (ho (some o'))
    have : (μ.offer o').x s * v s ≤ ∑ j, (μ.offer o').x j * v j :=
      single_le_sum (f := fun j => (μ.offer o').x j * v j)
        (fun j _ => mul_nonneg ((μ.offer o').hx j).1 (hv0 j)) (mem_univ s)
    simp only [buyerU]; linarith
  cases o with
  | none =>
    refine ⟨fun i hi => ?_, fun _ => le_rfl⟩
    have h0 : phi μ s (2 ^ i) ≤ 0 := by rw [← hi]; exact hphi
    have := sum_d_le μ s i
    have := d_nonneg μ s i
    simp only [sellerU, cap]; linarith
  | some o =>
    set y := ∑ j ∈ univ.erase s, (μ.offer o).x j with hy
    set W := ∑ j ∈ univ.erase s, (μ.offer o).x j * v j with hW
    have hWy : W ≤ V * y := by
      rw [hW, hy, mul_sum]
      exact sum_le_sum fun j _ => by
        rw [mul_comm V]; exact mul_le_mul_of_nonneg_left (hvV j) ((μ.offer o).hx j).1
    have hW0 : 0 ≤ W := sum_nonneg fun j _ => mul_nonneg ((μ.offer o).hx j).1 (hv0 j)
    have e1 : ∑ j, (μ.offer o).x j * v j = (μ.offer o).x s * v s + W :=
      (add_sum_erase _ _ (mem_univ s)).symm
    have e2 : ∑ j, (μ.offer o).x j * c j = 2 * V * y := by
      rw [← add_sum_erase _ _ (mem_univ s), hcs, hy, mul_sum]
      simp only [mul_zero, zero_add]
      exact sum_congr rfl fun j hj => by rw [hc j (ne_of_mem_erase hj)]; ring
    simp only [buyerU, e1] at hphi
    simp only [sellerU, e2]
    constructor
    · intro i hi
      rw [hi] at hphi
      have h1 := le_phi μ s (2 ^ (i + 1)) o
      have h2 := sum_d_le μ s i
      rw [pow_succ] at h1
      simp only [cap]
      have h3 : d μ s i = phi μ s (2 ^ i * 2) - phi μ s (2 ^ i) := by simp only [d, pow_succ]
      linarith
    · intro h0
      have := phi_nonneg μ s (v s)
      rw [h0] at hphi this
      linarith

/-- Summation by parts. `g` are weights with tails `T`. -/
lemma parts (g T δ : ℕ → ℝ) (hT : ∀ i, T i - T (i + 1) = g i) (L j : ℕ) (hj : j ≤ L) (hL : T L = 0) :
    ∑ i ∈ Ico j L, g i * cap δ i
      = ∑ i ∈ Ico j L, δ i * (T i - 2 * T (i + 1)) - (∑ l ∈ range j, δ l) * T j := by
  have h : ∀ i, g i * cap δ i = δ i * (T i - 2 * T (i + 1)) +
      ((∑ l ∈ range (i + 1), δ l) * T (i + 1) - (∑ l ∈ range i, δ l) * T i) := by
    intro i; rw [← hT, sum_range_succ, cap]; ring
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib,
    sum_Ico_sub (fun i => (∑ l ∈ range i, δ l) * T i) hj, hL]
  ring

/-- Tails of the weights `w`. -/
def tail (L i : ℕ) : ℝ := (1 / 4) ^ i - (1 / 4) ^ L

lemma tail_sub (L i : ℕ) : tail L i - tail L (i + 1) = w i := by
  simp only [tail, w, pow_succ]; ring

lemma sum_w_Ico {L j : ℕ} (hj : j ≤ L) : ∑ i ∈ Ico j L, w i = tail L j := by
  have := sum_Ico_sub (fun i => -tail L i) hj
  rw [sum_congr rfl fun i _ => show w i = -tail L (i + 1) - -tail L i by rw [← tail_sub L]; ring, this]
  simp [tail]

/-- One cell: no menu does better than the price `2^j`. -/
lemma cell_le (δ : ℕ → ℝ) (h0 : ∀ l, 0 ≤ δ l) (h1 : ∀ l, δ l ≤ 2 ^ l) (L j : ℕ) (hj : j ≤ L) :
    ∑ i ∈ Ico j L, w i * cap δ i ≤ 2 ^ j * tail L j := by
  rw [parts w (tail L) δ (tail_sub L) L j hj (by simp [tail])]
  have hpos : 0 ≤ (∑ l ∈ range j, δ l) * tail L j := by
    refine mul_nonneg (sum_nonneg fun l _ => h0 l) ?_
    rw [← sum_w_Ico hj]; exact sum_nonneg fun i _ => by unfold w; positivity
  have h2 : ∑ i ∈ Ico j L, δ i * (tail L i - 2 * tail L (i + 1))
      ≤ ∑ i ∈ Ico j L, (-(2 ^ (i + 1) * tail L (i + 1)) - -(2 ^ i * tail L i)) := by
    refine sum_le_sum fun i _ => ?_
    have h3 : 0 ≤ tail L i - 2 * tail L (i + 1) := by
      have : tail L i - 2 * tail L (i + 1) = (1 / 4) ^ i / 2 + (1 / 4) ^ L := by
        simp only [tail, pow_succ]; ring
      rw [this]; positivity
    calc _ ≤ 2 ^ i * (tail L i - 2 * tail L (i + 1)) := mul_le_mul_of_nonneg_right (h1 i) h3
      _ = _ := by rw [pow_succ]; ring
  rw [sum_Ico_sub (fun i => -(2 ^ i * tail L i)) hj] at h2
  have h4 : tail L L = 0 := by simp [tail]
  rw [h4] at h2
  linarith

/-- All cells together: `2^(i+1) - 1` of them count at level `i`. -/
lemma pooled_le (δ : ℕ → ℝ) (h0 : ∀ l, 0 ≤ δ l) (h1 : ∀ l, δ l ≤ 2 ^ l) (L : ℕ) :
    ∑ i ∈ range L, (2 ^ (i + 1) - 1) * w i * cap δ i ≤ 3 := by
  let T : ℕ → ℝ := fun i => 3 * ((1 / 2) ^ i - (1 / 2) ^ L) - ((1 / 4) ^ i - (1 / 4) ^ L)
  have e : ∀ i : ℕ, (2:ℝ) ^ i * (1 / 4) ^ i = (1 / 2) ^ i := fun i => by rw [← mul_pow]; norm_num
  have hT : ∀ i, T i - T (i + 1) = (2 ^ (i + 1) - 1) * w i := by
    intro i
    have : (2 ^ (i + 1) - 1) * w i = 3 / 2 * (2 ^ i * (1 / 4) ^ i) - 3 / 4 * (1 / 4) ^ i := by
      simp only [w, pow_succ]; ring
    rw [this, e]; simp only [T, pow_succ]; ring
  have := parts _ T δ hT L 0 (Nat.zero_le _) (by simp [T])
  rw [← range_eq_Ico] at this
  rw [this]
  have h2 : ∑ i ∈ range L, δ i * (T i - 2 * T (i + 1)) ≤ ∑ i ∈ range L, 2 ^ i * (3 * (1 / 2) ^ L) := by
    refine sum_le_sum fun i _ => ?_
    have h3 : T i - 2 * T (i + 1) ≤ 3 * (1 / 2) ^ L := by
      have : T i - 2 * T (i + 1) = 3 * (1 / 2) ^ L - (1 / 4) ^ i / 2 - (1 / 4) ^ L := by
        simp only [T, pow_succ]; ring
      have a : (0:ℝ) < (1 / 4) ^ i := by positivity
      have b : (0:ℝ) < (1 / 4) ^ L := by positivity
      linarith
    calc _ ≤ δ i * (3 * (1 / 2) ^ L) := mul_le_mul_of_nonneg_left h3 (h0 i)
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 i) (by positivity)
  have h5 : ∑ i ∈ range L, (2:ℝ) ^ i = 2 ^ L - 1 := by
    have := geom_sum_eq (show (2:ℝ) ≠ 1 by norm_num) L
    rw [this]; norm_num
  rw [← sum_mul, h5] at h2
  have h6 : (2:ℝ) ^ L * (1 / 2) ^ L = 1 := by rw [← mul_pow]; norm_num
  have h7 : (0:ℝ) < (1 / 2) ^ L := by positivity
  simp only [range_zero, sum_empty, zero_mul, sub_zero]
  nlinarith

/-! ### The profile -/

/-- The menu with one offer: good `s` at price `p`. -/
def post [DecidableEq J] (s : J) (p : ℝ) (hp : 0 ≤ p) : Menu J where
  N := 1
  offer _ := ⟨fun j => if j = s then 1 else 0, p, fun j => by split_ifs <;> norm_num, hp⟩

lemma exists_best (v : J → ℝ) (μ : Menu J) : ∃ o, ∀ o', buyerU v μ o' ≤ buyerU v μ o :=
  Finite.exists_max _

open Classical in
/-- A best pick, which buys when buying and not buying are equally good. -/
def pick (v : J → ℝ) (μ : Menu J) : Option (Fin μ.N) :=
  if h : ∃ o, ∀ o', buyerU v μ o' ≤ buyerU v μ (some o) then some h.choose else none

lemma pick_best (v : J → ℝ) (μ : Menu J) (o' : Option (Fin μ.N)) :
    buyerU v μ o' ≤ buyerU v μ (pick v μ) := by
  unfold pick
  split_ifs with h
  · exact h.choose_spec o'
  · obtain ⟨o, ho⟩ := exists_best v μ
    cases o with
    | none => exact ho o'
    | some o => exact absurd ⟨o, ho⟩ h

/-- Its only line. -/
def line [DecidableEq J] (s : J) (p : ℝ) (hp : 0 ≤ p) : Fin (post s p hp).N := (0 : Fin 1)

lemma buyerU_post [DecidableEq J] (v : J → ℝ) (s : J) (p : ℝ) (hp : 0 ≤ p) (o : Fin (post s p hp).N) :
    buyerU v (post s p hp) (some o) = v s - p := by
  simp [buyerU, post]

lemma pick_post [DecidableEq J] (v : J → ℝ) (s : J) (p : ℝ) (hp : 0 ≤ p) :
    buyerU v (post s p hp) (pick v (post s p hp)) = max 0 (v s - p) := by
  apply le_antisymm
  · cases h : pick v (post s p hp) with
    | none => exact le_max_left _ _
    | some o => rw [buyerU_post]; exact le_max_right _ _
  · apply max_le
    · exact pick_best v _ none
    · rw [← buyerU_post v s p hp (line s p hp)]; exact pick_best v _ (some (line s p hp))

lemma sellerU_post [DecidableEq J] (v c : J → ℝ) (s : J) (p : ℝ) (hp : 0 ≤ p) (hc : c s = 0) :
    sellerU c (post s p hp) (pick v (post s p hp)) = if p ≤ v s then p else 0 := by
  have hs : ∀ o : Fin (post s p hp).N, sellerU c (post s p hp) (some o) = p := by
    intro o; simp [sellerU, post, hc]
  split_ifs with h
  · have : ∃ o, ∀ o', buyerU v (post s p hp) o' ≤ buyerU v (post s p hp) (some o) := by
      refine ⟨line s p hp, fun o' => ?_⟩
      cases o' with
      | none => rw [buyerU_post]; simp only [buyerU]; linarith
      | some o => rw [buyerU_post, buyerU_post]
    unfold pick; rw [dite_eq_left this]; exact hs _
  · have : ¬ ∃ o, ∀ o', buyerU v (post s p hp) o' ≤ buyerU v (post s p hp) (some o) := by
      rintro ⟨o, ho⟩
      have := ho none
      rw [buyerU_post] at this; simp only [buyerU] at this; linarith
    unfold pick; rw [dite_eq_right this]; rfl

section
variable (L K : ℕ) [NeZero K]

/-- The buyer names the place; the seller of good `s` then asks `2^(class of s from there)`. -/
def prof : Profile (ZMod K) (ZMod K × Fin L) (ZMod K) (ZMod K) where
  msg t := t.1
  menu s m := post s (2 ^ cls (s - m)) (by positivity)
  ch t μ := pick (value L K t) μ
  belief m t := if t.1 = m then w t.2.val / Z L else 0

lemma value_nonneg (t : ZMod K × Fin L) (j : ZMod K) : 0 ≤ value L K t j := by
  unfold value; split_ifs <;> positivity

lemma value_le (t : ZMod K × Fin L) (j : ZMod K) : value L K t j ≤ 2 ^ L / 2 := by
  have h : (2:ℝ) ^ t.2.val ≤ 2 ^ L / 2 := by
    rw [le_div_iff₀ (by norm_num), ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) t.2.isLt
  unfold value; split_ifs
  · exact h
  · positivity

/-- The bound for one type, in the instance. -/
lemma type_le (s : ZMod K) (μ : Menu (ZMod K)) (t : ZMod K × Fin L) (o : Option (Fin μ.N))
    (ho : ∀ o', buyerU (value L K t) μ o' ≤ buyerU (value L K t) μ o) :
    sellerU (cost L K s) μ o ≤ if cls (s - t.1) ≤ t.2.val then cap (d μ s) t.2.val else 0 := by
  have h := sellerU_le (value L K t) (cost L K s) s (2 ^ L / 2) (value_nonneg L K t) (value_le L K t)
    (by simp [cost]) (fun j hj => by simp only [cost, ite_eq_right hj]; ring) μ o ho
  split_ifs with hc
  · exact h.1 _ (by simp [value, hc])
  · exact h.2 (by simp [value, hc])

lemma sum_level (j : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin L, (if j ≤ i.val then f i.val else 0) = ∑ i ∈ Ico j L, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if j ≤ i then f i else 0) L, ← sum_filter]
  congr 1; ext i; simp [and_comm]

/-- Expected profit in the cell `m`, for any menu. -/
lemma cell_profit_le (hL : 0 < L) (hcls : ∀ a : ZMod K, cls a < L) (s m : ZMod K) (μ : Menu (ZMod K)) :
    ∑ t, (prof L K).belief m t * sellerU (cost L K s) μ ((prof L K).ch t μ)
      ≤ 2 ^ cls (s - m) * tail L (cls (s - m)) / Z L := by
  have hZ := Z_pos hL
  rw [Fintype.sum_prod_type, sum_eq_single m]
  · calc _ ≤ ∑ i : Fin L, (if cls (s - m) ≤ i.val then w i.val * cap (d μ s) i.val else 0) / Z L := by
          refine sum_le_sum fun i _ => ?_
          have h := type_le L K s μ (m, i) _ (pick_best (value L K (m, i)) μ)
          have hw : 0 ≤ w i.val / Z L := by unfold w; positivity
          calc _ ≤ w i.val / Z L * (if cls (s - m) ≤ i.val then cap (d μ s) i.val else 0) := by
                simp only [prof, ite_true]; exact mul_le_mul_of_nonneg_left h hw
            _ = _ := by split_ifs <;> ring
      _ ≤ _ := by
          rw [← sum_div, sum_level L _ (fun i => w i * cap (d μ s) i)]
          exact div_le_div_of_nonneg_right
            (cell_le _ (d_nonneg μ s) (d_le μ s) L _ (hcls _).le) hZ.le
  · intro b _ hb; simp [prof, hb]
  · simp

/-- Expected profit in the cell `m`, at the posted price. -/
lemma cell_profit_eq (hcls : ∀ a : ZMod K, cls a < L) (s m : ZMod K) :
    ∑ i : Fin L, w i.val / Z L * sellerU (cost L K s) ((prof L K).menu s m)
        ((prof L K).ch (m, i) ((prof L K).menu s m))
      = 2 ^ cls (s - m) * tail L (cls (s - m)) / Z L := by
  have : ∀ i : Fin L, w i.val / Z L * sellerU (cost L K s) ((prof L K).menu s m)
        ((prof L K).ch (m, i) ((prof L K).menu s m))
      = (if cls (s - m) ≤ i.val then 2 ^ cls (s - m) * w i.val else 0) / Z L := by
    intro i
    have hp : (0:ℝ) < 2 ^ cls (s - m) := by positivity
    simp only [prof]
    rw [sellerU_post _ _ _ _ _ (by simp [cost])]
    by_cases h : cls (s - m) ≤ i.val
    · rw [ite_eq_left h, ite_eq_left]
      · ring
      · simp only [value, ite_eq_left h]; exact pow_le_pow_right₀ (by norm_num) h
    · rw [ite_eq_right h, ite_eq_right]
      · simp
      · simp only [value, ite_eq_right h]; linarith
  rw [sum_congr rfl fun i _ => this i, ← sum_div,
    sum_level L _ (fun i => 2 ^ cls (s - m) * w i), ← mul_sum, sum_w_Ico (hcls _).le]

lemma belief_sum (hL : 0 < L) (m : ZMod K) (f : ZMod K × Fin L → ℝ) :
    ∑ t, (prof L K).belief m t * f t = ∑ i : Fin L, w i.val / Z L * f (m, i) := by
  rw [Fintype.sum_prod_type, sum_eq_single m]
  · simp [prof]
  · intro b _ hb; simp [prof, hb]
  · simp

/-- The profile is an equilibrium. -/
theorem prof_eq (hL : 0 < L) (hcls : ∀ a : ZMod K, cls a < L) :
    (prof L K).IsEquilibrium (inst L K hL) where
  pick i μ o := pick_best _ _ _
  menu_best s m μ := by
    refine (cell_profit_le L K hL hcls s m μ).trans (le_of_eq ?_)
    rw [← cell_profit_eq L K hcls s m]
    exact (belief_sum L K hL m fun t => sellerU (cost L K s) ((prof L K).menu s m)
      ((prof L K).ch t ((prof L K).menu s m))).symm
  msg_best t m := by
    obtain ⟨m₀, i⟩ := t
    simp only [inst, prof, pick_post]
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let f : ZMod K → ℝ := fun a => max 0 (2 ^ i.val - 2 ^ cls a)
    calc _ ≤ ∑ s, f (s - m) := by
          refine sum_le_sum fun s _ => max_le_max le_rfl (sub_le_sub_right ?_ _)
          unfold value; split_ifs
          · exact le_rfl
          · positivity
      _ = ∑ a, f a := Fintype.sum_equiv (Equiv.subRight m) _ _ fun s => rfl
      _ = ∑ s, f (s - m₀) := (Fintype.sum_equiv (Equiv.subRight m₀) _ _ fun s => rfl).symm
      _ ≤ _ := by
          refine sum_le_sum fun s _ => ?_
          simp only [f, value]
          split_ifs with h
          · exact le_rfl
          · have : (2:ℝ) ^ i.val ≤ 2 ^ cls (s - m₀) :=
              pow_le_pow_right₀ (by norm_num) (not_le.mp h).le
            rw [max_eq_left (by linarith)]; exact le_max_left _ _
  belief_nonneg m t := by
    have := Z_pos hL
    simp only [prof, w]; split_ifs <;> positivity
  belief_sum m := by
    have := belief_sum L K hL m fun _ => 1
    simp only [mul_one] at this
    rw [this, ← sum_div, Fin.sum_univ_eq_sum_range (fun i => w i) L, sum_w, div_self (Z_pos hL).ne']
  bayes m t := by
    have h : ∑ t', (if (prof L K).msg t' = m then (inst L K hL).priorB t' else 0) = (K:ℝ)⁻¹ := by
      rw [Fintype.sum_prod_type, sum_eq_single m]
      · simp only [prof, inst, ite_true]
        rw [← mul_sum, ← sum_div, Fin.sum_univ_eq_sum_range (fun i => w i) L, sum_w,
          div_self (Z_pos hL).ne', mul_one]
      · intro b _ hb; simp [prof, hb]
      · simp
    rw [h]; simp only [prof, inst]
    by_cases ht : t.1 = m
    · simp only [ht, ite_true]; ring
    · simp only [ht, ite_false, zero_mul]

/-- What the seller earns with talk. -/
lemma talk_eq (hL : 0 < L) (hcls : ∀ a : ZMod K, cls a < L) :
    (prof L K).sellerProfit (inst L K hL)
      = (K:ℝ)⁻¹ * (∑ a : ZMod K, 2 ^ cls a * tail L (cls a)) / Z L := by
  have hK : (K : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have h1 : ∀ s : ZMod K, ∑ t : ZMod K × Fin L, (inst L K hL).priorB t *
      sellerU ((inst L K hL).c s) ((prof L K).menu s ((prof L K).msg t))
        ((prof L K).ch t ((prof L K).menu s ((prof L K).msg t)))
      = (K:ℝ)⁻¹ * ((∑ a : ZMod K, 2 ^ cls a * tail L (cls a)) / Z L) := by
    intro s
    rw [Fintype.sum_prod_type]
    have : ∀ m : ZMod K, ∑ i : Fin L, (inst L K hL).priorB (m, i) *
        sellerU ((inst L K hL).c s) ((prof L K).menu s ((prof L K).msg (m, i)))
          ((prof L K).ch (m, i) ((prof L K).menu s ((prof L K).msg (m, i))))
        = (K:ℝ)⁻¹ * (2 ^ cls (s - m) * tail L (cls (s - m)) / Z L) := by
      intro m
      rw [← cell_profit_eq L K hcls s m, mul_sum]
      exact sum_congr rfl fun i _ => by simp only [inst, prof]; ring
    rw [sum_congr rfl fun m _ => this m, ← mul_sum, ← sum_div]
    congr 2
    exact Fintype.sum_equiv (Equiv.subLeft s) _ _ fun m => rfl
  unfold Profile.sellerProfit
  rw [sum_congr rfl fun s _ => by rw [h1 s]]
  simp only [inst, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

/-- What any menus earn without talk, whatever best picks the buyer makes. -/
lemma noTalk_le (hL : 0 < L)
    (hcard : ∀ i < L, (univ.filter fun a : ZMod K => cls a ≤ i).card = 2 ^ (i + 1) - 1)
    (ch : Choice (ZMod K) (ZMod K × Fin L)) (hch : ch.Optimal (inst L K hL))
    (σ : ZMod K → Menu (ZMod K)) :
    noTalkProfit (inst L K hL) ch σ ≤ (K:ℝ)⁻¹ * 3 / Z L := by
  have hZ := Z_pos hL
  have hK : (0:ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have h1 : ∀ s, profit (inst L K hL) ch (inst L K hL).priorB s (σ s) ≤ (K:ℝ)⁻¹ * 3 / Z L := by
    intro s
    set δ := d (σ s) s
    calc _ ≤ ∑ t : ZMod K × Fin L, (K:ℝ)⁻¹ / Z L *
            (if cls (s - t.1) ≤ t.2.val then w t.2.val * cap δ t.2.val else 0) := by
          refine sum_le_sum fun t _ => ?_
          have h := type_le L K s (σ s) t _ (hch t (σ s))
          have hw : 0 ≤ (K:ℝ)⁻¹ * (w t.2.val / Z L) := by unfold w; positivity
          calc _ ≤ (K:ℝ)⁻¹ * (w t.2.val / Z L) *
                (if cls (s - t.1) ≤ t.2.val then cap δ t.2.val else 0) :=
                mul_le_mul_of_nonneg_left h hw
            _ = _ := by split_ifs <;> ring
      _ = (K:ℝ)⁻¹ / Z L * ∑ i ∈ range L, (2 ^ (i + 1) - 1) * w i * cap δ i := by
          rw [← mul_sum, Fintype.sum_prod_type, sum_comm, ← Fin.sum_univ_eq_sum_range]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          refine (Fintype.sum_equiv (Equiv.subLeft s) _
            (fun a => if cls a ≤ i.val then w i.val * cap δ i.val else 0) fun m => rfl).trans ?_
          rw [← sum_filter, sum_const, hcard _ i.isLt, nsmul_eq_mul,
            Nat.cast_sub Nat.one_le_two_pow]
          push_cast; ring
      _ ≤ (K:ℝ)⁻¹ / Z L * 3 :=
          mul_le_mul_of_nonneg_left (pooled_le δ (d_nonneg _ _) (d_le _ _) L) (by positivity)
      _ = _ := by ring
  unfold noTalkProfit
  calc _ ≤ ∑ _s : ZMod K, (K:ℝ)⁻¹ * ((K:ℝ)⁻¹ * 3 / Z L) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h1 s) (by simp)
    _ = _ := by
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        field_simp

end

/-- Without talk the seller can earn something: the factor is a ratio of positive numbers. -/
lemma noTalk_pos (L K : ℕ) [NeZero K] (hL : 0 < L) :
    ∃ ch, Choice.Optimal (inst L K hL) ch ∧ ∃ σ, 0 < noTalkProfit (inst L K hL) ch σ := by
  have hK : (0:ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  refine ⟨fun t μ => pick (value L K t) μ, fun i μ o => pick_best _ _ _,
    fun s => post s 1 zero_le_one, ?_⟩
  refine sum_pos (fun s _ => mul_pos (by simp only [inst]; positivity) ?_) ⟨0, mem_univ _⟩
  refine sum_pos' (fun t _ => mul_nonneg ((inst L K hL).priorB_nonneg t) ?_)
    ⟨(s, ⟨0, hL⟩), mem_univ _, mul_pos ?_ ?_⟩
  · simp only [inst]
    rw [sellerU_post _ _ _ _ _ (by simp [cost])]; split_ifs <;> norm_num
  · have := Z_pos hL
    simp only [inst, w]; positivity
  · simp only [inst]
    rw [sellerU_post _ _ _ _ _ (by simp [cost]), ite_eq_left]
    · norm_num
    · simp [value, cls]

/-! ### Counting the goods of each class -/

lemma goods_card (L i : ℕ) (hi : i < L) [NeZero (2 ^ L - 1)] :
    (univ.filter fun a : ZMod (2 ^ L - 1) => cls a ≤ i).card = 2 ^ (i + 1) - 1 := by
  have hle : 2 ^ (i + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hi
  have hp : 0 < 2 ^ (i + 1) := by positivity
  rw [← card_range (2 ^ (i + 1) - 1)]
  have key : ∀ a : ZMod (2 ^ L - 1), cls a ≤ i ↔ a.val < 2 ^ (i + 1) - 1 := by
    intro a
    unfold cls
    rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (by norm_num) (by omega), Nat.succ_eq_add_one]
    omega
  refine card_bij (fun a _ => a.val) ?_ ?_ ?_
  · intro a ha; simpa [key] using ha
  · intro a _ b _ h; exact ZMod.val_injective _ h
  · intro n hn
    have hn' : n < 2 ^ (i + 1) - 1 := by simpa using hn
    refine ⟨(n : ZMod (2 ^ L - 1)), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, key]
      rwa [ZMod.val_natCast_of_lt (by omega)]
    · exact ZMod.val_natCast_of_lt (by omega)

lemma sum_log (g : ℕ → ℝ) (L : ℕ) :
    ∑ n ∈ range (2 ^ L - 1), g (Nat.log 2 (n + 1)) = ∑ i ∈ range L, 2 ^ i * g i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have e : 2 ^ (L + 1) - 1 = (2 ^ L - 1) + 2 ^ L := by rw [pow_succ]; omega
    rw [e, sum_range_add, ih, sum_range_succ]
    congr 1
    have : ∀ x ∈ range (2 ^ L), g (Nat.log 2 (2 ^ L - 1 + x + 1)) = g L := by
      intro x hx
      have hx' := mem_range.mp hx
      congr 1
      exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    rw [sum_congr rfl this]; simp

lemma sum_cls (g : ℕ → ℝ) (L : ℕ) [NeZero (2 ^ L - 1)] :
    ∑ a : ZMod (2 ^ L - 1), g (cls a) = ∑ i ∈ range L, 2 ^ i * g i := by
  rw [← sum_log]
  refine sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _; exact mem_range.mpr (ZMod.val_lt a)
  · intro a _ b _ h; exact ZMod.val_injective _ h
  · intro n hn
    exact ⟨(n : ZMod (2 ^ L - 1)), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
  · intro a _; rfl

lemma cls_lt (L : ℕ) [NeZero (2 ^ L - 1)] (a : ZMod (2 ^ L - 1)) : cls a < L := by
  have := ZMod.val_lt a
  exact Nat.log_lt_of_lt_pow (by omega) (by omega)

lemma talk_sum (L : ℕ) : (L : ℝ) - 1 / 3 ≤ ∑ i ∈ range L, 2 ^ i * (2 ^ i * tail L i) := by
  have e : ∀ i : ℕ, (2:ℝ) ^ i * (2 ^ i * tail L i) = 1 - 4 ^ i * (1 / 4) ^ L := by
    intro i
    have h1 : (2:ℝ) ^ i * 2 ^ i = 4 ^ i := by rw [← mul_pow]; norm_num
    have h2 : (4:ℝ) ^ i * (1 / 4) ^ i = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, h1, tail, mul_sub, h2]
  have h5 : ∑ i ∈ range L, (4:ℝ) ^ i = (4 ^ L - 1) / 3 := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  have h6 : (4:ℝ) ^ L * (1 / 4) ^ L = 1 := by rw [← mul_pow]; norm_num
  have h7 : (0:ℝ) < (1 / 4) ^ L := by positivity
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← sum_mul, h5]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  nlinarith

/-! ## The results -/

/-- With `2^L - 1` goods the profile is an equilibrium, and the seller earns at least `(L - 1/3)/3`
times what any menus earn without talk, whatever best picks the buyer makes there. With `L = 7`, that is
127 goods, the factor is at least `20/9`, more than the 2 of the question. -/
theorem cheap_talk_factor (L : ℕ) (hL : 0 < L) [NeZero (2 ^ L - 1)] :
    (prof L (2 ^ L - 1)).IsEquilibrium (inst L (2 ^ L - 1) hL) ∧
    0 < (prof L (2 ^ L - 1)).sellerProfit (inst L (2 ^ L - 1) hL) ∧
    ∀ ch, ch.Optimal (inst L (2 ^ L - 1) hL) → ∀ σ,
      ((L : ℝ) - 1 / 3) / 3 * noTalkProfit (inst L (2 ^ L - 1) hL) ch σ
        ≤ (prof L (2 ^ L - 1)).sellerProfit (inst L (2 ^ L - 1) hL) := by
  have hZ := Z_pos hL
  have hK : (0:ℝ) < ((2 ^ L - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2 ^ L - 1))
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have ht : ((2 ^ L - 1 : ℕ) : ℝ)⁻¹ * ((L : ℝ) - 1 / 3) / Z L
      ≤ (prof L (2 ^ L - 1)).sellerProfit (inst L (2 ^ L - 1) hL) := by
    rw [talk_eq L _ hL (cls_lt L), sum_cls (fun i => 2 ^ i * tail L i)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (talk_sum L) (by positivity)) hZ.le
  refine ⟨prof_eq L _ hL (cls_lt L), lt_of_lt_of_le ?_ ht, fun ch hch σ => le_trans ?_ ht⟩
  · have : (0:ℝ) < (L : ℝ) - 1 / 3 := by linarith
    positivity
  · calc _ ≤ ((L : ℝ) - 1 / 3) / 3 * (((2 ^ L - 1 : ℕ) : ℝ)⁻¹ * 3 / Z L) :=
          mul_le_mul_of_nonneg_left (noTalk_le L _ hL (fun i hi => goods_card L i hi) ch hch σ) (by linarith)
      _ = _ := by ring

/-- **The answer.** For every `C > 0` there is a finite instance of the game, with one message from the
buyer before the menu is posted, and a pure subgame-perfect Bayes-Nash equilibrium in which the seller's
expected profit is more than `C` times the expected profit from any menus without talk, for every way
in which the buyer picks best lines there. The profit without talk can be positive. -/
theorem cheap_talk_factor_unbounded (C : ℝ) (hC : 0 < C) :
    ∃ (J I S M : Type) (_ : Fintype J) (_ : Fintype I) (_ : Fintype S) (_ : Fintype M)
      (_ : DecidableEq M) (G : Setting J I S) (E : Profile J I S M),
      E.IsEquilibrium G ∧ (∃ ch, Choice.Optimal G ch ∧ ∃ σ, 0 < noTalkProfit G ch σ) ∧
      ∀ ch : Choice J I, ch.Optimal G → ∀ σ : S → Menu J,
        C * noTalkProfit G ch σ < E.sellerProfit G := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * C + 1)
  have hL : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num at hn; linarith
    · exact h
  have : NeZero (2 ^ n - 1) := ⟨by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hL
    omega⟩
  obtain ⟨h1, h2, h3⟩ := cheap_talk_factor n hL
  refine ⟨ZMod (2 ^ n - 1), ZMod (2 ^ n - 1) × Fin n, ZMod (2 ^ n - 1), ZMod (2 ^ n - 1),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, h1, noTalk_pos _ _ _,
    fun ch hch σ => ?_⟩
  have h4 := h3 ch hch σ
  rcases le_or_gt (noTalkProfit (inst n (2 ^ n - 1) hL) ch σ) 0 with h | h
  · nlinarith
  · have : C < ((n : ℝ) - 1 / 3) / 3 := by linarith
    nlinarith

end
end CheapTalk
#print axioms CheapTalk.cheap_talk_factor
#print axioms CheapTalk.cheap_talk_factor_unbounded
