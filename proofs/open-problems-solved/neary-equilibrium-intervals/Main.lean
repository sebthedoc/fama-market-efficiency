/-
Refutation of the extension of Theorem 2 in Philip R. Neary,
"On the equilibrium lattice of supermodular games", arXiv:2611.24614v1 (Nov 2026),
Section 3, Theorem 2, footnote 4 (p. 8) and Introduction (p. 3),
to finite supermodular games with totally ordered action sets of size >= 3.

Counterexample: a symmetric 3-player, 3-action game with action set {0, 1, 2}.
Best response of player i to opponents' actions (a, b):
  brPair a b = 0  if (a, b) = (0, 0)
  brPair a b = 2  if (a, b) = (2, 2)
  brPair a b = 1  otherwise.
Payoff of player i at profile x = (x_0, x_1, x_2), with opponents {j, k} = {0, 1, 2} \ {i}:
  payoff i x = 2 * x_i * br i x - x_i^2 + 4 * x_j * x_k.

Every condition of Neary (2026) holds:
  1. Finite game (3 players, action set Fin 3 = {0, 1, 2}, totally ordered).
  2. Full lattice supermodularity:
       payoff i (x ∨ y) + payoff i (x ∧ y) >= payoff i x + payoff i y  for ALL x, y.
  3. Increasing differences in own action and others' actions:
       x <= y, a <= b  =>  payoff i (b, x_{-i}) - payoff i (a, x_{-i})
                           <= payoff i (b, y_{-i}) - payoff i (a, y_{-i}).
  4. Unique best response for every player and every profile of opponents:
       a != br i x  =>  payoff i (a, x_{-i}) < payoff i (br i x, x_{-i}).
  5. Monotone best responses: x <= y => br i x <= br i y.
  6. lowEq = (0, 0, 0) and highEq = (2, 2, 2) are pure Nash equilibria with lowEq <= highEq.

Wait: not only does there exist NO profile z with D(z) = lowEq and U(z) = highEq,
there also exists NO profile z with U(D(z)) = lowEq and D(U(z)) = highEq
(i.e. J(z) = [lowEq, highEq]_E), under ALL three readings of D and U:
  - Reading 1: asynchronous jump to best response (any revision order).
  - Reading 2: asynchronous strictly better replies (any action giving strictly
               higher payoff in the right direction, any revision order;
               this includes single-step revisions toward the best response).
  - Reading 3: simultaneous best response (any number of iterations).

No Mathlib import is needed; everything is checked in core Lean 4.
-/

namespace NearyCounterexample

/-- Action set `{0, 1, 2}` with the standard total order `0 < 1 < 2`. -/
abbrev Action := Fin 3

/-- A player index in `{0, 1, 2}`. -/
abbrev Player := Fin 3

/-- An action profile assigns an action in `{0, 1, 2}` to each of the 3 players. -/
abbrev Profile := Player → Action

/-- Componentwise order on action profiles. -/
def pLe (x y : Profile) : Prop := ∀ i : Player, x i ≤ y i

/-- Componentwise join (maximum) on action profiles. -/
def pJoin (x y : Profile) : Profile := fun i => max (x i) (y i)

/-- Componentwise meet (minimum) on action profiles. -/
def pMeet (x y : Profile) : Profile := fun i => min (x i) (y i)

/-- Replace player `i`'s action in profile `x` with `a`. -/
def pUpdate (x : Profile) (i : Player) (a : Action) : Profile :=
  fun k => if k = i then a else x k

/-- Best response as a function of the other two players' actions. -/
def brPair (a b : Action) : Action :=
  if a = 0 ∧ b = 0 then 0
  else if a = 2 ∧ b = 2 then 2
  else 1

/-- The first opponent of player `i`. -/
def opp1 : Player → Player
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

/-- The second opponent of player `i`. -/
def opp2 : Player → Player
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Player `i`'s unique best response at profile `x`. -/
def br (i : Player) (x : Profile) : Action :=
  brPair (x (opp1 i)) (x (opp2 i))

/-- Player `i`'s integer payoff at profile `x`:
    `2 * x_i * br_i(x_{-i}) - x_i^2 + 4 * x_j * x_k`. -/
def payoff (i : Player) (x : Profile) : Int :=
  let xi : Int := (x i).val
  let bi : Int := (br i x).val
  let o1 : Int := (x (opp1 i)).val
  let o2 : Int := (x (opp2 i)).val
  2 * xi * bi - xi * xi + 4 * o1 * o2

/-- Pure strategy Nash equilibrium: no player can strictly improve by changing action. -/
def isNE (x : Profile) : Prop :=
  ∀ (i : Player) (a : Action), payoff i (pUpdate x i a) ≤ payoff i x

/-- The low equilibrium `(0, 0, 0)`. -/
def lowEq : Profile := fun _ => 0

/-- The high equilibrium `(2, 2, 2)`. -/
def highEq : Profile := fun _ => 2

/-- Decidable `pLe`. -/
instance (x y : Profile) : Decidable (pLe x y) := by
  unfold pLe; infer_instance

/-- Decidable equality on `Profile`. -/
instance : DecidableEq Profile := by
  intro x y
  by_cases h : x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2
  · exact isTrue (by
      funext i
      match i with
      | ⟨0, _⟩ => exact h.1
      | ⟨1, _⟩ => exact h.2.1
      | ⟨2, _⟩ => exact h.2.2)
  · exact isFalse (by
      intro heq
      apply h
      exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩)

/-- Helper to quantify over all 27 profiles decidably via triples `(a, b, c) : Fin 3 × Fin 3 × Fin 3`. -/
def mkProf (a b c : Action) : Profile
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

theorem prof_eq_mkProf (x : Profile) : x = mkProf (x 0) (x 1) (x 2) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-! ## Verification of all game properties -/

/-- `br` does not depend on player `i`'s own action. -/
theorem br_update_self (i : Player) (x : Profile) (a : Action) :
    br i (pUpdate x i a) = br i x := by
  unfold br pUpdate
  match i with
  | ⟨0, _⟩ => simp [opp1, opp2]
  | ⟨1, _⟩ => simp [opp1, opp2]
  | ⟨2, _⟩ => simp [opp1, opp2]

/-- `brPair` is symmetric, monotone, and its value lies in `[0, 2]`. -/
theorem brPair_mono :
    ∀ (a b c d : Action), a ≤ c → b ≤ d → brPair a b ≤ brPair c d := by
  decide

/-- The `4 * o1 * o2` term absorbs any submodularity from `2 * xi * br` when opponents are incomparable.
    In fact, for fixed `xi`, `2 * xi * brPair o1 o2 + 4 * o1 * o2` is supermodular in `(o1, o2)`. -/
theorem brPair_opp_supermod :
    ∀ (xi : Action) (a b c d : Action),
      (2 * (xi.val : Int) * (brPair (max a c) (max b d)).val + 4 * ((max a c).val : Int) * (max b d).val) +
      (2 * (xi.val : Int) * (brPair (min a c) (min b d)).val + 4 * ((min a c).val : Int) * (min b d).val) ≥
      (2 * (xi.val : Int) * (brPair a b).val + 4 * (a.val : Int) * b.val) +
      (2 * (xi.val : Int) * (brPair c d).val + 4 * (c.val : Int) * d.val) := by
  decide

/-- Algebraic helper on `Fin 3` for `full_supermodular`. -/
theorem full_supermodular_aux :
    ∀ (xi yi a b c d : Action),
      (2 * ((max xi yi).val : Int) * (brPair (max a c) (max b d)).val -
        ((max xi yi).val : Int) * (max xi yi).val + 4 * ((max a c).val : Int) * (max b d).val) +
      (2 * ((min xi yi).val : Int) * (brPair (min a c) (min b d)).val -
        ((min xi yi).val : Int) * (min xi yi).val + 4 * ((min a c).val : Int) * (min b d).val) ≥
      (2 * (xi.val : Int) * (brPair a b).val - (xi.val : Int) * xi.val + 4 * (a.val : Int) * b.val) +
      (2 * (yi.val : Int) * (brPair c d).val - (yi.val : Int) * yi.val + 4 * (c.val : Int) * d.val) := by
  intro xi yi a b c d
  have hsq : ∀ (u v : Action),
      ((max u v).val : Int) * (max u v).val + ((min u v).val : Int) * (min u v).val =
      (u.val : Int) * u.val + (v.val : Int) * v.val := by decide
  -- Split on `xi ≤ yi` and decide the remaining small inequality on `(xi, yi)` and `(a, b, c, d)`
  have hcross : ∀ (u v : Action) (p q : Action),
      u ≤ v → p ≤ q →
      2 * (v.val : Int) * q + 2 * (u.val : Int) * p ≥
      2 * (u.val : Int) * q + 2 * (v.val : Int) * p := by decide
  have hbr_j : brPair a b ≤ brPair (max a c) (max b d) := by
    have : ∀ (a b c d : Action), brPair a b ≤ brPair (max a c) (max b d) := by decide
    exact this a b c d
  have hbr_j' : brPair c d ≤ brPair (max a c) (max b d) := by
    have : ∀ (a b c d : Action), brPair c d ≤ brPair (max a c) (max b d) := by decide
    exact this a b c d
  have hsq' := hsq xi yi
  by_cases hxy : xi ≤ yi
  · have hmx : max xi yi = yi := by revert hxy; revert xi yi; decide
    have hmn : min xi yi = xi := by revert hxy; revert xi yi; decide
    rw [hmx, hmn]
    have hc := hcross xi yi (brPair c d) (brPair (max a c) (max b d)) hxy hbr_j'
    have ho := brPair_opp_supermod xi a b c d
    omega
  · have hyx : yi ≤ xi := Nat.le_of_not_le hxy
    have hmx : max xi yi = xi := by revert hyx; revert xi yi; decide
    have hmn : min xi yi = yi := by revert hyx; revert xi yi; decide
    rw [hmx, hmn]
    have hc := hcross yi xi (brPair a b) (brPair (max a c) (max b d)) hyx hbr_j
    have ho := brPair_opp_supermod yi a b c d
    omega

/-- Full lattice supermodularity on the entire action space `X`:
    `payoff i (x ∨ y) + payoff i (x ∧ y) ≥ payoff i x + payoff i y` for ALL `x, y`. -/
theorem full_supermodular :
    ∀ (i : Player) (x y : Profile),
      payoff i (pJoin x y) + payoff i (pMeet x y) ≥ payoff i x + payoff i y := by
  intro i x y
  unfold payoff br pJoin pMeet
  dsimp only
  exact full_supermodular_aux (x i) (y i) (x (opp1 i)) (x (opp2 i)) (y (opp1 i)) (y (opp2 i))

/-- Increasing differences in own action and others' actions. -/
theorem increasing_differences :
    ∀ (i : Player) (x y : Profile) (a b : Action),
      pLe x y → a ≤ b →
      payoff i (pUpdate x i b) - payoff i (pUpdate x i a) ≤
      payoff i (pUpdate y i b) - payoff i (pUpdate y i a) := by
  intro i x y a b hxy hab
  have hbr_le : br i x ≤ br i y := by
    unfold br
    exact brPair_mono (x (opp1 i)) (x (opp2 i)) (y (opp1 i)) (y (opp2 i))
      (hxy (opp1 i)) (hxy (opp2 i))
  have ho1 : ∀ (z : Profile) (c : Action), (pUpdate z i c) (opp1 i) = z (opp1 i) := by
    intro z c; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [pUpdate, opp1]
  have ho2 : ∀ (z : Profile) (c : Action), (pUpdate z i c) (opp2 i) = z (opp2 i) := by
    intro z c; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [pUpdate, opp2]
  have hself : ∀ (z : Profile) (c : Action), (pUpdate z i c) i = c := by
    intro z c; simp [pUpdate]
  unfold payoff
  dsimp only
  rw [hself, hself, hself, hself, ho1, ho2, ho1, ho2, ho1, ho2, ho1, ho2,
    br_update_self, br_update_self, br_update_self, br_update_self]
  have haux : ∀ (a b bx by_ : Action), a ≤ b → bx ≤ by_ →
      2 * (b.val : Int) * bx - (b.val : Int) * b.val -
        (2 * (a.val : Int) * bx - (a.val : Int) * a.val) ≤
      2 * (b.val : Int) * by_ - (b.val : Int) * b.val -
        (2 * (a.val : Int) * by_ - (a.val : Int) * a.val) := by
    decide
  have h := haux a b (br i x) (br i y) hab hbr_le
  omega

/-- Unique best response: `br i x` strictly beats every other action `a ≠ br i x`. -/
theorem unique_best_response :
    ∀ (i : Player) (x : Profile) (a : Action),
      a ≠ br i x →
      payoff i (pUpdate x i a) < payoff i (pUpdate x i (br i x)) := by
  intro i x a hne
  have ho1 : ∀ (z : Profile) (c : Action), (pUpdate z i c) (opp1 i) = z (opp1 i) := by
    intro z c; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [pUpdate, opp1]
  have ho2 : ∀ (z : Profile) (c : Action), (pUpdate z i c) (opp2 i) = z (opp2 i) := by
    intro z c; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [pUpdate, opp2]
  have hself : ∀ (z : Profile) (c : Action), (pUpdate z i c) i = c := by
    intro z c; simp [pUpdate]
  unfold payoff
  dsimp only
  rw [hself, hself, ho1, ho2, ho1, ho2, br_update_self, br_update_self]
  have haux : ∀ (a b : Action), a ≠ b →
      2 * (a.val : Int) * b.val - (a.val : Int) * a.val <
      2 * (b.val : Int) * b.val - (b.val : Int) * b.val := by
    decide
  have h := haux a (br i x) hne
  omega

/-- Monotonicity of best responses. -/
theorem br_monotone :
    ∀ (i : Player) (x y : Profile), pLe x y → br i x ≤ br i y := by
  intro i x y hxy
  unfold br
  exact brPair_mono (x (opp1 i)) (x (opp2 i)) (y (opp1 i)) (y (opp2 i))
    (hxy (opp1 i)) (hxy (opp2 i))

/-- `lowEq = (0, 0, 0)` is a pure Nash equilibrium. -/
theorem lowEq_isNE : isNE lowEq := by
  intro i a
  have h : ∀ (i : Player) (a : Action),
      payoff i (pUpdate lowEq i a) ≤ payoff i lowEq := by decide
  exact h i a

/-- `highEq = (2, 2, 2)` is a pure Nash equilibrium. -/
theorem highEq_isNE : isNE highEq := by
  intro i a
  have h : ∀ (i : Player) (a : Action),
      payoff i (pUpdate highEq i a) ≤ payoff i highEq := by decide
  exact h i a

/-- `lowEq ≤ highEq` (they are comparable equilibria). -/
theorem lowEq_le_highEq : pLe lowEq highEq := by
  intro i; revert i; decide

/-- `lowEq ≠ highEq`. -/
theorem lowEq_ne_highEq : lowEq ≠ highEq := by
  intro h
  have h0 := congrFun h 0
  contradiction

/-! ## Key invariants -/

/-- Number of players choosing action `2`. -/
def countTwo (x : Profile) : Nat :=
  (if x 0 = 2 then 1 else 0) + (if x 1 = 2 then 1 else 0) + (if x 2 = 2 then 1 else 0)

/-- Number of players choosing an action `≥ 1`. -/
def countPos (x : Profile) : Nat :=
  (if x 0 ≥ 1 then 1 else 0) + (if x 1 ≥ 1 then 1 else 0) + (if x 2 ≥ 1 then 1 else 0)

/-- Every profile has either at most one `2`, or at least two actions `≥ 1`. -/
theorem profile_split (x : Profile) : countTwo x ≤ 1 ∨ countPos x ≥ 2 := by
  rw [prof_eq_mkProf x]
  have h : ∀ (a b c : Action),
      countTwo (mkProf a b c) ≤ 1 ∨ countPos (mkProf a b c) ≥ 2 := by decide
  exact h (x 0) (x 1) (x 2)

theorem not_countTwo_le_one_highEq : ¬ (countTwo highEq ≤ 1) := by decide
theorem not_countPos_ge_two_lowEq : ¬ (countPos lowEq ≥ 2) := by decide

/-- Monotonicity of `countTwo`: if `x ≤ y` and `countTwo y ≤ 1`, then `countTwo x ≤ 1`. -/
theorem countTwo_le_one_anti (x y : Profile) (hxy : pLe x y) (hy : countTwo y ≤ 1) :
    countTwo x ≤ 1 := by
  have ind : ∀ (u v : Action), u ≤ v → (if u = 2 then 1 else 0) ≤ (if v = 2 then 1 else 0) := by
    decide
  have c0 := ind (x 0) (y 0) (hxy 0)
  have c1 := ind (x 1) (y 1) (hxy 1)
  have c2 := ind (x 2) (y 2) (hxy 2)
  unfold countTwo at hy ⊢; omega

/-- Monotonicity of `countPos`: if `x ≤ y` and `countPos x ≥ 2`, then `countPos y ≥ 2`. -/
theorem countPos_ge_two_mono (x y : Profile) (hxy : pLe x y) (hx : countPos x ≥ 2) :
    countPos y ≥ 2 := by
  have ind : ∀ (u v : Action), u ≤ v → (if u ≥ 1 then 1 else 0) ≤ (if v ≥ 1 then 1 else 0) := by
    decide
  have c0 := ind (x 0) (y 0) (hxy 0)
  have c1 := ind (x 1) (y 1) (hxy 1)
  have c2 := ind (x 2) (y 2) (hxy 2)
  unfold countPos at hx ⊢; omega

/-! ## One-step invariance lemmas (cover ALL readings) -/

/-- Any upward strictly better reply preserves `countTwo x ≤ 1`.
    (Since `br i x = 2` requires both opponents to play `2`, and when `br i x ≤ 1`,
     action `2` never strictly improves over `0` or `1`.) -/
theorem countTwo_preserved_upBetter (x : Profile) (i : Player) (a : Action)
    (hx : countTwo x ≤ 1) (ha : x i < a) (himp : payoff i (pUpdate x i a) > payoff i x) :
    countTwo (pUpdate x i a) ≤ 1 := by
  rw [prof_eq_mkProf x] at hx ha himp ⊢
  have h : ∀ (x0 x1 x2 : Action) (i : Player) (a : Action),
      countTwo (mkProf x0 x1 x2) ≤ 1 → mkProf x0 x1 x2 i < a →
      payoff i (pUpdate (mkProf x0 x1 x2) i a) > payoff i (mkProf x0 x1 x2) →
      countTwo (pUpdate (mkProf x0 x1 x2) i a) ≤ 1 := by decide
  exact h (x 0) (x 1) (x 2) i a hx ha himp

/-- Any downward strictly better reply preserves `countPos x ≥ 2`.
    (When at least two players play `≥ 1`, every player sees at least one opponent `≥ 1`,
     so `br i x ≥ 1`, and action `0` never strictly improves over `1` or `2`.) -/
theorem countPos_preserved_downBetter (x : Profile) (i : Player) (a : Action)
    (hx : countPos x ≥ 2) (ha : a < x i) (himp : payoff i (pUpdate x i a) > payoff i x) :
    countPos (pUpdate x i a) ≥ 2 := by
  rw [prof_eq_mkProf x] at hx ha himp ⊢
  have h : ∀ (x0 x1 x2 : Action) (i : Player) (a : Action),
      countPos (mkProf x0 x1 x2) ≥ 2 → a < mkProf x0 x1 x2 i →
      payoff i (pUpdate (mkProf x0 x1 x2) i a) > payoff i (mkProf x0 x1 x2) →
      countPos (pUpdate (mkProf x0 x1 x2) i a) ≥ 2 := by decide
  exact h (x 0) (x 1) (x 2) i a hx ha himp

/-- Simultaneous upward best-response step preserves `countTwo x ≤ 1`. -/
def simUpStep (x : Profile) : Profile :=
  fun i => if x i < br i x then br i x else x i

/-- Simultaneous downward best-response step preserves `countPos x ≥ 2`. -/
def simDownStep (x : Profile) : Profile :=
  fun i => if br i x < x i then br i x else x i

def simUpIter : Nat → Profile → Profile
  | 0, x => x
  | k + 1, x => simUpIter k (simUpStep x)

def simDownIter : Nat → Profile → Profile
  | 0, x => x
  | k + 1, x => simDownIter k (simDownStep x)

theorem countTwo_preserved_simUp (x : Profile) (hx : countTwo x ≤ 1) :
    countTwo (simUpStep x) ≤ 1 := by
  rw [prof_eq_mkProf x] at hx ⊢
  have h : ∀ (x0 x1 x2 : Action),
      countTwo (mkProf x0 x1 x2) ≤ 1 → countTwo (simUpStep (mkProf x0 x1 x2)) ≤ 1 := by decide
  exact h (x 0) (x 1) (x 2) hx

theorem countPos_preserved_simDown (x : Profile) (hx : countPos x ≥ 2) :
    countPos (simDownStep x) ≥ 2 := by
  rw [prof_eq_mkProf x] at hx ⊢
  have h : ∀ (x0 x1 x2 : Action),
      countPos (mkProf x0 x1 x2) ≥ 2 → countPos (simDownStep (mkProf x0 x1 x2)) ≥ 2 := by decide
  exact h (x 0) (x 1) (x 2) hx

/-! ## Asynchronous reachability relations -/

/-- Reading 2 (most general asynchronous): reflexive-transitive closure of strictly better
    upward replies. Every upward jump to the best response and every single-step upward
    revision toward the best response is a special case of `UpBetter`. -/
inductive UpBetter : Profile → Profile → Prop
  | refl (x : Profile) : UpBetter x x
  | step {x z : Profile} (i : Player) (a : Action)
      (hinc : x i < a)
      (himp : payoff i (pUpdate x i a) > payoff i x)
      (rest : UpBetter (pUpdate x i a) z) : UpBetter x z

/-- Reading 2 dual: reflexive-transitive closure of strictly better downward replies. -/
inductive DownBetter : Profile → Profile → Prop
  | refl (x : Profile) : DownBetter x x
  | step {x z : Profile} (i : Player) (a : Action)
      (hdec : a < x i)
      (himp : payoff i (pUpdate x i a) > payoff i x)
      (rest : DownBetter (pUpdate x i a) z) : DownBetter x z

/-- Reading 1 (literal): reflexive-transitive closure of jumping one player up to `br`. -/
inductive UpBR : Profile → Profile → Prop
  | refl (x : Profile) : UpBR x x
  | step {x z : Profile} (i : Player)
      (hinc : x i < br i x)
      (rest : UpBR (pUpdate x i (br i x)) z) : UpBR x z

/-- Reading 1 dual: reflexive-transitive closure of jumping one player down to `br`. -/
inductive DownBR : Profile → Profile → Prop
  | refl (x : Profile) : DownBR x x
  | step {x z : Profile} (i : Player)
      (hdec : br i x < x i)
      (rest : DownBR (pUpdate x i (br i x)) z) : DownBR x z

/-- Helper: every `br` update strictly improves payoff when `br i x ≠ x i`. -/
theorem br_strictly_improves (i : Player) (x : Profile) (hne : x i ≠ br i x) :
    payoff i (pUpdate x i (br i x)) > payoff i x := by
  have h := unique_best_response i x (x i) hne
  have heq : pUpdate x i (x i) = x := by
    funext k; unfold pUpdate; split <;> rename_i hk
    · subst hk; rfl
    · rfl
  rw [heq] at h
  exact h

/-- `UpBR` implies `UpBetter`. -/
theorem UpBR.toUpBetter {x z : Profile} (h : UpBR x z) : UpBetter x z := by
  induction h with
  | refl x => exact UpBetter.refl x
  | step i hinc _ ih =>
    exact UpBetter.step i (br i _) hinc
      (br_strictly_improves i _ (Fin.ne_of_val_ne (Nat.ne_of_lt hinc))) ih

/-- `DownBR` implies `DownBetter`. -/
theorem DownBR.toDownBetter {x z : Profile} (h : DownBR x z) : DownBetter x z := by
  induction h with
  | refl x => exact DownBetter.refl x
  | step i hdec _ ih =>
    exact DownBetter.step i (br i _) hdec
      (br_strictly_improves i _ (Fin.ne_of_val_ne (Nat.ne_of_gt hdec))) ih

/-- `UpBetter` never decreases coordinates. -/
theorem UpBetter.le {x z : Profile} (h : UpBetter x z) : pLe x z := by
  induction h with
  | refl x => intro i; exact Nat.le_refl _
  | @step x' z' i a hinc _ _ ih =>
    intro k
    have hstep : pLe x' (pUpdate x' i a) := by
      intro j; unfold pUpdate; split <;> rename_i hj
      · subst hj; exact Nat.le_of_lt hinc
      · exact Nat.le_refl _
    exact Nat.le_trans (hstep k) (ih k)

/-- `DownBetter` never increases coordinates. -/
theorem DownBetter.le {x z : Profile} (h : DownBetter x z) : pLe z x := by
  induction h with
  | refl x => intro i; exact Nat.le_refl _
  | @step x' z' i a hdec _ _ ih =>
    intro k
    have hstep : pLe (pUpdate x' i a) x' := by
      intro j; unfold pUpdate; split <;> rename_i hj
      · subst hj; exact Nat.le_of_lt hdec
      · exact Nat.le_refl _
    exact Nat.le_trans (ih k) (hstep k)

theorem UpBetter.preserves_countTwo {x z : Profile} (h : UpBetter x z) (hx : countTwo x ≤ 1) :
    countTwo z ≤ 1 := by
  induction h with
  | refl _ => exact hx
  | step i a hinc himp _ ih => exact ih (countTwo_preserved_upBetter _ i a hx hinc himp)

theorem DownBetter.preserves_countPos {x z : Profile} (h : DownBetter x z) (hx : countPos x ≥ 2) :
    countPos z ≥ 2 := by
  induction h with
  | refl _ => exact hx
  | step i a hdec himp _ ih => exact ih (countPos_preserved_downBetter _ i a hx hdec himp)

theorem simUpIter_preserves_countTwo (k : Nat) (x : Profile) (hx : countTwo x ≤ 1) :
    countTwo (simUpIter k x) ≤ 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (simUpStep x) (countTwo_preserved_simUp x hx)

theorem simDownIter_preserves_countPos (k : Nat) (x : Profile) (hx : countPos x ≥ 2) :
    countPos (simDownIter k x) ≥ 2 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (simDownStep x) (countPos_preserved_simDown x hx)

/-! ## Main refutation theorems -/

/-- Main Theorem (Readings 1 and 2: asynchronous best-response and strictly better replies):
    In this finite symmetric 3-player, 3-action supermodular game with unique best responses,
    `lowEq = (0,0,0)` and `highEq = (2,2,2)` are comparable pure Nash equilibria, yet NO profile `z`
    can reach `lowEq` by contagion down and `highEq` by contagion up (in any revision order). -/
theorem neary_theorem2_false_async_better :
    isNE lowEq ∧ isNE highEq ∧ pLe lowEq highEq ∧ lowEq ≠ highEq ∧
    ¬ ∃ z : Profile, DownBetter z lowEq ∧ UpBetter z highEq := by
  refine ⟨lowEq_isNE, highEq_isNE, lowEq_le_highEq, lowEq_ne_highEq, ?_⟩
  rintro ⟨z, hd, hu⟩
  rcases profile_split z with h2 | hpos
  · exact not_countTwo_le_one_highEq (hu.preserves_countTwo h2)
  · exact not_countPos_ge_two_lowEq (hd.preserves_countPos hpos)

/-- Reading 1 (literal asynchronous jump-to-best-response): no `z` reaches `lowEq` via `DownBR`
    and `highEq` via `UpBR`. -/
theorem neary_theorem2_false_async_br :
    isNE lowEq ∧ isNE highEq ∧ pLe lowEq highEq ∧ lowEq ≠ highEq ∧
    ¬ ∃ z : Profile, DownBR z lowEq ∧ UpBR z highEq := by
  refine ⟨lowEq_isNE, highEq_isNE, lowEq_le_highEq, lowEq_ne_highEq, ?_⟩
  rintro ⟨z, hd, hu⟩
  rcases profile_split z with h2 | hpos
  · exact not_countTwo_le_one_highEq (hu.toUpBetter.preserves_countTwo h2)
  · exact not_countPos_ge_two_lowEq (hd.toDownBetter.preserves_countPos hpos)

/-- Even the weaker equilibrium-envelope statement `J(z) = [lowEq, highEq]_E`
    (i.e. `U(D(z)) = lowEq` and `D(U(z)) = highEq`) fails for every profile `z`
    under both asynchronous jump-to-best-response and strictly better replies. -/
theorem neary_envelope_false_async_better :
    ¬ ∃ (z d u : Profile),
        DownBetter z d ∧ UpBetter z u ∧ UpBetter d lowEq ∧ DownBetter u highEq := by
  rintro ⟨z, d, u, hzd, hzu, hdl, huh⟩
  rcases profile_split z with h2 | hpos
  · have hu2 : countTwo u ≤ 1 := hzu.preserves_countTwo h2
    have hhi2 : countTwo highEq ≤ 1 := countTwo_le_one_anti highEq u huh.le hu2
    exact not_countTwo_le_one_highEq hhi2
  · have hdpos : countPos d ≥ 2 := hzd.preserves_countPos hpos
    have hlopos : countPos lowEq ≥ 2 := countPos_ge_two_mono d lowEq hdl.le hdpos
    exact not_countPos_ge_two_lowEq hlopos

/-- Reading 3 (simultaneous best response): no `z` and iteration counts `k1, k2`
    satisfy `simDownIter k1 z = lowEq` and `simUpIter k2 z = highEq`. -/
theorem neary_theorem2_false_simultaneous :
    ¬ ∃ (z : Profile) (k1 k2 : Nat),
        simDownIter k1 z = lowEq ∧ simUpIter k2 z = highEq := by
  rintro ⟨z, k1, k2, hd, hu⟩
  rcases profile_split z with h2 | hpos
  · have h := simUpIter_preserves_countTwo k2 z h2
    rw [hu] at h
    exact not_countTwo_le_one_highEq h
  · have h := simDownIter_preserves_countPos k1 z hpos
    rw [hd] at h
    exact not_countPos_ge_two_lowEq h

/-- Bundled final statement: the counterexample satisfies full lattice supermodularity,
    increasing differences, strict unique best responses, and refutes Theorem 2 under
    asynchronous best-response, asynchronous strictly better-reply, envelope, and
    simultaneous best-response readings. -/
theorem neary_2026_footnote4_counterexample :
    (∀ i x y, payoff i (pJoin x y) + payoff i (pMeet x y) ≥ payoff i x + payoff i y) ∧
    (∀ i x y a b, pLe x y → a ≤ b →
      payoff i (pUpdate x i b) - payoff i (pUpdate x i a) ≤
      payoff i (pUpdate y i b) - payoff i (pUpdate y i a)) ∧
    (∀ i x a, a ≠ br i x →
      payoff i (pUpdate x i a) < payoff i (pUpdate x i (br i x))) ∧
    isNE lowEq ∧ isNE highEq ∧ pLe lowEq highEq ∧ lowEq ≠ highEq ∧
    (¬ ∃ z, DownBR z lowEq ∧ UpBR z highEq) ∧
    (¬ ∃ z, DownBetter z lowEq ∧ UpBetter z highEq) ∧
    (¬ ∃ z d u, DownBetter z d ∧ UpBetter z u ∧ UpBetter d lowEq ∧ DownBetter u highEq) ∧
    (¬ ∃ z k1 k2, simDownIter k1 z = lowEq ∧ simUpIter k2 z = highEq) :=
  ⟨full_supermodular,
   increasing_differences,
   unique_best_response,
   lowEq_isNE,
   highEq_isNE,
   lowEq_le_highEq,
   lowEq_ne_highEq,
   neary_theorem2_false_async_br.2.2.2.2,
   neary_theorem2_false_async_better.2.2.2.2,
   neary_envelope_false_async_better,
   neary_theorem2_false_simultaneous⟩

#print axioms neary_2026_footnote4_counterexample

end NearyCounterexample
