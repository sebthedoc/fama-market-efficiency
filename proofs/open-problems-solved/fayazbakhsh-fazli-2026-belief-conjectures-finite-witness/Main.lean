import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Counterexample: belief conjectures do not always admit finite witness sets

Reference: Mojtaba FayazBakhsh and MohammadAmin Fazli,
"Who Observes Whom: Network Rationalizability and Its Complexity",
arXiv:2611.20110v1 (15 Nov 2026), Section 8 (Conclusion):
"Second, whether belief conjectures always admit finite witness sets, in contrast
to Theorem 6.2(ii), is open."

Answer: NO. We formalize the 6-player binary-action game `Γ₆` (three core players
`core 0, core 1, core 2` and three referees `ref 0, ref 1, ref 2`) with integer payoffs
in `{-1, 0, 1, 2}`, directed observation network `G` without self-loops, and exact
Definition 2.1 (self-sustaining sets under belief conjectures and under point conjectures).

We prove:
1. `no_self_loops`: the directed observation network `G` has no self-loops.
2. `star_in_point_and_belief`: `σ* = (1/2, 1/2, 1/2, 1, 1, 1)` belongs to a set `S₀` that is
   self-sustaining under point conjectures (hence under belief conjectures), so `σ* ∈ Rᵝ(Γ₆, G)`.
3. `belief_conjectures_not_always_finite`: there exist a finite game (6 players, 2 actions each,
   integer payoffs), a loopless directed observation network, and a profile `σ* ∈ Rᵝ(Γ₆, G)`
   such that every set `T` that is self-sustaining under belief conjectures and contains `σ*`
   is infinite (`¬ T.Finite`).
-/

namespace FayazBakhshFazliCounterexample

/-- The 6 players: three core players `core i` and three referees `ref i` (`i : Fin 3`). -/
inductive Player : Type
  | core (i : Fin 3)
  | ref (i : Fin 3)
  deriving DecidableEq

/-- Directed observation network `G`:
- `core i` observes `core (i + 1)` and `ref i`;
- `ref i` observes `core (i + 1)` and `core (i + 2)`. -/
def observes : Player → Player → Prop
  | .core i, .core j => j = i + 1
  | .core i, .ref j => j = i
  | .ref i, .core j => j = i + 1 ∨ j = i + 2
  | .ref _, .ref _ => False

/-- Closed neighborhood `N̄ᵢ(G) = Nᵢ(G) ∪ {i}`. -/
def inClosedNbhd (p q : Player) : Prop :=
  q = p ∨ observes p q

/-- The observation network `G` has no self-loops. -/
theorem no_self_loops (p : Player) : ¬ observes p p := by
  cases p with
  | core i =>
    simp only [observes]
    intro h
    fin_cases i <;> simp at h
  | ref i =>
    simp only [observes]
    exact id

/-- A mixed strategy profile assigns to each player the probability of playing action `1`. -/
abbrev Profile := Player → ℝ

/-- A profile lies in `Σ = [0, 1]⁶`. -/
def IsValid (ω : Profile) : Prop :=
  ∀ p : Player, 0 ≤ ω p ∧ ω p ≤ 1

/-- Pure payoff function `u_p(a)` for binary action profile `a : Player → Bool`
(`false` = action 0, `true` = action 1). Payoffs are integers in `{-1, 0, 1, 2}`. -/
def payoff (p : Player) (a : Player → Bool) : ℝ :=
  if a p then
    match p with
    | .core i => 2 * (if a (.core (i + 2)) then 1 else 0) - (if a (.core (i + 1)) then 1 else 0)
    | .ref i => 2 * (if a (.core (i + 2)) then 1 else 0) - (if a (.core (i + 1)) then 1 else 0)
  else 0

/-- Expected payoff gain `u_p(1, ω) - u_p(0, ω)` from playing action `1` against profile `ω`. -/
def gain (p : Player) (ω : Profile) : ℝ :=
  match p with
  | .core i => 2 * ω (.core (i + 2)) - ω (.core (i + 1))
  | .ref i => 2 * ω (.core (i + 2)) - ω (.core (i + 1))

/-- Check that `gain` matches the multilinear extension of `payoff` on every pure action
profile `a : Player → Bool`. -/
theorem gain_eq_pure_diff (p : Player) (a : Player → Bool) :
    payoff p (Function.update a p true) - payoff p (Function.update a p false) =
      gain p (fun q => if a q then 1 else 0) := by
  have h1 : ∀ i : Fin 3, i + 1 ≠ i := by intro i; fin_cases i <;> decide
  have h2 : ∀ i : Fin 3, i + 2 ≠ i := by intro i; fin_cases i <;> decide
  cases p with
  | core i =>
    simp [payoff, gain, Function.update, h1 i, h2 i]
  | ref i =>
    simp [payoff, gain]

/-- Fiber `W_p(ω, T) = {ω' ∈ T : ∀ q ∈ N̄_p(G), ω' q = ω q}`. -/
def fiber (p : Player) (ω : Profile) (T : Set Profile) : Set Profile :=
  {ω' ∈ T | ∀ q : Player, inClosedNbhd p q → ω' q = ω q}

/-- A finitely supported belief distribution over `W_p(ω, T)`. -/
structure FiniteBelief (p : Player) (ω : Profile) (T : Set Profile) where
  supp : Finset Profile
  weight : Profile → ℝ
  pos : ∀ ω' ∈ supp, 0 < weight ω'
  sum_one : ∑ ω' ∈ supp, weight ω' = 1
  mem_fiber : ∀ ω' ∈ supp, ω' ∈ fiber p ω T

/-- Expected gain of player `p` from action `1` under finitely supported belief `μ`. -/
def beliefGain (p : Player) (ω : Profile) (T : Set Profile) (μ : FiniteBelief p ω T) : ℝ :=
  ∑ ω' ∈ μ.supp, μ.weight ω' * gain p ω'

/-- Best-response condition (equation (2) of the paper) for binary action sets:
every action in the support of `ω p` maximizes expected payoff under belief `μ`. -/
def IsBR (p : Player) (ω : Profile) (T : Set Profile) (μ : FiniteBelief p ω T) : Prop :=
  (0 < ω p → 0 ≤ beliefGain p ω T μ) ∧
  (ω p < 1 → beliefGain p ω T μ ≤ 0)

/-- Definition 2.1: `T ⊆ Σ` is self-sustaining under belief conjectures. -/
def SelfSustainingBelief (T : Set Profile) : Prop :=
  (∀ ω ∈ T, IsValid ω) ∧
  ∀ ω ∈ T, ∀ p : Player, ∃ μ : FiniteBelief p ω T, IsBR p ω T μ

/-- Definition 2.1: `T ⊆ Σ` is self-sustaining under point conjectures. -/
def SelfSustainingPoint (T : Set Profile) : Prop :=
  (∀ ω ∈ T, IsValid ω) ∧
  ∀ ω ∈ T, ∀ p : Player, ∃ ω' ∈ fiber p ω T,
    (0 < ω p → 0 ≤ gain p ω') ∧ (ω p < 1 → gain p ω' ≤ 0)

/-- Every point-self-sustaining set is belief-self-sustaining (using Dirac distributions). -/
lemma selfSustainingBelief_of_point {T : Set Profile} (h : SelfSustainingPoint T) :
    SelfSustainingBelief T := by
  refine ⟨h.1, ?_⟩
  intro ω hω p
  obtain ⟨ω', hfib, hbr1, hbr0⟩ := h.2 ω hω p
  classical
  refine ⟨⟨{ω'}, fun _ => 1, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx; norm_num
  · simp
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    rwa [hx]
  · simp [IsBR, beliefGain]
    exact ⟨hbr1, hbr0⟩

/-- The distinguished profile `σ* = (1/2, 1/2, 1/2, 1, 1, 1)`. -/
noncomputable def starProfile : Profile
  | .core _ => 1 / 2
  | .ref _ => 1

/-- Explicit witness set `S₀ ⊆ R(Γ₆, G) ⊆ Rᵝ(Γ₆, G)` containing `starProfile`. -/
def witnessSet : Set Profile :=
  {ω | IsValid ω ∧
    (∀ i : Fin 3, 0 < ω (.core i) ∧ ω (.core i) < 1) ∧
    (∀ i : Fin 3, ω (.ref i) = 0 ∨ ω (.ref i) = 1) ∧
    (∀ i : Fin 3, ω (.ref i) = 1 → 0 ≤ 2 * ω (.core (i + 2)) - ω (.core (i + 1))) ∧
    (∀ i : Fin 3, ω (.ref i) = 0 → 2 * ω (.core (i + 2)) - ω (.core (i + 1)) ≤ 0)}

lemma starProfile_mem_witnessSet : starProfile ∈ witnessSet := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p; cases p <;> simp [starProfile]; norm_num
  · intro i; simp [starProfile]; norm_num
  · intro i; right; simp [starProfile]
  · intro i _; simp [starProfile]; norm_num
  · intro i h; simp [starProfile] at h

/-- `witnessSet` is self-sustaining under point conjectures. -/
theorem witnessSet_selfSustainingPoint : SelfSustainingPoint witnessSet := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro ω hω_mem p
  obtain ⟨hval, hcore, href, hpos, hneg⟩ := hω_mem
  cases p with
  | ref i =>
    refine ⟨ω, ⟨⟨hval, hcore, href, hpos, hneg⟩, fun q _ => rfl⟩, ?_, ?_⟩
    · intro h0
      have h1 : ω (.ref i) = 1 := by
        rcases href i with h | h
        · linarith
        · exact h
      exact hpos i h1
    · intro h1
      have h0 : ω (.ref i) = 0 := by
        rcases href i with h | h
        · exact h
        · linarith
      exact hneg i h0
  | core i =>
    let ω' : Profile := fun q =>
      match q with
      | .core j =>
        if j = i + 2 then ω (.core (i + 1)) / 2 else ω (.core j)
      | .ref j =>
        if j = i then ω (.ref i)
        else if 0 ≤ 2 * (if j + 2 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 2))) -
                    (if j + 1 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 1)))
        then 1 else 0
    have hcore' : ∀ j : Fin 3, 0 < ω' (.core j) ∧ ω' (.core j) < 1 := by
      intro j
      dsimp [ω']
      by_cases hj : j = i + 2
      · rw [ite_eq_left hj]
        have := hcore (i + 1)
        constructor <;> linarith
      · rw [ite_eq_right hj]
        exact hcore j
    have href' : ∀ j : Fin 3, ω' (.ref j) = 0 ∨ ω' (.ref j) = 1 := by
      intro j
      dsimp [ω']
      by_cases hj : j = i
      · rw [ite_eq_left hj]; exact href i
      · rw [ite_eq_right hj]
        by_cases hc :
            0 ≤ 2 * (if j + 2 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 2))) -
                (if j + 1 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 1)))
        · rw [ite_eq_left hc]; right; rfl
        · rw [ite_eq_right hc]; left; rfl
    have hval' : IsValid ω' := by
      intro q
      cases q with
      | core j => exact ⟨(hcore' j).1.le, (hcore' j).2.le⟩
      | ref j =>
        rcases href' j with h | h <;> rw [h] <;> constructor <;> norm_num
    have hpos' : ∀ j : Fin 3, ω' (.ref j) = 1 →
        0 ≤ 2 * ω' (.core (j + 2)) - ω' (.core (j + 1)) := by
      intro j hj
      dsimp [ω'] at hj ⊢
      by_cases hji : j = i
      · subst hji
        have h1 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
        simp [h1]; ring_nf; linarith
      · rw [ite_eq_right hji] at hj
        by_cases hc :
            0 ≤ 2 * (if j + 2 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 2))) -
                (if j + 1 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 1)))
        · exact hc
        · rw [ite_eq_right hc] at hj; norm_num at hj
    have hneg' : ∀ j : Fin 3, ω' (.ref j) = 0 →
        2 * ω' (.core (j + 2)) - ω' (.core (j + 1)) ≤ 0 := by
      intro j hj
      dsimp [ω'] at hj ⊢
      by_cases hji : j = i
      · subst hji
        have h1 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
        simp [h1]; ring_nf; linarith
      · rw [ite_eq_right hji] at hj
        by_cases hc :
            0 ≤ 2 * (if j + 2 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 2))) -
                (if j + 1 = i + 2 then ω (.core (i + 1)) / 2 else ω (.core (j + 1)))
        · rw [ite_eq_left hc] at hj; norm_num at hj
        · linarith
    have hmem : ω' ∈ witnessSet := ⟨hval', hcore', href', hpos', hneg'⟩
    have hfib : ω' ∈ fiber (.core i) ω witnessSet := by
      refine ⟨hmem, ?_⟩
      intro q hq
      rcases hq with rfl | hobs
      · have hne : i ≠ i + 2 := by fin_cases i <;> decide
        simp [ω', hne]
      · cases q with
        | core j =>
          simp only [observes] at hobs
          subst hobs
          have hne : i + 1 ≠ i + 2 := by fin_cases i <;> decide
          simp [ω', hne]
        | ref j =>
          simp only [observes] at hobs
          subst hobs
          simp [ω']
    have hgain0 : gain (.core i) ω' = 0 := by
      have hne : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      simp [gain, ω', hne]
      ring
    refine ⟨ω', hfib, ?_, ?_⟩
    · intro _; linarith
    · intro _; linarith

/-- `starProfile` is in `Rᵝ(Γ₆, G)` (it belongs to a belief-self-sustaining set). -/
theorem starProfile_in_Rbeta :
    ∃ S : Set Profile, SelfSustainingBelief S ∧ starProfile ∈ S :=
  ⟨witnessSet, selfSustainingBelief_of_point witnessSet_selfSustainingPoint,
    starProfile_mem_witnessSet⟩

/-- For any referee `ref i`, its gain under any belief on its fiber is constant and equals
`gain (ref i) ω`. -/
lemma ref_beliefGain_eq {T : Set Profile} {ω : Profile} {i : Fin 3}
    (μ : FiniteBelief (.ref i) ω T) :
    beliefGain (.ref i) ω T μ = 2 * ω (.core (i + 2)) - ω (.core (i + 1)) := by
  unfold beliefGain
  have hconst : ∀ ω' ∈ μ.supp,
      μ.weight ω' * gain (.ref i) ω' =
        μ.weight ω' * (2 * ω (.core (i + 2)) - ω (.core (i + 1))) := by
    intro ω' hω'
    have hfib := (μ.mem_fiber ω' hω').2
    have h1 : ω' (.core (i + 1)) = ω (.core (i + 1)) :=
      hfib (.core (i + 1)) (Or.inr (Or.inl rfl))
    have h2 : ω' (.core (i + 2)) = ω (.core (i + 2)) :=
      hfib (.core (i + 2)) (Or.inr (Or.inr rfl))
    simp [gain, h1, h2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, μ.sum_one, one_mul]

/-- Key collapse lemma: in any belief-self-sustaining set `T`, the referee `ref i` forces
every atom of player `core i`'s justifying belief to hit the exact midpoint
`ω' (core (i + 2)) = ω (core (i + 1)) / 2`. -/
lemma core_step_halving {T : Set Profile} (hT : SelfSustainingBelief T)
    {ω : Profile} (hω : ω ∈ T) (hcore : ∀ j : Fin 3, 0 < ω (.core j) ∧ ω (.core j) < 1)
    (i : Fin 3) :
    ∃ ω' ∈ T,
      (∀ j : Fin 3, 0 < ω' (.core j) ∧ ω' (.core j) < 1) ∧
      ω' (.core (i + 2)) = ω (.core (i + 1)) / 2 := by
  obtain ⟨μ, hbr1, hbr0⟩ := hT.2 ω hω (.core i)
  have hsum0 : ∑ ω' ∈ μ.supp, μ.weight ω' * (2 * ω' (.core (i + 2)) - ω (.core (i + 1))) = 0 := by
    have h0 : beliefGain (.core i) ω T μ = 0 :=
      le_antisymm (hbr0 (hcore i).2) (hbr1 (hcore i).1)
    unfold beliefGain at h0
    have hrew : ∀ ω' ∈ μ.supp,
        μ.weight ω' * gain (.core i) ω' =
          μ.weight ω' * (2 * ω' (.core (i + 2)) - ω (.core (i + 1))) := by
      intro ω' hω'
      have h1 : ω' (.core (i + 1)) = ω (.core (i + 1)) :=
        (μ.mem_fiber ω' hω').2 (.core (i + 1)) (Or.inr rfl)
      simp [gain, h1]
    rwa [Finset.sum_congr rfl hrew] at h0
  have hne_supp : μ.supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := μ.sum_one
    rw [hempty, Finset.sum_empty] at hsum
    norm_num at hsum
  have hsign : ∀ ω' ∈ μ.supp,
      (ω (.ref i) = 0 → 2 * ω' (.core (i + 2)) - ω (.core (i + 1)) ≤ 0) ∧
      (ω (.ref i) = 1 → 0 ≤ 2 * ω' (.core (i + 2)) - ω (.core (i + 1))) ∧
      (0 < ω (.ref i) ∧ ω (.ref i) < 1 → 2 * ω' (.core (i + 2)) - ω (.core (i + 1)) = 0) := by
    intro ω' hω'
    have hmem' : ω' ∈ T := (μ.mem_fiber ω' hω').1
    have hr : ω' (.ref i) = ω (.ref i) := (μ.mem_fiber ω' hω').2 (.ref i) (Or.inr rfl)
    have h1 : ω' (.core (i + 1)) = ω (.core (i + 1)) :=
      (μ.mem_fiber ω' hω').2 (.core (i + 1)) (Or.inr rfl)
    obtain ⟨ν, hν1, hν0⟩ := hT.2 ω' hmem' (.ref i)
    rw [ref_beliefGain_eq ν, h1] at hν1 hν0
    rw [hr] at hν1 hν0
    refine ⟨?_, ?_, ?_⟩
    · intro h0; exact hν0 (by linarith)
    · intro h1r; exact hν1 (by linarith)
    · intro ⟨hpos, hlt⟩; exact le_antisymm (hν0 hlt) (hν1 hpos)
  have hall_eq : ∀ ω' ∈ μ.supp, 2 * ω' (.core (i + 2)) - ω (.core (i + 1)) = 0 := by
    have hval_r := hT.1 ω hω (.ref i)
    by_cases h0 : ω (.ref i) = 0
    · intro ω' hω'
      have hterm_le : ∀ x ∈ μ.supp,
          μ.weight x * (2 * x (.core (i + 2)) - ω (.core (i + 1))) ≤ 0 := fun x hx =>
        mul_nonpos_of_nonneg_of_nonpos (μ.pos x hx).le ((hsign x hx).1 h0)
      have hzero_term : μ.weight ω' * (2 * ω' (.core (i + 2)) - ω (.core (i + 1))) = 0 := by
        have h := Finset.sum_eq_zero_iff_of_nonpos hterm_le
        exact (h.mp hsum0) ω' hω'
      exact (mul_eq_zero.mp hzero_term).resolve_left (μ.pos ω' hω').ne'
    · by_cases h1 : ω (.ref i) = 1
      · intro ω' hω'
        have hterm_ge : ∀ x ∈ μ.supp,
            0 ≤ μ.weight x * (2 * x (.core (i + 2)) - ω (.core (i + 1))) := fun x hx =>
          mul_nonneg (μ.pos x hx).le ((hsign x hx).2.1 h1)
        have hzero_term : μ.weight ω' * (2 * ω' (.core (i + 2)) - ω (.core (i + 1))) = 0 := by
          have h := Finset.sum_eq_zero_iff_of_nonneg hterm_ge
          exact (h.mp hsum0) ω' hω'
        exact (mul_eq_zero.mp hzero_term).resolve_left (μ.pos ω' hω').ne'
      · intro ω' hω'
        exact (hsign ω' hω').2.2
          ⟨lt_of_le_of_ne hval_r.1 (Ne.symm h0), lt_of_le_of_ne hval_r.2 h1⟩
  obtain ⟨ω', hω'⟩ := hne_supp
  have hmem' : ω' ∈ T := (μ.mem_fiber ω' hω').1
  have hmid : ω' (.core (i + 2)) = ω (.core (i + 1)) / 2 := by
    linarith [hall_eq ω' hω']
  have hcore' : ∀ j : Fin 3, 0 < ω' (.core j) ∧ ω' (.core j) < 1 := by
    intro j
    by_cases hj1 : j = i
    · rw [hj1, (μ.mem_fiber ω' hω').2 (.core i) (Or.inl rfl)]
      exact hcore i
    · by_cases hj2 : j = i + 1
      · rw [hj2, (μ.mem_fiber ω' hω').2 (.core (i + 1)) (Or.inr rfl)]
        exact hcore (i + 1)
      · have hj3 : j = i + 2 := by
          fin_cases i <;> fin_cases j <;> simp_all
        rw [hj3, hmid]
        have := hcore (i + 1)
        constructor <;> linarith
  exact ⟨ω', hmem', hcore', hmid⟩

/-- Cyclic index `k_r = r mod 3`. -/
def kIdx (r : ℕ) : Fin 3 :=
  ⟨r % 3, Nat.mod_lt r (by decide)⟩

lemma kIdx_succ_add_one (r : ℕ) : kIdx (r + 1) + 1 = kIdx r + 2 := by
  ext
  change ((r + 1) % 3 + 1) % 3 = (r % 3 + 2) % 3
  omega

/-- Every belief-self-sustaining set containing `starProfile` is infinite. -/
theorem every_belief_witness_infinite {T : Set Profile}
    (hT : SelfSustainingBelief T) (hstar : starProfile ∈ T) :
    ¬ T.Finite := by
  have hstep : ∀ r : ℕ, ∀ ω ∈ T,
      (∀ j : Fin 3, 0 < ω (.core j) ∧ ω (.core j) < 1) →
      ω (.core (kIdx r + 1)) = (1 / 2 : ℝ) ^ (r + 1) →
      ∃ ω' ∈ T,
        (∀ j : Fin 3, 0 < ω' (.core j) ∧ ω' (.core j) < 1) ∧
        ω' (.core (kIdx (r + 1) + 1)) = (1 / 2 : ℝ) ^ (r + 2) := by
    intro r ω hω hcore heq
    obtain ⟨ω', hω', hcore', hmid⟩ := core_step_halving hT hω hcore (kIdx r)
    refine ⟨ω', hω', hcore', ?_⟩
    rw [kIdx_succ_add_one r, hmid, heq]
    ring
  have hseq : ∀ r : ℕ, ∃ ω ∈ T,
      (∀ j : Fin 3, 0 < ω (.core j) ∧ ω (.core j) < 1) ∧
      ω (.core (kIdx r + 1)) = (1 / 2 : ℝ) ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      refine ⟨starProfile, hstar, ?_, ?_⟩
      · intro j; simp [starProfile]; norm_num
      · simp [starProfile]
    | succ r ih =>
      obtain ⟨ω, hω, hcore, heq⟩ := ih
      exact hstep r ω hω hcore heq
  choose f hf_mem _hf_core hf_val using hseq
  have hinj : Function.Injective (fun m : ℕ => f (3 * m)) := by
    intro m₁ m₂ heq
    have h1 : f (3 * m₁) (.core 1) = (1 / 2 : ℝ) ^ (3 * m₁ + 1) := by
      have hk : kIdx (3 * m₁) + 1 = (1 : Fin 3) := by
        ext; change ((3 * m₁) % 3 + 1) % 3 = 1; omega
      simpa [hk] using hf_val (3 * m₁)
    have h2 : f (3 * m₂) (.core 1) = (1 / 2 : ℝ) ^ (3 * m₂ + 1) := by
      have hk : kIdx (3 * m₂) + 1 = (1 : Fin 3) := by
        ext; change ((3 * m₂) % 3 + 1) % 3 = 1; omega
      simpa [hk] using hf_val (3 * m₂)
    have hpow : (1 / 2 : ℝ) ^ (3 * m₁ + 1) = (1 / 2 : ℝ) ^ (3 * m₂ + 1) := by
      have hc : f (3 * m₁) (.core 1) = f (3 * m₂) (.core 1) := congrFun heq (.core 1)
      linarith [h1, h2, hc]
    have hanti : StrictAnti (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      strictAnti_nat_of_succ_lt (fun n => by
        rw [pow_succ]
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        linarith)
    have hnat : 3 * m₁ + 1 = 3 * m₂ + 1 := hanti.injective hpow
    omega
  intro hfin
  have hinf : Set.Infinite (Set.range (fun m : ℕ => f (3 * m))) :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun m : ℕ => f (3 * m)) ⊆ T := by
    rintro _ ⟨m, rfl⟩
    exact hf_mem (3 * m)
  exact hinf (hfin.subset hsub)

/-- Final answer to Section 8, Question 2 of FayazBakhsh and Fazli (arXiv:2611.20110v1):
there exist a finite game (6 players, binary actions, integer payoffs), a loopless directed
observation network, and a profile `σ* ∈ Rᵝ(Γ₆, G)` admitting no finite belief-self-sustaining
witness set. -/
theorem belief_conjectures_not_always_finite :
    (∀ p : Player, ¬ observes p p) ∧
    (∃ S : Set Profile, SelfSustainingBelief S ∧ starProfile ∈ S) ∧
    (∀ T : Set Profile, SelfSustainingBelief T → starProfile ∈ T → ¬ T.Finite) :=
  ⟨no_self_loops, starProfile_in_Rbeta, fun _ hT hs => every_belief_witness_infinite hT hs⟩

#print axioms no_self_loops
#print axioms gain_eq_pure_diff
#print axioms starProfile_in_Rbeta
#print axioms every_belief_witness_infinite
#print axioms belief_conjectures_not_always_finite

end FayazBakhshFazliCounterexample
