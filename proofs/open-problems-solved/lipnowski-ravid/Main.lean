/-
Lipnowski and Ravid, "Cheap Talk with Transparent Motives", Econometrica 88(4), 2020,
Online Supplement C.2.3, p. 6: "any S equilibrium payoff is attainable in an equilibrium in which S
recommends pure actions that are followed with positive probability. Whether this result holds in general
for payoff pairs is an open question."
Answer: no. An example with 6 states and 5 actions. The theorem to read is `PureRec.answer_any` at the end.
-/
import Mathlib

open Finset

namespace PureRec

/-- States: an edge of the complete bipartite graph K_{2,3}. -/
abbrev Θ := Fin 2 × Fin 3
/-- Actions: two "high" actions and three "low" actions. -/
abbrev A := Fin 2 ⊕ Fin 3

/-- Sender payoff: depends on the action only. -/
def uS : A → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- Receiver payoff: 1 if the action is an end of the state's edge, else 0. -/
def uR : A → Θ → ℝ := fun a θ =>
  Sum.elim (fun i => if θ.1 = i then 1 else 0) (fun j => if θ.2 = j then 1 else 0) a

/-- Uniform full-support prior. -/
noncomputable def μ₀ : Θ → ℝ := fun _ => 1 / 6

/-- A probability vector on a finite type. -/
def IsDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

variable {M : Type*} [Fintype M]

/-- Sender's continuation value of message `m`. -/
def valS (ρ : M → A → ℝ) (m : M) : ℝ := ∑ a, ρ m a * uS a

/-- Ex ante sender payoff. -/
noncomputable def payS (σ : Θ → M → ℝ) (ρ : M → A → ℝ) : ℝ :=
  ∑ θ, ∑ m, μ₀ θ * σ θ m * valS ρ m

/-- Ex ante receiver payoff. -/
noncomputable def payR (σ : Θ → M → ℝ) (ρ : M → A → ℝ) : ℝ :=
  ∑ θ, ∑ m, μ₀ θ * σ θ m * ∑ a, ρ m a * uR a θ

/-- Perfect Bayesian equilibrium of the one-shot cheap-talk game (finite messages):
strategies, beliefs, Bayes' rule, and the two incentive conditions. -/
structure IsEquilibrium (σ : Θ → M → ℝ) (ρ : M → A → ℝ) (β : M → Θ → ℝ) : Prop where
  distσ : ∀ θ, IsDist (σ θ)
  distρ : ∀ m, IsDist (ρ m)
  distβ : ∀ m, IsDist (β m)
  bayes : ∀ m θ, β m θ * (∑ θ', μ₀ θ' * σ θ' m) = μ₀ θ * σ θ m
  receiver : ∀ m a, 0 < ρ m a → ∀ b, ∑ θ, β m θ * uR b θ ≤ ∑ θ, β m θ * uR a θ
  sender : ∀ θ m, 0 < σ θ m → ∀ m', valS ρ m' ≤ valS ρ m

/-! ### The pair (0, 1) is an equilibrium payoff pair -/

noncomputable def half : Θ → A → ℝ := fun θ a =>
  Sum.elim (fun i => if θ.1 = i then 1/2 else 0) (fun j => if θ.2 = j then 1/2 else 0) a

noncomputable def pointMass (θ : Θ) : Θ → ℝ := fun θ' => if θ' = θ then 1 else 0

lemma half_dist (θ : Θ) : IsDist (half θ) := by
  refine ⟨fun a => ?_, ?_⟩
  · rcases a with i | j <;> simp [half] <;> split_ifs <;> norm_num
  · simp [half, Fintype.sum_sum_type]; norm_num

lemma pointMass_dist (θ : Θ) : IsDist (pointMass θ) := by
  refine ⟨fun a => ?_, ?_⟩
  · simp only [pointMass]; split_ifs <;> norm_num
  · simp [pointMass]

lemma valS_half (θ : Θ) : valS half θ = 0 := by
  simp [valS, half, uS, Fintype.sum_sum_type]

lemma exp_pointMass (θ : Θ) (b : A) : ∑ θ', pointMass θ θ' * uR b θ' = uR b θ := by
  simp [pointMass]

lemma uR_le_one (b : A) (θ : Θ) : uR b θ ≤ 1 := by
  rcases b with i | j <;> simp [uR] <;> split_ifs <;> norm_num

lemma uR_nonneg (b : A) (θ : Θ) : 0 ≤ uR b θ := by
  rcases b with i | j <;> simp [uR] <;> split_ifs <;> norm_num

lemma uR_of_half (θ : Θ) (a : A) (h : 0 < half θ a) : uR a θ = 1 := by
  rcases a with i | j
  · simp only [half, Sum.elim_inl] at h; simp only [uR, Sum.elim_inl]
    split_ifs at h ⊢ <;> simp_all
  · simp only [half, Sum.elim_inr] at h; simp only [uR, Sum.elim_inr]
    split_ifs at h ⊢ <;> simp_all

/-- Full revelation, receiver mixes half and half. -/
theorem full_revelation_isEquilibrium :
    IsEquilibrium (M := Θ) pointMass half pointMass where
  distσ := pointMass_dist
  distρ := half_dist
  distβ := pointMass_dist
  bayes m θ := by
    have h : (∑ θ', μ₀ θ' * pointMass θ' m) = 1/6 := by
      simp only [pointMass, μ₀, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp
    rw [h]
    by_cases e : θ = m
    · subst e; simp [pointMass, μ₀]
    · simp [pointMass, μ₀, e, Ne.symm e]
  receiver m a h b := by
    rw [exp_pointMass, exp_pointMass, uR_of_half m a h]; exact uR_le_one b m
  sender θ m _ m' := by rw [valS_half, valS_half]

theorem full_revelation_payoffs :
    payS (M := Θ) pointMass half = 0 ∧ payR (M := Θ) pointMass half = 1 := by
  refine ⟨?_, ?_⟩
  · simp [payS, valS_half]
  · have key : ∀ θ : Θ, ∑ a, half θ a * uR a θ = 1 := by
      intro θ
      have : ∀ a, half θ a * uR a θ = half θ a := by
        intro a
        rcases (half_dist θ).1 a |>.lt_or_eq with h | h
        · rw [uR_of_half θ a h, mul_one]
        · rw [← h, zero_mul]
      simp only [this]; exact (half_dist θ).2
    have inner : ∀ θ : Θ, (∑ m, μ₀ θ * pointMass θ m * ∑ a, half m a * uR a θ) = 1/6 := by
      intro θ
      rw [Finset.sum_eq_single θ]
      · rw [key]; simp [μ₀, pointMass]
      · intro m _ hm; simp [pointMass, hm]
      · simp
    simp only [payR, inner]; simp

/-- After full revelation the receiver gets 1 in every state. -/
lemma full_revelation_value (θ : Θ) : ∑ a, half θ a * uR a θ = 1 := by
  have : ∀ a, half θ a * uR a θ = half θ a := by
    intro a
    rcases (half_dist θ).1 a |>.lt_or_eq with h | h
    · rw [uR_of_half θ a h, mul_one]
    · rw [← h, zero_mul]
  simp only [this]; exact (half_dist θ).2

/-- The same pair for every finite message set `M` with room for the states (messages nobody sends are
answered like one that is sent). -/
theorem pair_is_equilibrium_payoff [DecidableEq M] (e : Θ → M) (he : Function.Injective e) :
    ∃ (σ : Θ → M → ℝ) (ρ : M → A → ℝ) (β : M → Θ → ℝ),
      IsEquilibrium σ ρ β ∧ payS σ ρ = 0 ∧ payR σ ρ = 1 := by
  set g : M → Θ := Function.invFun e with hg
  have ge : ∀ θ, g (e θ) = θ := Function.leftInverse_invFun he
  have val0 : ∀ m, valS (fun m => half (g m)) m = 0 := fun m => valS_half (g m)
  refine ⟨fun θ m => if m = e θ then 1 else 0, fun m => half (g m), fun m => pointMass (g m),
    ⟨fun θ => ⟨fun m => by dsimp only; split_ifs <;> norm_num, by simp⟩, fun m => half_dist _,
      fun m => pointMass_dist _, fun m θ => ?_, fun m a h b => ?_, fun θ m _ m' => ?_⟩, ?_, ?_⟩
  · by_cases hm : ∃ θ₁, m = e θ₁
    · obtain ⟨θ₁, rfl⟩ := hm
      have h1 : (∑ θ', μ₀ θ' * (if e θ₁ = e θ' then (1:ℝ) else 0)) = 1/6 := by
        simp only [he.eq_iff, μ₀, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp
      rw [h1, ge]
      by_cases h2 : θ = θ₁
      · subst h2; simp [pointMass, μ₀]
      · simp [pointMass, μ₀, h2, he.eq_iff, Ne.symm h2]
    · have h1 : ∀ θ', (if m = e θ' then (1:ℝ) else 0) = 0 := fun θ' =>
        by rw [ite_eq_right_iff]; exact fun h => absurd ⟨θ', h⟩ hm
      simp [h1]
  · rw [exp_pointMass, exp_pointMass, uR_of_half _ a h]; exact uR_le_one b _
  · rw [val0, val0]
  · simp only [payS, val0, mul_zero, Finset.sum_const_zero]
  · have inner : ∀ θ : Θ, (∑ m, μ₀ θ * (if m = e θ then (1:ℝ) else 0)
        * ∑ a, half (g m) a * uR a θ) = 1/6 := by
      intro θ
      rw [Finset.sum_eq_single (e θ)]
      · have := full_revelation_value θ
        rw [ge, this]; simp [μ₀]
      · intro m _ hm; simp [hm]
      · simp
    simp only [payR, inner]; simp

/-! ### No equilibrium with pure-action recommendations attains (0, 1) -/

/-- Two different states share at most one of their good actions. -/
lemma common_unique (θ θ' : Θ) (hne : θ ≠ θ') (a b : A)
    (ha : uR a θ = 1) (ha' : uR a θ' = 1) (hb : uR b θ = 1) (hb' : uR b θ' = 1) : a = b := by
  have key : ∀ (x : Θ) (c : A), uR c x = 1 → c = Sum.inl x.1 ∨ c = Sum.inr x.2 := by
    intro x c hc
    rcases c with i | j
    · simp only [uR, Sum.elim_inl] at hc
      split_ifs at hc with h
      · exact Or.inl (by rw [h])
      · norm_num at hc
    · simp only [uR, Sum.elim_inr] at hc
      split_ifs at hc with h
      · exact Or.inr (by rw [h])
      · norm_num at hc
  obtain ⟨i, j⟩ := θ
  obtain ⟨k, l⟩ := θ'
  rcases key _ _ ha with rfl | rfl <;> rcases key _ _ hb with rfl | rfl <;>
    simp_all [uR, Prod.ext_iff]

/-- With messages = actions (so at most 5 messages), no strategies in which all messages
sent on path give the sender the same value yield the payoff pair (0, 1).
The receiver's incentive condition and `0 < ρ a a` are not even needed. -/
theorem no_pure_recommendation
    (σ : Θ → A → ℝ) (ρ : A → A → ℝ)
    (hσ : ∀ θ, IsDist (σ θ)) (hρ : ∀ m, IsDist (ρ m))
    (hS : ∀ θ m θ' m', 0 < σ θ m → 0 < σ θ' m' → valS ρ m = valS ρ m')
    (hs : payS σ ρ = 0) (hr : payR σ ρ = 1) : False := by
  -- every state sends some message
  have ex : ∀ θ, ∃ m, 0 < σ θ m := by
    intro θ
    by_contra h
    push Not at h
    have h0 : ∑ m, σ θ m = 0 :=
      Finset.sum_eq_zero fun m _ => le_antisymm (h m) ((hσ θ).1 m)
    rw [(hσ θ).2] at h0; norm_num at h0
  choose f hf using ex
  -- the common value of on-path messages is 0
  have hv : ∀ θ m, 0 < σ θ m → valS ρ m = 0 := by
    intro θ m hm
    have e : payS σ ρ = valS ρ m := by
      have : ∀ θ' m', μ₀ θ' * σ θ' m' * valS ρ m' = μ₀ θ' * σ θ' m' * valS ρ m := by
        intro θ' m'
        rcases ((hσ θ').1 m').lt_or_eq with h | h
        · rw [hS θ' m' θ m h hm]
        · rw [← h]; simp
      have inner : ∀ θ' : Θ, (∑ m', μ₀ θ' * σ θ' m' * valS ρ m) = 1/6 * valS ρ m := by
        intro θ'
        rw [← Finset.sum_mul, ← Finset.mul_sum, (hσ θ').2]; simp [μ₀]
      simp only [payS, this, inner]
      simp
    rw [← e, hs]
  -- receiver payoff 1 forces every action played on path to be good
  have bound : ∀ θ m, ∑ a, ρ m a * uR a θ ≤ 1 := by
    intro θ m
    calc ∑ a, ρ m a * uR a θ ≤ ∑ a, ρ m a :=
          Finset.sum_le_sum fun a _ => mul_le_of_le_one_right ((hρ m).1 a) (uR_le_one a θ)
      _ = 1 := (hρ m).2
  have gap : ∑ θ, ∑ m, μ₀ θ * σ θ m * (1 - ∑ a, ρ m a * uR a θ) = 0 := by
    have tot : ∑ θ, ∑ m, μ₀ θ * σ θ m = 1 := by
      have : ∀ θ, ∑ m, μ₀ θ * σ θ m = 1/6 := by
        intro θ; rw [← Finset.mul_sum, (hσ θ).2]; simp [μ₀]
      simp only [this]; simp
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [tot]
    change 1 - payR σ ρ = 0
    rw [hr]; ring
  have nn : ∀ θ m, 0 ≤ μ₀ θ * σ θ m * (1 - ∑ a, ρ m a * uR a θ) := by
    intro θ m
    refine mul_nonneg (mul_nonneg (by norm_num [μ₀]) ((hσ θ).1 m)) ?_
    linarith [bound θ m]
  have good : ∀ θ a, 0 < ρ (f θ) a → uR a θ = 1 := by
    intro θ a ha
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun θ _ => Finset.sum_nonneg fun m _ => nn θ m)).1 gap θ (mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => nn θ m)).1 h1 (f θ) (mem_univ _)
    have pos : 0 < μ₀ θ * σ θ (f θ) := mul_pos (by norm_num [μ₀]) (hf θ)
    have h3 : ∑ b, ρ (f θ) b * uR b θ = 1 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (ne_of_gt pos)
      · linarith
    have h4 : ∑ b, ρ (f θ) b * (1 - uR b θ) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (hρ (f θ)).2, h3, sub_self]
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg ((hρ (f θ)).1 b) (by linarith [uR_le_one b θ])).1 h4 a (mem_univ _)
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h (ne_of_gt ha)
    · linarith
  -- 6 states, 5 messages: two states share a message
  obtain ⟨θ, θ', hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  -- that message is then answered by a single action, whose sender value is ±1, not 0
  have hex : ∃ a, 0 < ρ (f θ) a := by
    by_contra h
    push Not at h
    have h0 : ∑ a, ρ (f θ) a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (h a) ((hρ (f θ)).1 a)
    rw [(hρ (f θ)).2] at h0; norm_num at h0
  obtain ⟨a, ha⟩ := hex
  have only : ∀ b, b ≠ a → ρ (f θ) b = 0 := by
    intro b hb
    rcases ((hρ (f θ)).1 b).lt_or_eq with h | h
    · exact absurd (common_unique θ θ' hne b a (good θ b h) (good θ' b (heq ▸ h))
        (good θ a ha) (good θ' a (heq ▸ ha))) hb
    · exact h.symm
  have one : ρ (f θ) a = 1 := by
    rw [← (hρ (f θ)).2]; exact (Finset.sum_eq_single a (fun b _ h => only b h) (by simp)).symm
  have val : valS ρ (f θ) = uS a := by
    unfold valS
    rw [Finset.sum_eq_single a (fun b _ h => by rw [only b h, zero_mul]) (by simp), one, one_mul]
  have z := hv θ (f θ) (hf θ)
  rw [val] at z
  rcases a with i | j <;> norm_num [uS] at z

/-- The same, for any equilibrium whose message space is the action set. -/
theorem no_pure_recommendation_equilibrium
    (σ : Θ → A → ℝ) (ρ : A → A → ℝ) (β : A → Θ → ℝ) (h : IsEquilibrium σ ρ β) :
    ¬ (payS σ ρ = 0 ∧ payR σ ρ = 1) := fun ⟨hs, hr⟩ =>
  no_pure_recommendation σ ρ h.distσ h.distρ
    (fun θ m θ' m' hm hm' => le_antisymm (h.sender θ' m' hm' m) (h.sender θ m hm m'))
    hs hr

/-- **Answer to the question.** Let `M` be any finite message set that contains the actions and has room
for the six states. The pair (0, 1) is an equilibrium payoff pair, but in no equilibrium that gives this
pair are all messages sent actions. So for pairs of payoffs, recommending pure actions loses something,
whether or not the recommendations are followed with positive probability. -/
theorem answer [DecidableEq M] (act : A → M) (hact : Function.Injective act)
    (e : Θ → M) (he : Function.Injective e) :
    (∃ (σ : Θ → M → ℝ) (ρ : M → A → ℝ) (β : M → Θ → ℝ),
      IsEquilibrium σ ρ β ∧ payS σ ρ = 0 ∧ payR σ ρ = 1) ∧
    ¬ ∃ (σ : Θ → M → ℝ) (ρ : M → A → ℝ) (β : M → Θ → ℝ),
      IsEquilibrium σ ρ β ∧ payS σ ρ = 0 ∧ payR σ ρ = 1 ∧
      ∀ θ m, 0 < σ θ m → ∃ a, m = act a := by
  refine ⟨pair_is_equilibrium_payoff e he, ?_⟩
  rintro ⟨σ, ρ, β, h, hs, hr, hsupp⟩
  have z : ∀ θ m, m ∉ Set.range act → σ θ m = 0 := fun θ m hm => by
    by_contra h0
    obtain ⟨a, ha⟩ := hsupp θ m (lt_of_le_of_ne ((h.distσ θ).1 m) (Ne.symm h0))
    exact hm ⟨a, ha.symm⟩
  have red : ∀ (θ : Θ) (F : M → ℝ), (∀ m, m ∉ Set.range act → F m = 0) →
      ∑ a, F (act a) = ∑ m, F m := fun θ F hF =>
    Fintype.sum_of_injective act hact _ F hF (fun _ => rfl)
  refine no_pure_recommendation (fun θ a => σ θ (act a)) (fun a => ρ (act a))
    (fun θ => ⟨fun a => (h.distσ θ).1 _, by rw [red θ (σ θ) (z θ)]; exact (h.distσ θ).2⟩)
    (fun a => h.distρ _)
    (fun θ m θ' m' hm hm' => le_antisymm (h.sender θ' _ hm' _) (h.sender θ _ hm _)) ?_ ?_
  · rw [← hs]; unfold payS
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact red θ (fun m => μ₀ θ * σ θ m * valS ρ m) (fun m hm => by simp [z θ m hm])
  · rw [← hr]; unfold payR
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact red θ (fun m => μ₀ θ * σ θ m * ∑ a, ρ m a * uR a θ) (fun m hm => by simp [z θ m hm])

/-! ### The same for every message space, also an infinite one

In print the message space contains all mixtures of actions and all beliefs, so it is infinite. Strategies of
the sender are written here as finitely supported weights on an arbitrary type `N`. Nothing is lost for the
question: the equilibrium found uses six messages, and a strategy whose messages are all actions has at most five. -/

/-- Perfect Bayesian equilibrium with any message space `N`; each state sends finitely many messages. -/
structure IsEquilibriumAny {N : Type*} (σ : Θ → N →₀ ℝ) (ρ : N → A → ℝ) (β : N → Θ → ℝ) : Prop where
  nonnegσ : ∀ θ m, 0 ≤ σ θ m
  sumσ : ∀ θ, ∑ m ∈ (σ θ).support, σ θ m = 1
  distρ : ∀ m, IsDist (ρ m)
  distβ : ∀ m, IsDist (β m)
  bayes : ∀ m θ, β m θ * (∑ θ', μ₀ θ' * σ θ' m) = μ₀ θ * σ θ m
  receiver : ∀ m a, 0 < ρ m a → ∀ b, ∑ θ, β m θ * uR b θ ≤ ∑ θ, β m θ * uR a θ
  sender : ∀ θ m, 0 < σ θ m → ∀ m', ∑ a, ρ m' a * uS a ≤ ∑ a, ρ m a * uS a

/-- Ex ante sender payoff, any message space. -/
noncomputable def payS' {N : Type*} (σ : Θ → N →₀ ℝ) (ρ : N → A → ℝ) : ℝ :=
  ∑ θ, ∑ m ∈ (σ θ).support, μ₀ θ * σ θ m * ∑ a, ρ m a * uS a

/-- Ex ante receiver payoff, any message space. -/
noncomputable def payR' {N : Type*} (σ : Θ → N →₀ ℝ) (ρ : N → A → ℝ) : ℝ :=
  ∑ θ, ∑ m ∈ (σ θ).support, μ₀ θ * σ θ m * ∑ a, ρ m a * uR a θ

/-- **Answer for every message space** `N` that contains the actions and has room for the six states. -/
theorem answer_any {N : Type*} (act : A → N) (hact : Function.Injective act)
    (e : Θ → N) (he : Function.Injective e) :
    (∃ (σ : Θ → N →₀ ℝ) (ρ : N → A → ℝ) (β : N → Θ → ℝ),
      IsEquilibriumAny σ ρ β ∧ payS' σ ρ = 0 ∧ payR' σ ρ = 1) ∧
    ¬ ∃ (σ : Θ → N →₀ ℝ) (ρ : N → A → ℝ) (β : N → Θ → ℝ),
      IsEquilibriumAny σ ρ β ∧ payS' σ ρ = 0 ∧ payR' σ ρ = 1 ∧
      ∀ θ m, 0 < σ θ m → ∃ a, m = act a := by
  classical
  constructor
  · set g : N → Θ := Function.invFun e with hg
    have ge : ∀ θ, g (e θ) = θ := Function.leftInverse_invFun he
    have sup : ∀ θ, (Finsupp.single (e θ) (1:ℝ)).support = {e θ} := fun θ =>
      Finsupp.support_single _ one_ne_zero
    have val0 : ∀ m, ∑ a, half (g m) a * uS a = 0 := fun m => valS_half (g m)
    refine ⟨fun θ => Finsupp.single (e θ) 1, fun m => half (g m), fun m => pointMass (g m),
      ⟨fun θ m => ?_, fun θ => ?_, fun m => half_dist _, fun m => pointMass_dist _, fun m θ => ?_,
        fun m a h b => ?_, fun θ m _ m' => ?_⟩, ?_, ?_⟩
    · rw [Finsupp.single_apply]; split_ifs <;> norm_num
    · rw [sup]; simp
    · simp only [Finsupp.single_apply]
      by_cases hm : ∃ θ₁, m = e θ₁
      · obtain ⟨θ₁, rfl⟩ := hm
        have h1 : (∑ θ', μ₀ θ' * (if e θ' = e θ₁ then (1:ℝ) else 0)) = 1/6 := by
          simp only [he.eq_iff, μ₀, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq']; simp
        rw [h1, ge]
        by_cases h2 : θ = θ₁
        · subst h2; simp [pointMass, μ₀]
        · simp [pointMass, μ₀, h2, he.eq_iff]
      · have h1 : ∀ θ', (if e θ' = m then (1:ℝ) else 0) = 0 := fun θ' =>
          by rw [ite_eq_right_iff]; exact fun h => absurd ⟨θ', h.symm⟩ hm
        simp [h1]
    · rw [exp_pointMass, exp_pointMass, uR_of_half _ a h]; exact uR_le_one b _
    · rw [val0, val0]
    · simp only [payS', val0, mul_zero, Finset.sum_const_zero]
    · have inner : ∀ θ : Θ, (∑ m ∈ (Finsupp.single (e θ) (1:ℝ)).support,
          μ₀ θ * (Finsupp.single (e θ) (1:ℝ)) m * ∑ a, half (g m) a * uR a θ) = 1/6 := by
        intro θ
        rw [sup, Finset.sum_singleton, ge, full_revelation_value]; simp [μ₀]
      simp only [payR', inner]; simp
  · rintro ⟨σ, ρ, β, h, hs, hr, hsupp⟩
    have red : ∀ (θ : Θ) (F : N → ℝ), (∀ m, σ θ m = 0 → F m = 0) →
        ∑ a, F (act a) = ∑ m ∈ (σ θ).support, F m := by
      intro θ F hF
      rw [← Finset.sum_image (s := univ) (g := act) (f := F) (fun a _ b _ hab => hact hab)]
      symm
      refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => hF m (Finsupp.notMem_support_iff.1 hm))
      obtain ⟨a, ha⟩ := hsupp θ m (lt_of_le_of_ne (h.nonnegσ θ m) (Ne.symm (Finsupp.mem_support_iff.1 hm)))
      exact Finset.mem_image.2 ⟨a, mem_univ a, ha.symm⟩
    refine no_pure_recommendation (fun θ a => σ θ (act a)) (fun a => ρ (act a))
      (fun θ => ⟨fun a => h.nonnegσ θ _, by rw [red θ (σ θ) (fun _ h0 => h0)]; exact h.sumσ θ⟩)
      (fun a => h.distρ _)
      (fun θ m θ' m' hm hm' => le_antisymm (h.sender θ' _ hm' _) (h.sender θ _ hm _)) ?_ ?_
    · rw [← hs]; unfold payS payS' valS
      refine Finset.sum_congr rfl fun θ _ => ?_
      exact red θ (fun m => μ₀ θ * σ θ m * ∑ a, ρ m a * uS a) (fun m hm => by simp [hm])
    · rw [← hr]; unfold payR payR'
      refine Finset.sum_congr rfl fun θ _ => ?_
      exact red θ (fun m => μ₀ θ * σ θ m * ∑ a, ρ m a * uR a θ) (fun m hm => by simp [hm])

end PureRec

#print axioms PureRec.full_revelation_isEquilibrium
#print axioms PureRec.full_revelation_payoffs
#print axioms PureRec.no_pure_recommendation
#print axioms PureRec.answer
#print axioms PureRec.answer_any
