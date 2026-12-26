import Mathlib

/-!
# Negative Resolution of Wang (arXiv:2610.33390v4): Finite-Memory Restrictions Cannot Always Approximate the Ceiling `p(1 - ℓ)`

Haohui Wang, *"Observable Self-Restraint in Repeated Cheap Talk"* (`arXiv:2610.33390v4`, 6 Dec 2026),
Section 4.3 (p. 29) & Section 6 (p. 34):
> "Which restriction is optimal, and whether deterministic finite-memory restrictions, under the
> passive response, can approximate the ceiling arbitrarily closely at each fixed β > β*, remain open."

We prove the answer to the approximation question is **NO**!

In fact, for ANY two-state game `(p, ℓ, β)` with `p, ℓ, β ∈ (0, 1)`,
`β > ℓ / (p * (1 - ℓ))` (which strictly exceeds `β* = ℓ / (ℓ + p * (1 - ℓ))`), and
`p * (1 - ℓ) - ((1 - β) / β) * ℓ < (1 - β) * p`:

For **every** finite-state deterministic restriction `(S, s0, T0, T1, active, Π)` (of ANY finite
memory `N ≥ 1`, with NO temporal closure or quota assumption whatsoever!) admitting a credible,
receiver-obedient pure stationary strategy under the passive response:
- `Π s0 ≤ ((1 - β) * p + β^2 * p^2 * (1 - ℓ)) / (1 - β * (1 - p)) < p * (1 - ℓ)`.

Instantiated at Wang's own parameters `p = 1/2, ℓ = 1/9` (p. 29, where `β* = 1/5`) and
`β = 2/5 > 1/5` (and in fact every `β ∈ (1/4, 2/5]`):
- `Π s0 ≤ 151 / 360 = 4/9 - 1/40 < 4/9 = p * (1 - ℓ)`.

A concrete non-vacuous instance (the enforceable 2-state quota `(2, 1)` at `p = 1/2, ℓ = 1/9, β = 2/5`,
with `Π 0 = 5/12 = 150/360 ≤ 151/360`) is verified at the end.
-/

open scoped BigOperators

namespace WangCheapTalkGap

/-- Abstract finite-state deterministic restriction under the passive response with a
    credible, receiver-obedient strategy on the two-state game `(p, ℓ, β)` (`g_H = 1, g_L = ℓ`).
    This strictly generalizes ALL rolling-history restrictions `V ⊆ {0, 1}^N` of ANY finite
    memory `N ≥ 1`, with NO temporal closure or quota assumption. -/
structure EnforceableRestriction (p ℓ β : ℝ) where
  /-- Finite set of reachable entering histories. -/
  S : Type
  [fintype : Fintype S]
  /-- Initial (empty) entering history `0^{N-1}`. -/
  s0 : S
  /-- Transition after recommendation `0` (always admissible under the passive response). -/
  T0 : S → S
  /-- Transition after recommendation `1` (meaningful when `sends1 s = true`). -/
  T1 : S → S
  /-- Whether recommendation `1` is sent in state `H` at history `s`. -/
  sends1 : S → Bool
  /-- Normalized continuation payoff `Π(s)` at history `s`. -/
  payoff : S → ℝ
  /-- Empty record is a fixed point of `0`: `T_0(0^{N-1}) = 0^{N-1}`. -/
  hT0_s0 : T0 s0 = s0
  /-- Nonnegativity of continuation payoffs (passive response: sending `0` forever yields `0`). -/
  hnonneg : ∀ s : S, 0 ≤ payoff s
  /-- Bellman equation when only recommendation `0` is sent (`sends1 s = false`). -/
  hbell0 : ∀ s : S, sends1 s = false → payoff s = β * payoff (T0 s)
  /-- Bellman equation when `ϕ(H, s) = 1, ϕ(L, s) = 0` (`sends1 s = true`). -/
  hbell1 : ∀ s : S, sends1 s = true →
    payoff s = (1 - β) * p + β * p * payoff (T1 s) + β * (1 - p) * payoff (T0 s)
  /-- Local credibility + receiver obedience (Proposition 1): `c(s) ≥ ℓ` whenever `sends1 s = true`. -/
  hcred : ∀ s : S, sends1 s = true →
    ℓ ≤ (β / (1 - β)) * (payoff (T0 s) - payoff (T1 s))

attribute [instance] EnforceableRestriction.fintype

/-- The patience threshold `β* = ℓ / (ℓ + p * (1 - ℓ))` (Wang eq. (5)). -/
noncomputable def betaStar (p ℓ : ℝ) : ℝ :=
  ℓ / (ℓ + p * (1 - ℓ))

/-- The payoff ceiling `Π* = p * (1 - ℓ)` (Wang eq. (4)). -/
def ceiling (p ℓ : ℝ) : ℝ := p * (1 - ℓ)

/-- **Proposition 3 (Payoff ceiling):** every reachable history has `payoff s ≤ p * (1 - ℓ)`. -/
lemma payoff_le_ceiling {p ℓ β : ℝ} (hp0 : 0 < p) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (R : EnforceableRestriction p ℓ β) :
    ∀ s : R.S, R.payoff s ≤ ceiling p ℓ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hceil_nn : 0 ≤ ceiling p ℓ := mul_nonneg hp0.le (sub_nonneg.mpr hℓ1.le)
  have hne : (Finset.univ : Finset R.S).Nonempty := ⟨R.s0, Finset.mem_univ _⟩
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ R.payoff hne
  have hstep : R.payoff smax ≤ β * R.payoff (R.T0 smax) + (1 - β) * ceiling p ℓ := by
    cases hs : R.sends1 smax
    · rw [R.hbell0 smax hs]
      linarith [mul_nonneg h1β.le hceil_nn]
    · have hb := R.hbell1 smax hs
      have hc := R.hcred smax hs
      have hdiff : ((1 - β) / β) * ℓ ≤ R.payoff (R.T0 smax) - R.payoff (R.T1 smax) := by
        have h := mul_le_mul_of_nonneg_left hc (div_nonneg h1β.le hβ0.le)
        have hcancel : (1 - β) / β * (β / (1 - β)) = 1 := by field_simp [hβ0.ne', h1β.ne']
        rw [← mul_assoc, hcancel, one_mul] at h
        exact h
      have hmul : (1 - β) * ℓ ≤ β * (R.payoff (R.T0 smax) - R.payoff (R.T1 smax)) := by
        have := mul_le_mul_of_nonneg_left hdiff hβ0.le
        have hcancel : β * ((1 - β) / β) = 1 - β := by field_simp [hβ0.ne']
        rwa [← mul_assoc, hcancel] at this
      have hmul2 : p * ((1 - β) * ℓ) ≤ p * (β * (R.payoff (R.T0 smax) - R.payoff (R.T1 smax))) :=
        mul_le_mul_of_nonneg_left hmul hp0.le
      unfold ceiling
      linarith
  have hT0_le : R.payoff (R.T0 smax) ≤ R.payoff smax := hsmax (R.T0 smax) (Finset.mem_univ _)
  have hmax_le : R.payoff smax ≤ ceiling p ℓ := by nlinarith
  intro s
  exact (hsmax s (Finset.mem_univ _)).trans hmax_le

/-- **General Negative Resolution Theorem:**
    Whenever `p, ℓ, β ∈ (0, 1)` satisfy:
    1. `β > ℓ / (p * (1 - ℓ))` (which strictly implies `β > β*`), and
    2. `p * (1 - ℓ) - ((1 - β) / β) * ℓ < (1 - β) * p`,
    EVERY deterministic finite-memory restriction under the passive response satisfies
    `payoff s0 ≤ ((1 - β) * p + β^2 * p * ceiling p ℓ) / (1 - β * (1 - p)) < ceiling p ℓ`. -/
theorem ceiling_gap_general {p ℓ β : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hbeta_low : ℓ / (p * (1 - ℓ)) < β)
    (hgap : ceiling p ℓ - ((1 - β) / β) * ℓ < (1 - β) * p)
    (R : EnforceableRestriction p ℓ β) :
    R.payoff R.s0 ≤ ((1 - β) * p + β ^ 2 * p * ceiling p ℓ) / (1 - β * (1 - p)) ∧
    ((1 - β) * p + β ^ 2 * p * ceiling p ℓ) / (1 - β * (1 - p)) < ceiling p ℓ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hden : 0 < 1 - β * (1 - p) := by nlinarith
  have hceil_all := payoff_le_ceiling hp0 hℓ0 hℓ1 hβ0 hβ1 R
  have hceil_nn : 0 ≤ ceiling p ℓ := mul_nonneg hp0.le (sub_nonneg.mpr hℓ1.le)
  constructor
  · cases hs0 : R.sends1 R.s0
    · have hb := R.hbell0 R.s0 hs0
      rw [R.hT0_s0] at hb
      have h0 : R.payoff R.s0 = 0 := by nlinarith
      rw [h0]
      exact div_nonneg (by positivity) hden.le
    · -- Step 1: `payoff s1 < (1 - β) * p` where `s1 = T1 s0`.
      let s1 := R.T1 R.s0
      have hc0 := R.hcred R.s0 hs0
      rw [R.hT0_s0] at hc0
      have hdiff0 : ((1 - β) / β) * ℓ ≤ R.payoff R.s0 - R.payoff s1 := by
        have h := mul_le_mul_of_nonneg_left hc0 (div_nonneg h1β.le hβ0.le)
        have hcancel : (1 - β) / β * (β / (1 - β)) = 1 := by field_simp [hβ0.ne', h1β.ne']
        rw [← mul_assoc, hcancel, one_mul] at h
        exact h
      have hs1_lt : R.payoff s1 < (1 - β) * p := by linarith [hceil_all R.s0]
      -- Step 2: `s1` cannot send `1` in state `H`.
      have hs1_zero : R.sends1 s1 = false := by
        by_contra hne
        have hs1_one : R.sends1 s1 = true := by
          cases hc : R.sends1 s1
          · exact (hne hc).elim
          · rfl
        have hb1 := R.hbell1 s1 hs1_one
        have hnn0 := R.hnonneg (R.T0 s1)
        have hnn1 := R.hnonneg (R.T1 s1)
        have hge : (1 - β) * p ≤ R.payoff s1 := by
          rw [hb1]
          have h1 : 0 ≤ β * p * R.payoff (R.T1 s1) := by positivity
          have h2 : 0 ≤ β * (1 - p) * R.payoff (R.T0 s1) := by positivity
          linarith
        linarith
      -- Step 3: `payoff s1 = β * payoff (T0 s1) ≤ β * ceiling p ℓ`.
      have hs1_le : R.payoff s1 ≤ β * ceiling p ℓ := by
        rw [R.hbell0 s1 hs1_zero]
        exact mul_le_mul_of_nonneg_left (hceil_all (R.T0 s1)) hβ0.le
      -- Step 4: plug back into Bellman equation at `s0`.
      have hb0 := R.hbell1 R.s0 hs0
      rw [R.hT0_s0] at hb0
      rw [le_div_iff₀ hden]
      have hbp : 0 ≤ β * p := mul_nonneg hβ0.le hp0.le
      have hterm : β * p * R.payoff (R.T1 R.s0) ≤ β * p * (β * ceiling p ℓ) :=
        mul_le_mul_of_nonneg_left hs1_le hbp
      linarith
  · rw [div_lt_iff₀ hden]
    have hmul : ℓ < β * (p * (1 - ℓ)) := (div_lt_iff₀ (mul_pos hp0 (sub_pos.mpr hℓ1))).mp hbeta_low
    have h1 : p * (1 - β) * ℓ < p * (1 - β) * (β * (p * (1 - ℓ))) :=
      mul_lt_mul_of_pos_left hmul (mul_pos hp0 h1β)
    unfold ceiling
    linarith

/-- Note that `β > ℓ / (p * (1 - ℓ))` strictly implies `β > β* = ℓ / (ℓ + p * (1 - ℓ))`. -/
lemma beta_gt_betaStar {p ℓ β : ℝ}
    (hp0 : 0 < p) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1)
    (hbeta_low : ℓ / (p * (1 - ℓ)) < β) :
    betaStar p ℓ < β := by
  unfold betaStar
  have h1 : 0 < p * (1 - ℓ) := mul_pos hp0 (sub_pos.mpr hℓ1)
  have h2 : p * (1 - ℓ) < ℓ + p * (1 - ℓ) := by linarith
  have hlt : ℓ / (ℓ + p * (1 - ℓ)) < ℓ / (p * (1 - ℓ)) :=
    div_lt_div_of_pos_left hℓ0 h1 h2
  exact lt_trans hlt hbeta_low

/-- **Concrete Counterexample at Wang's own parameters `p = 1/2, ℓ = 1/9, β = 2/5`:**
    Here `β* = 1/5 < 2/5 = β` and the ceiling is `4/9 = 160/360`.
    EVERY deterministic finite-memory restriction under the passive response earns at most
    `151 / 360 = 4/9 - 1/40` (a uniform gap of at least `1/40 = 0.025`). -/
theorem ceiling_gap_example (R : EnforceableRestriction (1 / 2) (1 / 9) (2 / 5)) :
    betaStar (1 / 2) (1 / 9) = 1 / 5 ∧
    betaStar (1 / 2) (1 / 9) < 2 / 5 ∧
    ceiling (1 / 2) (1 / 9) = 4 / 9 ∧
    R.payoff R.s0 ≤ 151 / 360 ∧
    ceiling (1 / 2) (1 / 9) - R.payoff R.s0 ≥ 1 / 40 := by
  have hbstar : betaStar (1 / 2) (1 / 9) = 1 / 5 := by unfold betaStar; norm_num
  have hceil : ceiling (1 / 2) (1 / 9) = 4 / 9 := by unfold ceiling; norm_num
  have hmain := (ceiling_gap_general (p := 1 / 2) (ℓ := 1 / 9) (β := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold ceiling; norm_num) R).1
  have hrhs : ((1 - (2 / 5 : ℝ)) * (1 / 2) + (2 / 5) ^ 2 * (1 / 2) * ceiling (1 / 2) (1 / 9)) /
      (1 - (2 / 5) * (1 - 1 / 2)) = 151 / 360 := by
    rw [hceil]; norm_num
  rw [hrhs] at hmain
  refine ⟨hbstar, by linarith, hceil, hmain, by linarith⟩

/-- **Concrete open-interval corollary at `p = 1/2, ℓ = 1/9`:**
    for EVERY `β ∈ (1/4, 2/5]` (strictly above `β* = 1/5`), there is a strict uniform gap
    below the ceiling `4/9` across ALL deterministic finite-memory restrictions. -/
theorem ceiling_gap_interval {β : ℝ} (hβ_lo : 1 / 4 < β) (hβ_hi : β ≤ 2 / 5)
    (R : EnforceableRestriction (1 / 2) (1 / 9) β) :
    betaStar (1 / 2) (1 / 9) < β ∧ R.payoff R.s0 < ceiling (1 / 2) (1 / 9) := by
  have hbeta_low : (1 / 9 : ℝ) / ((1 / 2) * (1 - 1 / 9)) < β := by linarith
  have hgap : ceiling (1 / 2) (1 / 9) - ((1 - β) / β) * (1 / 9) < (1 - β) * (1 / 2) := by
    unfold ceiling
    have hβpos : 0 < β := by linarith
    have hmul : (4 / 9 - (1 - β) / β * (1 / 9)) * (18 * β) < ((1 - β) * (1 / 2)) * (18 * β) := by
      have : (4 / 9 - (1 - β) / β * (1 / 9)) * (18 * β) = 10 * β - 2 := by field_simp [hβpos.ne']; ring
      have : ((1 - β) * (1 / 2)) * (18 * β) = 9 * β - 9 * β ^ 2 := by ring
      nlinarith
    nlinarith
  have h := ceiling_gap_general (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) hbeta_low hgap R
  exact ⟨beta_gt_betaStar (by norm_num) (by norm_num) (by norm_num) hbeta_low, lt_of_le_of_lt h.1 h.2⟩

/-! ### Concrete Non-Vacuous Instance (Anti-Vacuity Rule): Quota `(2, 1)` at `(p, ℓ, β) = (1/2, 1/9, 2/5)` -/

/-- The enforceable 2-state rolling quota `(2, 1)` at `p = 1/2, ℓ = 1/9, β = 2/5`:
    `payoff 0 = 5/12 = 150/360`, `payoff 1 = 1/6`, `cost 0 = 1/6 ∈ [1/9, 1]`. -/
noncomputable def quota21 : EnforceableRestriction (1 / 2) (1 / 9) (2 / 5) where
  S := Fin 2
  s0 := 0
  T0 := fun _ => 0
  T1 := fun _ => 1
  sends1 := fun s => s == 0
  payoff := fun s => if s = 0 then 5 / 12 else 1 / 6
  hT0_s0 := rfl
  hnonneg := fun s => by fin_cases s <;> norm_num
  hbell0 := fun s hs => by fin_cases s <;> simp at hs ⊢; norm_num
  hbell1 := fun s hs => by fin_cases s <;> simp at hs ⊢; norm_num
  hcred := fun s hs => by fin_cases s <;> simp at hs ⊢; norm_num

/-- Instantiating `ceiling_gap_example` on `quota21` (all hypotheses hold simultaneously!). -/
example :
    quota21.payoff quota21.s0 = 5 / 12 ∧
    quota21.payoff quota21.s0 ≤ 151 / 360 ∧
    ceiling (1 / 2) (1 / 9) - quota21.payoff quota21.s0 ≥ 1 / 40 := by
  have h := ceiling_gap_example quota21
  exact ⟨rfl, h.2.2.2.1, h.2.2.2.2⟩

end WangCheapTalkGap

#print axioms WangCheapTalkGap.payoff_le_ceiling
#print axioms WangCheapTalkGap.ceiling_gap_general
#print axioms WangCheapTalkGap.beta_gt_betaStar
#print axioms WangCheapTalkGap.ceiling_gap_example
#print axioms WangCheapTalkGap.ceiling_gap_interval
#print axioms WangCheapTalkGap.quota21
