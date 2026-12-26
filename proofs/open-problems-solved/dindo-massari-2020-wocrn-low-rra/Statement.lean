import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Statement of the Dindo–Massari (2020) Theorem 2 (`γ = 1/100`) Counterexample

Exact definitions matching Dindo and Massari, *Theoretical Economics* 15(4) (November 2020),
pp. 1631–1644:
- State space `S = {u, d}` modeled as `Bool` (`true = u`, `false = d`).
- Event-tree nodes are finite histories `History := List Bool` (`[]` is date `0`).
- Sample space `Ω := ℕ → Bool` with a fair i.i.d. `(1/2, 1/2)` probability measure.
- Agents `I = Fin 3` (representing agents `1, 2, 3`).
- Beliefs follow Definition 4 (p. 1633): `p^i(u) = (1 - α^i) r + α^i π^i`.
- Competitive equilibrium with consensus (`IsConsensusEquilibrium`): every agent maximizes
  discounted expected CRRA utility under its beliefs subject to the date-0 budget constraint,
  markets clear at every node, and `r` is the normalized one-step state price.
- `CounterexampleStatement` explicitly asserts that a competitive equilibrium **exists**
  for every `ᾱ ∈ (0, 8 × 10^{-5}]`, and that in **every** competitive equilibrium the
  lower Cesàro entropy average stays bounded below by `η > 0` with probability at least
  `1 - exp(-c' / ᾱ) → 1`.

This file contains definitions, the theorem statement, and the verification of hypotheses A1–A5
(zero `sorry`, no new axioms, no assumed theorems).
-/

namespace DindoMassariLowRRA

open scoped BigOperators

/-- Finite event history: `true` represents state `u`, `false` represents state `d`. -/
abbrev History := List Bool

/-- Prefix of length `t` of an infinite outcome sequence `ω : ℕ → Bool`. -/
def histPrefix (ω : ℕ → Bool) (t : ℕ) : History :=
  (List.range t).map ω

/-- Specification of a 2-state, 3-agent constant-endowment CRRA economy with consensus learning. -/
structure Economy where
  β : ℝ
  γ : ℝ
  π : Fin 3 → ℝ
  α : Fin 3 → ℝ
  e : Fin 3 → ℝ

/-- The counterexample family `(E_{ᾱ})` with `γ = 1/100`, `β = 1/10`, constant endowments
`w₁ = 10^{-6}`, `w₂ = w₃ = (1 - 10^{-6})/2`, dogmatic beliefs `π = (1/10, 9/10, 2/5)`,
relying agents `Î = {1, 2}` (`α¹ = α² = ᾱ`), and exogenous BIP agent 3 (`α³ = 1`). -/
noncomputable def ceEconomy (abar : ℝ) : Economy where
  β := 1 / 10
  γ := 1 / 100
  π := ![1 / 10, 9 / 10, 2 / 5]
  α := ![abar, abar, 1]
  e := ![1 / 1000000, (1 - 1 / 1000000) / 2, (1 - 1 / 1000000) / 2]

/-- Binary KL divergence from `P = (1/2, 1/2)` to `(r, 1 - r)`. -/
noncomputable def klHalf (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / r) + (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 - r))

/-- CRRA utility `u(c) = c^{1 - γ} / (1 - γ)`. -/
noncomputable def crraUtility (γ c : ℝ) : ℝ :=
  c ^ (1 - γ) / (1 - γ)

/-- Agent `i`'s conditional probability of state `u` under Definition 4 (p. 1633). -/
def beliefU (E : Economy) (r : ℝ) (i : Fin 3) : ℝ :=
  (1 - E.α i) * r + E.α i * E.π i

/-- Agent `i`'s conditional probability of state `s ∈ {u, d}` under Definition 4. -/
def beliefOfBool (E : Economy) (r : ℝ) (i : Fin 3) (s : Bool) : ℝ :=
  if s then beliefU E r i else 1 - beliefU E r i

/-- Agent `i`'s subjective probability of reaching node `h`, given the risk-neutral price
process `r : History → ℝ`. -/
noncomputable def pathProb (E : Economy) (r : History → ℝ) (i : Fin 3) : History → ℝ
  | [] => 1
  | s :: rest => beliefOfBool E (r []) i s * pathProb E (fun h' => r (s :: h')) i rest

/-- Date-0 Arrow–Debreu price of node `h` from one-step state prices `q : History → Bool → ℝ`. -/
noncomputable def statePrice (q : History → Bool → ℝ) : History → ℝ
  | [] => 1
  | s :: rest => q [] s * statePrice (fun h' => q (s :: h')) rest

/-- Date-0 discounted expected CRRA utility of a consumption plan `c : History → ℝ` for agent `i`,
taking the consensus price process `r` as given. -/
noncomputable def expectedUtility (E : Economy) (r : History → ℝ) (i : Fin 3)
    (c : History → ℝ) : ℝ :=
  ∑' h : History, E.β ^ h.length * pathProb E r i h * crraUtility E.γ (c h)

/-- Date-0 present value of a consumption stream `c : History → ℝ` under state prices `q`. -/
noncomputable def presentValue (q : History → Bool → ℝ) (c : History → ℝ) : ℝ :=
  ∑' h : History, statePrice q h * c h

/-- Competitive equilibrium with consensus (Dindo & Massari 2020, Appendix C, Definitions 4 and 8):
every agent maximizes discounted expected CRRA utility under its beliefs subject to the date-0
budget constraint, markets clear at every node, and `r` is the normalized one-step state price. -/
structure IsConsensusEquilibrium (E : Economy)
    (c : Fin 3 → History → ℝ)
    (q : History → Bool → ℝ)
    (r : History → ℝ) : Prop where
  q_pos : ∀ h s, 0 < q h s
  r_eq : ∀ h, r h = q h true / (q h true + q h false)
  c_nonneg : ∀ i h, 0 ≤ c i h
  market_clearing : ∀ h, (∑ i : Fin 3, c i h) = ∑ i : Fin 3, E.e i
  endowment_pv_summable : ∀ i : Fin 3, Summable (fun h : History => statePrice q h * E.e i)
  budget_summable : ∀ i : Fin 3, Summable (fun h : History => statePrice q h * c i h)
  utility_summable : ∀ i : Fin 3,
    Summable (fun h : History => E.β ^ h.length * pathProb E r i h * crraUtility E.γ (c i h))
  budget_eq : ∀ i : Fin 3,
    presentValue q (c i) = presentValue q (fun _ => E.e i)
  optimal : ∀ i : Fin 3, ∀ c' : History → ℝ,
    (∀ h, 0 ≤ c' h) →
    Summable (fun h : History => statePrice q h * c' h) →
    Summable (fun h : History => E.β ^ h.length * pathProb E r i h * crraUtility E.γ (c' h)) →
    presentValue q c' ≤ presentValue q (fun _ => E.e i) →
    expectedUtility E r i c' ≤ expectedUtility E r i (c i)

/-- A probability measure `μ` on `ℕ → Bool` is the fair i.i.d. `(1/2, 1/2)` product measure
if every finite cylinder `{ω | ∀ k < t, ω k = h.getD k false}` has measure `(1/2)^t`. -/
def IsFairCoinMeasure (μ : MeasureTheory.Measure (ℕ → Bool)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  ∀ h : History,
    μ {ω : ℕ → Bool | histPrefix ω h.length = h} = ENNReal.ofReal ((1 / 2 : ℝ) ^ h.length)

/-- Lower limit of the Cesàro average of `d(P || p^{RN}_t)` along outcome path `ω`. -/
noncomputable def dBarLower (r : History → ℝ) (ω : ℕ → Bool) : ℝ :=
  Filter.liminf
    (fun T : ℕ => (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t)))
    Filter.atTop

/-- Hypotheses A1–A5 and Theorem 2's `P ∈ Conv(Î)` condition for `ceEconomy abar`,
where `Î = {0, 1}` (agents 1, 2) and `Ī = BIP ∪ {i : α^i ≠ 1} = {0, 1, 2}` (all three agents).
Only `γ^i ≥ 1` is violated (`γ = 1/100 ∈ (0, 1)`). -/
theorem ceEconomy_hypotheses (abar : ℝ) (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000) :
    let E := ceEconomy abar
    (0 < E.γ ∧ E.γ < 1) ∧
    (0 < E.β ∧ E.β < 1) ∧
    (∀ i : Fin 3, 0 < E.e i) ∧
    ((∑ i : Fin 3, E.e i) = 1) ∧
    (∀ i : Fin 3, 0 < E.π i ∧ E.π i < 1) ∧
    (∀ i : Fin 3, 0 < E.α i ∧ E.α i ≤ 1) ∧
    ((1 / 2 : ℝ) * E.π 0 + (1 / 2 : ℝ) * E.π 1 = 1 / 2) ∧
    (E.α 0 = abar ∧ E.α 1 = abar ∧ E.α 2 = 1) := by
  dsimp [ceEconomy]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, by norm_num, ⟨rfl, rfl, rfl⟩⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i
    fin_cases i
    · simp; exact ⟨h0, by linarith⟩
    · simp; exact ⟨h0, by linarith⟩
    · simp

/-- **Main counterexample statement (Theorem 2 of Dindo & Massari 2020 fails for `γ = 1/100`):**
For every fair i.i.d. `(1/2, 1/2)` measure `μ` on `ℕ → Bool`, there exist explicit constants
`η > 0` and `c' > 0` (independent of `ᾱ`) such that for every `ᾱ ∈ (0, 8 × 10^{-5}]`:
1. a competitive equilibrium with consensus **exists** for `ceEconomy ᾱ`, and
2. in **every** such equilibrium, `μ {ω | η ≤ dBarLower r ω} ≥ 1 - exp(-c' / ᾱ)`. -/
def CounterexampleStatement : Prop :=
  (∃ μ : MeasureTheory.Measure (ℕ → Bool), IsFairCoinMeasure μ) ∧
  ∀ μ : MeasureTheory.Measure (ℕ → Bool), IsFairCoinMeasure μ →
    ∃ η c' : ℝ, 0 < η ∧ 0 < c' ∧
      ∀ abar : ℝ, 0 < abar → abar ≤ 8 / 100000 →
        (∃ c q r, IsConsensusEquilibrium (ceEconomy abar) c q r) ∧
        (∀ c q r, IsConsensusEquilibrium (ceEconomy abar) c q r →
          (μ {ω : ℕ → Bool | η ≤ dBarLower r ω}).toReal ≥ 1 - Real.exp (-c' / abar))

/-- Direct corollary: there is one `η > 0` such that for every sequence `ᾱ_n → 0` in
`(0, 8 × 10^{-5}]` and every choice of equilibrium at each `ᾱ_n`, `dBarLower (r n) ω` does NOT
converge to `0` almost surely (in fact, `dBarLower (r n) ω ≥ η > 0` infinitely often with
probability `1`). -/
def NoAlmostSureWOCRN : Prop :=
  ∀ μ : MeasureTheory.Measure (ℕ → Bool), IsFairCoinMeasure μ →
    ∃ η : ℝ, 0 < η ∧
      ∀ abar : ℕ → ℝ,
        (∀ n, 0 < abar n ∧ abar n ≤ 8 / 100000) →
        Filter.Tendsto abar Filter.atTop (nhds 0) →
        ∀ (c : ℕ → Fin 3 → History → ℝ) (q : ℕ → History → Bool → ℝ) (r : ℕ → History → ℝ),
          (∀ n, IsConsensusEquilibrium (ceEconomy (abar n)) (c n) (q n) (r n)) →
          μ {ω : ℕ → Bool | ∃ᶠ n in Filter.atTop, η ≤ dBarLower (r n) ω} = 1

/-- Definition 5: agent 3 alone is the Best Individual Probability, for `P = (1/2, 1/2)`. -/
theorem ceEconomy_bip (abar : ℝ) :
    klHalf ((ceEconomy abar).π 2) < klHalf ((ceEconomy abar).π 0) ∧
    klHalf ((ceEconomy abar).π 2) < klHalf ((ceEconomy abar).π 1) := by
  have h1 : klHalf (2 / 5) < klHalf (1 / 10) := by
    unfold klHalf
    rw [← mul_add, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_lt_log (x := (1 / 2 : ℝ) / (2 / 5) * ((1 / 2) / (1 - 2 / 5)))
      (y := (1 / 2 : ℝ) / (1 / 10) * ((1 / 2) / (1 - 1 / 10))) (by norm_num) (by norm_num)
    linarith
  have h2 : klHalf (2 / 5) < klHalf (9 / 10) := by
    unfold klHalf
    rw [← mul_add, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    have := Real.log_lt_log (x := (1 / 2 : ℝ) / (2 / 5) * ((1 / 2) / (1 - 2 / 5)))
      (y := (1 / 2 : ℝ) / (9 / 10) * ((1 / 2) / (1 - 9 / 10))) (by norm_num) (by norm_num)
    linarith
  exact ⟨by simpa [ceEconomy] using h1, by simpa [ceEconomy] using h2⟩

/-- A3 (ii): in every equilibrium all one-step beliefs stay above one positive number. -/
theorem ceEconomy_A3 (abar : ℝ) (h0 : 0 < abar) (h1 : abar ≤ 8 / 100000)
    {c : Fin 3 → History → ℝ} {q : History → Bool → ℝ} {r : History → ℝ}
    (hE : IsConsensusEquilibrium (ceEconomy abar) c q r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h i s, ε < beliefOfBool (ceEconomy abar) (r h) i s := by
  refine ⟨abar / 20, by linarith, fun h i s => ?_⟩
  have hu := hE.q_pos h true
  have hd := hE.q_pos h false
  have hr0 : 0 < r h := by rw [hE.r_eq h]; positivity
  have hr1 : r h < 1 := by rw [hE.r_eq h, div_lt_one (by positivity)]; linarith
  have ha : 0 < 1 - abar := by linarith
  have m0 := mul_pos ha hr0
  have m1 := mul_pos ha (sub_pos.mpr hr1)
  fin_cases i <;> cases s <;>
    simp [beliefOfBool, beliefU, ceEconomy] <;> nlinarith

/-- Combined target theorem statement joining hypotheses (including BIP and A3(ii)),
equilibrium existence + uniform failure (`CounterexampleStatement`), and sequence failure
(`NoAlmostSureWOCRN`). -/
def FullResultStatement : Prop :=
  (∀ abar : ℝ, 0 < abar → abar ≤ 8 / 100000 →
    (klHalf ((ceEconomy abar).π 2) < klHalf ((ceEconomy abar).π 0) ∧
     klHalf ((ceEconomy abar).π 2) < klHalf ((ceEconomy abar).π 1)) ∧
    (∀ c q r, IsConsensusEquilibrium (ceEconomy abar) c q r →
      ∃ ε : ℝ, 0 < ε ∧ ∀ h i s, ε < beliefOfBool (ceEconomy abar) (r h) i s)) ∧
  CounterexampleStatement ∧
  NoAlmostSureWOCRN

end DindoMassariLowRRA
