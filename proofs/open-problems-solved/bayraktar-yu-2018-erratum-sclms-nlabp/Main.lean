import Mathlib

/-!
# Counterexample to (1) ⇒ (2) in Bayraktar and Yu (2018, erratum arXiv:1312.3917v7)

We construct a market on horizon `T = 3` with one stock, constant proportional
transaction cost `λ = 1/2`, and deterministic step price `S = 1` on `[0, 1)`,
`S = 2` on `[1, 2)`, `S = 4` on `[2, 3]`, over the discrete probability space
`Ω = ℕ` with `P({k}) = 2^{-(k+1)}` (representing `N = k + 1`).
The filtration is trivial on `[0, 1)` and full (`2^ℕ`) on `[1, 3]`.

We prove:
1. The filtration is right-continuous, trivial at `0`, and the only null set is `∅`.
2. Both `NUPBR` and `NLABP` hold in the robust sense (witnessed by `S' = S`, `λ' = 2/5`,
   both spread gaps `≥ 1/10`), even over the strictly larger class of `F_{t-}`-measurable
   (not necessarily predictable) finite-variation strategies on `[0, 3]`, and for `NLABP`
   even without any bound `M` on the stock position and with stationary stopping times
   `τ_n → 3` everywhere.
3. No `CLMS` exists (even dropping the semimartingale requirement and allowing localizing
   sequences `σ_m ↑ 3` that need not reach `3`), and therefore no `SCLMS` exists.
4. For completeness, we also verify the concrete open arbitrage at `T = 3` under `λ = 1/2`
   (buy `1` share at `t = 0`, sell at `t = 2`, deterministic gain `1/2`).

Reference: Bayraktar and Yu, erratum to "On the market viability under proportional
transaction costs", arXiv:1312.3917v7 (15 September 2025), and arXiv:1312.3917v6.
-/

namespace BayraktarYuErratum

open Filter Topology Classical

noncomputable section

/-! ## Probability space and filtration -/

/-- Sample space `Ω = ℕ`, representing `N = k + 1`. -/
abbrev Ω := ℕ

/-- Probability mass function `P({k}) = (1/2)^(k+1)`. -/
def prob (k : Ω) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

lemma prob_pos (k : Ω) : 0 < prob k := by
  unfold prob
  positivity

lemma prob_nonneg (k : Ω) : 0 ≤ prob k := (prob_pos k).le

lemma hasSum_prob : HasSum prob 1 := by
  have h : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) (1 - (1 / 2 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h' : HasSum (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹) :=
    h.mul_left (1 / 2 : ℝ)
  convert h' using 1
  · ext k; unfold prob; ring
  · norm_num

lemma tsum_prob : (∑' k : Ω, prob k) = 1 := hasSum_prob.tsum_eq

/-- Probability of an event `A ⊆ ℕ`. -/
def P (A : Set Ω) : ℝ := ∑' k : Ω, if k ∈ A then prob k else 0

lemma summable_prob_indicator (A : Set Ω) : Summable (fun k : Ω => if k ∈ A then prob k else 0) :=
  Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact prob_nonneg k; exact le_rfl])
    (fun k => by split_ifs <;> [exact le_rfl; exact prob_nonneg k])
    hasSum_prob.summable

lemma P_nonneg (A : Set Ω) : 0 ≤ P A :=
  tsum_nonneg (fun k => by split_ifs <;> [exact prob_nonneg k; exact le_rfl])

lemma P_eq_zero_iff (A : Set Ω) : P A = 0 ↔ A = ∅ := by
  constructor
  · intro hA
    ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hk
    have hle : (if k ∈ A then prob k else 0) ≤ P A :=
      (summable_prob_indicator A).le_tsum k (fun j _ => by split_ifs <;> [exact prob_nonneg j; exact le_rfl])
    simp only [hk, ↓reduceIte, hA] at hle
    linarith [prob_pos k]
  · intro hA
    simp [P, hA]

/-- The only null set is `∅`, so almost-sure properties hold everywhere. -/
lemma ae_iff_all (p : Ω → Prop) : P {k | ¬ p k} = 0 ↔ ∀ k, p k := by
  rw [P_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  simp

/-- Filtration `F_t`: trivial for `t < 1`, full `2^Ω` for `t ≥ 1`. -/
def F (t : ℝ) : Set (Set Ω) :=
  if t < 1 then {∅, Set.univ} else Set.univ

lemma F_trivial_zero : F 0 = {∅, Set.univ} := by
  simp [F]

lemma F_mono {s t : ℝ} (hst : s ≤ t) : F s ⊆ F t := by
  intro A hA
  unfold F at hA ⊢
  by_cases hs : s < 1
  · by_cases ht : t < 1
    · simp [hs, ht] at hA ⊢; exact hA
    · simp [ht]
  · have ht : ¬ t < 1 := by linarith
    simp [ht]

/-- The filtration `F` is right-continuous on `[0, 3)`. -/
lemma F_right_continuous {t : ℝ} (ht0 : 0 ≤ t) (_ht3 : t < 3) (A : Set Ω)
    (h : ∃ ε > 0, ∀ s, t < s → s < t + ε → s ≤ 3 → A ∈ F s) : A ∈ F t := by
  rcases h with ⟨ε, hε, hs⟩
  by_cases ht1 : t < 1
  · let δ := min (ε / 2) ((1 - t) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hs1 : t < t + δ := by linarith
    have hs2 : t + δ < t + ε := by
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith
    have hs3 : t + δ < 1 := by
      have : δ ≤ (1 - t) / 2 := min_le_right _ _
      linarith
    have hmem := hs (t + δ) hs1 hs2 (by linarith)
    simp only [F, hs3, ↓reduceIte] at hmem
    simp only [F, ht1, ↓reduceIte, hmem]
  · simp [F, ht1]

/-- Left-limit `F_{t-}`-measurability for a real-valued function `f : Ω → ℝ`.
Every predictable process satisfies this at every `t ∈ (0, 3]`, so using this
condition enlarges the strategy class and strengthens `NUPBR` and `NLABP`. -/
def FMinusMeasurable (t : ℝ) (f : Ω → ℝ) : Prop :=
  t ≤ 1 → ∀ ω₁ ω₂ : Ω, f ω₁ = f ω₂

/-- Stopping time taking values in `[0, 3]`. -/
def IsStoppingTime (τ : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ τ ω ∧ τ ω ≤ 3) ∧
  (∀ t, 0 ≤ t → t ≤ 3 → {ω | τ ω ≤ t} ∈ F t)

/-! ## General step-price market (horizon `T = 3`) -/

/-- A deterministic step-price market on `[0, 3]` with values `S0` on `[0, 1)`,
`S1` on `[1, 2)`, `S2` on `[2, 3]`, and proportional costs `lam0, lam1, lam2 ∈ (0, 1)`. -/
structure StepMarket where
  S0 : ℝ
  S1 : ℝ
  S2 : ℝ
  lam0 : ℝ
  lam1 : ℝ
  lam2 : ℝ
  S0_pos : 0 < S0
  S1_pos : 0 < S1
  S2_pos : 0 < S2
  lam0_pos : 0 < lam0
  lam1_pos : 0 < lam1
  lam2_pos : 0 < lam2
  lam0_lt_one : lam0 < 1
  lam1_lt_one : lam1 < 1
  lam2_lt_one : lam2 < 1

def StepMarket.S (m : StepMarket) (t : ℝ) : ℝ :=
  if t < 1 then m.S0 else if t < 2 then m.S1 else m.S2

def StepMarket.lam (m : StepMarket) (t : ℝ) : ℝ :=
  if t < 1 then m.lam0 else if t < 2 then m.lam1 else m.lam2

def StepMarket.bid (m : StepMarket) (t : ℝ) : ℝ :=
  (1 - m.lam t) * m.S t

def StepMarket.ask (m : StepMarket) (t : ℝ) : ℝ :=
  (1 + m.lam t) * m.S t

def StepMarket.bid0 (m : StepMarket) : ℝ := (1 - m.lam0) * m.S0
def StepMarket.bid1 (m : StepMarket) : ℝ := (1 - m.lam1) * m.S1
def StepMarket.bid2 (m : StepMarket) : ℝ := (1 - m.lam2) * m.S2
def StepMarket.ask0 (m : StepMarket) : ℝ := (1 + m.lam0) * m.S0
def StepMarket.ask1 (m : StepMarket) : ℝ := (1 + m.lam1) * m.S1
def StepMarket.ask2 (m : StepMarket) : ℝ := (1 + m.lam2) * m.S2

/-- Exact Stieltjes integral `∫_0^t P dA` for a step path `(P0, P1, P2)` (constant on
`[0, 1)`, `[1, 2)`, `[2, 3]`) and an increasing function `A` with `A 0 = 0`, following
equation (2.1) of arXiv:1312.3917v6: left jumps are charged at the left limit,
right jumps at the value, and a right jump at `t` is excluded. -/
def stepIntegral (P0 P1 P2 : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  P0 * A (min t 1) + P1 * (A (min t 2) - A (min t 1)) + P2 * (A t - A (min t 2))

lemma stepIntegral_mono_price' {P0 P1 P2 Q0 Q1 Q2 : ℝ} {A : ℝ → ℝ} {t : ℝ}
    (h0 : P0 ≤ Q0) (h1 : P1 ≤ Q1) (h2 : P2 ≤ Q2)
    (hA0 : A 0 = 0)
    (hA : ∀ s u, 0 ≤ s → s ≤ u → u ≤ 3 → A s ≤ A u)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    stepIntegral P0 P1 P2 A t ≤ stepIntegral Q0 Q1 Q2 A t := by
  unfold stepIntegral
  have hm1 : 0 ≤ min t 1 := le_min ht0 (by norm_num)
  have hm1_le_m2 : min t 1 ≤ min t 2 := min_le_min_left t (by norm_num)
  have hm2_le_t : min t 2 ≤ t := min_le_left t 2
  have hm2_le_3 : min t 2 ≤ 3 := le_trans hm2_le_t ht3
  have hm1_le_3 : min t 1 ≤ 3 := le_trans hm1_le_m2 hm2_le_3
  have hA1 : 0 ≤ A (min t 1) := by linarith [hA 0 (min t 1) le_rfl hm1 hm1_le_3]
  have hA2 : 0 ≤ A (min t 2) - A (min t 1) := sub_nonneg.mpr (hA _ _ hm1 hm1_le_m2 hm2_le_3)
  have hA3 : 0 ≤ A t - A (min t 2) := sub_nonneg.mpr (hA _ _ (le_trans hm1 hm1_le_m2) hm2_le_t ht3)
  nlinarith

/-! ## Trading strategies, self-financing, admissibility, NUPBR, NLABP -/

/-- A general finite-variation strategy `(φ⁰, φ¹)` on all of `[0, 3]`, given by its
increasing components starting at `0`, with `F_{t-}`-measurability for every `t ∈ (0, 3]`. -/
structure Strategy where
  phi0_up : Ω → ℝ → ℝ
  phi0_dn : Ω → ℝ → ℝ
  phi1_up : Ω → ℝ → ℝ
  phi1_dn : Ω → ℝ → ℝ
  zero0_up : ∀ ω, phi0_up ω 0 = 0
  zero0_dn : ∀ ω, phi0_dn ω 0 = 0
  zero1_up : ∀ ω, phi1_up ω 0 = 0
  zero1_dn : ∀ ω, phi1_dn ω 0 = 0
  mono0_up : ∀ ω s t, 0 ≤ s → s ≤ t → t ≤ 3 → phi0_up ω s ≤ phi0_up ω t
  mono0_dn : ∀ ω s t, 0 ≤ s → s ≤ t → t ≤ 3 → phi0_dn ω s ≤ phi0_dn ω t
  mono1_up : ∀ ω s t, 0 ≤ s → s ≤ t → t ≤ 3 → phi1_up ω s ≤ phi1_up ω t
  mono1_dn : ∀ ω s t, 0 ≤ s → s ≤ t → t ≤ 3 → phi1_dn ω s ≤ phi1_dn ω t
  meas0_up : ∀ t, 0 < t → t ≤ 3 → FMinusMeasurable t (fun ω => phi0_up ω t)
  meas0_dn : ∀ t, 0 < t → t ≤ 3 → FMinusMeasurable t (fun ω => phi0_dn ω t)
  meas1_up : ∀ t, 0 < t → t ≤ 3 → FMinusMeasurable t (fun ω => phi1_up ω t)
  meas1_dn : ∀ t, 0 < t → t ≤ 3 → FMinusMeasurable t (fun ω => phi1_dn ω t)

def Strategy.phi0 (φ : Strategy) (ω : Ω) (t : ℝ) : ℝ := φ.phi0_up ω t - φ.phi0_dn ω t
def Strategy.phi1 (φ : Strategy) (ω : Ω) (t : ℝ) : ℝ := φ.phi1_up ω t - φ.phi1_dn ω t

/-- Stock position at `t = 1` is deterministic (independent of `ω`). -/
lemma Strategy.phi1_one_const (φ : Strategy) (ω₁ ω₂ : Ω) : φ.phi1 ω₁ 1 = φ.phi1 ω₂ 1 := by
  unfold Strategy.phi1
  have hup : φ.phi1_up ω₁ 1 = φ.phi1_up ω₂ 1 :=
    φ.meas1_up 1 (by norm_num) (by norm_num) le_rfl ω₁ ω₂
  have hdn : φ.phi1_dn ω₁ 1 = φ.phi1_dn ω₂ 1 :=
    φ.meas1_dn 1 (by norm_num) (by norm_num) le_rfl ω₁ ω₂
  rw [hup, hdn]

/-- Self-financing condition (2.1) of arXiv:1312.3917v6 at every `ω` and `t ∈ [0, 3]`. -/
def SelfFinancing (m : StepMarket) (φ : Strategy) : Prop :=
  ∀ ω t, 0 ≤ t → t ≤ 3 →
    φ.phi0_up ω t ≤ stepIntegral m.bid0 m.bid1 m.bid2 (φ.phi1_dn ω) t ∧
    stepIntegral m.ask0 m.ask1 m.ask2 (φ.phi1_up ω) t ≤ φ.phi0_dn ω t

/-- Liquidation value `V_t^{liq,x}` of `(φ⁰, φ¹)` with initial capital `x`. -/
def liqValue (m : StepMarket) (x : ℝ) (φ : Strategy) (ω : Ω) (t : ℝ) : ℝ :=
  x + φ.phi0 ω t + max (φ.phi1 ω t) 0 * m.bid t - max (-φ.phi1 ω t) 0 * m.ask t

/-- `x`-admissibility condition (2.2) at every `t ∈ [0, 3]`. -/
def IsAdmissible (m : StepMarket) (x : ℝ) (φ : Strategy) : Prop :=
  SelfFinancing m φ ∧ ∀ ω t, 0 ≤ t → t ≤ 3 → 0 ≤ liqValue m x φ ω t

/-- Key bound (*): for any self-financing strategy, any `d0` in the `[0, 1)` spread,
any `d1` in both `[1, 2)` and `[2, 3]` spreads, and any `t ∈ [1, 3]`,
`V_t^{liq,x} ≤ x + φ¹_1 · (d1 - d0)`. -/
lemma liqValue_bound {m : StepMarket} {x d0 d1 : ℝ} {φ : Strategy} {ω : Ω} {t : ℝ}
    (hsf : SelfFinancing m φ)
    (hd0_lo : m.bid0 ≤ d0) (hd0_hi : d0 ≤ m.ask0)
    (hd1_lo1 : m.bid1 ≤ d1) (hd1_hi1 : d1 ≤ m.ask1)
    (hd1_lo2 : m.bid2 ≤ d1) (hd1_hi2 : d1 ≤ m.ask2)
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    liqValue m x φ ω t ≤ x + φ.phi1 ω 1 * (d1 - d0) := by
  have ht0 : 0 ≤ t := by linarith
  rcases hsf ω t ht0 ht3 with ⟨hup, hdn⟩
  have hup' : φ.phi0_up ω t ≤ stepIntegral d0 d1 d1 (φ.phi1_dn ω) t :=
    le_trans hup (stepIntegral_mono_price' hd0_lo hd1_lo1 hd1_lo2
      (φ.zero1_dn ω) (φ.mono1_dn ω) ht0 ht3)
  have hdn' : stepIntegral d0 d1 d1 (φ.phi1_up ω) t ≤ φ.phi0_dn ω t :=
    le_trans (stepIntegral_mono_price' hd0_hi hd1_hi1 hd1_hi2
      (φ.zero1_up ω) (φ.mono1_up ω) ht0 ht3) hdn
  have hm1 : min t 1 = 1 := min_eq_right ht1
  have hphi0_bound : φ.phi0 ω t ≤ d0 * (-φ.phi1 ω 1) + d1 * (φ.phi1 ω 1 - φ.phi1 ω t) := by
    unfold Strategy.phi0 Strategy.phi1
    unfold stepIntegral at hup' hdn'
    rw [hm1] at hup' hdn'
    linarith
  have hd1_in_spread : m.bid t ≤ d1 ∧ d1 ≤ m.ask t := by
    unfold StepMarket.bid StepMarket.ask StepMarket.lam StepMarket.S
    have hnot1 : ¬ t < 1 := by linarith
    simp only [hnot1, ↓reduceIte]
    split_ifs
    · exact ⟨hd1_lo1, hd1_hi1⟩
    · exact ⟨hd1_lo2, hd1_hi2⟩
  have hliq_phi1 : max (φ.phi1 ω t) 0 * m.bid t - max (-φ.phi1 ω t) 0 * m.ask t ≤ φ.phi1 ω t * d1 := by
    by_cases hpos : 0 ≤ φ.phi1 ω t
    · have h1 : max (φ.phi1 ω t) 0 = φ.phi1 ω t := max_eq_left hpos
      have h2 : max (-φ.phi1 ω t) 0 = 0 := max_eq_right (by linarith)
      rw [h1, h2]
      nlinarith [hd1_in_spread.1]
    · have h1 : max (φ.phi1 ω t) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (-φ.phi1 ω t) 0 = -φ.phi1 ω t := max_eq_left (by linarith)
      rw [h1, h2]
      nlinarith [hd1_in_spread.2]
  unfold liqValue
  linarith

/-- Stronger bound at `t = 1`: `d1` only needs to lie in the `[1, 2)` spread. -/
lemma liqValue_bound_one {m : StepMarket} {x d0 d1 : ℝ} {φ : Strategy} {ω : Ω}
    (hsf : SelfFinancing m φ)
    (hd0_lo : m.bid0 ≤ d0) (hd0_hi : d0 ≤ m.ask0)
    (hd1_lo1 : m.bid1 ≤ d1) (hd1_hi1 : d1 ≤ m.ask1) :
    liqValue m x φ ω 1 ≤ x + φ.phi1 ω 1 * (d1 - d0) := by
  rcases hsf ω 1 (by norm_num) (by norm_num) with ⟨hup, hdn⟩
  have hup' : φ.phi0_up ω 1 ≤ stepIntegral d0 d1 d1 (φ.phi1_dn ω) 1 := by
    unfold stepIntegral at hup ⊢
    simp only [min_self, show min (1 : ℝ) 2 = 1 by norm_num, sub_self, mul_zero, add_zero] at hup ⊢
    have hA1 : 0 ≤ φ.phi1_dn ω 1 := by linarith [φ.zero1_dn ω, φ.mono1_dn ω 0 1 le_rfl (by norm_num) (by norm_num)]
    nlinarith
  have hdn' : stepIntegral d0 d1 d1 (φ.phi1_up ω) 1 ≤ φ.phi0_dn ω 1 := by
    unfold stepIntegral at hdn ⊢
    simp only [min_self, show min (1 : ℝ) 2 = 1 by norm_num, sub_self, mul_zero, add_zero] at hdn ⊢
    have hA1 : 0 ≤ φ.phi1_up ω 1 := by linarith [φ.zero1_up ω, φ.mono1_up ω 0 1 le_rfl (by norm_num) (by norm_num)]
    nlinarith
  have hphi0_bound : φ.phi0 ω 1 ≤ -d0 * φ.phi1 ω 1 := by
    unfold Strategy.phi0 Strategy.phi1
    unfold stepIntegral at hup' hdn'
    simp only [min_self, show min (1 : ℝ) 2 = 1 by norm_num, sub_self, mul_zero, add_zero] at hup' hdn'
    linarith
  have hliq_phi1 : max (φ.phi1 ω 1) 0 * m.bid 1 - max (-φ.phi1 ω 1) 0 * m.ask 1 ≤ φ.phi1 ω 1 * d1 := by
    have hb : m.bid 1 = m.bid1 := by simp [StepMarket.bid, StepMarket.bid1, StepMarket.lam, StepMarket.S]
    have ha : m.ask 1 = m.ask1 := by simp [StepMarket.ask, StepMarket.ask1, StepMarket.lam, StepMarket.S]
    rw [hb, ha]
    by_cases hpos : 0 ≤ φ.phi1 ω 1
    · rw [max_eq_left hpos, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
  unfold liqValue
  linarith

/-- Definition 2.2 (NUPBR): `{V_T^{liq,1} : φ ∈ A_1(λ; S)}` is bounded in probability. -/
def NUPBR (m : StepMarket) : Prop :=
  ∀ ε > 0, ∃ K > 0, ∀ φ, IsAdmissible m 1 φ → P {ω | K < liqValue m 1 φ ω 3} ≤ ε

/-- Boundedness of the stock position (bound `M` in Definition 2.3). -/
def IsBoundedStock (φ : Strategy) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ ω t, 0 ≤ t → t ≤ 3 → |φ.phi1 ω t| ≤ M

/-- Definition 2.3 (NLABP): there exists an increasing sequence of stopping times `τ_n ↑ 3`
(with `P(τ_n = 3) → 1`) such that for every `n`, there is no arbitrage at `τ_n` for
self-financing portfolios with bounded stock positions. -/
def NLABP (m : StepMarket) : Prop :=
  ∃ τ : ℕ → Ω → ℝ,
    (∀ n, IsStoppingTime (τ n)) ∧
    (∀ n ω, τ n ω ≤ τ (n + 1) ω) ∧
    (∀ ω, ∃ N0, ∀ n ≥ N0, τ n ω = 3) ∧
    Tendsto (fun n => P {ω | τ n ω = 3}) atTop (nhds 1) ∧
    (∀ n φ, SelfFinancing m φ → IsBoundedStock φ →
      P {ω | liqValue m 0 φ ω (τ n ω) < 0} = 0 →
      P {ω | liqValue m 0 φ ω (τ n ω) ≠ 0} = 0)

/-- Stronger NLABP without the stock position bound `M`. -/
def NLABP_Unbounded (m : StepMarket) : Prop :=
  ∃ τ : ℕ → Ω → ℝ,
    (∀ n, IsStoppingTime (τ n)) ∧
    (∀ n ω, τ n ω ≤ τ (n + 1) ω) ∧
    (∀ ω, ∃ N0, ∀ n ≥ N0, τ n ω = 3) ∧
    Tendsto (fun n => P {ω | τ n ω = 3}) atTop (nhds 1) ∧
    (∀ n φ, SelfFinancing m φ →
      P {ω | liqValue m 0 φ ω (τ n ω) < 0} = 0 →
      P {ω | liqValue m 0 φ ω (τ n ω) ≠ 0} = 0)

lemma NLABP_of_unbounded {m : StepMarket} (h : NLABP_Unbounded m) : NLABP m := by
  rcases h with ⟨τ, hst, hmono, hstat, hlim, hna⟩
  exact ⟨τ, hst, hmono, hstat, hlim, fun n φ hsf _ hpos => hna n φ hsf hpos⟩

/-- Definition 2.5 (robust sense): there exists `m'` with both spread gaps uniformly bounded
away from `0` such that `NUPBR m'` and `NLABP m'` hold. -/
def RobustGap (m m' : StepMarket) : Prop :=
  ∃ δ > 0, ∀ t, 0 ≤ t → t ≤ 3 →
    δ ≤ m.ask t - m'.ask t ∧ δ ≤ m'.bid t - m.bid t

def RobustNUPBR (m : StepMarket) : Prop :=
  ∃ m', RobustGap m m' ∧ NUPBR m'

def RobustNLABP (m : StepMarket) : Prop :=
  ∃ m', RobustGap m m' ∧ NLABP m'

/-- Simultaneous robust (1): the same `(S', λ')` satisfies both `NUPBR` and `NLABP`. -/
def RobustCondition1 (m : StepMarket) : Prop :=
  ∃ m', RobustGap m m' ∧ NUPBR m' ∧ NLABP_Unbounded m'

/-! ## Martingales, CLMS, and SCLMS (Definition 1.2) -/

/-- Expectation of a random variable `X : Ω → ℝ`. -/
def E (X : Ω → ℝ) : ℝ := ∑' k : Ω, prob k * X k

/-- Martingale property on `[0, 3]` with respect to `F` and `prob`. -/
def IsMartingale (X : Ω → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → t ≤ 3 → Summable (fun k => prob k * X k t)) ∧
  (∀ s t, 0 ≤ s → s ≤ t → t ≤ 3 →
    ∀ A ∈ F s,
      (∑' k : Ω, if k ∈ A then prob k * X k t else 0) =
      (∑' k : Ω, if k ∈ A then prob k * X k s else 0))

lemma martingale_eq_at_one_two {X : Ω → ℝ → ℝ} (hM : IsMartingale X) :
    ∀ k : Ω, X k 2 = X k 1 := by
  intro k
  have hmem : ({k} : Set Ω) ∈ F 1 := by simp [F]
  have heq := hM.2 1 2 (by norm_num) (by norm_num) (by norm_num) {k} hmem
  have hL : (∑' j : Ω, @ite ℝ (j ∈ ({k} : Set Ω)) (Classical.propDecidable _) (prob j * X j 2) 0) =
      prob k * X k 2 := by
    rw [tsum_eq_single k]; · simp
    · intro j hj; simp [hj]
  have hR : (∑' j : Ω, @ite ℝ (j ∈ ({k} : Set Ω)) (Classical.propDecidable _) (prob j * X j 1) 0) =
      prob k * X k 1 := by
    rw [tsum_eq_single k]; · simp
    · intro j hj; simp [hj]
  have heq' : prob k * X k 2 = prob k * X k 1 := by
    exact hL.symm.trans (heq.trans hR)
  exact mul_left_cancel₀ (prob_pos k).ne' heq'

lemma martingale_expectation_eq {X : Ω → ℝ → ℝ} (hM : IsMartingale X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    E (fun k => X k t) = E (fun k => X k 0) := by
  have hmem : (Set.univ : Set Ω) ∈ F 0 := by simp [F]
  have heq := hM.2 0 t le_rfl ht0 ht3 Set.univ hmem
  simpa [E] using heq

/-- Definition 1.2 (CLMS): a consistent local martingale system `(S̃, Z)`.
We omit the requirement that `S̃` is a semimartingale, making the class strictly larger
(so nonexistence is strictly stronger). We also only require the localizing sequence
`σ_m` to be nondecreasing with `σ_m(ω) → 3` for every `ω` (without requiring `σ_m = 3`
eventually). -/
structure CLMS (m : StepMarket) where
  S_tilde : Ω → ℝ → ℝ
  Z : Ω → ℝ → ℝ
  σ : ℕ → Ω → ℝ
  S_tilde_in_spread : ∀ ω t, 0 ≤ t → t ≤ 3 → m.bid t ≤ S_tilde ω t ∧ S_tilde ω t ≤ m.ask t
  Z_pos : ∀ ω t, 0 ≤ t → t ≤ 3 → 0 < Z ω t
  Z_zero : ∀ ω, Z ω 0 = 1
  S_tilde_zero_const : ∀ ω₁ ω₂, S_tilde ω₁ 0 = S_tilde ω₂ 0
  σ_stop : ∀ n, IsStoppingTime (σ n)
  σ_mono : ∀ n ω, σ n ω ≤ σ (n + 1) ω
  σ_tendsto : ∀ ω, Tendsto (fun n => σ n ω) atTop (nhds 3)
  Z_stopped_mg : ∀ n, IsMartingale (fun ω t => Z ω (min t (σ n ω)))
  SZ_stopped_mg : ∀ n, IsMartingale (fun ω t => S_tilde ω (min t (σ n ω)) * Z ω (min t (σ n ω)))

/-- Strictly consistent local martingale system (SCLMS): a CLMS with `S̃` strictly inside
the bid–ask spread. -/
structure SCLMS (m : StepMarket) extends CLMS m where
  S_tilde_strict : ∀ ω t, 0 ≤ t → t ≤ 3 → m.bid t < S_tilde ω t ∧ S_tilde ω t < m.ask t

/-! ## The counterexample market -/

/-- Original market: `S = (1, 2, 4)` and `λ = 1/2`. -/
def market : StepMarket where
  S0 := 1
  S1 := 2
  S2 := 4
  lam0 := 1 / 2
  lam1 := 1 / 2
  lam2 := 1 / 2
  S0_pos := by norm_num
  S1_pos := by norm_num
  S2_pos := by norm_num
  lam0_pos := by norm_num
  lam1_pos := by norm_num
  lam2_pos := by norm_num
  lam0_lt_one := by norm_num
  lam1_lt_one := by norm_num
  lam2_lt_one := by norm_num

/-- Smaller-cost market: `S' = S = (1, 2, 4)` and `λ' = 2/5`. -/
def market' : StepMarket where
  S0 := 1
  S1 := 2
  S2 := 4
  lam0 := 2 / 5
  lam1 := 2 / 5
  lam2 := 2 / 5
  S0_pos := by norm_num
  S1_pos := by norm_num
  S2_pos := by norm_num
  lam0_pos := by norm_num
  lam1_pos := by norm_num
  lam2_pos := by norm_num
  lam0_lt_one := by norm_num
  lam1_lt_one := by norm_num
  lam2_lt_one := by norm_num

/-- Both spread gaps in Definition 2.5 are at least `1/10`. -/
lemma market_robust_gap : RobustGap market market' := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro t _ _
  unfold StepMarket.ask StepMarket.bid StepMarket.lam StepMarket.S market market'
  split_ifs <;> norm_num

/-- Deterministic bound `V_3^{liq,1} ≤ 28/3` for every `1`-admissible strategy in `market'`. -/
lemma market'_liq_bound (φ : Strategy) (hadm : IsAdmissible market' 1 φ) (ω : Ω) :
    liqValue market' 1 φ ω 3 ≤ 28 / 3 := by
  have h1 : 0 ≤ 1 + φ.phi1 ω 1 * ((6 / 5 : ℝ) - 27 / 20) := by
    have hlo := hadm.2 ω 1 (by norm_num) (by norm_num)
    have hhi := liqValue_bound_one (m := market') (x := 1) (d0 := 27 / 20) (d1 := 6 / 5)
      (φ := φ) (ω := ω) hadm.1
      (by norm_num [StepMarket.bid0, market']) (by norm_num [StepMarket.ask0, market'])
      (by norm_num [StepMarket.bid1, market']) (by norm_num [StepMarket.ask1, market'])
    linarith
  have h_le : φ.phi1 ω 1 ≤ 20 / 3 := by linarith
  have h3 := liqValue_bound (m := market') (x := 1) (d0 := 27 / 20) (d1 := 13 / 5)
    (φ := φ) (ω := ω) (t := 3) hadm.1
    (by norm_num [StepMarket.bid0, market']) (by norm_num [StepMarket.ask0, market'])
    (by norm_num [StepMarket.bid1, market']) (by norm_num [StepMarket.ask1, market'])
    (by norm_num [StepMarket.bid2, market']) (by norm_num [StepMarket.ask2, market'])
    (by norm_num) (by norm_num)
  linarith

lemma market'_NUPBR : NUPBR market' := by
  intro ε hε
  refine ⟨28 / 3, by norm_num, ?_⟩
  intro φ hadm
  have hempty : {ω : Ω | (28 / 3 : ℝ) < liqValue market' 1 φ ω 3} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact market'_liq_bound φ hadm ω
  rw [hempty]
  simp only [P, Set.mem_empty_iff_false, ↓reduceIte, tsum_zero]
  exact hε.le

/-- Stopping times `τ_n = 3` on `{k < n + 1}` (i.e. `N ≤ n + 1`) and `1` otherwise. -/
def tau (n : ℕ) (k : Ω) : ℝ :=
  if k < n + 1 then 3 else 1

lemma tau_isStoppingTime (n : ℕ) : IsStoppingTime (tau n) := by
  constructor
  · intro k
    unfold tau
    split_ifs <;> norm_num
  · intro t _ _
    unfold F tau
    by_cases ht1 : t < 1
    · have hemp : {k : Ω | (if k < n + 1 then (3 : ℝ) else 1) ≤ t} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        split_ifs <;> linarith
      simp only [ht1, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inl hemp
    · simp [ht1]

lemma tau_mono (n : ℕ) (k : Ω) : tau n k ≤ tau (n + 1) k := by
  unfold tau
  by_cases h1 : k < n + 1
  · have h2 : k < n + 1 + 1 := Nat.lt_succ_of_lt h1
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> linarith

lemma tau_stationary (k : Ω) : ∃ N0, ∀ n ≥ N0, tau n k = 3 := by
  refine ⟨k, fun n hn => ?_⟩
  unfold tau
  have : k < n + 1 := Nat.lt_succ_of_le hn
  simp [this]

lemma P_tau_eq_three (n : ℕ) : P {k : Ω | tau n k = 3} = 1 - (1 / 2 : ℝ) ^ (n + 1) := by
  have hcompl : {k : Ω | tau n k = 3} = (Finset.range (n + 1) : Set Ω) := by
    ext k
    simp [tau]
  rw [hcompl]
  unfold P
  have hsum : (∑' k : Ω, @ite ℝ (k ∈ (Finset.range (n + 1) : Set Ω)) (Classical.propDecidable _) (prob k) 0) =
      ∑ k ∈ Finset.range (n + 1), prob k := by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ∈ (Finset.range (n + 1) : Set Ω) := Finset.mem_coe.mpr hk
      rw [ite_eq_left hk']
    · intro k hk
      have hk' : k ∉ (Finset.range (n + 1) : Set Ω) := fun h => hk (Finset.mem_coe.mp h)
      rw [ite_eq_right hk']
  calc (∑' k : Ω, @ite ℝ (k ∈ (Finset.range (n + 1) : Set Ω)) (Classical.propDecidable _) (prob k) 0)
      = ∑ k ∈ Finset.range (n + 1), prob k := hsum
    _ = 1 - (1 / 2 : ℝ) ^ (n + 1) := by
        clear hcompl hsum
        induction n with
        | zero =>
          simp [prob]
          norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          unfold prob
          ring

lemma tendsto_P_tau_eq_three : Tendsto (fun n => P {k : Ω | tau n k = 3}) atTop (nhds 1) := by
  simp_rw [P_tau_eq_three]
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
  simpa using hsub

lemma market'_NLABP_Unbounded : NLABP_Unbounded market' := by
  refine ⟨tau, tau_isStoppingTime, tau_mono, tau_stationary, tendsto_P_tau_eq_three, ?_⟩
  intro n φ hsf hnonneg
  have hnonneg_all : ∀ k, ¬ (liqValue market' 0 φ k (tau n k) < 0) :=
    (ae_iff_all (fun k => ¬ (liqValue market' 0 φ k (tau n k) < 0))).mp (by simpa using hnonneg)
  -- From ω = n + 1 (where τ_n = 1), get h ≤ 0.
  have h_le : φ.phi1 0 1 ≤ 0 := by
    have hval : 0 ≤ liqValue market' 0 φ (n + 1) 1 := by
      have := hnonneg_all (n + 1)
      simp only [tau, lt_self_iff_false, ↓reduceIte, not_lt] at this
      exact this
    have hb := liqValue_bound_one (m := market') (x := 0) (d0 := 27 / 20) (d1 := 5 / 4)
      (φ := φ) (ω := n + 1) hsf
      (by norm_num [StepMarket.bid0, market']) (by norm_num [StepMarket.ask0, market'])
      (by norm_num [StepMarket.bid1, market']) (by norm_num [StepMarket.ask1, market'])
    rw [φ.phi1_one_const (n + 1) 0] at hb
    linarith
  -- From ω = 0 (where τ_n = 3), get h ≥ 0.
  have h_ge : 0 ≤ φ.phi1 0 1 := by
    have hval : 0 ≤ liqValue market' 0 φ 0 3 := by
      have := hnonneg_all 0
      have hlt : 0 < n + 1 := Nat.succ_pos n
      simp only [tau, hlt, ↓reduceIte, not_lt] at this
      exact this
    have hb := liqValue_bound (m := market') (x := 0) (d0 := 27 / 20) (d1 := 13 / 5)
      (φ := φ) (ω := 0) (t := 3) hsf
      (by norm_num [StepMarket.bid0, market']) (by norm_num [StepMarket.ask0, market'])
      (by norm_num [StepMarket.bid1, market']) (by norm_num [StepMarket.ask1, market'])
      (by norm_num [StepMarket.bid2, market']) (by norm_num [StepMarket.ask2, market'])
      (by norm_num) (by norm_num)
    linarith
  have h_zero : φ.phi1 0 1 = 0 := le_antisymm h_le h_ge
  -- Therefore V_{τ_n}^{liq,0} ≤ 0 everywhere, hence = 0 everywhere.
  rw [P_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  intro ω hne
  have hge0 : 0 ≤ liqValue market' 0 φ ω (tau n ω) := not_lt.mp (hnonneg_all ω)
  have hle0 : liqValue market' 0 φ ω (tau n ω) ≤ 0 := by
    unfold tau
    split_ifs
    · have hb := liqValue_bound (m := market') (x := 0) (d0 := 27 / 20) (d1 := 13 / 5)
        (φ := φ) (ω := ω) (t := 3) hsf
        (by norm_num [StepMarket.bid0, market']) (by norm_num [StepMarket.ask0, market'])
        (by norm_num [StepMarket.bid1, market']) (by norm_num [StepMarket.ask1, market'])
        (by norm_num [StepMarket.bid2, market']) (by norm_num [StepMarket.ask2, market'])
        (by norm_num) (by norm_num)
      rw [φ.phi1_one_const ω 0, h_zero] at hb
      linarith
    · have hb := liqValue_bound_one (m := market') (x := 0) (d0 := 27 / 20) (d1 := 5 / 4)
        (φ := φ) (ω := ω) hsf
        (by norm_num [StepMarket.bid0, market']) (by norm_num [StepMarket.ask0, market'])
        (by norm_num [StepMarket.bid1, market']) (by norm_num [StepMarket.ask1, market'])
      rw [φ.phi1_one_const ω 0, h_zero] at hb
      linarith
  exact hne (le_antisymm hle0 hge0)

/-- Every stopping time `σ` with `σ(0) ≥ 1` satisfies `σ(ω) ≥ 1` for all `ω`. -/
lemma stoppingTime_ge_one_of_zero {σ : Ω → ℝ} (hσ : IsStoppingTime σ) (h0 : 1 ≤ σ 0) :
    ∀ ω, 1 ≤ σ ω := by
  intro ω
  by_contra hlt
  push Not at hlt
  have ht0 : 0 ≤ σ ω := (hσ.1 ω).1
  have ht3 : σ ω ≤ 3 := (hσ.1 ω).2
  have hmem := hσ.2 (σ ω) ht0 ht3
  simp only [F, hlt, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hemp | huniv
  · have hω : ω ∈ ({k : Ω | σ k ≤ σ ω} : Set Ω) := by simp
    rw [hemp] at hω
    exact hω
  · have hzero : (0 : Ω) ∈ ({k : Ω | σ k ≤ σ ω} : Set Ω) := by rw [huniv]; trivial
    simp only [Set.mem_ofPred_eq] at hzero
    linarith

/-- No CLMS exists for `market`. -/
lemma market_no_CLMS : ¬ Nonempty (CLMS market) := by
  rintro ⟨c⟩
  -- Pick `n1` such that `σ n1 0 ≥ 1`, hence `σ n1 ω ≥ 1` for all `ω`.
  have hev1 : ∃ n1, 1 ≤ c.σ n1 0 := by
    have h := (c.σ_tendsto 0).eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) < 3))
    exact h.exists
  rcases hev1 with ⟨n1, hn1⟩
  have hσ_ge_one : ∀ ω, 1 ≤ c.σ n1 ω := stoppingTime_ge_one_of_zero (c.σ_stop n1) hn1
  -- Step 1: E[Z_1] = 1 and E[S̃_1 Z_1] = S̃_0 ≤ 3/2.
  have hEZ1 : E (fun ω => c.Z ω 1) = 1 := by
    have h := martingale_expectation_eq (c.Z_stopped_mg n1) (t := 1) (by norm_num) (by norm_num)
    have hL : (fun ω => c.Z ω (min 1 (c.σ n1 ω))) = (fun ω => c.Z ω 1) := by
      ext ω; rw [min_eq_left (hσ_ge_one ω)]
    have hR : (fun ω => c.Z ω (min 0 (c.σ n1 ω))) = (fun _ => (1 : ℝ)) := by
      ext ω; rw [min_eq_left (c.σ_stop n1 |>.1 ω |>.1), c.Z_zero ω]
    rw [hL, hR] at h
    simpa [E, tsum_prob] using h
  have hESZ1 : E (fun ω => c.S_tilde ω 1 * c.Z ω 1) = c.S_tilde 0 0 := by
    have h := martingale_expectation_eq (c.SZ_stopped_mg n1) (t := 1) (by norm_num) (by norm_num)
    have hL : (fun ω => c.S_tilde ω (min 1 (c.σ n1 ω)) * c.Z ω (min 1 (c.σ n1 ω))) =
        (fun ω => c.S_tilde ω 1 * c.Z ω 1) := by
      ext ω; rw [min_eq_left (hσ_ge_one ω)]
    have hR : (fun ω => c.S_tilde ω (min 0 (c.σ n1 ω)) * c.Z ω (min 0 (c.σ n1 ω))) =
        (fun _ => c.S_tilde 0 0) := by
      ext ω
      rw [min_eq_left (c.σ_stop n1 |>.1 ω |>.1), c.Z_zero ω, mul_one, c.S_tilde_zero_const ω 0]
    rw [hL, hR] at h
    simpa [E, tsum_mul_right, tsum_prob] using h
  -- Step 2: For each ω, choose m such that σ_m(ω) ≥ 2 to deduce Z_2(ω) = Z_1(ω) and S̃_2(ω) Z_2(ω) = S̃_1(ω) Z_1(ω).
  have hS1_ge_2 : ∀ ω, 2 ≤ c.S_tilde ω 1 := by
    intro ω
    have hev2 : ∃ m, 2 ≤ c.σ m ω := by
      have h := (c.σ_tendsto ω).eventually (Ici_mem_nhds (by norm_num : (2 : ℝ) < 3))
      exact h.exists
    rcases hev2 with ⟨m, hm⟩
    have hm1 : 1 ≤ c.σ m ω := by linarith
    have hZeq : c.Z ω 2 = c.Z ω 1 := by
      have h := martingale_eq_at_one_two (c.Z_stopped_mg m) ω
      simpa [min_eq_left hm, min_eq_left hm1] using h
    have hSZeq : c.S_tilde ω 2 * c.Z ω 2 = c.S_tilde ω 1 * c.Z ω 1 := by
      have h := martingale_eq_at_one_two (c.SZ_stopped_mg m) ω
      simpa [min_eq_left hm, min_eq_left hm1] using h
    rw [hZeq] at hSZeq
    have hZ1pos : 0 < c.Z ω 1 := c.Z_pos ω 1 (by norm_num) (by norm_num)
    have hSeq : c.S_tilde ω 2 = c.S_tilde ω 1 := mul_right_cancel₀ hZ1pos.ne' hSZeq
    have hbid2 : 2 ≤ c.S_tilde ω 2 := by
      have h := (c.S_tilde_in_spread ω 2 (by norm_num) (by norm_num)).1
      norm_num [StepMarket.bid, StepMarket.lam, StepMarket.S, market] at h
      exact h
    linarith
  -- Step 3: 2 = 2 E[Z_1] ≤ E[S̃_1 Z_1] = S̃_0 ≤ 3/2, contradiction.
  have hSummZ1 : Summable (fun ω => prob ω * c.Z ω 1) := by
    have h := (c.Z_stopped_mg n1).1 1 (by norm_num) (by norm_num)
    convert h using 1; ext ω; dsimp only; rw [min_eq_left (hσ_ge_one ω)]
  have hSummSZ1 : Summable (fun ω => prob ω * (c.S_tilde ω 1 * c.Z ω 1)) := by
    have h := (c.SZ_stopped_mg n1).1 1 (by norm_num) (by norm_num)
    convert h using 1; ext ω; dsimp only; rw [min_eq_left (hσ_ge_one ω)]
  have hlow : 2 * E (fun ω => c.Z ω 1) ≤ E (fun ω => c.S_tilde ω 1 * c.Z ω 1) := by
    unfold E
    rw [← tsum_mul_left]
    refine (hSummZ1.mul_left 2).tsum_le_tsum (fun ω => ?_) hSummSZ1
    have hZpos : 0 ≤ c.Z ω 1 := (c.Z_pos ω 1 (by norm_num) (by norm_num)).le
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hS1_ge_2 ω) hZpos) (prob_nonneg ω)
    linarith
  have hS0_le : c.S_tilde 0 0 ≤ 3 / 2 := by
    have := (c.S_tilde_in_spread 0 0 le_rfl (by norm_num)).2
    norm_num [StepMarket.ask, StepMarket.lam, StepMarket.S, market] at this
    exact this
  linarith

/-! ## Main theorem -/

/-- Main counterexample theorem: the deterministic step-price market `market` satisfies
robust `NUPBR` and robust `NLABP` (even simultaneously for the same `(S', λ')` and even
without any stock-position bound `M`), yet admits no `CLMS` and therefore no `SCLMS`. -/
theorem bayraktar_yu_erratum_counterexample :
    RobustCondition1 market ∧
    RobustNUPBR market ∧
    RobustNLABP market ∧
    ¬ Nonempty (CLMS market) ∧
    ¬ Nonempty (SCLMS market) := by
  have hc1 : RobustCondition1 market :=
    ⟨market', market_robust_gap, market'_NUPBR, market'_NLABP_Unbounded⟩
  have hnupbr : RobustNUPBR market :=
    ⟨market', market_robust_gap, market'_NUPBR⟩
  have hnlabp : RobustNLABP market :=
    ⟨market', market_robust_gap, NLABP_of_unbounded market'_NLABP_Unbounded⟩
  have hnoCLMS : ¬ Nonempty (CLMS market) := market_no_CLMS
  have hnoSCLMS : ¬ Nonempty (SCLMS market) := fun ⟨s⟩ => hnoCLMS ⟨s.toCLMS⟩
  exact ⟨hc1, hnupbr, hnlabp, hnoCLMS, hnoSCLMS⟩

/-! ## Concrete open arbitrage at `T = 3` under original cost `λ = 1/2` -/

/-- Buy 1 share at `t = 0+` (cost `3/2`), sell 1 share at `t = 2+` (proceeds `2`). -/
def openArbStrategy : Strategy where
  phi0_up := fun _ t => if t ≤ 2 then 0 else 2
  phi0_dn := fun _ t => if t ≤ 0 then 0 else 3 / 2
  phi1_up := fun _ t => if t ≤ 0 then 0 else 1
  phi1_dn := fun _ t => if t ≤ 2 then 0 else 1
  zero0_up := by intro _; simp
  zero0_dn := by intro _; simp
  zero1_up := by intro _; simp
  zero1_dn := by intro _; simp
  mono0_up := by intro _ s t _ hst _; split_ifs <;> linarith
  mono0_dn := by intro _ s t _ hst _; split_ifs <;> linarith
  mono1_up := by intro _ s t _ hst _; split_ifs <;> linarith
  mono1_dn := by intro _ s t _ hst _; split_ifs <;> linarith
  meas0_up := by intro t _ _ _ _ _; rfl
  meas0_dn := by intro t _ _ _ _ _; rfl
  meas1_up := by intro t _ _ _ _ _; rfl
  meas1_dn := by intro t _ _ _ _ _; rfl

/-- The open-arbitrage strategy is self-financing and `1`-admissible for `market`,
with terminal liquidation value `3/2` (gain `1/2` for sure). -/
theorem open_arbitrage_at_T :
    IsAdmissible market 1 openArbStrategy ∧
    ∀ ω, liqValue market 1 openArbStrategy ω 3 = 3 / 2 := by
  constructor
  · constructor
    · intro ω t ht0 ht3
      unfold stepIntegral
      have hbd : market.bid0 = 1 / 2 ∧ market.bid1 = 1 ∧ market.bid2 = 2 ∧
          market.ask0 = 3 / 2 ∧ market.ask1 = 3 ∧ market.ask2 = 6 := by
        norm_num [StepMarket.bid0, StepMarket.bid1, StepMarket.bid2,
          StepMarket.ask0, StepMarket.ask1, StepMarket.ask2, market]
      rcases hbd with ⟨hb0, hb1, hb2, ha0, ha1, ha2⟩
      rw [hb0, hb1, hb2, ha0, ha1, ha2]
      dsimp only [openArbStrategy]
      by_cases h0 : t ≤ 0
      · have hteq : t = 0 := le_antisymm h0 ht0
        subst hteq; norm_num
      · by_cases h1 : t < 1
        · have hm1 : min t 1 = t := min_eq_left h1.le
          have hm2 : min t 2 = t := min_eq_left (by linarith)
          have hnot2 : ¬ t ≤ 0 := h0
          have hle2 : t ≤ 2 := by linarith
          rw [hm1, hm2]; simp only [hnot2, hle2, ↓reduceIte]; constructor <;> norm_num
        · by_cases h2 : t ≤ 2
          · have hm1 : min t 1 = 1 := min_eq_right (by linarith)
            have hm2 : min t 2 = t := min_eq_left h2
            rw [hm1, hm2]
            have h1_le2 : (1 : ℝ) ≤ 2 := by norm_num
            have hnot1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
            simp only [h0, h2, h1_le2, hnot1, ↓reduceIte]; constructor <;> norm_num
          · have hm1 : min t 1 = 1 := min_eq_right (by linarith)
            have hm2 : min t 2 = 2 := min_eq_right (by linarith)
            rw [hm1, hm2]
            have h1_le2 : (1 : ℝ) ≤ 2 := by norm_num
            have hnot1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
            have hnot2 : ¬ (2 : ℝ) ≤ 0 := by norm_num
            simp only [h0, h2, h1_le2, hnot1, hnot2, le_rfl, ↓reduceIte]; constructor <;> norm_num
    · intro ω t ht0 ht3
      unfold liqValue Strategy.phi0 Strategy.phi1 StepMarket.bid StepMarket.ask
        StepMarket.lam StepMarket.S market
      dsimp only [openArbStrategy]
      by_cases h0 : t ≤ 0
      · have hteq : t = 0 := le_antisymm h0 ht0
        subst hteq; norm_num
      · by_cases h1 : t < 1
        · have h2 : t ≤ 2 := by linarith
          simp only [h0, h1, h2, ↓reduceIte]; norm_num
        · by_cases h2 : t ≤ 2
          · by_cases h2lt : t < 2
            · simp only [h0, h1, h2, h2lt, ↓reduceIte]; norm_num
            · simp only [h0, h1, h2, h2lt, ↓reduceIte]; norm_num
          · have h2lt : ¬ t < 2 := by linarith
            simp only [h0, h1, h2, h2lt, ↓reduceIte]; norm_num
  · intro ω
    unfold liqValue Strategy.phi0 Strategy.phi1 openArbStrategy
      StepMarket.bid StepMarket.ask StepMarket.lam StepMarket.S market
    norm_num

#print axioms bayraktar_yu_erratum_counterexample
#print axioms open_arbitrage_at_T

end

end BayraktarYuErratum
