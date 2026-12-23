import Mathlib

set_option autoImplicit false

/-!
# Wave 51 — DiscreteVilleThermo (19th Lean 4 Module)

Self-contained Lean 4 formalization closing the discrete-time core of external-review
finding **V21-06 (P1)** over Mathlib `MeasureTheory`:

1. **Discrete Shannon entropy, KL divergence (Gibbs' inequality), and chain-rule balance**
   - `klDiv_nonneg`: `0 ≤ D_KL(p ‖ q)` for probability mass functions `p, q` (`0 ≤ p`, `0 < q`).
   - `klDiv_eq_zero_iff`: `D_KL(p ‖ q) = 0 ↔ ∀ x, p x = q x` under positive support.
   - `shannonEntropy_nonneg`: `0 ≤ H(p)`.
   - `shannonEntropy_chain_rule`: `H(X, Y) = H(Y) + H(X | Y)` exactly.
   - `mutualInfo_eq_klDiv`: `I(X; Y) = D_KL(p_{X,Y} ‖ p_X ⊗ p_Y) = H(X) - H(X | Y)`.
   - `condEntropy_le_shannonEntropy`: `H(X | Y) ≤ H(X)` (information never hurts).
2. **Nonnegative supermartingale Doob–Ville maximal inequality (`MeasureTheory`)**
   - `doob_ville_maximal_ineq_general`: for any finite measure `μ` and nonnegative
     `Supermartingale E 𝒢 μ`, `ε * μ {ε ≤ sup_{k ≤ N} E_k} ≤ ENNReal.ofReal (∫ E_0 ∂μ)`.
   - `doob_ville_maximal_ineq`: for a probability measure `μ`, `E_0 = 1`, and `α > 0`,
     `μ.real {1/α ≤ sup_{k ≤ N} E_k} ≤ α` (and the `ENNReal` form `μ {...} ≤ ENNReal.ofReal α`).
3. **Discrete public disclosure jump e-value `e(μ) = f_prev(μ) / f_post(μ)`**
   - `expect_jumpEVal_le_one`: `E_{post}[f_prev / f_post] ≤ 1` (allowing zero posterior mass).
   - `expect_jumpEVal_eq_one_of_equiv_support`: exact unit expectation `= 1` under
     equivalent support (`∀ x, f_post x = 0 → f_prev x = 0`).
   - `bayes_jumpEVal_le_one` and `bayes_jumpEVal_eq_one`: Bayes disclosure likelihood-ratio
     expectation bound `≤ 1` and exact equality `= 1` under positive likelihood.
4. **Semantic witnesses** (zero `sorry`, zero `admit`, zero `native_decide`).

All axioms are strictly a subset of `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

namespace Wave51.DiscreteVilleThermo

open Finset BigOperators MeasureTheory ProbabilityTheory NNReal ENNReal

/-! ## Part (a): Finite / Discrete Shannon Entropy, KL Divergence, and Chain Rule -/

section Entropy

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Discrete Shannon entropy `H(p) = -∑ x, p x * log (p x)` (with Lean's `0 * log 0 = 0`). -/
def shannonEntropy (p : X → ℝ) : ℝ :=
  -∑ x : X, p x * Real.log (p x)

/-- Discrete Kullback–Leibler divergence `D_KL(p ‖ q) = ∑ x, p x * log (p x / q x)`. -/
def klDiv (p q : X → ℝ) : ℝ :=
  ∑ x : X, p x * Real.log (p x / q x)

/-- Helper: elementary Gibbs term inequality `q - p ≤ p * log (p / q)` for `0 ≤ p`, `0 < q`. -/
lemma gibbs_term_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp
    linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hr : 0 < q / p := div_pos hq hp_pos
    have hlog := Real.log_le_sub_one_of_pos hr
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hinv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hmul
    have hrhs : p * (q / p - 1) = q - p := by
      field_simp [hp_pos.ne']
    linarith

/-- Strict version of the Gibbs term inequality: equality holds iff `p = q` when `0 < p, q`. -/
lemma gibbs_term_eq_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Real.log (p / q) = p - q ↔ p = q := by
  constructor
  · intro heq
    have hr : 0 < q / p := div_pos hq hp
    have hlog_eq : Real.log (q / p) = q / p - 1 := by
      have hinv : Real.log (q / p) = -Real.log (p / q) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have h1 : p * (-Real.log (p / q)) = p * (q / p - 1) := by
        have h2 : p * (q / p - 1) = q - p := by field_simp [hp.ne']
        linarith
      exact mul_left_cancel₀ hp.ne' h1
    by_contra hne
    have hne1 : q / p ≠ 1 := by
      intro h
      apply hne
      field_simp [hp.ne'] at h
      linarith
    have hlt := Real.log_lt_sub_one_of_pos hr hne1
    linarith
  · intro h
    subst h
    simp [div_self hp.ne']

/-- **Gibbs' inequality**: `0 ≤ D_KL(p ‖ q)` for probability mass functions with `0 ≤ p`, `0 < q`. -/
theorem klDiv_nonneg {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1) :
    0 ≤ klDiv p q := by
  unfold klDiv
  have hsum : ∑ x : X, (p x - q x) ≤ ∑ x : X, p x * Real.log (p x / q x) :=
    Finset.sum_le_sum fun x _ => gibbs_term_le (hp x) (hq x)
  rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self] at hsum
  exact hsum

/-- **Gibbs' equality characterization**: under strictly positive PMFs, `D_KL(p ‖ q) = 0 ↔ p = q`. -/
theorem klDiv_eq_zero_iff {p q : X → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1) :
    klDiv p q = 0 ↔ ∀ x, p x = q x := by
  constructor
  · intro hzero
    unfold klDiv at hzero
    have hdiff_zero : ∑ x : X, (p x * Real.log (p x / q x) - (p x - q x)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hzero, hp_sum, hq_sum]
      ring
    have hnn : ∀ x ∈ (Finset.univ : Finset X),
        0 ≤ p x * Real.log (p x / q x) - (p x - q x) := by
      intro x _
      linarith [gibbs_term_le (hp x).le (hq x)]
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_zero
    intro x
    have hx := hpt x (Finset.mem_univ x)
    exact (gibbs_term_eq_iff (hp x) (hq x)).mp (by linarith)
  · intro heq
    unfold klDiv
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [heq x, div_self (hq x).ne', Real.log_one, mul_zero]

/-- **Nonnegativity of discrete Shannon entropy**: `0 ≤ H(p)` for any PMF `p`. -/
theorem shannonEntropy_nonneg {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : X, p x = 1) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  have hle1 : ∀ x : X, p x ≤ 1 := by
    intro x
    calc p x ≤ ∑ y : X, p y := Finset.single_le_sum (fun y _ => hp y) (Finset.mem_univ x)
      _ = 1 := hp_sum
  have hterm : ∀ x : X, p x * Real.log (p x) ≤ 0 := by
    intro x
    by_cases h0 : p x = 0
    · simp [h0]
    · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm h0)
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (hle1 x))
  have hsum : ∑ x : X, p x * Real.log (p x) ≤ 0 :=
    Finset.sum_nonpos fun x _ => hterm x
  linarith

/-- Marginal distribution on the first coordinate `X`. -/
def marginalX (p : X × Y → ℝ) (x : X) : ℝ :=
  ∑ y : Y, p (x, y)

/-- Marginal distribution on the second coordinate `Y`. -/
def marginalY (p : X × Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, p (x, y)

/-- Conditional Shannon entropy `H(X | Y) = -∑_{x,y} p(x,y) * log (p(x,y) / p_Y(y))`. -/
def condEntropy (p : X × Y → ℝ) : ℝ :=
  -∑ xy : X × Y, p xy * Real.log (p xy / marginalY p xy.2)

/-- Conditional entropy is nonnegative: `0 ≤ H(X | Y)`. -/
theorem condEntropy_nonneg {p : X × Y → ℝ}
    (hp : ∀ xy, 0 ≤ p xy) :
    0 ≤ condEntropy p := by
  unfold condEntropy
  have hterm : ∀ xy : X × Y, p xy * Real.log (p xy / marginalY p xy.2) ≤ 0 := by
    intro xy
    by_cases h0 : p xy = 0
    · simp [h0]
    · have hpos : 0 < p xy := lt_of_le_of_ne (hp xy) (Ne.symm h0)
      have hle_marg : p xy ≤ marginalY p xy.2 :=
        Finset.single_le_sum (fun x _ => hp (x, xy.2)) (Finset.mem_univ xy.1)
      have hmarg_pos : 0 < marginalY p xy.2 := lt_of_lt_of_le hpos hle_marg
      have hratio_le : p xy / marginalY p xy.2 ≤ 1 := (div_le_one hmarg_pos).mpr hle_marg
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le
        (Real.log_nonpos (div_nonneg hpos.le hmarg_pos.le) hratio_le)
  have hsum : ∑ xy : X × Y, p xy * Real.log (p xy / marginalY p xy.2) ≤ 0 :=
    Finset.sum_nonpos fun xy _ => hterm xy
  linarith

/-- **Shannon entropy chain-rule balance**: `H(X, Y) = H(Y) + H(X | Y)`. -/
theorem shannonEntropy_chain_rule {p : X × Y → ℝ}
    (hp : ∀ xy, 0 ≤ p xy) :
    shannonEntropy p = shannonEntropy (marginalY p) + condEntropy p := by
  unfold shannonEntropy condEntropy
  have hsplit : ∑ xy : X × Y, p xy * Real.log (p xy / marginalY p xy.2) =
      ∑ xy : X × Y, p xy * Real.log (p xy) -
      ∑ xy : X × Y, p xy * Real.log (marginalY p xy.2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases h0 : p xy = 0
    · simp [h0]
    · have hpos : 0 < p xy := lt_of_le_of_ne (hp xy) (Ne.symm h0)
      have hle_marg : p xy ≤ marginalY p xy.2 :=
        Finset.single_le_sum (fun x _ => hp (x, xy.2)) (Finset.mem_univ xy.1)
      have hmarg_pos : 0 < marginalY p xy.2 := lt_of_lt_of_le hpos hle_marg
      rw [Real.log_div hpos.ne' hmarg_pos.ne']
      ring
  have hmarg_sum : ∑ xy : X × Y, p xy * Real.log (marginalY p xy.2) =
      ∑ y : Y, marginalY p y * Real.log (marginalY p y) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    rfl
  linarith

/-- Mutual information defined as KL divergence from the product of marginals. -/
def mutualInfo (p : X × Y → ℝ) : ℝ :=
  klDiv p (fun xy => marginalX p xy.1 * marginalY p xy.2)

/-- **Mutual information identity**: `I(X; Y) = H(X) - H(X | Y)`. -/
theorem mutualInfo_eq_entropy_drop {p : X × Y → ℝ}
    (hp : ∀ xy, 0 ≤ p xy) :
    mutualInfo p = shannonEntropy (marginalX p) - condEntropy p := by
  unfold mutualInfo klDiv shannonEntropy condEntropy
  have hsplit : ∑ xy : X × Y, p xy * Real.log (p xy / (marginalX p xy.1 * marginalY p xy.2)) =
      ∑ xy : X × Y, p xy * Real.log (p xy / marginalY p xy.2) -
      ∑ xy : X × Y, p xy * Real.log (marginalX p xy.1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases h0 : p xy = 0
    · simp [h0]
    · have hpos : 0 < p xy := lt_of_le_of_ne (hp xy) (Ne.symm h0)
      have hx_le : p xy ≤ marginalX p xy.1 :=
        Finset.single_le_sum (fun y _ => hp (xy.1, y)) (Finset.mem_univ xy.2)
      have hy_le : p xy ≤ marginalY p xy.2 :=
        Finset.single_le_sum (fun x _ => hp (x, xy.2)) (Finset.mem_univ xy.1)
      have hx_pos : 0 < marginalX p xy.1 := lt_of_lt_of_le hpos hx_le
      have hy_pos : 0 < marginalY p xy.2 := lt_of_lt_of_le hpos hy_le
      have hdiv : p xy / (marginalX p xy.1 * marginalY p xy.2) =
          (p xy / marginalY p xy.2) / marginalX p xy.1 := by
        field_simp [hx_pos.ne', hy_pos.ne']
      rw [hdiv, Real.log_div (div_pos hpos hy_pos).ne' hx_pos.ne']
      ring
  have hmargX : ∑ xy : X × Y, p xy * Real.log (marginalX p xy.1) =
      ∑ x : X, marginalX p x * Real.log (marginalX p x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    rfl
  linarith

/-- **Information never hurts**: `H(X | Y) ≤ H(X)` for any joint PMF with positive marginals. -/
theorem condEntropy_le_shannonEntropy {p : X × Y → ℝ}
    (hp : ∀ xy, 0 ≤ p xy)
    (hx_pos : ∀ x, 0 < marginalX p x)
    (hy_pos : ∀ y, 0 < marginalY p y)
    (hp_sum : ∑ xy : X × Y, p xy = 1) :
    condEntropy p ≤ shannonEntropy (marginalX p) := by
  have hprod_sum : ∑ xy : X × Y, marginalX p xy.1 * marginalY p xy.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hsy : ∑ y : Y, marginalY p y = 1 := by
      unfold marginalY
      rw [← Fintype.sum_prod_type_right]
      exact hp_sum
    have hsx : ∑ x : X, marginalX p x = 1 := by
      unfold marginalX
      rw [← Fintype.sum_prod_type]
      exact hp_sum
    calc ∑ x : X, ∑ y : Y, marginalX p x * marginalY p y
        = ∑ x : X, marginalX p x * ∑ y : Y, marginalY p y := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : X, marginalX p x * 1 := by simp [hsy]
      _ = 1 := by simpa using hsx
  have hmi : 0 ≤ mutualInfo p :=
    klDiv_nonneg hp (fun xy => mul_pos (hx_pos xy.1) (hy_pos xy.2)) hp_sum hprod_sum
  have hid := mutualInfo_eq_entropy_drop hp
  linarith

end Entropy

/-! ## Part (b): Nonnegative Supermartingale Doob–Ville Maximal Inequality -/

section DoobVille

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {E : ℕ → Ω → ℝ}

/-- Running maximum `sup_{0 ≤ k ≤ N} E_k(ω)` as a `Finset.sup'` over `range (N + 1)`. -/
def runningSup (E : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k => E k ω

/-- **Doob–Ville maximal inequality (general finite-measure form)**:
for any nonnegative `Supermartingale E 𝒢 μ` and threshold `ε : ℝ≥0`,
`ε * μ {ω | ε ≤ sup_{k ≤ N} E_k ω} ≤ ENNReal.ofReal (∫ ω, E 0 ω ∂μ)`. -/
theorem doob_ville_maximal_ineq_general [IsFiniteMeasure μ]
    (hsup : Supermartingale E 𝒢 μ) (hnonneg : 0 ≤ E) (ε : ℝ≥0) (N : ℕ) :
    (ε : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ runningSup E N ω} ≤
      ENNReal.ofReal (∫ ω, E 0 ω ∂μ) := by
  let A : Set Ω := {ω | (ε : ℝ) ≤ runningSup E N ω}
  let τ : Ω → ℕ := fun ω => (hittingBtwn E {y : ℝ | (ε : ℝ) ≤ y} 0 N ω : ℕ)
  have hτ_st : IsStoppingTime 𝒢 (fun ω => (τ ω : ℕ∞)) :=
    hsup.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτ_le : ∀ ω, (τ ω : ℕ∞) ≤ N := fun ω => mod_cast hittingBtwn_le (u := E) (s := {y : ℝ | (ε : ℝ) ≤ y}) ω
  have hA_meas : MeasurableSet A := by
    exact measurableSet_le measurable_const
      (Finset.measurable_range_sup'' fun k _ => (hsup.stronglyMeasurable k).measurable.le (𝒢.le k))
  have hpointwise : ∀ ω ∈ A, (ε : ℝ) ≤ stoppedValue E (fun ω => (τ ω : ℕ∞)) ω := by
    intro ω hω
    change (ε : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k => E k ω) at hω
    rw [Finset.le_sup'_iff] at hω
    obtain ⟨k, hk, hEk⟩ := hω
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact stoppedValue_hittingBtwn_mem (s := {y : ℝ | (ε : ℝ) ≤ y}) ⟨k, ⟨Nat.zero_le k, hk_le⟩, hEk⟩
  have hstopped_int : Integrable (stoppedValue E (fun ω => (τ ω : ℕ∞))) μ := by
    have h := (hsup.neg.integrable_stoppedValue hτ_st hτ_le).neg
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [stoppedValue]
  have hstopped_nonneg : 0 ≤ᵐ[μ] stoppedValue E (fun ω => (τ ω : ℕ∞)) :=
    Filter.Eventually.of_forall fun ω => hnonneg (τ ω) ω
  have hset_ge : (ε : ℝ) * μ.real A ≤
      ∫ ω in A, stoppedValue E (fun ω => (τ ω : ℕ∞)) ω ∂μ := by
    have := setIntegral_ge_of_const_le_real hA_meas (measure_ne_top μ A) hpointwise hstopped_int.integrableOn
    simpa [smul_eq_mul] using this
  have hset_le_full : ∫ ω in A, stoppedValue E (fun ω => (τ ω : ℕ∞)) ω ∂μ ≤
      ∫ ω, stoppedValue E (fun ω => (τ ω : ℕ∞)) ω ∂μ :=
    setIntegral_le_integral hstopped_int hstopped_nonneg
  have host : ∫ ω, stoppedValue E (fun ω => (τ ω : ℕ∞)) ω ∂μ ≤ ∫ ω, E 0 ω ∂μ := by
    have hsub : Submartingale (-E) 𝒢 μ := hsup.neg
    have hmono := hsub.expected_stoppedValue_mono (isStoppingTime_const 𝒢 0) hτ_st
      (fun ω => bot_le) hτ_le
    simp only [stoppedValue, Pi.neg_apply, integral_neg] at hmono
    change -(∫ ω, E 0 ω ∂μ) ≤ -(∫ ω, E (τ ω) ω ∂μ) at hmono
    change ∫ ω, E (τ ω) ω ∂μ ≤ ∫ ω, E 0 ω ∂μ
    linarith
  have hreal_bound : (ε : ℝ) * μ.real A ≤ ∫ ω, E 0 ω ∂μ :=
    le_trans hset_ge (le_trans hset_le_full host)
  rw [show (ε : ℝ≥0∞) * μ A = ENNReal.ofReal ((ε : ℝ) * μ.real A) by
    rw [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A)]]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- **Doob–Ville maximal inequality (probability-measure / e-process form)**:
for a probability measure `μ`, a nonnegative `Supermartingale E 𝒢 μ` with `E_0 ≡ 1`,
and any `α > 0`, `μ {ω | 1 / α ≤ sup_{k ≤ N} E_k ω} ≤ ENNReal.ofReal α`. -/
theorem doob_ville_maximal_ineq_ennreal [IsProbabilityMeasure μ]
    (hsup : Supermartingale E 𝒢 μ) (hnonneg : 0 ≤ E) (hE0 : ∀ ω, E 0 ω = 1)
    {α : ℝ} (hα : 0 < α) (N : ℕ) :
    μ {ω | 1 / α ≤ runningSup E N ω} ≤ ENNReal.ofReal α := by
  let ε : ℝ≥0 := ⟨1 / α, by positivity⟩
  have hgen := doob_ville_maximal_ineq_general hsup hnonneg ε N
  have hE0_int : ∫ ω, E 0 ω ∂μ = 1 := by
    simp [hE0]
  rw [hE0_int, ENNReal.ofReal_one] at hgen
  have hgen' : (ε : ℝ≥0∞) * μ {ω | 1 / α ≤ runningSup E N ω} ≤ 1 := by
    have hval : (ε : ℝ) = 1 / α := rfl
    rwa [← hval]
  have hmul : ENNReal.ofReal α * ((ε : ℝ≥0∞) * μ {ω | 1 / α ≤ runningSup E N ω}) ≤
      ENNReal.ofReal α * 1 := by
    gcongr
  have hcancel : ENNReal.ofReal α * (ε : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal α * ENNReal.ofReal (1 / α) = 1
    rw [← ENNReal.ofReal_mul hα.le]
    have : α * (1 / α) = 1 := by field_simp [hα.ne']
    rw [this, ENNReal.ofReal_one]
  calc μ {ω | 1 / α ≤ runningSup E N ω}
      = 1 * μ {ω | 1 / α ≤ runningSup E N ω} := (one_mul _).symm
    _ = (ENNReal.ofReal α * (ε : ℝ≥0∞)) * μ {ω | 1 / α ≤ runningSup E N ω} := by rw [hcancel]
    _ = ENNReal.ofReal α * ((ε : ℝ≥0∞) * μ {ω | 1 / α ≤ runningSup E N ω}) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal α * 1 := hmul
    _ = ENNReal.ofReal α := mul_one _

/-- **Doob–Ville maximal inequality (real-valued probability form)**:
`P(sup_{k ≤ N} E_k ≥ 1 / α) ≤ α` for any `α > 0` and nonnegative supermartingale with `E_0 = 1`. -/
theorem doob_ville_maximal_ineq [IsProbabilityMeasure μ]
    (hsup : Supermartingale E 𝒢 μ) (hnonneg : 0 ≤ E) (hE0 : ∀ ω, E 0 ω = 1)
    {α : ℝ} (hα : 0 < α) (N : ℕ) :
    μ.real {ω | 1 / α ≤ runningSup E N ω} ≤ α := by
  have h := doob_ville_maximal_ineq_ennreal hsup hnonneg hE0 hα N
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa [Measure.real, ENNReal.toReal_ofReal hα.le] using h1

end DoobVille

/-! ## Part (c): Discrete Public Disclosure Jump e-Value -/

section JumpEValue

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- Discrete public disclosure jump e-value `e(μ) = f_prev(μ) / f_post(μ)`. -/
def jumpEVal (fPrev fPost : X → ℝ) (x : X) : ℝ :=
  fPrev x / fPost x

/-- **Jump e-value validity**: `E_{post}[f_prev / f_post] ≤ 1` for any prior PMF `fPrev`
with `0 ≤ fPrev` and `∑ fPrev = 1` (even when `fPost` puts zero mass on some states). -/
theorem expect_jumpEVal_le_one {fPrev fPost : X → ℝ}
    (hPrev_nn : ∀ x, 0 ≤ fPrev x) (hPrev_sum : ∑ x : X, fPrev x = 1) :
    ∑ x : X, fPost x * jumpEVal fPrev fPost x ≤ 1 := by
  unfold jumpEVal
  calc ∑ x : X, fPost x * (fPrev x / fPost x)
      ≤ ∑ x : X, fPrev x := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases h0 : fPost x = 0
          · simp [h0, hPrev_nn x]
          · field_simp [h0]
            exact le_rfl
    _ = 1 := hPrev_sum

/-- **Exact unit expectation under equivalent support**:
when `fPost x = 0 → fPrev x = 0` for all `x`, `E_{post}[f_prev / f_post] = 1` identically. -/
theorem expect_jumpEVal_eq_one_of_equiv_support {fPrev fPost : X → ℝ}
    (hPrev_sum : ∑ x : X, fPrev x = 1)
    (hSupp : ∀ x, fPost x = 0 → fPrev x = 0) :
    ∑ x : X, fPost x * jumpEVal fPrev fPost x = 1 := by
  unfold jumpEVal
  calc ∑ x : X, fPost x * (fPrev x / fPost x)
      = ∑ x : X, fPrev x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h0 : fPost x = 0
          · simp [h0, hSupp x h0]
          · field_simp [h0]
    _ = 1 := hPrev_sum

/-- Predictive marginal probability `q(z) = ∑ x, fPrev(x) * g(z, x)` of a disclosure `z`. -/
def disclosureMarginal (fPrev : X → ℝ) (g : Z → X → ℝ) (z : Z) : ℝ :=
  ∑ x : X, fPrev x * g z x

/-- Bayes posterior `fPost(z, x) = fPrev(x) * g(z, x) / q(z)`. -/
def bayesPosterior (fPrev : X → ℝ) (g : Z → X → ℝ) (z : Z) (x : X) : ℝ :=
  fPrev x * g z x / disclosureMarginal fPrev g z

/-- **Total expected Bayes disclosure jump e-value ≤ 1**:
`∑ z, q(z) * E_{fPost(z)}[fPrev / fPost(z)] ≤ 1`. -/
theorem bayes_jumpEVal_le_one {fPrev : X → ℝ} {g : Z → X → ℝ}
    (hPrev_nn : ∀ x, 0 ≤ fPrev x) (hPrev_sum : ∑ x : X, fPrev x = 1)
    (hg_nn : ∀ z x, 0 ≤ g z x)
    (hg_sum : ∀ x, ∑ z : Z, g z x = 1) :
    ∑ z : Z, disclosureMarginal fPrev g z *
      (∑ x : X, bayesPosterior fPrev g z x * jumpEVal fPrev (bayesPosterior fPrev g z) x) ≤ 1 := by
  have hq_nn : ∀ z, 0 ≤ disclosureMarginal fPrev g z := fun z =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hPrev_nn x) (hg_nn z x)
  have hq_sum : ∑ z : Z, disclosureMarginal fPrev g z = 1 := by
    unfold disclosureMarginal
    rw [Finset.sum_comm]
    calc ∑ x : X, ∑ z : Z, fPrev x * g z x
        = ∑ x : X, fPrev x * ∑ z : Z, g z x := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : X, fPrev x * 1 := by simp [hg_sum]
      _ = 1 := by simpa using hPrev_sum
  calc ∑ z : Z, disclosureMarginal fPrev g z *
        (∑ x : X, bayesPosterior fPrev g z x * jumpEVal fPrev (bayesPosterior fPrev g z) x)
      ≤ ∑ z : Z, disclosureMarginal fPrev g z * 1 := by
          refine Finset.sum_le_sum fun z _ => ?_
          exact mul_le_mul_of_nonneg_left (expect_jumpEVal_le_one hPrev_nn hPrev_sum) (hq_nn z)
    _ = 1 := by simpa using hq_sum

/-- **Exact unit total expectation for positive-likelihood Bayes disclosures**. -/
theorem bayes_jumpEVal_eq_one {fPrev : X → ℝ} {g : Z → X → ℝ}
    (hPrev_nn : ∀ x, 0 ≤ fPrev x) (hPrev_sum : ∑ x : X, fPrev x = 1)
    (hg_pos : ∀ z x, 0 < g z x)
    (hg_sum : ∀ x, ∑ z : Z, g z x = 1) :
    ∑ z : Z, disclosureMarginal fPrev g z *
      (∑ x : X, bayesPosterior fPrev g z x * jumpEVal fPrev (bayesPosterior fPrev g z) x) = 1 := by
  have hq_pos : ∀ z, 0 < disclosureMarginal fPrev g z := by
    intro z
    by_contra hle
    push Not at hle
    have hnn : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ fPrev x * g z x :=
      fun x _ => mul_nonneg (hPrev_nn x) (hg_pos z x).le
    have hzero : ∑ x : X, fPrev x * g z x = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnn)
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
    have hprev0 : ∀ x, fPrev x = 0 := by
      intro x
      have hx := hpt x (Finset.mem_univ x)
      exact (mul_eq_zero.mp hx).resolve_right (hg_pos z x).ne'
    have : ∑ x : X, fPrev x = 0 := Finset.sum_eq_zero fun x _ => hprev0 x
    linarith
  have hq_sum : ∑ z : Z, disclosureMarginal fPrev g z = 1 := by
    unfold disclosureMarginal
    rw [Finset.sum_comm]
    calc ∑ x : X, ∑ z : Z, fPrev x * g z x
        = ∑ x : X, fPrev x * ∑ z : Z, g z x := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : X, fPrev x * 1 := by simp [hg_sum]
      _ = 1 := by simpa using hPrev_sum
  calc ∑ z : Z, disclosureMarginal fPrev g z *
        (∑ x : X, bayesPosterior fPrev g z x * jumpEVal fPrev (bayesPosterior fPrev g z) x)
      = ∑ z : Z, disclosureMarginal fPrev g z * 1 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1
          refine expect_jumpEVal_eq_one_of_equiv_support hPrev_sum ?_
          intro x hx
          unfold bayesPosterior at hx
          have hnum : fPrev x * g z x = 0 := (div_eq_zero_iff.mp hx).resolve_right (hq_pos z).ne'
          exact (mul_eq_zero.mp hnum).resolve_right (hg_pos z x).ne'
    _ = 1 := by simpa using hq_sum

end JumpEValue

/-! ## Semantic Witnesses -/

section Witnesses

/-- Binary distribution `(3/4, 1/4)` on `Fin 2`. -/
def pBiased : Fin 2 → ℝ
  | 0 => 3 / 4
  | 1 => 1 / 4

/-- Uniform binary distribution `(1/2, 1/2)` on `Fin 2`. -/
def pUniform : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2

/-- Degenerate point-mass distribution `(1, 0)` on `Fin 2`. -/
def pPoint0 : Fin 2 → ℝ
  | 0 => 1
  | 1 => 0

/-- Witness 1: Strictly positive KL divergence between `(3/4, 1/4)` and `(1/2, 1/2)`. -/
theorem witness_klDiv_strictly_pos : 0 < klDiv pBiased pUniform := by
  have hp_pos : ∀ x : Fin 2, 0 < pBiased x := by
    intro x; fin_cases x <;> norm_num [pBiased]
  have hq_pos : ∀ x : Fin 2, 0 < pUniform x := by
    intro x; fin_cases x <;> norm_num [pUniform]
  have hp_sum : ∑ x : Fin 2, pBiased x = 1 := by
    simp [Fin.sum_univ_two, pBiased]; norm_num
  have hq_sum : ∑ x : Fin 2, pUniform x = 1 := by
    simp [Fin.sum_univ_two, pUniform]; norm_num
  have hnn := klDiv_nonneg (fun x => (hp_pos x).le) hq_pos hp_sum hq_sum
  have hne : klDiv pBiased pUniform ≠ 0 := by
    intro h0
    have heq := (klDiv_eq_zero_iff hp_pos hq_pos hp_sum hq_sum).mp h0 0
    norm_num [pBiased, pUniform] at heq
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- Witness 2: Equivalent-support disclosure jump e-value has exact expectation `1`. -/
theorem witness_jumpEVal_eq_one :
    ∑ x : Fin 2, pBiased x * jumpEVal pUniform pBiased x = 1 := by
  refine expect_jumpEVal_eq_one_of_equiv_support ?_ ?_
  · simp [Fin.sum_univ_two, pUniform]; norm_num
  · intro x hx
    fin_cases x <;> norm_num [pBiased] at hx

/-- Witness 3: Partial-support disclosure jump e-value has strictly sub-unit expectation `1/2 < 1`. -/
theorem witness_jumpEVal_strict_lt_one :
    ∑ x : Fin 2, pPoint0 x * jumpEVal pUniform pPoint0 x = 1 / 2 := by
  simp [Fin.sum_univ_two, jumpEVal, pPoint0, pUniform]

/-- Witness 4: Constant unit supermartingale on any probability space satisfies Doob–Ville. -/
theorem witness_doob_ville_unit_const {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ m0)
    {α : ℝ} (hα : 0 < α) (N : ℕ) :
    μ.real {ω | 1 / α ≤ runningSup (fun (_ : ℕ) (_ : Ω) => (1 : ℝ)) N ω} ≤ α := by
  have hsup : Supermartingale (fun (_ : ℕ) (_ : Ω) => (1 : ℝ)) 𝒢 μ := by
    refine ⟨fun _ => stronglyMeasurable_const, ?_, fun _ => integrable_const 1⟩
    intro i j _
    rw [condExp_const (𝒢.le i)]
  exact doob_ville_maximal_ineq hsup (fun _ _ => by norm_num) (fun _ => rfl) hα N

end Witnesses

/-! ## Axiom Audit -/

#print axioms klDiv_nonneg
#print axioms klDiv_eq_zero_iff
#print axioms shannonEntropy_nonneg
#print axioms condEntropy_nonneg
#print axioms shannonEntropy_chain_rule
#print axioms mutualInfo_eq_entropy_drop
#print axioms condEntropy_le_shannonEntropy
#print axioms doob_ville_maximal_ineq_general
#print axioms doob_ville_maximal_ineq_ennreal
#print axioms doob_ville_maximal_ineq
#print axioms expect_jumpEVal_le_one
#print axioms expect_jumpEVal_eq_one_of_equiv_support
#print axioms bayes_jumpEVal_le_one
#print axioms bayes_jumpEVal_eq_one
#print axioms witness_klDiv_strictly_pos
#print axioms witness_jumpEVal_eq_one
#print axioms witness_jumpEVal_strict_lt_one
#print axioms witness_doob_ville_unit_const

end Wave51.DiscreteVilleThermo
