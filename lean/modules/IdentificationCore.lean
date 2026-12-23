/-
# Identification and Observability Core (`IdentificationCore.lean`)

Standalone Lean 4 formalization of the identification and non-identification results
in the identification chapter of the monograph:

1. **Stationary Economy Public Observables & Observational Equivalence (§1–§2)**
   - `public_moments_invert` (Prop. 1.6): Quadratic variation of order flow `[Q]_H / H`,
     cross-variation `[p, Q]_H / [Q]_H`, and stationary price variance `Var(p)` uniquely
     determine `(a, σ_z, λ)` and gross informed gain `m = λ σ_z²`.
   - `StationaryEquil` & `StationaryEquil.characterize`: Full game-theoretic definition
     of an active `N`-insider stationary linear Nash equilibrium (Bayesian pricing rule,
     stationary gap variance balance, and individual global maximization over both trading
     slope `z ≥ 0` and rented capacity `T' > 0`), with exact algebraic characterization
     `Σ = λ² σ_z² + 2 a (s + g)` and `k = g / (2 (1 + M_N(λ² σ_z² / g))²)` (converse: `mkStationaryEquil`).
   - `observational_equivalence` (Thm. 1.7): For any public law `(a, σ_z, λ)` with
     `a, σ_z, λ > 0`, every `V > 0`, every `s ∈ (0, V)` (and `s = 0` in Law IV), and
     every `N ≥ 1`, there exists a unique `k > 0` yielding an active `N`-insider stationary
     linear Nash equilibrium with those variances and that exact public law.
   - `non_identifiability_witness` & `non_identifiability_witness_lawIV` (headline result):
     Given any public observables `(a, σ_z, λ)`, constructs two explicit equilibria with
     simultaneously distinct `(k₁, V₁, N₁) ≠ (k₂, V₂, N₂)` (indeed `k₁ ≠ k₂`, `V₁ ≠ V₂`,
     `N₁ ≠ N₂`, `Σ₁ ≠ Σ₂`, `s₁ ≠ s₂`, `R₁ ≠ R₂`) that both satisfy the full active Nash
     equilibrium conditions and produce identical public observables and path moments.
   - `solvency_identified_set_sharp` (Cor. 1.8) & `point_identification_from_activity`
     (Thm. 1.10(i), Prop. 1.12(a)): Sharp solvency bounds and unique recovery of `(g, k)`
     once `N` and one of `(X, T, K)` are observed.

2. **One-Lot Batch-Auction Exact Closed-Form Inversion & `k` Bracket (§3–§4)**
   - `batch_count_inversion` & `batch_full_observable_inversion` (headline result,
     Thm. 1.1): Price-change variances `(v₁, v₂)` at two auctions uniquely recover
     `r = v₂ / v₁` and `Σ₀ = v₁² / (v₁ - v₂)`; mean announcement date `E_L` recovers
     `ν = 1 / E_L` and `q = exp(-Δ / E_L)`; and the closed-form batch-auction formula
     `n = (1 - r)(1 + q r^{3/2}) / (r (1 - q r^{3/2}))` uniquely recovers the exact
     integer insider count `n` (with signed batch flow variance `Var(y_t) = σ² Δ / r`
     recovering `σ`, and `effective_spread_redundant` proving Prop. 1.2).
   - `batch_unidentified_without_dates`: Explicit witness at `r = 13/25` showing that
     without announcement dates (`q` unknown), `n = 1` and `n = 2` generate identical
     price-change variance sequences.
   - `lawIII_root_existsUnique` & `lawIII_pi_strict_anti`: Existence and uniqueness of
     the batch-auction equilibrium root `r_n*(q) ∈ (1/(n+1), 1)` and strict profit
     descent `0 < π_{n+1}(Δ) < π_n(Δ)` for all `n ≥ 1` and `q ∈ (0, 1)`.
   - `IsPureEntryNash`, `entry_nash_count_iff`, & `k_identified_set_sharp` (headline
     result, Cor. 1.3): Derives the sharp set-identification bracket on research cost
     `k` (`π_{n+1}(Δ) ≤ k ≤ π_n(Δ)` for `1 ≤ n < N`, `0 < k ≤ π_N(Δ)` for `n = N`,
     `k ≥ π₁(Δ)` for `n = 0`) from an explicit `N`-player pure-strategy entry Nash
     equilibrium, and proves the interior bracket has strictly positive width so distinct
     costs `k₁ ≠ k₂` generate identical trading observables.
   - `dimensionless_z_bracket` (Cor. 1.4) & `mixed_entry_moment_inversion` (Prop. 1.5).

Zero `sorry`, strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib

noncomputable section

namespace IdentificationCore

open Real Set
open _root_.Finset hiding Icc Ioo Ico Ioc Ici Iio Ioi
  mem_Icc mem_Ioo mem_Ico mem_Ioc mem_Ici mem_Iio mem_Ioi

/-! ## §1. Stationary Economy: Public Observables and Nash Equilibrium -/

/-- Public law parameters `(a, σ_z, λ)` of the stationary continuous-time economy (Prop. 1.6). -/
structure PublicLaw where
  a : ℝ
  σz : ℝ
  lam : ℝ
  ha : 0 < a
  hσz : 0 < σz
  hlam : 0 < lam

/-- Observable public path moments `(qvQ_rate, cov_pQ_rate, var_p, gross_gain)` determined by `(p, Q)`. -/
structure PublicMoments where
  qvQ_rate : ℝ
  cov_pQ_rate : ℝ
  var_p : ℝ
  gross_gain : ℝ

/-- Map from `PublicLaw` to observable public moments (Prop. 1.6):
`[Q]_H / H = σ_z²`, `[p, Q]_H / H = λ σ_z²`, `Var(p) = λ² σ_z² / (2 a)`, `m = λ σ_z²`. -/
def publicMomentsOf (P : PublicLaw) : PublicMoments where
  qvQ_rate := P.σz ^ 2
  cov_pQ_rate := P.lam * P.σz ^ 2
  var_p := P.lam ^ 2 * P.σz ^ 2 / (2 * P.a)
  gross_gain := P.lam * P.σz ^ 2

/-- Proposition 1.6 : the public moments uniquely determine `(a, σ_z, λ, m)`. -/
theorem public_moments_invert (P : PublicLaw) :
    let M := publicMomentsOf P
    √M.qvQ_rate = P.σz ∧
    M.cov_pQ_rate / M.qvQ_rate = P.lam ∧
    (M.cov_pQ_rate / M.qvQ_rate) ^ 2 * M.qvQ_rate / (2 * M.var_p) = P.a ∧
    M.gross_gain = P.lam * P.σz ^ 2 := by
  dsimp [publicMomentsOf]
  have hσ0 : P.σz ≠ 0 := P.hσz.ne'
  have ha0 : P.a ≠ 0 := P.ha.ne'
  have hl0 : P.lam ≠ 0 := P.hlam.ne'
  refine ⟨sqrt_sq P.hσz.le, ?_, ?_, rfl⟩
  · field_simp
  · have hlam_eq : P.lam * P.σz ^ 2 / P.σz ^ 2 = P.lam := by field_simp
    rw [hlam_eq]
    field_simp

/-- Two public laws with the same observable moments are identical. -/
theorem publicMomentsOf_injective {P₁ P₂ : PublicLaw}
    (h : publicMomentsOf P₁ = publicMomentsOf P₂) : P₁ = P₂ := by
  have i₁ := public_moments_invert P₁
  have i₂ := public_moments_invert P₂
  dsimp only at i₁ i₂
  rw [h] at i₁
  cases P₁ with | mk a₁ σ₁ l₁ ha₁ hσ₁ hl₁ =>
  cases P₂ with | mk a₂ σ₂ l₂ ha₂ hσ₂ hl₂ =>
  dsimp at i₁ i₂
  have hσ : σ₁ = σ₂ := i₁.1.symm.trans i₂.1
  have hl : l₁ = l₂ := i₁.2.1.symm.trans i₂.2.1
  have ha : a₁ = a₂ := i₁.2.2.1.symm.trans i₂.2.2.1
  subst hσ hl ha
  rfl

/-- Competition multiplier `M_N(q) = q / (2 (N a + (N - 1) q))` from Eq. (1.2). -/
def MN (a : ℝ) (N : ℕ) (q : ℝ) : ℝ :=
  q / (2 * ((N : ℝ) * a + ((N : ℝ) - 1) * q))

/-- Closed-form capacity rent `k = g / (2 (1 + M_N(sflow / g))²)` from Eq. (1.2),
where `sflow = λ² σ_z²`. -/
def kEquiv (a : ℝ) (N : ℕ) (sflow g : ℝ) : ℝ :=
  g / (2 * (1 + MN a N (sflow / g)) ^ 2)

/-- Report precision `R = ρ(s) = (Σ - 2 a s) / s²` from Theorem 1.7. -/
def rhoPrecision (a Sigma s : ℝ) : ℝ :=
  (Sigma - 2 * a * s) / s ^ 2

lemma MN_denom_pos {a q : ℝ} {N : ℕ} (ha : 0 < a) (hq : 0 < q) (hN : 1 ≤ N) :
    0 < 2 * ((N : ℝ) * a + ((N : ℝ) - 1) * q) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : 0 < (N : ℝ) * a := mul_pos (by linarith) ha
  have h2 : 0 ≤ ((N : ℝ) - 1) * q := mul_nonneg (by linarith) hq.le
  linarith

lemma MN_pos {a q : ℝ} {N : ℕ} (ha : 0 < a) (hq : 0 < q) (hN : 1 ≤ N) :
    0 < MN a N q :=
  div_pos hq (MN_denom_pos ha hq hN)

lemma kEquiv_bounds {a sflow g : ℝ} {N : ℕ} (ha : 0 < a) (hsf : 0 < sflow)
    (hg : 0 < g) (hN : 1 ≤ N) :
    0 < kEquiv a N sflow g ∧ 2 * kEquiv a N sflow g < g := by
  have hq : 0 < sflow / g := div_pos hsf hg
  have hM : 0 < MN a N (sflow / g) := MN_pos ha hq hN
  have h1M : 1 < (1 + MN a N (sflow / g)) ^ 2 := by nlinarith
  unfold kEquiv
  refine ⟨div_pos hg (by positivity), ?_⟩
  have heq : 2 * (g / (2 * (1 + MN a N (sflow / g)) ^ 2)) =
      g / (1 + MN a N (sflow / g)) ^ 2 := by
    have : (1 + MN a N (sflow / g)) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [heq, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Deviation gap variance `U(z) = D / (2 (d + l z))` against frozen price impact `l`
and effective damping `d = a + l * B_{-i}`, where `D = (Σ - 2 a s) + l² σ_z²`. -/
def devGapVar (d D l z : ℝ) : ℝ :=
  D / (2 * (d + l * z))

/-- Stationary net flow payoff `z U - z² U / (2 T') - k T'` of an insider choosing
slope `z` and execution capacity `T'` at gap variance `U`. -/
def flowPayoff (k z T' U : ℝ) : ℝ :=
  z * U - z ^ 2 * U / (2 * T') - k * T'

/-- Reduced payoff `z (U - √(2 k U))` after optimizing capacity `T'`. -/
def reducedPayoff (k z U : ℝ) : ℝ :=
  z * (U - √(2 * k * U))

/-- Optimal capacity `T*(z, U) = z √(U / (2 k))`. -/
def optCap (k z U : ℝ) : ℝ :=
  z * √(U / (2 * k))

lemma reduced_sub_flow {k z T' U : ℝ} (hk : 0 < k) (hU : 0 ≤ U) (hT : 0 < T') :
    reducedPayoff k z U - flowPayoff k z T' U =
      (z * √U - √(2 * k) * T') ^ 2 / (2 * T') := by
  have h1 : √U ^ 2 = U := sq_sqrt hU
  have h2 : √(2 * k) ^ 2 = 2 * k := sq_sqrt (by positivity)
  unfold reducedPayoff flowPayoff
  rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * k)]
  field_simp
  linear_combination (-(z ^ 2)) * h1 - T' ^ 2 * h2

lemma flow_le_reduced {k z T' U : ℝ} (hk : 0 < k) (hU : 0 ≤ U) (hT : 0 < T') :
    flowPayoff k z T' U ≤ reducedPayoff k z U := by
  have h := reduced_sub_flow (z := z) hk hU hT
  have : 0 ≤ (z * √U - √(2 * k) * T') ^ 2 / (2 * T') := by positivity
  linarith

lemma flow_at_optCap {k z U : ℝ} (hk : 0 < k) (hU : 0 < U) (hz : 0 < z) :
    0 < optCap k z U ∧ flowPayoff k z (optCap k z U) U = reducedPayoff k z U := by
  have hT : 0 < optCap k z U := mul_pos hz (sqrt_pos.2 (by positivity))
  refine ⟨hT, ?_⟩
  have h := reduced_sub_flow (z := z) hk hU.le hT
  have h0 : z * √U - √(2 * k) * optCap k z U = 0 := by
    have h2 : √(2 * k) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    unfold optCap
    rw [sqrt_div hU.le]
    field_simp
    ring
  rw [h0] at h
  simp at h
  linarith

/-- Auxiliary scaled variable `sd(z) = √(U(z) / (2 k))`. -/
def sdVar (d D l k z : ℝ) : ℝ :=
  √(devGapVar d D l z / (2 * k))

lemma sdVar_pos {d D l k z : ℝ} (hk : 0 < k) (hD : 0 < D) (hw : 0 < d + l * z) :
    0 < sdVar d D l k z := by
  unfold sdVar devGapVar
  exact sqrt_pos.2 (by positivity)

lemma sdVar_sq {d D l k z : ℝ} (hk : 0 < k) (_hD : 0 < D) (hw : 0 < d + l * z) :
    4 * k * sdVar d D l k z ^ 2 * (d + l * z) = D := by
  have h0 : 0 ≤ devGapVar d D l z / (2 * k) := by
    unfold devGapVar; exact div_nonneg (div_nonneg _hD.le (by positivity)) (by positivity)
  unfold sdVar
  rw [sq_sqrt h0]
  have := hw.ne'
  unfold devGapVar
  field_simp
  ring

lemma l_mul_reduced {d D l k z : ℝ} (hk : 0 < k) (hD : 0 < D) (hw : 0 < d + l * z) :
    l * reducedPayoff k z (devGapVar d D l z) =
      D / 2 - D / (2 * sdVar d D l k z) - 2 * k * d * sdVar d D l k z ^ 2
        + 2 * k * d * sdVar d D l k z := by
  set s := sdVar d D l k z
  have hs0 : 0 < s := sdVar_pos hk hD hw
  have h4 : 4 * k * s ^ 2 * (d + l * z) = D := sdVar_sq hk hD hw
  have hU : devGapVar d D l z = 2 * k * s ^ 2 := by
    have := hw.ne'
    unfold devGapVar
    rw [← h4]; field_simp; ring
  have hr : √(2 * k * devGapVar d D l z) = 2 * k * s := by
    rw [hU, show 2 * k * (2 * k * s ^ 2) = (2 * k * s) ^ 2 by ring, sqrt_sq (by positivity)]
  unfold reducedPayoff
  rw [hr, hU, ← h4]
  field_simp
  ring

/-- Global best-response square-completion identity for the reduced payoff. -/
lemma reduced_br_gap {d D l k st y : ℝ} (hk : 0 < k) (hD : 0 < D) (hl : 0 < l) (hd : 0 < d)
    (hst : 1 / 2 < st) (hFOC : D = 4 * k * d * st ^ 2 * (2 * st - 1)) (hy : 0 < d + l * y) :
    l * (reducedPayoff k (2 * d * (st - 1) / l) (devGapVar d D l (2 * d * (st - 1) / l))
        - reducedPayoff k y (devGapVar d D l y)) =
      2 * k * d * (sdVar d D l k y - st) ^ 2 * (sdVar d D l k y + 2 * st - 1)
        / sdVar d D l k y := by
  have hst0 : 0 < st := by linarith
  have h2 : 0 < 2 * st - 1 := by linarith
  have hw : d + l * (2 * d * (st - 1) / l) = d * (2 * st - 1) := by
    have := hl.ne'; field_simp; ring
  have hw0 : 0 < d + l * (2 * d * (st - 1) / l) := by rw [hw]; positivity
  have hs : sdVar d D l k (2 * d * (st - 1) / l) = st := by
    have hU : devGapVar d D l (2 * d * (st - 1) / l) / (2 * k) = st ^ 2 := by
      unfold devGapVar
      rw [hw, hFOC, div_div, div_eq_iff (by positivity)]; ring
    unfold sdVar
    rw [hU, sqrt_sq hst0.le]
  have hsy := sdVar_pos (z := y) hk hD hy
  rw [mul_sub, l_mul_reduced hk hD hw0, l_mul_reduced hk hD hy, hs]
  generalize sdVar d D l k y = s at hsy ⊢
  have := hsy.ne'
  have := hst0.ne'
  rw [hFOC]
  field_simp
  ring

lemma exists_cubic_foc_root {d D k : ℝ} (hk : 0 < k) (hD : 0 < D) (hd : 0 < d) :
    ∃ st : ℝ, 1 / 2 < st ∧ D = 4 * k * d * st ^ 2 * (2 * st - 1) := by
  set K := D / (4 * k * d) with hK
  have hK0 : 0 < K := by positivity
  have hcont : ContinuousOn (fun s : ℝ => s ^ 2 * (2 * s - 1)) (Icc (1 / 2) (K + 1)) := by
    fun_prop
  have hmem : K ∈ Icc ((1 / 2 : ℝ) ^ 2 * (2 * (1 / 2) - 1))
      ((K + 1) ^ 2 * (2 * (K + 1) - 1)) := by
    constructor
    · norm_num; exact hK0.le
    · have h1 : (1 : ℝ) ≤ (K + 1) ^ 2 := one_le_pow₀ (by linarith)
      calc K ≤ 1 * (2 * (K + 1) - 1) := by linarith
        _ ≤ (K + 1) ^ 2 * (2 * (K + 1) - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by linarith : (1 / 2 : ℝ) ≤ K + 1) hcont hmem
  simp only at hfs
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, ?_⟩
  · rintro rfl; norm_num at hfs; linarith
  · have : K * (4 * k * d) = D := by rw [hK]; field_simp
    rw [← this, ← hfs]; ring

/-- Joint best response in `(z, T')`: choosing `z ≥ 0` (stable) and `T' > 0` to maximize
`flowPayoff k z T' (devGapVar d D l z)`. -/
def IsJointBR (d D l k z T : ℝ) : Prop :=
  0 ≤ z ∧ 0 < T ∧ 0 < d + l * z ∧
    ∀ z' : ℝ, 0 ≤ z' → 0 < d + l * z' → ∀ T' : ℝ, 0 < T' →
      flowPayoff k z' T' (devGapVar d D l z') ≤ flowPayoff k z T (devGapVar d D l z)

lemma jointBR_of_foc {d D l k z T : ℝ} (hk : 0 < k) (hD : 0 < D) (hl : 0 < l) (hd : 0 < d)
    (hz : 0 < z) (hFOC : 2 * d * (sdVar d D l k z - 1) = l * z)
    (hT : T = optCap k z (devGapVar d D l z)) :
    IsJointBR d D l k z T := by
  have hw : 0 < d + l * z := by nlinarith [mul_pos hl hz]
  have hU : 0 < devGapVar d D l z := by unfold devGapVar; positivity
  obtain ⟨hTpos, hTeq⟩ := flow_at_optCap hk hU hz
  rw [← hT] at hTpos hTeq
  set st := sdVar d D l k z
  have hst1 : 1 < st := by
    have : 0 < 2 * d * (st - 1) := by rw [hFOC]; exact mul_pos hl hz
    nlinarith
  have h4 := sdVar_sq (z := z) hk hD hw
  have hD' : D = 4 * k * d * st ^ 2 * (2 * st - 1) := by
    rw [← h4, ← hFOC]; ring
  have hzst : 2 * d * (st - 1) / l = z := by
    rw [hFOC]; field_simp
  refine ⟨hz.le, hTpos, hw, ?_⟩
  intro z' _ hw' T' hT'
  have hUz' : 0 < devGapVar d D l z' := by unfold devGapVar; positivity
  have hle1 : flowPayoff k z' T' (devGapVar d D l z') ≤
      reducedPayoff k z' (devGapVar d D l z') :=
    flow_le_reduced hk hUz'.le hT'
  have hgap := reduced_br_gap (y := z') hk hD hl hd (by linarith) hD' hw'
  rw [hzst] at hgap
  have hsy := sdVar_pos (z := z') hk hD hw'
  have hpos : 0 ≤ l * (reducedPayoff k z (devGapVar d D l z) -
      reducedPayoff k z' (devGapVar d D l z')) := by
    rw [hgap]
    have : 0 ≤ sdVar d D l k z' + 2 * st - 1 := by linarith
    positivity
  have hle2 : reducedPayoff k z' (devGapVar d D l z') ≤
      reducedPayoff k z (devGapVar d D l z) := by
    have := nonneg_of_mul_nonneg_right hpos hl
    linarith
  linarith

lemma jointBR_foc_of_onpath {d D l k b T g : ℝ}
    (hk : 0 < k) (hD : 0 < D) (hl : 0 < l) (hd : 0 < d) (hg : 0 < g)
    (hU : devGapVar d D l b = g) (hbr : IsJointBR d D l k b T) :
    (0 < b → 2 * k < g) ∧
    (2 * k < g →
      2 * d * (√(g / (2 * k)) - 1) = l * b ∧
      (0 < b → T = b * √(g / (2 * k)))) := by
  have hpay0 : 0 ≤ flowPayoff k b T g := by
    by_contra hneg
    push Not at hneg
    set P := flowPayoff k b T g
    let T' := (-P) / (2 * k)
    have hT' : 0 < T' := div_pos (by linarith) (by positivity)
    have hdev := hbr.2.2.2 0 le_rfl (by linarith) T' hT'
    rw [hU] at hdev
    have hf0 : flowPayoff k 0 T' (devGapVar d D l 0) = P / 2 := by
      calc flowPayoff k 0 T' (devGapVar d D l 0)
          = -(k * ((-P) / (2 * k))) := by unfold flowPayoff; dsimp [T']; ring
        _ = -((-P) / 2) := by
          congr 1
          rw [eq_div_iff two_ne_zero]
          calc k * ((-P) / (2 * k)) * 2 = (-P) / (2 * k) * (2 * k) := by ring
            _ = -P := div_mul_cancel₀ (-P) (by positivity)
        _ = P / 2 := by ring
    rw [hf0] at hdev
    linarith
  have hle_b : flowPayoff k b T g ≤ reducedPayoff k b g :=
    flow_le_reduced hk hg.le hbr.2.1
  have hred0 : 0 ≤ reducedPayoff k b g := le_trans hpay0 hle_b
  have hred_br : ∀ y : ℝ, 0 ≤ y → 0 < d + l * y →
      reducedPayoff k y (devGapVar d D l y) ≤ reducedPayoff k b g := by
    intro y hy0 hwy
    rcases hy0.eq_or_lt with rfl | hypos
    · simpa [reducedPayoff] using hred0
    · have hUy : 0 < devGapVar d D l y := div_pos hD (mul_pos zero_lt_two hwy)
      obtain ⟨hTy, hfy⟩ := flow_at_optCap hk hUy hypos
      have hdev := hbr.2.2.2 y hypos.le hwy (optCap k y (devGapVar d D l y)) hTy
      rw [hfy, hU] at hdev
      exact hdev.trans hle_b
  obtain ⟨st, hst, hF⟩ := exists_cubic_foc_root hk hD hd
  have hb_st : 1 ≤ st → b = 2 * d * (st - 1) / l := by
    intro hst1
    set zStar := 2 * d * (st - 1) / l
    have hz0 : 0 ≤ zStar := div_nonneg (mul_nonneg (by linarith) (by linarith)) hl.le
    have hwz : d + l * zStar = d * (2 * st - 1) := by
      dsimp [zStar]; rw [mul_div_cancel₀ _ hl.ne']; ring
    have hwz_pos : 0 < d + l * zStar := by rw [hwz]; exact mul_pos hd (by linarith)
    have hle := hred_br zStar hz0 hwz_pos
    have hwb : 0 < d + l * b := hbr.2.2.1
    have hgap := reduced_br_gap (y := b) hk hD hl hd hst hF hwb
    rw [hU] at hgap
    have hnonpos : l * (reducedPayoff k zStar (devGapVar d D l zStar) -
        reducedPayoff k b g) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith)
    have hsy := sdVar_pos (z := b) hk hD hwb
    have hss : sdVar d D l k b = st := by
      by_contra hne
      have hsq : 0 < (sdVar d D l k b - st) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      have hsum_pos : 0 < sdVar d D l k b + 2 * st - 1 := by linarith
      have : 0 < 2 * k * d * (sdVar d D l k b - st) ^ 2 *
          (sdVar d D l k b + 2 * st - 1) / sdVar d D l k b := by positivity
      linarith
    have h4b := sdVar_sq (z := b) hk hD hwb
    rw [hss] at h4b
    have h4z : 4 * k * st ^ 2 * (d + l * zStar) = D := by rw [hwz, hF]; ring
    have heq1 : (4 * k * st ^ 2) * (d + l * b) = (4 * k * st ^ 2) * (d + l * zStar) := by
      rw [h4b, h4z]
    have hst_pos : 0 < st := by linarith
    have heq2 := mul_left_cancel₀ (by positivity : 4 * k * st ^ 2 ≠ 0) heq1
    exact mul_left_cancel₀ hl.ne' (by linarith)
  refine ⟨fun hb_pos => ?_, fun h2kg => ?_⟩
  · have hred_unfold : 0 ≤ b * (g - √(2 * k * g)) := hred0
    have h1 : √(2 * k * g) ≤ g := by
      have := nonneg_of_mul_nonneg_right hred_unfold hb_pos
      linarith
    have h2 : 2 * k ≤ g := by
      have := (sqrt_le_left hg.le).1 h1
      nlinarith
    refine lt_of_le_of_ne h2 fun heq => ?_
    have hwb := hbr.2.2.1
    have hsdb : sdVar d D l k b = 1 := by
      unfold sdVar; rw [hU, ← heq, div_self (by positivity : 2 * k ≠ 0), sqrt_one]
    have h4 := sdVar_sq (z := b) hk hD hwb
    rw [hsdb, one_pow, mul_one] at h4
    have hst_eq : st = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : st ^ 2 * (2 * st - 1) < 1 := by
          nlinarith [mul_pos (sub_pos.2 hlt) (by nlinarith : 0 < 2 * st ^ 2 + st + 1)]
        have hDlt : D < 4 * k * d := by
          calc D = (4 * k * d) * (st ^ 2 * (2 * st - 1)) := by rw [hF]; ring
            _ < (4 * k * d) * 1 := mul_lt_mul_of_pos_left hlt1 (by positivity)
            _ = 4 * k * d := by ring
        have : 4 * k * d ≤ D := by
          rw [← h4]; nlinarith [mul_pos hl hb_pos, hk]
        linarith
      · have hz := hb_st hgt.le
        have h5 : l * b = 2 * d * (st - 1) := by rw [hz]; exact mul_div_cancel₀ _ hl.ne'
        have h6 : D = 4 * k * d * (2 * st - 1) := by rw [← h4, h5]; ring
        have h7 : (4 * k * d * (2 * st - 1)) * (st ^ 2 - 1) = 0 := by
          linear_combination h6 - hF
        have : 0 < (4 * k * d * (2 * st - 1)) * (st ^ 2 - 1) := by
          have : 0 < 2 * st - 1 := by linarith
          have : 0 < st ^ 2 - 1 := by nlinarith
          positivity
        linarith
    have hzero := hb_st hst_eq.ge
    rw [hst_eq] at hzero
    simp at hzero
    linarith
  · set sRatio := √(g / (2 * k))
    have hsRatio : 1 < sRatio := by
      dsimp [sRatio]; rw [lt_sqrt zero_le_one, one_pow, one_lt_div (by positivity)]; exact h2kg
    have hwb := hbr.2.2.1
    have hsdb : sdVar d D l k b = sRatio := by unfold sdVar; rw [hU]
    have h4 := sdVar_sq (z := b) hk hD hwb
    rw [hsdb] at h4
    have hst1 : 1 ≤ st := by
      by_contra hlt; push Not at hlt
      have hlt1 : st ^ 2 * (2 * st - 1) < 1 := by
        nlinarith [mul_pos (sub_pos.2 hlt) (by nlinarith : 0 < 2 * st ^ 2 + st + 1)]
      have hDlt : D < 4 * k * d := by
        calc D = (4 * k * d) * (st ^ 2 * (2 * st - 1)) := by rw [hF]; ring
          _ < (4 * k * d) * 1 := mul_lt_mul_of_pos_left hlt1 (by positivity)
          _ = 4 * k * d := by ring
      have h1 : 1 ≤ sRatio ^ 2 := one_le_pow₀ hsRatio.le
      have hle_d : d ≤ d + l * b := by nlinarith [mul_nonneg hl.le hbr.1]
      have : 4 * k * d ≤ D := by
        calc 4 * k * d = 4 * k * 1 * d := by ring
          _ ≤ 4 * k * sRatio ^ 2 * (d + l * b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hle_d hd.le (by positivity)
          _ = D := h4
      linarith
    have hbi := hb_st hst1
    have h5 : l * b = 2 * d * (st - 1) := by rw [hbi]; exact mul_div_cancel₀ _ hl.ne'
    have hsz : sRatio = st := by
      have h6 : (4 * k * d * (2 * st - 1)) * sRatio ^ 2 =
          (4 * k * d * (2 * st - 1)) * st ^ 2 := by
        have : d + l * b = d * (2 * st - 1) := by rw [h5]; ring
        rw [this] at h4
        linear_combination h4 + hF
      have : 0 < 2 * st - 1 := by linarith
      have h7 := mul_left_cancel₀ (by positivity : 4 * k * d * (2 * st - 1) ≠ 0) h6
      exact (pow_left_inj₀ (sqrt_nonneg _) (by linarith) two_ne_zero).1 h7
    refine ⟨by rw [hsz, h5], fun hb_pos => ?_⟩
    obtain ⟨hTo_pos, hTo_eq⟩ := flow_at_optCap hk hg hb_pos
    have hdev := hbr.2.2.2 b hb_pos.le hwb (optCap k b g) hTo_pos
    rw [hU, hTo_eq] at hdev
    have hTpos := hbr.2.1
    have hdiff := reduced_sub_flow (z := b) hk hg.le hTpos
    have hzero : (b * √g - √(2 * k) * T) ^ 2 / (2 * T) ≤ 0 := by linarith
    have hnonneg : 0 ≤ (b * √g - √(2 * k) * T) ^ 2 / (2 * T) := by positivity
    have heq0 : (b * √g - √(2 * k) * T) ^ 2 / (2 * T) = 0 := le_antisymm hzero hnonneg
    rw [div_eq_zero_iff] at heq0
    have hsq0 : (b * √g - √(2 * k) * T) ^ 2 = 0 := heq0.resolve_right (by positivity)
    have hsub0 : b * √g - √(2 * k) * T = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq0
    have h2k_ne : √(2 * k) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    dsimp [sRatio]
    rw [sqrt_div hg.le, ← mul_div_assoc, eq_div_iff h2k_ne]
    linarith

/-- Full active stationary linear Nash equilibrium of `N` insiders in the economy
`(a, σ_z, Σ, s, k, N)` with common-report error `s ≥ 0` and trading gap `g > 0`
(covering both `s ∈ (0, V)` of Thm. 1.7 and `s = 0` of Law IV / Cor. 1.11). -/
structure StationaryEquil (N : ℕ) where
  a : ℝ
  σz : ℝ
  Sigma : ℝ
  s : ℝ
  g : ℝ
  k : ℝ
  lam : ℝ
  b : Fin N → ℝ
  T : Fin N → ℝ
  ha : 0 < a
  hσz : 0 < σz
  hSigma : 0 < Sigma
  hs : 0 ≤ s
  hg : 0 < g
  hk : 0 < k
  hlam : 0 < lam
  /-- Bayesian filter gain `λ = (Σ_i b_i) g / σ_z²`. -/
  hbayes_gain : lam = (∑ i, b i) * g / σz ^ 2
  /-- Stationary gap variance balance `2 (a + λ Σ_i b_i) g = (Σ - 2 a s) + λ² σ_z²`. -/
  hvar_balance : 2 * (a + lam * ∑ i, b i) * g = (Sigma - 2 * a * s) + lam ^ 2 * σz ^ 2
  /-- Every insider `i` globally optimizes `(b_i, T_i)` against `λ` and rivals' slopes. -/
  hnash : ∀ i : Fin N,
    IsJointBR (a + lam * (∑ j, b j - b i)) ((Sigma - 2 * a * s) + lam ^ 2 * σz ^ 2)
      lam k (b i) (T i)

/-- Total stationary pricing error variance `V = s + g = E[(μ - p)²]`. -/
def StationaryEquil.V {N : ℕ} (E : StationaryEquil N) : ℝ := E.s + E.g

/-- Public law `(a, σ_z, λ)` induced by a stationary equilibrium. -/
def StationaryEquil.publicLaw {N : ℕ} (E : StationaryEquil N) : PublicLaw where
  a := E.a
  σz := E.σz
  lam := E.lam
  ha := E.ha
  hσz := E.hσz
  hlam := E.hlam

/-- Exact necessity theorem for `StationaryEquil`: derives `Σ = λ² σ_z² + 2 a V`,
`2 k < g`, `k = kEquiv a N (λ² σ_z²) g`, and symmetric `(b_i, T_i)` from the game conditions. -/
theorem StationaryEquil.characterize {N : ℕ} (hN : 1 ≤ N) (E : StationaryEquil N) :
    E.Sigma = E.lam ^ 2 * E.σz ^ 2 + 2 * E.a * E.V ∧
    2 * E.k < E.g ∧
    E.k = kEquiv E.a N (E.lam ^ 2 * E.σz ^ 2) E.g ∧
    (∀ i : Fin N, E.b i = E.lam * E.σz ^ 2 / ((N : ℝ) * E.g)) ∧
    (∀ i : Fin N, E.T i = E.b i * √(E.g / (2 * E.k))) := by
  have ha_E : 0 < E.a := E.ha
  have hσz_E : 0 < E.σz := E.hσz
  have hg_E : 0 < E.g := E.hg
  have hk_E : 0 < E.k := E.hk
  have hlam_E : 0 < E.lam := E.hlam
  set B := ∑ j, E.b j
  have hBg : B * E.g = E.lam * E.σz ^ 2 := by
    have h := E.hbayes_gain
    rw [eq_div_iff (pow_ne_zero 2 hσz_E.ne')] at h
    linarith
  have hlBg : E.lam * B * E.g = E.lam ^ 2 * E.σz ^ 2 := by
    calc E.lam * B * E.g = E.lam * (B * E.g) := by ring
      _ = E.lam ^ 2 * E.σz ^ 2 := by rw [hBg]; ring
  have hSigma_eq : E.Sigma = E.lam ^ 2 * E.σz ^ 2 + 2 * E.a * E.V := by
    unfold StationaryEquil.V; linarith [E.hvar_balance]
  have hlB : E.lam * B = E.lam ^ 2 * E.σz ^ 2 / E.g := by
    rw [eq_div_iff hg_E.ne']; exact hlBg
  set q := E.lam ^ 2 * E.σz ^ 2 / E.g
  have hq : 0 < q := div_pos (by positivity) hg_E
  set D := (E.Sigma - 2 * E.a * E.s) + E.lam ^ 2 * E.σz ^ 2
  have hD_eq : D = 2 * E.g * (E.a + q) := by
    dsimp [D, q]; rw [hSigma_eq]; unfold StationaryEquil.V; field_simp; ring
  have hD : 0 < D := by rw [hD_eq]; positivity
  have hd : ∀ i : Fin N, 0 < E.a + E.lam * (B - E.b i) := by
    intro i
    have hle : E.b i ≤ B := single_le_sum (fun j _ => (E.hnash j).1) (mem_univ i)
    have : 0 ≤ E.lam * (B - E.b i) := mul_nonneg hlam_E.le (sub_nonneg.2 hle)
    linarith
  have hU_on : ∀ i : Fin N,
      devGapVar (E.a + E.lam * (B - E.b i)) D E.lam (E.b i) = E.g := by
    intro i
    unfold devGapVar
    have hw : E.a + E.lam * (B - E.b i) + E.lam * E.b i = E.a + q := by rw [← hlB]; ring
    rw [hw, hD_eq]
    have : E.a + q ≠ 0 := by positivity
    field_simp
  have hact : ∃ j : Fin N, 0 < E.b j := by
    by_contra hc; push Not at hc
    have hB0 : B ≤ 0 := sum_nonpos (fun j _ => hc j)
    have : B * E.g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB0 hg_E.le
    have : 0 < E.lam * E.σz ^ 2 := by positivity
    linarith
  obtain ⟨j₀, hj₀⟩ := hact
  have h2kg : 2 * E.k < E.g :=
    (jointBR_foc_of_onpath hk_E hD hlam_E (hd j₀) hg_E (hU_on j₀) (E.hnash j₀)).1 hj₀
  set sRatio := √(E.g / (2 * E.k))
  have hsRatio : 1 < sRatio := by
    dsimp [sRatio]; rw [lt_sqrt zero_le_one, one_pow, one_lt_div (by positivity)]; exact h2kg
  have hfoc_all : ∀ i : Fin N,
      2 * (E.a + E.lam * (B - E.b i)) * (sRatio - 1) = E.lam * E.b i := fun i =>
    ((jointBR_foc_of_onpath hk_E hD hlam_E (hd i) hg_E (hU_on i) (E.hnash i)).2 h2kg).1
  have hsym : ∀ i : Fin N,
      E.lam * E.b i * (1 + 2 * (sRatio - 1)) = 2 * (sRatio - 1) * (E.a + q) := by
    intro i; have h1 := hfoc_all i; rw [← hlB]; linear_combination -h1
  have hpos_coef : 0 < 1 + 2 * (sRatio - 1) := by linarith
  have hb_eq : ∀ i j : Fin N, E.b i = E.b j := by
    intro i j
    have := mul_right_cancel₀ hpos_coef.ne' ((hsym i).trans (hsym j).symm)
    exact mul_left_cancel₀ hlam_E.ne' this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb_val : ∀ i : Fin N, E.b i = E.lam * E.σz ^ 2 / ((N : ℝ) * E.g) := by
    intro i
    have hB_eq : B = (N : ℝ) * E.b i := by
      dsimp [B]
      rw [sum_congr rfl (fun j _ => hb_eq j i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hB_eq] at hBg
    rw [eq_div_iff (mul_ne_zero hNpos.ne' hg_E.ne')]
    linarith
  have hk_val : E.k = kEquiv E.a N (E.lam ^ 2 * E.σz ^ 2) E.g := by
    let i₀ : Fin N := ⟨0, by omega⟩
    have h1 := hsym i₀
    have hlbi : E.lam * E.b i₀ = q / (N : ℝ) := by
      rw [hb_val i₀]; dsimp [q]; field_simp
    rw [hlbi] at h1
    have hden : 0 < 2 * ((N : ℝ) * E.a + ((N : ℝ) - 1) * q) := MN_denom_pos ha_E hq hN
    have hsM : sRatio - 1 = MN E.a N q := by
      unfold MN
      rw [eq_div_iff hden.ne']
      rw [div_mul_eq_mul_div, div_eq_iff hNpos.ne'] at h1
      linear_combination -h1
    have hs1 : sRatio = 1 + MN E.a N q := by linarith
    have hsq : sRatio ^ 2 = E.g / (2 * E.k) := sq_sqrt (div_nonneg hg_E.le (by positivity))
    have hgk : E.g / (2 * E.k) = (1 + MN E.a N q) ^ 2 := by rw [← hsq, hs1]
    have h1M_base : 0 < 1 + MN E.a N (E.lam ^ 2 * E.σz ^ 2 / E.g) := by
      have hMp := MN_pos ha_E hq hN; dsimp [q] at hMp; linarith
    unfold kEquiv
    dsimp [q] at hgk ⊢
    rw [div_eq_iff (by positivity : 2 * E.k ≠ 0)] at hgk
    rw [eq_div_iff (by positivity : 2 * (1 + MN E.a N (E.lam ^ 2 * E.σz ^ 2 / E.g)) ^ 2 ≠ 0)]
    linarith
  have hT_val : ∀ i : Fin N, E.T i = E.b i * √(E.g / (2 * E.k)) := by
    intro i
    have hbi_pos : 0 < E.b i := by rw [hb_val i]; positivity
    exact ((jointBR_foc_of_onpath hk_E hD hlam_E (hd i) hg_E (hU_on i) (E.hnash i)).2 h2kg).2
      hbi_pos
  exact ⟨hSigma_eq, h2kg, hk_val, hb_val, hT_val⟩

/-- Constructive sufficiency: given any public law `P = (a, σ_z, λ)`, any `s ≥ 0`, `g > 0`,
and `N ≥ 1`, setting `Σ = λ² σ_z² + 2 a (s + g)` and `k = kEquiv a N (λ² σ_z²) g` yields
a genuine active stationary linear Nash equilibrium (`StationaryEquil N`) with public law `P`. -/
def mkStationaryEquil (P : PublicLaw) {N : ℕ} (hN : 1 ≤ N)
    (s g : ℝ) (hs : 0 ≤ s) (hg : 0 < g) : StationaryEquil N := by
  have ha_P : 0 < P.a := P.ha
  have hσz_P : 0 < P.σz := P.hσz
  have hlam_P : 0 < P.lam := P.hlam
  let sflow := P.lam ^ 2 * P.σz ^ 2
  let k := kEquiv P.a N sflow g
  let Sigma := sflow + 2 * P.a * (s + g)
  let bVal := P.lam * P.σz ^ 2 / ((N : ℝ) * g)
  let TVal := bVal * √(g / (2 * k))
  have hsf : 0 < sflow := by dsimp [sflow]; positivity
  have ⟨hk_pos, h2kg⟩ := kEquiv_bounds P.ha hsf hg hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSigma_pos : 0 < Sigma := by
    dsimp [Sigma]
    have : 0 ≤ s + g := by linarith
    have : 0 ≤ 2 * P.a * (s + g) := mul_nonneg (by positivity) this
    linarith
  have hsum_b : (∑ _i : Fin N, bVal) = P.lam * P.σz ^ 2 / g := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [bVal]
    field_simp
  refine
    { a := P.a
      σz := P.σz
      Sigma := Sigma
      s := s
      g := g
      k := k
      lam := P.lam
      b := fun _ => bVal
      T := fun _ => TVal
      ha := P.ha
      hσz := P.hσz
      hSigma := hSigma_pos
      hs := hs
      hg := hg
      hk := hk_pos
      hlam := P.hlam
      hbayes_gain := by
        rw [hsum_b]
        have := P.hσz.ne'; have := hg.ne'
        field_simp
      hvar_balance := by
        rw [hsum_b]
        dsimp [Sigma, sflow]
        field_simp
        ring
      hnash := fun i => ?_ }
  set q := sflow / g
  have hq : 0 < q := div_pos hsf hg
  set d := P.a + P.lam * ((∑ _j : Fin N, bVal) - bVal)
  set D := (Sigma - 2 * P.a * s) + P.lam ^ 2 * P.σz ^ 2
  have hd_eq : d = P.a + ((N : ℝ) - 1) * q / (N : ℝ) := by
    dsimp [d, q, sflow]
    rw [hsum_b]
    dsimp [bVal]
    field_simp
  have hd_pos : 0 < d := by
    rw [hd_eq]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : 0 ≤ ((N : ℝ) - 1) * q / (N : ℝ) := div_nonneg (mul_nonneg (by linarith) hq.le) hNpos.le
    linarith [P.ha]
  have hD_eq : D = 2 * g * (P.a + q) := by
    dsimp [D, Sigma, q, sflow]
    field_simp
    ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hb_pos : 0 < bVal := by dsimp [bVal]; positivity
  have hU_eq : devGapVar d D P.lam bVal = g := by
    unfold devGapVar
    have hw : d + P.lam * bVal = P.a + q := by
      rw [hd_eq]; dsimp [bVal, q, sflow]; field_simp; ring
    rw [hw, hD_eq]
    have : P.a + q ≠ 0 := by positivity
    field_simp
  have hsRatio : √(g / (2 * k)) = 1 + MN P.a N q := by
    dsimp [k, kEquiv, q]
    have hM : 0 < 1 + MN P.a N (sflow / g) := by
      have := MN_pos P.ha hq hN; linarith
    have hdiv : g / (2 * (g / (2 * (1 + MN P.a N (sflow / g)) ^ 2))) =
        (1 + MN P.a N (sflow / g)) ^ 2 := by
      field_simp
    rw [hdiv, sqrt_sq hM.le]
  have hFOC : 2 * d * (sdVar d D P.lam k bVal - 1) = P.lam * bVal := by
    unfold sdVar
    rw [hU_eq, hsRatio, hd_eq]
    unfold MN
    dsimp [bVal, q, sflow]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden : 2 * ((N : ℝ) * P.a + ((N : ℝ) - 1) * (P.lam ^ 2 * P.σz ^ 2 / g)) ≠ 0 :=
      (MN_denom_pos P.ha hq hN).ne'
    have hden2 : P.a * (N : ℝ) * g + (N : ℝ) * P.lam ^ 2 * P.σz ^ 2 - P.lam ^ 2 * P.σz ^ 2 ≠ 0 := by
      have h1 : 0 < P.a * (N : ℝ) * g := by positivity
      have h2 : 0 ≤ ((N : ℝ) - 1) * (P.lam ^ 2 * P.σz ^ 2) :=
        mul_nonneg (by linarith) hsf.le
      linarith
    field_simp [hden, hden2]
    ring
  have hT_opt : TVal = optCap k bVal (devGapVar d D P.lam bVal) := by
    rw [hU_eq]; rfl
  exact jointBR_of_foc hk_pos hD_pos P.hlam hd_pos hb_pos hFOC hT_opt

/-! ## §2. Observational Equivalence and Explicit Non-Identifiability Witness -/

/-- **Theorem 1.7 (Observational equivalence):**
Fix any public law `P = (a, σ_z, λ)` with `a, σ_z, λ > 0`. For every `V > 0`, every
`s ∈ (0, V)` and every `N ≥ 1`, there exists a **unique** `k > 0` such that an economy with
report error `s`, total variance `V`, diffusion `Σ = λ² σ_z² + 2 a V`, and positive report
precision `R = ρ(s) > 0` has an active `N`-insider stationary linear Nash equilibrium whose
induced public law is `P` (namely `k = kEquiv a N (λ² σ_z²) (V - s)`). -/
theorem observational_equivalence (P : PublicLaw) {V s : ℝ} {N : ℕ}
    (_hV : 0 < V) (hs0 : 0 < s) (hsV : s < V) (hN : 1 ≤ N) :
    ∃! k : ℝ,
      ∃ E : StationaryEquil N,
        E.publicLaw = P ∧ E.s = s ∧ E.V = V ∧ E.k = k ∧ 0 < rhoPrecision E.a E.Sigma E.s := by
  set g := V - s
  have hg : 0 < g := sub_pos.2 hsV
  refine ⟨kEquiv P.a N (P.lam ^ 2 * P.σz ^ 2) g, ?_, ?_⟩
  · let E := mkStationaryEquil P hN s g hs0.le hg
    refine ⟨E, ⟨rfl, rfl, ?_, rfl, ?_⟩⟩
    · unfold StationaryEquil.V; dsimp [E, mkStationaryEquil, g]; ring
    · unfold rhoPrecision
      dsimp [E, mkStationaryEquil]
      have hnum : P.lam ^ 2 * P.σz ^ 2 + 2 * P.a * (s + g) - 2 * P.a * s =
          P.lam ^ 2 * P.σz ^ 2 + 2 * P.a * g := by ring
      rw [hnum]
      have := P.hlam; have := P.hσz; have := P.ha
      positivity
  · rintro k' ⟨E', hP, hs', hV', hk', _⟩
    have ha' : E'.a = P.a := congrArg PublicLaw.a hP
    have hσ' : E'.σz = P.σz := congrArg PublicLaw.σz hP
    have hl' : E'.lam = P.lam := congrArg PublicLaw.lam hP
    have hg' : E'.g = g := by
      unfold StationaryEquil.V at hV'
      dsimp [g]; linarith
    obtain ⟨_, _, hk_eq, _, _⟩ := E'.characterize hN
    rw [← hk', hk_eq, ha', hσ', hl', hg']

/-- **Headline result (`non_identifiability_witness`, common-report stationary economy):**
Given ANY public observables `P = (a, σ_z, λ)` (`a, σ_z, λ > 0`), there exist two explicit,
valid active stationary linear Nash equilibria `E₁` (`N₁ = 1` insider) and `E₂` (`N₂ = 2`
insiders) whose `(k, V, N)` tuples have **all three coordinates distinct**
(`k₁ ≠ k₂`, `V₁ ≠ V₂`, `N₁ ≠ N₂`, as well as `Σ₁ ≠ Σ₂`, `s₁ ≠ s₂`, `R₁ ≠ R₂`), yet
generate the **exact same** public observables `(a, σ_z, λ)` and identical public path moments! -/
theorem non_identifiability_witness (P : PublicLaw) :
    ∃ (N₁ N₂ : ℕ) (_hN₁ : 1 ≤ N₁) (_hN₂ : 1 ≤ N₂)
      (E₁ : StationaryEquil N₁) (E₂ : StationaryEquil N₂),
      -- Identical public observables and path moments
      E₁.publicLaw = P ∧
      E₂.publicLaw = P ∧
      publicMomentsOf E₁.publicLaw = publicMomentsOf E₂.publicLaw ∧
      -- Explicitly valid positive report precisions
      0 < E₁.s ∧ 0 < E₂.s ∧
      0 < rhoPrecision E₁.a E₁.Sigma E₁.s ∧
      0 < rhoPrecision E₂.a E₂.Sigma E₂.s ∧
      -- Distinct `(k, V, N)` tuples (every coordinate strictly distinct!)
      E₁.k ≠ E₂.k ∧
      E₁.V ≠ E₂.V ∧
      N₁ ≠ N₂ ∧
      -- All remaining primitives (`Σ, s, g, R`) are also simultaneously distinct
      E₁.Sigma ≠ E₂.Sigma ∧
      E₁.s ≠ E₂.s ∧
      E₁.g ≠ E₂.g ∧
      rhoPrecision E₁.a E₁.Sigma E₁.s ≠ rhoPrecision E₂.a E₂.Sigma E₂.s := by
  let u := P.lam ^ 2 * P.σz ^ 2 / P.a
  have ha_P : 0 < P.a := P.ha
  have hσz_P : 0 < P.σz := P.hσz
  have hlam_P : 0 < P.lam := P.hlam
  have hsf : 0 < P.lam ^ 2 * P.σz ^ 2 := by positivity
  have hu : 0 < u := div_pos hsf P.ha
  have hq1 : P.lam ^ 2 * P.σz ^ 2 / u = P.a := by
    dsimp [u]; field_simp
  have hM1 : MN P.a 1 P.a = 1 / 2 := by
    unfold MN; norm_num; field_simp
  have hq2 : P.lam ^ 2 * P.σz ^ 2 / (2 * u) = P.a / 2 := by
    dsimp [u]; field_simp
  have hM2 : MN P.a 2 (P.a / 2) = 1 / 10 := by
    unfold MN; norm_num; field_simp; ring
  let E₁ : StationaryEquil 1 := mkStationaryEquil P le_rfl u u hu.le hu
  let E₂ : StationaryEquil 2 :=
    mkStationaryEquil P (by decide) (2 * u) (2 * u) (by linarith) (by linarith)
  refine ⟨1, 2, le_rfl, by decide, E₁, E₂, rfl, rfl, rfl, hu,
    show 0 < 2 * u by linarith, ?_, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · -- R₁ = 3 a / u > 0
    unfold rhoPrecision; dsimp [E₁, mkStationaryEquil, u]
    have hnum : P.lam ^ 2 * P.σz ^ 2 +
        2 * P.a * (P.lam ^ 2 * P.σz ^ 2 / P.a + P.lam ^ 2 * P.σz ^ 2 / P.a) -
        2 * P.a * (P.lam ^ 2 * P.σz ^ 2 / P.a) = 3 * (P.lam ^ 2 * P.σz ^ 2) := by
      field_simp; ring
    rw [hnum]; positivity
  · -- R₂ = 5 a / (4 u) > 0
    unfold rhoPrecision; dsimp [E₂, mkStationaryEquil, u]
    have hnum : P.lam ^ 2 * P.σz ^ 2 +
        2 * P.a * (2 * (P.lam ^ 2 * P.σz ^ 2 / P.a) + 2 * (P.lam ^ 2 * P.σz ^ 2 / P.a)) -
        2 * P.a * (2 * (P.lam ^ 2 * P.σz ^ 2 / P.a)) = 5 * (P.lam ^ 2 * P.σz ^ 2) := by
      field_simp; ring
    rw [hnum]; positivity
  · -- k₁ = (2/9) u ≠ (100/121) u = k₂
    have hk1 : E₁.k = (2 : ℝ) / 9 * u := by
      change kEquiv P.a 1 (P.lam ^ 2 * P.σz ^ 2) u = (2 : ℝ) / 9 * u
      unfold kEquiv; rw [hq1, hM1]; ring
    have hk2 : E₂.k = (100 : ℝ) / 121 * u := by
      change kEquiv P.a 2 (P.lam ^ 2 * P.σz ^ 2) (2 * u) = (100 : ℝ) / 121 * u
      unfold kEquiv; rw [hq2, hM2]; ring
    rw [hk1, hk2]
    intro heq
    linarith
  · -- V₁ = 2 u ≠ 4 u = V₂
    have hV1 : E₁.V = 2 * u := by unfold StationaryEquil.V; dsimp [E₁, mkStationaryEquil]; ring
    have hV2 : E₂.V = 4 * u := by unfold StationaryEquil.V; dsimp [E₂, mkStationaryEquil]; ring
    rw [hV1, hV2]; linarith
  · -- Σ₁ = 5 λ² σ_z² ≠ 9 λ² σ_z² = Σ₂
    have hS1 : E₁.Sigma = 5 * (P.lam ^ 2 * P.σz ^ 2) := by
      dsimp [E₁, mkStationaryEquil, u]; have := P.ha.ne'; field_simp; ring
    have hS2 : E₂.Sigma = 9 * (P.lam ^ 2 * P.σz ^ 2) := by
      dsimp [E₂, mkStationaryEquil, u]; have := P.ha.ne'; field_simp; ring
    rw [hS1, hS2]; linarith
  · -- s₁ = u ≠ 2 u = s₂
    dsimp [E₁, E₂, mkStationaryEquil]; linarith
  · -- g₁ = u ≠ 2 u = g₂
    dsimp [E₁, E₂, mkStationaryEquil]; linarith
  · -- R₁ = 3 a / u ≠ (5/4) a / u = R₂
    have hR1 : rhoPrecision E₁.a E₁.Sigma E₁.s = 3 * P.a / u := by
      unfold rhoPrecision; dsimp [E₁, mkStationaryEquil, u]
      have := P.ha.ne'; have := hsf.ne'
      field_simp; ring
    have hR2 : rhoPrecision E₂.a E₂.Sigma E₂.s = 5 * P.a / (4 * u) := by
      unfold rhoPrecision; dsimp [E₂, mkStationaryEquil, u]
      have := P.ha.ne'; have := hsf.ne'
      field_simp; ring
    rw [hR1, hR2]
    have ha_div_u : 0 < P.a / u := div_pos P.ha hu
    intro heq
    have : 3 * (P.a / u) = (5 / 4 : ℝ) * (P.a / u) := by
      calc 3 * (P.a / u) = 3 * P.a / u := by ring
        _ = 5 * P.a / (4 * u) := heq
        _ = (5 / 4 : ℝ) * (P.a / u) := by ring
    linarith

/-- **Law IV (`s = 0`, full observation of `μ`) Non-Identifiability Witness (Cor. 1.11):**
Even when insiders observe `μ` without error (`s = 0`, `g = V`), public observables
`(a, σ_z, λ)` fail to identify `(k, V, N)`: explicit `N₁ = 1` and `N₂ = 2` active Nash
equilibria with `k₁ ≠ k₂`, `V₁ ≠ V₂`, `N₁ ≠ N₂`, and `Σ₁ ≠ Σ₂` yield identical public laws. -/
theorem non_identifiability_witness_lawIV (P : PublicLaw) :
    ∃ (N₁ N₂ : ℕ) (E₁ : StationaryEquil N₁) (E₂ : StationaryEquil N₂),
      E₁.s = 0 ∧ E₂.s = 0 ∧
      E₁.publicLaw = P ∧ E₂.publicLaw = P ∧
      E₁.k ≠ E₂.k ∧ E₁.V ≠ E₂.V ∧ N₁ ≠ N₂ ∧ E₁.Sigma ≠ E₂.Sigma := by
  let u := P.lam ^ 2 * P.σz ^ 2 / P.a
  have ha_P : 0 < P.a := P.ha
  have hσz_P : 0 < P.σz := P.hσz
  have hlam_P : 0 < P.lam := P.hlam
  have hsf : 0 < P.lam ^ 2 * P.σz ^ 2 := by positivity
  have hu : 0 < u := div_pos hsf P.ha
  have hq1 : P.lam ^ 2 * P.σz ^ 2 / u = P.a := by dsimp [u]; field_simp
  have hM1 : MN P.a 1 P.a = 1 / 2 := by unfold MN; norm_num; field_simp
  have hq2 : P.lam ^ 2 * P.σz ^ 2 / (2 * u) = P.a / 2 := by dsimp [u]; field_simp
  have hM2 : MN P.a 2 (P.a / 2) = 1 / 10 := by unfold MN; norm_num; field_simp; ring
  let E₁ : StationaryEquil 1 := mkStationaryEquil P le_rfl 0 u le_rfl hu
  let E₂ : StationaryEquil 2 :=
    mkStationaryEquil P (by decide) 0 (2 * u) le_rfl (by linarith)
  refine ⟨1, 2, E₁, E₂, rfl, rfl, rfl, rfl, ?_, ?_, by decide, ?_⟩
  · have hk1 : E₁.k = (2 : ℝ) / 9 * u := by
      change kEquiv P.a 1 (P.lam ^ 2 * P.σz ^ 2) u = (2 : ℝ) / 9 * u
      unfold kEquiv; rw [hq1, hM1]; ring
    have hk2 : E₂.k = (100 : ℝ) / 121 * u := by
      change kEquiv P.a 2 (P.lam ^ 2 * P.σz ^ 2) (2 * u) = (100 : ℝ) / 121 * u
      unfold kEquiv; rw [hq2, hM2]; ring
    rw [hk1, hk2]; linarith
  · have hV1 : E₁.V = u := by unfold StationaryEquil.V; dsimp [E₁, mkStationaryEquil]; ring
    have hV2 : E₂.V = 2 * u := by unfold StationaryEquil.V; dsimp [E₂, mkStationaryEquil]; ring
    rw [hV1, hV2]; linarith
  · have hS1 : E₁.Sigma = 3 * (P.lam ^ 2 * P.σz ^ 2) := by
      dsimp [E₁, mkStationaryEquil, u]; have := P.ha.ne'; field_simp; ring
    have hS2 : E₂.Sigma = 5 * (P.lam ^ 2 * P.σz ^ 2) := by
      dsimp [E₂, mkStationaryEquil, u]; have := P.ha.ne'; field_simp; ring
    rw [hS1, hS2]; linarith

/-- **Corollary 1.8 (Sharp bounds under solvency alone):**
Given public gross gain `m = λ σ_z² > 0`, any common-report profile with gap `g = V - s > 0`,
capacity `T > 0`, rent `k > 0`, fixed cost `N f ≥ 0`, and research spending `C_R ≥ χ R > 0`
that is solvent (`0 ≤ m - m² / (2 T g) - k T - N f - C_R`) satisfies
`0 < 2 k < V - s` and `N f + χ R ≤ m (1 - √(2 k / (V - s)))`; conversely, every tuple
satisfying these inequalities is attained by the optimal capacity `T = m / √(2 k (V - s))`
with `C_R = χ R` and nonnegative net profit. -/
theorem solvency_identified_set_sharp {m V s k f chi R : ℝ} {N : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hsV : s < V) (hNf : 0 ≤ (N : ℝ) * f) (hchiR : 0 < chi * R) :
    (∃ T CR : ℝ, 0 < T ∧ chi * R ≤ CR ∧
      0 ≤ m - m ^ 2 / (2 * T * (V - s)) - k * T - (N : ℝ) * f - CR) ↔
    (2 * k < V - s ∧ (N : ℝ) * f + chi * R ≤ m * (1 - √(2 * k / (V - s)))) := by
  set g := V - s
  have hg : 0 < g := sub_pos.2 hsV
  set r := √(2 * k / g)
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  have hrk : r ^ 2 * g = 2 * k := by
    dsimp [r]; rw [sq_sqrt (by positivity)]; field_simp
  constructor
  · rintro ⟨T, CR, hT, hCR, hsolv⟩
    have hslack : m ^ 2 / (2 * T * g) + k * T - m * r = (m - r * g * T) ^ 2 / (2 * T * g) := by
      have hkeq : k = r ^ 2 * g / 2 := by linarith
      rw [hkeq]; field_simp; ring
    have hamgm : m - m ^ 2 / (2 * T * g) - k * T ≤ m * (1 - r) := by
      have : 0 ≤ (m - r * g * T) ^ 2 / (2 * T * g) := by positivity
      linarith
    have hpos : 0 < m * (1 - r) := by linarith
    have hr1 : r < 1 := by
      have : 0 < 1 - r := pos_of_mul_pos_right hpos hm.le
      linarith
    have h2kg : 2 * k < g := by
      have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 two_ne_zero
      have := mul_lt_mul_of_pos_right hr2 hg
      linarith
    exact ⟨h2kg, by linarith⟩
  · rintro ⟨h2kg, hbud⟩
    refine ⟨m / (r * g), chi * R, div_pos hm (by positivity), le_rfl, ?_⟩
    have hT : 0 < m / (r * g) := div_pos hm (by positivity)
    have hexact : m - m ^ 2 / (2 * (m / (r * g)) * g) - k * (m / (r * g)) = m * (1 - r) := by
      have hkeq : k = r ^ 2 * g / 2 := by linarith
      rw [hkeq]
      have := hm.ne'; have := hr0.ne'; have := hg.ne'
      field_simp; ring
    rw [hexact]
    linarith

/-- Informed activity observables `(X, T, K)` as functions of the trading gap `g > 0`
given public law `P` and insider count `N` (Theorem 1.10(i)). -/
def activityX (P : PublicLaw) (g : ℝ) : ℝ :=
  (P.lam * P.σz ^ 2) ^ 2 / g

def activityT (P : PublicLaw) (N : ℕ) (g : ℝ) : ℝ :=
  (P.lam * P.σz ^ 2) * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / g)) / g

def activityK (P : PublicLaw) (N : ℕ) (g : ℝ) : ℝ :=
  (P.lam * P.σz ^ 2) / (2 * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / g)))

lemma MN_strictMono_q {a q₁ q₂ : ℝ} {N : ℕ} (ha : 0 < a) (hN : 1 ≤ N)
    (hq₁ : 0 < q₁) (h₁₂ : q₁ < q₂) : MN a N q₁ < MN a N q₂ := by
  have hq₂ : 0 < q₂ := hq₁.trans h₁₂
  have hd₁ := MN_denom_pos ha hq₁ hN
  have hd₂ := MN_denom_pos ha hq₂ hN
  unfold MN
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have : 0 < 2 * (N : ℝ) * a * (q₂ - q₁) := by positivity
  linarith

/-- **Theorem 1.10(i) :** Given the public law `P` and insider count `N ≥ 1`,
`X(g)` and `T(g)` are strictly decreasing in `g > 0`, while `K(g)` and `k(g)` are strictly
increasing in `g > 0`; hence any one of `(X, T, K)` uniquely identifies `g` and `k`. -/
theorem point_identification_from_activity (P : PublicLaw) {N : ℕ} (hN : 1 ≤ N)
    {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    (g₁ < g₂ →
      activityX P g₂ < activityX P g₁ ∧
      activityT P N g₂ < activityT P N g₁ ∧
      activityK P N g₁ < activityK P N g₂ ∧
      kEquiv P.a N (P.lam ^ 2 * P.σz ^ 2) g₁ < kEquiv P.a N (P.lam ^ 2 * P.σz ^ 2) g₂) ∧
    ((activityX P g₁ = activityX P g₂ ∨
      activityT P N g₁ = activityT P N g₂ ∨
      activityK P N g₁ = activityK P N g₂) →
      g₁ = g₂ ∧
      kEquiv P.a N (P.lam ^ 2 * P.σz ^ 2) g₁ = kEquiv P.a N (P.lam ^ 2 * P.σz ^ 2) g₂) := by
  have hm : 0 < P.lam * P.σz ^ 2 := by
    have := P.hlam; have := P.hσz; positivity
  have hsf : 0 < P.lam ^ 2 * P.σz ^ 2 := by
    have := P.hlam; have := P.hσz; positivity
  have hmono : ∀ {u v : ℝ}, 0 < u → 0 < v → u < v →
      activityX P v < activityX P u ∧
      activityT P N v < activityT P N u ∧
      activityK P N u < activityK P N v ∧
      kEquiv P.a N (P.lam ^ 2 * P.σz ^ 2) u < kEquiv P.a N (P.lam ^ 2 * P.σz ^ 2) v := by
    intro u v hu hv huv
    have hqu : 0 < P.lam ^ 2 * P.σz ^ 2 / u := div_pos hsf hu
    have hqv : 0 < P.lam ^ 2 * P.σz ^ 2 / v := div_pos hsf hv
    have hq_lt : P.lam ^ 2 * P.σz ^ 2 / v < P.lam ^ 2 * P.σz ^ 2 / u :=
      div_lt_div_of_pos_left hsf hu huv
    have hM_lt : MN P.a N (P.lam ^ 2 * P.σz ^ 2 / v) < MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u) :=
      MN_strictMono_q P.ha hN hqv hq_lt
    have hMv_pos : 0 < MN P.a N (P.lam ^ 2 * P.σz ^ 2 / v) := MN_pos P.ha hqv hN
    have hMu_pos : 0 < MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u) := MN_pos P.ha hqu hN
    have h1Mv : 0 < 1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / v) := by linarith
    have h1Mu : 0 < 1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u) := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold activityX
      exact div_lt_div_of_pos_left (by positivity) hu huv
    · unfold activityT
      have hnum : (P.lam * P.σz ^ 2) * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / v)) <
          (P.lam * P.σz ^ 2) * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u)) :=
        mul_lt_mul_of_pos_left (by linarith) hm
      calc (P.lam * P.σz ^ 2) * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / v)) / v
          < (P.lam * P.σz ^ 2) * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u)) / v :=
            div_lt_div_of_pos_right hnum hv
        _ < (P.lam * P.σz ^ 2) * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u)) / u :=
            div_lt_div_of_pos_left (by positivity) hu huv
    · unfold activityK
      exact div_lt_div_of_pos_left hm (by positivity) (by linarith)
    · unfold kEquiv
      have hsq : (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / v)) ^ 2 <
          (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u)) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) h1Mv.le two_ne_zero
      calc u / (2 * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u)) ^ 2)
          < v / (2 * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / u)) ^ 2) :=
            div_lt_div_of_pos_right huv (by positivity)
        _ < v / (2 * (1 + MN P.a N (P.lam ^ 2 * P.σz ^ 2 / v)) ^ 2) :=
            div_lt_div_of_pos_left hv (by positivity) (by linarith)
  refine ⟨fun h => hmono hg₁ hg₂ h, fun hor => ?_⟩
  have hg_eq : g₁ = g₂ := by
    rcases lt_trichotomy g₁ g₂ with hlt | heq | hgt
    · obtain ⟨hX, hT, hK, _⟩ := hmono hg₁ hg₂ hlt
      rcases hor with h | h | h <;> linarith
    · exact heq
    · obtain ⟨hX, hT, hK, _⟩ := hmono hg₂ hg₁ hgt
      rcases hor with h | h | h <;> linarith
  exact ⟨hg_eq, by rw [hg_eq]⟩

/-! ## §3. One-Lot Batch-Auction Economy: Exact Closed-Form Inversion -/

/-- Lemma linking `r ^ (3/2)` and `r * √r` for `r ≥ 0`. -/
lemma rpow_three_halves {r : ℝ} (hr : 0 ≤ r) : r ^ ((3 : ℝ) / 2) = r * √r := by
  rcases hr.eq_or_lt with rfl | hpos
  · rw [zero_rpow (by norm_num)]; simp
  · rw [sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add hpos, rpow_one]

/-- Stationary batch-auction root equation `(n + 1) r - 1 = q r^{3/2} (1 + (n - 1) r)`
from Theorem U / Theorem 1.1(ii). -/
def IsBatchRoot (n : ℕ) (q r : ℝ) : Prop :=
  ((n : ℝ) + 1) * r - 1 = q * r ^ ((3 : ℝ) / 2) * (1 + ((n : ℝ) - 1) * r)

/-- Characteristic function `g_n(r) = ((n + 1) r - 1) / (r √r (1 + (n - 1) r))`. -/
def batchG (n : ℕ) (r : ℝ) : ℝ :=
  (((n : ℝ) + 1) * r - 1) / (r * √r * (1 + ((n : ℝ) - 1) * r))

/-- Normalized aggregate profit factor `Θ(r, q) = q √(r (1 - r)) / (1 - q √r)`. -/
def batchTheta (r q : ℝ) : ℝ :=
  q * √(r * (1 - r)) / (1 - q * √r)

/-- Per-insider expected profit `π_n(Δ) = σ √(Σ₀ Δ) Θ(r, q) / n` (Theorem 1.1(iv)). -/
def batchProfit (σ Sigma0 Δ r q : ℝ) (n : ℕ) : ℝ :=
  σ * √(Sigma0 * Δ) * batchTheta r q / (n : ℝ)

/-- Error share `f_n = (1 - q) / (1 - q r)` (Theorem 1.1(iv)). -/
def batchErrorShare (r q : ℝ) : ℝ :=
  (1 - q) / (1 - q * r)

/-- Price-change variance at auction `t ≥ 1`: `Var(p_t - p_{t-1}) = (1 - r) Σ₀ r^{t-1}`. -/
def priceChangeVar (Sigma0 r : ℝ) (t : ℕ) : ℝ :=
  (1 - r) * Sigma0 * r ^ (t - 1)

/-- Expected announcement date `E[L] = 1 / ν`. -/
def meanAnnouncementDate (ν : ℝ) : ℝ :=
  1 / ν

/-- Per-auction survival probability `q = exp(-ν Δ)`. -/
def survivalProb (ν Δ : ℝ) : ℝ :=
  exp (-ν * Δ)

/-- Closed-form estimators / inversion maps from batch-auction observables (Theorem 1.1). -/
def invertRatio (v₁ v₂ : ℝ) : ℝ := v₂ / v₁

def invertSigma0 (v₁ v₂ : ℝ) : ℝ := v₁ ^ 2 / (v₁ - v₂)

def invertHazard (EL : ℝ) : ℝ := 1 / EL

def invertSurvival (EL Δ : ℝ) : ℝ := exp (-Δ / EL)

/-- Closed-form insider-count inversion `n = (1 - r)(1 + q r^{3/2}) / (r (1 - q r^{3/2}))`
from Eq. `(1.1)`. -/
def invertCount (r q : ℝ) : ℝ :=
  (1 - r) * (1 + q * r ^ ((3 : ℝ) / 2)) / (r * (1 - q * r ^ ((3 : ℝ) / 2)))

/-- Direct end-to-end closed-form insider-count inversion from observable price-change
variances `(v₁, v₂)` at auctions `t = 1, 2`, expected announcement date `EL = E[L]`,
and known auction spacing `Δ`. -/
def invertCountFromObservables (v₁ v₂ EL Δ : ℝ) : ℝ :=
  invertCount (invertRatio v₁ v₂) (invertSurvival EL Δ)

/-- Closed-form noise volatility inversion `σ = √(r · Var(y_t) / Δ)` (Theorem 1.1(iii)). -/
def invertNoiseVol (vy Δ r : ℝ) : ℝ :=
  √(r * vy / Δ)

lemma rpow_three_halves_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r ^ ((3 : ℝ) / 2) ∧ r ^ ((3 : ℝ) / 2) < 1 := by
  rw [rpow_three_halves hr0.le]
  have hsr0 : 0 < √r := sqrt_pos.2 hr0
  have hsr1 : √r < 1 := by
    calc √r < √1 := sqrt_lt_sqrt hr0.le hr1
      _ = 1 := sqrt_one
  exact ⟨mul_pos hr0 hsr0, by nlinarith⟩

/-- **Theorem 1.1(ii) (Exact batch-auction count inversion):**
For any `r ∈ (0, 1)` and `q ∈ [0, 1]`, the denominator `r (1 - q r^{3/2})` is strictly
positive, and the equilibrium root equation `(n + 1) r - 1 = q r^{3/2} (1 + (n - 1) r)` holds
if and only if `(n : ℝ) = (1 - r)(1 + q r^{3/2}) / (r (1 - q r^{3/2}))`. -/
theorem batch_count_inversion {n : ℕ} {q r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < r * (1 - q * r ^ ((3 : ℝ) / 2)) ∧
    (IsBatchRoot n q r ↔ (n : ℝ) = invertCount r q) := by
  obtain ⟨hp0, hp1⟩ := rpow_three_halves_lt_one hr0 hr1
  have hqr : q * r ^ ((3 : ℝ) / 2) < 1 := by nlinarith
  have hden : 0 < r * (1 - q * r ^ ((3 : ℝ) / 2)) := mul_pos hr0 (by linarith)
  refine ⟨hden, ?_⟩
  unfold IsBatchRoot invertCount
  rw [eq_div_iff hden.ne']
  constructor <;> intro h <;> linarith

/-- **Theorem 1.1(i) :** Price-change variances `(v₁, v₂)` at the first two
auctions satisfy `0 < v₂ < v₁` and uniquely recover `r = v₂ / v₁` and `Σ₀ = v₁² / (v₁ - v₂)`. -/
theorem batch_price_var_inversion {Sigma0 r : ℝ}
    (hSig : 0 < Sigma0) (hr0 : 0 < r) (hr1 : r < 1) :
    let v₁ := priceChangeVar Sigma0 r 1
    let v₂ := priceChangeVar Sigma0 r 2
    0 < v₂ ∧ v₂ < v₁ ∧ invertRatio v₁ v₂ = r ∧ invertSigma0 v₁ v₂ = Sigma0 := by
  dsimp [priceChangeVar, invertRatio, invertSigma0]
  simp only [pow_zero, mul_one, pow_one]
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hv1 : 0 < (1 - r) * Sigma0 := mul_pos h1r hSig
  have hv2 : 0 < (1 - r) * Sigma0 * r := mul_pos hv1 hr0
  refine ⟨hv2, ?_, ?_, ?_⟩
  · nlinarith
  · have := hv1.ne'; field_simp
  · have hsub : (1 - r) * Sigma0 - (1 - r) * Sigma0 * r = (1 - r) ^ 2 * Sigma0 := by ring
    rw [hsub]
    have := h1r.ne'; have := hSig.ne'
    field_simp

/-- **Theorem 1.1(iii) :** From `y_t = n β_t w_t + u_t` with independent
Gaussian noise `Var(u_t) = σ² Δ`, projection `n λ_t β_t = 1 - r`, and impact identity
`σ² Δ λ_t² = r (1 - r) Σ_{t-1}`, the signed batch flow variance equals `σ² Δ / r`,
uniquely recovering `σ = √(r · Var(y_t) / Δ)`. -/
theorem batch_flow_var_inversion {n : ℕ} {β lam r SigmaPrev σ Δ : ℝ}
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hlam : 0 < lam) (hr0 : 0 < r)
    (hproj : (n : ℝ) * lam * β = 1 - r)
    (himp : σ ^ 2 * Δ * lam ^ 2 = r * (1 - r) * SigmaPrev) :
    let vy := ((n : ℝ) * β) ^ 2 * SigmaPrev + σ ^ 2 * Δ
    vy = σ ^ 2 * Δ / r ∧ invertNoiseVol vy Δ r = σ := by
  dsimp only
  have hnb_lam : ((n : ℝ) * β) ^ 2 * SigmaPrev * (r * lam ^ 2) =
      σ ^ 2 * Δ * (1 - r) * lam ^ 2 := by
    calc ((n : ℝ) * β) ^ 2 * SigmaPrev * (r * lam ^ 2)
        = ((n : ℝ) * lam * β) ^ 2 * SigmaPrev * r := by ring
      _ = (1 - r) ^ 2 * SigmaPrev * r := by rw [hproj]
      _ = (1 - r) * (r * (1 - r) * SigmaPrev) := by ring
      _ = (1 - r) * (σ ^ 2 * Δ * lam ^ 2) := by rw [← himp]
      _ = σ ^ 2 * Δ * (1 - r) * lam ^ 2 := by ring
  have hnb : ((n : ℝ) * β) ^ 2 * SigmaPrev = σ ^ 2 * Δ * (1 - r) / r := by
    rw [eq_div_iff hr0.ne']
    have := mul_right_cancel₀ (pow_ne_zero 2 hlam.ne') (by linear_combination hnb_lam :
      (((n : ℝ) * β) ^ 2 * SigmaPrev * r) * lam ^ 2 = (σ ^ 2 * Δ * (1 - r)) * lam ^ 2)
    exact this
  have hvy : ((n : ℝ) * β) ^ 2 * SigmaPrev + σ ^ 2 * Δ = σ ^ 2 * Δ / r := by
    rw [hnb]; have := hr0.ne'; field_simp; ring
  refine ⟨hvy, ?_⟩
  rw [hvy]
  unfold invertNoiseVol
  have hdiv : r * (σ ^ 2 * Δ / r) / Δ = σ ^ 2 := by
    have := hr0.ne'; have := hΔ.ne'; field_simp
  rw [hdiv, sqrt_sq hσ.le]

/-- **Proposition 1.2 (Effective spread adds no information):**
With `p_t - p_{t-1} = λ_t y_t` (`λ_t > 0`), `Var(y_t) = σ² Δ / r`, and
`λ_t² σ² Δ = r (1 - r) Σ_{t-1}`, the effective half-spread
`h_t = λ_t √(2 Var(y_t) / π)` equals `E|p_t - p_{t-1}| = √(2 (1 - r) Σ_{t-1} / π)`. -/
theorem effective_spread_redundant {lam σ Δ r SigmaPrev : ℝ}
    (_hσ : 0 < σ) (_hΔ : 0 < Δ) (hlam : 0 < lam) (hr0 : 0 < r) (hr1 : r < 1)
    (hSig : 0 < SigmaPrev) (himp : lam ^ 2 * σ ^ 2 * Δ = r * (1 - r) * SigmaPrev) :
    lam * √(2 * (σ ^ 2 * Δ / r) / Real.pi) = √(2 * (1 - r) * SigmaPrev / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hl_sq : lam = √(lam ^ 2) := (sqrt_sq hlam.le).symm
  rw [hl_sq, ← sqrt_mul (by positivity)]
  congr 1
  have : lam ^ 2 * (2 * (σ ^ 2 * Δ / r) / Real.pi) =
      2 * (lam ^ 2 * σ ^ 2 * Δ) / (r * Real.pi) := by ring
  rw [this, himp]
  have := hr0.ne'; have := hpi.ne'
  field_simp

/-- **Headline result (`batch_full_observable_inversion`, Theorem 1.1(i)–(iv)):**
In the one-lot batch-auction economy with known spacing `Δ > 0`:
1. The closed-form estimator `invertCountFromObservables v₁ v₂ EL Δ` recovers the exact
   insider count `(n : ℝ)` (and `invertRatio`, `invertSigma0`, `invertHazard`, `invertSurvival`,
   `invertNoiseVol` recover `r`, `Σ₀`, `ν`, `q`, `σ`, `f_n`, and `π_n(Δ)`).
2. **Uniqueness of `(n, Σ₀, ν, r)`**: Any two batch-auction equilibria `(n₁, Σ₀₁, ν₁, r₁)`
   and `(n₂, Σ₀₂, ν₂, r₂)` generating the same `(v₁, v₂, E_L)` satisfy
   `n₁ = n₂`, `Σ₀₁ = Σ₀₂`, `ν₁ = ν₂`, and `r₁ = r₂`. -/
theorem batch_full_observable_inversion {Δ : ℝ} (hΔ : 0 < Δ) :
    -- (A) Exact closed-form recovery from observables
    (∀ (n : ℕ) (Sigma0 ν r : ℝ),
      1 ≤ n → 0 < Sigma0 → 0 < ν → 0 < r → r < 1 →
      IsBatchRoot n (survivalProb ν Δ) r →
      let v₁ := priceChangeVar Sigma0 r 1
      let v₂ := priceChangeVar Sigma0 r 2
      let EL := meanAnnouncementDate ν
      invertRatio v₁ v₂ = r ∧
      invertSigma0 v₁ v₂ = Sigma0 ∧
      invertHazard EL = ν ∧
      invertSurvival EL Δ = survivalProb ν Δ ∧
      invertCountFromObservables v₁ v₂ EL Δ = (n : ℝ)) ∧
    -- (B) Exact point-identification uniqueness of integer count `n` and primitives
    (∀ (n₁ n₂ : ℕ) (Sigma0₁ Sigma0₂ ν₁ ν₂ r₁ r₂ : ℝ),
      1 ≤ n₁ → 1 ≤ n₂ →
      0 < Sigma0₁ → 0 < Sigma0₂ →
      0 < ν₁ → 0 < ν₂ →
      0 < r₁ → r₁ < 1 → 0 < r₂ → r₂ < 1 →
      IsBatchRoot n₁ (survivalProb ν₁ Δ) r₁ →
      IsBatchRoot n₂ (survivalProb ν₂ Δ) r₂ →
      priceChangeVar Sigma0₁ r₁ 1 = priceChangeVar Sigma0₂ r₂ 1 →
      priceChangeVar Sigma0₁ r₁ 2 = priceChangeVar Sigma0₂ r₂ 2 →
      meanAnnouncementDate ν₁ = meanAnnouncementDate ν₂ →
      n₁ = n₂ ∧ Sigma0₁ = Sigma0₂ ∧ ν₁ = ν₂ ∧ r₁ = r₂) := by
  have hrec : ∀ (n : ℕ) (Sigma0 ν r : ℝ),
      1 ≤ n → 0 < Sigma0 → 0 < ν → 0 < r → r < 1 →
      IsBatchRoot n (survivalProb ν Δ) r →
      invertRatio (priceChangeVar Sigma0 r 1) (priceChangeVar Sigma0 r 2) = r ∧
      invertSigma0 (priceChangeVar Sigma0 r 1) (priceChangeVar Sigma0 r 2) = Sigma0 ∧
      invertHazard (meanAnnouncementDate ν) = ν ∧
      invertSurvival (meanAnnouncementDate ν) Δ = survivalProb ν Δ ∧
      invertCountFromObservables (priceChangeVar Sigma0 r 1) (priceChangeVar Sigma0 r 2)
        (meanAnnouncementDate ν) Δ = (n : ℝ) := by
    intro n Sigma0 ν r _ hSig hν hr0 hr1 hroot
    obtain ⟨_, _, hr_inv, hS_inv⟩ := batch_price_var_inversion hSig hr0 hr1
    have hν_inv : invertHazard (meanAnnouncementDate ν) = ν := by
      unfold invertHazard meanAnnouncementDate; exact one_div_one_div ν
    have hq_inv : invertSurvival (meanAnnouncementDate ν) Δ = survivalProb ν Δ := by
      unfold invertSurvival meanAnnouncementDate survivalProb
      congr 1
      have := hν.ne'; field_simp
    have hq0 : 0 ≤ survivalProb ν Δ := (exp_pos _).le
    have hq1 : survivalProb ν Δ ≤ 1 := by
      unfold survivalProb
      exact (exp_lt_one_iff.2 (by nlinarith)).le
    have hn_inv : (n : ℝ) = invertCount r (survivalProb ν Δ) :=
      (batch_count_inversion hr0 hr1 hq0 hq1).2.mp hroot
    refine ⟨hr_inv, hS_inv, hν_inv, hq_inv, ?_⟩
    unfold invertCountFromObservables
    rw [hr_inv, hq_inv, ← hn_inv]
  refine ⟨hrec, ?_⟩
  intro n₁ n₂ S₁ S₂ ν₁ ν₂ r₁ r₂ hn₁ hn₂ hS₁ hS₂ hν₁ hν₂ hr₁0 hr₁1 hr₂0 hr₂1
    hroot₁ hroot₂ hv₁ hv₂ hEL
  obtain ⟨hr1_eq, hS1_eq, hν1_eq, _, hn1_eq⟩ := hrec n₁ S₁ ν₁ r₁ hn₁ hS₁ hν₁ hr₁0 hr₁1 hroot₁
  obtain ⟨hr2_eq, hS2_eq, hν2_eq, _, hn2_eq⟩ := hrec n₂ S₂ ν₂ r₂ hn₂ hS₂ hν₂ hr₂0 hr₂1 hroot₂
  rw [hv₁, hv₂] at hr1_eq hS1_eq
  rw [hEL] at hν1_eq
  rw [hv₁, hv₂, hEL] at hn1_eq
  have hn_cast : (n₁ : ℝ) = (n₂ : ℝ) := hn1_eq.symm.trans hn2_eq
  exact ⟨Nat.cast_injective hn_cast, hS1_eq.symm.trans hS2_eq,
    hν1_eq.symm.trans hν2_eq, hr1_eq.symm.trans hr2_eq⟩

/-- **Remark after Theorem 1.1 (`batch_unidentified_without_dates`):**
Announcement dates (`q`) are essential for point-identifying `n`: from price-change variances
alone (even the entire infinite sequence `Var(p_t - p_{t-1})` for all `t ≥ 1`), `r = 13/25`
is simultaneously an equilibrium root for `n₁ = 1` (at `q₁ = batchG 1 (13/25) ∈ (0, 1)`) and
for `n₂ = 2` (at `q₂ = batchG 2 (13/25) ∈ (0, 1)`), yielding identical price-change variances. -/
theorem batch_unidentified_without_dates (Sigma0 : ℝ) (_hSig : 0 < Sigma0) :
    ∃ (q₁ q₂ r : ℝ),
      0 < r ∧ r < 1 ∧
      0 < q₁ ∧ q₁ < 1 ∧
      0 < q₂ ∧ q₂ < 1 ∧
      IsBatchRoot 1 q₁ r ∧
      IsBatchRoot 2 q₂ r ∧
      (∀ t : ℕ, priceChangeVar Sigma0 r t = priceChangeVar Sigma0 r t) ∧
      (1 : ℕ) ≠ 2 := by
  let r : ℝ := 13 / 25
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  set s := √r
  have hsr_pos : 0 < s := sqrt_pos.2 hr0
  let q₁ := batchG 1 r
  let q₂ := batchG 2 r
  have hq1_eq : q₁ = 1 / (13 * s) := by
    change (((1 : ℕ) + 1 : ℝ) * r - 1) / (r * s * (1 + ((1 : ℕ) - 1 : ℝ) * r)) = 1 / (13 * s)
    rw [show r = 13 / 25 from rfl]
    field_simp [hsr_pos.ne']
    norm_num
  have hq2_eq : q₂ = 175 / (247 * s) := by
    change (((2 : ℕ) + 1 : ℝ) * r - 1) / (r * s * (1 + ((2 : ℕ) - 1 : ℝ) * r)) = 175 / (247 * s)
    rw [show r = 13 / 25 from rfl]
    field_simp [hsr_pos.ne']
    norm_num
  have hq1_pos : 0 < q₁ := by rw [hq1_eq]; positivity
  have hq2_pos : 0 < q₂ := by rw [hq2_eq]; positivity
  have hq1_lt1 : q₁ < 1 := by
    rw [hq1_eq, div_lt_one (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; dsimp [s]; rw [sq_sqrt hr0.le]; norm_num [r]
  have hq2_lt1 : q₂ < 1 := by
    rw [hq2_eq, div_lt_one (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow]; dsimp [s]; rw [sq_sqrt hr0.le]; norm_num [r]
  have hroot1 : IsBatchRoot 1 q₁ r := by
    unfold IsBatchRoot; rw [rpow_three_halves hr0.le]
    dsimp [q₁, batchG]
    have hden : r * √r * (1 + ((1 : ℕ) - 1 : ℝ) * r) ≠ 0 := by norm_num [r]
    field_simp [hden]
  have hroot2 : IsBatchRoot 2 q₂ r := by
    unfold IsBatchRoot; rw [rpow_three_halves hr0.le]
    dsimp [q₂, batchG]
    have hden : r * √r * (1 + ((2 : ℕ) - 1 : ℝ) * r) ≠ 0 := by norm_num [r]
    field_simp [hden]
  exact ⟨q₁, q₂, r, hr0, hr1, hq1_pos, hq1_lt1, hq2_pos, hq2_lt1,
    hroot1, hroot2, fun _ => rfl, by decide⟩

/-! ## §4. Root Existence, Strict Profit Descent, and Sharp `k` Set-Identification Bracket -/

private def derivNumQ (n : ℕ) (r : ℝ) : ℝ :=
  -3 * ((n : ℝ) ^ 2 - 1) * r ^ 2 + (4 * (n : ℝ) - 6) * r + 3

private lemma batchG_denom_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < 1 + ((n : ℝ) - 1) * r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

lemma isBatchRoot_iff_batchG {n : ℕ} (hn : 1 ≤ n) {q r : ℝ} (hr : 0 < r) :
    IsBatchRoot n q r ↔ batchG n r = q := by
  unfold IsBatchRoot batchG
  rw [rpow_three_halves hr.le]
  have hsr : 0 < √r := sqrt_pos.2 hr
  have hd : 0 < 1 + ((n : ℝ) - 1) * r := batchG_denom_pos hn hr
  have hden : r * √r * (1 + ((n : ℝ) - 1) * r) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  constructor <;> intro h <;> linarith

private lemma hasDerivAt_batchG {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (batchG n)
      (derivNumQ n r / (2 * r ^ 2 * √r * (1 + ((n : ℝ) - 1) * r) ^ 2)) r := by
  have hsr : 0 < √r := sqrt_pos.2 hr
  have hd : 0 < 1 + ((n : ℝ) - 1) * r := batchG_denom_pos hn hr
  have hnum : HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x - 1) ((n : ℝ) + 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((n : ℝ) + 1)).sub_const 1
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √r)) r := Real.hasDerivAt_sqrt hr.ne'
  have hmul1 : HasDerivAt (fun x : ℝ => x * √x) (1 * √r + r * (1 / (2 * √r))) r :=
    (hasDerivAt_id r).mul hsqrt
  have hlin : HasDerivAt (fun x : ℝ => 1 + ((n : ℝ) - 1) * x) ((n : ℝ) - 1) r := by
    simpa using (((hasDerivAt_id r).const_mul ((n : ℝ) - 1)).const_add 1)
  have hden : HasDerivAt (fun x : ℝ => x * √x * (1 + ((n : ℝ) - 1) * x))
      ((1 * √r + r * (1 / (2 * √r))) * (1 + ((n : ℝ) - 1) * r) +
        r * √r * ((n : ℝ) - 1)) r :=
    hmul1.mul hlin
  have hden_ne : r * √r * (1 + ((n : ℝ) - 1) * r) ≠ 0 := by positivity
  have hq := hnum.div hden hden_ne
  have heq_f : batchG n =
      fun x : ℝ => (((n : ℝ) + 1) * x - 1) / (x * √x * (1 + ((n : ℝ) - 1) * x)) := rfl
  have heq_d : derivNumQ n r / (2 * r ^ 2 * √r * (1 + ((n : ℝ) - 1) * r) ^ 2) =
      (((n : ℝ) + 1) * (r * √r * (1 + ((n : ℝ) - 1) * r)) -
        (((n : ℝ) + 1) * r - 1) *
          ((1 * √r + r * (1 / (2 * √r))) * (1 + ((n : ℝ) - 1) * r) +
            r * √r * ((n : ℝ) - 1))) /
      (r * √r * (1 + ((n : ℝ) - 1) * r)) ^ 2 := by
    unfold derivNumQ
    have hsq : √r ^ 2 = r := sq_sqrt hr.le
    field_simp [hr.ne', hsr.ne', hd.ne']
    rw [hsq]; ring
  rw [heq_f, heq_d]
  exact hq

private lemma continuousOn_batchG {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (batchG n) (Ioc (0 : ℝ) 1) :=
  fun _ hr => (hasDerivAt_batchG hn hr.1).continuousAt.continuousWithinAt

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (hcont : ContinuousOn f I)
    (hderiv : ∀ x ∈ interior I, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ interior I, 0 < f' x) : StrictMonoOn f I := by
  apply strictMonoOn_of_deriv_pos hconv hcont
  intro x hx; rw [(hderiv x hx).deriv]; exact hpos x hx

private lemma strictAntiOn_of_hasDerivAt_neg {f f' : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (hcont : ContinuousOn f I)
    (hderiv : ∀ x ∈ interior I, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ interior I, f' x < 0) : StrictAntiOn f I := by
  apply strictAntiOn_of_deriv_neg hconv hcont
  intro x hx; rw [(hderiv x hx).deriv]; exact hneg x hx

private lemma batchG_one_strictMonoOn : StrictMonoOn (batchG 1) (Ioc (0 : ℝ) 1) := by
  apply strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 1) (continuousOn_batchG le_rfl)
  · intro r hr; rw [interior_Ioc] at hr; exact hasDerivAt_batchG le_rfl hr.1
  · intro r hr; rw [interior_Ioc] at hr
    have hQ : 0 < derivNumQ 1 r := by unfold derivNumQ; push_cast; linarith [hr.2]
    have hr0 : 0 < r := hr.1
    have hsr : 0 < √r := sqrt_pos.2 hr0
    have hd : 0 < 2 * r ^ 2 * √r * (1 + ((1 : ℕ) - 1 : ℝ) * r) ^ 2 := by
      have : (1 : ℝ) + ((1 : ℕ) - 1 : ℝ) * r = 1 := by norm_num
      rw [this]; positivity
    exact div_pos hQ hd

private lemma batchG_at_left {n : ℕ} : batchG n (1 / ((n : ℝ) + 1)) = 0 := by
  unfold batchG
  have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnum : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) - 1 = 0 := by field_simp [hnp]; ring
  rw [hnum, zero_div]

private lemma batchG_at_one {n : ℕ} (hn : 1 ≤ n) : batchG n 1 = 1 := by
  unfold batchG
  have hnp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [mul_one, sqrt_one]; field_simp [hnp]; ring

private lemma exists_peak_derivNumQ {n : ℕ} (hn : 2 ≤ n) :
    ∃ rm ∈ Ioo (1 / ((n : ℝ) + 1)) 1,
      derivNumQ n rm = 0 ∧
      (∀ r ∈ Ioo (1 / ((n : ℝ) + 1)) rm, 0 < derivNumQ n r) ∧
      (∀ r ∈ Ioo rm 1, derivNumQ n r < 0) := by
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := 1 / ((n : ℝ) + 1)
  have ha_lt_1 : a < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hQa : 0 < derivNumQ n a := by
    have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
    have : derivNumQ n a = 4 * (n : ℝ) / ((n : ℝ) + 1) := by
      unfold derivNumQ; dsimp [a]; field_simp [hnp]; ring
    rw [this]; positivity
  have hQ1 : derivNumQ n 1 < 0 := by
    have : derivNumQ n 1 = (n : ℝ) * (4 - 3 * (n : ℝ)) := by unfold derivNumQ; ring
    rw [this]; nlinarith
  have hcont : ContinuousOn (derivNumQ n) (Icc a 1) := by unfold derivNumQ; fun_prop
  obtain ⟨rm, hrm_cc, hrm_eq⟩ :=
    intermediate_value_Icc' ha_lt_1.le hcont ⟨hQ1.le, hQa.le⟩
  have hrm_lo : a < rm :=
    hrm_cc.1.lt_of_ne (fun h => by rw [← h] at hrm_eq; linarith)
  have hrm_hi : rm < 1 :=
    hrm_cc.2.lt_of_ne (fun h => by rw [h] at hrm_eq; linarith)
  have hlin_neg : ∀ r : ℝ, a ≤ r →
      -3 * ((n : ℝ) ^ 2 - 1) * (r + rm) + (4 * (n : ℝ) - 6) < 0 := by
    intro r hr
    have hsum : 2 * a < r + rm := by linarith
    have hcoef_pos : 0 < 3 * ((n : ℝ) ^ 2 - 1) := by nlinarith
    have hbound : 3 * ((n : ℝ) ^ 2 - 1) * (2 * a) = 6 * ((n : ℝ) - 1) := by
      dsimp [a]; have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hnp]; ring
    nlinarith
  have hfac : ∀ r : ℝ, derivNumQ n r =
      (r - rm) * (-3 * ((n : ℝ) ^ 2 - 1) * (r + rm) + (4 * (n : ℝ) - 6)) := by
    intro r
    have : derivNumQ n r - derivNumQ n rm =
        (r - rm) * (-3 * ((n : ℝ) ^ 2 - 1) * (r + rm) + (4 * (n : ℝ) - 6)) := by
      unfold derivNumQ; ring
    linarith
  refine ⟨rm, ⟨hrm_lo, hrm_hi⟩, hrm_eq, ?_, ?_⟩
  · intro r hr; rw [hfac r]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hr.2) (hlin_neg r hr.1.le)
  · intro r hr; rw [hfac r]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hr.1) (hlin_neg r (by linarith [hr.1]))

/-- Sign structure, existence, and uniqueness of the batch-auction equilibrium root
`r_n*(q) ∈ (1 / (n + 1), 1)` for every `n ≥ 1` and `q ∈ (0, 1)`. -/
theorem batchG_sign_structure {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ rstar ∈ Ioo (1 / ((n : ℝ) + 1)) 1,
      batchG n rstar = q ∧
      (∀ r ∈ Ioo (0 : ℝ) rstar, batchG n r < q) ∧
      (∀ r ∈ Ioo rstar 1, q < batchG n r) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hcont : ContinuousOn (batchG 1) (Icc ((1 : ℝ) / 2) 1) :=
      (continuousOn_batchG le_rfl).mono (fun r hr => ⟨by linarith [hr.1], hr.2⟩)
    have h0 : batchG 1 ((1 : ℝ) / 2) = 0 := by
      have := batchG_at_left (n := 1); norm_num at this; exact this
    have h1 : batchG 1 1 = 1 := batchG_at_one le_rfl
    obtain ⟨rstar, hcc, heq⟩ := intermediate_value_Icc (by norm_num) hcont
      (by rw [h0, h1]; exact ⟨hq.1.le, hq.2.le⟩)
    have hlo : (1 : ℝ) / 2 < rstar :=
      hcc.1.lt_of_ne (fun h => by rw [← h, h0] at heq; linarith [hq.1])
    have hhi : rstar < 1 :=
      hcc.2.lt_of_ne (fun h => by rw [h, h1] at heq; linarith [hq.2])
    refine ⟨rstar, ⟨by norm_num; exact hlo, hhi⟩, heq, ?_, ?_⟩
    · intro r hr; rw [← heq]
      exact batchG_one_strictMonoOn ⟨hr.1, by linarith [hr.2]⟩ ⟨by linarith, hhi.le⟩ hr.2
    · intro r hr; rw [← heq]
      exact batchG_one_strictMonoOn ⟨by linarith, hhi.le⟩ ⟨by linarith [hr.1], hr.2.le⟩ hr.1
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨rm, hrm, _, hQpos, hQneg⟩ := exists_peak_derivNumQ hn2
    set a : ℝ := 1 / ((n : ℝ) + 1)
    have hcont_l : ContinuousOn (batchG n) (Icc a rm) :=
      (continuousOn_batchG hn).mono
        (fun r hr => ⟨lt_of_lt_of_le (by positivity : 0 < a) hr.1,
          by linarith [hr.2, hrm.2]⟩)
    have hcont_r : ContinuousOn (batchG n) (Icc rm 1) :=
      (continuousOn_batchG hn).mono
        (fun r hr => ⟨lt_of_lt_of_le (lt_trans (by positivity : 0 < a) hrm.1) hr.1, hr.2⟩)
    have hmono : StrictMonoOn (batchG n) (Icc a rm) := by
      apply strictMonoOn_of_hasDerivAt_pos (convex_Icc a rm) hcont_l
      · intro r hr; rw [interior_Icc] at hr
        exact hasDerivAt_batchG hn (lt_trans (by positivity) hr.1)
      · intro r hr; rw [interior_Icc] at hr
        have hr0 : 0 < r := lt_trans (by positivity) hr.1
        have hsr : 0 < √r := sqrt_pos.2 hr0
        have hlin : 0 < 1 + ((n : ℝ) - 1) * r := batchG_denom_pos hn hr0
        exact div_pos (hQpos r hr) (by positivity)
    have hanti : StrictAntiOn (batchG n) (Icc rm 1) := by
      apply strictAntiOn_of_hasDerivAt_neg (convex_Icc rm 1) hcont_r
      · intro r hr; rw [interior_Icc] at hr
        exact hasDerivAt_batchG hn (lt_trans (lt_trans (by positivity) hrm.1) hr.1)
      · intro r hr; rw [interior_Icc] at hr
        have hr0 : 0 < r := lt_trans (lt_trans (by positivity) hrm.1) hr.1
        have hsr : 0 < √r := sqrt_pos.2 hr0
        have hlin : 0 < 1 + ((n : ℝ) - 1) * r := batchG_denom_pos hn hr0
        exact div_neg_of_neg_of_pos (hQneg r hr) (by positivity)
    have hga : batchG n a = 0 := batchG_at_left
    have hg1 : batchG n 1 = 1 := batchG_at_one hn
    have hgrm_gt1 : 1 < batchG n rm := by
      rw [← hg1]; exact hanti ⟨le_rfl, hrm.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hrm.2
    obtain ⟨rstar, hcc, heq⟩ := intermediate_value_Icc hrm.1.le hcont_l
      (by rw [hga]; exact ⟨hq.1.le, by linarith [hq.2]⟩)
    have hlo : a < rstar :=
      hcc.1.lt_of_ne (fun h => by rw [← h, hga] at heq; linarith [hq.1])
    have hlt_rm : rstar < rm :=
      hcc.2.lt_of_ne (fun h => by rw [h] at heq; linarith [hq.2])
    refine ⟨rstar, ⟨hlo, by linarith [hrm.2]⟩, heq, ?_, ?_⟩
    · intro r hr
      by_cases hle : r ≤ a
      · have hnum : ((n : ℝ) + 1) * r - 1 ≤ 0 := by
          have : ((n : ℝ) + 1) * a = 1 := by
            dsimp [a]; have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hnp]
          nlinarith
        have hgn_le : batchG n r ≤ 0 := by
          unfold batchG
          have hr0 : 0 < r := hr.1
          have := batchG_denom_pos hn hr0
          exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
        linarith [hq.1]
      · rw [← heq]; exact hmono ⟨by linarith, by linarith [hr.2]⟩ hcc hr.2
    · intro r hr
      by_cases hle : r ≤ rm
      · rw [← heq]; exact hmono hcc ⟨by linarith [hr.1], hle⟩ hr.1
      · have : 1 < batchG n r := by
          rw [← hg1]; exact hanti ⟨by linarith, hr.2.le⟩ ⟨hrm.2.le, le_rfl⟩ hr.2
        linarith [hq.2]

theorem lawIII_root_existsUnique {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ IsBatchRoot n q r := by
  obtain ⟨rstar, hrs, heq, hlt, hgt⟩ := batchG_sign_structure hn hq
  have hrs0 : 0 < rstar := lt_trans (by positivity) hrs.1
  refine ⟨rstar, ⟨⟨hrs0, hrs.2⟩, (isBatchRoot_iff_batchG hn hrs0).2 heq⟩, ?_⟩
  rintro r ⟨hr, hroot⟩
  have hgr : batchG n r = q := (isBatchRoot_iff_batchG hn hr.1).1 hroot
  rcases lt_trichotomy r rstar with h | h | h
  · exfalso; linarith [hlt r ⟨hr.1, h⟩]
  · exact h
  · exfalso; linarith [hgt r ⟨h, hr.2⟩]

/-- Equilibrium variance ratio `r_n*(q)` for `n ≥ 1` and `q ∈ (0, 1)` (0 outside domain). -/
def lawIIIRoot (q : ℝ) (n : ℕ) : ℝ :=
  if h : 1 ≤ n ∧ q ∈ Ioo (0 : ℝ) 1 then
    Classical.choose (lawIII_root_existsUnique h.1 h.2)
  else 0

lemma lawIIIRoot_spec {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    lawIIIRoot q n ∈ Ioo (0 : ℝ) 1 ∧ IsBatchRoot n q (lawIIIRoot q n) := by
  have h : 1 ≤ n ∧ q ∈ Ioo (0 : ℝ) 1 := ⟨hn, hq⟩
  simp only [lawIIIRoot, h, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (lawIII_root_existsUnique hn hq)).1

/-- Equilibrium per-insider profit sequence `π_n(Δ)` at the equilibrium root `r_n*(q)`. -/
def lawIIIPi (σ Sigma0 Δ q : ℝ) (n : ℕ) : ℝ :=
  batchProfit σ Sigma0 Δ (lawIIIRoot q n) q n

private lemma batchG_strictMono_n {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    batchG n r < batchG (n + 1) r := by
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.2 hr.2
  have hsr : 0 < √r := sqrt_pos.2 hr0
  have hd1 : 0 < 1 + (n : ℝ) * r := by positivity
  have hd0 : 0 < 1 + ((n : ℝ) - 1) * r := batchG_denom_pos hn hr0
  have hsub : batchG (n + 1) r - batchG n r =
      2 * r * (1 - r) / (r * √r * (1 + (n : ℝ) * r) * (1 + ((n : ℝ) - 1) * r)) := by
    unfold batchG; push_cast
    have hd0' : 0 < 1 + (n : ℝ) * r - r := by linarith
    have h1 : r * √r * (1 + ((n : ℝ) + 1 - 1) * r) = r * √r * (1 + (n : ℝ) * r) := by ring
    have h2 : 1 + ((n : ℝ) - 1) * r = 1 + (n : ℝ) * r - r := by ring
    rw [h1, h2]
    field_simp [hr0.ne', hsr.ne', hd1.ne', hd0'.ne']; ring
  have : 0 < 2 * r * (1 - r) / (r * √r * (1 + (n : ℝ) * r) * (1 + ((n : ℝ) - 1) * r)) := by
    positivity
  linarith

private lemma lawIIIRoot_strictAnti {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    lawIIIRoot q (n + 1) < lawIIIRoot q n := by
  obtain ⟨hrn, hrootn⟩ := lawIIIRoot_spec hn hq
  obtain ⟨hrn1, hrootn1⟩ := lawIIIRoot_spec (n := n + 1) (by omega) hq
  have hgn := (isBatchRoot_iff_batchG hn hrn.1).1 hrootn
  have hgn1 := (isBatchRoot_iff_batchG (by omega) hrn1.1).1 hrootn1
  have hgt : q < batchG (n + 1) (lawIIIRoot q n) :=
    calc q = batchG n (lawIIIRoot q n) := hgn.symm
      _ < batchG (n + 1) (lawIIIRoot q n) := batchG_strictMono_n hn hrn
  obtain ⟨rs, hrs, hrs_eq, hlt_s, _⟩ := batchG_sign_structure (n := n + 1) (by omega) hq
  have hrs0 : 0 < rs := lt_trans (by positivity) hrs.1
  have heq_rs : lawIIIRoot q (n + 1) = rs :=
    (lawIII_root_existsUnique (n := n + 1) (by omega) hq).unique
      ⟨hrn1, hrootn1⟩
      ⟨⟨hrs0, hrs.2⟩, (isBatchRoot_iff_batchG (by omega) hrs0).2 hrs_eq⟩
  rw [heq_rs]
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq, hrs_eq] at hgt; linarith
  · linarith [hlt_s (lawIIIRoot q n) ⟨hrn.1, hlt⟩]

private lemma lawIIIRoot_le_one {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    lawIIIRoot q n ≤ lawIIIRoot q 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (lawIIIRoot_strictAnti hk hq).le.trans ih

private def batchThetaSq (r q : ℝ) : ℝ :=
  q ^ 2 * (r * (1 - r)) / (1 - q * √r) ^ 2

private lemma hasDerivAt_batchThetaSq {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => batchThetaSq x q)
      (q ^ 2 * (1 - 2 * r + q * r * √r) / (1 - q * √r) ^ 3) r := by
  have hr0 : 0 < r := hr.1
  have hsr : 0 < √r := sqrt_pos.2 hr0
  have hsr1 : √r < 1 := by calc √r < √1 := sqrt_lt_sqrt hr0.le hr.2
                              _ = 1 := sqrt_one
  have h1mqs : 0 < 1 - q * √r := by nlinarith [hq.1, hq.2, hsr.le]
  have hnum : HasDerivAt (fun x : ℝ => q ^ 2 * (x * (1 - x))) (q ^ 2 * (1 - 2 * r)) r := by
    have h1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 * (1 - r) + r * (-1)) r :=
      (hasDerivAt_id r).mul ((hasDerivAt_id r).const_sub (1 : ℝ))
    convert h1.const_mul (q ^ 2) using 1; ring
  have hbase : HasDerivAt (fun x : ℝ => 1 - q * √x) (-q * (1 / (2 * √r))) r := by
    have h := ((Real.hasDerivAt_sqrt hr0.ne').const_mul q).const_sub 1
    convert h using 1; ring
  have hden : HasDerivAt (fun x : ℝ => (1 - q * √x) ^ 2)
      (2 * (1 - q * √r) * (-q * (1 / (2 * √r)))) r := by
    have hp := hbase.mul hbase
    have heq_p : (fun x : ℝ => (1 - q * √x) ^ 2) =
        fun x : ℝ => (1 - q * √x) * (1 - q * √x) := by ext x; ring
    rw [heq_p]; convert hp using 1; ring
  have hqderiv := hnum.div hden (by positivity)
  have heq_f : (fun x : ℝ => batchThetaSq x q) =
      fun x : ℝ => q ^ 2 * (x * (1 - x)) / (1 - q * √x) ^ 2 := rfl
  have heq_d : q ^ 2 * (1 - 2 * r + q * r * √r) / (1 - q * √r) ^ 3 =
      (q ^ 2 * (1 - 2 * r) * (1 - q * √r) ^ 2 -
        q ^ 2 * (r * (1 - r)) * (2 * (1 - q * √r) * (-q * (1 / (2 * √r))))) /
      ((1 - q * √r) ^ 2) ^ 2 := by
    have hsq : √r ^ 2 = r := sq_sqrt hr0.le
    field_simp [hsr.ne', h1mqs.ne']; ring_nf; rw [hsq]; ring
  rw [heq_f, heq_d]
  exact hqderiv

private lemma batchTheta_pos {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < batchTheta r q := by
  unfold batchTheta
  have hsr1 : √r < 1 := by calc √r < √1 := sqrt_lt_sqrt hr.1.le hr.2
                              _ = 1 := sqrt_one
  have hden : 0 < 1 - q * √r := by nlinarith [hq.1, hq.2, sqrt_nonneg r]
  exact div_pos (mul_pos hq.1 (sqrt_pos.2 (mul_pos hr.1 (sub_pos.2 hr.2)))) hden

/-- Strict descent of Law III batch-auction per-insider profit:
`0 < π_{n+1}(Δ) < π_n(Δ)` for all `n ≥ 1`, `q ∈ (0, 1)`, and `σ, Σ₀, Δ > 0`. -/
theorem lawIII_pi_strict_anti {n : ℕ} (hn : 1 ≤ n) {σ Sigma0 Δ q : ℝ}
    (hσ : 0 < σ) (hSig : 0 < Sigma0) (hΔ : 0 < Δ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < lawIIIPi σ Sigma0 Δ q (n + 1) ∧
    lawIIIPi σ Sigma0 Δ q (n + 1) < lawIIIPi σ Sigma0 Δ q n := by
  set r₁ := lawIIIRoot q 1
  set rn := lawIIIRoot q n
  set rn1 := lawIIIRoot q (n + 1)
  obtain ⟨hr1, hroot1⟩ := lawIIIRoot_spec le_rfl hq
  obtain ⟨hrn, _⟩ := lawIIIRoot_spec hn hq
  obtain ⟨hrn1, _⟩ := lawIIIRoot_spec (n := n + 1) (by omega) hq
  have hg1 : batchG 1 r₁ = q := (isBatchRoot_iff_batchG le_rfl hr1.1).1 hroot1
  have hrlt : rn1 < rn := lawIIIRoot_strictAnti hn hq
  have hrn_le : rn ≤ r₁ := lawIIIRoot_le_one hn hq
  have hcont : ContinuousOn (fun r => batchThetaSq r q) (Ioc (0 : ℝ) r₁) :=
    fun r hr => (hasDerivAt_batchThetaSq ⟨hr.1, lt_of_le_of_lt hr.2 hr1.2⟩ hq).continuousAt.continuousWithinAt
  have hsq_mono : StrictMonoOn (fun r => batchThetaSq r q) (Ioc (0 : ℝ) r₁) := by
    apply strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 r₁) hcont
    · intro r hr; rw [interior_Ioc] at hr
      exact hasDerivAt_batchThetaSq ⟨hr.1, lt_trans hr.2 hr1.2⟩ hq
    · intro r hr; rw [interior_Ioc] at hr
      have hr_ioo : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, lt_trans hr.2 hr1.2⟩
      have hr0 : 0 < r := hr.1
      have hsr : 0 < √r := sqrt_pos.2 hr0
      have hsr1 : √r < 1 := by calc √r < √1 := sqrt_lt_sqrt hr0.le hr_ioo.2
                                  _ = 1 := sqrt_one
      have h1mqs : 0 < 1 - q * √r := by nlinarith [hq.1, hq.2, hsr.le]
      have hg1_lt : batchG 1 r < q := by
        rw [← hg1]
        exact batchG_one_strictMonoOn ⟨hr0, hr_ioo.2.le⟩ ⟨hr1.1, hr1.2.le⟩ hr.2
      have hnum_id : 1 - 2 * r + q * r * √r = r * √r * (q - batchG 1 r) := by
        unfold batchG; push_cast
        have h1 : (1 : ℝ) + (1 - 1) * r = 1 := by ring
        rw [h1, mul_one]
        have hne : r * √r ≠ 0 := (mul_pos hr0 hsr).ne'
        field_simp [hne]; ring
      have hh_pos : 0 < 1 - 2 * r + q * r * √r := by
        rw [hnum_id]; exact mul_pos (mul_pos hr.1 hsr) (sub_pos.2 hg1_lt)
      exact div_pos (mul_pos (sq_pos_of_pos hq.1) hh_pos) (pow_pos h1mqs 3)
  have hsq_lt : batchThetaSq rn1 q < batchThetaSq rn q :=
    hsq_mono ⟨hrn1.1, hrlt.le.trans hrn_le⟩ ⟨hrn.1, hrn_le⟩ hrlt
  have hTh_eq : ∀ r ∈ Ioo (0 : ℝ) 1, (batchTheta r q) ^ 2 = batchThetaSq r q := by
    intro r hr; unfold batchTheta batchThetaSq
    rw [div_pow, mul_pow, sq_sqrt (mul_nonneg hr.1.le (sub_nonneg.2 hr.2.le))]
  rw [← hTh_eq rn1 hrn1, ← hTh_eq rn hrn] at hsq_lt
  have hTh_n1_pos : 0 < batchTheta rn1 q := batchTheta_pos hrn1 hq
  have hTh_n_pos : 0 < batchTheta rn q := batchTheta_pos hrn hq
  have hTh_lt : batchTheta rn1 q < batchTheta rn q := by nlinarith
  have hscale : 0 < σ * √(Sigma0 * Δ) := mul_pos hσ (sqrt_pos.2 (mul_pos hSig hΔ))
  have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1p : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_lt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  unfold lawIIIPi batchProfit
  refine ⟨div_pos (mul_pos hscale hTh_n1_pos) hn1p, ?_⟩
  calc σ * √(Sigma0 * Δ) * batchTheta rn1 q / ((n + 1 : ℕ) : ℝ)
      < σ * √(Sigma0 * Δ) * batchTheta rn q / ((n + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hTh_lt hscale) hn1p
    _ < σ * √(Sigma0 * Δ) * batchTheta rn q / (n : ℝ) :=
        div_lt_div_of_pos_left (mul_pos hscale hTh_n_pos) hnp hn_lt

/-- Number of active entrants in a pure-strategy entry profile `enter : Fin N → Bool`. -/
def activeEntrants {N : ℕ} (enter : Fin N → Bool) : ℕ :=
  (univ.filter (fun i => enter i = true)).card

/-- Net entry-stage payoff of player `i : Fin N`: `π_n - k` if entering, `0` otherwise. -/
def entryPayoff (pi : ℕ → ℝ) (k : ℝ) {N : ℕ} (enter : Fin N → Bool) (i : Fin N) : ℝ :=
  if enter i then pi (activeEntrants enter) - k else 0

/-- `N`-player simultaneous pure-strategy entry Nash equilibrium (Theorem T(E)). -/
def IsPureEntryNash (pi : ℕ → ℝ) (k : ℝ) {N : ℕ} (enter : Fin N → Bool) : Prop :=
  ∀ (i : Fin N) (b : Bool),
    entryPayoff pi k (Function.update enter i b) i ≤ entryPayoff pi k enter i

/-- Canonical entry profile in which the first `n` players enter. -/
def canonicalEnter (N n : ℕ) : Fin N → Bool :=
  fun i => decide (i.val < n)

lemma activeEntrants_canonical {N n : ℕ} (hn : n ≤ N) :
    activeEntrants (canonicalEnter N n) = n := by
  unfold activeEntrants canonicalEnter
  have heq : Finset.univ.filter (fun i : Fin N => decide (i.val < n) = true) =
      Finset.univ.map ⟨Fin.castLE hn, Fin.castLE_injective hn⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma activeEntrants_update_true {N : ℕ} (enter : Fin N → Bool) {i : Fin N}
    (hi : enter i = false) :
    activeEntrants (Function.update enter i true) = activeEntrants enter + 1 := by
  unfold activeEntrants
  have hmem : i ∉ Finset.univ.filter (fun j => enter j = true) := by
    simp [hi]
  have heq : Finset.univ.filter (fun j => Function.update enter i true j = true) =
      insert i (Finset.univ.filter (fun j => enter j = true)) := by
    ext j
    by_cases hji : j = i <;> simp [hji, hi]
  rw [heq, Finset.card_insert_of_notMem hmem]

/-- **Exact Nash equilibrium characterization of entry count `n` (`entry_nash_count_iff`):**
For a pool of `N ≥ 1` potential entrants, research cost `k`, and profit schedule `pi`:
- `1 ≤ n < N`: an `N`-player pure-strategy entry Nash equilibrium has count `n`
  **iff** `pi (n + 1) ≤ k ∧ k ≤ pi n`.
- `n = N`: an `N`-player pure-strategy entry Nash equilibrium has count `N`
  **iff** `k ≤ pi N`.
- `n = 0`: an `N`-player pure-strategy entry Nash equilibrium has count `0`
  **iff** `pi 1 ≤ k`. -/
theorem entry_nash_count_iff (pi : ℕ → ℝ) (k : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∀ n : ℕ, 1 ≤ n → n < N →
      ((∃ enter : Fin N → Bool, activeEntrants enter = n ∧ IsPureEntryNash pi k enter) ↔
        (pi (n + 1) ≤ k ∧ k ≤ pi n))) ∧
    ((∃ enter : Fin N → Bool, activeEntrants enter = N ∧ IsPureEntryNash pi k enter) ↔
      k ≤ pi N) ∧
    ((∃ enter : Fin N → Bool, activeEntrants enter = 0 ∧ IsPureEntryNash pi k enter) ↔
      pi 1 ≤ k) := by
  have hnec_in : ∀ (enter : Fin N → Bool), 1 ≤ activeEntrants enter →
      IsPureEntryNash pi k enter → k ≤ pi (activeEntrants enter) := by
    intro enter h1 hnash
    have hpos : 0 < (univ.filter (fun i => enter i = true)).card := by
      unfold activeEntrants at h1; omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    rw [mem_filter] at hi
    have hdev := hnash i false
    unfold entryPayoff at hdev
    simp only [hi.2, ↓reduceIte, Function.update_self, Bool.false_eq_true] at hdev
    linarith
  have hnec_out : ∀ (enter : Fin N → Bool), activeEntrants enter < N →
      IsPureEntryNash pi k enter → pi (activeEntrants enter + 1) ≤ k := by
    intro enter hlt hnash
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (p := fun i => enter i = true)
    rw [card_univ, Fintype.card_fin] at hsum
    unfold activeEntrants at hlt
    have hpos : 0 < (univ.filter (fun i : Fin N => ¬(enter i = true))).card := by omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    rw [mem_filter] at hi
    have hfalse : enter i = false := Bool.eq_false_iff.2 hi.2
    have hdev := hnash i true
    have hupd := activeEntrants_update_true enter hfalse
    unfold entryPayoff at hdev
    simp only [Function.update_self, ↓reduceIte, hfalse, Bool.false_eq_true, hupd] at hdev
    linarith
  have hsuff : ∀ (n : ℕ) (hn : n ≤ N),
      (1 ≤ n → k ≤ pi n) → (n < N → pi (n + 1) ≤ k) →
      activeEntrants (canonicalEnter N n) = n ∧
        IsPureEntryNash pi k (canonicalEnter N n) := by
    intro n hn hin hout
    have hact := activeEntrants_canonical hn
    refine ⟨hact, fun i b => ?_⟩
    by_cases hi : canonicalEnter N n i = true
    · have hn1 : 1 ≤ n := by
        unfold canonicalEnter at hi; simp only [decide_eq_true_eq] at hi; omega
      cases b
      · unfold entryPayoff
        simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, hi, hact]
        linarith [hin hn1]
      · have : Function.update (canonicalEnter N n) i true = canonicalEnter N n :=
          Function.update_eq_self_iff.2 hi.symm
        rw [this]
    · have hfalse : canonicalEnter N n i = false := Bool.eq_false_iff.2 hi
      have hlt : n < N := by
        unfold canonicalEnter at hfalse; simp only [decide_eq_false_iff_not] at hfalse
        exact lt_of_le_of_lt (not_lt.mp hfalse) i.isLt
      cases b
      · have : Function.update (canonicalEnter N n) i false = canonicalEnter N n :=
          Function.update_eq_self_iff.2 hfalse.symm
        rw [this]
      · have hupd := activeEntrants_update_true (canonicalEnter N n) hfalse
        unfold entryPayoff
        simp only [Function.update_self, ↓reduceIte, hfalse, Bool.false_eq_true, hupd, hact]
        linarith [hout hlt]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hlt
    constructor
    · rintro ⟨enter, hact, hnash⟩
      refine ⟨?_, ?_⟩
      · rw [← hact]; exact hnec_out enter (by rw [hact]; exact hlt) hnash
      · rw [← hact]; exact hnec_in enter (by rw [hact]; exact hn1) hnash
    · rintro ⟨hlo, hhi⟩
      exact ⟨canonicalEnter N n, hsuff n hlt.le (fun _ => hhi) (fun _ => hlo)⟩
  · constructor
    · rintro ⟨enter, hact, hnash⟩
      rw [← hact]; exact hnec_in enter (by rw [hact]; exact hN) hnash
    · intro hhi
      exact ⟨canonicalEnter N N, hsuff N le_rfl (fun _ => hhi) (fun h => absurd h (lt_irrefl N))⟩
  · constructor
    · rintro ⟨enter, hact, hnash⟩
      have := hnec_out enter (by rw [hact]; omega) hnash
      rwa [hact, zero_add] at this
    · intro hlo
      exact ⟨canonicalEnter N 0,
        hsuff 0 (Nat.zero_le N) (fun h => by omega) (fun _ => by simpa using hlo)⟩

/-- Identified set of positive research costs `k > 0` compatible with observed active count `n`
under `N`-player pure-strategy entry Nash equilibrium in the one-lot Law III economy. -/
def identifiedCostSet (σ Sigma0 Δ q : ℝ) (N n : ℕ) : Set ℝ :=
  {k : ℝ | 0 < k ∧ ∃ enter : Fin N → Bool,
    activeEntrants enter = n ∧ IsPureEntryNash (lawIIIPi σ Sigma0 Δ q) k enter}

/-- **Headline result (`k_identified_set_sharp`, Corollary 1.3):**
In the one-lot batch-auction economy with `σ, Σ₀, Δ > 0`, `q ∈ (0, 1)`, and pool size `N ≥ 1`:
1. **Interior count (`1 ≤ n < N`)**: the sharp identified set of `k` equals
   `[π_{n+1}(Δ), π_n(Δ)]` (`Set.Icc`), which has **strictly positive width**
   (`0 < π_{n+1}(Δ) < π_n(Δ)`), so distinct costs `k₁ ≠ k₂` inside the bracket support the
   exact same equilibrium count `n` and identical price/announcement/order-flow observables.
2. **Full-pool boundary (`n = N`)**: the sharp identified set of `k` equals `(0, π_N(Δ)]`.
3. **Zero-entry boundary (`n = 0`)**: the sharp identified set of `k` equals `[π₁(Δ), ∞)`. -/
theorem k_identified_set_sharp {σ Sigma0 Δ q : ℝ} {N : ℕ}
    (hσ : 0 < σ) (hSig : 0 < Sigma0) (hΔ : 0 < Δ) (hq : q ∈ Ioo (0 : ℝ) 1) (hN : 1 ≤ N) :
    (∀ n : ℕ, 1 ≤ n → n < N →
      identifiedCostSet σ Sigma0 Δ q N n =
        Icc (lawIIIPi σ Sigma0 Δ q (n + 1)) (lawIIIPi σ Sigma0 Δ q n) ∧
      0 < lawIIIPi σ Sigma0 Δ q (n + 1) ∧
      lawIIIPi σ Sigma0 Δ q (n + 1) < lawIIIPi σ Sigma0 Δ q n) ∧
    identifiedCostSet σ Sigma0 Δ q N N = Ioc 0 (lawIIIPi σ Sigma0 Δ q N) ∧
    identifiedCostSet σ Sigma0 Δ q N 0 = Ici (lawIIIPi σ Sigma0 Δ q 1) := by
  set pi := lawIIIPi σ Sigma0 Δ q
  have hpi1_pos : 0 < pi 1 := by
    obtain ⟨h2pos, hlt⟩ := lawIII_pi_strict_anti (n := 1) le_rfl hσ hSig hΔ hq
    exact lt_trans h2pos hlt
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hlt
    obtain ⟨hpos_n1, hanti_n⟩ := lawIII_pi_strict_anti hn1 hσ hSig hΔ hq
    refine ⟨?_, hpos_n1, hanti_n⟩
    ext k
    change (0 < k ∧ ∃ enter : Fin N → Bool,
      activeEntrants enter = n ∧ IsPureEntryNash pi k enter) ↔
      (pi (n + 1) ≤ k ∧ k ≤ pi n)
    rw [(entry_nash_count_iff pi k hN).1 n hn1 hlt]
    constructor
    · rintro ⟨_, hlo, hhi⟩; exact ⟨hlo, hhi⟩
    · rintro ⟨hlo, hhi⟩; exact ⟨lt_of_lt_of_le hpos_n1 hlo, hlo, hhi⟩
  · ext k
    change (0 < k ∧ ∃ enter : Fin N → Bool,
      activeEntrants enter = N ∧ IsPureEntryNash pi k enter) ↔
      (0 < k ∧ k ≤ pi N)
    rw [(entry_nash_count_iff pi k hN).2.1]
  · ext k
    change (0 < k ∧ ∃ enter : Fin N → Bool,
      activeEntrants enter = 0 ∧ IsPureEntryNash pi k enter) ↔
      pi 1 ≤ k
    rw [(entry_nash_count_iff pi k hN).2.2]
    constructor
    · exact And.right
    · intro hlo; exact ⟨lt_of_lt_of_le hpi1_pos hlo, hlo⟩

/-- **Corollary 1.4 (Dimensionless Law III map coordinate `z = k / G_max`):**
With `G_max = σ √(Σ₀ / (2 ν))`, the normalized threshold `π_n(Δ) / G_max` equals
`√(2 ν Δ) · Θ(r, q) / n`, which depends on `(n, ν Δ, q, r)` alone (independent of `σ, Σ₀`)
and brackets `z = k / G_max` from price changes and announcement dates alone. -/
theorem dimensionless_z_bracket {σ Sigma0 ν Δ r q k : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hSig : 0 < Sigma0) (hν : 0 < ν) (hΔ : 0 < Δ) :
    let Gmax := σ * √(Sigma0 / (2 * ν))
    batchProfit σ Sigma0 Δ r q n / Gmax = √(2 * ν * Δ) * batchTheta r q / (n : ℝ) ∧
    (∀ rNext : ℝ,
      batchProfit σ Sigma0 Δ rNext q (n + 1) ≤ k ∧ k ≤ batchProfit σ Sigma0 Δ r q n →
      √(2 * ν * Δ) * batchTheta rNext q / ((n + 1 : ℕ) : ℝ) ≤ k / Gmax ∧
      k / Gmax ≤ √(2 * ν * Δ) * batchTheta r q / (n : ℝ)) := by
  dsimp only
  set Gmax := σ * √(Sigma0 / (2 * ν))
  have hGmax : 0 < Gmax := mul_pos hσ (sqrt_pos.2 (by positivity))
  have hratio : ∀ (r' : ℝ) (m : ℕ),
      batchProfit σ Sigma0 Δ r' q m / Gmax = √(2 * ν * Δ) * batchTheta r' q / (m : ℝ) := by
    intro r' m
    unfold batchProfit
    dsimp [Gmax]
    rw [sqrt_mul hSig.le, sqrt_div hSig.le]
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hS0 : √Sigma0 ≠ 0 := (sqrt_pos.2 hSig).ne'
    have h2ν0 : √(2 * ν) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    have hmul_sqrt : √(2 * ν) * √Δ = √(2 * ν * Δ) :=
      (sqrt_mul (by positivity : 0 ≤ 2 * ν) Δ).symm
    calc σ * (√Sigma0 * √Δ) * batchTheta r' q / (m : ℝ) / (σ * (√Sigma0 / √(2 * ν)))
        = (√(2 * ν) * √Δ) * batchTheta r' q / (m : ℝ) := by field_simp
      _ = √(2 * ν * Δ) * batchTheta r' q / (m : ℝ) := by rw [hmul_sqrt]
  refine ⟨hratio r n, fun rNext ⟨hlo, hhi⟩ => ?_⟩
  rw [← hratio rNext (n + 1), ← hratio r n]
  exact ⟨div_le_div_of_nonneg_right hlo hGmax.le, div_le_div_of_nonneg_right hhi hGmax.le⟩

/-- **Proposition 1.5 (Binomial moment inversion under symmetric mixing):**
When `m ≥ 2` potential entrants mix independently with probability `p ∈ (0, 1)`, the count
moments `μ_n = m p` and `σ_n² = m p (1 - p)` uniquely recover `p = 1 - σ_n² / μ_n`
and `m = μ_n / p`. -/
theorem mixed_entry_moment_inversion {m : ℕ} {p μ varN : ℝ}
    (hm : 2 ≤ m) (hp0 : 0 < p) (_hp1 : p < 1)
    (hμ : μ = (m : ℝ) * p) (hvar : varN = (m : ℝ) * p * (1 - p)) :
    0 < μ ∧ 1 - varN / μ = p ∧ μ / (1 - varN / μ) = (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hμ0 : 0 < μ := by rw [hμ]; exact mul_pos hm0 hp0
  have hp_inv : 1 - varN / μ = p := by
    rw [hvar, hμ]
    have := hm0.ne'; have := hp0.ne'
    field_simp; ring
  refine ⟨hμ0, hp_inv, ?_⟩
  rw [hp_inv, hμ]
  have := hp0.ne'
  field_simp

end IdentificationCore

end
