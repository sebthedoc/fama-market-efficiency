import Mathlib

/-!
# Bonacorsi (2026): Optimal Exponential-Deadline Certification Frontier

This file formalizes the optimal **exponential-deadline** certification frontier
for Nicolò Bonacorsi, *"Certified Alpha Capacity: Statistical Arbitrage When
Learning Takes Time"* (`arXiv:2610.01115v2`, 4 Oct 2026, **Appendix D (*Random
economic lifetime*)**, PDF p. 30).

**Scope & assumptions (PART for exponential deadline):**
- The deadline `H ~ Exp(ϱ)` (`ϱ > 0`) is independent of the canonical Brownian
  log-likelihood-ratio process `Z` and has the same exponential law under `P₀`
  and `P₁`; given the past, the hazard of `H` is `ϱ` (not known in advance).
- General non-exponential deadline laws `H = A_T` are outside scope.
- Unlike the earlier revision, **no optimality bound (`hsuper`) is assumed**.
  The upper bound `P₁(δ = 1) ≤ α ^ (a₁ / a₀)` and its attainment by the
  constant-threshold rule `τ_h = inf{s ≥ 0 : Z_s ≥ h}` (`δ_h = 1_{τ_h < H}`)
  are proved directly from the defining properties of the Brownian LLR process
  `Z` (independent Gaussian-increment Laplace transform and continuous paths),
  the independent exponential deadline `H` (via Tonelli/product measure), and
  the Radon–Nikodym likelihood-ratio change of measure at the stopping time `S`.

Structure of this file (all theorems proved with zero `sorry` and standard axioms only):

1. **Global exponential dominance & algebra (`Part 1`):**
   - `a0_sub_a1`, `a0_mul_a1`, `char_eq_P0`, `char_eq_P1`.
   - `global_exp_dominance`: for EVERY `z ∈ ℝ`, `max (exp z - λ) 0 ≤ C * exp (a₀ * z)`
     (proved directly from `φ(h) = 0` and `φ'(z) = exp z * (exp (a₁ * (z - h)) - 1)`).
   - `size_eq_alpha`, `power_eq_rpow`, `frontier_const_eq`, `critical_hazard_iff`.

2. **Exponential martingale & actual Optional Stopping Inequality (`Part 2`):**
   - `expMart_isPosMartingale`: from independent Brownian LLR increment Laplace
     transforms, `M_s = exp (a * Z_s - ϱ * s)` is a positive martingale.
   - `optional_stopping_finite`: exact optional stopping equality for any
     discrete stopping time on a finite grid `t : Fin (N + 1) → ℝ≥0`.
   - `optional_stopping_ineq`: for ANY continuous-time stopping time
     `S : Ω → ℝ≥0∞`, proved from `optional_stopping_finite` by dyadic
     approximation from above, path continuity, Fatou's lemma, and monotone
     convergence as the horizon `K → ∞`.

3. **Exponential-deadline frontier theorem: upper bound AND attainment (`Part 3`):**
   - `deadline_reduction`: Tonelli/Fubini on `Ω × ℝ≥0` with `P.prod μH`.
   - `frontier_upper_bound`: for EVERY admissible rule `(S, δ)` with
     `size(S, δ) ≤ ENNReal.ofReal α`, `power(S, δ) ≤ ENNReal.ofReal (α ^ (a₁ / a₀))`
     (no `hsuper` hypothesis!).
   - `threshold_laplace_eq`: Dominated Convergence on `stopMin τ n` proves
     `∫⁻ ω in {τ < ∞}, exp (-ϱ * τ ω) ∂P = exp (-a * h)`.

4. **Discrete-time Bellman upper bound (`Part 4`, separate auxiliary model):**
   - A binary likelihood-ratio walk with geometric deadline `H ~ Geom(1 - s)`
     (not in Bonacorsi 2026). Proves an upper bound `discLagrangian ≤ V k` for
     any `V` satisfying the three Bellman inequalities.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

namespace BonacorsiRandomDeadline

/-! ## Part 1: Exponents, Global Exponential Dominance, and Critical Hazard -/

/-- The positive discriminant `s_ϱ = √(1/4 + 2ϱ)` from Appendix D. -/
noncomputable def sRho (ϱ : ℝ) : ℝ := √(1 / 4 + 2 * ϱ)

/-- The `P₀` first-passage exponent `a₀ = s_ϱ + 1/2`. -/
noncomputable def a0 (ϱ : ℝ) : ℝ := sRho ϱ + 1 / 2

/-- The `P₁` first-passage exponent `a₁ = s_ϱ - 1/2`. -/
noncomputable def a1 (ϱ : ℝ) : ℝ := sRho ϱ - 1 / 2

/-- The constant-threshold level `h = -log α / a₀`. -/
noncomputable def thresh (α ϱ : ℝ) : ℝ := -Real.log α / a0 ϱ

/-- The exact Lagrange multiplier `λ = (a₁ / a₀) * exp h`. -/
noncomputable def lagrangeMult (α ϱ : ℝ) : ℝ := (a1 ϱ / a0 ϱ) * Real.exp (thresh α ϱ)

/-- The continuation coefficient `C = exp (-a₁ * h) / a₀`. -/
noncomputable def coeffC (α ϱ : ℝ) : ℝ := Real.exp (-a1 ϱ * thresh α ϱ) / a0 ϱ

lemma sRho_sq {ϱ : ℝ} (hϱ : 0 < ϱ) : (sRho ϱ) ^ 2 = 1 / 4 + 2 * ϱ := by
  unfold sRho; exact Real.sq_sqrt (by linarith)

lemma sRho_gt_half {ϱ : ℝ} (hϱ : 0 < ϱ) : 1 / 2 < sRho ϱ := by
  unfold sRho
  have h1 : (1 / 2 : ℝ) ^ 2 < 1 / 4 + 2 * ϱ := by linarith
  have h2 : (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
  rw [h2]; exact Real.sqrt_lt_sqrt (by norm_num) h1

lemma a0_sub_a1 (ϱ : ℝ) : a0 ϱ - a1 ϱ = 1 := by unfold a0 a1; ring

lemma a0_mul_a1 {ϱ : ℝ} (hϱ : 0 < ϱ) : a0 ϱ * a1 ϱ = 2 * ϱ := by
  unfold a0 a1; nlinarith [sRho_sq hϱ]

lemma a1_pos {ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < a1 ϱ := by
  unfold a1; linarith [sRho_gt_half hϱ]

lemma a0_gt_one {ϱ : ℝ} (hϱ : 0 < ϱ) : 1 < a0 ϱ := by
  linarith [a0_sub_a1 ϱ, a1_pos hϱ]

lemma a0_pos {ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < a0 ϱ := by linarith [a0_gt_one hϱ]

lemma char_eq_P0 {ϱ : ℝ} (hϱ : 0 < ϱ) : (a0 ϱ) ^ 2 / 2 - a0 ϱ / 2 = ϱ := by
  nlinarith [a0_sub_a1 ϱ, a0_mul_a1 hϱ]

lemma char_eq_P1 {ϱ : ℝ} (hϱ : 0 < ϱ) : (a1 ϱ) ^ 2 / 2 + a1 ϱ / 2 = ϱ := by
  nlinarith [a0_sub_a1 ϱ, a0_mul_a1 hϱ]

lemma lagrangeMult_pos {α ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < lagrangeMult α ϱ :=
  mul_pos (div_pos (a1_pos hϱ) (a0_pos hϱ)) (Real.exp_pos _)

lemma coeffC_pos {α ϱ : ℝ} (hϱ : 0 < ϱ) : 0 < coeffC α ϱ :=
  div_pos (Real.exp_pos _) (a0_pos hϱ)

lemma coeffC_mul_exp_h {α ϱ : ℝ} :
    coeffC α ϱ * Real.exp (a0 ϱ * thresh α ϱ) = Real.exp (thresh α ϱ) / a0 ϱ := by
  unfold coeffC
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  rw [show a0 ϱ = a1 ϱ + 1 by linarith [a0_sub_a1 ϱ]]
  ring

/-- Value-matching at `z = h`: `C * exp (a₀ * h) = exp h - λ`. -/
theorem value_matching {α ϱ : ℝ} (hϱ : 0 < ϱ) :
    coeffC α ϱ * Real.exp (a0 ϱ * thresh α ϱ) = Real.exp (thresh α ϱ) - lagrangeMult α ϱ := by
  rw [coeffC_mul_exp_h]; unfold lagrangeMult
  have ha0 : a0 ϱ ≠ 0 := ne_of_gt (a0_pos hϱ)
  field_simp [ha0]; linarith [a0_sub_a1 ϱ]

/-- **Global exponential dominance (for EVERY `z ∈ ℝ`):**
Using `φ(z) = C exp(a₀ z) - (exp z - λ)`, we have `φ(h) = 0` and
`φ'(z) = exp z * (exp (a₁ (z - h)) - 1)`, which is `≤ 0` for `z ≤ h` and
`≥ 0` for `z ≥ h`. Hence `max (exp z - λ) 0 ≤ C * exp (a₀ * z)` for all `z ∈ ℝ`. -/
theorem global_exp_dominance {α ϱ : ℝ} (hϱ : 0 < ϱ) (z : ℝ) :
    max (Real.exp z - lagrangeMult α ϱ) 0 ≤ coeffC α ϱ * Real.exp (a0 ϱ * z) := by
  refine max_le ?_ (le_of_lt (mul_pos (coeffC_pos hϱ) (Real.exp_pos _)))
  let φ : ℝ → ℝ := fun x => coeffC α ϱ * Real.exp (a0 ϱ * x) - (Real.exp x - lagrangeMult α ϱ)
  let φ' : ℝ → ℝ := fun x => Real.exp x * (Real.exp (a1 ϱ * (x - thresh α ϱ)) - 1)
  have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => a0 ϱ * t) (a0 ϱ) x := by
      simpa using (hasDerivAt_id x).const_mul (a0 ϱ)
    have h2 : HasDerivAt (fun t => coeffC α ϱ * Real.exp (a0 ϱ * t))
        (a0 ϱ * coeffC α ϱ * Real.exp (a0 ϱ * x)) x := by
      have := (Real.hasDerivAt_exp (a0 ϱ * x)).comp x h1
      simpa [mul_assoc, mul_comm, mul_left_comm] using this.const_mul (coeffC α ϱ)
    have h3 : HasDerivAt (fun t => Real.exp t - lagrangeMult α ϱ) (Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).sub_const (lagrangeMult α ϱ)
    have hval : a0 ϱ * coeffC α ϱ * Real.exp (a0 ϱ * x) - Real.exp x = φ' x := by
      dsimp [φ']
      have hC : a0 ϱ * coeffC α ϱ = Real.exp (-a1 ϱ * thresh α ϱ) := by
        unfold coeffC; exact mul_div_cancel₀ _ (ne_of_gt (a0_pos hϱ))
      rw [hC, ← Real.exp_add]
      have hexp : Real.exp (-a1 ϱ * thresh α ϱ + a0 ϱ * x) =
          Real.exp x * Real.exp (a1 ϱ * (x - thresh α ϱ)) := by
        rw [← Real.exp_add]; congr 1
        rw [show a0 ϱ = a1 ϱ + 1 by linarith [a0_sub_a1 ϱ]]; ring
      rw [hexp]; ring
    exact hval ▸ h2.sub h3
  have hzero : φ (thresh α ϱ) = 0 := by
    dsimp [φ]; linarith [value_matching (α := α) hϱ]
  have hnonneg : 0 ≤ φ z := by
    rcases lt_trichotomy z (thresh α ϱ) with hlt | heq | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
        (fun x _ => (hφ_deriv x).differentiableAt.continuousAt.continuousWithinAt)
        (fun x _ => hφ_deriv x)
      have hdc : φ' c ≤ 0 := by
        dsimp [φ']
        have h1 : Real.exp (a1 ϱ * (c - thresh α ϱ)) ≤ 1 := by
          rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (a1_pos hϱ)) (by linarith [hc.2])
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
      have hdiff := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hdc)
      linarith
    · subst heq; linarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
        (fun x _ => (hφ_deriv x).differentiableAt.continuousAt.continuousWithinAt)
        (fun x _ => hφ_deriv x)
      have hdc : 0 ≤ φ' c := by
        dsimp [φ']
        have h1 : 1 ≤ Real.exp (a1 ϱ * (c - thresh α ϱ)) := by
          rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
          exact mul_nonneg (le_of_lt (a1_pos hϱ)) (by linarith [hc.1])
        exact mul_nonneg (Real.exp_nonneg _) (by linarith)
      have hdiff := (le_div_iff₀ (sub_pos.mpr hgt)).mp (hslope ▸ hdc)
      linarith
  dsimp [φ] at hnonneg; linarith

/-- Constant-threshold size identity: `exp (-a₀ * h) = α`. -/
theorem size_eq_alpha {α ϱ : ℝ} (hα : 0 < α) (hϱ : 0 < ϱ) :
    Real.exp (-a0 ϱ * thresh α ϱ) = α := by
  unfold thresh
  have ha0 : a0 ϱ ≠ 0 := ne_of_gt (a0_pos hϱ)
  rw [show -a0 ϱ * (-Real.log α / a0 ϱ) = Real.log α by field_simp [ha0], Real.exp_log hα]

/-- Constant-threshold power identity: `exp (-a₁ * h) = α ^ (a₁ / a₀)`. -/
theorem power_eq_rpow {α ϱ : ℝ} (hα : 0 < α) :
    Real.exp (-a1 ϱ * thresh α ϱ) = α ^ (a1 ϱ / a0 ϱ) := by
  unfold thresh; rw [Real.rpow_def_of_pos hα]; congr 1; ring

/-- Key constant identity: `C + λ * α = α ^ (a₁ / a₀)`. -/
theorem frontier_const_eq {α ϱ : ℝ} (hα : 0 < α) (hϱ : 0 < ϱ) :
    coeffC α ϱ + lagrangeMult α ϱ * α = α ^ (a1 ϱ / a0 ϱ) := by
  rw [← power_eq_rpow hα]
  have hsize : α = Real.exp (-a0 ϱ * thresh α ϱ) := (size_eq_alpha hα hϱ).symm
  have ha0 : a0 ϱ ≠ 0 := ne_of_gt (a0_pos hϱ)
  calc coeffC α ϱ + lagrangeMult α ϱ * α
      = coeffC α ϱ + lagrangeMult α ϱ * Real.exp (-a0 ϱ * thresh α ϱ) := by rw [← hsize]
    _ = Real.exp (-a1 ϱ * thresh α ϱ) / a0 ϱ +
          a1 ϱ / a0 ϱ * (Real.exp (thresh α ϱ) * Real.exp (-a0 ϱ * thresh α ϱ)) := by
        unfold coeffC lagrangeMult; ring
    _ = Real.exp (-a1 ϱ * thresh α ϱ) / a0 ϱ +
          a1 ϱ / a0 ϱ * Real.exp (-a1 ϱ * thresh α ϱ) := by
        congr 2; rw [← Real.exp_add]; congr 1
        rw [show a0 ϱ = a1 ϱ + 1 by linarith [a0_sub_a1 ϱ]]; ring
    _ = ((1 + a1 ϱ) / a0 ϱ) * Real.exp (-a1 ϱ * thresh α ϱ) := by field_simp [ha0]
    _ = Real.exp (-a1 ϱ * thresh α ϱ) := by
        rw [show 1 + a1 ϱ = a0 ϱ by linarith [a0_sub_a1 ϱ], div_self ha0, one_mul]

/-- Exact critical hazard-rate characterization (Bonacorsi 2026, Appendix D):
for `0 < α < 1 - β < 1` and `r = log (1 - β) / log α`,
`1 - β ≤ α ^ (a₁ / a₀) ↔ ϱ ≤ r / (2 * (1 - r)²)`. -/
theorem critical_hazard_iff {α β ϱ : ℝ}
    (hα : 0 < α) (hαβ : α < 1 - β) (hβ : 0 < β) (hϱ : 0 < ϱ) :
    let r := Real.log (1 - β) / Real.log α
    1 - β ≤ α ^ (a1 ϱ / a0 ϱ) ↔ ϱ ≤ r / (2 * (1 - r) ^ 2) := by
  intro r
  have h1β : 0 < 1 - β := by linarith
  have h1β1 : 1 - β < 1 := by linarith
  have hα1 : α < 1 := by linarith
  have hlogα : Real.log α < 0 := Real.log_neg hα hα1
  have hlog1β : Real.log (1 - β) < 0 := Real.log_neg h1β h1β1
  have hlog_lt : Real.log α < Real.log (1 - β) := Real.log_lt_log hα hαβ
  have hr_lt1 : r < 1 := by dsimp [r]; rw [div_lt_one_of_neg hlogα]; exact hlog_lt
  have h1mr_pos : 0 < 1 - r := by linarith
  have ha0_pos : 0 < a0 ϱ := a0_pos hϱ
  have ha1_pos : 0 < a1 ϱ := a1_pos hϱ
  have hsub : a0 ϱ - a1 ϱ = 1 := a0_sub_a1 ϱ
  have hmul : a0 ϱ * a1 ϱ = 2 * ϱ := a0_mul_a1 hϱ
  have step1 : 1 - β ≤ α ^ (a1 ϱ / a0 ϱ) ↔ a1 ϱ / a0 ϱ ≤ r := by
    rw [Real.rpow_def_of_pos hα, ← Real.exp_log h1β, Real.exp_le_exp]
    dsimp [r]; rw [le_div_iff_of_neg hlogα]; constructor <;> intro h <;> linarith
  have step2 : a1 ϱ / a0 ϱ ≤ r ↔ a1 ϱ ≤ r / (1 - r) := by
    rw [div_le_iff₀ ha0_pos, le_div_iff₀ h1mr_pos]; constructor <;> intro h <;> nlinarith
  have step3 : a1 ϱ ≤ r / (1 - r) ↔ ϱ ≤ r / (2 * (1 - r) ^ 2) := by
    constructor
    · intro h
      have h' : a1 ϱ * (1 - r) ≤ r := (le_div_iff₀ h1mr_pos).mp h
      have h0 : a0 ϱ * (1 - r) ≤ 1 := by nlinarith
      have hmul_le : a0 ϱ * a1 ϱ * (1 - r) ^ 2 ≤ r := by
        calc a0 ϱ * a1 ϱ * (1 - r) ^ 2
            = (a0 ϱ * (1 - r)) * (a1 ϱ * (1 - r)) := by ring
          _ ≤ 1 * r := mul_le_mul h0 h' (mul_nonneg (le_of_lt ha1_pos) (le_of_lt h1mr_pos)) (by norm_num)
          _ = r := one_mul r
      rw [le_div_iff₀ (by positivity)]; rw [hmul] at hmul_le; linarith
    · intro h
      have h' : 2 * ϱ * (1 - r) ^ 2 ≤ r := by
        linarith [(le_div_iff₀ (show (0 : ℝ) < 2 * (1 - r) ^ 2 by positivity)).mp h]
      rw [le_div_iff₀ h1mr_pos]; by_contra hlt; push Not at hlt
      have h0 : 1 < a0 ϱ * (1 - r) := by nlinarith
      have hgt : r < a0 ϱ * a1 ϱ * (1 - r) ^ 2 := by
        calc r < a1 ϱ * (1 - r) := hlt
          _ = 1 * (a1 ϱ * (1 - r)) := (one_mul _).symm
          _ < (a0 ϱ * (1 - r)) * (a1 ϱ * (1 - r)) :=
              mul_lt_mul_of_pos_right h0 (mul_pos ha1_pos h1mr_pos)
          _ = a0 ϱ * a1 ϱ * (1 - r) ^ 2 := by ring
      rw [hmul] at hgt; linarith
  exact step1.trans (step2.trans step3)

/-! ## Part 2: Exponential Martingale & Optional Stopping (Dyadic + Fatou) -/

/-- The exponential martingale `M_s(ω) = ENNReal.ofReal (exp (a * Z s ω - ϱ * s))`. -/
noncomputable def expMart {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (a ϱ : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * Z s ω - ϱ * (s : ℝ)))

/-- A nonnegative `lintegral`-martingale adapted to a filtration `ℱ` with `M 0 = 1`. -/
structure PosMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ≥0∞) : Prop where
  zero_eq_one : ∀ ω, M 0 ω = 1
  measurable_at : ∀ s, Measurable[ℱ s] (M s)
  mart_eq : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
    ∫⁻ ω in A, M t ω ∂P = ∫⁻ ω in A, M s ω ∂P

/-- **Derivation of `PosMartingale` from Brownian LLR increment Laplace transforms.** -/
theorem expMart_isPosMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → ℝ) (a ϱ : ℝ)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZmeas : ∀ s, Measurable[ℱ s] (Z s))
    (hZincr : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (a * (Z t ω - Z s ω))) * expMart Z a ϱ s ω ∂P =
      ENNReal.ofReal (Real.exp (ϱ * ((t : ℝ) - (s : ℝ)))) * ∫⁻ ω in A, expMart Z a ϱ s ω ∂P) :
    PosMartingale P ℱ (expMart Z a ϱ) where
  zero_eq_one := fun ω => by simp [expMart, hZ0 ω]
  measurable_at := fun s => by
    unfold expMart
    have h1 : Measurable[ℱ s] (fun ω => a * Z s ω - ϱ * (s : ℝ)) :=
      ((hZmeas s).const_mul a).sub measurable_const
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp h1)
  mart_eq := by
    intro s t hst A hA
    have hfactor : ∀ ω, expMart Z a ϱ t ω =
        ENNReal.ofReal (Real.exp (-ϱ * ((t : ℝ) - (s : ℝ)))) *
          (ENNReal.ofReal (Real.exp (a * (Z t ω - Z s ω))) * expMart Z a ϱ s ω) := by
      intro ω; unfold expMart
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    simp_rw [hfactor]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hZincr hst hA, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        show -ϱ * ((t : ℝ) - (s : ℝ)) + ϱ * ((t : ℝ) - (s : ℝ)) = 0 by ring,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- **Finite Discrete Optional Stopping Equality for a `PosMartingale`.** -/
theorem optional_stopping_finite {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ≥0∞} (hM : PosMartingale P ℱ M) :
    ∀ {N : ℕ} (t : Fin (N + 1) → ℝ≥0) (_ : Monotone t)
      (τ : Ω → Fin (N + 1)) (_ : ∀ k, MeasurableSet[ℱ (t k)] {ω | τ ω = k}),
      ∫⁻ ω, M (t (τ ω)) ω ∂P = 1 := by
  intro N
  induction N with
  | zero =>
    intro t _ τ _
    have hτ : ∀ ω, τ ω = 0 := fun ω => Fin.eq_zero (τ ω)
    simp_rw [hτ]
    have h := hM.mart_eq (show (0 : ℝ≥0) ≤ t 0 from bot_le) MeasurableSet.univ
    simp [Measure.restrict_univ, hM.zero_eq_one] at h
    exact h
  | succ N ih =>
    intro t ht τ hτ
    let τ' : Ω → Fin (N + 1) := fun ω =>
      if h : (τ ω).val ≤ N then ⟨(τ ω).val, Nat.lt_succ_of_le h⟩ else Fin.last N
    let t' : Fin (N + 1) → ℝ≥0 := fun k => t k.castSucc
    have ht' : Monotone t' := fun i j hij => ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hτ'_meas : ∀ k : Fin (N + 1), MeasurableSet[ℱ (t' k)] {ω | τ' ω = k} := by
      intro k
      by_cases hk : k.val < N
      · have heq : {ω | τ' ω = k} = {ω | τ ω = k.castSucc} := by
          ext ω; simp only [mem_ofPred_eq]; dsimp [τ']
          split_ifs with h
          · simp [Fin.ext_iff]
          · constructor
            · intro hc; have := congrArg Fin.val hc; simp [Fin.val_last] at this; omega
            · intro hc; have := congrArg Fin.val hc; simp at this; omega
        rw [heq]; exact hτ k.castSucc
      · have hkN : k = Fin.last N := Fin.ext (by
          have hklt := k.isLt; simp only [Fin.val_last]; omega)
        subst hkN
        have hcomp : {ω | τ' ω = Fin.last N} =
            (⋃ j : Fin N, {ω | τ ω = (j.castSucc).castSucc})ᶜ := by
          ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
          dsimp [τ']
          split_ifs with h
          · simp only [Fin.ext_iff, Fin.val_last]
            constructor
            · intro heq ⟨j, hτj⟩
              have hjv : (τ ω).val = j.val := by simpa using hτj
              omega
            · intro hall; by_contra hne
              have hlt : (τ ω).val < N := Nat.lt_of_le_of_ne h hne
              exact hall ⟨⟨(τ ω).val, hlt⟩, rfl⟩
          · simp only [true_iff, not_exists]
            intro j hτj
            have hjv : (τ ω).val = j.val := by simpa using congrArg Fin.val hτj
            omega
        rw [hcomp]
        refine MeasurableSet.compl (MeasurableSet.iUnion fun j => ?_)
        have hle : t' (j.castSucc) ≤ t' (Fin.last N) := ht' (Fin.le_last _)
        exact ℱ.mono hle _ (hτ j.castSucc.castSucc)
    have hIH : ∫⁻ ω, M (t' (τ' ω)) ω ∂P = 1 := ih t' ht' τ' hτ'_meas
    let A : Set Ω := {ω | τ ω = Fin.last (N + 1)}
    have hA_eq_last : A = {ω | τ' ω = Fin.last N} \ {ω | τ ω = (Fin.last N).castSucc} := by
      ext ω; simp only [A, mem_ofPred_eq, Set.mem_sdiff]; dsimp [τ']
      split_ifs with h
      · constructor
        · intro h1; have := congrArg Fin.val h1; simp [Fin.val_last] at this; omega
        · rintro ⟨h1, h2⟩
          have h1v : (τ ω).val = N := by simpa [Fin.val_last] using congrArg Fin.val h1
          exact absurd (Fin.ext (by simp [Fin.val_last, h1v])) h2
      · constructor
        · intro _; refine ⟨rfl, fun h2 => ?_⟩
          have h2v : (τ ω).val = N := by simpa [Fin.val_last] using congrArg Fin.val h2
          omega
        · intro _; exact Fin.ext (by have := (τ ω).isLt; simp [Fin.val_last]; omega)
    have hA_meas_N : MeasurableSet[ℱ (t' (Fin.last N))] A := by
      rw [hA_eq_last]; exact (hτ'_meas (Fin.last N)).diff (hτ (Fin.last N).castSucc)
    have hA_meas : MeasurableSet A := ℱ.le _ _ hA_meas_N
    have hsame_compl : ∀ ω ∈ Aᶜ, M (t (τ ω)) ω = M (t' (τ' ω)) ω := by
      intro ω hω
      simp only [A, mem_compl_iff, mem_ofPred_eq] at hω
      have hle : (τ ω).val ≤ N := by
        have := (τ ω).isLt; by_contra hgt
        exact hω (Fin.ext (by simp [Fin.val_last]; omega))
      simp [τ', t', hle]
    have hsame_A : ∀ ω ∈ A, t' (τ' ω) = t' (Fin.last N) ∧ t (τ ω) = t (Fin.last (N + 1)) := by
      intro ω hω
      simp only [A, mem_ofPred_eq] at hω
      have hnotle : ¬ (τ ω).val ≤ N := by simp [hω, Fin.val_last]
      simp [τ', hnotle, hω]
    rw [← hIH]
    rw [← lintegral_add_compl (fun ω => M (t (τ ω)) ω) hA_meas,
        ← lintegral_add_compl (fun ω => M (t' (τ' ω)) ω) hA_meas]
    have hcompl_eq : ∫⁻ ω in Aᶜ, M (t (τ ω)) ω ∂P = ∫⁻ ω in Aᶜ, M (t' (τ' ω)) ω ∂P :=
      setLIntegral_congr_fun hA_meas.compl (fun ω hω => hsame_compl ω hω)
    have hA_eq : ∫⁻ ω in A, M (t (τ ω)) ω ∂P = ∫⁻ ω in A, M (t' (τ' ω)) ω ∂P := by
      have h1 : ∫⁻ ω in A, M (t (τ ω)) ω ∂P = ∫⁻ ω in A, M (t (Fin.last (N + 1))) ω ∂P :=
        setLIntegral_congr_fun hA_meas (fun ω hω => by rw [(hsame_A ω hω).2])
      have h2 : ∫⁻ ω in A, M (t' (τ' ω)) ω ∂P = ∫⁻ ω in A, M (t' (Fin.last N)) ω ∂P :=
        setLIntegral_congr_fun hA_meas (fun ω hω => by rw [(hsame_A ω hω).1])
      rw [h1, h2]
      exact hM.mart_eq (ht (Fin.le_last _)) hA_meas_N
    exact congrArg₂ (· + ·) hA_eq hcompl_eq

/-- Dyadic grid time `k / 2^n` in `ℝ≥0`. -/
noncomputable def dyadicGrid (K n : ℕ) (k : Fin (K * 2 ^ n + 1)) : ℝ≥0 :=
  (k.val : ℝ≥0) / (2 : ℝ≥0) ^ n

lemma dyadicGrid_mono (K n : ℕ) : Monotone (dyadicGrid K n) := by
  intro i j hij
  unfold dyadicGrid
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) bot_le

/-- Dyadic stopping-time index from above on grid `{k / 2^n : 0 ≤ k ≤ K * 2^n}`. -/
noncomputable def dyadicIdx {Ω : Type*} (S : Ω → ℝ≥0∞) (K n : ℕ) (ω : Ω) : Fin (K * 2 ^ n + 1) :=
  @dite _ (∃ k : Fin (K * 2 ^ n + 1), S ω ≤ (dyadicGrid K n k : ℝ≥0∞)) (Classical.propDecidable _)
    (fun h =>
      let P : ℕ → Prop := fun j => ∃ hj : j < K * 2 ^ n + 1, S ω ≤ (dyadicGrid K n ⟨j, hj⟩ : ℝ≥0∞)
      have hP : ∃ j, P j := ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
      ⟨@Nat.find P (Classical.decPred P) hP, (@Nat.find_spec P (Classical.decPred P) hP).1⟩)
    (fun _ => Fin.last (K * 2 ^ n))

lemma dyadicIdx_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Ω → ℝ≥0∞} (hS : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | S ω ≤ (t : ℝ≥0∞)})
    {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (k : Fin (K * 2 ^ n + 1)) :
    MeasurableSet[ℱ (dyadicGrid K n k)] {ω | dyadicIdx S K n ω = k} := by
  have hKn_pos : 0 < K * 2 ^ n := Nat.mul_pos (by omega) (by positivity)
  have hchar : ∀ ω, dyadicIdx S K n ω = k ↔
      (if k.val = 0 then S ω ≤ (dyadicGrid K n k : ℝ≥0∞)
       else if k.val = K * 2 ^ n then ¬ S ω ≤ (dyadicGrid K n ⟨k.val - 1, by omega⟩ : ℝ≥0∞)
       else S ω ≤ (dyadicGrid K n k : ℝ≥0∞) ∧
            ¬ S ω ≤ (dyadicGrid K n ⟨k.val - 1, by omega⟩ : ℝ≥0∞)) := by
    intro ω
    unfold dyadicIdx
    by_cases h : ∃ j : Fin (K * 2 ^ n + 1), S ω ≤ (dyadicGrid K n j : ℝ≥0∞)
    · rw [dif_pos h]
      let P : ℕ → Prop := fun j => ∃ hj : j < K * 2 ^ n + 1, S ω ≤ (dyadicGrid K n ⟨j, hj⟩ : ℝ≥0∞)
      have hP : ∃ j, P j := ⟨h.choose.val, h.choose.isLt, h.choose_spec⟩
      set m := @Nat.find P (Classical.decPred P) hP
      have hspec : P m := @Nat.find_spec P (Classical.decPred P) hP
      have hmin : ∀ j < m, ¬ P j := fun j hj => @Nat.find_min P (Classical.decPred P) hP j hj
      have hmin' : ∀ j, P j → m ≤ j := fun j hj => @Nat.find_min' P (Classical.decPred P) hP j hj
      change (⟨m, hspec.1⟩ : Fin (K * 2 ^ n + 1)) = k ↔ _
      constructor
      · intro heq
        split_ifs with h0 hlast
        · rw [← heq]; exact hspec.2
        · intro hprev
          have hmk : m = k.val := congrArg Fin.val heq
          exact hmin (k.val - 1) (by omega) ⟨by omega, hprev⟩
        · refine ⟨by rw [← heq]; exact hspec.2, fun hprev => ?_⟩
          have hmk : m = k.val := congrArg Fin.val heq
          exact hmin (k.val - 1) (by omega) ⟨by omega, hprev⟩
      · intro hcond
        apply Fin.ext
        split_ifs at hcond with h0 hlast
        · have := hmin' k.val ⟨k.isLt, hcond⟩; dsimp only []; omega
        · have hle : m ≤ k.val := by have := hspec.1; omega
          by_contra hne
          apply hcond
          have hfin_le : (⟨m, hspec.1⟩ : Fin (K * 2 ^ n + 1)) ≤ ⟨k.val - 1, by omega⟩ :=
            Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hle (fun hv => hne hv)))
          exact le_trans hspec.2 (ENNReal.coe_le_coe.mpr (dyadicGrid_mono K n hfin_le))
        · rcases hcond with ⟨hk_le, hnot⟩
          have hle : m ≤ k.val := hmin' k.val ⟨k.isLt, hk_le⟩
          by_contra hne
          apply hnot
          have hfin_le : (⟨m, hspec.1⟩ : Fin (K * 2 ^ n + 1)) ≤ ⟨k.val - 1, by omega⟩ :=
            Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hle (fun hv => hne hv)))
          exact le_trans hspec.2 (ENNReal.coe_le_coe.mpr (dyadicGrid_mono K n hfin_le))
    · rw [dif_neg h]
      have hno : ∀ j : Fin (K * 2 ^ n + 1), ¬ S ω ≤ (dyadicGrid K n j : ℝ≥0∞) :=
        fun j hj => h ⟨j, hj⟩
      constructor
      · intro heq
        have hlast : k.val = K * 2 ^ n := by
          have := congrArg Fin.val heq; simp [Fin.val_last] at this; omega
        have h0 : k.val ≠ 0 := by omega
        simp [h0, hlast, hno]; exact by omega
      · intro hcond
        split_ifs at hcond with h0 hlast
        · exact absurd hcond (hno k)
        · exact Fin.ext (by simp [Fin.val_last, hlast])
        · exact absurd hcond.1 (hno k)
  have hset : {ω | dyadicIdx S K n ω = k} =
      (if k.val = 0 then {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)}
       else if k.val = K * 2 ^ n then {ω | S ω ≤ (dyadicGrid K n ⟨k.val - 1, by omega⟩ : ℝ≥0∞)}ᶜ
       else {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} ∩
            {ω | S ω ≤ (dyadicGrid K n ⟨k.val - 1, by omega⟩ : ℝ≥0∞)}ᶜ) := by
    ext ω; rw [mem_ofPred_eq, hchar ω]
    split_ifs <;> rfl
  rw [hset]
  split_ifs with h0 hlast
  · exact hS (dyadicGrid K n k)
  · exact (ℱ.mono (dyadicGrid_mono K n (Fin.le_iff_val_le_val.mpr (show k.val - 1 ≤ k.val by omega))) _ (hS _)).compl
  · exact (hS (dyadicGrid K n k)).inter
      ((ℱ.mono (dyadicGrid_mono K n (Fin.le_iff_val_le_val.mpr (show k.val - 1 ≤ k.val by omega))) _ (hS _)).compl)

lemma dyadicGrid_tendsto_of_lt {Ω : Type*} {S : Ω → ℝ≥0∞} {K : ℕ} {ω : Ω}
    (hω : S ω < (K : ℝ≥0∞)) :
    Tendsto (fun n => dyadicGrid K n (dyadicIdx S K n ω)) atTop (nhds (S ω).toNNReal) := by
  let s : ℝ≥0 := (S ω).toNNReal
  have hs_eq : (s : ℝ≥0∞) = S ω := ENNReal.coe_toNNReal (ne_top_of_lt hω)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h2n_gt : (1 / ε : ℝ) < (2 : ℝ) ^ n := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ n < ε := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp h2n_gt]
  have hex : ∃ k : Fin (K * 2 ^ n + 1), S ω ≤ (dyadicGrid K n k : ℝ≥0∞) := by
    refine ⟨Fin.last (K * 2 ^ n), ?_⟩
    have hK_eq : dyadicGrid K n (Fin.last (K * 2 ^ n)) = (K : ℝ≥0) := by
      unfold dyadicGrid; simp only [Fin.val_last, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [hK_eq]; exact le_of_lt hω
  let P : ℕ → Prop := fun j => ∃ hj : j < K * 2 ^ n + 1, S ω ≤ (dyadicGrid K n ⟨j, hj⟩ : ℝ≥0∞)
  have hP : ∃ j, P j := ⟨hex.choose.val, hex.choose.isLt, hex.choose_spec⟩
  set m := @Nat.find P (Classical.decPred P) hP
  have hspec : P m := @Nat.find_spec P (Classical.decPred P) hP
  have hmin : ∀ j < m, ¬ P j := fun j hj => @Nat.find_min P (Classical.decPred P) hP j hj
  have hidx : dyadicIdx S K n ω = ⟨m, hspec.1⟩ := by
    unfold dyadicIdx; rw [dif_pos hex]
  rw [hidx]
  have hge : s ≤ dyadicGrid K n ⟨m, hspec.1⟩ := by
    have := hspec.2; rw [← hs_eq] at this; exact_mod_cast this
  have hle : (dyadicGrid K n ⟨m, hspec.1⟩ : ℝ) ≤ (s : ℝ) + 1 / (2 : ℝ) ^ n := by
    by_cases hm : m = 0
    · unfold dyadicGrid; simp [hm]; positivity
    · have hnot := hmin (m - 1) (by omega)
      have hlt_s : ((m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n < (s : ℝ) := by
        by_contra hge_s; push Not at hge_s
        apply hnot
        refine ⟨Nat.lt_of_le_of_lt (Nat.sub_le m 1) hspec.1, ?_⟩
        rw [← hs_eq]; unfold dyadicGrid
        exact_mod_cast hge_s
      have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = (m - 1) + 1)
      unfold dyadicGrid; push_cast; rw [hm_eq, add_div]; linarith
  have hdist : dist (dyadicGrid K n ⟨m, hspec.1⟩) s =
      (dyadicGrid K n ⟨m, hspec.1⟩ : ℝ) - (s : ℝ) := by
    change |(dyadicGrid K n ⟨m, hspec.1⟩ : ℝ) - (s : ℝ)| = _
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hge))]
  rw [hdist]; linarith

/-- Helper: `{ω | S ω < (K : ℝ≥0∞)}` is measurable for any `ℱ`-stopping time `S`. -/
lemma measurableSet_lt_natCast {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Ω → ℝ≥0∞} (hS : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | S ω ≤ (t : ℝ≥0∞)}) (K : ℕ) :
    MeasurableSet {ω | S ω < (K : ℝ≥0∞)} := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  have hKpos : (0 : ℝ≥0) < (K : ℝ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hK0
  have heq : {ω | S ω < (K : ℝ≥0∞)} =
      ⋃ m : ℕ, {ω | S ω ≤ (((K : ℝ≥0) - 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      have hreal : ((S ω).toNNReal : ℝ) < (K : ℝ) := by
        have : ((S ω).toNNReal : ℝ≥0∞) < (K : ℝ≥0∞) := by
          rwa [ENNReal.coe_toNNReal (ne_top_of_lt hlt)]
        exact_mod_cast this
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ((K : ℝ) - (S ω).toNNReal))
      refine ⟨m, ?_⟩
      have hinv : 1 / ((m : ℝ) + 1) < (K : ℝ) - (S ω).toNNReal := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ (by linarith)).mp (show 1 / ((K : ℝ) - (S ω).toNNReal) < (m : ℝ) + 1 by linarith)]
      have hle_nn : (S ω).toNNReal ≤ (K : ℝ≥0) - 1 / ((m : ℝ≥0) + 1) := by
        have hsub_le : (1 / ((m : ℝ≥0) + 1) : ℝ≥0) ≤ (K : ℝ≥0) := by
          have : (1 : ℝ) / ((m : ℝ) + 1) ≤ (K : ℝ) := by linarith
          exact_mod_cast this
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hsub_le]
        change ((S ω).toNNReal : ℝ) ≤ (K : ℝ) - 1 / ((m : ℝ) + 1)
        linarith
      rw [← ENNReal.coe_toNNReal (ne_top_of_lt hlt)]
      exact_mod_cast hle_nn
    · rintro ⟨m, hm⟩
      exact lt_of_le_of_lt hm (by exact_mod_cast tsub_lt_self hKpos (by positivity))
  rw [heq]
  exact MeasurableSet.iUnion fun m => ℱ.le _ _ (hS _)

/-- **Actual Optional Stopping Inequality for a Positive Continuous Martingale:**
Proved directly from `optional_stopping_finite` by dyadic approximation from above,
path continuity, Fatou's lemma (`lintegral_liminf_le`), and monotone convergence as `K → ∞`. -/
theorem optional_stopping_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ≥0∞} (hM : PosMartingale P ℱ M)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 => M s ω))
    {S : Ω → ℝ≥0∞} (hS : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | S ω ≤ (t : ℝ≥0∞)}) :
    ∫⁻ ω in {ω | S ω < ⊤}, M (S ω).toNNReal ω ∂P ≤ 1 := by
  have hmeas_dyad : ∀ (K : ℕ) (_ : 1 ≤ K) (n : ℕ),
      Measurable (fun ω => M (dyadicGrid K n (dyadicIdx S K n ω)) ω) := by
    intro K hK n
    have heq : (fun ω => M (dyadicGrid K n (dyadicIdx S K n ω)) ω) =
        fun ω => ∑ k : Fin (K * 2 ^ n + 1),
          Set.indicator {ω | dyadicIdx S K n ω = k} (fun ω => M (dyadicGrid K n k) ω) ω := by
      ext ω
      rw [Finset.sum_eq_single (dyadicIdx S K n ω)]
      · simp
      · intro k _ hk
        exact Set.indicator_of_notMem (show dyadicIdx S K n ω ≠ k from hk.symm) _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Finset.measurable_sum _ fun k _ =>
      ((hM.measurable_at (dyadicGrid K n k)).mono (ℱ.le _) le_rfl).indicator
        (ℱ.le _ _ (dyadicIdx_meas hS hK n k))
  have hbound_K : ∀ K : ℕ, 1 ≤ K →
      ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)}, M (S ω).toNNReal ω ∂P ≤ 1 := by
    intro K hK
    have hfatou_step : ∀ n : ℕ,
        ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)}, M (dyadicGrid K n (dyadicIdx S K n ω)) ω ∂P ≤ 1 := by
      intro n
      calc ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)}, M (dyadicGrid K n (dyadicIdx S K n ω)) ω ∂P
          ≤ ∫⁻ ω, M (dyadicGrid K n (dyadicIdx S K n ω)) ω ∂P :=
            setLIntegral_le_lintegral _ _
        _ = 1 := optional_stopping_finite hM (dyadicGrid K n) (dyadicGrid_mono K n)
            (dyadicIdx S K n) (fun k => dyadicIdx_meas hS hK n k)
    have hliminf : ∀ ω ∈ {ω | S ω < (K : ℝ≥0∞)},
        M (S ω).toNNReal ω =
          Filter.liminf (fun n => M (dyadicGrid K n (dyadicIdx S K n ω)) ω) atTop := by
      intro ω hω
      exact (((hcont ω).tendsto (S ω).toNNReal).comp (dyadicGrid_tendsto_of_lt hω)).liminf_eq.symm
    calc ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)}, M (S ω).toNNReal ω ∂P
        = ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)},
            Filter.liminf (fun n => M (dyadicGrid K n (dyadicIdx S K n ω)) ω) atTop ∂P :=
          setLIntegral_congr_fun (measurableSet_lt_natCast hS K) hliminf
      _ ≤ Filter.liminf (fun n =>
            ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)}, M (dyadicGrid K n (dyadicIdx S K n ω)) ω ∂P) atTop :=
          lintegral_liminf_le (hmeas_dyad K hK)
      _ ≤ 1 := by
          refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
          intro b hb
          rcases hb.exists with ⟨n, hn⟩
          exact le_trans hn (hfatou_step n)
  have hU : {ω | S ω < ⊤} = ⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨K, hK⟩ := exists_nat_gt (S ω).toNNReal
      refine ⟨K, ?_⟩
      rw [← ENNReal.coe_toNNReal (ne_top_of_lt hlt)]
      exact_mod_cast lt_trans hK (by exact_mod_cast Nat.lt_succ_self K)
    · rintro ⟨K, hK⟩; exact lt_of_lt_of_le hK le_top
  have hmeas_ind : ∀ K : ℕ,
      Measurable (Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} (fun ω => M (S ω).toNNReal ω)) := by
    intro K
    have hlim_eq : Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} (fun ω => M (S ω).toNNReal ω) =
        Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
          (fun ω => Filter.liminf (fun n => M (dyadicGrid (K + 1) n (dyadicIdx S (K + 1) n ω)) ω) atTop) := by
      ext ω
      by_cases hω : S ω < ((K + 1 : ℕ) : ℝ≥0∞)
      · have hω_mem : ω ∈ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} := hω
        rw [Set.indicator_of_mem hω_mem, Set.indicator_of_mem hω_mem]
        exact (((hcont ω).tendsto (S ω).toNNReal).comp (dyadicGrid_tendsto_of_lt hω)).liminf_eq.symm
      · have hω_not : ω ∉ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} := hω
        rw [Set.indicator_of_notMem hω_not, Set.indicator_of_notMem hω_not]
    rw [hlim_eq]
    exact (Measurable.liminf (hmeas_dyad (K + 1) (Nat.succ_pos K))).indicator
      (measurableSet_lt_natCast hS (K + 1))
  have hU_meas : MeasurableSet (⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}) :=
    MeasurableSet.iUnion fun K => measurableSet_lt_natCast hS (K + 1)
  have heq_l : ∀ ω,
      Set.indicator (⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}) (fun ω => M (S ω).toNNReal ω) ω =
      ⨆ K : ℕ, Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} (fun ω => M (S ω).toNNReal ω) ω := by
    intro ω
    by_cases hω : ω ∈ ⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
    · rw [Set.indicator_of_mem hω]
      rcases mem_iUnion.mp hω with ⟨K₀, hK₀⟩
      apply le_antisymm
      · exact le_iSup_of_le K₀ (by rw [Set.indicator_of_mem hK₀])
      · exact iSup_le fun K => by
          by_cases hK : ω ∈ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
          · rw [Set.indicator_of_mem hK]
          · rw [Set.indicator_of_notMem hK]; exact bot_le
    · rw [Set.indicator_of_notMem hω]
      symm; refine iSup_eq_bot.mpr fun K => ?_
      have : ω ∉ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} := fun h => hω (mem_iUnion.mpr ⟨K, h⟩)
      exact Set.indicator_of_notMem this _
  rw [hU, ← lintegral_indicator hU_meas]
  simp_rw [heq_l]
  rw [lintegral_iSup hmeas_ind (fun K₁ K₂ hle ω => by
    by_cases h1 : ω ∈ {ω | S ω < ((K₁ + 1 : ℕ) : ℝ≥0∞)}
    · have h2 : ω ∈ {ω | S ω < ((K₂ + 1 : ℕ) : ℝ≥0∞)} := by
        change S ω < ((K₂ + 1 : ℕ) : ℝ≥0∞)
        exact lt_of_lt_of_le h1 (by exact_mod_cast Nat.add_le_add_right hle 1)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]; exact bot_le)]
  refine iSup_le fun K => ?_
  rw [lintegral_indicator (measurableSet_lt_natCast hS (K + 1))]
  exact hbound_K (K + 1) (Nat.succ_pos K)

/-! ## Part 3: Exponential-Deadline Frontier Theorem (Upper Bound & Attainment) -/

/-- **Passage from an independent exponential deadline `H` to the discount factor `exp (-ϱ * S)`.** -/
theorem deadline_reduction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (μH : Measure ℝ≥0) [SFinite μH] {ϱ : ℝ}
    (hsurv : ∀ s : ℝ≥0, μH (Set.Ioi s) = ENNReal.ofReal (Real.exp (-ϱ * (s : ℝ))))
    {S : Ω → ℝ≥0∞} (hS : Measurable S)
    {δ : Ω → ℝ≥0∞} (hδ : Measurable δ) :
    ∫⁻ x : Ω × ℝ≥0, (if S x.1 < (x.2 : ℝ≥0∞) then δ x.1 else 0) ∂(P.prod μH) =
      ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω ∂P := by
  have hmeas_prod : Measurable (fun x : Ω × ℝ≥0 => if S x.1 < (x.2 : ℝ≥0∞) then δ x.1 else 0) :=
    Measurable.ite (measurableSet_lt (hS.comp measurable_fst)
      (ENNReal.continuous_coe.measurable.comp measurable_snd))
      (hδ.comp measurable_fst) measurable_const
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ ω : Ω,
      ∫⁻ h : ℝ≥0, (if S ω < (h : ℝ≥0∞) then δ ω else 0) ∂μH =
        Set.indicator {ω | S ω < ⊤}
          (fun ω => ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω) ω := by
    intro ω
    by_cases hω : S ω < ⊤
    · simp only [Set.indicator_of_mem (show ω ∈ {ω | S ω < ⊤} from hω)]
      have hset_eq : (fun h : ℝ≥0 => if S ω < (h : ℝ≥0∞) then δ ω else 0) =
          Set.indicator (Set.Ioi (S ω).toNNReal) (fun _ => δ ω) := by
        ext h
        by_cases hlt : (S ω).toNNReal < h
        · have : S ω < (h : ℝ≥0∞) := by
            rw [← ENNReal.coe_toNNReal (ne_top_of_lt hω)]; exact_mod_cast hlt
          simp [hlt, this]
        · have : ¬ S ω < (h : ℝ≥0∞) := by
            rw [← ENNReal.coe_toNNReal (ne_top_of_lt hω)]
            intro hc; exact hlt (by exact_mod_cast hc)
          simp [hlt, this]
      rw [hset_eq, lintegral_indicator measurableSet_Ioi, setLIntegral_const, hsurv, mul_comm]
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω | S ω < ⊤} from hω)]
      have : ∀ h : ℝ≥0, ¬ S ω < (h : ℝ≥0∞) := fun h hc => hω (lt_trans hc ENNReal.coe_lt_top)
      simp [this]
  simp_rw [hinner]
  exact lintegral_indicator (measurableSet_lt hS measurable_const) _

/-- Helper: `lintegral` distributes over a finite sum of measurable functions. -/
lemma lintegral_finset_sum_meas {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

/-- Helper: on `{S < K}`, `S ω ≤ dyadicGrid K n (dyadicIdx S K n ω)`. -/
lemma le_dyadicGrid_of_lt {Ω : Type*} {S : Ω → ℝ≥0∞} {K n : ℕ} {ω : Ω}
    (hωK : S ω < (K : ℝ≥0∞)) :
    S ω ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ≥0∞) := by
  unfold dyadicIdx
  by_cases hex : ∃ j : Fin (K * 2 ^ n + 1), S ω ≤ (dyadicGrid K n j : ℝ≥0∞)
  · rw [dite_eq_left hex]
    let P : ℕ → Prop := fun j => ∃ hj : j < K * 2 ^ n + 1,
      S ω ≤ (dyadicGrid K n ⟨j, hj⟩ : ℝ≥0∞)
    have hP : ∃ j, P j := ⟨hex.choose.val, hex.choose.isLt, hex.choose_spec⟩
    exact (@Nat.find_spec P (Classical.decPred P) hP).2
  · rw [dite_eq_right hex]
    unfold dyadicGrid
    simp only [Fin.val_last, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_div_cancel_right₀ _ (by positivity)]
    exact le_of_lt hωK

/-- Fixed-time Radon–Nikodym integral identity from `P₁(A) = ∫⁻ ω in A, exp(Z_t) ∂P₀`
for all `A ∈ ℱ t`. -/
lemma rn_lintegral_fixed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P0 P1 : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZmeas : ∀ s, Measurable[ℱ s] (Z s))
    (hP1 : ∀ (t : ℝ≥0) {A : Set Ω}, MeasurableSet[ℱ t] A →
      P1 A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z t ω)) ∂P0)
    (t : ℝ≥0) {g : Ω → ℝ≥0∞} (hg : Measurable[ℱ t] g) :
    ∫⁻ ω, g ω ∂P1 = ∫⁻ ω, ENNReal.ofReal (Real.exp (Z t ω)) * g ω ∂P0 := by
  let D : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (Z t ω))
  have hD_meas : Measurable[ℱ t] D :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hZmeas t))
  have htrim : P1.trim (ℱ.le t) = (P0.trim (ℱ.le t)).withDensity D := by
    refine @Measure.ext Ω (ℱ t) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq (ℱ.le t) hA, withDensity_apply _ hA, hP1 t hA]
    exact (setLIntegral_trim (ℱ.le t) hD_meas hA).symm
  have h1 : ∫⁻ ω, g ω ∂P1 = ∫⁻ ω, g ω ∂(P1.trim (ℱ.le t)) :=
    (lintegral_trim (ℱ.le t) hg).symm
  have h2 : ∫⁻ ω, D ω * g ω ∂P0 = ∫⁻ ω, D ω * g ω ∂(P0.trim (ℱ.le t)) :=
    (lintegral_trim (ℱ.le t) (hD_meas.mul hg)).symm
  rw [h1, htrim, h2]
  exact @lintegral_withDensity_eq_lintegral_mul Ω (ℱ t) (P0.trim (ℱ.le t)) D hD_meas g hg

/-- Inverse fixed-time Radon–Nikodym integral identity:
`∫⁻ ω, exp(-Z_t) * g ω ∂P₁ = ∫⁻ ω, g ω ∂P₀` for `g` measurable w.r.t. `ℱ t`. -/
lemma rn_inv_lintegral_fixed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P0 P1 : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    (hZmeas : ∀ s, Measurable[ℱ s] (Z s))
    (hP1 : ∀ (t : ℝ≥0) {A : Set Ω}, MeasurableSet[ℱ t] A →
      P1 A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z t ω)) ∂P0)
    (t : ℝ≥0) {g : Ω → ℝ≥0∞} (hg : Measurable[ℱ t] g) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-Z t ω)) * g ω ∂P1 = ∫⁻ ω, g ω ∂P0 := by
  have hmeas' : Measurable[ℱ t] (fun ω => ENNReal.ofReal (Real.exp (-Z t ω)) * g ω) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hZmeas t).neg)).mul hg
  rw [rn_lintegral_fixed hZmeas hP1 t hmeas']
  refine lintegral_congr fun ω => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- Derive `PosMartingale P1 ℱ (expMart Z (a₁ ϱ) ϱ)` from `PosMartingale P0 ℱ (expMart Z (a₀ ϱ) ϱ)`
and the fixed-time change of measure `P1(A) = ∫⁻_A exp(Z_t) ∂P0`. -/
theorem expMart_a1_isPosMartingale_P1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P0 P1 : Measure Ω} [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} {ϱ : ℝ}
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZmeas : ∀ s, Measurable[ℱ s] (Z s))
    (hP1 : ∀ (t : ℝ≥0) {A : Set Ω}, MeasurableSet[ℱ t] A →
      P1 A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z t ω)) ∂P0)
    (hM0 : PosMartingale P0 ℱ (expMart Z (a0 ϱ) ϱ)) :
    PosMartingale P1 ℱ (expMart Z (a1 ϱ) ϱ) where
  zero_eq_one := fun ω => by simp [expMart, hZ0 ω]
  measurable_at := fun s => by
    unfold expMart
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (((hZmeas s).const_mul (a1 ϱ)).sub measurable_const))
  mart_eq := by
    intro s t hst A hA
    have hAt : MeasurableSet[ℱ t] A := ℱ.mono hst A hA
    have hrel : ∀ (u : ℝ≥0) (ω : Ω),
        ENNReal.ofReal (Real.exp (Z u ω)) * expMart Z (a1 ϱ) ϱ u ω =
          expMart Z (a0 ϱ) ϱ u ω := by
      intro u ω; unfold expMart
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2; rw [show a0 ϱ = a1 ϱ + 1 by linarith [a0_sub_a1 ϱ]]; ring
    have hLHS : ∫⁻ ω in A, expMart Z (a1 ϱ) ϱ t ω ∂P1 =
        ∫⁻ ω in A, expMart Z (a0 ϱ) ϱ t ω ∂P0 := by
      have hmt : Measurable[ℱ t] (expMart Z (a1 ϱ) ϱ t) := by
        unfold expMart
        exact ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (((hZmeas t).const_mul (a1 ϱ)).sub measurable_const))
      have h1 := rn_lintegral_fixed hZmeas hP1 t (hmt.indicator hAt)
      rw [lintegral_indicator (ℱ.le t A hAt)] at h1
      rw [h1]
      have hfun : (fun ω => ENNReal.ofReal (Real.exp (Z t ω)) *
            A.indicator (expMart Z (a1 ϱ) ϱ t) ω) =
          A.indicator (expMart Z (a0 ϱ) ϱ t) := by
        ext ω; by_cases hω : ω ∈ A
        · simp [hω, hrel t ω]
        · simp [hω]
      rw [hfun, lintegral_indicator (ℱ.le t A hAt)]
    have hRHS : ∫⁻ ω in A, expMart Z (a1 ϱ) ϱ s ω ∂P1 =
        ∫⁻ ω in A, expMart Z (a0 ϱ) ϱ s ω ∂P0 := by
      have hms : Measurable[ℱ s] (expMart Z (a1 ϱ) ϱ s) := by
        unfold expMart
        exact ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (((hZmeas s).const_mul (a1 ϱ)).sub measurable_const))
      have h1 := rn_lintegral_fixed hZmeas hP1 s (hms.indicator hA)
      rw [lintegral_indicator (ℱ.le s A hA)] at h1
      rw [h1]
      have hfun : (fun ω => ENNReal.ofReal (Real.exp (Z s ω)) *
            A.indicator (expMart Z (a1 ϱ) ϱ s) ω) =
          A.indicator (expMart Z (a0 ϱ) ϱ s) := by
        ext ω; by_cases hω : ω ∈ A
        · simp [hω, hrel s ω]
        · simp [hω]
      rw [hfun, lintegral_indicator (ℱ.le s A hA)]
    rw [hLHS, hRHS]
    exact hM0.mart_eq hst hA

/-- Helper: `{ω | S ω < (K : ℝ≥0∞)}` is measurable in `ℱ K` for any `ℱ`-stopping time `S`. -/
lemma measurableSet_lt_natCast_filt {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {S : Ω → ℝ≥0∞} (hS : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | S ω ≤ (t : ℝ≥0∞)}) (K : ℕ) :
    MeasurableSet[ℱ (K : ℝ≥0)] {ω | S ω < (K : ℝ≥0∞)} := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  have hKpos : (0 : ℝ≥0) < (K : ℝ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hK0
  have heq : {ω | S ω < (K : ℝ≥0∞)} =
      ⋃ m : ℕ, {ω | S ω ≤ (((K : ℝ≥0) - 1 / ((m : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      have hreal : ((S ω).toNNReal : ℝ) < (K : ℝ) := by
        have : ((S ω).toNNReal : ℝ≥0∞) < (K : ℝ≥0∞) := by
          rwa [ENNReal.coe_toNNReal (ne_top_of_lt hlt)]
        exact_mod_cast this
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ((K : ℝ) - (S ω).toNNReal))
      refine ⟨m, ?_⟩
      have hinv : 1 / ((m : ℝ) + 1) < (K : ℝ) - (S ω).toNNReal := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ (by linarith)).mp
          (show 1 / ((K : ℝ) - (S ω).toNNReal) < (m : ℝ) + 1 by linarith)]
      have hle_nn : (S ω).toNNReal ≤ (K : ℝ≥0) - 1 / ((m : ℝ≥0) + 1) := by
        have hsub_le : (1 / ((m : ℝ≥0) + 1) : ℝ≥0) ≤ (K : ℝ≥0) := by
          have : (1 : ℝ) / ((m : ℝ) + 1) ≤ (K : ℝ) := by linarith
          exact_mod_cast this
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hsub_le]
        change ((S ω).toNNReal : ℝ) ≤ (K : ℝ) - 1 / ((m : ℝ) + 1)
        linarith
      rw [← ENNReal.coe_toNNReal (ne_top_of_lt hlt)]
      exact_mod_cast hle_nn
    · rintro ⟨m, hm⟩
      exact lt_of_le_of_lt hm (by exact_mod_cast tsub_lt_self hKpos (by positivity))
  rw [heq]
  exact MeasurableSet.iUnion fun m =>
    ℱ.mono (tsub_le_self : (K : ℝ≥0) - 1 / ((m : ℝ≥0) + 1) ≤ (K : ℝ≥0)) _ (hS _)

/-- **Stopping-time Radon–Nikodym inequality (proved from fixed-time `hP1` only!):**
For any `ℱ`-stopping time `S` and any `δ : Ω → ℝ≥0∞` measurable at `S`:
`∫⁻_{S < ∞} exp(-ϱ S) * exp(-Z_S) * δ ∂P₁ ≤ ∫⁻_{S < ∞} exp(-ϱ S) * δ ∂P₀`. -/
theorem rn_inv_stopping_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P0 P1 : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ} {ϱ : ℝ} (hϱ : 0 < ϱ)
    (hZmeas : ∀ s, Measurable[ℱ s] (Z s))
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 => Z s ω))
    (hP1 : ∀ (t : ℝ≥0) {A : Set Ω}, MeasurableSet[ℱ t] A →
      P1 A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z t ω)) ∂P0)
    {S : Ω → ℝ≥0∞} (hS : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | S ω ≤ (t : ℝ≥0∞)})
    (hS_meas : Measurable S)
    {δ : Ω → ℝ≥0∞} (hδ_le1 : ∀ ω, δ ω ≤ 1)
    (hδ_S : ∀ t : ℝ≥0, Measurable[ℱ t] (Set.indicator {ω | S ω ≤ (t : ℝ≥0∞)} δ)) :
    ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
        ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω ∂P1 ≤
    ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω ∂P0 := by
  let φ : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω =>
    ENNReal.ofReal (Real.exp (-ϱ * (s : ℝ))) * ENNReal.ofReal (Real.exp (-Z s ω))
  have hφ_eq : ∀ s ω, φ s ω = ENNReal.ofReal (Real.exp (-ϱ * (s : ℝ) - Z s ω)) := by
    intro s ω; dsimp [φ]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
  have hφ_cont : ∀ ω, Continuous (fun s : ℝ≥0 => φ s ω) := fun ω => by
    simp_rw [hφ_eq]
    exact ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).sub (hcont ω)))
  have hstep_K : ∀ K : ℕ, 1 ≤ K →
      ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)}, φ (S ω).toNNReal ω * δ ω ∂P1 ≤
      ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω ∂P0 := by
    intro K hK
    have hKn_step : ∀ n : ℕ,
        ∫⁻ ω in {ω | S ω < (K : ℝ≥0∞)},
          φ (dyadicGrid K n (dyadicIdx S K n ω)) ω * δ ω ∂P1 ≤
        ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω ∂P0 := by
      intro n
      let Ak : Fin (K * 2 ^ n + 1) → Set Ω := fun k =>
        {ω | S ω < (K : ℝ≥0∞)} ∩ {ω | dyadicIdx S K n ω = k}
      have hAk_filt : ∀ k, MeasurableSet[ℱ (dyadicGrid K n k)] (Ak k) := by
        intro k
        by_cases hk : k.val < K * 2 ^ n
        · have hsub : Ak k = {ω | dyadicIdx S K n ω = k} := by
            ext ω; simp only [Ak, mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
            intro hidx
            have hle : S ω ≤ (dyadicGrid K n k : ℝ≥0∞) := by
              unfold dyadicIdx at hidx
              by_cases hex : ∃ j : Fin (K * 2 ^ n + 1), S ω ≤ (dyadicGrid K n j : ℝ≥0∞)
              · rw [dif_pos hex] at hidx
                have := congrArg Fin.val hidx
                let P : ℕ → Prop := fun j => ∃ hj : j < K * 2 ^ n + 1,
                  S ω ≤ (dyadicGrid K n ⟨j, hj⟩ : ℝ≥0∞)
                have hP : ∃ j, P j := ⟨hex.choose.val, hex.choose.isLt, hex.choose_spec⟩
                have hspec : P (@Nat.find P (Classical.decPred P) hP) :=
                  @Nat.find_spec P (Classical.decPred P) hP
                have hfin : (⟨@Nat.find P (Classical.decPred P) hP, hspec.1⟩ : Fin (K * 2 ^ n + 1)) = k :=
                  Fin.ext this
                rw [← hfin]; exact hspec.2
              · rw [dif_neg hex] at hidx
                have := congrArg Fin.val hidx; simp [Fin.val_last] at this; omega
            have hlt_K : (dyadicGrid K n k : ℝ≥0) < (K : ℝ≥0) := by
              unfold dyadicGrid
              rw [div_lt_iff₀ (by positivity)]
              have hval : (k.val : ℝ≥0) < (K * 2 ^ n : ℕ) := by exact_mod_cast hk
              simpa [Nat.cast_mul, Nat.cast_pow] using hval
            exact lt_of_le_of_lt hle (by exact_mod_cast hlt_K)
          rw [hsub]; exact dyadicIdx_meas hS hK n k
        · have hk_last : k = Fin.last (K * 2 ^ n) := Fin.ext (by
            have := k.isLt; simp [Fin.val_last]; omega)
          have hgrid_K : dyadicGrid K n k = (K : ℝ≥0) := by
            rw [hk_last]; unfold dyadicGrid
            simp only [Fin.val_last, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            exact mul_div_cancel_right₀ _ (by positivity)
          exact (hgrid_K ▸ measurableSet_lt_natCast_filt hS K).inter (dyadicIdx_meas hS hK n k)
      have hAk_sub_le : ∀ k ω, ω ∈ Ak k → S ω ≤ (dyadicGrid K n k : ℝ≥0∞) := by
        intro k ω ⟨hωK, hidx⟩
        rw [← show dyadicIdx S K n ω = k from hidx]
        exact le_dyadicGrid_of_lt hωK
      have hpart_LHS : ∀ ω,
          Set.indicator {ω | S ω < (K : ℝ≥0∞)}
            (fun ω => φ (dyadicGrid K n (dyadicIdx S K n ω)) ω * δ ω) ω =
          ∑ k : Fin (K * 2 ^ n + 1),
            Set.indicator (Ak k)
              (fun ω => ENNReal.ofReal (Real.exp (-Z (dyadicGrid K n k) ω)) *
                (ENNReal.ofReal (Real.exp (-ϱ * (dyadicGrid K n k : ℝ))) *
                  Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω)) ω := by
        intro ω
        by_cases hω : S ω < (K : ℝ≥0∞)
        · rw [Set.indicator_of_mem (show ω ∈ {ω | S ω < (K : ℝ≥0∞)} from hω)]
          rw [Finset.sum_eq_single (dyadicIdx S K n ω)]
          · have hmem : ω ∈ Ak (dyadicIdx S K n ω) := ⟨hω, rfl⟩
            have hle : ω ∈ {ω' | S ω' ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ≥0∞)} :=
              hAk_sub_le _ ω hmem
            have hind : Set.indicator {ω' | S ω' ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ≥0∞)} δ ω = δ ω :=
              Set.indicator_of_mem hle δ
            rw [Set.indicator_of_mem hmem, hind]; dsimp [φ]; ring
          · intro k _ hk
            exact Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hk hc.2.symm) _
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω < (K : ℝ≥0∞)} from hω)]
          symm; refine Finset.sum_eq_zero fun k _ => ?_
          exact Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hω hc.1) _
      have hpart_RHS : ∀ ω,
          ∑ k : Fin (K * 2 ^ n + 1),
            Set.indicator (Ak k)
              (fun ω => ENNReal.ofReal (Real.exp (-ϱ * (dyadicGrid K n k : ℝ))) *
                Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω) ω ≤
          Set.indicator {ω | S ω < ⊤}
            (fun ω => ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω) ω := by
        intro ω
        by_cases hω : S ω < (K : ℝ≥0∞)
        · rw [Finset.sum_eq_single (dyadicIdx S K n ω)]
          · have hmem : ω ∈ Ak (dyadicIdx S K n ω) := ⟨hω, rfl⟩
            have hle : S ω ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ≥0∞) :=
              hAk_sub_le _ ω hmem
            have hle_nn : (S ω).toNNReal ≤ dyadicGrid K n (dyadicIdx S K n ω) := by
              rw [← ENNReal.coe_toNNReal (ne_top_of_lt hω)] at hle; exact_mod_cast hle
            have htop : ω ∈ {ω | S ω < ⊤} := lt_trans hω ENNReal.coe_lt_top
            have hind : Set.indicator {ω' | S ω' ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ≥0∞)} δ ω = δ ω :=
              Set.indicator_of_mem hle δ
            rw [Set.indicator_of_mem hmem, hind, Set.indicator_of_mem htop]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (δ ω)
            have hreal : ((S ω).toNNReal : ℝ) ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ) := by
              exact_mod_cast hle_nn
            nlinarith
          · intro k _ hk; exact Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hk hc.2.symm) _
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero (fun k _ => Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hω hc.1) _)]
          exact bot_le
      have hterm_meas_P1 : ∀ k : Fin (K * 2 ^ n + 1),
          Measurable (Set.indicator (Ak k)
            (fun ω => ENNReal.ofReal (Real.exp (-Z (dyadicGrid K n k) ω)) *
              (ENNReal.ofReal (Real.exp (-ϱ * (dyadicGrid K n k : ℝ))) *
                Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω))) := by
        intro k
        refine Measurable.indicator ?_ (ℱ.le _ _ (hAk_filt k))
        exact ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((hZmeas _).neg.mono (ℱ.le _) le_rfl))).mul
          (measurable_const.mul ((hδ_S _).mono (ℱ.le _) le_rfl)))
      have hterm_meas_P0 : ∀ k : Fin (K * 2 ^ n + 1),
          Measurable (Set.indicator (Ak k)
            (fun ω => ENNReal.ofReal (Real.exp (-ϱ * (dyadicGrid K n k : ℝ))) *
              Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω)) := by
        intro k
        refine Measurable.indicator ?_ (ℱ.le _ _ (hAk_filt k))
        exact measurable_const.mul ((hδ_S _).mono (ℱ.le _) le_rfl)
      rw [← lintegral_indicator (measurableSet_lt_natCast hS K)]
      simp_rw [hpart_LHS]
      rw [lintegral_finset_sum_meas P1 _ _ fun k _ => hterm_meas_P1 k]
      have hterm_eq : ∀ k : Fin (K * 2 ^ n + 1),
          ∫⁻ ω, Set.indicator (Ak k)
            (fun ω => ENNReal.ofReal (Real.exp (-Z (dyadicGrid K n k) ω)) *
              (ENNReal.ofReal (Real.exp (-ϱ * (dyadicGrid K n k : ℝ))) *
                Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω)) ω ∂P1 =
          ∫⁻ ω, Set.indicator (Ak k)
            (fun ω => ENNReal.ofReal (Real.exp (-ϱ * (dyadicGrid K n k : ℝ))) *
              Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω) ω ∂P0 := by
        intro k
        let g : Ω → ℝ≥0∞ := Set.indicator (Ak k)
          (fun ω => ENNReal.ofReal (Real.exp (-ϱ * (dyadicGrid K n k : ℝ))) *
            Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω)
        have hg_meas : Measurable[ℱ (dyadicGrid K n k)] g :=
          (measurable_const.mul (hδ_S _)).indicator (hAk_filt k)
        have h := rn_inv_lintegral_fixed hZmeas hP1 (dyadicGrid K n k) hg_meas
        rw [← h]
        refine lintegral_congr fun ω => ?_
        dsimp [g]; by_cases hω : ω ∈ Ak k <;> simp [hω]
      simp_rw [hterm_eq]
      rw [← lintegral_finset_sum_meas P0 _ _ fun k _ => hterm_meas_P0 k,
          ← lintegral_indicator (measurableSet_lt hS_meas measurable_const)]
      exact lintegral_mono hpart_RHS
    have hmeas_dyad : ∀ n : ℕ,
        Measurable (Set.indicator {ω | S ω < (K : ℝ≥0∞)}
          (fun ω => φ (dyadicGrid K n (dyadicIdx S K n ω)) ω * δ ω)) := by
      intro n
      let Ak : Fin (K * 2 ^ n + 1) → Set Ω := fun k =>
        {ω | S ω < (K : ℝ≥0∞)} ∩ {ω | dyadicIdx S K n ω = k}
      have hAk_meas : ∀ k, MeasurableSet (Ak k) := fun k =>
        (measurableSet_lt_natCast hS K).inter (ℱ.le _ _ (dyadicIdx_meas hS hK n k))
      have hsum : Set.indicator {ω | S ω < (K : ℝ≥0∞)}
            (fun ω => φ (dyadicGrid K n (dyadicIdx S K n ω)) ω * δ ω) =
          fun ω => ∑ k : Fin (K * 2 ^ n + 1),
            Set.indicator (Ak k)
              (fun ω => φ (dyadicGrid K n k) ω *
                Set.indicator {ω | S ω ≤ (dyadicGrid K n k : ℝ≥0∞)} δ ω) ω := by
        ext ω
        by_cases hω : S ω < (K : ℝ≥0∞)
        · rw [Set.indicator_of_mem (show ω ∈ {ω | S ω < (K : ℝ≥0∞)} from hω)]
          rw [Finset.sum_eq_single (dyadicIdx S K n ω)]
          · have hmem : ω ∈ Ak (dyadicIdx S K n ω) := ⟨hω, rfl⟩
            have hle : S ω ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ≥0∞) :=
              le_dyadicGrid_of_lt hω
            have hind : Set.indicator {ω' | S ω' ≤ (dyadicGrid K n (dyadicIdx S K n ω) : ℝ≥0∞)} δ ω = δ ω :=
              Set.indicator_of_mem hle δ
            rw [Set.indicator_of_mem hmem, hind]
          · intro k _ hk; exact Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hk hc.2.symm) _
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω < (K : ℝ≥0∞)} from hω)]
          symm; refine Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hω hc.1) _
      rw [hsum]
      refine Finset.measurable_sum _ fun k _ => Measurable.indicator ?_ (hAk_meas k)
      exact ((measurable_const.mul (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp ((hZmeas _).neg.mono (ℱ.le _) le_rfl))))).mul
        ((hδ_S _).mono (ℱ.le _) le_rfl)
    have hliminf : ∀ ω,
        Set.indicator {ω | S ω < (K : ℝ≥0∞)} (fun ω => φ (S ω).toNNReal ω * δ ω) ω =
          Filter.liminf (fun n => Set.indicator {ω | S ω < (K : ℝ≥0∞)}
            (fun ω => φ (dyadicGrid K n (dyadicIdx S K n ω)) ω * δ ω) ω) atTop := by
      intro ω
      by_cases hω : S ω < (K : ℝ≥0∞)
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | S ω < (K : ℝ≥0∞)} from hω)]
        have ht : Tendsto (fun n => φ (dyadicGrid K n (dyadicIdx S K n ω)) ω) atTop
            (nhds (φ (S ω).toNNReal ω)) :=
          ((hφ_cont ω).tendsto (S ω).toNNReal).comp (dyadicGrid_tendsto_of_lt hω)
        exact (ENNReal.Tendsto.mul_const ht (Or.inr
          (ne_top_of_le_ne_top ENNReal.one_ne_top (hδ_le1 ω)))).liminf_eq.symm
      · simp [Set.indicator_of_notMem (show ω ∉ {ω | S ω < (K : ℝ≥0∞)} from hω)]
    rw [← lintegral_indicator (measurableSet_lt_natCast hS K)]
    calc ∫⁻ ω, Set.indicator {ω | S ω < (K : ℝ≥0∞)} (fun ω => φ (S ω).toNNReal ω * δ ω) ω ∂P1
        = ∫⁻ ω, Filter.liminf (fun n => Set.indicator {ω | S ω < (K : ℝ≥0∞)}
            (fun ω => φ (dyadicGrid K n (dyadicIdx S K n ω)) ω * δ ω) ω) atTop ∂P1 :=
          lintegral_congr hliminf
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, Set.indicator {ω | S ω < (K : ℝ≥0∞)}
            (fun ω => φ (dyadicGrid K n (dyadicIdx S K n ω)) ω * δ ω) ω ∂P1) atTop :=
          lintegral_liminf_le hmeas_dyad
      _ ≤ ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω ∂P0 := by
          refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
          intro b hb; rcases hb.exists with ⟨n, hn⟩
          rw [lintegral_indicator (measurableSet_lt_natCast hS K)] at hn
          exact le_trans hn (hKn_step n)
  -- Wait: hδ_S implies measurability of indicator {S < K} (φ(S) * δ)
  have hmeas_ind : ∀ K : ℕ,
      Measurable (Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
        (fun ω => φ (S ω).toNNReal ω * δ ω)) := by
    intro K
    have hKpos : 1 ≤ K + 1 := Nat.succ_pos K
    have hlim_eq : Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
          (fun ω => φ (S ω).toNNReal ω * δ ω) =
        fun ω => Filter.liminf (fun n => Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
          (fun ω => φ (dyadicGrid (K + 1) n (dyadicIdx S (K + 1) n ω)) ω * δ ω) ω) atTop := by
      ext ω
      by_cases hω : S ω < ((K + 1 : ℕ) : ℝ≥0∞)
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
        exact (ENNReal.Tendsto.mul_const
          (((hφ_cont ω).tendsto (S ω).toNNReal).comp (dyadicGrid_tendsto_of_lt hω))
          (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hδ_le1 ω)))).liminf_eq.symm
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
        simp_rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
        exact (liminf_const (0 : ℝ≥0∞)).symm
    rw [hlim_eq]
    refine Measurable.liminf fun n => ?_
    let Ak : Fin ((K + 1) * 2 ^ n + 1) → Set Ω := fun k =>
      {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} ∩ {ω | dyadicIdx S (K + 1) n ω = k}
    have hsum : Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
          (fun ω => φ (dyadicGrid (K + 1) n (dyadicIdx S (K + 1) n ω)) ω * δ ω) =
        fun ω => ∑ k : Fin ((K + 1) * 2 ^ n + 1),
          Set.indicator (Ak k)
            (fun ω => φ (dyadicGrid (K + 1) n k) ω *
              Set.indicator {ω | S ω ≤ (dyadicGrid (K + 1) n k : ℝ≥0∞)} δ ω) ω := by
      ext ω
      by_cases hω : S ω < ((K + 1 : ℕ) : ℝ≥0∞)
      · rw [Set.indicator_of_mem (show ω ∈ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
        rw [Finset.sum_eq_single (dyadicIdx S (K + 1) n ω)]
        · have hmem : ω ∈ Ak (dyadicIdx S (K + 1) n ω) := ⟨hω, rfl⟩
          have hle : S ω ≤ (dyadicGrid (K + 1) n (dyadicIdx S (K + 1) n ω) : ℝ≥0∞) :=
            le_dyadicGrid_of_lt hω
          have hind : Set.indicator {ω' | S ω' ≤ (dyadicGrid (K + 1) n (dyadicIdx S (K + 1) n ω) : ℝ≥0∞)} δ ω = δ ω :=
            Set.indicator_of_mem hle δ
          rw [Set.indicator_of_mem hmem, hind]
        · intro k _ hk; exact Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hk hc.2.symm) _
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
        symm; refine Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hω hc.1) _
    rw [hsum]
    refine Finset.measurable_sum _ fun k _ => Measurable.indicator ?_
      ((measurableSet_lt_natCast hS (K + 1)).inter (ℱ.le _ _ (dyadicIdx_meas hS hKpos n k)))
    exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((hZmeas _).neg.mono (ℱ.le _) le_rfl)))).mul
      ((hδ_S _).mono (ℱ.le _) le_rfl)
  have hU : {ω | S ω < ⊤} = ⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨K, hK⟩ := exists_nat_gt (S ω).toNNReal
      exact ⟨K, by
        rw [← ENNReal.coe_toNNReal (ne_top_of_lt hlt)]
        exact_mod_cast lt_trans hK (by exact_mod_cast Nat.lt_succ_self K)⟩
    · rintro ⟨K, hK⟩; exact lt_of_lt_of_le hK le_top
  change ∫⁻ ω in {ω | S ω < ⊤}, φ (S ω).toNNReal ω * δ ω ∂P1 ≤ _
  rw [hU, ← lintegral_indicator (MeasurableSet.iUnion fun K => measurableSet_lt_natCast hS (K + 1))]
  have heq_l : ∀ ω,
      Set.indicator (⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)})
        (fun ω => φ (S ω).toNNReal ω * δ ω) ω =
      ⨆ K : ℕ, Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
        (fun ω => φ (S ω).toNNReal ω * δ ω) ω := by
    intro ω
    by_cases hω : ω ∈ ⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
    · rw [Set.indicator_of_mem hω]
      rcases mem_iUnion.mp hω with ⟨K₀, hK₀⟩
      apply le_antisymm
      · exact le_iSup_of_le K₀ (by rw [Set.indicator_of_mem hK₀])
      · exact iSup_le fun K => by
          by_cases hK : ω ∈ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
          · rw [Set.indicator_of_mem hK]
          · rw [Set.indicator_of_notMem hK]; exact bot_le
    · rw [Set.indicator_of_notMem hω]
      symm; refine iSup_eq_bot.mpr fun K =>
        Set.indicator_of_notMem (fun h => hω (mem_iUnion.mpr ⟨K, h⟩)) _
  simp_rw [heq_l]
  rw [lintegral_iSup hmeas_ind (fun K₁ K₂ hle ω => by
    by_cases h1 : ω ∈ {ω | S ω < ((K₁ + 1 : ℕ) : ℝ≥0∞)}
    · have h2 : ω ∈ {ω | S ω < ((K₂ + 1 : ℕ) : ℝ≥0∞)} := by
        change S ω < ((K₂ + 1 : ℕ) : ℝ≥0∞)
        exact lt_of_lt_of_le h1 (by exact_mod_cast Nat.add_le_add_right hle 1)
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h1]; exact bot_le)]
  refine iSup_le fun K => ?_
  rw [lintegral_indicator (measurableSet_lt_natCast hS (K + 1)), ← hU]
  exact hstep_K (K + 1) (Nat.succ_pos K)

/-- **Main Upper Bound Theorem (NO `hsuper` AND NO `hRN` hypothesis!):**
Proved directly from:
- the `P₀`-martingale property of `expMart Z (a₀ ϱ) ϱ` (from `hZincr`),
- the fixed-time change of measure `P₁(A) = ∫⁻_A exp(Z_t) ∂P₀` for `A ∈ ℱ t`,
- the independent exponential deadline `H ~ Exp(ϱ)` (same law under `P₀` and `P₁`),
- an `ℱ`-stopping time `S` and `δ ∈ [0, 1]` measurable at `S`.
Every admissible rule with `size(S, δ) ≤ α` satisfies `power(S, δ) ≤ α ^ (a₁ / a₀)`. -/
theorem frontier_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P0 P1 : Measure Ω} [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    {μH : Measure ℝ≥0} [SFinite μH]
    {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → ℝ}
    {α ϱ : ℝ} (hα : 0 < α) (hϱ : 0 < ϱ)
    (hsurv : ∀ s : ℝ≥0, μH (Set.Ioi s) = ENNReal.ofReal (Real.exp (-ϱ * (s : ℝ))))
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZmeas : ∀ s, Measurable[ℱ s] (Z s))
    (hP1 : ∀ (t : ℝ≥0) {A : Set Ω}, MeasurableSet[ℱ t] A →
      P1 A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z t ω)) ∂P0)
    (hM0 : PosMartingale P0 ℱ (expMart Z (a0 ϱ) ϱ))
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 => Z s ω))
    {S : Ω → ℝ≥0∞} (hS : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | S ω ≤ (t : ℝ≥0∞)})
    (hS_meas : Measurable S)
    {δ : Ω → ℝ≥0∞}
    (hδ_S : ∀ t : ℝ≥0, Measurable[ℱ t] (Set.indicator {ω | S ω ≤ (t : ℝ≥0∞)} δ))
    (hδ_meas : Measurable δ) (hδ_le1 : ∀ ω, δ ω ≤ 1)
    (hsize : ∫⁻ x : Ω × ℝ≥0, (if S x.1 < (x.2 : ℝ≥0∞) then δ x.1 else 0) ∂(P0.prod μH) ≤
             ENNReal.ofReal α) :
    ∫⁻ x : Ω × ℝ≥0, (if S x.1 < (x.2 : ℝ≥0∞) then δ x.1 else 0) ∂(P1.prod μH) ≤
      ENNReal.ofReal (α ^ (a1 ϱ / a0 ϱ)) := by
  rw [deadline_reduction P1 μH hsurv hS_meas hδ_meas]
  rw [deadline_reduction P0 μH hsurv hS_meas hδ_meas] at hsize
  have hM1 : PosMartingale P1 ℱ (expMart Z (a1 ϱ) ϱ) :=
    expMart_a1_isPosMartingale_P1 hZ0 hZmeas hP1 hM0
  have hcontM1 : ∀ ω, Continuous (fun s : ℝ≥0 => expMart Z (a1 ϱ) ϱ s ω) := fun ω => by
    unfold expMart
    exact ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp
        ((continuous_const.mul (hcont ω)).sub (continuous_const.mul NNReal.continuous_coe)))
  have hOS1 : ∫⁻ ω in {ω | S ω < ⊤}, expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω ∂P1 ≤ 1 :=
    optional_stopping_ineq hM1 hcontM1 hS
  have hRN_le : ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
        ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω ∂P1 ≤
      ENNReal.ofReal α :=
    le_trans (rn_inv_stopping_le hϱ hZmeas hcont hP1 hS hS_meas hδ_le1 hδ_S) hsize
  -- Pointwise inequality: exp(-ϱ s) * δ ≤ C * exp(a₁ z - ϱ s) + λ * exp(-ϱ s) * exp(-z) * δ
  have hpt : ∀ ω : Ω,
      ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω ≤
      ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω +
        ENNReal.ofReal (lagrangeMult α ϱ) *
          (ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
            ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω) := by
    intro ω
    let z := Z (S ω).toNNReal ω
    let s := ((S ω).toNNReal : ℝ)
    have hdom := le_trans (le_max_left _ _) (global_exp_dominance (α := α) hϱ z)
    have hdom1 : 1 ≤ coeffC α ϱ * Real.exp (a1 ϱ * z) + lagrangeMult α ϱ * Real.exp (-z) := by
      have h1 := mul_le_mul_of_nonneg_left (show Real.exp z ≤
          coeffC α ϱ * Real.exp (a0 ϱ * z) + lagrangeMult α ϱ by linarith) (Real.exp_nonneg (-z))
      have he1 : Real.exp (-z) * Real.exp z = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have he2 : Real.exp (-z) * Real.exp (a0 ϱ * z) = Real.exp (a1 ϱ * z) := by
        rw [← Real.exp_add]; congr 1
        rw [show a0 ϱ = a1 ϱ + 1 by linarith [a0_sub_a1 ϱ]]; ring
      linarith [h1, he1, show Real.exp (-z) *
          (coeffC α ϱ * Real.exp (a0 ϱ * z) + lagrangeMult α ϱ) =
          coeffC α ϱ * Real.exp (a1 ϱ * z) + lagrangeMult α ϱ * Real.exp (-z) by
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-z)) (coeffC α ϱ), mul_assoc, he2]; ring]
    have hmul_r : Real.exp (-ϱ * s) ≤
        coeffC α ϱ * Real.exp (a1 ϱ * z - ϱ * s) +
          lagrangeMult α ϱ * (Real.exp (-ϱ * s) * Real.exp (-z)) := by
      have h1 := mul_le_mul_of_nonneg_left hdom1 (Real.exp_nonneg (-ϱ * s))
      have heq : Real.exp (-ϱ * s) * Real.exp (a1 ϱ * z) = Real.exp (a1 ϱ * z - ϱ * s) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [h1, show Real.exp (-ϱ * s) *
          (coeffC α ϱ * Real.exp (a1 ϱ * z) + lagrangeMult α ϱ * Real.exp (-z)) =
          coeffC α ϱ * Real.exp (a1 ϱ * z - ϱ * s) +
            lagrangeMult α ϱ * (Real.exp (-ϱ * s) * Real.exp (-z)) by
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-ϱ * s)) (coeffC α ϱ), mul_assoc, heq]; ring]
    have hsum : ENNReal.ofReal (coeffC α ϱ * Real.exp (a1 ϱ * z - ϱ * s) +
          lagrangeMult α ϱ * (Real.exp (-ϱ * s) * Real.exp (-z))) =
        ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω +
          ENNReal.ofReal (lagrangeMult α ϱ) *
            (ENNReal.ofReal (Real.exp (-ϱ * s)) * ENNReal.ofReal (Real.exp (-z))) := by
      rw [ENNReal.ofReal_add (mul_nonneg (le_of_lt (coeffC_pos hϱ)) (Real.exp_nonneg _))
            (mul_nonneg (le_of_lt (lagrangeMult_pos hϱ)) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))),
          ENNReal.ofReal_mul (le_of_lt (coeffC_pos hϱ)),
          ENNReal.ofReal_mul (le_of_lt (lagrangeMult_pos hϱ)),
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
      rfl
    calc ENNReal.ofReal (Real.exp (-ϱ * s)) * δ ω
        ≤ (ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω +
            ENNReal.ofReal (lagrangeMult α ϱ) *
              (ENNReal.ofReal (Real.exp (-ϱ * s)) * ENNReal.ofReal (Real.exp (-z)))) * δ ω := by
          rw [← hsum]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hmul_r) (δ ω)
      _ = ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω * δ ω +
            ENNReal.ofReal (lagrangeMult α ϱ) *
              (ENNReal.ofReal (Real.exp (-ϱ * s)) * ENNReal.ofReal (Real.exp (-z)) * δ ω) := by
          rw [add_mul, mul_assoc (ENNReal.ofReal (lagrangeMult α ϱ))]
      _ ≤ ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω +
            ENNReal.ofReal (lagrangeMult α ϱ) *
              (ENNReal.ofReal (Real.exp (-ϱ * s)) * ENNReal.ofReal (Real.exp (-z)) * δ ω) := by
          refine add_le_add_left ?_ _
          calc ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω * δ ω
              ≤ ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω * 1 :=
                mul_le_mul_right (hδ_le1 ω) _
            _ = ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω := mul_one _
  have hterm1_ind_meas : Measurable (Set.indicator {ω | S ω < ⊤}
      (fun ω => ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω)) := by
    have hU : {ω | S ω < ⊤} = ⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hlt; obtain ⟨K, hK⟩ := exists_nat_gt (S ω).toNNReal
        exact ⟨K, by rw [← ENNReal.coe_toNNReal (ne_top_of_lt hlt)]
                     exact_mod_cast lt_trans hK (by exact_mod_cast Nat.lt_succ_self K)⟩
      · rintro ⟨K, hK⟩; exact lt_of_lt_of_le hK le_top
    have hmeas_K : ∀ K : ℕ, Measurable (Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
        (fun ω => expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω)) := by
      intro K
      have hKpos : 1 ≤ K + 1 := Nat.succ_pos K
      have hlim_eq : Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
            (fun ω => expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω) =
          fun ω => Filter.liminf (fun n => Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
            (fun ω => expMart Z (a1 ϱ) ϱ (dyadicGrid (K + 1) n (dyadicIdx S (K + 1) n ω)) ω) ω) atTop := by
        ext ω; by_cases hω : S ω < ((K + 1 : ℕ) : ℝ≥0∞)
        · simp only [Set.indicator_of_mem (show ω ∈ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
          exact (((hcontM1 ω).tendsto (S ω).toNNReal).comp (dyadicGrid_tendsto_of_lt hω)).liminf_eq.symm
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
          simp_rw [Set.indicator_of_notMem (show ω ∉ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)} from hω)]
          exact (liminf_const (0 : ℝ≥0∞)).symm
      rw [hlim_eq]
      refine Measurable.liminf fun n => Measurable.indicator ?_ (measurableSet_lt_natCast hS (K + 1))
      have hsum : (fun ω => expMart Z (a1 ϱ) ϱ (dyadicGrid (K + 1) n (dyadicIdx S (K + 1) n ω)) ω) =
          fun ω => ∑ k : Fin ((K + 1) * 2 ^ n + 1),
            Set.indicator {ω | dyadicIdx S (K + 1) n ω = k}
              (fun ω => expMart Z (a1 ϱ) ϱ (dyadicGrid (K + 1) n k) ω) ω := by
        ext ω; rw [Finset.sum_eq_single (dyadicIdx S (K + 1) n ω)]
        · simp
        · intro k _ hk; exact Set.indicator_of_notMem (fun hc => hk (Eq.symm hc)) _
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      exact Finset.measurable_sum _ fun k _ =>
        ((hM1.measurable_at _).mono (ℱ.le _) le_rfl).indicator (ℱ.le _ _ (dyadicIdx_meas hS hKpos n k))
    have hsup : Set.indicator {ω | S ω < ⊤}
          (fun ω => expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω) =
        fun ω => ⨆ K : ℕ, Set.indicator {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
          (fun ω => expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω) ω := by
      ext ω; rw [hU]
      by_cases hω : ω ∈ ⋃ K : ℕ, {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
      · rw [Set.indicator_of_mem hω]; rcases mem_iUnion.mp hω with ⟨K₀, hK₀⟩
        apply le_antisymm
        · exact le_iSup_of_le K₀ (by rw [Set.indicator_of_mem hK₀])
        · exact iSup_le fun K => by
            by_cases hK : ω ∈ {ω | S ω < ((K + 1 : ℕ) : ℝ≥0∞)}
            · rw [Set.indicator_of_mem hK]
            · rw [Set.indicator_of_notMem hK]; exact bot_le
      · rw [Set.indicator_of_notMem hω]; symm; exact iSup_eq_bot.mpr fun K =>
          Set.indicator_of_notMem (fun h => hω (mem_iUnion.mpr ⟨K, h⟩)) _
    have hmul_eq : Set.indicator {ω | S ω < ⊤}
          (fun ω => ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω) =
        fun ω => ENNReal.ofReal (coeffC α ϱ) *
          Set.indicator {ω | S ω < ⊤} (fun ω => expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω) ω := by
      ext ω; by_cases hω : S ω < ⊤ <;> simp [hω]
    rw [hmul_eq, hsup]
    exact measurable_const.mul (Measurable.iSup hmeas_K)
  have hterm1 : ∫⁻ ω in {ω | S ω < ⊤},
      ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω ∂P1 ≤
      ENNReal.ofReal (coeffC α ϱ) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (coeffC α ϱ) * ∫⁻ ω in {ω | S ω < ⊤}, expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω ∂P1
        ≤ ENNReal.ofReal (coeffC α ϱ) * 1 := mul_le_mul_right hOS1 _
      _ = ENNReal.ofReal (coeffC α ϱ) := mul_one _
  have hterm2 : ∫⁻ ω in {ω | S ω < ⊤},
      ENNReal.ofReal (lagrangeMult α ϱ) *
        (ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
          ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω) ∂P1 ≤
      ENNReal.ofReal (lagrangeMult α ϱ * α) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (le_of_lt (lagrangeMult_pos hϱ))]
    exact mul_le_mul_right hRN_le _
  have hS_lt_meas : MeasurableSet {ω | S ω < ⊤} := measurableSet_lt hS_meas measurable_const
  calc ∫⁻ ω in {ω | S ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) * δ ω ∂P1
      ≤ ∫⁻ ω in {ω | S ω < ⊤},
          (ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω +
            ENNReal.ofReal (lagrangeMult α ϱ) *
              (ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
                ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω)) ∂P1 :=
        lintegral_mono hpt
    _ = ∫⁻ ω in {ω | S ω < ⊤},
          ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω ∂P1 +
        ∫⁻ ω in {ω | S ω < ⊤},
          ENNReal.ofReal (lagrangeMult α ϱ) *
            (ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
              ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω) ∂P1 := by
        rw [← lintegral_indicator hS_lt_meas, ← lintegral_indicator hS_lt_meas,
            ← lintegral_indicator hS_lt_meas]
        have hadd_eq : Set.indicator {ω | S ω < ⊤}
              (fun ω => ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω +
                ENNReal.ofReal (lagrangeMult α ϱ) *
                  (ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
                    ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω)) =
            fun ω =>
              Set.indicator {ω | S ω < ⊤}
                (fun ω => ENNReal.ofReal (coeffC α ϱ) * expMart Z (a1 ϱ) ϱ (S ω).toNNReal ω) ω +
              Set.indicator {ω | S ω < ⊤}
                (fun ω => ENNReal.ofReal (lagrangeMult α ϱ) *
                  (ENNReal.ofReal (Real.exp (-ϱ * (S ω).toNNReal)) *
                    ENNReal.ofReal (Real.exp (-Z (S ω).toNNReal ω)) * δ ω)) ω := by
          ext ω; by_cases hω : S ω < ⊤ <;> simp [hω]
        rw [hadd_eq]
        exact lintegral_add_left hterm1_ind_meas _
    _ ≤ ENNReal.ofReal (coeffC α ϱ) + ENNReal.ofReal (lagrangeMult α ϱ * α) :=
        add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (coeffC α ϱ + lagrangeMult α ϱ * α) :=
        (ENNReal.ofReal_add (le_of_lt (coeffC_pos hϱ))
          (mul_nonneg (le_of_lt (lagrangeMult_pos hϱ)) (le_of_lt hα))).symm
    _ = ENNReal.ofReal (α ^ (a1 ϱ / a0 ϱ)) := by rw [frontier_const_eq hα hϱ]

/-- Stopped time `min (n, τ ω)` as an `ℝ≥0`-valued random variable (mapping `⊤` to `n`). -/
noncomputable def stopMin {Ω : Type*} (τ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  if τ ω ≤ (n : ℝ≥0∞) then (τ ω).toNNReal else (n : ℝ≥0)

/-- **Optional Stopping Equality for a Positive Continuous Martingale Bounded up to `τ`:**
For any fixed horizon `n : ℕ`, if `M s ω ≤ B` (`B < ⊤`) for all `s ≤ τ ω`, then
`∫⁻ ω, M (stopMin τ n ω) ω ∂P = 1`.
Proved from `optional_stopping_finite` + `mart_eq` + Markov + `min`-truncation +
Dominated Convergence on `M n` (no conditional expectation or uniform integrability
library needed). -/
theorem optional_stopping_bounded_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ≥0∞} (hM : PosMartingale P ℱ M)
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 => M s ω))
    {τ : Ω → ℝ≥0∞} (hτ : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | τ ω ≤ (t : ℝ≥0∞)})
    {B : ℝ≥0∞} (hB_ne_top : B ≠ ⊤)
    (hτ_bdd : ∀ (s : ℝ≥0) (ω : Ω), (s : ℝ≥0∞) ≤ τ ω → M s ω ≤ B)
    (n : ℕ) :
    ∫⁻ ω, M (stopMin τ n ω) ω ∂P = 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : ∀ ω, stopMin τ 0 ω = 0 := fun ω => by
      unfold stopMin; split_ifs with h
      · simp only [Nat.cast_zero, nonpos_iff_eq_zero] at h; simp [h]
      · simp
    simp_rw [h0, hM.zero_eq_one, lintegral_const, measure_univ, mul_one]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hle_tau : ∀ ω, ((stopMin τ n ω : ℝ≥0) : ℝ≥0∞) ≤ τ ω := by
    intro ω; unfold stopMin; split_ifs with hle
    · rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hle)]
    · exact le_of_lt (not_le.mp hle)
  have hstop_le_n : ∀ ω, stopMin τ n ω ≤ (n : ℝ≥0) := by
    intro ω; unfold stopMin; split_ifs with hle
    · rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hle)]
      exact hle
    · exact le_rfl
  have hbdd_stop : ∀ ω, M (stopMin τ n ω) ω ≤ B := fun ω => hτ_bdd _ ω (hle_tau ω)
  -- Dyadic time converges to stopMin τ n ω for ALL ω
  have hdyad_tendsto : ∀ ω,
      Tendsto (fun m => dyadicGrid n m (dyadicIdx τ n m ω)) atTop (nhds (stopMin τ n ω)) := by
    intro ω
    by_cases hlt : τ ω < (n : ℝ≥0∞)
    · have heq : stopMin τ n ω = (τ ω).toNNReal := by simp [stopMin, le_of_lt hlt]
      rw [heq]; exact dyadicGrid_tendsto_of_lt hlt
    · have hge : (n : ℝ≥0∞) ≤ τ ω := not_lt.mp hlt
      have heq : stopMin τ n ω = (n : ℝ≥0) := by
        unfold stopMin; split_ifs with hle
        · have heq' : τ ω = (n : ℝ≥0∞) := le_antisymm hle hge
          simp [heq']
        · rfl
      rw [heq]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ => ?_
      have hlast : dyadicIdx τ n m ω = Fin.last (n * 2 ^ m) := by
        unfold dyadicIdx
        by_cases hex : ∃ j : Fin (n * 2 ^ m + 1), τ ω ≤ (dyadicGrid n m j : ℝ≥0∞)
        · rw [dif_pos hex]
          let P : ℕ → Prop := fun j => ∃ hj : j < n * 2 ^ m + 1,
            τ ω ≤ (dyadicGrid n m ⟨j, hj⟩ : ℝ≥0∞)
          have hP : ∃ j, P j := ⟨hex.choose.val, hex.choose.isLt, hex.choose_spec⟩
          have hspec := @Nat.find_spec P (Classical.decPred P) hP
          apply Fin.ext; simp only [Fin.val_last]
          have hle_grid : (n : ℝ≥0∞) ≤ (dyadicGrid n m ⟨@Nat.find P (Classical.decPred P) hP, hspec.1⟩ : ℝ≥0∞) :=
            le_trans hge hspec.2
          have hle_nn : (n : ℝ≥0) ≤ dyadicGrid n m ⟨@Nat.find P (Classical.decPred P) hP, hspec.1⟩ := by
            exact_mod_cast hle_grid
          unfold dyadicGrid at hle_nn
          rw [le_div_iff₀ (by positivity)] at hle_nn
          have hval : n * 2 ^ m ≤ @Nat.find P (Classical.decPred P) hP := by
            exact_mod_cast hle_nn
          have := hspec.1; omega
        · rw [dif_neg hex]
      rw [hlast]; unfold dyadicGrid
      simp only [Fin.val_last, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel_right₀ _ (by positivity)
  have hmeas_dyad : ∀ m : ℕ,
      Measurable (fun ω => M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) := by
    intro m
    have heq : (fun ω => M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) =
        fun ω => ∑ k : Fin (n * 2 ^ m + 1),
          Set.indicator {ω | dyadicIdx τ n m ω = k} (fun ω => M (dyadicGrid n m k) ω) ω := by
      ext ω; rw [Finset.sum_eq_single (dyadicIdx τ n m ω)]
      · simp
      · intro k _ hk; exact Set.indicator_of_notMem (fun (hc : dyadicIdx τ n m ω = k) => hk hc.symm) _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Finset.measurable_sum _ fun k _ =>
      ((hM.measurable_at _).mono (ℱ.le _) le_rfl).indicator (ℱ.le _ _ (dyadicIdx_meas hτ hn1 m k))
  have hmeas_stop : Measurable (fun ω => M (stopMin τ n ω) ω) := by
    have hlim : (fun ω => M (stopMin τ n ω) ω) =
        fun ω => Filter.liminf (fun m => M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) atTop := by
      ext ω
      exact (((hcont ω).tendsto (stopMin τ n ω)).comp (hdyad_tendsto ω)).liminf_eq.symm
    rw [hlim]; exact Measurable.liminf hmeas_dyad
  -- Upper bound: ∫⁻ M (stopMin τ n) ≤ 1 by Fatou
  have hle1 : ∫⁻ ω, M (stopMin τ n ω) ω ∂P ≤ 1 := by
    have hlim : ∀ ω, M (stopMin τ n ω) ω =
        Filter.liminf (fun m => M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) atTop := fun ω =>
      (((hcont ω).tendsto (stopMin τ n ω)).comp (hdyad_tendsto ω)).liminf_eq.symm
    calc ∫⁻ ω, M (stopMin τ n ω) ω ∂P
        = ∫⁻ ω, Filter.liminf (fun m => M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) atTop ∂P :=
          lintegral_congr hlim
      _ ≤ Filter.liminf (fun m => ∫⁻ ω, M (dyadicGrid n m (dyadicIdx τ n m ω)) ω ∂P) atTop :=
          lintegral_liminf_le hmeas_dyad
      _ = 1 := by
          have hconst : ∀ m, ∫⁻ ω, M (dyadicGrid n m (dyadicIdx τ n m ω)) ω ∂P = 1 :=
            fun m => optional_stopping_finite hM (dyadicGrid n m) (dyadicGrid_mono n m)
              (dyadicIdx τ n m) (fun k => dyadicIdx_meas hτ hn1 m k)
          simp_rw [hconst]; exact liminf_const 1
  -- Lower bound: 1 ≤ ∫⁻ M (stopMin τ n) via truncation + mart_eq + DCT on M n
  have hMn_one : ∫⁻ ω, M (n : ℝ≥0) ω ∂P = 1 := by
    have h := hM.mart_eq (show (0 : ℝ≥0) ≤ (n : ℝ≥0) from bot_le) MeasurableSet.univ
    simp [Measure.restrict_univ, hM.zero_eq_one] at h; exact h
  have hMn_meas : Measurable (M (n : ℝ≥0)) := (hM.measurable_at (n : ℝ≥0)).mono (ℱ.le _) le_rfl
  have hgrid_le_n : ∀ m (k : Fin (n * 2 ^ m + 1)), dyadicGrid n m k ≤ (n : ℝ≥0) := by
    intro m k; unfold dyadicGrid
    rw [div_le_iff₀ (by positivity)]
    have hk : k.val ≤ n * 2 ^ m := Nat.le_of_lt_succ k.isLt
    have hk' : (k.val : ℝ≥0) ≤ (n * 2 ^ m : ℕ) := by exact_mod_cast hk
    simpa [Nat.cast_mul, Nat.cast_pow] using hk'
  have hlower_LR : ∀ (R L : ℝ≥0∞), B ≤ R → R ≠ ⊤ → L ≠ ⊤ →
      1 ≤ ∫⁻ ω, M (stopMin τ n ω) ω ∂P +
          L * R⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P := by
    intro R L hBR hR_top hL_top
    have htrunc_lim : Tendsto
        (fun m => ∫⁻ ω, min (M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) R ∂P) atTop
        (nhds (∫⁻ ω, M (stopMin τ n ω) ω ∂P)) := by
      have htend := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => R)
        (fun m => (hmeas_dyad m).min measurable_const)
        (fun m => Filter.Eventually.of_forall fun ω => min_le_right _ _)
        (by rw [lintegral_const, measure_univ, mul_one]; exact hR_top)
        (Filter.Eventually.of_forall fun ω => by
          have ht : Tendsto (fun m => M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) atTop
              (nhds (M (stopMin τ n ω) ω)) :=
            ((hcont ω).tendsto (stopMin τ n ω)).comp (hdyad_tendsto ω)
          have hmin_eq : min (M (stopMin τ n ω) ω) R = M (stopMin τ n ω) ω :=
            min_eq_left (le_trans (hbdd_stop ω) hBR)
          exact hmin_eq ▸ ht.min tendsto_const_nhds)
      exact htend
    have hstep_m : ∀ m : ℕ,
        1 ≤ ∫⁻ ω, min (M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) R ∂P +
            L * R⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P := by
      intro m
      let σ : Ω → ℝ≥0 := fun ω => dyadicGrid n m (dyadicIdx τ n m ω)
      let A : Set Ω := {ω | R < M (σ ω) ω}
      have hA_meas : MeasurableSet A := measurableSet_lt measurable_const (hmeas_dyad m)
      have hsplit : ∫⁻ ω, M (σ ω) ω ∂P ≤
          ∫⁻ ω, min (M (σ ω) ω) R ∂P + ∫⁻ ω in A, M (σ ω) ω ∂P := by
        rw [← lintegral_indicator hA_meas, ← lintegral_add_left ((hmeas_dyad m).min measurable_const)]
        refine lintegral_mono fun ω => ?_
        by_cases hω : R < M (σ ω) ω
        · have hm : ω ∈ A := hω
          rw [Set.indicator_of_mem hm, min_eq_right (le_of_lt hω)]
          exact le_add_self
        · have hm : ω ∉ A := hω
          rw [Set.indicator_of_notMem hm, add_zero, min_eq_left (not_lt.mp hω)]
      have hmart_tail : ∫⁻ ω in A, M (σ ω) ω ∂P = ∫⁻ ω in A, M (n : ℝ≥0) ω ∂P := by
        let Ak : Fin (n * 2 ^ m + 1) → Set Ω := fun k =>
          {ω | R < M (dyadicGrid n m k) ω} ∩ {ω | dyadicIdx τ n m ω = k}
        have hAk_filt : ∀ k, MeasurableSet[ℱ (dyadicGrid n m k)] (Ak k) := fun k =>
          (measurableSet_lt measurable_const (hM.measurable_at _)).inter
            (dyadicIdx_meas hτ hn1 m k)
        have hpart : ∀ (f : Ω → ℝ≥0∞) ω,
            A.indicator f ω = ∑ k : Fin (n * 2 ^ m + 1), (Ak k).indicator f ω := by
          intro f ω
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (dyadicIdx τ n m ω)]
            · have hmem : ω ∈ Ak (dyadicIdx τ n m ω) := ⟨hω, rfl⟩
              rw [Set.indicator_of_mem hmem]
            · intro k _ hk; exact Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => hk hc.2.symm) _
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Set.indicator_of_notMem hω]; symm
            refine Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun (hc : ω ∈ Ak k) => ?_) _
            apply hω; change R < M (dyadicGrid n m (dyadicIdx τ n m ω)) ω
            rw [hc.2]; exact hc.1
        rw [← lintegral_indicator hA_meas, ← lintegral_indicator hA_meas]
        simp_rw [hpart (fun ω => M (σ ω) ω), hpart (M (n : ℝ≥0))]
        rw [lintegral_finset_sum_meas P _ _ fun k _ => (hmeas_dyad m).indicator (ℱ.le _ _ (hAk_filt k)),
            lintegral_finset_sum_meas P _ _ fun k _ => hMn_meas.indicator (ℱ.le _ _ (hAk_filt k))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_indicator (ℱ.le _ _ (hAk_filt k)), lintegral_indicator (ℱ.le _ _ (hAk_filt k))]
        have heq_k : ∫⁻ ω in Ak k, M (σ ω) ω ∂P = ∫⁻ ω in Ak k, M (dyadicGrid n m k) ω ∂P :=
          setLIntegral_congr_fun (ℱ.le _ _ (hAk_filt k)) fun ω (hω : ω ∈ Ak k) => by dsimp [σ]; rw [hω.2]
        rw [heq_k]
        exact (hM.mart_eq (hgrid_le_n m k) (hAk_filt k)).symm
      have hmarkov : P A ≤ R⁻¹ := by
        have h1 : R * P A ≤ ∫⁻ ω, M (σ ω) ω ∂P := by
          calc R * P A = ∫⁻ _ in A, R ∂P := (setLIntegral_const A R).symm
            _ ≤ ∫⁻ ω in A, M (σ ω) ω ∂P :=
                setLIntegral_mono_ae (hmeas_dyad m).aemeasurable
                  (Filter.Eventually.of_forall fun ω hω => le_of_lt hω)
            _ ≤ ∫⁻ ω, M (σ ω) ω ∂P := setLIntegral_le_lintegral _ _
        have hOS_m : ∫⁻ ω, M (σ ω) ω ∂P = 1 :=
          optional_stopping_finite hM (dyadicGrid n m) (dyadicGrid_mono n m)
            (dyadicIdx τ n m) (fun k => dyadicIdx_meas hτ hn1 m k)
        rw [hOS_m] at h1
        by_cases hR0 : R = 0
        · simp [hR0]
        · calc P A = R⁻¹ * (R * P A) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hR0 hR_top, one_mul]
            _ ≤ R⁻¹ * 1 := mul_le_mul_right h1 _
            _ = R⁻¹ := mul_one _
      have htail_bd : ∫⁻ ω in A, M (n : ℝ≥0) ω ∂P ≤
          L * R⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P := by
        have hpt : ∀ ω, A.indicator (M (n : ℝ≥0)) ω ≤
            A.indicator (fun _ => L) ω + {ω | L < M (n : ℝ≥0) ω}.indicator (M (n : ℝ≥0)) ω := by
          intro ω
          by_cases hωA : ω ∈ A
          · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA]
            by_cases hωL : L < M (n : ℝ≥0) ω
            · rw [Set.indicator_of_mem (show ω ∈ {ω | L < M (n : ℝ≥0) ω} from hωL)]; exact le_add_self
            · rw [Set.indicator_of_notMem (show ω ∉ {ω | L < M (n : ℝ≥0) ω} from hωL), add_zero]
              exact not_lt.mp hωL
          · rw [Set.indicator_of_notMem hωA]; exact bot_le
        calc ∫⁻ ω in A, M (n : ℝ≥0) ω ∂P
            = ∫⁻ ω, A.indicator (M (n : ℝ≥0)) ω ∂P := (lintegral_indicator hA_meas _).symm
          _ ≤ ∫⁻ ω, (A.indicator (fun _ => L) ω +
                {ω | L < M (n : ℝ≥0) ω}.indicator (M (n : ℝ≥0)) ω) ∂P := lintegral_mono hpt
          _ = ∫⁻ ω, A.indicator (fun _ => L) ω ∂P +
                ∫⁻ ω, {ω | L < M (n : ℝ≥0) ω}.indicator (M (n : ℝ≥0)) ω ∂P :=
              lintegral_add_left (measurable_const.indicator hA_meas) _
          _ = L * P A + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P := by
              rw [lintegral_indicator hA_meas, setLIntegral_const,
                  lintegral_indicator (measurableSet_lt measurable_const hMn_meas)]
          _ ≤ L * R⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P :=
              add_le_add (mul_le_mul_right hmarkov L) le_rfl
      have hOS_m : ∫⁻ ω, M (σ ω) ω ∂P = 1 :=
        optional_stopping_finite hM (dyadicGrid n m) (dyadicGrid_mono n m)
          (dyadicIdx τ n m) (fun k => dyadicIdx_meas hτ hn1 m k)
      calc (1 : ℝ≥0∞) = ∫⁻ ω, M (σ ω) ω ∂P := hOS_m.symm
        _ ≤ ∫⁻ ω, min (M (σ ω) ω) R ∂P + ∫⁻ ω in A, M (σ ω) ω ∂P := hsplit
        _ = ∫⁻ ω, min (M (σ ω) ω) R ∂P + ∫⁻ ω in A, M (n : ℝ≥0) ω ∂P := by rw [hmart_tail]
        _ ≤ ∫⁻ ω, min (M (σ ω) ω) R ∂P +
              (L * R⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P) :=
            add_le_add le_rfl htail_bd
        _ = ∫⁻ ω, min (M (σ ω) ω) R ∂P + L * R⁻¹ +
              ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P := by rw [add_assoc]
    have hRHS_lim : Tendsto
        (fun m => ∫⁻ ω, min (M (dyadicGrid n m (dyadicIdx τ n m ω)) ω) R ∂P +
          L * R⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P) atTop
        (nhds (∫⁻ ω, M (stopMin τ n ω) ω ∂P +
          L * R⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P)) :=
      (htrunc_lim.add tendsto_const_nhds).add tendsto_const_nhds
    exact ge_of_tendsto hRHS_lim (Filter.Eventually.of_forall hstep_m)
  -- Let R → ∞ for fixed L
  have hlower_L : ∀ L : ℝ≥0∞, L ≠ ⊤ →
      1 ≤ ∫⁻ ω, M (stopMin τ n ω) ω ∂P + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P := by
    intro L hL_top
    have hR_seq : ∀ k : ℕ, 1 ≤ ∫⁻ ω, M (stopMin τ n ω) ω ∂P +
        L * (B + (k : ℝ≥0∞))⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P :=
      fun k => hlower_LR (B + (k : ℝ≥0∞)) L le_self_add
        (ENNReal.add_ne_top.mpr ⟨hB_ne_top, ENNReal.natCast_ne_top k⟩) hL_top
    have hinv_zero : Tendsto (fun k : ℕ => L * (B + (k : ℝ≥0∞))⁻¹) atTop (nhds 0) := by
      have htop : Tendsto (fun k : ℕ => B + (k : ℝ≥0∞)) atTop (nhds ⊤) := by
        have hk : Tendsto (fun k : ℕ => (k : ℝ≥0∞)) atTop (nhds ⊤) :=
          ENNReal.tendsto_nat_nhds_top
        simpa using hk.const_add B
      have hinv : Tendsto (fun k : ℕ => (B + (k : ℝ≥0∞))⁻¹) atTop (nhds 0) := by
        rw [ENNReal.tendsto_nhds_zero]
        intro ε hε
        by_cases hε_top : ε = ⊤
        · exact Filter.Eventually.of_forall fun _ => hε_top ▸ le_top
        · obtain ⟨N, hN⟩ := exists_nat_ge (ε⁻¹).toNNReal
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          have hεinv_ne : ε⁻¹ ≠ ⊤ := by simp [ne_of_gt hε]
          have hle_k : ε⁻¹ ≤ (k : ℝ≥0∞) := by
            rw [← ENNReal.coe_toNNReal hεinv_ne]
            exact_mod_cast le_trans hN (by exact_mod_cast hk)
          calc (B + (k : ℝ≥0∞))⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_add_self
            _ ≤ (ε⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr hle_k
            _ = ε := inv_inv ε
      simpa using ENNReal.Tendsto.const_mul hinv (Or.inr hL_top)
    have hlim : Tendsto
        (fun k : ℕ => ∫⁻ ω, M (stopMin τ n ω) ω ∂P +
          L * (B + (k : ℝ≥0∞))⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P) atTop
        (nhds (∫⁻ ω, M (stopMin τ n ω) ω ∂P +
          ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P)) := by
      have h1 : Tendsto
          (fun k : ℕ => ∫⁻ ω, M (stopMin τ n ω) ω ∂P +
            L * (B + (k : ℝ≥0∞))⁻¹ + ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P) atTop
          (nhds (∫⁻ ω, M (stopMin τ n ω) ω ∂P + 0 +
            ∫⁻ ω in {ω | L < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P)) :=
        (tendsto_const_nhds.add hinv_zero).add tendsto_const_nhds
      simpa [add_zero] using h1
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hR_seq)
  -- Let L → ∞ by Dominated Convergence on M n
  have htail_zero : Tendsto
      (fun k : ℕ => ∫⁻ ω in {ω | (k : ℝ≥0∞) < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P) atTop (nhds 0) := by
    have hMn_ae_lt_top : ∀ᵐ ω ∂P, M (n : ℝ≥0) ω < ⊤ := by
      have hne : ∫⁻ ω, M (n : ℝ≥0) ω ∂P ≠ ⊤ := by rw [hMn_one]; exact ENNReal.one_ne_top
      exact ae_lt_top hMn_meas hne
    have h1 := tendsto_lintegral_of_dominated_convergence (M (n : ℝ≥0))
      (fun k => hMn_meas.indicator (measurableSet_lt measurable_const hMn_meas))
      (fun k => Filter.Eventually.of_forall fun ω => Set.indicator_le_self _ _ ω)
      (by rw [hMn_one]; exact ENNReal.one_ne_top)
      (hMn_ae_lt_top.mono fun ω hω => by
        obtain ⟨N, hN⟩ := exists_nat_ge (M (n : ℝ≥0) ω).toNNReal
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
        have hnot : ¬ (k : ℝ≥0∞) < M (n : ℝ≥0) ω := by
          rw [← ENNReal.coe_toNNReal (ne_top_of_lt hω)]
          exact not_lt.mpr (by exact_mod_cast le_trans hN (by exact_mod_cast hk))
        exact Set.indicator_of_notMem hnot _)
    have heq : ∀ k : ℕ,
        ∫⁻ ω, Set.indicator {ω | (k : ℝ≥0∞) < M (n : ℝ≥0) ω} (M (n : ℝ≥0)) ω ∂P =
        ∫⁻ ω in {ω | (k : ℝ≥0∞) < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P :=
      fun k => lintegral_indicator (measurableSet_lt measurable_const hMn_meas) _
    simpa [heq] using h1
  have hge1 : 1 ≤ ∫⁻ ω, M (stopMin τ n ω) ω ∂P := by
    have hlim : Tendsto
        (fun k : ℕ => ∫⁻ ω, M (stopMin τ n ω) ω ∂P +
          ∫⁻ ω in {ω | (k : ℝ≥0∞) < M (n : ℝ≥0) ω}, M (n : ℝ≥0) ω ∂P) atTop
        (nhds (∫⁻ ω, M (stopMin τ n ω) ω ∂P)) := by
      simpa [add_zero] using tendsto_const_nhds.add htail_zero
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun k =>
      hlower_L (k : ℝ≥0∞) (ENNReal.natCast_ne_top k))
  exact le_antisymm hle1 hge1

/-- **Exact Laplace Transform of the First-Passage Time (NO `hstop_eq` hypothesis!):**
Proved directly from `optional_stopping_bounded_eq` and Dominated Convergence. -/
theorem threshold_laplace_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → ℝ} {a ϱ h : ℝ} (ha : 0 < a) (hϱ : 0 < ϱ)
    (hM : PosMartingale P ℱ (expMart Z a ϱ))
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 => Z s ω))
    {τ : Ω → ℝ≥0∞} (hτ : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | τ ω ≤ (t : ℝ≥0∞)})
    (hτ_meas : Measurable τ)
    (hle_h : ∀ (s : ℝ≥0) (ω : Ω), (s : ℝ≥0∞) ≤ τ ω → Z s ω ≤ h)
    (heq_h : ∀ ω : Ω, τ ω < ⊤ → Z (τ ω).toNNReal ω = h) :
    ∫⁻ ω in {ω | τ ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (τ ω).toNNReal)) ∂P =
      ENNReal.ofReal (Real.exp (-a * h)) := by
  have hcontM : ∀ ω, Continuous (fun s : ℝ≥0 => expMart Z a ϱ s ω) := fun ω => by
    unfold expMart
    exact ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp
        ((continuous_const.mul (hcont ω)).sub (continuous_const.mul NNReal.continuous_coe)))
  have hle_tau : ∀ (n : ℕ) (ω : Ω), ((stopMin τ n ω : ℝ≥0) : ℝ≥0∞) ≤ τ ω := by
    intro n ω; unfold stopMin; split_ifs with hle
    · rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hle)]
    · exact le_of_lt (not_le.mp hle)
  have hbdd_at : ∀ (s : ℝ≥0) (ω : Ω), (s : ℝ≥0∞) ≤ τ ω →
      expMart Z a ϱ s ω ≤ ENNReal.ofReal (Real.exp (a * h)) := by
    intro s ω hs; unfold expMart
    apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    have hz := hle_h s ω hs
    have hnn : 0 ≤ ϱ * (s : ℝ) := by positivity
    nlinarith
  have hstop_eq : ∀ n : ℕ, ∫⁻ ω, expMart Z a ϱ (stopMin τ n ω) ω ∂P = 1 :=
    fun n => optional_stopping_bounded_eq hM hcontM hτ ENNReal.ofReal_ne_top hbdd_at n
  have hstop_meas : ∀ n : ℕ, Measurable (fun ω => expMart Z a ϱ (stopMin τ n ω) ω) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : ∀ ω, expMart Z a ϱ (stopMin τ 0 ω) ω = 1 := fun ω => by
        have : stopMin τ 0 ω = 0 := by
          unfold stopMin; split_ifs with h
          · simp only [Nat.cast_zero, nonpos_iff_eq_zero] at h; simp [h]
          · simp
        rw [this]; exact hM.zero_eq_one ω
      simp_rw [h0]; exact measurable_const
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hdyad_t : ∀ ω, Tendsto (fun m => dyadicGrid n m (dyadicIdx τ n m ω))
        atTop (nhds (stopMin τ n ω)) := by
      intro ω
      by_cases hlt : τ ω < (n : ℝ≥0∞)
      · have heq : stopMin τ n ω = (τ ω).toNNReal := by simp [stopMin, le_of_lt hlt]
        rw [heq]; exact dyadicGrid_tendsto_of_lt hlt
      · have hge : (n : ℝ≥0∞) ≤ τ ω := not_lt.mp hlt
        have heq : stopMin τ n ω = (n : ℝ≥0) := by
          unfold stopMin; split_ifs with hle
          · simp [le_antisymm hle hge]
          · rfl
        rw [heq]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ => ?_
        have hlast : dyadicIdx τ n m ω = Fin.last (n * 2 ^ m) := by
          unfold dyadicIdx
          by_cases hex : ∃ j : Fin (n * 2 ^ m + 1), τ ω ≤ (dyadicGrid n m j : ℝ≥0∞)
          · rw [dif_pos hex]
            let P : ℕ → Prop := fun j => ∃ hj : j < n * 2 ^ m + 1,
              τ ω ≤ (dyadicGrid n m ⟨j, hj⟩ : ℝ≥0∞)
            have hP : ∃ j, P j := ⟨hex.choose.val, hex.choose.isLt, hex.choose_spec⟩
            have hspec := @Nat.find_spec P (Classical.decPred P) hP
            apply Fin.ext; simp only [Fin.val_last]
            have hle_nn : (n : ℝ≥0) ≤
                dyadicGrid n m ⟨@Nat.find P (Classical.decPred P) hP, hspec.1⟩ := by
              exact_mod_cast le_trans hge hspec.2
            unfold dyadicGrid at hle_nn
            rw [le_div_iff₀ (by positivity)] at hle_nn
            have hval : n * 2 ^ m ≤ @Nat.find P (Classical.decPred P) hP := by
              exact_mod_cast hle_nn
            have := hspec.1; omega
          · rw [dif_neg hex]
        rw [hlast]; unfold dyadicGrid
        simp only [Fin.val_last, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_div_cancel_right₀ _ (by positivity)
    have hlim : (fun ω => expMart Z a ϱ (stopMin τ n ω) ω) =
        fun ω => Filter.liminf
          (fun m => expMart Z a ϱ (dyadicGrid n m (dyadicIdx τ n m ω)) ω) atTop := by
      ext ω; exact (((hcontM ω).tendsto (stopMin τ n ω)).comp (hdyad_t ω)).liminf_eq.symm
    rw [hlim]; refine Measurable.liminf fun m => ?_
    have hsum : (fun ω => expMart Z a ϱ (dyadicGrid n m (dyadicIdx τ n m ω)) ω) =
        fun ω => ∑ k : Fin (n * 2 ^ m + 1),
          Set.indicator {ω | dyadicIdx τ n m ω = k}
            (fun ω => expMart Z a ϱ (dyadicGrid n m k) ω) ω := by
      ext ω; rw [Finset.sum_eq_single (dyadicIdx τ n m ω)]
      · simp
      · intro k _ hk; exact Set.indicator_of_notMem (fun (hc : dyadicIdx τ n m ω = k) => hk hc.symm) _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact Finset.measurable_sum _ fun k _ =>
      ((hM.measurable_at _).mono (ℱ.le _) le_rfl).indicator (ℱ.le _ _ (dyadicIdx_meas hτ hn1 m k))
  have hbdd : ∀ (n : ℕ) (ω : Ω),
      expMart Z a ϱ (stopMin τ n ω) ω ≤ ENNReal.ofReal (Real.exp (a * h)) :=
    fun n ω => hbdd_at _ ω (hle_tau n ω)
  have hlim : ∀ ω : Ω,
      Tendsto (fun n : ℕ => expMart Z a ϱ (stopMin τ n ω) ω) atTop
        (nhds (Set.indicator {ω | τ ω < ⊤}
          (fun ω => ENNReal.ofReal (Real.exp (a * h - ϱ * (τ ω).toNNReal))) ω)) := by
    intro ω
    by_cases hω : τ ω < ⊤
    · simp only [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hω)]
      obtain ⟨N, hN⟩ := exists_nat_ge (τ ω).toNNReal
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hle_n : τ ω ≤ (n : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal (ne_top_of_lt hω)]
        exact_mod_cast le_trans hN (by exact_mod_cast hn)
      simp only [stopMin, hle_n, ↓reduceIte, expMart, heq_h ω hω]
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω | τ ω < ⊤} from hω)]
      have htop : τ ω = ⊤ := eq_top_iff.mpr (not_lt.mp hω)
      have hupper : ∀ n : ℕ,
          expMart Z a ϱ (stopMin τ n ω) ω ≤ ENNReal.ofReal (Real.exp (a * h - ϱ * (n : ℝ))) := by
        intro n
        have hsn : stopMin τ n ω = (n : ℝ≥0) := by simp [stopMin, htop]
        rw [hsn]; unfold expMart
        apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
        have hz := hle_h (n : ℝ≥0) ω (by simp [htop])
        have hcast : ((n : ℝ≥0) : ℝ) = (n : ℝ) := by norm_cast
        rw [hcast]
        nlinarith
      have hzero : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (a * h - ϱ * (n : ℝ))))
          atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        refine Real.tendsto_exp_atBot.comp ?_
        have h1 : Tendsto (fun n : ℕ => ϱ * (n : ℝ)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop hϱ tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ => -(ϱ * (n : ℝ)) + a * h) atTop atBot :=
          tendsto_atBot_add_const_right _ (a * h) (tendsto_neg_atTop_atBot.comp h1)
        exact h2.congr fun n => by ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun _ => bot_le) hupper
  have hconv : ∫⁻ ω, Set.indicator {ω | τ ω < ⊤}
        (fun ω => ENNReal.ofReal (Real.exp (a * h - ϱ * (τ ω).toNNReal))) ω ∂P = 1 := by
    have htend := tendsto_lintegral_of_dominated_convergence
      (fun _ => ENNReal.ofReal (Real.exp (a * h)))
      hstop_meas (fun n => Filter.Eventually.of_forall (hbdd n))
      (by
        rw [lintegral_const, measure_univ (μ := P), mul_one]
        exact ENNReal.ofReal_ne_top)
      (Filter.Eventually.of_forall hlim)
    have hconst : Tendsto (fun n : ℕ => ∫⁻ ω, expMart Z a ϱ (stopMin τ n ω) ω ∂P)
        atTop (nhds 1) := by simp_rw [hstop_eq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend hconst
  rw [lintegral_indicator (measurableSet_lt hτ_meas measurable_const)] at hconv
  have hfac : ∀ ω, ENNReal.ofReal (Real.exp (a * h - ϱ * (τ ω).toNNReal)) =
      ENNReal.ofReal (Real.exp (a * h)) * ENNReal.ofReal (Real.exp (-ϱ * (τ ω).toNNReal)) := by
    intro ω; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  simp_rw [hfac] at hconv
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hconv
  have hpos : ENNReal.ofReal (Real.exp (a * h)) ≠ 0 := by simp [Real.exp_pos]
  have hne_top : ENNReal.ofReal (Real.exp (a * h)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ ω in {ω | τ ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (τ ω).toNNReal)) ∂P
      = (ENNReal.ofReal (Real.exp (a * h)))⁻¹ *
          (ENNReal.ofReal (Real.exp (a * h)) *
            ∫⁻ ω in {ω | τ ω < ⊤}, ENNReal.ofReal (Real.exp (-ϱ * (τ ω).toNNReal)) ∂P) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hne_top, one_mul]
    _ = (ENNReal.ofReal (Real.exp (a * h)))⁻¹ * 1 := by rw [hconv]
    _ = ENNReal.ofReal (Real.exp (-a * h)) := by
        rw [mul_one, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
        congr 2; ring

/-- **Joining Theorem: Optimal Exponential-Deadline Certification Frontier.**
Under a single list of model hypotheses (Brownian LLR increment Laplace transform `hZincr`,
continuous paths `hcont`, fixed-time change of measure `hP1`, independent exponential
deadline `H ~ Exp(ϱ)` with survival function `hsurv`, and the first-passage time `τ_h` to
`h = thresh α ϱ`):
1. **Upper bound:** Every admissible rule `(S, δ)` (`S` an `ℱ`-stopping time, `δ ∈ [0, 1]`
   measurable at `S`) with `size(S, δ) ≤ α` has `power(S, δ) ≤ α ^ (a₁ / a₀)`.
2. **Attainment:** The constant-threshold rule `(τ_h, 1)` has `size = α` and
   `power = α ^ (a₁ / a₀)`. -/
theorem exponential_deadline_frontier {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P0 P1 : Measure Ω} [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    {μH : Measure ℝ≥0} [SFinite μH]
    {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → ℝ}
    {α ϱ : ℝ} (hα : 0 < α) (hϱ : 0 < ϱ)
    (hsurv : ∀ s : ℝ≥0, μH (Set.Ioi s) = ENNReal.ofReal (Real.exp (-ϱ * (s : ℝ))))
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZmeas : ∀ s, Measurable[ℱ s] (Z s))
    (hcont : ∀ ω, Continuous (fun s : ℝ≥0 => Z s ω))
    (hZincr : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (a0 ϱ * (Z t ω - Z s ω))) *
          expMart Z (a0 ϱ) ϱ s ω ∂P0 =
      ENNReal.ofReal (Real.exp (ϱ * ((t : ℝ) - (s : ℝ)))) *
          ∫⁻ ω in A, expMart Z (a0 ϱ) ϱ s ω ∂P0)
    (hP1 : ∀ (t : ℝ≥0) {A : Set Ω}, MeasurableSet[ℱ t] A →
      P1 A = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z t ω)) ∂P0)
    {τ : Ω → ℝ≥0∞} (hτ : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | τ ω ≤ (t : ℝ≥0∞)})
    (hτ_meas : Measurable τ)
    (hle_h : ∀ (s : ℝ≥0) (ω : Ω), (s : ℝ≥0∞) ≤ τ ω → Z s ω ≤ thresh α ϱ)
    (heq_h : ∀ ω : Ω, τ ω < ⊤ → Z (τ ω).toNNReal ω = thresh α ϱ) :
    (∀ (S : Ω → ℝ≥0∞) (_ : ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω | S ω ≤ (t : ℝ≥0∞)})
       (_ : Measurable S) (δ : Ω → ℝ≥0∞)
       (_ : ∀ t : ℝ≥0, Measurable[ℱ t] (Set.indicator {ω | S ω ≤ (t : ℝ≥0∞)} δ))
       (_ : Measurable δ) (_ : ∀ ω, δ ω ≤ 1),
       ∫⁻ x : Ω × ℝ≥0, (if S x.1 < (x.2 : ℝ≥0∞) then δ x.1 else 0) ∂(P0.prod μH) ≤
         ENNReal.ofReal α →
       ∫⁻ x : Ω × ℝ≥0, (if S x.1 < (x.2 : ℝ≥0∞) then δ x.1 else 0) ∂(P1.prod μH) ≤
         ENNReal.ofReal (α ^ (a1 ϱ / a0 ϱ))) ∧
    (∫⁻ x : Ω × ℝ≥0, (if τ x.1 < (x.2 : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂(P0.prod μH) =
       ENNReal.ofReal α) ∧
    (∫⁻ x : Ω × ℝ≥0, (if τ x.1 < (x.2 : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) ∂(P1.prod μH) =
       ENNReal.ofReal (α ^ (a1 ϱ / a0 ϱ))) := by
  have hM0 : PosMartingale P0 ℱ (expMart Z (a0 ϱ) ϱ) :=
    expMart_isPosMartingale P0 ℱ Z (a0 ϱ) ϱ hZ0 hZmeas hZincr
  have hM1 : PosMartingale P1 ℱ (expMart Z (a1 ϱ) ϱ) :=
    expMart_a1_isPosMartingale_P1 hZ0 hZmeas hP1 hM0
  refine ⟨?_, ?_, ?_⟩
  · intro S hS hS_meas δ hδ_S hδ_meas hδ_le1 hsize
    exact frontier_upper_bound hα hϱ hsurv hZ0 hZmeas hP1 hM0 hcont hS hS_meas hδ_S hδ_meas hδ_le1 hsize
  · rw [deadline_reduction P0 μH hsurv hτ_meas measurable_const]
    simp_rw [mul_one]
    rw [threshold_laplace_eq (a0_pos hϱ) hϱ hM0 hcont hτ hτ_meas hle_h heq_h, size_eq_alpha hα hϱ]
  · rw [deadline_reduction P1 μH hsurv hτ_meas measurable_const]
    simp_rw [mul_one]
    rw [threshold_laplace_eq (a1_pos hϱ) hϱ hM1 hcont hτ hτ_meas hle_h heq_h, power_eq_rpow hα]

/-! ## Part 4: Discrete-Time Auxiliary Upper Bound (Binary Walk, Geometric Deadline) -/

/-- A discrete-time randomized stopping-decision rule on a binary likelihood-ratio walk
    with geometric survival factor `s ∈ (0, 1)`. -/
structure DiscreteRule where
  δ : ℕ → ℤ → ℝ
  mem_Icc : ∀ n k, 0 ≤ δ n k ∧ δ n k ≤ 1

/-- Value under `P₀` over a horizon of `n` remaining steps starting at state `k`. -/
noncomputable def discLagrangian (s q0Up q0Dn rStep lam : ℝ) (rule : DiscreteRule) :
    ℕ → ℤ → ℝ
  | 0, _ => 0
  | n + 1, k =>
      rule.δ (n + 1) k * (rStep ^ k - lam) +
      (1 - rule.δ (n + 1) k) *
        (s * (q0Up * discLagrangian s q0Up q0Dn rStep lam rule n (k + 1) +
              q0Dn * discLagrangian s q0Up q0Dn rStep lam rule n (k - 1)))

/-- Discrete-time Bellman upper bound (separate auxiliary model; not in Bonacorsi 2026). -/
theorem discrete_optimal_stopping_bound
    (s q0Up q0Dn rStep lam : ℝ) (V : ℤ → ℝ)
    (hs : 0 ≤ s) (hqUp : 0 ≤ q0Up) (hqDn : 0 ≤ q0Dn)
    (hV_nonneg : ∀ k, 0 ≤ V k)
    (hV_stop : ∀ k, rStep ^ k - lam ≤ V k)
    (hV_super : ∀ k, s * (q0Up * V (k + 1) + q0Dn * V (k - 1)) ≤ V k)
    (rule : DiscreteRule) :
    ∀ n k, discLagrangian s q0Up q0Dn rStep lam rule n k ≤ V k := by
  intro n
  induction n with
  | zero => intro k; simp [discLagrangian, hV_nonneg k]
  | succ n ih =>
    intro k; simp only [discLagrangian]
    have hδ0 : 0 ≤ rule.δ (n + 1) k := (rule.mem_Icc (n + 1) k).1
    have hδ1 : 0 ≤ 1 - rule.δ (n + 1) k := sub_nonneg.mpr (rule.mem_Icc (n + 1) k).2
    have hcont : s * (q0Up * discLagrangian s q0Up q0Dn rStep lam rule n (k + 1) +
                      q0Dn * discLagrangian s q0Up q0Dn rStep lam rule n (k - 1)) ≤ V k :=
      le_trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (ih (k + 1)) hqUp)
                    (mul_le_mul_of_nonneg_left (ih (k - 1)) hqDn)) hs) (hV_super k)
    nlinarith [hV_stop k]

/-! ### Example continuous-time parameters: `ϱ = 1, α = 1/4, β = 1/2` (numeric check only) -/

theorem continuous_params_example :
    let α : ℝ := 1 / 4
    let ϱ : ℝ := 1
    sRho ϱ = 3 / 2 ∧ a0 ϱ = 2 ∧ a1 ϱ = 1 ∧
    α ^ (a1 ϱ / a0 ϱ) = 1 / 2 ∧ coeffC α ϱ = 1 / 4 ∧
    (∀ z : ℝ, max (Real.exp z - lagrangeMult α ϱ) 0 ≤ coeffC α ϱ * Real.exp (a0 ϱ * z)) := by
  intro α ϱ
  have hϱ : 0 < ϱ := by norm_num [ϱ]
  have hα : 0 < α := by norm_num [α]
  have hs : sRho ϱ = 3 / 2 := by
    unfold sRho; dsimp [ϱ]
    rw [show (1 / 4 + 2 * (1 : ℝ)) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha0 : a0 ϱ = 2 := by unfold a0; rw [hs]; norm_num
  have ha1 : a1 ϱ = 1 := by unfold a1; rw [hs]; norm_num
  have hpow : α ^ (a1 ϱ / a0 ϱ) = 1 / 2 := by
    rw [ha0, ha1]; dsimp [α]
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hC : coeffC α ϱ = 1 / 4 := by
    unfold coeffC; rw [power_eq_rpow hα, hpow, ha0]; norm_num
  exact ⟨hs, ha0, ha1, hpow, hC, global_exp_dominance hϱ⟩

#print axioms global_exp_dominance
#print axioms expMart_isPosMartingale
#print axioms expMart_a1_isPosMartingale_P1
#print axioms rn_inv_stopping_le
#print axioms optional_stopping_finite
#print axioms optional_stopping_ineq
#print axioms optional_stopping_bounded_eq
#print axioms deadline_reduction
#print axioms frontier_upper_bound
#print axioms threshold_laplace_eq
#print axioms exponential_deadline_frontier
#print axioms critical_hazard_iff
#print axioms continuous_params_example
#print axioms discrete_optimal_stopping_bound

end BonacorsiRandomDeadline
