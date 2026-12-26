import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Disproof of Frongillo & Kash (2015), Conjecture 14

Source: Rafael Frongillo and Ian A. Kash, "Vector-Valued Property Elicitation",
COLT 2015, JMLR W&CP vol. 40, pp. 1–18 (Section 4, Conjecture 14, p. 8).

Conjecture 14 states:
> Let Γ(p) = [γ₁(p), ..., γₖ(p)] where each γᵢ : P → ℝ is elicitable.
> There exist totally nonseparable differentiable scores eliciting Γ if and only if
> each γᵢ is a link of a ratio of expectations with the same denominator; that is,
> there exists b : Ω → ℝ such that for each i there exist φᵢ : Ω → ℝ and invertible
> ψᵢ : ℝ → ℝ such that γᵢ(p) = ψᵢ⁻¹(E_p[φᵢ] / E_p[b]).

Here we formalize a complete counterexample to the "only if" direction on
Ω = Fin 3, P = Δ(Ω), k = 2:
- `gamma1 p = (-(1 + p 0) + √((1 + p 0)² + 4 * p 1)) / 2` (unique root r₁ ≥ 0 of r₁² + (1 + p₀)r₁ = p₁)
- `gamma2 p = p 0`
- `S r ω = (6 r₁ + r₂) 1_{ω=1} + (r₁ - 2 r₁² + r₁ r₂ + 6 r₂) 1_{ω=0} - 3 r₁² - 2 r₁³ - r₁ r₂ - r₁² r₂ - r₁ r₂² - 3 r₂²`

We prove:
1. Both `gamma1` and `gamma2` are strictly elicitable on `Δ(Ω)` (by explicit polynomials `S1`, `S2`).
2. `S` strictly elicits `gamma = (gamma1, gamma2)` on all of `Δ(Ω)` with quantitative gap
   `E_p[S (gamma p)] - E_p[S r] ≥ (r.1 - gamma1 p)² + (r.2 - gamma2 p)²` for all `r ∈ [0, 1]²`.
3. `S` is totally nonseparable: on every nonempty open subset `U ⊆ {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2}`,
   `S` cannot be written as `f1 r.1 ω + f2 r.2 ω` (proved via exact cross-difference at `ω = 2`).
4. `gamma1` is not a link of any ratio of expectations `E_p[φ] / E_p[b]` for any `b, φ : Fin 3 → ℝ`
   and any injective `ψ : ℝ → ℝ` (even without requiring a common denominator with `gamma2`).
5. In the `Conj14GeneralN` extension at the bottom, we prove the same refutation for
   every `n ≥ 3` (`Fin n`, with outcomes `2..n-1` scoring like outcome `2`) together with
   `Differentiable ℝ (fun r : ℝ × ℝ => SN r ω)` for every `ω : Fin n`. (The original
   `conjecture14_false` theorem for `n = 3` is unchanged.)
-/

/-- A probability distribution on `Ω = Fin 3`. -/
def IsDist (p : Fin 3 → ℝ) : Prop :=
  (∀ ω : Fin 3, 0 ≤ p ω) ∧ p 0 + p 1 + p 2 = 1

/-- Expectation of `f : Fin 3 → ℝ` under `p : Fin 3 → ℝ`. -/
def expVal (p f : Fin 3 → ℝ) : ℝ :=
  p 0 * f 0 + p 1 * f 1 + p 2 * f 2

/-- First component property: unique nonnegative root of `r₁² + (1 + p₀)r₁ = p₁`. -/
noncomputable def gamma1 (p : Fin 3 → ℝ) : ℝ :=
  (-(1 + p 0) + Real.sqrt ((1 + p 0) ^ 2 + 4 * p 1)) / 2

/-- Second component property: `p 0`. -/
def gamma2 (p : Fin 3 → ℝ) : ℝ := p 0

/-- Combined vector-valued property `Γ(p) = (γ₁(p), γ₂(p))`. -/
noncomputable def gamma (p : Fin 3 → ℝ) : ℝ × ℝ := (gamma1 p, gamma2 p)

/-- Indicator of `ω = 0`. -/
def ind0 (ω : Fin 3) : ℝ := if ω = 0 then 1 else 0

/-- Indicator of `ω = 1`. -/
def ind1 (ω : Fin 3) : ℝ := if ω = 1 then 1 else 0

/-- Integer-coefficient cubic polynomial scoring rule eliciting `gamma`. -/
def S (r : ℝ × ℝ) (ω : Fin 3) : ℝ :=
  (6 * r.1 + r.2) * ind1 ω +
  (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * ind0 ω -
  3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2

/-- Polynomial scoring rule strictly eliciting `gamma1`. -/
def S1 (r1 : ℝ) (ω : Fin 3) : ℝ :=
  6 * r1 * ind1 ω - 3 * r1 ^ 2 * ind0 ω - 3 * r1 ^ 2 - 2 * r1 ^ 3

/-- Brier-type scoring rule strictly eliciting `gamma2`. -/
def S2 (r2 : ℝ) (ω : Fin 3) : ℝ :=
  6 * r2 * ind0 ω - 3 * r2 ^ 2

/-- Expectation of `S r` under a distribution `p`. -/
private lemma expVal_S {p : Fin 3 → ℝ} (hp : IsDist p) (r : ℝ × ℝ) :
    expVal p (S r) =
      (6 * r.1 + r.2) * p 1 +
      (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * p 0 -
      3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2 := by
  unfold expVal S ind0 ind1
  have hsum : p 0 + p 1 + p 2 = 1 := hp.2
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have h1 := show p 0 * ((6 * r.1 + r.2) * 0 + (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * 1 -
      3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2) +
    p 1 * ((6 * r.1 + r.2) * 1 + (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * 0 -
      3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2) +
    p 2 * ((6 * r.1 + r.2) * 0 + (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * 0 -
      3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2) =
    (6 * r.1 + r.2) * p 1 + (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * p 0 -
    (3 * r.1 ^ 2 + 2 * r.1 ^ 3 + r.1 * r.2 + r.1 ^ 2 * r.2 + r.1 * r.2 ^ 2 + 3 * r.2 ^ 2) *
      (p 0 + p 1 + p 2) by ring
  rw [h1, hsum]; ring

/-- Basic properties of `gamma1`: defining equation and range `[0, 1]`. -/
lemma gamma1_eq {p : Fin 3 → ℝ} (hp : IsDist p) :
    gamma1 p ^ 2 + (1 + p 0) * gamma1 p = p 1 := by
  have hp1 : 0 ≤ p 1 := hp.1 1
  have hdisc : 0 ≤ (1 + p 0) ^ 2 + 4 * p 1 := by nlinarith
  have hsq : Real.sqrt ((1 + p 0) ^ 2 + 4 * p 1) ^ 2 = (1 + p 0) ^ 2 + 4 * p 1 :=
    Real.sq_sqrt hdisc
  unfold gamma1
  nlinarith

lemma gamma1_mem_unit {p : Fin 3 → ℝ} (hp : IsDist p) :
    0 ≤ gamma1 p ∧ gamma1 p ≤ 1 := by
  have hp0 : 0 ≤ p 0 := hp.1 0
  have hp1 : 0 ≤ p 1 := hp.1 1
  have hp2 : 0 ≤ p 2 := hp.1 2
  have hsum : p 0 + p 1 + p 2 = 1 := hp.2
  have heq := gamma1_eq hp
  have hdisc : 0 ≤ (1 + p 0) ^ 2 + 4 * p 1 := by nlinarith
  have hlo : 1 + p 0 ≤ Real.sqrt ((1 + p 0) ^ 2 + 4 * p 1) := by
    calc 1 + p 0 = Real.sqrt ((1 + p 0) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((1 + p 0) ^ 2 + 4 * p 1) := Real.sqrt_le_sqrt (by linarith)
  constructor
  · unfold gamma1; linarith
  · nlinarith

lemma gamma2_mem_unit {p : Fin 3 → ℝ} (hp : IsDist p) :
    0 ≤ gamma2 p ∧ gamma2 p ≤ 1 := by
  have hp0 := hp.1 0
  have hp1 := hp.1 1
  have hp2 := hp.1 2
  have hsum := hp.2
  unfold gamma2; constructor <;> linarith

/-- Helper: `gamma1 p = r` when `r ≥ 0` and `r² + (1 + p 0) * r = p 1`. -/
private lemma gamma1_eq_of_root {p : Fin 3 → ℝ} (hp : IsDist p) {r : ℝ}
    (hr : 0 ≤ r) (hroot : r ^ 2 + (1 + p 0) * r = p 1) : gamma1 p = r := by
  have hp0 : 0 ≤ p 0 := hp.1 0
  have h1 := gamma1_eq hp
  have hg := (gamma1_mem_unit hp).1
  have hfact : (gamma1 p - r) * (gamma1 p + r + 1 + p 0) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h | h <;> linarith

/-- `S1` strictly elicits `gamma1` over `[0, ∞)` (hence over `gamma1 '' Δ(Ω)`). -/
theorem gamma1_strictly_elicited {p : Fin 3 → ℝ} (hp : IsDist p) {r1 : ℝ}
    (hr1 : 0 ≤ r1) :
    3 * (r1 - gamma1 p) ^ 2 ≤ expVal p (S1 (gamma1 p)) - expVal p (S1 r1) := by
  have hsum := hp.2
  have hp0 := hp.1 0
  have hg := (gamma1_mem_unit hp).1
  have hroot := gamma1_eq hp
  have hexp : ∀ r : ℝ, expVal p (S1 r) =
      6 * r * p 1 - 3 * r ^ 2 * p 0 - 3 * r ^ 2 - 2 * r ^ 3 := by
    intro r
    unfold expVal S1 ind0 ind1
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    have h1 : p 0 * (6 * r * 0 - 3 * r ^ 2 * 1 - 3 * r ^ 2 - 2 * r ^ 3) +
        p 1 * (6 * r * 1 - 3 * r ^ 2 * 0 - 3 * r ^ 2 - 2 * r ^ 3) +
        p 2 * (6 * r * 0 - 3 * r ^ 2 * 0 - 3 * r ^ 2 - 2 * r ^ 3) =
      6 * r * p 1 - 3 * r ^ 2 * p 0 - (3 * r ^ 2 + 2 * r ^ 3) * (p 0 + p 1 + p 2) := by ring
    rw [h1, hsum]; ring
  rw [hexp, hexp]
  have hid : (6 * gamma1 p * p 1 - 3 * gamma1 p ^ 2 * p 0 - 3 * gamma1 p ^ 2 - 2 * gamma1 p ^ 3) -
      (6 * r1 * p 1 - 3 * r1 ^ 2 * p 0 - 3 * r1 ^ 2 - 2 * r1 ^ 3) =
      (3 + 3 * p 0 + 4 * gamma1 p + 2 * r1) * (r1 - gamma1 p) ^ 2 := by
    rw [← hroot]; ring
  rw [hid]
  nlinarith [sq_nonneg (r1 - gamma1 p)]

/-- `S2` strictly elicits `gamma2` over all of `ℝ`. -/
theorem gamma2_strictly_elicited {p : Fin 3 → ℝ} (hp : IsDist p) (r2 : ℝ) :
    expVal p (S2 (gamma2 p)) - expVal p (S2 r2) = 3 * (r2 - gamma2 p) ^ 2 := by
  have hsum := hp.2
  have hexp : ∀ r : ℝ, expVal p (S2 r) = 6 * r * p 0 - 3 * r ^ 2 := by
    intro r
    unfold expVal S2 ind0
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    have h1 : p 0 * (6 * r * 1 - 3 * r ^ 2) + p 1 * (6 * r * 0 - 3 * r ^ 2) +
        p 2 * (6 * r * 0 - 3 * r ^ 2) = 6 * r * p 0 - 3 * r ^ 2 * (p 0 + p 1 + p 2) := by ring
    rw [h1, hsum]; ring
  rw [hexp, hexp]
  unfold gamma2; ring

/-- Exact quantitative strict properness of `S` for `gamma = (gamma1, gamma2)` on all of
`Δ(Ω)` and all reports `r ∈ [0, 1]²`. -/
theorem S_strictly_elicits_gamma {p : Fin 3 → ℝ} (hp : IsDist p) {r : ℝ × ℝ}
    (hr1_0 : 0 ≤ r.1) (hr1_1 : r.1 ≤ 1) (hr2_0 : 0 ≤ r.2) (hr2_1 : r.2 ≤ 1) :
    (r.1 - gamma1 p) ^ 2 + (r.2 - gamma2 p) ^ 2 ≤ expVal p (S (gamma p)) - expVal p (S r) := by
  have hp0 : 0 ≤ p 0 := hp.1 0
  have hg1 := gamma1_mem_unit hp
  have hroot := gamma1_eq hp
  rw [expVal_S hp (gamma p), expVal_S hp r]
  unfold gamma gamma2
  set g1 := gamma1 p
  set d1 := r.1 - g1
  set d2 := r.2 - p 0
  set B := 1 + g1 + r.1 + r.2
  have hid : ((6 * g1 + p 0) * p 1 + (g1 - 2 * g1 ^ 2 + g1 * p 0 + 6 * p 0) * p 0 -
        3 * g1 ^ 2 - 2 * g1 ^ 3 - g1 * p 0 - g1 ^ 2 * p 0 - g1 * p 0 ^ 2 - 3 * p 0 ^ 2) -
      ((6 * r.1 + r.2) * p 1 + (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * p 0 -
        3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2) =
      (3 + 3 * p 0 + 4 * g1 + 2 * r.1) * d1 ^ 2 + B * d1 * d2 + (3 + g1) * d2 ^ 2 := by
    rw [← hroot]
    dsimp only [d1, d2, B]
    ring
  rw [hid]
  have hB0 : 0 ≤ B := by dsimp only [B]; linarith
  have hB4 : B ≤ 4 := by dsimp only [B]; linarith
  have hquad : 3 * d1 ^ 2 + B * d1 * d2 + 3 * d2 ^ 2 =
      (3 - B / 2) * (d1 ^ 2 + d2 ^ 2) + (B / 2) * (d1 + d2) ^ 2 := by ring
  nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg (d1 + d2)]

/-- Strict optimality corollary: `S` uniquely maximizes expected score at `gamma p`. -/
theorem S_strict_max {p : Fin 3 → ℝ} (hp : IsDist p) {r : ℝ × ℝ}
    (hr1_0 : 0 ≤ r.1) (hr1_1 : r.1 ≤ 1) (hr2_0 : 0 ≤ r.2) (hr2_1 : r.2 ≤ 1)
    (hne : r ≠ gamma p) :
    expVal p (S r) < expVal p (S (gamma p)) := by
  have hle := S_strictly_elicits_gamma hp hr1_0 hr1_1 hr2_0 hr2_1
  have hpos : 0 < (r.1 - gamma1 p) ^ 2 + (r.2 - gamma2 p) ^ 2 := by
    by_contra hc
    push Not at hc
    have h1 : r.1 - gamma1 p = 0 := by nlinarith [sq_nonneg (r.1 - gamma1 p), sq_nonneg (r.2 - gamma2 p)]
    have h2 : r.2 - gamma2 p = 0 := by nlinarith [sq_nonneg (r.1 - gamma1 p), sq_nonneg (r.2 - gamma2 p)]
    apply hne
    ext
    · dsimp only [gamma]; linarith
    · dsimp only [gamma]; linarith
  linarith

/-- Cross-difference of `S` at `ω = 2` is strictly nonzero on every nondegenerate rectangle
with nonnegative coordinates. -/
lemma S_cross_diff_two {x1 y1 x2 y2 : ℝ} :
    S (y1, y2) 2 - S (y1, x2) 2 - S (x1, y2) 2 + S (x1, x2) 2 =
      -(y1 - x1) * (y2 - x2) * (1 + x1 + y1 + x2 + y2) := by
  unfold S ind0 ind1
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- `S` is totally nonseparable: on EVERY nonempty open set `U ⊆ [0, ∞)²`, `S` cannot be
written as a sum `f1 r.1 ω + f2 r.2 ω`. -/
theorem S_totally_nonseparable {U : Set (ℝ × ℝ)}
    (hopen : IsOpen U) (hne : U.Nonempty)
    (hnonneg : ∀ r ∈ U, 0 ≤ r.1 ∧ 0 ≤ r.2) :
    ¬ ∃ (f1 f2 : ℝ → Fin 3 → ℝ), ∀ r ∈ U, ∀ ω : Fin 3, S r ω = f1 r.1 ω + f2 r.2 ω := by
  rintro ⟨f1, f2, hsep⟩
  rcases hne with ⟨c, hc⟩
  rcases Metric.isOpen_iff.mp hopen c hc with ⟨ε, hε, hball⟩
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδε : δ < ε := by dsimp [δ]; linarith
  have hmem : ∀ a b : ℝ, |a| ≤ δ → |b| ≤ δ → (c.1 + a, c.2 + b) ∈ U := by
    intro a b ha hb
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist (c.1 + a) c.1 < ε := by
      rw [Real.dist_eq]; simpa using lt_of_le_of_lt ha hδε
    have h2 : dist (c.2 + b) c.2 < ε := by
      rw [Real.dist_eq]; simpa using lt_of_le_of_lt hb hδε
    exact max_lt h1 h2
  have h00 : (c.1, c.2) ∈ U := by simpa using hmem 0 0 (by simp [hδ.le]) (by simp [hδ.le])
  have h10 : (c.1 + δ, c.2) ∈ U := by simpa using hmem δ 0 (by rw [abs_of_pos hδ]) (by simp [hδ.le])
  have h01 : (c.1, c.2 + δ) ∈ U := by simpa using hmem 0 δ (by simp [hδ.le]) (by rw [abs_of_pos hδ])
  have h11 : (c.1 + δ, c.2 + δ) ∈ U := by
    simpa using hmem δ δ (by rw [abs_of_pos hδ]) (by rw [abs_of_pos hδ])
  have hcd_zero :
      S (c.1 + δ, c.2 + δ) 2 - S (c.1 + δ, c.2) 2 - S (c.1, c.2 + δ) 2 + S (c.1, c.2) 2 = 0 := by
    rw [hsep _ h11 2, hsep _ h10 2, hsep _ h01 2, hsep _ h00 2]; ring
  rw [S_cross_diff_two] at hcd_zero
  have hc0 := hnonneg c hc
  have hpos : 0 < 1 + c.1 + (c.1 + δ) + c.2 + (c.2 + δ) := by linarith
  have hrew : -(c.1 + δ - c.1) * (c.2 + δ - c.2) * (1 + c.1 + (c.1 + δ) + c.2 + (c.2 + δ)) =
      -(δ * δ * (1 + c.1 + (c.1 + δ) + c.2 + (c.2 + δ))) := by ring
  rw [hrew] at hcd_zero
  nlinarith

/-- Explicit helper for constructing distributions on `Fin 3`. -/
private def mkDist (a b c : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- `gamma1` is NOT a link of any ratio of expectations `E_p[φ] / E_p[b]` for ANY
`b, φ : Fin 3 → ℝ` and ANY injective `ψ : ℝ → ℝ` (even without requiring a common
denominator with `gamma2`). -/
theorem gamma1_not_ratio_of_expectations :
    ¬ ∃ (b φ : Fin 3 → ℝ) (ψ : ℝ → ℝ),
      Function.Injective ψ ∧
      (∀ p, IsDist p → expVal p b ≠ 0) ∧
      (∀ p, IsDist p → expVal p φ / expVal p b = ψ (gamma1 p)) := by
  rintro ⟨b, φ, ψ, hinj, hbne, hratio⟩
  -- Helper: linear equation E_p[φ] - ψ(r) * E_p[b] = 0 for any p with gamma1 p = r
  have heq_lin : ∀ (p : Fin 3 → ℝ) (r : ℝ), IsDist p → gamma1 p = r →
      (φ 0 - φ 2 - ψ r * (b 0 - b 2)) * p 0 +
      (φ 1 - φ 2 - ψ r * (b 1 - b 2)) * p 1 +
      (φ 2 - ψ r * b 2) = 0 := by
    intro p r hp hgr
    have hdiv := hratio p hp
    rw [hgr] at hdiv
    have hmul : expVal p φ = ψ r * expVal p b := (div_eq_iff (hbne p hp)).mp hdiv
    unfold expVal at hmul
    have hsum := hp.2
    have hrew : (φ 0 - φ 2 - ψ r * (b 0 - b 2)) * p 0 +
        (φ 1 - φ 2 - ψ r * (b 1 - b 2)) * p 1 + (φ 2 - ψ r * b 2) * (p 0 + p 1 + p 2) =
      (p 0 * φ 0 + p 1 * φ 1 + p 2 * φ 2) - ψ r * (p 0 * b 0 + p 1 * b 1 + p 2 * b 2) := by ring
    have hzero : (φ 0 - φ 2 - ψ r * (b 0 - b 2)) * p 0 +
        (φ 1 - φ 2 - ψ r * (b 1 - b 2)) * p 1 + (φ 2 - ψ r * b 2) * (p 0 + p 1 + p 2) = 0 := by
      linarith
    rw [hsum] at hzero; linarith
  -- Define u and w
  let u0 := φ 0 - φ 2
  let u1 := φ 1 - φ 2
  let u2 := φ 2
  let w0 := b 0 - b 2
  let w1 := b 1 - b 2
  let w2 := b 2
  -- Six rational distributions in Δ(Ω)
  let p0a := mkDist 0 0 1
  let p0b := mkDist 1 0 0
  let p1a := mkDist 0 (5 / 16) (11 / 16)
  let p1b := mkDist (1 / 2) (7 / 16) (1 / 16)
  let p2a := mkDist 0 (3 / 4) (1 / 4)
  let p2b := mkDist (1 / 6) (5 / 6) 0
  have hp0a : IsDist p0a := ⟨fun i => by fin_cases i <;> norm_num [p0a, mkDist], by norm_num [p0a, mkDist]⟩
  have hp0b : IsDist p0b := ⟨fun i => by fin_cases i <;> norm_num [p0b, mkDist], by norm_num [p0b, mkDist]⟩
  have hp1a : IsDist p1a := ⟨fun i => by fin_cases i <;> norm_num [p1a, mkDist], by norm_num [p1a, mkDist]⟩
  have hp1b : IsDist p1b := ⟨fun i => by fin_cases i <;> norm_num [p1b, mkDist], by norm_num [p1b, mkDist]⟩
  have hp2a : IsDist p2a := ⟨fun i => by fin_cases i <;> norm_num [p2a, mkDist], by norm_num [p2a, mkDist]⟩
  have hp2b : IsDist p2b := ⟨fun i => by fin_cases i <;> norm_num [p2b, mkDist], by norm_num [p2b, mkDist]⟩
  have hg0a : gamma1 p0a = 0 := gamma1_eq_of_root hp0a (by norm_num) (by norm_num [p0a, mkDist])
  have hg0b : gamma1 p0b = 0 := gamma1_eq_of_root hp0b (by norm_num) (by norm_num [p0b, mkDist])
  have hg1a : gamma1 p1a = 1 / 4 := gamma1_eq_of_root hp1a (by norm_num) (by norm_num [p1a, mkDist])
  have hg1b : gamma1 p1b = 1 / 4 := gamma1_eq_of_root hp1b (by norm_num) (by norm_num [p1b, mkDist])
  have hg2a : gamma1 p2a = 1 / 2 := gamma1_eq_of_root hp2a (by norm_num) (by norm_num [p2a, mkDist])
  have hg2b : gamma1 p2b = 1 / 2 := gamma1_eq_of_root hp2b (by norm_num) (by norm_num [p2b, mkDist])
  -- Extract normal vectors m_r = u - ψ(r) * w
  have e0a := heq_lin p0a 0 hp0a hg0a
  have e0b := heq_lin p0b 0 hp0b hg0b
  have e1a := heq_lin p1a (1 / 4) hp1a hg1a
  have e1b := heq_lin p1b (1 / 4) hp1b hg1b
  have e2a := heq_lin p2a (1 / 2) hp2a hg2a
  have e2b := heq_lin p2b (1 / 2) hp2b hg2b
  norm_num [p0a, p0b, p1a, p1b, p2a, p2b, mkDist] at e0a e0b e1a e1b e2a e2b
  set c0 := ψ 0
  set c1 := ψ (1 / 4)
  set c2 := ψ (1 / 2)
  -- Three normal-vector identities
  have h0_2 : u2 - c0 * w2 = 0 := by linarith
  have h0_0 : u0 - c0 * w0 = 0 := by linarith
  have h1_0 : u0 - c1 * w0 = -(1 / 4) * (u1 - c1 * w1) := by linarith
  have h1_2 : u2 - c1 * w2 = -(5 / 16) * (u1 - c1 * w1) := by linarith
  have h2_0 : u0 - c2 * w0 = -(1 / 2) * (u1 - c2 * w1) := by linarith
  have h2_2 : u2 - c2 * w2 = -(3 / 4) * (u1 - c2 * w1) := by linarith
  -- Each α_r = u1 - c_r * w1 is nonzero (otherwise ψ(r) equals ψ(r') for r' ≠ r)
  have hne01 : c0 ≠ c1 := fun h => by
    have : (0 : ℝ) = 1 / 4 := hinj h; norm_num at this
  have hne02 : c0 ≠ c2 := fun h => by
    have : (0 : ℝ) = 1 / 2 := hinj h; norm_num at this
  have hne12 : c1 ≠ c2 := fun h => by
    have : (1 / 4 : ℝ) = 1 / 2 := hinj h; norm_num at this
  -- 3×3 determinant identity: (u - c_r w) lie in span{u, w}, so their det must vanish
  have hdet_zero :
      (u0 - c0 * w0) * ((u1 - c1 * w1) * (u2 - c2 * w2) - (u2 - c1 * w2) * (u1 - c2 * w1)) -
      (u1 - c0 * w1) * ((u0 - c1 * w0) * (u2 - c2 * w2) - (u2 - c1 * w2) * (u0 - c2 * w0)) +
      (u2 - c0 * w2) * ((u0 - c1 * w0) * (u1 - c2 * w1) - (u1 - c1 * w1) * (u0 - c2 * w0)) = 0 := by
    ring
  rw [h0_0, h0_2, h1_0, h1_2, h2_0, h2_2] at hdet_zero
  have hprod : (u1 - c0 * w1) * (u1 - c1 * w1) * (u1 - c2 * w1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with h0 | h1
    · -- α_0 = 0 => u - c0*w = 0 => evaluate at p1a gives c0 = c1
      have : (u0 - c0 * w0) * 0 + (u1 - c0 * w1) * (5 / 16) + (u2 - c0 * w2) = 0 := by
        rw [h0_0, h0, h0_2]; ring
      have hc : (c1 - c0) * (w0 * 0 + w1 * (5 / 16) + w2) = 0 := by linarith
      have hw : w0 * 0 + w1 * (5 / 16) + w2 ≠ 0 := by
        have := hbne p1a hp1a
        unfold expVal at this
        intro hz
        apply this
        have hsum := hp1a.2
        linarith [show p1a 0 * b 0 + p1a 1 * b 1 + p1a 2 * b 2 =
            w0 * 0 + w1 * (5 / 16) + w2 by dsimp [w0, w1, w2, p1a, mkDist]; ring]
      exact hne01 ((sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hw)).symm)
    · -- α_1 = 0 => u - c1*w = 0 => evaluate at p0a gives c1 = c0
      have hu1_0 : u0 - c1 * w0 = 0 := by rw [h1_0, h1]; ring
      have hu1_2 : u2 - c1 * w2 = 0 := by rw [h1_2, h1]; ring
      have hc : (c0 - c1) * w2 = 0 := by linarith
      have hw : w2 ≠ 0 := by
        have := hbne p0a hp0a
        unfold expVal at this
        intro hz; apply this
        dsimp [w2, p0a, mkDist] at *; linarith
      exact hne01 (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hw))
  · -- α_2 = 0 => u - c2*w = 0 => evaluate at p0a gives c2 = c0
    have hu2_0 : u0 - c2 * w0 = 0 := by rw [h2_0, h]; ring
    have hu2_2 : u2 - c2 * w2 = 0 := by rw [h2_2, h]; ring
    have hc : (c0 - c2) * w2 = 0 := by linarith
    have hw : w2 ≠ 0 := by
      have := hbne p0a hp0a
      unfold expVal at this
      intro hz; apply this
      dsimp [w2, p0a, mkDist] at *; linarith
    exact hne02 (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hw))

/-- Summary theorem: refutation of the "only if" direction of Conjecture 14
of Frongillo & Kash (COLT 2015, p. 8) on `Ω = Fin 3`, `P = Δ(Ω)`, `k = 2`. -/
theorem conjecture14_false :
    (∀ p, IsDist p → 0 ≤ gamma1 p ∧ gamma1 p ≤ 1) ∧
    (∀ p, IsDist p → 0 ≤ gamma2 p ∧ gamma2 p ≤ 1) ∧
    (∀ p, IsDist p → ∀ r1, 0 ≤ r1 →
      3 * (r1 - gamma1 p) ^ 2 ≤ expVal p (S1 (gamma1 p)) - expVal p (S1 r1)) ∧
    (∀ p, IsDist p → ∀ r2,
      expVal p (S2 (gamma2 p)) - expVal p (S2 r2) = 3 * (r2 - gamma2 p) ^ 2) ∧
    (∀ p, IsDist p → ∀ r : ℝ × ℝ,
      0 ≤ r.1 → r.1 ≤ 1 → 0 ≤ r.2 → r.2 ≤ 1 → r ≠ gamma p →
      expVal p (S r) < expVal p (S (gamma p))) ∧
    (∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → (∀ r ∈ U, 0 ≤ r.1 ∧ 0 ≤ r.2) →
      ¬ ∃ (f1 f2 : ℝ → Fin 3 → ℝ), ∀ r ∈ U, ∀ ω : Fin 3, S r ω = f1 r.1 ω + f2 r.2 ω) ∧
    (¬ ∃ (b φ : Fin 3 → ℝ) (ψ : ℝ → ℝ),
      Function.Injective ψ ∧
      (∀ p, IsDist p → expVal p b ≠ 0) ∧
      (∀ p, IsDist p → expVal p φ / expVal p b = ψ (gamma1 p))) :=
  ⟨fun _ hp => gamma1_mem_unit hp,
   fun _ hp => gamma2_mem_unit hp,
   fun _ hp _ hr1 => gamma1_strictly_elicited hp hr1,
   fun _ hp r2 => gamma2_strictly_elicited hp r2,
   fun _ hp _ h1 h2 h3 h4 hne => S_strict_max hp h1 h2 h3 h4 hne,
   fun _ ho hne hnn => S_totally_nonseparable ho hne hnn,
   gamma1_not_ratio_of_expectations⟩

#print axioms conjecture14_false

/-!
## Extension to every `n ≥ 3` outcomes and explicit `Differentiable ℝ` proof

For any `n ≥ 3`, outcomes `2, ..., n - 1` score like outcome `2` (`ind0N` checks `ω.val = 0`,
`ind1N` checks `ω.val = 1`). All expectations under `p : Fin n → ℝ` with `∑ ω, p ω = 1` depend
only on `(p ⟨0, _⟩, p ⟨1, _⟩)`, and the embedding of `Fin 3` into the first three coordinates of
`Fin n` preserves `IsDist` and `expVal`. Thus the exact same score refutes Conjecture 14 for
every `n ≥ 3`, including positive-dimensional level sets (`dim = n - 3 ≥ 1` for `n ≥ 4`).
-/
namespace Conj14GeneralN

open BigOperators

/-- A probability distribution on `Fin n`. -/
def IsDistN {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ ω : Fin n, 0 ≤ p ω) ∧ ∑ ω : Fin n, p ω = 1

/-- Expectation of `f : Fin n → ℝ` under `p : Fin n → ℝ`. -/
def expValN {n : ℕ} (p f : Fin n → ℝ) : ℝ :=
  ∑ ω : Fin n, p ω * f ω

/-- Indicator of `ω.val = 0` on `Fin n`. -/
def ind0N {n : ℕ} (ω : Fin n) : ℝ := if ω.val = 0 then 1 else 0

/-- Indicator of `ω.val = 1` on `Fin n`. -/
def ind1N {n : ℕ} (ω : Fin n) : ℝ := if ω.val = 1 then 1 else 0

/-- First component property on `Fin n` (`n ≥ 3`). -/
noncomputable def gamma1N {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) : ℝ :=
  let p0 := p ⟨0, by omega⟩
  let p1 := p ⟨1, by omega⟩
  (-(1 + p0) + Real.sqrt ((1 + p0) ^ 2 + 4 * p1)) / 2

/-- Second component property on `Fin n` (`n ≥ 3`). -/
def gamma2N {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) : ℝ :=
  p ⟨0, by omega⟩

/-- Combined vector-valued property on `Fin n` (`n ≥ 3`). -/
noncomputable def gammaN {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) : ℝ × ℝ :=
  (gamma1N hn p, gamma2N hn p)

/-- Scoring rule on `Fin n` (outcomes `2..n-1` all score like outcome `2`). -/
def SN {n : ℕ} (r : ℝ × ℝ) (ω : Fin n) : ℝ :=
  (6 * r.1 + r.2) * ind1N ω +
  (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * ind0N ω -
  3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2

/-- Marginal scoring rule for `gamma1N`. -/
def S1N {n : ℕ} (r1 : ℝ) (ω : Fin n) : ℝ :=
  6 * r1 * ind1N ω - 3 * r1 ^ 2 * ind0N ω - 3 * r1 ^ 2 - 2 * r1 ^ 3

/-- Marginal scoring rule for `gamma2N`. -/
def S2N {n : ℕ} (r2 : ℝ) (ω : Fin n) : ℝ :=
  6 * r2 * ind0N ω - 3 * r2 ^ 2

/-- Collapse a distribution `p` on `Fin n` (`n ≥ 3`) to `Fin 3` by pooling outcomes `2..n-1`. -/
def collapse {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => p ⟨0, by omega⟩
  | ⟨1, _⟩ => p ⟨1, by omega⟩
  | ⟨2, _⟩ => 1 - p ⟨0, by omega⟩ - p ⟨1, by omega⟩

/-- Embed a distribution `q` on `Fin 3` into `Fin n` (`n ≥ 3`) by padding with zeros. -/
def embed {n : ℕ} (q : Fin 3 → ℝ) (ω : Fin n) : ℝ :=
  if ω.val = 0 then q 0
  else if ω.val = 1 then q 1
  else if ω.val = 2 then q 2
  else 0

private lemma sum_two_le {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ} (hp : IsDistN p) :
    p ⟨0, by omega⟩ + p ⟨1, by omega⟩ ≤ 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hp.1 x)
  rw [Finset.sum_pair hne, hp.2] at hle
  exact hle

lemma collapse_isDist {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ} (hp : IsDistN p) :
    IsDist (collapse hn p) := by
  have h0 : 0 ≤ p ⟨0, by omega⟩ := hp.1 _
  have h1 : 0 ≤ p ⟨1, by omega⟩ := hp.1 _
  have hle := sum_two_le hn hp
  constructor
  · intro ω; fin_cases ω <;> dsimp [collapse] <;> linarith
  · dsimp [collapse]; ring

lemma embed_isDist {n : ℕ} (hn : 3 ≤ n) {q : Fin 3 → ℝ} (hq : IsDist q) :
    IsDistN (n := n) (embed (n := n) q) := by
  constructor
  · intro ω
    unfold embed
    split_ifs <;> first | exact hq.1 _ | exact le_rfl
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
    have hsupp : ∀ ω : Fin n, ω ∉ ({i0, i1, i2} : Finset (Fin n)) → embed q ω = 0 := by
      intro ω hω
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
      have hv0 : ω.val ≠ 0 := fun h => hω.1 (Fin.ext h)
      have hv1 : ω.val ≠ 1 := fun h => hω.2.1 (Fin.ext h)
      have hv2 : ω.val ≠ 2 := fun h => hω.2.2 (Fin.ext h)
      simp [embed, hv0, hv1, hv2]
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin n))) (fun x _ hx => hsupp x hx)]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
    simp only [embed, i0, i1, i2, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
    linarith [hq.2]

private lemma expValN_ind0 {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) :
    expValN p ind0N = p ⟨0, by omega⟩ := by
  unfold expValN
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [ind0N]
  · intro ω _ hne
    have : ω.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [ind0N, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma expValN_ind1 {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) :
    expValN p ind1N = p ⟨1, by omega⟩ := by
  unfold expValN
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · simp [ind1N]
  · intro ω _ hne
    have : ω.val ≠ 1 := fun h => hne (Fin.ext h)
    simp [ind1N, this]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma expValN_linear {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ} (hp : IsDistN p)
    (a b c : ℝ) :
    expValN p (fun ω => a * ind1N ω + b * ind0N ω + c) =
      a * p ⟨1, by omega⟩ + b * p ⟨0, by omega⟩ + c := by
  have h : expValN p (fun ω => a * ind1N ω + b * ind0N ω + c) =
      a * expValN p ind1N + b * expValN p ind0N + c * ∑ ω : Fin n, p ω := by
    unfold expValN
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [h, expValN_ind1 hn, expValN_ind0 hn, hp.2, mul_one]

private lemma expValN_SN_eq {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ} (hp : IsDistN p) (r : ℝ × ℝ) :
    expValN p (SN r) = expVal (collapse hn p) (S r) := by
  have h1 : SN r = fun ω : Fin n =>
      (6 * r.1 + r.2) * ind1N ω + (r.1 - 2 * r.1 ^ 2 + r.1 * r.2 + 6 * r.2) * ind0N ω +
      (-3 * r.1 ^ 2 - 2 * r.1 ^ 3 - r.1 * r.2 - r.1 ^ 2 * r.2 - r.1 * r.2 ^ 2 - 3 * r.2 ^ 2) := by
    funext ω; unfold SN; ring
  rw [h1, expValN_linear hn hp]
  unfold expVal S ind0 ind1 collapse
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

private lemma expValN_S1N_eq {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ} (hp : IsDistN p) (r1 : ℝ) :
    expValN p (S1N r1) = expVal (collapse hn p) (S1 r1) := by
  have h1 : S1N r1 = fun ω : Fin n =>
      (6 * r1) * ind1N ω + (-3 * r1 ^ 2) * ind0N ω + (-3 * r1 ^ 2 - 2 * r1 ^ 3) := by
    funext ω; unfold S1N; ring
  rw [h1, expValN_linear hn hp]
  unfold expVal S1 ind0 ind1 collapse
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

private lemma expValN_S2N_eq {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℝ} (hp : IsDistN p) (r2 : ℝ) :
    expValN p (S2N r2) = expVal (collapse hn p) (S2 r2) := by
  have h1 : S2N r2 = fun ω : Fin n => 0 * ind1N ω + (6 * r2) * ind0N ω + (-3 * r2 ^ 2) := by
    funext ω; unfold S2N; ring
  rw [h1, expValN_linear hn hp]
  unfold expVal S2 ind0 collapse
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

private lemma expValN_embed {n : ℕ} (hn : 3 ≤ n) (q : Fin 3 → ℝ) (f : Fin n → ℝ) :
    expValN (embed q) f = expVal q (fun i => f ⟨i.val, by omega⟩) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  unfold expValN
  have hsupp : ∀ ω : Fin n, ω ∉ ({i0, i1, i2} : Finset (Fin n)) → embed q ω * f ω = 0 := by
    intro ω hω
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
    have hv0 : ω.val ≠ 0 := fun h => hω.1 (Fin.ext h)
    have hv1 : ω.val ≠ 1 := fun h => hω.2.1 (Fin.ext h)
    have hv2 : ω.val ≠ 2 := fun h => hω.2.2 (Fin.ext h)
    simp [embed, hv0, hv1, hv2]
  rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin n))) (fun x _ hx => hsupp x hx)]
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
  simp only [embed, i0, i1, i2, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
  unfold expVal; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring

/-- `SN r ω` is differentiable on `ℝ × ℝ` for every `n` and every `ω : Fin n`. -/
theorem SN_differentiable {n : ℕ} (ω : Fin n) :
    Differentiable ℝ (fun r : ℝ × ℝ => SN r ω) := by
  unfold SN
  have h1 : Differentiable ℝ (fun r : ℝ × ℝ => r.1) := differentiable_fst
  have h2 : Differentiable ℝ (fun r : ℝ × ℝ => r.2) := differentiable_snd
  fun_prop

/-- `SN` is totally nonseparable on every nonempty open `U ⊆ [0, ∞)²` for every `n ≥ 3`. -/
theorem SN_totally_nonseparable {n : ℕ} (hn : 3 ≤ n) {U : Set (ℝ × ℝ)}
    (hopen : IsOpen U) (hne : U.Nonempty)
    (hnonneg : ∀ r ∈ U, 0 ≤ r.1 ∧ 0 ≤ r.2) :
    ¬ ∃ (f1 f2 : ℝ → Fin n → ℝ), ∀ r ∈ U, ∀ ω : Fin n, SN r ω = f1 r.1 ω + f2 r.2 ω := by
  rintro ⟨f1, f2, hsep⟩
  apply S_totally_nonseparable hopen hne hnonneg
  let toN : Fin 3 → Fin n := fun i => ⟨i.val, by omega⟩
  refine ⟨fun x i => f1 x (toN i), fun y i => f2 y (toN i), ?_⟩
  intro r hr i
  have hi := hsep r hr (toN i)
  have heq : S r i = SN r (toN i) := by
    fin_cases i <;> unfold S SN ind0 ind1 ind0N ind1N toN <;> simp
  rw [heq]; exact hi

/-- `gamma1N` is not a link of any ratio of expectations on `Δ_{n-1}` for every `n ≥ 3`. -/
theorem gamma1N_not_ratio_of_expectations {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ (b φ : Fin n → ℝ) (ψ : ℝ → ℝ),
      Function.Injective ψ ∧
      (∀ p, IsDistN p → expValN p b ≠ 0) ∧
      (∀ p, IsDistN p → expValN p φ / expValN p b = ψ (gamma1N hn p)) := by
  rintro ⟨b, φ, ψ, hinj, hbne, hratio⟩
  apply gamma1_not_ratio_of_expectations
  refine ⟨fun i => b ⟨i.val, by omega⟩, fun i => φ ⟨i.val, by omega⟩, ψ, hinj, ?_, ?_⟩
  · intro q hq
    rw [← expValN_embed hn q b]
    exact hbne _ (embed_isDist hn hq)
  · intro q hq
    rw [← expValN_embed hn q φ, ← expValN_embed hn q b]
    have hg : gamma1N hn (embed q) = gamma1 q := by
      unfold gamma1N gamma1; simp [embed]
    rw [← hg]
    exact hratio _ (embed_isDist hn hq)

private lemma gamma1N_eq_collapse {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) :
    gamma1N hn p = gamma1 (collapse hn p) := rfl

private lemma gamma2N_eq_collapse {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) :
    gamma2N hn p = gamma2 (collapse hn p) := rfl

private lemma gammaN_eq_collapse {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ) :
    gammaN hn p = gamma (collapse hn p) := rfl

/-- Main generalized theorem: Frongillo & Kash (2015) Conjecture 14 fails for EVERY `n ≥ 3`
outcomes (with `k = 2`, so interior level sets have dimension `n - 3 ≥ 1` for all `n ≥ 4`),
including explicit `Differentiable ℝ` for the scoring rule `SN`. -/
theorem conjecture14_false_all_n (n : ℕ) (hn : 3 ≤ n) :
    (∀ ω : Fin n, Differentiable ℝ (fun r : ℝ × ℝ => SN r ω)) ∧
    (∀ p, IsDistN p → 0 ≤ gamma1N hn p ∧ gamma1N hn p ≤ 1) ∧
    (∀ p, IsDistN p → 0 ≤ gamma2N hn p ∧ gamma2N hn p ≤ 1) ∧
    (∀ p, IsDistN p → ∀ r1, 0 ≤ r1 →
      3 * (r1 - gamma1N hn p) ^ 2 ≤ expValN p (S1N (gamma1N hn p)) - expValN p (S1N r1)) ∧
    (∀ p, IsDistN p → ∀ r2,
      expValN p (S2N (gamma2N hn p)) - expValN p (S2N r2) = 3 * (r2 - gamma2N hn p) ^ 2) ∧
    (∀ p, IsDistN p → ∀ r : ℝ × ℝ,
      0 ≤ r.1 → r.1 ≤ 1 → 0 ≤ r.2 → r.2 ≤ 1 → r ≠ gammaN hn p →
      expValN p (SN r) < expValN p (SN (gammaN hn p))) ∧
    (∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → (∀ r ∈ U, 0 ≤ r.1 ∧ 0 ≤ r.2) →
      ¬ ∃ (f1 f2 : ℝ → Fin n → ℝ), ∀ r ∈ U, ∀ ω : Fin n, SN r ω = f1 r.1 ω + f2 r.2 ω) ∧
    (¬ ∃ (b φ : Fin n → ℝ) (ψ : ℝ → ℝ),
      Function.Injective ψ ∧
      (∀ p, IsDistN p → expValN p b ≠ 0) ∧
      (∀ p, IsDistN p → expValN p φ / expValN p b = ψ (gamma1N hn p))) := by
  refine ⟨fun ω => SN_differentiable ω, ?_, ?_, ?_, ?_, ?_,
    fun _ ho hne hnn => SN_totally_nonseparable hn ho hne hnn,
    gamma1N_not_ratio_of_expectations hn⟩
  · intro p hp; rw [gamma1N_eq_collapse]; exact gamma1_mem_unit (collapse_isDist hn hp)
  · intro p hp; rw [gamma2N_eq_collapse]; exact gamma2_mem_unit (collapse_isDist hn hp)
  · intro p hp r1 hr1
    rw [gamma1N_eq_collapse, expValN_S1N_eq hn hp, expValN_S1N_eq hn hp]
    exact gamma1_strictly_elicited (collapse_isDist hn hp) hr1
  · intro p hp r2
    rw [gamma2N_eq_collapse, expValN_S2N_eq hn hp, expValN_S2N_eq hn hp]
    exact gamma2_strictly_elicited (collapse_isDist hn hp) r2
  · intro p hp r h1 h2 h3 h4 hne
    rw [gammaN_eq_collapse] at hne ⊢
    rw [expValN_SN_eq hn hp, expValN_SN_eq hn hp]
    exact S_strict_max (collapse_isDist hn hp) h1 h2 h3 h4 hne

end Conj14GeneralN

#print axioms Conj14GeneralN.conjecture14_false_all_n
