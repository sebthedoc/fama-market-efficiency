import Mathlib

set_option autoImplicit false

/-!
# Portable Kernel-Invariance & Full-Path α ≤ 0 Closure Core (Lean Module #46, Flaw #8 Fixed)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the theorem
specification in `wave97-t4pp-portable-invariance/W97_PORTABLE_INVARIANCE.md`
for `T4PP-G4`, with **Carbon Flaw #8 fixed**:

- **Constructive derivation of `mark_duality_lb`:**
  In Wave 98, `mark_duality_lb` was assumed as a field of `DynamicGameKernel`.
  Here we remove it from the structure completely and **derive** both
  `mark_duality_lb_gen` (`gain x / markScoreSup x ≤ expectedBudget F`) and
  `mark_duality_lb` (`1 / markScoreSup x ≤ expectedBudget F` when `1 ≤ gain x`)
  directly from:
  1. A positive normalized linear expectation functional `LinExp Ω`
     (`expect`, `mono`, `map_const_mul`, `map_add`, `map_one`), constructively
     instantiated on any finite probability space via `LinExp.ofPMF`.
  2. The exact deterrence margin definition `D(x; F) = ΔG(x) - E₀[F · s_x]`.
  3. The pointwise `L^∞` upper bound `s_x(ω) ≤ S_M(x)` on the `Q`-invisible slice.
  4. **Finite-space duality sharpness (`finite_mark_duality_exact`):** on any
     finite probability space, if `s` attains `S > 0` at `ω*` with `p ω* > 0`,
     the point-mass limited-liability contract `F* ≥ 0` achieves exact
     deterrence `E₀[F* · s] = 1` with budget `E₀[F*] = 1 / S`.

Sections:
1. `LinExp`, finite probability space constructor `LinExp.ofPMF`, and sharpness.
2. `DynamicGameKernel Ω Action` (NO `mark_duality_lb` field!), derived
   `mark_duality_lb_gen` / `mark_duality_lb`, `portable_kernel_invariance_criterion`,
   `portable_kernel_invariance_squeeze`, `neg_alpha_mark_only_infeasible`,
   `inv_budget_le_mark_score_sup`, `q_visible_ne_zero`, `q_kl_dichotomy`.
3. Gaussian 1D mark-only score peak under variance deflation (`α < 0`).
4. Full-path Duncan–Kailath `Q`-tape Fisher rates & Cauchy–Schwarz horizon scaling.
5. Witness 5 rational anchors (`mpmath.iv`, `dps = 55`) and end-to-end concrete
   finite-space instance built from `LinExp.ofPMF`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.PortableKernelInvariance

/-! ## Section 1: Positive Linear Expectation & Finite-Space Duality -/

/-- A positive, normalized linear expectation functional `E₀ : (Ω → ℝ) → ℝ`. -/
structure LinExp (Ω : Type*) where
  /-- Expectation operator `E₀[f]`. -/
  expect : (Ω → ℝ) → ℝ
  /-- Monotonicity: `f ≤ g` pointwise implies `E₀[f] ≤ E₀[g]`. -/
  mono : ∀ {f g : Ω → ℝ}, (∀ ω, f ω ≤ g ω) → expect f ≤ expect g
  /-- Positive/real homogeneity: `E₀[c · f] = c · E₀[f]`. -/
  map_const_mul : ∀ (c : ℝ) (f : Ω → ℝ), expect (fun ω => c * f ω) = c * expect f
  /-- Additivity: `E₀[f + g] = E₀[f] + E₀[g]`. -/
  map_add : ∀ (f g : Ω → ℝ), expect (fun ω => f ω + g ω) = expect f + expect g
  /-- Normalization: `E₀[1] = 1`. -/
  map_one : expect (fun _ => 1) = 1

/-- Linearity gives `E₀[0] = 0`. -/
theorem LinExp.map_zero {Ω : Type*} (E : LinExp Ω) :
    E.expect (fun _ => 0) = 0 := by
  have h := E.map_const_mul 0 (fun _ => 1)
  simpa using h

/-- Monotonicity preserves nonnegativity: `0 ≤ f → 0 ≤ E₀[f]`. -/
theorem LinExp.expect_nonneg {Ω : Type*} (E : LinExp Ω)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ E.expect f := by
  have h := E.mono hf
  rwa [E.map_zero] at h

/-- **Hölder `(L¹, L^∞)` / mark-duality inequality:**
    for any `F ≥ 0` and `g ≤ M` pointwise, `E₀[F · g] ≤ M · E₀[F]`. -/
theorem LinExp.expect_mul_le_sup_mul {Ω : Type*} (E : LinExp Ω)
    {F g : Ω → ℝ} {M : ℝ} (hF : ∀ ω, 0 ≤ F ω) (hg : ∀ ω, g ω ≤ M) :
    E.expect (fun ω => F ω * g ω) ≤ M * E.expect F := by
  have hpt : ∀ ω, F ω * g ω ≤ M * F ω := by
    intro ω
    have hmul : F ω * g ω ≤ F ω * M := mul_le_mul_of_nonneg_left (hg ω) (hF ω)
    linarith
  calc E.expect (fun ω => F ω * g ω)
      ≤ E.expect (fun ω => M * F ω) := E.mono hpt
    _ = M * E.expect F := E.map_const_mul M F

/-- Constructive `LinExp` on any finite probability space `[Fintype Ω]` with PMF `p`. -/
def LinExp.ofPMF {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω : Ω, p ω = 1) : LinExp Ω where
  expect f := ∑ ω : Ω, p ω * f ω
  mono hfg := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (hp ω)
  map_const_mul c f := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  map_add f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    ring
  map_one := by
    simp only [mul_one]
    exact hsum

/-- **Finite-space `L^∞` duality attainment (sharpness):**
    if a score `s` attains `S > 0` at `ω*` with `p(ω*) > 0`, the point-mass
    limited-liability contract `F* ≥ 0` satisfies `E₀[F* · s] = 1` and `E₀[F*] = 1 / S`. -/
theorem finite_mark_duality_exact {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω : Ω, p ω = 1)
    (s : Ω → ℝ) {ω_star : Ω} {S : ℝ}
    (hp_pos : 0 < p ω_star) (hS_pos : 0 < S) (hs_att : s ω_star = S) :
    let E := LinExp.ofPMF p hp hsum
    let F_star : Ω → ℝ := fun ω => if ω = ω_star then 1 / (p ω_star * S) else 0
    (∀ ω, 0 ≤ F_star ω) ∧
      E.expect (fun ω => F_star ω * s ω) = 1 ∧
      E.expect F_star = 1 / S := by
  intro E F_star
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    dsimp [F_star]
    split_ifs
    · positivity
    · exact le_refl 0
  · dsimp [E, LinExp.ofPMF, F_star]
    have hterm : ∀ ω : Ω,
        p ω * ((if ω = ω_star then 1 / (p ω_star * S) else 0) * s ω) =
          if ω = ω_star then 1 else 0 := by
      intro ω
      split_ifs with h
      · subst h
        rw [hs_att]
        have hpne : p ω ≠ 0 := ne_of_gt hp_pos
        have hSne : S ≠ 0 := ne_of_gt hS_pos
        field_simp [hpne, hSne]
      · ring
    simp_rw [hterm]
    simp
  · dsimp [E, LinExp.ofPMF, F_star]
    have hterm : ∀ ω : Ω,
        p ω * (if ω = ω_star then 1 / (p ω_star * S) else 0) =
          if ω = ω_star then 1 / S else 0 := by
      intro ω
      split_ifs with h
      · subst h
        have hpne : p ω ≠ 0 := ne_of_gt hp_pos
        have hSne : S ≠ 0 := ne_of_gt hS_pos
        field_simp [hpne, hSne]
      · ring
    simp_rw [hterm]
    simp

/-! ## Section 2: Dynamic Game Kernel & Derived Portable Kernel-Invariance Criterion -/

/-- Abstract dynamic game kernel over an observation path space `Ω = (Q_{[0,H]}, S, M_S)`.
    Unlike Wave 98, `mark_duality_lb` is NOT a structure field: it is derived
    as a theorem directly from `E0 : LinExp Ω` and `score_le_markScoreSup`. -/
structure DynamicGameKernel (Ω Action : Type*) where
  /-- Positive normalized equilibrium expectation operator `E_0[·]`. -/
  E0 : LinExp Ω
  /-- Deterrence gain `ΔG(x)` for deviation `x`. -/
  gain : Action → ℝ
  /-- Likelihood-ratio / mark-only score `s_x(ω) = L_x(ω) - 1`. -/
  score : Action → Ω → ℝ
  /-- Public `Q`-tape KL divergence `C(x) = KL(P_x^Q ‖ P_0^Q)`. -/
  qTapeKL : Action → ℝ
  /-- Nonnegativity of KL divergence. -/
  qTapeKL_nonneg : ∀ x, 0 ≤ qTapeKL x
  /-- Exact `L^∞` mark-only score supremum `S_M(x)` on the `Q`-invisible slice `C(x) = 0`. -/
  markScoreSup : Action → ℝ
  /-- Pointwise `L^∞` score bound on the `Q`-invisible slice `C(x) = 0`. -/
  score_le_markScoreSup : ∀ x, qTapeKL x = 0 → ∀ ω, score x ω ≤ markScoreSup x

/-- Expected equilibrium budget `E_0[F]`. -/
def DynamicGameKernel.expectedBudget {Ω Action : Type*}
    (G : DynamicGameKernel Ω Action) (F : Ω → ℝ) : ℝ :=
  G.E0.expect F

/-- Exact game deterrence margin `D(x; F) = ΔG(x) - E_0[F · s_x]`. -/
def DynamicGameKernel.margin {Ω Action : Type*}
    (G : DynamicGameKernel Ω Action) (x : Action) (F : Ω → ℝ) : ℝ :=
  G.gain x - G.E0.expect (fun ω => F ω * G.score x ω)

/-- **Derived `L^∞` mark-duality lower bound (general gain `ΔG(x)`):**
    derived directly from `LinExp.expect_mul_le_sup_mul` and `score_le_markScoreSup`. -/
theorem DynamicGameKernel.mark_duality_lb_gen
    {Ω Action : Type*} (G : DynamicGameKernel Ω Action)
    (x : Action) (F : Ω → ℝ)
    (hFnn : ∀ ω, 0 ≤ F ω)
    (hDet : ∀ x', G.margin x' F ≤ 0)
    (hQ : G.qTapeKL x = 0)
    (hSpos : 0 < G.markScoreSup x) :
    G.gain x / G.markScoreSup x ≤ G.expectedBudget F := by
  have h1 : G.gain x ≤ G.E0.expect (fun ω => F ω * G.score x ω) := by
    have h := hDet x
    unfold DynamicGameKernel.margin at h
    linarith
  have h2 : G.E0.expect (fun ω => F ω * G.score x ω) ≤ G.markScoreSup x * G.E0.expect F :=
    G.E0.expect_mul_le_sup_mul hFnn (G.score_le_markScoreSup x hQ)
  have h3 : G.gain x ≤ G.markScoreSup x * G.E0.expect F := le_trans h1 h2
  unfold DynamicGameKernel.expectedBudget
  rw [div_le_iff₀ hSpos]
  linarith

/-- **Derived `L^∞` mark-duality lower bound (unit-normalized gain `1 ≤ ΔG(x)`):**
    replaces the assumed structure field from Wave 98 with a fully proved theorem. -/
theorem DynamicGameKernel.mark_duality_lb
    {Ω Action : Type*} (G : DynamicGameKernel Ω Action)
    (x : Action) (F : Ω → ℝ)
    (hFnn : ∀ ω, 0 ≤ F ω)
    (hDet : ∀ x', G.margin x' F ≤ 0)
    (hQ : G.qTapeKL x = 0)
    (hSpos : 0 < G.markScoreSup x)
    (hgain : 1 ≤ G.gain x) :
    1 / G.markScoreSup x ≤ G.expectedBudget F := by
  have hgen := G.mark_duality_lb_gen x F hFnn hDet hQ hSpos
  have hdiv : 1 / G.markScoreSup x ≤ G.gain x / G.markScoreSup x :=
    div_le_div_of_nonneg_right hgain (le_of_lt hSpos)
  exact le_trans hdiv hgen

/-- Dynamic implementability threshold predicate for `B_crit^A(P_θ, P_ζ; H) ≤ B`. -/
def isFeasible {Ω Action : Type*} (G : DynamicGameKernel Ω Action) (B : ℝ) : Prop :=
  ∃ F : Ω → ℝ, (∀ ω, 0 ≤ F ω) ∧ G.expectedBudget F ≤ B ∧ ∀ x : Action, G.margin x F ≤ 0

/-- Monotonicity of feasibility in the budget `B`. -/
theorem isFeasible_mono {Ω Action : Type*} (G : DynamicGameKernel Ω Action)
    {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (h : isFeasible G B₁) : isFeasible G B₂ := by
  rcases h with ⟨F, hFnn, hBud, hDet⟩
  exact ⟨F, hFnn, le_trans hBud hB, hDet⟩

/-- **Abstract Portable Kernel-Invariance Criterion (`#46`):**
    (a) Universal lower bound: if ANY `Q`-invisible control `x` has `1 ≤ gain x` and
        strictly positive `markScoreSup x` with `B_lb ≤ 1 / S_M(x)`, then every
        feasible budget satisfies `B_lb ≤ B`.
    (b) Sandwich inequality: given a matching upper-bound certificate `isFeasible G B_ub`,
        we have `B_lb ≤ B_ub`. -/
theorem portable_kernel_invariance_criterion
    {Ω Action : Type*} (G : DynamicGameKernel Ω Action) (B_lb B_ub : ℝ)
    (h_lb : ∃ x : Action, G.qTapeKL x = 0 ∧ 0 < G.markScoreSup x ∧
      1 ≤ G.gain x ∧ B_lb ≤ 1 / G.markScoreSup x)
    (h_ub : isFeasible G B_ub) :
    (∀ B : ℝ, isFeasible G B → B_lb ≤ B) ∧ B_lb ≤ B_ub := by
  have hall : ∀ B : ℝ, isFeasible G B → B_lb ≤ B := by
    intro B hB
    rcases h_lb with ⟨x, hQ, hSpos, hgain, hBlb⟩
    rcases hB with ⟨F, hFnn, hBudget, hDeter⟩
    have hdu := G.mark_duality_lb x F hFnn hDeter hQ hSpos hgain
    linarith
  exact ⟨hall, hall B_ub h_ub⟩

/-- Gap-squeeze corollary: if `B_ub - B_lb ≤ δ`, then any feasible `B ≤ B_ub` satisfies
    `B_lb ≤ B ∧ B - B_lb ≤ δ`. -/
theorem portable_kernel_invariance_squeeze
    {Ω Action : Type*} (G : DynamicGameKernel Ω Action) (B_lb B_ub δ : ℝ)
    (h_lb : ∃ x : Action, G.qTapeKL x = 0 ∧ 0 < G.markScoreSup x ∧
      1 ≤ G.gain x ∧ B_lb ≤ 1 / G.markScoreSup x)
    (h_ub : isFeasible G B_ub)
    (hgap : B_ub - B_lb ≤ δ) :
    ∀ B : ℝ, isFeasible G B → B ≤ B_ub → B_lb ≤ B ∧ B - B_lb ≤ δ := by
  have hcrit := (portable_kernel_invariance_criterion G B_lb B_ub h_lb h_ub).1
  intro B hB hle
  have hlo := hcrit B hB
  exact ⟨hlo, by linarith⟩

/-- **Corollary (`α ≤ 0` mark-only obstruction):**
    If a strictly `Q`-invisible variance-deflating control satisfies `1 ≤ gain x` and
    `B_W5 < 1 / S_M(x)`, then `isFeasible G B_W5` is strictly false. -/
theorem neg_alpha_mark_only_infeasible
    {Ω Action : Type*} (G : DynamicGameKernel Ω Action) (B_W5 : ℝ)
    (x : Action) (hQ : G.qTapeKL x = 0) (hSpos : 0 < G.markScoreSup x)
    (hgain : 1 ≤ G.gain x)
    (hgt : B_W5 < 1 / G.markScoreSup x) :
    ¬ isFeasible G B_W5 := by
  intro hFeas
  rcases hFeas with ⟨F, hFnn, hBudget, hDeter⟩
  have hdu := G.mark_duality_lb x F hFnn hDeter hQ hSpos hgain
  linarith

/-- Contrapositive: feasibility at budget `B > 0` forces `1 / B ≤ S_M(x)` on the
    entire `Q`-invisible slice with positive `S_M(x)` and `1 ≤ gain x`. -/
theorem inv_budget_le_mark_score_sup
    {Ω Action : Type*} (G : DynamicGameKernel Ω Action) {B : ℝ} (hBpos : 0 < B)
    (hFeas : isFeasible G B) (x : Action) (hQ : G.qTapeKL x = 0)
    (hSpos : 0 < G.markScoreSup x) (hgain : 1 ≤ G.gain x) :
    1 / B ≤ G.markScoreSup x := by
  rcases hFeas with ⟨F, hFnn, hBudget, hDeter⟩
  have hdu := G.mark_duality_lb x F hFnn hDeter hQ hSpos hgain
  have hle : 1 / G.markScoreSup x ≤ B := le_trans hdu hBudget
  have h1 : 1 ≤ B * G.markScoreSup x := by
    rwa [div_le_iff₀ hSpos] at hle
  rwa [div_le_iff₀ hBpos, mul_comm]

/-- Strictly positive `Q`-tape KL divergence places an action outside the `Q`-invisible slice. -/
theorem q_visible_ne_zero {Ω Action : Type*} (G : DynamicGameKernel Ω Action)
    {x : Action} (hpos : 0 < G.qTapeKL x) : G.qTapeKL x ≠ 0 :=
  ne_of_gt hpos

/-- Dichotomy: every admissible action is either strictly `Q`-invisible (`C(x) = 0`)
    or strictly `Q`-visible (`C(x) > 0`). -/
theorem q_kl_dichotomy {Ω Action : Type*} (G : DynamicGameKernel Ω Action) (x : Action) :
    G.qTapeKL x = 0 ∨ 0 < G.qTapeKL x :=
  eq_or_lt_of_le (G.qTapeKL_nonneg x) |>.elim (fun h => Or.inl h.symm) Or.inr

/-! ## Section 3: Gaussian 1D Mark-Only Score Peak Under Variance Deflation -/

/-- Exact 1D Gaussian marginal score under variance deflation `α̃ = -|α̃| < 0`:
    `s_M(m) = -(|α̃| / (2 s_v²)) * (m² / s_v² - 1) + (β̃ K / s_v²) * m`. -/
noncomputable def gaussNegAlphaScore (s_v2 abs_a bk m : ℝ) : ℝ :=
  -(abs_a / (2 * s_v2)) * (m ^ 2 / s_v2 - 1) + (bk / s_v2) * m

/-- Closed-form global maximum of `gaussNegAlphaScore`:
    `S_max^Gauss = |α̃| / (2 s_v²) + (β̃ K)² / (2 |α̃|)`. -/
noncomputable def gaussNegAlphaPeak (s_v2 abs_a bk : ℝ) : ℝ :=
  abs_a / (2 * s_v2) + bk ^ 2 / (2 * abs_a)

/-- Exact maximizer `m* = (β̃ K s_v²) / |α̃|`. -/
noncomputable def gaussNegAlphaArgmax (s_v2 abs_a bk : ℝ) : ℝ :=
  bk * s_v2 / abs_a

/-- Completing-the-square identity for the Gaussian `α < 0` score. -/
theorem gaussNegAlphaScore_eq_peak_sub_sq
    {s_v2 abs_a bk m : ℝ} (hs : s_v2 ≠ 0) (ha : abs_a ≠ 0) :
    gaussNegAlphaScore s_v2 abs_a bk m =
      gaussNegAlphaPeak s_v2 abs_a bk -
        (abs_a / (2 * s_v2 ^ 2)) * (m - gaussNegAlphaArgmax s_v2 abs_a bk) ^ 2 := by
  unfold gaussNegAlphaScore gaussNegAlphaPeak gaussNegAlphaArgmax
  field_simp [hs, ha]
  ring

/-- **Global upper bound:** for all `m ∈ ℝ`, `gaussNegAlphaScore ≤ gaussNegAlphaPeak`. -/
theorem gaussNegAlphaScore_le_peak
    {s_v2 abs_a bk m : ℝ} (hs : 0 < s_v2) (ha : 0 < abs_a) :
    gaussNegAlphaScore s_v2 abs_a bk m ≤ gaussNegAlphaPeak s_v2 abs_a bk := by
  rw [gaussNegAlphaScore_eq_peak_sub_sq (ne_of_gt hs) (ne_of_gt ha)]
  have hnonneg : 0 ≤ (abs_a / (2 * s_v2 ^ 2)) * (m - gaussNegAlphaArgmax s_v2 abs_a bk) ^ 2 := by
    positivity
  linarith

/-- **Exact attainment:** the peak is attained at `m* = bk * s_v2 / abs_a`. -/
theorem gaussNegAlphaScore_attained
    {s_v2 abs_a bk : ℝ} (hs : s_v2 ≠ 0) (ha : abs_a ≠ 0) :
    gaussNegAlphaScore s_v2 abs_a bk (gaussNegAlphaArgmax s_v2 abs_a bk) =
      gaussNegAlphaPeak s_v2 abs_a bk := by
  rw [gaussNegAlphaScore_eq_peak_sub_sq hs ha]
  ring

/-- Strict positivity of the Gaussian `α < 0` peak for `s_v2 > 0, abs_a > 0`. -/
theorem gaussNegAlphaPeak_pos
    {s_v2 abs_a bk : ℝ} (hs : 0 < s_v2) (ha : 0 < abs_a) :
    0 < gaussNegAlphaPeak s_v2 abs_a bk := by
  unfold gaussNegAlphaPeak
  have h1 : 0 < abs_a / (2 * s_v2) := by positivity
  have h2 : 0 ≤ bk ^ 2 / (2 * abs_a) := by positivity
  linarith

/-- Infeasibility corollary when a `Q`-invisible Gaussian `α < 0` strategy achieves
    `markScoreSup x = gaussNegAlphaPeak s_v2 abs_a bk < 1 / B_W5` and `1 ≤ gain x`. -/
theorem gauss_neg_alpha_infeasible
    {Ω Action : Type*} (G : DynamicGameKernel Ω Action)
    {B_W5 s_v2 abs_a bk : ℝ} (hs : 0 < s_v2) (ha : 0 < abs_a)
    (x : Action) (hQ : G.qTapeKL x = 0) (hgain : 1 ≤ G.gain x)
    (hS : G.markScoreSup x = gaussNegAlphaPeak s_v2 abs_a bk)
    (hgt : B_W5 < 1 / gaussNegAlphaPeak s_v2 abs_a bk) :
    ¬ isFeasible G B_W5 := by
  apply neg_alpha_mark_only_infeasible G B_W5 x hQ
  · rw [hS]; exact gaussNegAlphaPeak_pos hs ha
  · exact hgain
  · rw [hS]; exact hgt

/-! ## Section 4: Full-Path Duncan–Kailath `Q`-Tape Fisher Rates & Horizon Scaling -/

/-- Exact 1D OU stationary `Q`-tape Fisher information rate for latent scale `V`:
    `i_Q^scale(V) = (b_v⁴ * (P'(V))²) / (2 * σ_z⁴ * d(V))`. -/
noncomputable def ouScaleFisherRate (b_v P_prime_V sigma_z d_V : ℝ) : ℝ :=
  (b_v ^ 4 * P_prime_V ^ 2) / (2 * sigma_z ^ 4 * d_V)

/-- **Exact 1D OU stationary Fisher rate positivity** (W97 §3):
    links Duncan–Kailath `Q`-tape likelihood rate to strict horizon scaling `i_Q · H`. -/
theorem ou_scale_fisher_rate_pos
    (b_v P_prime_V sigma_z d_V : ℝ)
    (hb : 0 < b_v) (hPp : 0 < P_prime_V) (hsz : 0 < sigma_z) (hd : 0 < d_V) :
    0 < (b_v ^ 4 * P_prime_V ^ 2) / (2 * sigma_z ^ 4 * d_V) := by
  positivity

/-- Nonnegativity of `ouScaleFisherRate` for any `b_v, P'(V)` whenever `σ_z > 0, d(V) > 0`. -/
theorem ou_scale_fisher_rate_nonneg
    (b_v P_prime_V sigma_z d_V : ℝ) (hsz : 0 < sigma_z) (hd : 0 < d_V) :
    0 ≤ ouScaleFisherRate b_v P_prime_V sigma_z d_V := by
  unfold ouScaleFisherRate
  positivity

/-- Exact vanishing characterization: `i_Q^scale(V) = 0 ↔ b_v = 0 ∨ P'(V) = 0`. -/
theorem ou_scale_fisher_rate_eq_zero_iff
    (b_v P_prime_V sigma_z d_V : ℝ) (hsz : 0 < sigma_z) (hd : 0 < d_V) :
    ouScaleFisherRate b_v P_prime_V sigma_z d_V = 0 ↔ b_v = 0 ∨ P_prime_V = 0 := by
  unfold ouScaleFisherRate
  have hden : (2 * sigma_z ^ 4 * d_V) ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  simp only [hden, or_false, mul_eq_zero, pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0),
    pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)]

/-- Exact 2×2 Lyapunov gain-shift `Q`-tape Fisher information rate:
    `i_Q^gain(b_v) = (s₁₁ + 2 b_v s₁₂ + b_v² s₂₂) / σ_z²`. -/
noncomputable def gainFisherRate (s11 s12 s22 b_v sigma_z : ℝ) : ℝ :=
  (s11 + 2 * b_v * s12 + b_v ^ 2 * s22) / sigma_z ^ 2

/-- Nonnegativity of `gainFisherRate` for any symmetric PSD 2×2 Lyapunov covariance
    (`s₁₁ ≥ 0`, `s₂₂ ≥ 0`, `s₁₂² ≤ s₁₁ s₂₂`) and `σ_z > 0`. -/
theorem gain_fisher_rate_nonneg_of_psd
    {s11 s12 s22 b_v sigma_z : ℝ} (h11 : 0 ≤ s11) (h22 : 0 ≤ s22)
    (hdet : s12 ^ 2 ≤ s11 * s22) (hsz : 0 < sigma_z) :
    0 ≤ gainFisherRate s11 s12 s22 b_v sigma_z := by
  unfold gainFisherRate
  apply div_nonneg _ (by positivity)
  by_cases h0 : s11 = 0
  · subst h0
    have h12 : s12 = 0 := by nlinarith [sq_nonneg s12]
    subst h12
    have hmul : 0 ≤ b_v ^ 2 * s22 := by positivity
    linarith
  · have hpos : 0 < s11 := lt_of_le_of_ne h11 (Ne.symm h0)
    have hsq : 0 ≤ (s11 + b_v * s12) ^ 2 + b_v ^ 2 * (s11 * s22 - s12 ^ 2) := by
      nlinarith [sq_nonneg (s11 + b_v * s12), sq_nonneg b_v]
    nlinarith [hsq, hpos]

/-- Cauchy–Schwarz pointwise-bounded contract horizon equivalence:
    `2 / √(i_Q * H + I_M) < B ↔ 4 / B² < i_Q * H + I_M`. -/
theorem cauchy_schwarz_horizon_iff
    {i_Q H I_M B : ℝ} (hB : 0 < B) (hden : 0 < i_Q * H + I_M) :
    2 / Real.sqrt (i_Q * H + I_M) < B ↔ 4 / B ^ 2 < i_Q * H + I_M := by
  have hsqpos : 0 < Real.sqrt (i_Q * H + I_M) := Real.sqrt_pos.mpr hden
  rw [div_lt_iff₀ hsqpos, div_lt_iff₀ (by positivity : 0 < B ^ 2)]
  constructor
  · intro h
    have h2 : (2 : ℝ) ^ 2 < (B * Real.sqrt (i_Q * H + I_M)) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (le_of_lt hden)] at h2
    linarith
  · intro h
    have h2 : (2 : ℝ) ^ 2 < (B * Real.sqrt (i_Q * H + I_M)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hden)]
      linarith
    nlinarith [mul_pos hB hsqpos]

/-! ## Section 5: Witness 5 Rational Anchors (`mpmath.iv`, `dps = 55`) -/

/-- Witness 5 budget `B_W5 = 0.069676862997311709` (rational anchor). -/
noncomputable def w5_B_rat : ℝ := 69676862997311709 / 1000000000000000000

/-- `14.351966 < 1 / B_W5 < 14.351967`. -/
theorem w5_inv_B_bracket :
    (14351966 : ℝ) / 1000000 < 1 / w5_B_rat ∧ 1 / w5_B_rat < (14351967 : ℝ) / 1000000 := by
  unfold w5_B_rat
  norm_num

/-- Student-`t_ν` 2-sided lower bound `0.255995 > B_W5` (all 7 `t_ν` laws). -/
theorem w5_student_t_twosided_lb_gt_B_W5 :
    w5_B_rat < (255995 : ℝ) / 1000000 := by
  unfold w5_B_rat
  norm_num

/-- Student-`t_ν` causal lower bound `0.429001 > B_W5` (all 7 `t_ν` laws). -/
theorem w5_student_t_causal_lb_gt_B_W5 :
    w5_B_rat < (429001 : ℝ) / 1000000 := by
  unfold w5_B_rat
  norm_num

/-- Gaussian 1D mark-only `α = -α_{1p}` certified peak check:
    with rational upper bounds `s_v2 = 0.116383`, `|α̃| = 0.599`, `β̃ K = 1.28`,
    `gaussNegAlphaPeak < 3.941 < 1 / B_W5`, so `1 / S_max^Gauss > B_W5`. -/
theorem w5_gauss_neg_alpha_infeas_anchor :
    w5_B_rat < 1 / gaussNegAlphaPeak (116383 / 1000000) (599 / 1000) (128 / 100) := by
  unfold w5_B_rat gaussNegAlphaPeak
  norm_num

/-- Witness 5 `Q`-tape Cauchy–Schwarz threshold `4 / B_W5² < 824`. -/
theorem w5_cs_threshold_lt_824 :
    4 / w5_B_rat ^ 2 < (824 : ℝ) := by
  unfold w5_B_rat
  norm_num

/-- Witness 5 gain-shift horizon check: `0.1059495 * 7715 > 817` (and `< 818`). -/
theorem w5_gain_horizon_product :
    (817 : ℝ) < (1059495 : ℝ) / 10000000 * 7715 := by
  norm_num

/-- Witness 5 scale-`V` horizon check: `0.5827225 * 1403 > 817`. -/
theorem w5_scale_horizon_product :
    (817 : ℝ) < (5827225 : ℝ) / 10000000 * 1403 := by
  norm_num

/-- Concrete finite Witness 5 instance built directly from `LinExp.ofPMF` (zero assumed
    `mark_duality_lb` field!), verifying `neg_alpha_mark_only_infeasible` end-to-end. -/
theorem w5_concrete_neg_alpha_instance_infeasible :
    let E : LinExp Unit := LinExp.ofPMF (fun _ => 1) (fun _ => zero_le_one) (by simp)
    let G : DynamicGameKernel Unit Unit := {
      E0 := E
      gain := fun _ => 1
      score := fun _ _ => (255995 / 1000000 : ℝ)⁻¹
      qTapeKL := fun _ => 0
      qTapeKL_nonneg := fun _ => le_refl 0
      markScoreSup := fun _ => (255995 / 1000000 : ℝ)⁻¹
      score_le_markScoreSup := fun _ _ _ => le_refl _
    }
    ¬ isFeasible G w5_B_rat := by
  intro E G
  apply neg_alpha_mark_only_infeasible G w5_B_rat () rfl (by dsimp [G]; norm_num) (le_refl 1)
  dsimp [G]
  rw [one_div, inv_inv]
  exact w5_student_t_twosided_lb_gt_B_W5

end Fama.PortableKernelInvariance
