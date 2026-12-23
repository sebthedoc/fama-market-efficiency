import Mathlib

set_option autoImplicit false

/-!
# Full-A Clawback Deterrence Dichotomy Core (Lean Module #43, Wave 99 Patched)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the abstract
clawback deterrence margin duality, exhaustive Branch 1A / Branch 1B
dichotomy, curvature sign-flip fix, and indefinite-score divergence obstruction
for `T4P-G1`.

**Wave 99 Patch Summary (fixing semantic bridge defects M1 & M2 from `W99_BRIDGE_LEAN_43_45.md`):**
- **M1:** Added explicit Radon–Nikodym nonnegativity hypothesis `hL0 : ∀ i, 0 ≤ L i`
  to both `fin_ceiling_attained` and `fin_single_deviation_dichotomy`. Replaced the
  invalid negative likelihood ratio witness (`p₀ = 1/10`, `L = (21, -11/9)`) in
  `w5_two_state_branch1A_attained` with the strictly valid nonnegative likelihood
  ratio `p₀ = 1/25, p₁ = 24/25`, `L = (21, 1/6)` (`L i ≥ 0` and `E₀[L] = 1` proved
  explicitly inside the theorem conclusion).
- **M2:** Added `W95_FULL_A_DICHOTOMY.md` §5 specification Theorems:
  - **43.3** `curvature_sign_flip` (plus Witness 5 instance `w5_curvature_sign_flip`)
  - **43.4** `indefinite_score_both_signs_unbounded` (plus Witness 5 instance
    `w5_indefinite_score_both_signs_unbounded`).

**Scope note (L1/L2 transparency):**
`LinExp Ω` formalizes linear, monotone, normalized expectation over `Ω → ℝ`
(exact for `FinProb n`; does not formalize Lebesgue measurability, `L¹` integrability,
`a.e.` equality, or `ess_sup` on general probability spaces). The finite-space
theorems cover single deviations rather than uniform domination over infinite `A`.
Witness 5 ratio anchors `3.0215`, `4.5107`, and `1.4427` trace to earlier waves
(e.g. `wave90-t4p-esssup-div/`).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.FullADichotomy

/-! ## Section 1: Abstract Linear Expectation Functional & Deterrence Margin -/

/-- Minimal linear, monotone, normalized expectation functional on `Ω → ℝ`. -/
structure LinExp (Ω : Type*) where
  E : (Ω → ℝ) → ℝ
  E_const : ∀ c : ℝ, E (fun _ => c) = c
  E_add : ∀ f g : Ω → ℝ, E (fun ω => f ω + g ω) = E f + E g
  E_smul : ∀ (c : ℝ) (f : Ω → ℝ), E (fun ω => c * f ω) = c * E f
  E_mono : ∀ f g : Ω → ℝ, (∀ ω, f ω ≤ g ω) → E f ≤ E g

namespace LinExp

variable {Ω : Type*} (μE : LinExp Ω)

theorem E_zero : μE.E (fun _ => 0) = 0 := μE.E_const 0

theorem E_sub (f g : Ω → ℝ) :
    μE.E (fun ω => f ω - g ω) = μE.E f - μE.E g := by
  have h : (fun ω => f ω - g ω) = (fun ω => f ω + (-1 : ℝ) * g ω) := by
    funext ω; ring
  rw [h, μE.E_add, μE.E_smul]
  ring

theorem E_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ μE.E f := by
  simpa [μE.E_zero] using μE.E_mono (fun _ => 0) f hf

theorem E_le_const {f : Ω → ℝ} {c : ℝ} (hf : ∀ ω, f ω ≤ c) : μE.E f ≤ c := by
  simpa [μE.E_const] using μE.E_mono f (fun _ => c) hf

theorem E_likelihood_sub_one {L : Ω → ℝ} (hL : μE.E L = 1) :
    μE.E (fun ω => L ω - 1) = 0 := by
  rw [μE.E_sub, hL, μE.E_const 1, sub_self]

end LinExp

/-- Exact clawback deterrence margin: `D(x; F) = (G(x) - J₀) - E₀[F (L_x - 1)]`. -/
def margin {Ω : Type*} (μE : LinExp Ω) (ΔG : ℝ) (F L : Ω → ℝ) : ℝ :=
  ΔG - μE.E (fun ω => F ω * (L ω - 1))

/-- Expanded profit form `margin (G - J₀) μE F L = (G - J₀) - E₀[F (L - 1)]`. -/
theorem margin_eq_profit_form {Ω : Type*} (μE : LinExp Ω) (G J₀ : ℝ) (F L : Ω → ℝ) :
    margin μE (G - J₀) F L = (G - J₀) - μE.E (fun ω => F ω * (L ω - 1)) := rfl

/-- Zero profit gain and zero contract yield zero deterrence margin. -/
theorem margin_zero_contract {Ω : Type*} (μE : LinExp Ω) (ΔG : ℝ) (L : Ω → ℝ) :
    margin μE ΔG (fun _ => 0) L = ΔG := by
  unfold margin
  simp [μE.E_zero]

/-- Constant clawback `F ≡ c` against any unbiased likelihood ratio (`E L = 1`) yields `margin = ΔG`. -/
theorem margin_const_contract {Ω : Type*} (μE : LinExp Ω) (ΔG c : ℝ) {L : Ω → ℝ}
    (hL : μE.E L = 1) :
    margin μE ΔG (fun _ => c) L = ΔG := by
  unfold margin
  rw [μE.E_smul, μE.E_likelihood_sub_one hL, mul_zero, sub_zero]

/-- Monotonicity of deterrence margin in trading profit gain `ΔG`. -/
theorem margin_mono_gain {Ω : Type*} (μE : LinExp Ω) {ΔG₁ ΔG₂ : ℝ} (h : ΔG₁ ≤ ΔG₂)
    (F L : Ω → ℝ) :
    margin μE ΔG₁ F L ≤ margin μE ΔG₂ F L := by
  unfold margin
  linarith

/-- Strict monotonicity of deterrence margin in trading profit gain `ΔG`. -/
theorem margin_strict_mono_gain {Ω : Type*} (μE : LinExp Ω) {ΔG₁ ΔG₂ : ℝ} (h : ΔG₁ < ΔG₂)
    (F L : Ω → ℝ) :
    margin μE ΔG₁ F L < margin μE ΔG₂ F L := by
  unfold margin
  linarith

/-- Scaling invariance of the deterrence margin under joint scaling of `(ΔG, F)`. -/
theorem margin_scale {Ω : Type*} (μE : LinExp Ω) (c ΔG : ℝ) (F L : Ω → ℝ) :
    margin μE (c * ΔG) (fun ω => c * F ω) L = c * margin μE ΔG F L := by
  unfold margin
  have h : (fun ω => c * F ω * (L ω - 1)) = (fun ω => c * (F ω * (L ω - 1))) := by
    funext ω; ring
  rw [h, μE.E_smul]
  ring

/-- Core upper bound on expected clawback penalty under `F ≥ 0`, `E F ≤ B`, `L - 1 ≤ M`. -/
theorem expected_penalty_le_BM {Ω : Type*} (μE : LinExp Ω) {B M : ℝ}
    {F L : Ω → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) (hFB : μE.E F ≤ B)
    (hLM : ∀ ω, L ω - 1 ≤ M) (hM0 : 0 ≤ M) :
    μE.E (fun ω => F ω * (L ω - 1)) ≤ B * M := by
  have h1 : μE.E (fun ω => F ω * (L ω - 1)) ≤ μE.E (fun ω => M * F ω) := by
    apply μE.E_mono
    intro ω
    have := mul_le_mul_of_nonneg_left (hLM ω) (hF0 ω)
    linarith
  rw [μE.E_smul] at h1
  have h2 : M * μE.E F ≤ M * B := mul_le_mul_of_nonneg_left hFB hM0
  linarith

/-- Variant of `expected_penalty_le_BM` that does not require `M ≥ 0` when `F ≥ 0` and `E L = 1`. -/
theorem expected_penalty_le_BM_nonneg_sup {Ω : Type*} (μE : LinExp Ω) {B M : ℝ}
    {F L : Ω → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) (hFB : μE.E F ≤ B)
    (hL : μE.E L = 1) (hLM : ∀ ω, L ω - 1 ≤ M) :
    μE.E (fun ω => F ω * (L ω - 1)) ≤ B * M := by
  have hM0 : 0 ≤ M := by
    have h0 : 0 ≤ μE.E (fun ω => M - (L ω - 1)) :=
      μE.E_nonneg (fun ω => sub_nonneg.mpr (hLM ω))
    rw [μE.E_sub, μE.E_const M, μE.E_likelihood_sub_one hL, sub_zero] at h0
    exact h0
  exact expected_penalty_le_BM μE hF0 hFB hLM hM0

/-! ## Section 2: Branch 1B — Essential-Supremum Divergence / Impossibility -/

/-- Exact ratio equivalence: `M / ΔG < 1 / B ↔ B * M < ΔG` for `ΔG > 0`, `B > 0`. -/
theorem branch1B_ratio_iff {ΔG B M : ℝ} (hΔG : 0 < ΔG) (hB : 0 < B) :
    M / ΔG < 1 / B ↔ B * M < ΔG := by
  constructor
  · intro h
    have h1 := (div_lt_div_iff₀ hΔG hB).mp h
    linarith
  · intro h
    exact (div_lt_div_iff₀ hΔG hB).mpr (by linarith)

/-- Branch 1B quantitative margin lower bound: `D(x; F) ≥ ΔG - B * M`. -/
theorem branch1B_margin_ge {Ω : Type*} (μE : LinExp Ω) {ΔG B M : ℝ}
    {F L : Ω → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) (hFB : μE.E F ≤ B)
    (hL : μE.E L = 1) (hLM : ∀ ω, L ω - 1 ≤ M) :
    ΔG - B * M ≤ margin μE ΔG F L := by
  unfold margin
  have hp := expected_penalty_le_BM_nonneg_sup μE hF0 hFB hL hLM
  linarith

/-- Branch 1B main theorem: if `sup(L - 1) / ΔG < 1 / B`, then `D(x; F) > 0`
for **every** nonnegative contract `F ≥ 0` with `E F ≤ B` (even unbounded `F`). -/
theorem branch1B_margin_pos {Ω : Type*} (μE : LinExp Ω) {ΔG B M : ℝ}
    {F L : Ω → ℝ} (hΔG : 0 < ΔG) (hB : 0 < B)
    (hF0 : ∀ ω, 0 ≤ F ω) (hFB : μE.E F ≤ B)
    (hL : μE.E L = 1) (hLM : ∀ ω, L ω - 1 ≤ M)
    (hratio : M / ΔG < 1 / B) :
    0 < margin μE ΔG F L := by
  have hBM : B * M < ΔG := (branch1B_ratio_iff hΔG hB).mp hratio
  have hge : ΔG - B * M ≤ margin μE ΔG F L := branch1B_margin_ge μE hF0 hFB hL hLM
  linarith

/-- Branch 1B impossibility: no nonnegative contract with `E F ≤ B` can deter `x`. -/
theorem branch1B_no_deterrence {Ω : Type*} (μE : LinExp Ω) {ΔG B M : ℝ}
    {L : Ω → ℝ} (hΔG : 0 < ΔG) (hB : 0 < B)
    (hL : μE.E L = 1) (hLM : ∀ ω, L ω - 1 ≤ M)
    (hratio : M / ΔG < 1 / B) :
    ¬ ∃ F : Ω → ℝ, (∀ ω, 0 ≤ F ω) ∧ μE.E F ≤ B ∧ margin μE ΔG F L ≤ 0 := by
  rintro ⟨F, hF0, hFB, hdet⟩
  have hpos := branch1B_margin_pos μE hΔG hB hF0 hFB hL hLM hratio
  linarith

/-- Branch 1B unbounded ceiling corollary: no finite ceiling `Z` suffices under `E F ≤ B`. -/
theorem branch1B_unbounded_z {Ω : Type*} (μE : LinExp Ω) {ΔG B M : ℝ}
    {L : Ω → ℝ} (hΔG : 0 < ΔG) (hB : 0 < B)
    (hL : μE.E L = 1) (hLM : ∀ ω, L ω - 1 ≤ M)
    (hratio : M / ΔG < 1 / B) (Z : ℝ) :
    ¬ ∃ F : Ω → ℝ, (∀ ω, 0 ≤ F ω ∧ F ω ≤ Z) ∧ μE.E F ≤ B ∧ margin μE ΔG F L ≤ 0 := by
  rintro ⟨F, hFbd, hFB, hdet⟩
  exact branch1B_no_deterrence μE hΔG hB hL hLM hratio ⟨F, fun ω => (hFbd ω).1, hFB, hdet⟩

/-- Exact tightness: if `B * M = ΔG`, then `M / ΔG = 1 / B`. -/
theorem ratio_eq_inv_B_of_tight {ΔG B M : ℝ} (hΔG : 0 < ΔG) (hB : 0 < B)
    (h : B * M = ΔG) : M / ΔG = 1 / B := by
  field_simp
  linarith

/-! ## Section 3: Finite-Amplitude Hockey-Stick Duality -/

/-- Positive part `(t)_+ := max t 0`. -/
def posPart (t : ℝ) : ℝ := max t 0

theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_right t 0

theorem le_posPart (t : ℝ) : t ≤ posPart t := le_max_left t 0

theorem posPart_eq_zero_of_le {t : ℝ} (h : t ≤ 0) : posPart t = 0 :=
  max_eq_right h

/-- Pointwise hockey-stick bound for `0 ≤ F ≤ z` and threshold `μ`:
`F * (L - 1) ≤ μ * F + z * (L - 1 - μ)_+`. -/
theorem pointwise_hockey_stick {F L μ z : ℝ}
    (hF0 : 0 ≤ F) (hFz : F ≤ z) :
    F * (L - 1) ≤ μ * F + z * posPart (L - 1 - μ) := by
  have h1 : F * (L - 1 - μ) ≤ F * posPart (L - 1 - μ) :=
    mul_le_mul_of_nonneg_left (le_posPart (L - 1 - μ)) hF0
  have h2 : F * posPart (L - 1 - μ) ≤ z * posPart (L - 1 - μ) :=
    mul_le_mul_of_nonneg_right hFz (posPart_nonneg (L - 1 - μ))
  linarith

/-- Expected hockey-stick upper bound on the clawback penalty for any `0 ≤ F ≤ z`, `E F ≤ B`, `μ ≥ 0`. -/
theorem expected_penalty_le_hockey_stick {Ω : Type*} (μE : LinExp Ω) {B μ z : ℝ}
    {F L : Ω → ℝ} (hμ : 0 ≤ μ) (hF0 : ∀ ω, 0 ≤ F ω) (hFz : ∀ ω, F ω ≤ z)
    (hFB : μE.E F ≤ B) :
    μE.E (fun ω => F ω * (L ω - 1)) ≤
      μ * B + z * μE.E (fun ω => posPart (L ω - 1 - μ)) := by
  have h1 : μE.E (fun ω => F ω * (L ω - 1)) ≤
      μE.E (fun ω => μ * F ω + z * posPart (L ω - 1 - μ)) :=
    μE.E_mono _ _ (fun ω => pointwise_hockey_stick (hF0 ω) (hFz ω))
  rw [μE.E_add, μE.E_smul, μE.E_smul] at h1
  have h2 : μ * μE.E F ≤ μ * B := mul_le_mul_of_nonneg_left hFB hμ
  linarith

/-- Hockey-stick deterrence margin lower bound. -/
theorem margin_ge_hockey_stick {Ω : Type*} (μE : LinExp Ω) {ΔG B μ z : ℝ}
    {F L : Ω → ℝ} (hμ : 0 ≤ μ) (hF0 : ∀ ω, 0 ≤ F ω) (hFz : ∀ ω, F ω ≤ z)
    (hFB : μE.E F ≤ B) :
    ΔG - μ * B - z * μE.E (fun ω => posPart (L ω - 1 - μ)) ≤ margin μE ΔG F L := by
  unfold margin
  have hp := expected_penalty_le_hockey_stick (L := L) μE hμ hF0 hFz hFB
  linarith

/-- Exact finite-amplitude lower bound on any deterring clawback ceiling `z`:
`z ≥ (ΔG - μ * B) / E[(L - 1 - μ)_+]` whenever `E[(L - 1 - μ)_+] > 0`. -/
theorem hockey_stick_z_lower_bound {Ω : Type*} (μE : LinExp Ω) {ΔG B μ z : ℝ}
    {F L : Ω → ℝ} (hμ : 0 ≤ μ) (hF0 : ∀ ω, 0 ≤ F ω) (hFz : ∀ ω, F ω ≤ z)
    (hFB : μE.E F ≤ B) (hdet : margin μE ΔG F L ≤ 0)
    (hhs : 0 < μE.E (fun ω => posPart (L ω - 1 - μ))) :
    (ΔG - μ * B) / μE.E (fun ω => posPart (L ω - 1 - μ)) ≤ z := by
  have hge := margin_ge_hockey_stick (ΔG := ΔG) (L := L) μE hμ hF0 hFz hFB
  have hineq : ΔG - μ * B ≤ z * μE.E (fun ω => posPart (L ω - 1 - μ)) := by linarith
  exact (div_le_iff₀ hhs).mpr hineq

/-- When `L - 1 ≤ μ` everywhere, the hockey-stick tail vanishes identically. -/
theorem hockey_stick_zero_of_ess_sup_le {Ω : Type*} (μE : LinExp Ω) {μ : ℝ}
    {L : Ω → ℝ} (hLM : ∀ ω, L ω - 1 ≤ μ) :
    μE.E (fun ω => posPart (L ω - 1 - μ)) = 0 := by
  have h : (fun ω => posPart (L ω - 1 - μ)) = (fun _ => 0) := by
    funext ω
    exact posPart_eq_zero_of_le (by linarith [hLM ω])
  rw [h, μE.E_zero]

/-- Recovering Branch 1B directly from hockey-stick duality at `μ = M`. -/
theorem branch1B_from_hockey_stick {Ω : Type*} (μE : LinExp Ω) {ΔG B M z : ℝ}
    {F L : Ω → ℝ} (hM : 0 ≤ M) (hF0 : ∀ ω, 0 ≤ F ω) (hFz : ∀ ω, F ω ≤ z)
    (hFB : μE.E F ≤ B) (hLM : ∀ ω, L ω - 1 ≤ M) (hBM : B * M < ΔG) :
    0 < margin μE ΔG F L := by
  have hge := margin_ge_hockey_stick (ΔG := ΔG) (L := L) μE hM hF0 hFz hFB
  rw [hockey_stick_zero_of_ess_sup_le μE hLM, mul_zero, sub_zero] at hge
  linarith

/-! ## Section 4: Branch 1A — Finite Global Ceiling & Attainability -/

/-- Branch 1A predicate over a strategy family `S` with gain `ΔG` and likelihood ratio `L`. -/
def Branch1A {Ω S : Type*} (μE : LinExp Ω) (B : ℝ)
    (ΔG : S → ℝ) (L : S → Ω → ℝ) : Prop :=
  ∃ (Z_max : ℝ) (F : Ω → ℝ),
    0 ≤ Z_max ∧
    (∀ ω, 0 ≤ F ω ∧ F ω ≤ Z_max) ∧
    μE.E F ≤ B ∧
    ∀ s : S, margin μE (ΔG s) F (L s) ≤ 0

/-- Branch 1B predicate over a strategy family `S`: there exists a single admissible
deviation that beats every nonnegative contract with budget `E F ≤ B`. -/
def Branch1B {Ω S : Type*} (μE : LinExp Ω) (B : ℝ)
    (ΔG : S → ℝ) (L : S → Ω → ℝ) : Prop :=
  ∃ s : S, ∀ F : Ω → ℝ, (∀ ω, 0 ≤ F ω) → μE.E F ≤ B → 0 < margin μE (ΔG s) F (L s)

/-- Strict mutual exclusivity of Branch 1A and Branch 1B. -/
theorem branch1A_branch1B_exclusive {Ω S : Type*} (μE : LinExp Ω) (B : ℝ)
    (ΔG : S → ℝ) (L : S → Ω → ℝ) :
    ¬ (Branch1A μE B ΔG L ∧ Branch1B μE B ΔG L) := by
  rintro ⟨⟨_, F, _, hFbd, hFB, hdet⟩, ⟨s, hpos⟩⟩
  have h1 := hdet s
  have h2 := hpos F (fun ω => (hFbd ω).1) hFB
  linarith

/-- Branch 1A implies every deviation satisfies `ΔG s ≤ B * M_s` whenever `L s - 1 ≤ M_s`. -/
theorem branch1A_implies_ratio_le {Ω S : Type*} (μE : LinExp Ω) {B : ℝ} (hB : 0 < B)
    (ΔG : S → ℝ) (L : S → Ω → ℝ) (h1A : Branch1A μE B ΔG L)
    (s : S) {M : ℝ} (hΔG : 0 < ΔG s) (hL : μE.E (L s) = 1)
    (hLM : ∀ ω, L s ω - 1 ≤ M) :
    1 / B ≤ M / ΔG s := by
  rcases h1A with ⟨_, F, _, hFbd, hFB, hdet⟩
  have hge := branch1B_margin_ge (ΔG := ΔG s) μE (fun ω => (hFbd ω).1) hFB hL hLM
  have hd := hdet s
  have hBM : ΔG s ≤ B * M := by linarith
  exact (div_le_div_iff₀ hB hΔG).mpr (by linarith)

/-- Concrete finite probability distribution on `Fin n`. -/
structure FinProb (n : ℕ) where
  p : Fin n → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1

/-- Canonical `LinExp (Fin n)` induced by a finite probability distribution. -/
def FinProb.toLinExp {n : ℕ} (P : FinProb n) : LinExp (Fin n) where
  E f := ∑ i, P.p i * f i
  E_const c := by
    rw [← Finset.sum_mul, P.p_sum, one_mul]
  E_add f g := by
    simp only [mul_add, Finset.sum_add_distrib]
  E_smul c f := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  E_mono f g h := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (h i) (P.p_nonneg i)

/-- Probability mass of a subset `A : Finset (Fin n)` under `P`. -/
def FinProb.prob {n : ℕ} (P : FinProb n) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, P.p i

/-- **Branch 1A Ceiling Attainability Theorem (Finite Space, M1-patched):**
For any valid Radon–Nikodym likelihood ratio (`hL0 : ∀ i, 0 ≤ L i`, `E[L] = 1`)
whose peak excess `M = L i - 1 > 0` is attained on an event `A` of probability
`p₀ = P.prob A > 0`, if `ΔG ≤ B * M`, then the bounded threshold clawback contract
`F* i = if i ∈ A then ΔG / (p₀ * M) else 0` satisfies `0 ≤ F* ≤ Z_max`,
`E[F*] ≤ B`, and exact deterrence `margin ΔG E F* L = 0`. -/
theorem fin_ceiling_attained {n : ℕ} (P : FinProb n) (A : Finset (Fin n))
    {ΔG B M : ℝ} {L : Fin n → ℝ}
    (hΔG : 0 < ΔG) (hM : 0 < M) (hp0 : 0 < P.prob A)
    (hBM : ΔG ≤ B * M)
    (hL0 : ∀ i, 0 ≤ L i)
    (hA : ∀ i ∈ A, L i - 1 = M) :
    let Z_max := ΔG / (P.prob A * M)
    let Fstar : Fin n → ℝ := fun i => if i ∈ A then Z_max else 0
    (∀ i, 0 ≤ L i) ∧
    0 ≤ Z_max ∧
    (∀ i, 0 ≤ Fstar i ∧ Fstar i ≤ Z_max) ∧
    P.toLinExp.E Fstar ≤ B ∧
    margin P.toLinExp ΔG Fstar L = 0 := by
  intro Z_max Fstar
  have hZpos : 0 < Z_max := div_pos hΔG (mul_pos hp0 hM)
  have hFbd : ∀ i, 0 ≤ Fstar i ∧ Fstar i ≤ Z_max := by
    intro i
    dsimp [Fstar]
    split_ifs <;> constructor <;> linarith
  have hEF : P.toLinExp.E Fstar = ΔG / M := by
    dsimp [FinProb.toLinExp, Fstar]
    have hsum : (∑ i : Fin n, P.p i * (if i ∈ A then Z_max else 0)) =
        ∑ i ∈ A, P.p i * Z_max := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      · intro i _ hi
        simp [hi]
    rw [hsum, ← Finset.sum_mul]
    change P.prob A * (ΔG / (P.prob A * M)) = ΔG / M
    field_simp
  have hEFL : P.toLinExp.E (fun i => Fstar i * (L i - 1)) = ΔG := by
    dsimp [FinProb.toLinExp, Fstar]
    have hsum : (∑ i : Fin n, P.p i * ((if i ∈ A then Z_max else 0) * (L i - 1))) =
        ∑ i ∈ A, P.p i * (Z_max * M) := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · apply Finset.sum_congr rfl
        intro i hi
        simp [hi, hA i hi]
      · intro i _ hi
        simp [hi]
    rw [hsum, ← Finset.sum_mul]
    change P.prob A * (ΔG / (P.prob A * M) * M) = ΔG
    field_simp
  refine ⟨hL0, le_of_lt hZpos, hFbd, ?_, ?_⟩
  · rw [hEF]
    exact (div_le_iff₀ hM).mpr (by linarith)
  · unfold margin
    rw [hEFL, sub_self]

/-- **Sharp Single-Deviation Dichotomy (Finite Space, M1-patched):**
For any valid Radon–Nikodym likelihood ratio (`hL0 : ∀ i, 0 ≤ L i`, `E[L] = 1`)
with `L i - 1 ≤ M` everywhere and `L - 1 = M > 0` attained on `A` with `P.prob A > 0`,
for `ΔG > 0`, `B > 0`:
`M / ΔG < 1 / B ↔ (∀ F ≥ 0, E F ≤ B → margin ΔG E F L > 0)`. -/
theorem fin_single_deviation_dichotomy {n : ℕ} (P : FinProb n) (A : Finset (Fin n))
    {ΔG B M : ℝ} {L : Fin n → ℝ}
    (hΔG : 0 < ΔG) (hB : 0 < B) (hM : 0 < M) (hp0 : 0 < P.prob A)
    (hL0 : ∀ i, 0 ≤ L i) (hL : P.toLinExp.E L = 1) (hLM : ∀ i, L i - 1 ≤ M)
    (hA : ∀ i ∈ A, L i - 1 = M) :
    M / ΔG < 1 / B ↔
      ∀ F : Fin n → ℝ, (∀ i, 0 ≤ F i) → P.toLinExp.E F ≤ B →
        0 < margin P.toLinExp ΔG F L := by
  constructor
  · intro hratio F hF0 hFB
    exact branch1B_margin_pos P.toLinExp hΔG hB hF0 hFB hL hLM hratio
  · intro hpos
    by_contra hnot
    have hBM : ΔG ≤ B * M := by
      have hge : 1 / B ≤ M / ΔG := le_of_not_gt hnot
      have h1 := (div_le_div_iff₀ hB hΔG).mp hge
      linarith
    obtain ⟨_, _, hFbd, hFB, hzero⟩ := fin_ceiling_attained P A hΔG hM hp0 hBM hL0 hA
    have hgt := hpos (fun i => if i ∈ A then ΔG / (P.prob A * M) else 0)
      (fun i => (hFbd i).1) hFB
    linarith

/-! ## Section 5: Curvature Sign Flip & Indefinite Score Divergence (W95 §5 Thms 43.3–43.4) -/

/-- **Theorem 43.3 (`curvature_sign_flip`, W95 §5 / v30 bonus-sign KL defect fix):**
For any contract with `E₀[F] = B > 0`, variance `V > 0`, and conditional second-moment
ratio `R = E₀[F S²] / (B V)`:
- v30 bonus-sign KL surrogate second derivative: `B * V * (R - 2)`
- true clawback penalty second derivative: `-B * V * (R - 1)`.
Whenever `R > 2`, the bonus-sign surrogate is strictly positive while the true
clawback penalty curvature is strictly negative (i.e. aids deterrence). -/
theorem curvature_sign_flip (B V R : ℝ) (hB : 0 < B) (hV : 0 < V) (hR : 2 < R) :
    0 < B * V * (R - 2) ∧ -B * V * (R - 1) < 0 := by
  have hBV : 0 < B * V := mul_pos hB hV
  exact ⟨mul_pos hBV (by linarith), by nlinarith⟩

/-- **Theorem 43.4 (`indefinite_score_both_signs_unbounded`, W95 §5):**
For the indefinite score quadratic form `S₀(x, y) = q_xy x y + q_yy (y² - 1)` with
`c_diag = q_xy + q_yy - c₁₁ - c₂₀ > 0` and `c_anti = q_xy - q_yy - c₁₁ + c₂₀ > 0`,
both the diagonal branch `(t, t)` (`g₁ = +1`) and the anti-diagonal profitable
shading branch `(-t, t)` (`g₁ = -1`) grow quadratically without bound as `t → +∞`. -/
theorem indefinite_score_both_signs_unbounded
    (q_xy q_yy c11 c20 K : ℝ)
    (hd : 0 < q_xy + q_yy - c11 - c20)
    (ha : 0 < q_xy - q_yy - c11 + c20) :
    (∃ t : ℝ, 0 < t ∧ K < (q_xy + q_yy - c11 - c20) * t ^ 2) ∧
    (∃ t : ℝ, 0 < t ∧ K < (q_xy - q_yy - c11 + c20) * t ^ 2) := by
  constructor
  · set c := q_xy + q_yy - c11 - c20
    refine ⟨max 1 (K / c + 1), by linarith [le_max_left (1 : ℝ) (K / c + 1)], ?_⟩
    set t := max 1 (K / c + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htgt : K / c < t := by linarith [le_max_right (1 : ℝ) (K / c + 1)]
    have hKc : K < c * t := (div_lt_iff₀' hd).mp htgt
    have ht2 : t ≤ t ^ 2 := by nlinarith
    nlinarith
  · set c := q_xy - q_yy - c11 + c20
    refine ⟨max 1 (K / c + 1), by linarith [le_max_left (1 : ℝ) (K / c + 1)], ?_⟩
    set t := max 1 (K / c + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htgt : K / c < t := by linarith [le_max_right (1 : ℝ) (K / c + 1)]
    have hKc : K < c * t := (div_lt_iff₀' ha).mp htgt
    have ht2 : t ≤ t ^ 2 := by nlinarith
    nlinarith

/-! ## Section 6: Witness 5 Rational Semantic Anchors -/

/-- Rational lower-side approximation to Witness 5 budget `B(v = 0.20) ≈ 0.069676862997`. -/
noncomputable def B_W5_rat : ℝ := 69676862997 / 1000000000000

/-- Positivity of `B_W5_rat`. -/
theorem B_W5_rat_pos : 0 < B_W5_rat := by
  unfold B_W5_rat; norm_num

/-- Certified rational bracket `14.351966 < 1 / B_W5_rat < 14.351967`. -/
theorem inv_B_W5_rat_bracket :
    (14351966 : ℝ) / 1000000 < 1 / B_W5_rat ∧
    1 / B_W5_rat < (14351967 : ℝ) / 1000000 := by
  unfold B_W5_rat; norm_num

/-- Pure `M_S` variance-deflation finite-amplitude ratio `3.0215 < 1 / B_W5_rat`
(provenance: `wave90-t4p-esssup-div/`). -/
theorem var_deflation_ratio_lt_inv_B :
    (30215 : ℝ) / 10000 < 1 / B_W5_rat := by
  unfold B_W5_rat; norm_num

/-- Stopped constant-drift finite-amplitude ratio `4.5107 < 1 / B_W5_rat`. -/
theorem stopped_drift_ratio_lt_inv_B :
    (45107 : ℝ) / 10000 < 1 / B_W5_rat := by
  unfold B_W5_rat; norm_num

/-- Indicator mixture tilt at `p = 1/2` ratio `1.4427 < 1 / B_W5_rat`. -/
theorem indicator_half_ratio_lt_inv_B :
    (14427 : ℝ) / 10000 < 1 / B_W5_rat := by
  unfold B_W5_rat; norm_num

/-- Witness 5 concrete instantiation of Theorem 43.3 (`curvature_sign_flip`):
with `R_X2² ≈ 5.1760528106 > 2`, v30's bonus-sign surrogate is strictly positive while
the true clawback penalty curvature is strictly negative. -/
theorem w5_curvature_sign_flip :
    0 < B_W5_rat * 1 * ((5176052810 : ℝ) / 1000000000 - 2) ∧
    -B_W5_rat * 1 * ((5176052810 : ℝ) / 1000000000 - 1) < 0 :=
  curvature_sign_flip B_W5_rat 1 ((5176052810 : ℝ) / 1000000000)
    B_W5_rat_pos (by norm_num) (by norm_num)

/-- Witness 5 concrete instantiation of Theorem 43.4 (`indefinite_score_both_signs_unbounded`):
using W95 §3.2 certified anchors (`q_xy = 3.11348261`, `q_yy = 0.51993473`,
`c₁₁ = -0.00120881`, `c₂₀ = -0.09704391`), both diagonal and anti-diagonal quadratic
coefficients are strictly positive (`> 3.73` and `> 2.49`) and unbounded above. -/
theorem w5_indefinite_score_both_signs_unbounded (K : ℝ) :
    let q_xy : ℝ := 311348261 / 100000000
    let q_yy : ℝ := 51993473 / 100000000
    let c11 : ℝ := -120881 / 100000000
    let c20 : ℝ := -9704391 / 100000000
    (∃ t : ℝ, 0 < t ∧ K < (q_xy + q_yy - c11 - c20) * t ^ 2) ∧
    (∃ t : ℝ, 0 < t ∧ K < (q_xy - q_yy - c11 + c20) * t ^ 2) := by
  exact indefinite_score_both_signs_unbounded
    (311348261 / 100000000) (51993473 / 100000000)
    (-120881 / 100000000) (-9704391 / 100000000) K
    (by norm_num) (by norm_num)

/-- Concrete Branch 1B breach witness at Witness 5 budget: `ΔG = 1/10`, `M = 1/2`
gives `M / ΔG = 5 < 1 / B_W5_rat`, so every `F ≥ 0` with `E F ≤ B_W5_rat` has `D > 0`. -/
theorem w5_branch1B_concrete_witness {Ω : Type*} (μE : LinExp Ω)
    {F L : Ω → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) (hFB : μE.E F ≤ B_W5_rat)
    (hL : μE.E L = 1) (hLM : ∀ ω, L ω - 1 ≤ (1 : ℝ) / 2) :
    0 < margin μE ((1 : ℝ) / 10) F L := by
  apply branch1B_margin_pos μE (by norm_num) B_W5_rat_pos hF0 hFB hL hLM
  have hb := inv_B_W5_rat_bracket.1
  linarith

/-- Concrete Branch 1B numerical gap check: `ΔG - B_W5_rat * M > 0.065`. -/
theorem w5_branch1B_concrete_gap :
    (65 : ℝ) / 1000 < (1 : ℝ) / 10 - B_W5_rat * ((1 : ℝ) / 2) := by
  unfold B_W5_rat; norm_num

/-- Concrete valid 2-state finite distribution attaining Branch 1A exact deterrence.
`p₀ = 1/25, p₁ = 24/25` ensures `p₀ * (M + 1) = 21/25 ≤ 1` for `M = 20`. -/
noncomputable def twoStateProb : FinProb 2 where
  p := fun i => if i = 0 then (1 : ℝ) / 25 else (24 : ℝ) / 25
  p_nonneg := by
    intro i; fin_cases i <;> norm_num
  p_sum := by
    rw [Fin.sum_univ_two]; norm_num

/-- **Valid Radon–Nikodym Branch 1A Witness (M1-patched):**
On `twoStateProb` (`p = (1/25, 24/25)`), the strictly positive likelihood ratio
`L = (21, 1/6)` satisfies `L i ≥ 0` everywhere, `E₀[L] = (1/25)*21 + (24/25)*(1/6) = 1`,
peak excess `M = 20`, and for `ΔG = 1 ≤ B_W5_rat * 20` is exactly deterred (`margin = 0`)
by the bounded contract `F* = (5/4, 0)` with `E₀[F*] = 1/20 ≤ B_W5_rat`. -/
theorem w5_two_state_branch1A_attained :
    let A : Finset (Fin 2) := {0}
    let L : Fin 2 → ℝ := fun i => if i = 0 then 21 else 1 / 6
    let Z_max := (1 : ℝ) / (twoStateProb.prob A * 20)
    let Fstar : Fin 2 → ℝ := fun i => if i ∈ A then Z_max else 0
    (∀ i, 0 ≤ L i) ∧
    twoStateProb.toLinExp.E L = 1 ∧
    Z_max = (5 : ℝ) / 4 ∧
    (∀ i, 0 ≤ Fstar i ∧ Fstar i ≤ Z_max) ∧
    twoStateProb.toLinExp.E Fstar ≤ B_W5_rat ∧
    margin twoStateProb.toLinExp 1 Fstar L = 0 := by
  have hp0 : twoStateProb.prob {0} = (1 : ℝ) / 25 := by
    simp [FinProb.prob, twoStateProb]
  have hL0 : ∀ i : Fin 2, 0 ≤ (if i = 0 then (21 : ℝ) else 1 / 6) := by
    intro i; fin_cases i <;> norm_num
  have hLE : twoStateProb.toLinExp.E (fun i : Fin 2 => if i = 0 then (21 : ℝ) else 1 / 6) = 1 := by
    simp [FinProb.toLinExp, twoStateProb, Fin.sum_univ_two]
    norm_num
  have h := fin_ceiling_attained twoStateProb ({0} : Finset (Fin 2))
    (ΔG := 1) (B := B_W5_rat) (M := 20)
    (L := fun i => if i = 0 then 21 else 1 / 6)
    (by norm_num) (by norm_num) (by rw [hp0]; norm_num)
    (by unfold B_W5_rat; norm_num)
    hL0
    (by intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; norm_num)
  refine ⟨hL0, hLE, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  rw [hp0]; norm_num

end Fama.FullADichotomy
