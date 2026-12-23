import Mathlib

set_option autoImplicit false

/-!
# Wave 53 — HockeyStickPhase (21st Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` of the exact algebraic and order-theoretic
core of the Wave 52 hockey-stick divergence-profile frontier:

1. **Hockey-stick `E_{1+μ}` divergence properties (finite spaces `ι`):**
   - `hockeyStick p q mu := ∑ i, max (q i - (1 + mu) * p i) 0`
   - `tvDiv p q := hockeyStick p q 0`
   - `hockeyStick_nonneg`, `hockeyStick_antitone`, `hockeyStick_le_tv`
   - `hockeyStick_convex_mu`, `hockeyStick_convex_q`
   - `tvDiv_eq_half_l1` (for equal-mass distributions `∑ p = ∑ q`)
   - `hockeyStick_le_one_of_prob` (for probability distributions with `mu ≥ 0`)
   - Exact finite-space representation matching `sup_{0 ≤ F ≤ z, E₀ F ≤ B}`:
     - `contract_duality_upper`: for all `0 ≤ F ≤ z`,
       `E₁[F] - (1 + mu) E₀[F] ≤ z * hockeyStick p q mu`.
     - `optContract_feasible` & `optContract_attains`: the threshold contract
       `F* i = if (1 + mu) * p i < q i then z else 0` lies in `[0, z]` and achieves
       exact equality `z * hockeyStick p q mu`.
     - `participation_weak_duality` & `participation_ic_dual_bound`:
       if `0 ≤ F ≤ z`, `E₀[F] ≤ B`, and `mu ≥ 0`, then
       `g - (E₁[F] - E₀[F]) ≥ g - mu * B - z * hockeyStick p q mu`.
     - `participation_optContract_sufficient`: exact attainment under complementary
       slackness `E₀[F*] ≤ B`.
     - `two_channel_weak_duality`: exact `(C, z; B)` decoupled public/audit contract
       bound `g - mu * B - C * E_{1+mu}(P‖P₀) - z * E_{1+mu}(A‖A₀)`.

2. **Exact 3-regime `(C, z; B)` phase diagram boundaries:**
   - Affine transition boundary `C_trans C_min z E_val := C_min + z * E_val`.
   - `C_trans_mono_z`, `C_trans_antitone_mu`, `C_trans_at_zero_z`.
   - Generic 3-regime predicates (`isRegimeI`, `isRegimeII`, `isRegimeIII`) proved
     pairwise mutually exclusive and exhaustive on `ℝ²` (and on `ℝ_{\ge 0}²`).
   - Competing-family Wave 52 3-regime predicates (`isW52RegimeI`, `isW52RegimeII`,
     `isW52RegimeIII`) proved pairwise mutually exclusive and exhaustive under
     the threshold characterization `pay_inv z ≤ 0 ↔ z_IC ≤ z`.
   - Corner theorem: when `g_vis < z_IC`, `(0, z_IC)` is a Regime III point and
     every `(C, z)` with `C ≥ 0, z ≥ z_IC` lies in Regime III.

3. **Bounded-LR IC-infeasibility theorem:**
   - `hockeyStick_eq_zero_of_lr_bound`: if `p i ≥ 0` and `q i ≤ (1 + mu_max) * p i`,
     then `hockeyStick p q mu = 0` for all `mu ≥ mu_max`.
   - `bounded_lr_dual_gap_pos`: if `g > mu_max * B`, the dual objective at `mu_max`
     equals `g - mu_max * B > 0` for every `z ≥ 0`.
   - `bounded_lr_ic_infeasible`: no finite audit budget `z ≥ 0` and no contract
     `0 ≤ F ≤ z` with `E₀[F] ≤ B` can satisfy `g - (E₁[F] - E₀[F]) ≤ 0`.
   - `feasibility_floor_iff`: for `mu_max > 0`, `g > mu_max * B ↔ B < g / mu_max`.
   - Laplace Witness 5 breakdown at `mu_max = 1.5159` (`15159 / 10000`), including
     strict infeasibility at `B = 0.05` and feasibility margin at `B_W5 ≈ 0.06968`.

4. **Semantic Witness 5 rational witnesses:**
   - Binary distribution `Fin 2` witness checking exact `TV`, `E_{1+mu}`, antitonicity,
     optimal contract attainment, and bounded-LR IC-infeasibility.
   - Wave 52 Witness 5 parameter witnesses for Regimes I, II, III, the `C_trans`
     boundary, and the `D = 5` tail-loss underestimate (`> 200×`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
All axioms are strictly a subset of `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

open scoped BigOperators

namespace Wave53.HockeyStickPhase

/-! ## Part 1: Hockey-Stick `E_{1+μ}` Divergence Properties -/

/-- Discrete hockey-stick divergence `E_{1+μ}(q ‖ p) = ∑ i, max (q i - (1 + μ) p i) 0`. -/
def hockeyStick {ι : Type*} [Fintype ι] (p q : ι → ℝ) (mu : ℝ) : ℝ :=
  ∑ i : ι, max (q i - (1 + mu) * p i) 0

/-- Total variation divergence `TV(q ‖ p) = E₁(q ‖ p) = hockeyStick p q 0`. -/
def tvDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  hockeyStick p q 0

/-- Expectation operator `E_p[F] = ∑ i, p i * F i`. -/
def expect {ι : Type*} [Fintype ι] (p F : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * F i

/-- Neyman–Pearson threshold contract `F*(i) = z` if `q i > (1 + μ) p i`, else `0`. -/
def optContract {ι : Type*} (p q : ι → ℝ) (z mu : ℝ) (i : ι) : ℝ :=
  if (1 + mu) * p i < q i then z else 0

theorem hockeyStick_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) (mu : ℝ) :
    0 ≤ hockeyStick p q mu := by
  unfold hockeyStick
  exact Finset.sum_nonneg fun i _ => le_max_right _ _

theorem tvDiv_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    0 ≤ tvDiv p q :=
  hockeyStick_nonneg p q 0

theorem hockeyStick_antitone {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {mu₁ mu₂ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hmu : mu₁ ≤ mu₂) :
    hockeyStick p q mu₂ ≤ hockeyStick p q mu₁ := by
  unfold hockeyStick
  apply Finset.sum_le_sum
  intro i _
  apply max_le_max_right
  have hmul : (1 + mu₁) * p i ≤ (1 + mu₂) * p i :=
    mul_le_mul_of_nonneg_right (by linarith) (hp i)
  linarith

theorem hockeyStick_le_tv {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {mu : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hmu : 0 ≤ mu) :
    hockeyStick p q mu ≤ tvDiv p q :=
  hockeyStick_antitone p q hp hmu

theorem hockeyStick_convex_mu {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {mu₁ mu₂ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hockeyStick p q (t * mu₁ + (1 - t) * mu₂) ≤
      t * hockeyStick p q mu₁ + (1 - t) * hockeyStick p q mu₂ := by
  unfold hockeyStick
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hlin :
      q i - (1 + (t * mu₁ + (1 - t) * mu₂)) * p i =
        t * (q i - (1 + mu₁) * p i) + (1 - t) * (q i - (1 + mu₂) * p i) := by
    ring
  rw [hlin]
  apply max_le
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht0
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) h1t
  · apply add_nonneg
    · exact mul_nonneg ht0 (le_max_right _ _)
    · exact mul_nonneg h1t (le_max_right _ _)

theorem hockeyStick_convex_q {ι : Type*} [Fintype ι]
    (p q₁ q₂ : ι → ℝ) (mu : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hockeyStick p (fun i => t * q₁ i + (1 - t) * q₂ i) mu ≤
      t * hockeyStick p q₁ mu + (1 - t) * hockeyStick p q₂ mu := by
  unfold hockeyStick
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hlin :
      t * q₁ i + (1 - t) * q₂ i - (1 + mu) * p i =
        t * (q₁ i - (1 + mu) * p i) + (1 - t) * (q₂ i - (1 + mu) * p i) := by
    ring
  rw [hlin]
  apply max_le
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) ht0
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) h1t
  · apply add_nonneg
    · exact mul_nonneg ht0 (le_max_right _ _)
    · exact mul_nonneg h1t (le_max_right _ _)

theorem tvDiv_eq_half_l1 {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hsum : ∑ i, p i = ∑ i, q i) :
    tvDiv p q = (∑ i, |q i - p i|) / 2 := by
  unfold tvDiv hockeyStick
  have hpt : ∀ i : ι, 2 * max (q i - (1 + 0) * p i) 0 = |q i - p i| + (q i - p i) := by
    intro i
    simp only [add_zero, one_mul]
    by_cases h : 0 ≤ q i - p i
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · have hle : q i - p i ≤ 0 := le_of_not_ge h
      rw [max_eq_right hle, abs_of_nonpos hle]; ring
  have h2 : 2 * ∑ i, max (q i - (1 + 0) * p i) 0 =
      ∑ i, (|q i - p i| + (q i - p i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hpt i
  have hzero : ∑ i, (q i - p i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  rw [Finset.sum_add_distrib, hzero, add_zero] at h2
  linarith

theorem hockeyStick_le_one_of_nonneg_prob {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {mu : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1) (hmu : 0 ≤ mu) :
    hockeyStick p q mu ≤ 1 := by
  unfold hockeyStick
  calc
    ∑ i : ι, max (q i - (1 + mu) * p i) 0
        ≤ ∑ i : ι, q i := by
          apply Finset.sum_le_sum
          intro i _
          apply max_le
          · have : 0 ≤ (1 + mu) * p i := mul_nonneg (by linarith) (hp i)
            linarith
          · exact hq i
    _ = 1 := hq_sum

/-! ### Exact Finite-Space Contract Supremum Representation -/

theorem contract_duality_upper {ι : Type*} [Fintype ι]
    (p q F : ι → ℝ) {z mu : ℝ}
    (hF0 : ∀ i, 0 ≤ F i) (hFz : ∀ i, F i ≤ z) :
    expect q F - (1 + mu) * expect p F ≤ z * hockeyStick p q mu := by
  unfold expect hockeyStick
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hdiff : q i * F i - (1 + mu) * (p i * F i) = (q i - (1 + mu) * p i) * F i := by
    ring
  rw [hdiff]
  by_cases hpos : 0 ≤ q i - (1 + mu) * p i
  · rw [max_eq_left hpos]
    calc
      (q i - (1 + mu) * p i) * F i
          ≤ (q i - (1 + mu) * p i) * z := mul_le_mul_of_nonneg_left (hFz i) hpos
      _ = z * (q i - (1 + mu) * p i) := mul_comm _ _
  · have hle : q i - (1 + mu) * p i ≤ 0 := le_of_not_ge hpos
    rw [max_eq_right hle, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hle (hF0 i)

theorem optContract_feasible {ι : Type*}
    (p q : ι → ℝ) {z mu : ℝ} (hz : 0 ≤ z) :
    (∀ i, 0 ≤ optContract p q z mu i) ∧ (∀ i, optContract p q z mu i ≤ z) := by
  constructor
  · intro i
    unfold optContract
    split_ifs <;> linarith
  · intro i
    unfold optContract
    split_ifs <;> linarith

theorem optContract_attains {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (z mu : ℝ) :
    expect q (optContract p q z mu) - (1 + mu) * expect p (optContract p q z mu) =
      z * hockeyStick p q mu := by
  unfold expect hockeyStick optContract
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (1 + mu) * p i < q i
  · simp only [h, ↓reduceIte]
    have hpos : 0 ≤ q i - (1 + mu) * p i := by linarith
    rw [max_eq_left hpos]
    ring
  · simp only [h, ↓reduceIte]
    have hle : q i - (1 + mu) * p i ≤ 0 := by linarith
    rw [max_eq_right hle]
    ring

theorem participation_weak_duality {ι : Type*} [Fintype ι]
    (p q F : ι → ℝ) {z B mu : ℝ}
    (hF0 : ∀ i, 0 ≤ F i) (hFz : ∀ i, F i ≤ z)
    (hB : expect p F ≤ B) (hmu : 0 ≤ mu) :
    expect q F - expect p F ≤ mu * B + z * hockeyStick p q mu := by
  have h1 : expect q F - (1 + mu) * expect p F ≤ z * hockeyStick p q mu :=
    contract_duality_upper p q F hF0 hFz
  have h2 : mu * expect p F ≤ mu * B :=
    mul_le_mul_of_nonneg_left hB hmu
  linarith

theorem participation_ic_dual_bound {ι : Type*} [Fintype ι]
    (p q F : ι → ℝ) {g z B mu : ℝ}
    (hF0 : ∀ i, 0 ≤ F i) (hFz : ∀ i, F i ≤ z)
    (hB : expect p F ≤ B) (hmu : 0 ≤ mu) :
    g - mu * B - z * hockeyStick p q mu ≤ g - (expect q F - expect p F) := by
  have h := participation_weak_duality p q F hF0 hFz hB hmu
  linarith

theorem participation_optContract_sufficient {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {g z B mu : ℝ}
    (hcs : expect p (optContract p q z mu) = B)
    (hdual : g - mu * B - z * hockeyStick p q mu ≤ 0) :
    g - (expect q (optContract p q z mu) - expect p (optContract p q z mu)) ≤ 0 := by
  have hatt := optContract_attains p q z mu
  have hmul : mu * expect p (optContract p q z mu) = mu * B := by rw [hcs]
  linarith

theorem two_channel_weak_duality {ιP ιA : Type*} [Fintype ιP] [Fintype ιA]
    (pP qP FP : ιP → ℝ) (pA qA FA : ιA → ℝ)
    {g C z B mu : ℝ}
    (hFP0 : ∀ i, 0 ≤ FP i) (hFPC : ∀ i, FP i ≤ C)
    (hFA0 : ∀ i, 0 ≤ FA i) (hFAz : ∀ i, FA i ≤ z)
    (hB : expect pP FP + expect pA FA ≤ B) (hmu : 0 ≤ mu) :
    g - mu * B - C * hockeyStick pP qP mu - z * hockeyStick pA qA mu ≤
      g - (expect qP FP - expect pP FP) - (expect qA FA - expect pA FA) := by
  have hP := contract_duality_upper pP qP FP hFP0 hFPC (mu := mu)
  have hA := contract_duality_upper pA qA FA hFA0 hFAz (mu := mu)
  have hmuB : mu * (expect pP FP + expect pA FA) ≤ mu * B :=
    mul_le_mul_of_nonneg_left hB hmu
  linarith

/-! ## Part 2: Exact 3-Regime `(C, z; B)` Phase Diagram Boundaries -/

/-- Affine transition boundary `C_trans(z; μ) = C_min + z * E_{1+μ}`. -/
def C_trans (C_min z E_val : ℝ) : ℝ :=
  C_min + z * E_val

theorem C_trans_at_zero_z (C_min E_val : ℝ) :
    C_trans C_min 0 E_val = C_min := by
  unfold C_trans
  ring

theorem C_trans_mono_z (C_min : ℝ) {z₁ z₂ E_val : ℝ}
    (hE : 0 ≤ E_val) (hz : z₁ ≤ z₂) :
    C_trans C_min z₁ E_val ≤ C_trans C_min z₂ E_val := by
  unfold C_trans
  have : z₁ * E_val ≤ z₂ * E_val := mul_le_mul_of_nonneg_right hz hE
  linarith

theorem C_trans_antitone_mu {ι : Type*} [Fintype ι]
    (C_min : ℝ) {z mu₁ mu₂ : ℝ} (p q : ι → ℝ)
    (hz : 0 ≤ z) (hp : ∀ i, 0 ≤ p i) (hmu : mu₁ ≤ mu₂) :
    C_trans C_min z (hockeyStick p q mu₂) ≤ C_trans C_min z (hockeyStick p q mu₁) := by
  unfold C_trans
  have hE := hockeyStick_antitone p q hp hmu
  have : z * hockeyStick p q mu₂ ≤ z * hockeyStick p q mu₁ :=
    mul_le_mul_of_nonneg_left hE hz
  linarith

/-- Regime I (visible-dominated): `C < C_trans(z; μ)`. -/
def isRegimeI (C_min E_val C z : ℝ) : Prop :=
  C < C_trans C_min z E_val

/-- Regime II (invisible-dominated): `C ≥ C_trans(z; μ)` and `z < z_IC`. -/
def isRegimeII (C_min E_val z_IC C z : ℝ) : Prop :=
  C_trans C_min z E_val ≤ C ∧ z < z_IC

/-- Regime III (IC-deterred): `C ≥ C_trans(z; μ)` and `z ≥ z_IC`. -/
def isRegimeIII (C_min E_val z_IC C z : ℝ) : Prop :=
  C_trans C_min z E_val ≤ C ∧ z_IC ≤ z

theorem regime_I_II_disjoint (C_min E_val z_IC C z : ℝ) :
    ¬ (isRegimeI C_min E_val C z ∧ isRegimeII C_min E_val z_IC C z) := by
  rintro ⟨h1, h2, _⟩
  exact not_lt_of_ge h2 h1

theorem regime_I_III_disjoint (C_min E_val z_IC C z : ℝ) :
    ¬ (isRegimeI C_min E_val C z ∧ isRegimeIII C_min E_val z_IC C z) := by
  rintro ⟨h1, h2, _⟩
  exact not_lt_of_ge h2 h1

theorem regime_II_III_disjoint (C_min E_val z_IC C z : ℝ) :
    ¬ (isRegimeII C_min E_val z_IC C z ∧ isRegimeIII C_min E_val z_IC C z) := by
  rintro ⟨⟨_, h2⟩, ⟨_, h3⟩⟩
  exact not_lt_of_ge h3 h2

theorem regime_partition_exhaustive (C_min E_val z_IC C z : ℝ) :
    isRegimeI C_min E_val C z ∨
      isRegimeII C_min E_val z_IC C z ∨
      isRegimeIII C_min E_val z_IC C z := by
  rcases lt_or_ge C (C_trans C_min z E_val) with hC | hC
  · exact Or.inl hC
  · rcases lt_or_ge z z_IC with hz | hz
    · exact Or.inr (Or.inl ⟨hC, hz⟩)
    · exact Or.inr (Or.inr ⟨hC, hz⟩)

/-- Competing-family Wave 52 Regime I (visible strictly beats invisible and obedience). -/
def isW52RegimeI (g_vis : ℝ) (pay_inv : ℝ → ℝ) (C z : ℝ) : Prop :=
  C + z < g_vis ∧ pay_inv z < g_vis - C - z

/-- Competing-family Wave 52 Regime II (invisible strictly beats obedience and ≥ visible). -/
def isW52RegimeII (g_vis : ℝ) (pay_inv : ℝ → ℝ) (C z : ℝ) : Prop :=
  0 < pay_inv z ∧ g_vis - C - z ≤ pay_inv z

/-- Competing-family Wave 52 Regime III (IC-deterred: both visible and invisible ≤ 0). -/
def isW52RegimeIII (g_vis : ℝ) (pay_inv : ℝ → ℝ) (C z : ℝ) : Prop :=
  g_vis ≤ C + z ∧ pay_inv z ≤ 0

theorem w52_regime_I_II_disjoint (g_vis : ℝ) (pay_inv : ℝ → ℝ) (C z : ℝ) :
    ¬ (isW52RegimeI g_vis pay_inv C z ∧ isW52RegimeII g_vis pay_inv C z) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  exact not_lt_of_ge h2 h1

theorem w52_regime_I_III_disjoint (g_vis : ℝ) (pay_inv : ℝ → ℝ) (C z : ℝ) :
    ¬ (isW52RegimeI g_vis pay_inv C z ∧ isW52RegimeIII g_vis pay_inv C z) := by
  rintro ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
  exact not_lt_of_ge h3 h1

theorem w52_regime_II_III_disjoint (g_vis : ℝ) (pay_inv : ℝ → ℝ) (C z : ℝ) :
    ¬ (isW52RegimeII g_vis pay_inv C z ∧ isW52RegimeIII g_vis pay_inv C z) := by
  rintro ⟨⟨h2, _⟩, ⟨_, h3⟩⟩
  exact not_lt_of_ge h3 h2

theorem w52_regime_partition_exhaustive (g_vis : ℝ) (pay_inv : ℝ → ℝ) (C z : ℝ) :
    isW52RegimeI g_vis pay_inv C z ∨
      isW52RegimeII g_vis pay_inv C z ∨
      isW52RegimeIII g_vis pay_inv C z := by
  rcases lt_or_ge (pay_inv z) (g_vis - C - z) with hcmp | hcmp
  · rcases lt_or_ge (C + z) g_vis with hvis | hvis
    · exact Or.inl ⟨hvis, hcmp⟩
    · exact Or.inr (Or.inr ⟨hvis, by linarith⟩)
  · rcases lt_or_ge 0 (pay_inv z) with hinv | hinv
    · exact Or.inr (Or.inl ⟨hinv, hcmp⟩)
    · exact Or.inr (Or.inr ⟨by linarith, hinv⟩)

theorem w52_regime_III_corner_nonneg {g_vis z_IC C z : ℝ} {pay_inv : ℝ → ℝ}
    (hcorner : g_vis ≤ z_IC)
    (hchar : ∀ z', pay_inv z' ≤ 0 ↔ z_IC ≤ z')
    (hC : 0 ≤ C) (hz : z_IC ≤ z) :
    isW52RegimeIII g_vis pay_inv C z := by
  exact ⟨by linarith, (hchar z).mpr hz⟩

/-! ## Part 3: Bounded-LR IC-Infeasibility Theorem -/

theorem hockeyStick_eq_zero_of_lr_bound {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {mu_max mu : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hlr : ∀ i, q i ≤ (1 + mu_max) * p i)
    (hmu : mu_max ≤ mu) :
    hockeyStick p q mu = 0 := by
  unfold hockeyStick
  apply Finset.sum_eq_zero
  intro i _
  have hmul : (1 + mu_max) * p i ≤ (1 + mu) * p i :=
    mul_le_mul_of_nonneg_right (by linarith) (hp i)
  have hle : q i - (1 + mu) * p i ≤ 0 := by linarith [hlr i]
  exact max_eq_right hle

theorem bounded_lr_dual_gap_pos {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {g B z mu_max : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hlr : ∀ i, q i ≤ (1 + mu_max) * p i)
    (hgap : mu_max * B < g) :
    0 < g - mu_max * B - z * hockeyStick p q mu_max := by
  rw [hockeyStick_eq_zero_of_lr_bound p q hp hlr le_rfl, mul_zero, sub_zero]
  linarith

theorem bounded_lr_ic_infeasible {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) {g B mu_max : ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hlr : ∀ i, q i ≤ (1 + mu_max) * p i)
    (hmu_nn : 0 ≤ mu_max)
    (hgap : mu_max * B < g) :
    ∀ (z : ℝ) (_hz : 0 ≤ z) (F : ι → ℝ)
      (_hF0 : ∀ i, 0 ≤ F i) (_hFz : ∀ i, F i ≤ z)
      (_hB : expect p F ≤ B),
      0 < g - (expect q F - expect p F) := by
  intro z _hz F hF0 hFz hB
  have hdual := participation_ic_dual_bound p q F (g := g) (z := z) (B := B) (mu := mu_max)
    hF0 hFz hB hmu_nn
  have hpos := bounded_lr_dual_gap_pos p q (g := g) (B := B) (z := z) hp hlr hgap
  linarith

theorem feasibility_floor_iff {g B mu_max : ℝ} (hmu : 0 < mu_max) :
    mu_max * B < g ↔ B < g / mu_max := by
  rw [lt_div_iff₀ hmu, mul_comm]

/-! ### Laplace `μ_max = 1.5159` Breakdown Specialization -/

def laplaceMuMax : ℝ := 15159 / 10000
def laplaceGRat : ℝ := 101486958586 / 1000000000000
def laplaceBTight : ℝ := 5 / 100
def witness5B : ℝ := 696768629973 / 10000000000000

theorem laplace_mu_max_pos : 0 < laplaceMuMax := by
  unfold laplaceMuMax; norm_num

theorem laplace_feas_floor_bounds :
    669 / 10000 < laplaceGRat / laplaceMuMax ∧
      laplaceGRat / laplaceMuMax < 67 / 1000 := by
  unfold laplaceGRat laplaceMuMax
  constructor <;> norm_num

theorem laplace_tight_budget_below_floor :
    laplaceMuMax * laplaceBTight < laplaceGRat := by
  unfold laplaceMuMax laplaceBTight laplaceGRat
  norm_num

theorem laplace_witness_infeasible {ι : Type*} [Fintype ι]
    (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hlr : ∀ i, q i ≤ (1 + laplaceMuMax) * p i) :
    ∀ (z : ℝ) (_hz : 0 ≤ z) (F : ι → ℝ)
      (_hF0 : ∀ i, 0 ≤ F i) (_hFz : ∀ i, F i ≤ z)
      (_hB : expect p F ≤ laplaceBTight),
      0 < laplaceGRat - (expect q F - expect p F) :=
  bounded_lr_ic_infeasible p q hp hlr (le_of_lt laplace_mu_max_pos)
    laplace_tight_budget_below_floor

theorem laplace_witness5_budget_above_floor :
    laplaceGRat < laplaceMuMax * witness5B := by
  unfold laplaceGRat laplaceMuMax witness5B
  norm_num

/-! ## Part 4: Semantic Witness 5 Rational Witnesses -/

/-- Concrete binary distribution `p = (3/4, 1/4)`. -/
def binP : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- Concrete binary distribution `q = (1/2, 1/2)` with exact LR bound `μ_max = 1`. -/
def binQ : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem binP_nonneg : ∀ i : Fin 2, 0 ≤ binP i := by
  intro i; fin_cases i <;> norm_num [binP]

theorem binQ_nonneg : ∀ i : Fin 2, 0 ≤ binQ i := by
  intro i; fin_cases i <;> simp [binQ]

theorem binP_sum_one : ∑ i : Fin 2, binP i = 1 := by
  simp [Fin.sum_univ_two, binP]; norm_num

theorem binQ_sum_one : ∑ i : Fin 2, binQ i = 1 := by
  simp [Fin.sum_univ_two, binQ]; norm_num

theorem bin_lr_bound : ∀ i : Fin 2, binQ i ≤ (1 + 1) * binP i := by
  intro i; fin_cases i <;> simp [binP, binQ] <;> norm_num

theorem bin_tv_eq : tvDiv binP binQ = 1 / 4 := by
  simp [tvDiv, hockeyStick, Fin.sum_univ_two, binP, binQ]
  norm_num

theorem bin_hockeyStick_half : hockeyStick binP binQ (1 / 2) = 1 / 8 := by
  simp [hockeyStick, Fin.sum_univ_two, binP, binQ]
  norm_num

theorem bin_hockeyStick_one_zero : hockeyStick binP binQ 1 = 0 :=
  hockeyStick_eq_zero_of_lr_bound binP binQ binP_nonneg bin_lr_bound le_rfl

theorem bin_optContract_attains_half (z : ℝ) :
    expect binQ (optContract binP binQ z (1 / 2)) -
      (1 + 1 / 2) * expect binP (optContract binP binQ z (1 / 2)) = z * (1 / 8) := by
  rw [optContract_attains, bin_hockeyStick_half]

theorem bin_infeasible_witness :
    ∀ (z : ℝ) (_hz : 0 ≤ z) (F : Fin 2 → ℝ)
      (_hF0 : ∀ i, 0 ≤ F i) (_hFz : ∀ i, F i ≤ z)
      (_hB : expect binP F ≤ 1 / 20),
      0 < (1 / 10 : ℝ) - (expect binQ F - expect binP F) :=
  bounded_lr_ic_infeasible binP binQ binP_nonneg bin_lr_bound (by norm_num) (by norm_num)

/-! ### Wave 52 Witness 5 Phase-Diagram & Tail-Loss Rational Witnesses -/

def w5GVis : ℝ := 104128613192 / 1000000000000
def w5GInv : ℝ := 101486958586 / 1000000000000
def w5ZICUnif : ℝ := 3992849226 / 10000000000
def w5ZICRebD5 : ℝ := 26749011854 / 10000000000
def w5ZICD5 : ℝ := 5599429713 / 10000000

theorem w5_transition_gap_pos : 0 < w5GVis - w5GInv := by
  unfold w5GVis w5GInv; norm_num

theorem w5_regime_I_point :
    isRegimeI (w5GVis - w5GInv) (1 / 8) (1 / 1000) 0 := by
  unfold isRegimeI C_trans w5GVis w5GInv
  norm_num

theorem w5_regime_II_point :
    isRegimeII (w5GVis - w5GInv) (1 / 8) w5ZICUnif (1 / 10) (1 / 10) := by
  unfold isRegimeII C_trans w5GVis w5GInv w5ZICUnif
  constructor <;> norm_num

theorem w5_regime_III_point :
    isRegimeIII (w5GVis - w5GInv) (1 / 8) w5ZICUnif (1 / 10) (4 / 10) := by
  unfold isRegimeIII C_trans w5GVis w5GInv w5ZICUnif
  constructor <;> norm_num

theorem w5_corner_above_gvis : w5GVis < w5ZICUnif := by
  unfold w5GVis w5ZICUnif; norm_num

theorem w5_tail_loss_ratio_D5 : 200 * w5ZICRebD5 < w5ZICD5 := by
  unfold w5ZICRebD5 w5ZICD5; norm_num

end Wave53.HockeyStickPhase
