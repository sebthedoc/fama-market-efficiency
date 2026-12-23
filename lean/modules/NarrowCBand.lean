import Mathlib

set_option autoImplicit false

/-!
# Wave 63 — NarrowCBand (29th Standalone Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` and `ℚ` capturing the exact algebraic core of
`wave60-narrow-c-band/W60_NARROW_C_BAND.md`:

1. **Effective trading horizon `T_eff(C) = T * σ_z² / (σ_z² + C * T)`:**
   - Strict positivity for `T > 0`, `σ_z² > 0`, `C ≥ 0`.
   - Antitonicity and strict antitonicity in `C ≥ 0`.
   - Exact limiting cases: `T_eff(0) = T`, `C * T_eff(C) < σ_z²`, and `T_eff(C) < σ_z² / C` (`C > 0`).
   - Exact execution-cost shift identity: `1 / (2 * T_eff(C)) = 1 / (2 * T) + C / (2 * σ_z²)`.
   - Orthogonal flow-KL algebraic identity:
     `(β² / (2 * σ_z²)) * (σ_z² * (l_u - l_v)² / (2 * (a + l_v * β))) = β² * (l_u - l_v)² / (4 * (a + l_v * β))`.

2. **Exact Witness 5 budget regime ordering in exact rational arithmetic (`ℚ`):**
   - Representative rationals and outward-rounded rational intervals taken directly from
     `wave60-narrow-c-band/verify_narrow_c_band.out` (`mpmath.iv`, `iv.dps = 50`).
   - Exact strict ordering:
     `0 < C_min < K_vis < C_flow(0.22) < C_flow(0.20) < C_flow(0.18) < G_inv < G_vis`.
   - Exact strict interval separation (`hi_i < lo_{i+1}`) and universal lifting lemma to `ℝ`.
   - Exact band width checks for `C_flow(0.20) - C_min` and `C_flow(0.18) - C_min`.

3. **Exact quadratic flow-KL penalty second-order negligibility bound:**
   - Defines `K_quad c v u = c * (u - v)²`.
   - Proves `∀ ε > 0, ∃ δ > 0, ∀ u, v < u → u < v + δ → K_quad c v u < ε * (u - v)` (and the
     two-sided absolute-value version `|K_quad c v u| < ε * (u - v)` for all `c : ℝ`).
   - Proves the linear-dominance corollary: for any `m > 0`, `C ≥ 0`, `c ≥ 0`,
     `∃ δ > 0, ∀ u, v < u → u < v + δ → C * K_quad c v u < m * (u - v)` (i.e.
     `m * (u - v) - C * K_quad c v u > 0`), showing no finite flow-KL weight `C` deters local
     deviations `u → v⁺` against a positive first-order linear term.
   - Proves the Lipschitz bridge from `K_flow` to `K_quad`.

4. **Concrete Witness 5 semantic witnesses:**
   - `T_eff` enclosure check at `C = 0.02`, strict ordering across `[0, C_min, C_flow(0.22), C_flow(0.20), C_flow(0.18)]`.
   - `K_vis` strictly inside `(C_min, C_flow(0.20))` and exact band widths.
   - Local negligibility instantiated at Witness 5 obedience `v = 0.20` and `J'(0.20)`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `extern`.
-/

namespace Wave63
namespace NarrowCBand

/-! ## Section 1: Effective Trading Horizon `T_eff(C)` & Flow-KL Identity -/

/-- Effective trading horizon under smooth flow-KL penalty weight `C`:
`T_eff(T, σ², C) = T * σ² / (σ² + C * T)`. -/
noncomputable def T_eff (T sig2 C : ℝ) : ℝ :=
  T * sig2 / (sig2 + C * T)

/-- Strict positivity of the denominator `σ² + C * T` for `T > 0, σ² > 0, C ≥ 0`. -/
theorem T_eff_denom_pos {T sig2 C : ℝ} (hT : 0 < T) (hsig : 0 < sig2) (hC : 0 ≤ C) :
    0 < sig2 + C * T := by
  have hCT : 0 ≤ C * T := mul_nonneg hC hT.le
  linarith

/-- Strict positivity: `0 < T_eff(C)` whenever `T > 0, σ² > 0, C ≥ 0`. -/
theorem T_eff_pos {T sig2 C : ℝ} (hT : 0 < T) (hsig : 0 < sig2) (hC : 0 ≤ C) :
    0 < T_eff T sig2 C := by
  unfold T_eff
  exact div_pos (mul_pos hT hsig) (T_eff_denom_pos hT hsig hC)

/-- Exact zero-penalty limit: `T_eff(0) = T` whenever `σ² ≠ 0`. -/
theorem T_eff_zero {T sig2 : ℝ} (hsig : sig2 ≠ 0) :
    T_eff T sig2 0 = T := by
  unfold T_eff
  field_simp [hsig]
  ring

/-- Antitonicity: `0 ≤ C₁ ≤ C₂ → T_eff(C₂) ≤ T_eff(C₁)` for `T > 0, σ² > 0`. -/
theorem T_eff_antitone {T sig2 C1 C2 : ℝ}
    (hT : 0 < T) (hsig : 0 < sig2) (hC1 : 0 ≤ C1) (h12 : C1 ≤ C2) :
    T_eff T sig2 C2 ≤ T_eff T sig2 C1 := by
  unfold T_eff
  have hd1 : 0 < sig2 + C1 * T := T_eff_denom_pos hT hsig hC1
  have hd2 : 0 < sig2 + C2 * T := T_eff_denom_pos hT hsig (le_trans hC1 h12)
  have hnum : 0 < T * sig2 := mul_pos hT hsig
  have hden_le : sig2 + C1 * T ≤ sig2 + C2 * T := by
    nlinarith
  exact div_le_div_of_nonneg_left hnum.le hd1 hden_le

/-- Strict antitonicity: `0 ≤ C₁ < C₂ → T_eff(C₂) < T_eff(C₁)` for `T > 0, σ² > 0`. -/
theorem T_eff_strictAnti {T sig2 C1 C2 : ℝ}
    (hT : 0 < T) (hsig : 0 < sig2) (hC1 : 0 ≤ C1) (h12 : C1 < C2) :
    T_eff T sig2 C2 < T_eff T sig2 C1 := by
  unfold T_eff
  have hd1 : 0 < sig2 + C1 * T := T_eff_denom_pos hT hsig hC1
  have hd2 : 0 < sig2 + C2 * T := T_eff_denom_pos hT hsig (le_trans hC1 h12.le)
  have hnum : 0 < T * sig2 := mul_pos hT hsig
  have hden_lt : sig2 + C1 * T < sig2 + C2 * T := by
    nlinarith
  exact div_lt_div_of_pos_left hnum hd1 hden_lt

/-- Upper bound by the unpenalized horizon: `T_eff(C) ≤ T` for `T > 0, σ² > 0, C ≥ 0`. -/
theorem T_eff_le_T {T sig2 C : ℝ} (hT : 0 < T) (hsig : 0 < sig2) (hC : 0 ≤ C) :
    T_eff T sig2 C ≤ T := by
  calc
    T_eff T sig2 C ≤ T_eff T sig2 0 := T_eff_antitone hT hsig le_rfl hC
    _ = T := T_eff_zero hsig.ne'

/-- Exact large-`C` envelope: `C * T_eff(C) < σ²` for all `T > 0, σ² > 0, C ≥ 0`. -/
theorem mul_T_eff_lt_sig2 {T sig2 C : ℝ} (hT : 0 < T) (hsig : 0 < sig2) (hC : 0 ≤ C) :
    C * T_eff T sig2 C < sig2 := by
  unfold T_eff
  have hd : 0 < sig2 + C * T := T_eff_denom_pos hT hsig hC
  rw [mul_div_assoc', div_lt_iff₀ hd]
  nlinarith

/-- Decay envelope for positive penalty: `T_eff(C) < σ² / C` for `T > 0, σ² > 0, C > 0`. -/
theorem T_eff_lt_sig2_div_C {T sig2 C : ℝ} (hT : 0 < T) (hsig : 0 < sig2) (hC : 0 < C) :
    T_eff T sig2 C < sig2 / C := by
  rw [lt_div_iff₀ hC]
  linarith [mul_T_eff_lt_sig2 hT hsig hC.le]

/-- Exact quadratic execution-cost shift identity from W60 §3.1:
`1 / (2 * T_eff(C)) = 1 / (2 * T) + C / (2 * σ²)`. -/
theorem inv_two_T_eff_eq {T sig2 C : ℝ} (hT : 0 < T) (hsig : 0 < sig2) (hC : 0 ≤ C) :
    1 / (2 * T_eff T sig2 C) = 1 / (2 * T) + C / (2 * sig2) := by
  unfold T_eff
  have hd : sig2 + C * T ≠ 0 := (T_eff_denom_pos hT hsig hC).ne'
  have hT0 : T ≠ 0 := hT.ne'
  have hsig0 : sig2 ≠ 0 := hsig.ne'
  field_simp [hd, hT0, hsig0]

/-- Public discrepancy variance `S(u, β) = σ² * (l_u - l_v)² / (2 * (a + l_v * β))`. -/
noncomputable def S_var (sig2 l_u l_v a β : ℝ) : ℝ :=
  sig2 * (l_u - l_v) ^ 2 / (2 * (a + l_v * β))

/-- Flow KL rate `K(u, β) = (β² / (2 * σ²)) * S(u, β)`. -/
noncomputable def K_flow (sig2 l_u l_v a β : ℝ) : ℝ :=
  (β ^ 2 / (2 * sig2)) * S_var sig2 l_u l_v a β

/-- Exact closed-form cancellation of `σ²` in `K_flow`:
`K_flow = β² * (l_u - l_v)² / (4 * (a + l_v * β))`. -/
theorem K_flow_closed_form {sig2 l_u l_v a β : ℝ}
    (hsig : sig2 ≠ 0) :
    K_flow sig2 l_u l_v a β = β ^ 2 * (l_u - l_v) ^ 2 / (4 * (a + l_v * β)) := by
  unfold K_flow S_var
  field_simp [hsig]
  ring

/-- Nonnegativity of `K_flow` under stability `a + l_v * β > 0` and `σ² > 0`. -/
theorem K_flow_nonneg {sig2 l_u l_v a β : ℝ}
    (hsig : 0 < sig2) (hden : 0 < a + l_v * β) :
    0 ≤ K_flow sig2 l_u l_v a β := by
  rw [K_flow_closed_form hsig.ne']
  positivity

/-- Vanishing at obedience (`l_u = l_v`): `K_flow = 0`. -/
theorem K_flow_at_obedience {sig2 l_v a β : ℝ}
    (hsig : sig2 ≠ 0) :
    K_flow sig2 l_v l_v a β = 0 := by
  rw [K_flow_closed_form hsig]
  ring

/-- Vanishing for pure `Q`-invisible strategies (`β = 0`): `K_flow = 0`. -/
theorem K_flow_at_invisible {sig2 l_u l_v a : ℝ}
    (hsig : sig2 ≠ 0) :
    K_flow sig2 l_u l_v a 0 = 0 := by
  rw [K_flow_closed_form hsig]
  ring

/-! ## Section 2: Exact Witness 5 Budget Regime Ordering in `ℚ` -/

/-- Exact rational representative values from `wave60-narrow-c-band/verify_narrow_c_band.out`
(`mpmath.iv`, `iv.dps = 50`). -/
def C_min_q      : ℚ := 2641654606032383928782301 / 10 ^ 27
def K_vis_q      : ℚ := 3045907048127494136161245 / 10 ^ 27
def C_flow_022_q : ℚ := 3630835928712613288223801 / 10 ^ 26
def C_flow_020_q : ℚ := 3951734731538445053551817 / 10 ^ 26
def C_flow_018_q : ℚ := 4270452945774528957387764 / 10 ^ 26
def G_inv_q      : ℚ := 1014869585855917241669531 / 10 ^ 25
def G_vis_q      : ℚ := 1041286131916241080957354 / 10 ^ 25

/-- Outward-rounded rational interval endpoints `[lo, hi]` strictly bracketing each certified
`mpmath.iv` enclosure in `verify_narrow_c_band.out`. -/
def C_min_lo      : ℚ := 2641654606032383928782300 / 10 ^ 27
def C_min_hi      : ℚ := 2641654606032383928782302 / 10 ^ 27
def K_vis_lo      : ℚ := 3045907048127494136161244 / 10 ^ 27
def K_vis_hi      : ℚ := 3045907048127494136161246 / 10 ^ 27
def C_flow_022_lo : ℚ := 3630835928712613288223800 / 10 ^ 26
def C_flow_022_hi : ℚ := 3630835928712613288223802 / 10 ^ 26
def C_flow_020_lo : ℚ := 3951734731538445053551816 / 10 ^ 26
def C_flow_020_hi : ℚ := 3951734731538445053551818 / 10 ^ 26
def C_flow_018_lo : ℚ := 4270452945774528957387763 / 10 ^ 26
def C_flow_018_hi : ℚ := 4270452945774528957387765 / 10 ^ 26
def G_inv_lo      : ℚ := 1014869585855917241669530 / 10 ^ 25
def G_inv_hi      : ℚ := 1014869585855917241669532 / 10 ^ 25
def G_vis_lo      : ℚ := 1041286131916241080957353 / 10 ^ 25
def G_vis_hi      : ℚ := 1041286131916241080957355 / 10 ^ 25

/-- Exact rational strict ordering of Witness 5 budget regime thresholds:
`0 < C_min < K_vis < C_flow(0.22) < C_flow(0.20) < C_flow(0.18) < G_inv < G_vis`. -/
theorem witness5_regime_ordering_Q :
    0 < C_min_q ∧
    C_min_q < K_vis_q ∧
    K_vis_q < C_flow_022_q ∧
    C_flow_022_q < C_flow_020_q ∧
    C_flow_020_q < C_flow_018_q ∧
    C_flow_018_q < G_inv_q ∧
    G_inv_q < G_vis_q := by
  unfold C_min_q K_vis_q C_flow_022_q C_flow_020_q C_flow_018_q G_inv_q G_vis_q
  norm_num

/-- Strict separation of the outward-rounded rational interval enclosures:
`0 < C_min_lo`, `C_min_hi < K_vis_lo`, ..., `G_inv_hi < G_vis_lo`. -/
theorem witness5_interval_strict_separation_Q :
    0 < C_min_lo ∧
    C_min_lo ≤ C_min_hi ∧
    C_min_hi < K_vis_lo ∧
    K_vis_lo ≤ K_vis_hi ∧
    K_vis_hi < C_flow_022_lo ∧
    C_flow_022_lo ≤ C_flow_022_hi ∧
    C_flow_022_hi < C_flow_020_lo ∧
    C_flow_020_lo ≤ C_flow_020_hi ∧
    C_flow_020_hi < C_flow_018_lo ∧
    C_flow_018_lo ≤ C_flow_018_hi ∧
    C_flow_018_hi < G_inv_lo ∧
    G_inv_lo ≤ G_inv_hi ∧
    G_inv_hi < G_vis_lo ∧
    G_vis_lo ≤ G_vis_hi := by
  unfold C_min_lo C_min_hi K_vis_lo K_vis_hi
    C_flow_022_lo C_flow_022_hi C_flow_020_lo C_flow_020_hi
    C_flow_018_lo C_flow_018_hi G_inv_lo G_inv_hi G_vis_lo G_vis_hi
  norm_num

/-- Exact consistency of `C_min = G_vis - G_inv` across the outward-rounded rational intervals:
`G_vis_lo - G_inv_hi ≤ C_min_hi` and `C_min_lo ≤ G_vis_hi - G_inv_lo`. -/
theorem witness5_C_min_interval_consistent_Q :
    G_vis_lo - G_inv_hi ≤ C_min_hi ∧ C_min_lo ≤ G_vis_hi - G_inv_lo := by
  unfold C_min_lo C_min_hi G_inv_lo G_inv_hi G_vis_lo G_vis_hi
  norm_num

/-- Universal lifting theorem: ANY real thresholds lying in the outward-rounded rational
enclosures satisfy the strict Witness 5 budget regime ordering over `ℝ`. -/
theorem witness5_regime_ordering_of_mem_intervals
    {c_min k_vis c22 c20 c18 g_inv g_vis : ℝ}
    (hc_min : (C_min_lo : ℝ) ≤ c_min ∧ c_min ≤ (C_min_hi : ℝ))
    (hk_vis : (K_vis_lo : ℝ) ≤ k_vis ∧ k_vis ≤ (K_vis_hi : ℝ))
    (hc22   : (C_flow_022_lo : ℝ) ≤ c22 ∧ c22 ≤ (C_flow_022_hi : ℝ))
    (hc20   : (C_flow_020_lo : ℝ) ≤ c20 ∧ c20 ≤ (C_flow_020_hi : ℝ))
    (hc18   : (C_flow_018_lo : ℝ) ≤ c18 ∧ c18 ≤ (C_flow_018_hi : ℝ))
    (hginv  : (G_inv_lo : ℝ) ≤ g_inv ∧ g_inv ≤ (G_inv_hi : ℝ))
    (hgvis  : (G_vis_lo : ℝ) ≤ g_vis ∧ g_vis ≤ (G_vis_hi : ℝ)) :
    0 < c_min ∧ c_min < k_vis ∧ k_vis < c22 ∧ c22 < c20 ∧ c20 < c18 ∧ c18 < g_inv ∧ g_inv < g_vis := by
  obtain ⟨h0, _, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _⟩ :=
    witness5_interval_strict_separation_Q
  have h0' : (0 : ℝ) < (C_min_lo : ℝ) := by exact_mod_cast h0
  have h1' : (C_min_hi : ℝ) < (K_vis_lo : ℝ) := by exact_mod_cast h1
  have h2' : (K_vis_hi : ℝ) < (C_flow_022_lo : ℝ) := by exact_mod_cast h2
  have h3' : (C_flow_022_hi : ℝ) < (C_flow_020_lo : ℝ) := by exact_mod_cast h3
  have h4' : (C_flow_020_hi : ℝ) < (C_flow_018_lo : ℝ) := by exact_mod_cast h4
  have h5' : (C_flow_018_hi : ℝ) < (G_inv_lo : ℝ) := by exact_mod_cast h5
  have h6' : (G_inv_hi : ℝ) < (G_vis_lo : ℝ) := by exact_mod_cast h6
  exact ⟨lt_of_lt_of_le h0' hc_min.1,
         lt_of_le_of_lt hc_min.2 (lt_of_lt_of_le h1' hk_vis.1),
         lt_of_le_of_lt hk_vis.2 (lt_of_lt_of_le h2' hc22.1),
         lt_of_le_of_lt hc22.2 (lt_of_lt_of_le h3' hc20.1),
         lt_of_le_of_lt hc20.2 (lt_of_lt_of_le h4' hc18.1),
         lt_of_le_of_lt hc18.2 (lt_of_lt_of_le h5' hginv.1),
         lt_of_le_of_lt hginv.2 (lt_of_lt_of_le h6' hgvis.1)⟩

/-- Exact Witness 5 band widths in `ℚ`:
`0.036875 < C_flow(0.20) - C_min < 0.036876` and `0.040062 < C_flow(0.18) - C_min < 0.040063`. -/
theorem witness5_band_widths_Q :
    (36875 / 10 ^ 6 : ℚ) < C_flow_020_q - C_min_q ∧
    C_flow_020_q - C_min_q < (36876 / 10 ^ 6 : ℚ) ∧
    (40062 / 10 ^ 6 : ℚ) < C_flow_018_q - C_min_q ∧
    C_flow_018_q - C_min_q < (40063 / 10 ^ 6 : ℚ) := by
  unfold C_flow_020_q C_flow_018_q C_min_q
  norm_num

/-! ## Section 3: Quadratic Flow-KL Penalty Second-Order Negligibility -/

/-- Quadratic flow-KL penalty model `K(u) = c * (u - v)²`. -/
def K_quad (c v u : ℝ) : ℝ :=
  c * (u - v) ^ 2

/-- Nonnegativity of `K_quad` when `c ≥ 0`. -/
theorem K_quad_nonneg {c v u : ℝ} (hc : 0 ≤ c) :
    0 ≤ K_quad c v u := by
  unfold K_quad
  positivity

/-- Vanishing at obedience `u = v`. -/
theorem K_quad_at_v (c v : ℝ) :
    K_quad c v v = 0 := by
  unfold K_quad
  ring

/-- Second-order negligibility of `K_quad(u) = c * (u - v)²` relative to `(u - v)` as `u → v⁺`:
for all `c ≥ 0` and all `ε > 0`, there exists `δ > 0` such that
`v < u < v + δ → K_quad c v u < ε * (u - v)`. -/
theorem K_quad_little_o_pos {c v : ℝ} (hc : 0 ≤ c) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ, v < u → u < v + δ → K_quad c v u < ε * (u - v) := by
  intro ε hε
  refine ⟨ε / (c + 1), by positivity, ?_⟩
  intro u hlo hhi
  unfold K_quad
  have hdu : 0 < u - v := by linarith
  have hlt : u - v < ε / (c + 1) := by linarith
  have hmul : (c + 1) * (u - v) < ε := by
    have hc1 : 0 < c + 1 := by linarith
    exact (lt_div_iff₀ hc1).mp hlt |> fun h => by linarith
  have hc_lt : c * (u - v) < ε := by nlinarith
  nlinarith

/-- Two-sided absolute-value little-o bound for arbitrary `c : ℝ`:
`∀ ε > 0, ∃ δ > 0, ∀ u, v < u → u < v + δ → |K_quad c v u| < ε * (u - v)`. -/
theorem K_quad_abs_little_o (c v : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ, v < u → u < v + δ → |K_quad c v u| < ε * (u - v) := by
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := K_quad_little_o_pos (c := |c|) (v := v) (abs_nonneg c) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u hlo hhi
  have heq : |K_quad c v u| = K_quad |c| v u := by
    unfold K_quad
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u - v))]
  rw [heq]
  exact hbound u hlo hhi

/-- Local linear dominance corollary (W60 §3.3):
for any positive linear marginal slope `m > 0` (e.g., `J'(v) - z * c_M(β) > 0`), any finite
flow-KL penalty weight `C ≥ 0`, and any quadratic coefficient `c ≥ 0`, there exists `δ > 0`
such that for all `u ∈ (v, v + δ)`, `C * K_quad c v u < m * (u - v)`. -/
theorem linear_term_dominates_K_quad {m C c v : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hc : 0 ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ, v < u → u < v + δ → C * K_quad c v u < m * (u - v) := by
  obtain ⟨δ, hδ, hbound⟩ := K_quad_little_o_pos (c := C * c) (v := v) (mul_nonneg hC hc) m hm
  refine ⟨δ, hδ, ?_⟩
  intro u hlo hhi
  have hrew : C * K_quad c v u = K_quad (C * c) v u := by
    unfold K_quad
    ring
  rw [hrew]
  exact hbound u hlo hhi

/-- Positive net local payoff corollary: `m * (u - v) - C * K_quad c v u > 0` on `(v, v + δ)`. -/
theorem net_local_payoff_pos {m C c v : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hc : 0 ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ, v < u → u < v + δ → 0 < m * (u - v) - C * K_quad c v u := by
  obtain ⟨δ, hδ, hbound⟩ := linear_term_dominates_K_quad hm hC hc
  refine ⟨δ, hδ, ?_⟩
  intro u hlo hhi
  linarith [hbound u hlo hhi]

/-- Lipschitz bridge from the exact coupled `K_flow` to `K_quad`:
whenever `|l_u - l_v| ≤ L * |u - v|`, `σ² > 0`, and `a + l_v * β > 0`,
`K_flow sig2 l_u l_v a β ≤ K_quad (β² * L² / (4 * (a + l_v * β))) v u`. -/
theorem K_flow_le_K_quad_of_lipschitz {sig2 l_u l_v a β L u v : ℝ}
    (hsig : 0 < sig2) (hden : 0 < a + l_v * β) (hlip : |l_u - l_v| ≤ L * |u - v|) :
    K_flow sig2 l_u l_v a β ≤ K_quad (β ^ 2 * L ^ 2 / (4 * (a + l_v * β))) v u := by
  rw [K_flow_closed_form hsig.ne']
  unfold K_quad
  have hsq : (l_u - l_v) ^ 2 ≤ L ^ 2 * (u - v) ^ 2 := by
    have h1 : |l_u - l_v| ^ 2 ≤ (L * |u - v|) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (l_u - l_v)]) hlip
    calc
      (l_u - l_v) ^ 2 = |l_u - l_v| ^ 2 := (sq_abs (l_u - l_v)).symm
      _ ≤ (L * |u - v|) ^ 2 := h1
      _ = L ^ 2 * |u - v| ^ 2 := by ring
      _ = L ^ 2 * (u - v) ^ 2 := by rw [sq_abs]
  have hcoef : 0 ≤ β ^ 2 / (4 * (a + l_v * β)) := by positivity
  calc
    β ^ 2 * (l_u - l_v) ^ 2 / (4 * (a + l_v * β))
        = (β ^ 2 / (4 * (a + l_v * β))) * (l_u - l_v) ^ 2 := by ring
    _ ≤ (β ^ 2 / (4 * (a + l_v * β))) * (L ^ 2 * (u - v) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hcoef
    _ = β ^ 2 * L ^ 2 / (4 * (a + l_v * β)) * (u - v) ^ 2 := by ring

/-! ## Section 4: Concrete Witness 5 Semantic Witnesses -/

/-- Witness 5 benchmark parameters `T_comm` (rational), `σ_z² = 1`, `C = 0.02`. -/
def w5_T_comm_q : ℚ := 7506678664573357212820147 / 10 ^ 24
def w5_J_prime_v_q : ℚ := 1345382764891052 / 10 ^ 15

/-- Witness 5 semantic witness: at `C = 0.02`, `T_eff(0.02)` lies in `(6.52678, 6.52679)`
(matching `W60_NARROW_C_BAND.md`: `6.5267886`) and satisfies `0.02 * T_eff(0.02) < 1`. -/
theorem witness5_T_eff_at_002 :
    (652678 / 10 ^ 5 : ℝ) < T_eff (w5_T_comm_q : ℝ) 1 (1 / 50) ∧
    T_eff (w5_T_comm_q : ℝ) 1 (1 / 50) < (652679 / 10 ^ 5 : ℝ) ∧
    (1 / 50 : ℝ) * T_eff (w5_T_comm_q : ℝ) 1 (1 / 50) < 1 := by
  have hT : (0 : ℝ) < (w5_T_comm_q : ℝ) := by unfold w5_T_comm_q; norm_num
  refine ⟨?_, ?_, mul_T_eff_lt_sig2 hT (by norm_num) (by norm_num)⟩
  · unfold T_eff w5_T_comm_q; norm_num
  · unfold T_eff w5_T_comm_q; norm_num

/-- Witness 5 semantic witness: strict antitonicity of `T_eff(C)` across the narrow band
endpoints `0 < C_min < C_flow(0.22) < C_flow(0.20) < C_flow(0.18)`. -/
theorem witness5_T_eff_strict_order :
    T_eff (w5_T_comm_q : ℝ) 1 (C_flow_018_q : ℝ) <
      T_eff (w5_T_comm_q : ℝ) 1 (C_flow_020_q : ℝ) ∧
    T_eff (w5_T_comm_q : ℝ) 1 (C_flow_020_q : ℝ) <
      T_eff (w5_T_comm_q : ℝ) 1 (C_flow_022_q : ℝ) ∧
    T_eff (w5_T_comm_q : ℝ) 1 (C_flow_022_q : ℝ) <
      T_eff (w5_T_comm_q : ℝ) 1 (C_min_q : ℝ) ∧
    T_eff (w5_T_comm_q : ℝ) 1 (C_min_q : ℝ) <
      T_eff (w5_T_comm_q : ℝ) 1 0 := by
  have hT : (0 : ℝ) < (w5_T_comm_q : ℝ) := by unfold w5_T_comm_q; norm_num
  obtain ⟨h0, h1, h2, h3, h4, _, _⟩ := witness5_regime_ordering_Q
  have h0' : (0 : ℝ) < (C_min_q : ℝ) := by exact_mod_cast h0
  have h2' : (C_min_q : ℝ) < (C_flow_022_q : ℝ) := by exact_mod_cast lt_trans h1 h2
  have h3' : (C_flow_022_q : ℝ) < (C_flow_020_q : ℝ) := by exact_mod_cast h3
  have h4' : (C_flow_020_q : ℝ) < (C_flow_018_q : ℝ) := by exact_mod_cast h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact T_eff_strictAnti hT (by norm_num) (by linarith) h4'
  · exact T_eff_strictAnti hT (by norm_num) (by linarith) h3'
  · exact T_eff_strictAnti hT (by norm_num) h0'.le h2'
  · exact T_eff_strictAnti hT (by norm_num) le_rfl h0'

/-- Witness 5 semantic witness: the global visible HJB optimizer's flow KL rate
`K(W_vis, b_vis)` lies strictly inside the narrow band `(C_min, C_flow(0.20))`. -/
theorem witness5_K_vis_in_narrow_band_Q :
    C_min_q < K_vis_q ∧ K_vis_q < C_flow_020_q := by
  obtain ⟨_, h1, h2, h3, _, _, _⟩ := witness5_regime_ordering_Q
  exact ⟨h1, lt_trans h2 h3⟩

/-- Witness 5 semantic witness: at obedience `v = 0.20` with exact `J'(0.20) = 1.345382764891052`,
any finite flow-KL weight `C ≥ 0` and quadratic penalty coefficient `c ≥ 0` is strictly
dominated by the linear gain term near `v⁺`. -/
theorem witness5_local_linear_dominance {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ, (1 / 5 : ℝ) < u → u < (1 / 5 : ℝ) + δ →
        C * K_quad c (1 / 5) u < (w5_J_prime_v_q : ℝ) * (u - 1 / 5) := by
  have hm : (0 : ℝ) < (w5_J_prime_v_q : ℝ) := by unfold w5_J_prime_v_q; norm_num
  exact linear_term_dominates_K_quad hm hC hc

end NarrowCBand
end Wave63
