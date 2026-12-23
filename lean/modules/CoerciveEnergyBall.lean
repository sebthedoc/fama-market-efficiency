import Mathlib

set_option autoImplicit false

namespace Wave53.CoerciveEnergyBall

/-!
# Wave 53 — Formal Algebraic Cores of Wave 51 (Kneser–Fan, Gate 1 Energy Ball, Regime C Geometric Series)

Formalizes the three core algebraic arguments from `wave51-kneser-coercive/W51_KNESER_COERCIVE_PROOFS.md`:
1. **V21-02 (P0) — Blind-spot pushforward non-injectivity:**
   Why the strategy-mixture space `Δ(Fin 4)` equipped with the weak topology induced by contracts
   is non-Hausdorff (two distinct probability distributions `λ_A ≠ λ_B` with `TV(λ_A, λ_B) = 1`
   map to the exact same observable triple `Ψ(λ_A) = Ψ(λ_B)` and yield identical payoffs for
   every contract `F`), while the product norm `‖·‖_E` on the Banach image `K` is strictly Hausdorff.
2. **V21-05a (P1) — Gate 1 Coercive `L²` Energy Ball (Variants 1 & 2):**
   - Variant 1 (`B_H^+`-charged net payoff `g̃_H ≥ -C - z`): `E ≤ 2*T*H*(G + C + z) + 2*T*h*V_0`.
   - Variant 2 (uncharged gross payoff `g_H ≥ -C - z`): `E ≤ 2*T*H*(G + C_flow + C + z) + 2*T*h*V_0`.
   - Capacity-independent constant `2*T*h = b_w² / (2*a)`.
   - Zero-loss candidate inclusion and linear-in-`H` Young-convolution control ball upgrade.
3. **V21-05b (P1) — Regime C Chained Geometric Series Bound:**
   - Exact closed form `∑ j ∈ Finset.range K, r^(j + 1) = r * (1 - r^K) / (1 - r)`.
   - Bounds `≤ r / (1 - r)` (for `0 ≤ r < 1`) and `< r / (1 - r)` (for `0 < r < 1`).
   - Chained filter-mismatch bound `≤ K * E_per / (1 - r)`.
   - Witness 5 exponential specialization at `r = Real.exp (-2 * a * Δ_a)` and `a = 3/10, Δ_a = 10`.
-/

/-! ## Section 1: V21-02 (P0) — Blind-Spot Pushforward Non-Injectivity & Hausdorff Image `K` -/

/-- A probability distribution on `Fin 4`. -/
def IsProbDist4 (μ : Fin 4 → ℚ) : Prop :=
  (∀ i : Fin 4, 0 ≤ μ i) ∧ (∑ i : Fin 4, μ i) = 1

/-- Total variation distance on `Fin 4` over `ℚ`. -/
def tvDist4 (μ ν : Fin 4 → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ i : Fin 4, |μ i - ν i|

/-- Blind-spot mixture `λ_A = δ_{x_rand}` placed on index `0`. -/
def lambdaA : Fin 4 → ℚ :=
  ![1, 0, 0, 0]

/-- Blind-spot mixture `λ_B = (29/50) δ_11 + (21/100) δ_10 + (21/100) δ_01` on indices `1, 2, 3`. -/
def lambdaB : Fin 4 → ℚ :=
  ![0, 29 / 50, 21 / 100, 21 / 100]

theorem lambdaA_isProb : IsProbDist4 lambdaA := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [lambdaA]
  · norm_num [Fin.sum_univ_four, lambdaA]

theorem lambdaB_isProb : IsProbDist4 lambdaB := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [lambdaB]
  · norm_num [Fin.sum_univ_four, lambdaB]

theorem blindSpot_distinct : lambdaA ≠ lambdaB := by
  intro h
  have h0 := congr_fun h 0
  norm_num [lambdaA, lambdaB] at h0

theorem blindSpot_tv_eq_one : tvDist4 lambdaA lambdaB = 1 := by
  norm_num [tvDist4, Fin.sum_univ_four, lambdaA, lambdaB]

/-- Observable triple `(s, δp, δa) ∈ ℝ × ℝ^m × ℝ^n` in the Banach image space `E`. -/
structure ObsTriple (m n : ℕ) where
  g : ℝ
  dp : Fin m → ℝ
  da : Fin n → ℝ

/-- Product `L¹` Banach norm `‖(s, δp, δa)‖_E = |s| + ∑ |δp_i| + ∑ |δa_j|`. -/
def eNorm {m n : ℕ} (x : ObsTriple m n) : ℝ :=
  |x.g| + (∑ i : Fin m, |x.dp i|) + (∑ j : Fin n, |x.da j|)

/-- Subtraction of observable triples. -/
def obsSub {m n : ℕ} (x y : ObsTriple m n) : ObsTriple m n :=
  { g := x.g - y.g
    dp := fun i => x.dp i - y.dp i
    da := fun j => x.da j - y.da j }

theorem eNorm_nonneg {m n : ℕ} (x : ObsTriple m n) : 0 ≤ eNorm x := by
  unfold eNorm
  have h1 : 0 ≤ |x.g| := abs_nonneg _
  have h2 : 0 ≤ ∑ i : Fin m, |x.dp i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have h3 : 0 ≤ ∑ j : Fin n, |x.da j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  linarith

/-- Hausdorffness / point separation of the Banach norm `‖·‖_E`. -/
theorem eNorm_eq_zero_iff {m n : ℕ} (x y : ObsTriple m n) :
    eNorm (obsSub x y) = 0 ↔ x = y := by
  constructor
  · intro h
    unfold eNorm obsSub at h
    have h1 : 0 ≤ |x.g - y.g| := abs_nonneg _
    have h2 : 0 ≤ ∑ i : Fin m, |x.dp i - y.dp i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have h3 : 0 ≤ ∑ j : Fin n, |x.da j - y.da j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    have hg_zero : |x.g - y.g| = 0 := by linarith
    have hp_sum : ∑ i : Fin m, |x.dp i - y.dp i| = 0 := by linarith
    have ha_sum : ∑ j : Fin n, |x.da j - y.da j| = 0 := by linarith
    have hg : x.g = y.g := sub_eq_zero.mp (abs_eq_zero.mp hg_zero)
    have hp : x.dp = y.dp := by
      funext i
      have hi : |x.dp i - y.dp i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (x.dp k - y.dp k))).mp hp_sum i (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hi)
    have ha : x.da = y.da := by
      funext j
      have hj : |x.da j - y.da j| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (x.da k - y.da k))).mp ha_sum j (Finset.mem_univ j)
      exact sub_eq_zero.mp (abs_eq_zero.mp hj)
    cases x; cases y
    simp_all
  · intro h
    subst h
    simp [eNorm, obsSub]

/-- Linear pushforward `Ψ : Δ(Fin 4) → E` induced by pure strategy observables. -/
def pushforward {m n : ℕ} (pure : Fin 4 → ObsTriple m n) (μ : Fin 4 → ℚ) : ObsTriple m n :=
  { g := ∑ k : Fin 4, (μ k : ℝ) * (pure k).g
    dp := fun i => ∑ k : Fin 4, (μ k : ℝ) * (pure k).dp i
    da := fun j => ∑ k : Fin 4, (μ k : ℝ) * (pure k).da j }

/-- Descended contract payoff `Φ̂(F, (s, δp, δa)) = s - ⟨F_flow, δp⟩ - ⟨F_mark, δa⟩`. -/
def contractEval {m n : ℕ} (F_flow : Fin m → ℝ) (F_mark : Fin n → ℝ) (x : ObsTriple m n) : ℝ :=
  x.g - (∑ i : Fin m, F_flow i * x.dp i) - (∑ j : Fin n, F_mark j * x.da j)

/-- A pure strategy menu satisfies the blind-spot equivalence condition when pure strategy `0`
    (`x_rand`) has the exact same observable triple as the mixture `lambdaB`. -/
def HasBlindSpot {m n : ℕ} (pure : Fin 4 → ObsTriple m n) : Prop :=
  (pure 0).g = (29 / 50 : ℝ) * (pure 1).g + (21 / 100 : ℝ) * (pure 2).g + (21 / 100 : ℝ) * (pure 3).g ∧
  (∀ i : Fin m, (pure 0).dp i =
    (29 / 50 : ℝ) * (pure 1).dp i + (21 / 100 : ℝ) * (pure 2).dp i + (21 / 100 : ℝ) * (pure 3).dp i) ∧
  (∀ j : Fin n, (pure 0).da j =
    (29 / 50 : ℝ) * (pure 1).da j + (21 / 100 : ℝ) * (pure 2).da j + (21 / 100 : ℝ) * (pure 3).da j)

/-- Distinct mixtures `λ_A ≠ λ_B` collapse to the exact same observable triple in `E`. -/
theorem blindSpot_pushforward_eq {m n : ℕ} (pure : Fin 4 → ObsTriple m n)
    (h : HasBlindSpot pure) :
    pushforward pure lambdaA = pushforward pure lambdaB := by
  obtain ⟨hg, hp, ha⟩ := h
  unfold pushforward
  congr 1
  · simp [Fin.sum_univ_four, lambdaA, lambdaB, hg]
  · funext i
    simp [Fin.sum_univ_four, lambdaA, lambdaB, hp i]
  · funext j
    simp [Fin.sum_univ_four, lambdaA, lambdaB, ha j]

/-- The Banach-space distance `‖Ψ(λ_A) - Ψ(λ_B)‖_E` is identically zero. -/
theorem blindSpot_eNorm_zero {m n : ℕ} (pure : Fin 4 → ObsTriple m n)
    (h : HasBlindSpot pure) :
    eNorm (obsSub (pushforward pure lambdaA) (pushforward pure lambdaB)) = 0 := by
  rw [eNorm_eq_zero_iff]
  exact blindSpot_pushforward_eq pure h

/-- Every contract `(F_flow, F_mark)` evaluates identically on `Ψ(λ_A)` and `Ψ(λ_B)`. -/
theorem blindSpot_contract_eq {m n : ℕ} (pure : Fin 4 → ObsTriple m n)
    (h : HasBlindSpot pure) (F_flow : Fin m → ℝ) (F_mark : Fin n → ℝ) :
    contractEval F_flow F_mark (pushforward pure lambdaA) =
    contractEval F_flow F_mark (pushforward pure lambdaB) := by
  rw [blindSpot_pushforward_eq pure h]

/-- Canonical Wave 51 §1.5 numerical witness:
    non-trivial observable profile with nonzero `dp` on pure strategies `0` and `2`,
    exact blind-spot equivalence, and exact zero-gap saddle value `R* = 9/50`. -/
noncomputable def w51Pure : Fin 4 → ObsTriple 1 1 :=
  fun k =>
    match k with
    | ⟨0, _⟩ => { g := 9 / 50 + (21 / 100) * (21 / 100), dp := fun _ => 21 / 100, da := fun _ => 0 }
    | ⟨1, _⟩ => { g := 9 / 50, dp := fun _ => 0, da := fun _ => 0 }
    | ⟨2, _⟩ => { g := 9 / 50 + 21 / 100, dp := fun _ => 1, da := fun _ => 0 }
    | ⟨3, _⟩ => { g := 9 / 50, dp := fun _ => 0, da := fun _ => 0 }

theorem w51Pure_hasBlindSpot : HasBlindSpot w51Pure := by
  refine ⟨?_, ?_, ?_⟩
  · simp [w51Pure]; norm_num
  · intro i; simp [w51Pure]
  · intro j; simp [w51Pure]

/-- Under the optimal contract `F*` (`F_flow = 21/100`, `F_mark = 0`),
    every pure strategy earns `≤ 9/50` and the blind-spot pair attains exact `9/50`. -/
theorem w51_blindSpot_saddle_exact :
    let F_flow : Fin 1 → ℝ := fun _ => 21 / 100
    let F_mark : Fin 1 → ℝ := fun _ => 0
    (∀ k : Fin 4, contractEval F_flow F_mark (w51Pure k) ≤ 9 / 50) ∧
    contractEval F_flow F_mark (pushforward w51Pure lambdaA) = 9 / 50 ∧
    contractEval F_flow F_mark (pushforward w51Pure lambdaB) = 9 / 50 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [contractEval, w51Pure]
  · simp [contractEval, pushforward, w51Pure, Fin.sum_univ_four, lambdaA]
  · simp [contractEval, pushforward, w51Pure, Fin.sum_univ_four, lambdaB]
    norm_num

/-! ## Section 2: V21-05a (P1) — Gate 1 Coercive `L²` Energy Ball (Variants 1 & 2) -/

/-- Exact Gate 1 gross deviation gain `g_H(x) = G + h*(V_0 - y_H²)/H - E/(2*T*H) + B_H/H`. -/
noncomputable def gGross (G h V0 yH_sq E B_H T H : ℝ) : ℝ :=
  G + h * (V0 - yH_sq) / H - E / (2 * T * H) + B_H / H

/-- Charged net deviation payoff `g̃_H(x) = g_H(x) - B_H^+/H`. -/
noncomputable def gCharged (G h V0 yH_sq E B_H B_H_plus T H : ℝ) : ℝ :=
  gGross G h V0 yH_sq E B_H T H - B_H_plus / H

/-- **Variant 1 (`B_H^+`-charged net payoff):**
    If `g̃_H ≥ -C - z` and `B_H ≤ B_H^+`, then `E ≤ 2*T*H*(G + C + z) + 2*T*h*V_0`. -/
theorem gate1_variant1_energy_ball
    (T H h G C z V0 yH_sq E B_H B_H_plus : ℝ)
    (hT : 0 < T) (hH : 0 < H) (hh : 0 ≤ h) (hyH : 0 ≤ yH_sq)
    (hB : B_H ≤ B_H_plus)
    (hpay : gCharged G h V0 yH_sq E B_H B_H_plus T H ≥ -C - z) :
    E ≤ 2 * T * H * (G + C + z) + 2 * T * h * V0 := by
  have h2TH : 0 < 2 * T * H := by positivity
  have hdrop_y : 0 ≤ h * yH_sq := mul_nonneg hh hyH
  have hdrop_B : B_H - B_H_plus ≤ 0 := by linarith
  have hmul : 2 * T * H * (-C - z) ≤
      2 * T * H * gCharged G h V0 yH_sq E B_H B_H_plus T H := by
    exact mul_le_mul_of_nonneg_left hpay h2TH.le
  have hcalc : 2 * T * H * gCharged G h V0 yH_sq E B_H B_H_plus T H =
      2 * T * H * G + 2 * T * h * (V0 - yH_sq) - E + 2 * T * (B_H - B_H_plus) := by
    unfold gCharged gGross
    field_simp [hH.ne', h2TH.ne']
    ring
  rw [hcalc] at hmul
  have hTB : 2 * T * (B_H - B_H_plus) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hdrop_B
  have hTy : 0 ≤ 2 * T * (h * yH_sq) :=
    mul_nonneg (by positivity) hdrop_y
  linarith

/-- **Variant 2 (uncharged gross payoff):**
    If `g_H ≥ -C - z` and `B_H ≤ H * C_flow`, then
    `E ≤ 2*T*H*(G + C_flow + C + z) + 2*T*h*V_0`. -/
theorem gate1_variant2_energy_ball
    (T H h G C_flow C z V0 yH_sq E B_H : ℝ)
    (hT : 0 < T) (hH : 0 < H) (hh : 0 ≤ h) (hyH : 0 ≤ yH_sq)
    (hB : B_H ≤ H * C_flow)
    (hpay : gGross G h V0 yH_sq E B_H T H ≥ -C - z) :
    E ≤ 2 * T * H * (G + C_flow + C + z) + 2 * T * h * V0 := by
  have h2TH : 0 < 2 * T * H := by positivity
  have hdrop_y : 0 ≤ h * yH_sq := mul_nonneg hh hyH
  have hmul : 2 * T * H * (-C - z) ≤
      2 * T * H * gGross G h V0 yH_sq E B_H T H := by
    exact mul_le_mul_of_nonneg_left hpay h2TH.le
  have hcalc : 2 * T * H * gGross G h V0 yH_sq E B_H T H =
      2 * T * H * G + 2 * T * h * (V0 - yH_sq) - E + 2 * T * B_H := by
    unfold gGross
    field_simp [hH.ne', h2TH.ne']
  rw [hcalc] at hmul
  have hTB : 2 * T * B_H ≤ 2 * T * (H * C_flow) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have hTy : 0 ≤ 2 * T * (h * yH_sq) :=
    mul_nonneg (by positivity) hdrop_y
  linarith

/-- Capacity-independent identity `2 * T * h = b_w² / (2 * a)` when `h = b_w² / (4 * a * T)`. -/
theorem gate1_two_T_h_eq (a T b_w : ℝ) (ha : a ≠ 0) (hT : T ≠ 0) :
    2 * T * (b_w ^ 2 / (4 * a * T)) = b_w ^ 2 / (2 * a) := by
  field_simp [ha, hT]
  ring

/-- Zero-loss candidate inclusion: every strategy with `g_H ≥ 0` satisfies `g_H ≥ -C - z`
    (for `C, z ≥ 0`), hence lies inside the Variant 2 energy ball. -/
theorem gate1_zero_loss_inclusion
    (T H h G C_flow C z V0 yH_sq E B_H : ℝ)
    (hT : 0 < T) (hH : 0 < H) (hh : 0 ≤ h) (hyH : 0 ≤ yH_sq)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hB : B_H ≤ H * C_flow)
    (hg : gGross G h V0 yH_sq E B_H T H ≥ 0) :
    E ≤ 2 * T * H * (G + C_flow + C + z) + 2 * T * h * V0 := by
  exact gate1_variant2_energy_ball T H h G C_flow C z V0 yH_sq E B_H hT hH hh hyH hB (by linarith)

/-- Young-convolution upgrade from residual energy `E = 𝔼∫u²` to genuine control energy
    `E_x = 𝔼∫x²`, preserving linearity in horizon `H`. -/
theorem young_control_ball_linear_in_H
    (b_w l_w d_w V0 Sigma sigma_z H E E_y E_x : ℝ)
    (hd : d_w ≠ 0)
    (hy : E_y ≤ 3 * V0 / (2 * d_w) + 3 * l_w ^ 2 / d_w ^ 2 * E +
      3 * (Sigma + sigma_z ^ 2 * l_w ^ 2) / (2 * d_w) * H)
    (hx : E_x ≤ 2 * E + 2 * b_w ^ 2 * E_y) :
    E_x ≤ (2 + 6 * b_w ^ 2 * l_w ^ 2 / d_w ^ 2) * E +
      3 * b_w ^ 2 * V0 / d_w +
      3 * b_w ^ 2 * (Sigma + sigma_z ^ 2 * l_w ^ 2) / d_w * H := by
  have hb2 : 0 ≤ 2 * b_w ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hy hb2
  have hstep : E_x ≤ 2 * E + 2 * b_w ^ 2 *
      (3 * V0 / (2 * d_w) + 3 * l_w ^ 2 / d_w ^ 2 * E +
        3 * (Sigma + sigma_z ^ 2 * l_w ^ 2) / (2 * d_w) * H) := le_trans hx (by linarith)
  have heq : 2 * E + 2 * b_w ^ 2 *
      (3 * V0 / (2 * d_w) + 3 * l_w ^ 2 / d_w ^ 2 * E +
        3 * (Sigma + sigma_z ^ 2 * l_w ^ 2) / (2 * d_w) * H) =
      (2 + 6 * b_w ^ 2 * l_w ^ 2 / d_w ^ 2) * E +
      3 * b_w ^ 2 * V0 / d_w +
      3 * b_w ^ 2 * (Sigma + sigma_z ^ 2 * l_w ^ 2) / d_w * H := by
    field_simp [hd]
    ring
  linarith

/-- Witness 5 ordering witness: for strictly positive flow gap `C_flow > 0`,
    Variant 1's energy ball is strictly tighter than Variant 2's energy ball. -/
theorem w5_variant1_strictly_tighter_than_variant2
    (T H h G C_flow C z V0 : ℝ)
    (hT : 0 < T) (hH : 0 < H) (hCf : 0 < C_flow) :
    2 * T * H * (G + C + z) + 2 * T * h * V0 <
    2 * T * H * (G + C_flow + C + z) + 2 * T * h * V0 := by
  have hpos : 0 < 2 * T * H * C_flow := by positivity
  linarith

/-! ## Section 3: V21-05b (P1) — Regime C Chained Geometric Series Bound -/

/-- Exact closed form for the shifted geometric sum `∑_{j=0}^{K-1} r^(j+1)`. -/
theorem geom_shift_sum_eq (r : ℝ) (hr : r ≠ 1) (K : ℕ) :
    (∑ j ∈ Finset.range K, r ^ (j + 1)) = r * (1 - r ^ K) / (1 - r) := by
  induction K with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    field_simp [hne]
    ring

/-- For `0 ≤ r < 1` and any `K : ℕ`, `∑_{j=0}^{K-1} r^(j+1) ≤ r / (1 - r)`. -/
theorem geom_shift_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ j ∈ Finset.range K, r ^ (j + 1)) ≤ r / (1 - r) := by
  rw [geom_shift_sum_eq r (ne_of_lt hr1) K]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
  apply (div_le_div_iff_of_pos_right hden).mpr
  nlinarith

/-- For `0 < r < 1` and any `K : ℕ`, the finite geometric sum is strictly below `r / (1 - r)`. -/
theorem geom_shift_sum_lt (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    (∑ j ∈ Finset.range K, r ^ (j + 1)) < r / (1 - r) := by
  rw [geom_shift_sum_eq r (ne_of_lt hr1) K]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hrK : 0 < r ^ K := pow_pos hr0 K
  apply (div_lt_div_iff_of_pos_right hden).mpr
  nlinarith

/-- Per-mark chained filter-mismatch bound:
    `E_per * r⁻¹ * ∑_{j=0}^{k-1} r^(j+1) ≤ E_per / (1 - r)`. -/
theorem chained_filter_mismatch_per_mark
    (r E_per : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hE : 0 ≤ E_per) (k : ℕ) :
    E_per * r⁻¹ * (∑ j ∈ Finset.range k, r ^ (j + 1)) ≤ E_per / (1 - r) := by
  have hsum := geom_shift_sum_le r hr0.le hr1 k
  have hfac : 0 ≤ E_per * r⁻¹ := by positivity
  calc
    E_per * r⁻¹ * (∑ j ∈ Finset.range k, r ^ (j + 1))
        ≤ E_per * r⁻¹ * (r / (1 - r)) := mul_le_mul_of_nonneg_left hsum hfac
    _ = E_per / (1 - r) := by
      have hne : r ≠ 0 := hr0.ne'
      have hden : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
      field_simp [hne, hden]

/-- Cumulative chained filter-mismatch bound across `K` periodic marks:
    `∑_{k=0}^{K-1} E_per * r⁻¹ * S_{k+1} ≤ K * E_per / (1 - r)`. -/
theorem chained_filter_mismatch_total
    (r E_per : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hE : 0 ≤ E_per) (K : ℕ) :
    (∑ k ∈ Finset.range K, E_per * r⁻¹ * (∑ j ∈ Finset.range (k + 1), r ^ (j + 1)))
      ≤ (K : ℝ) * E_per / (1 - r) := by
  calc
    (∑ k ∈ Finset.range K, E_per * r⁻¹ * (∑ j ∈ Finset.range (k + 1), r ^ (j + 1)))
        ≤ ∑ _k ∈ Finset.range K, (E_per / (1 - r)) :=
          Finset.sum_le_sum (fun k _ => chained_filter_mismatch_per_mark r E_per hr0 hr1 hE (k + 1))
    _ = (K : ℝ) * (E_per / (1 - r)) := by simp
    _ = (K : ℝ) * E_per / (1 - r) := by ring

/-- Witness 5 exponential geometric ratio `r = exp(-2 * a * Δ_a)`. -/
noncomputable def w5Ratio (a delta_a : ℝ) : ℝ :=
  Real.exp (-2 * a * delta_a)

theorem w5Ratio_pos (a delta_a : ℝ) : 0 < w5Ratio a delta_a :=
  Real.exp_pos _

theorem w5Ratio_lt_one (a delta_a : ℝ) (ha : 0 < a) (hda : 0 < delta_a) :
    w5Ratio a delta_a < 1 := by
  unfold w5Ratio
  exact Real.exp_lt_one_iff.mpr (by nlinarith)

/-- Witness 5 specialization of the Regime C geometric series bound for any `a > 0, Δ_a > 0, K : ℕ`. -/
theorem witness5_geom_series_lt (a delta_a : ℝ) (ha : 0 < a) (hda : 0 < delta_a) (K : ℕ) :
    (∑ j ∈ Finset.range K, (w5Ratio a delta_a) ^ (j + 1)) <
      w5Ratio a delta_a / (1 - w5Ratio a delta_a) :=
  geom_shift_sum_lt (w5Ratio a delta_a) (w5Ratio_pos a delta_a) (w5Ratio_lt_one a delta_a ha hda) K

/-- Numerical Witness 5 specialization at `a = 3/10`, `Δ_a = 10` (so `2 * a * Δ_a = 6`, `r = exp(-6)`). -/
theorem witness5_a03_da10_bound (K : ℕ) :
    (∑ j ∈ Finset.range K, (Real.exp (-6)) ^ (j + 1)) <
      Real.exp (-6) / (1 - Real.exp (-6)) := by
  have h : w5Ratio (3 / 10 : ℝ) (10 : ℝ) = Real.exp (-6) := by
    unfold w5Ratio
    norm_num
  have hbound := witness5_geom_series_lt (3 / 10 : ℝ) (10 : ℝ) (by norm_num) (by norm_num) K
  rw [h] at hbound
  exact hbound

end Wave53.CoerciveEnergyBall
