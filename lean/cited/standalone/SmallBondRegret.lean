import Mathlib

set_option autoImplicit false

/-!
# Small-Bond Regret Bound (Astra v13 Boxed Inequality)

Formalization of Deliverable (1) of Wave 30 Lean 4:
the Astra v13 flagship small-bond regret inequality
$$
  [D_c - q M_c]_+ \;\le\; \varepsilon_c \;\le\;
  \min\!\left\{D_c,\; D_c - q M_c + \frac{q^2 T_{\max}}{8 \sigma_z^2}\right\},
$$
together with:
1. The exact Pinsker quadratic maximization algebra (completing the square,
   upper bound, unique maximizer $d^* = q T_{\max}/(4\sigma_z^2)$ and
   $L^* = q^2 T_{\max}/(8\sigma_z^2)$, and the G02/Pinsker bridge).
2. The full boxed inequality as a `RegretModel` theorem, its derivation from
   a deviation family obeying G02 entropy localization and Pinsker's inequality,
   and the uniform outer-infimum band $0 \le \varepsilon^*(v;r,K) - B(v,q) \le q^2 T_{\max}/(8\sigma_z^2)$.
3. Algebraic consequences: gap width bounds, $O(q^2)$ scaling, boundary cases
   ($q = 0$, $M_c = 0$), critical threshold $q_{\mathrm{crit}} = 8\sigma_z^2 M_c / T_{\max}$,
   active Pinsker regime vs. saturation at $D_c$, and small-$q$ relative tightness.
4. Concrete numerical and semantic witnesses (active interior, exact tightness,
   $q = 0$ boundary, $M_c = 0$ boundary, large-$q$ saturation, positive-part clamping,
   and a failure witness when the G02 entropy localization bound is dropped).

Sources:
- `wave29-v13-build/ASTRA_V13_REFEREE_REPORT.md`, §3 ("The flagship theorem to pursue").
- `wave29-frontier-smallq/G01_PROOF.md`, §§1, 5.
- `wave29-frontier-smallq/G02_PROOF.md`, §§1, 3.
-/

namespace SmallBondRegret

noncomputable section

/-! ## Core Definitions -/

/-- Positive part `[x]_+ = max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Quadratic Pinsker remainder `q^2 * T_max / (8 * σ_z^2)`. -/
def quadRemainder (q T_max σ_z : ℝ) : ℝ := q ^ 2 * T_max / (8 * σ_z ^ 2)

/-- Quadratic coefficient `c = 2 * σ_z^2 / T_max` in the Pinsker objective `q * d - c * d^2`. -/
def quadCoeff (T_max σ_z : ℝ) : ℝ := 2 * σ_z ^ 2 / T_max

/-- Unique TV-distance maximizer `d* = q * T_max / (4 * σ_z^2)`. -/
def tvMaximizer (q T_max σ_z : ℝ) : ℝ := q * T_max / (4 * σ_z ^ 2)

/-- Unique shortfall maximizer `L* = q^2 * T_max / (8 * σ_z^2)`. -/
def lossMaximizer (q T_max σ_z : ℝ) : ℝ := q ^ 2 * T_max / (8 * σ_z ^ 2)

/-- Critical bond `q_crit = 8 * σ_z^2 * M_c / T_max` where the Pinsker bound crosses `D_c`. -/
def criticalBond (M_c T_max σ_z : ℝ) : ℝ := 8 * σ_z ^ 2 * M_c / T_max

/-- Lower bound `[D_c - q * M_c]_+` of the Astra v13 boxed inequality. -/
def lowerBound (D_c q M_c : ℝ) : ℝ := posPart (D_c - q * M_c)

/-- Upper bound `min(D_c, D_c - q * M_c + q^2 * T_max / (8 * σ_z^2))` of the boxed inequality. -/
def upperBound (D_c q M_c T_max σ_z : ℝ) : ℝ :=
  min D_c (D_c - q * M_c + quadRemainder q T_max σ_z)

/-! ## Basic Properties -/

theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_right x 0

theorem le_posPart (x : ℝ) : x ≤ posPart x :=
  le_max_left x 0

theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_left hx

theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_right hx

theorem posPart_mono {x y : ℝ} (hxy : x ≤ y) : posPart x ≤ posPart y :=
  max_le_max hxy le_rfl

theorem lossMaximizer_eq_quadRemainder (q T_max σ_z : ℝ) :
    lossMaximizer q T_max σ_z = quadRemainder q T_max σ_z := rfl

theorem quadCoeff_pos {T_max σ_z : ℝ} (hT : 0 < T_max) (hσ : 0 < σ_z) :
    0 < quadCoeff T_max σ_z := by
  unfold quadCoeff
  positivity

theorem quadRemainder_nonneg {q T_max σ_z : ℝ} (hT : 0 ≤ T_max) (hσ : 0 < σ_z) :
    0 ≤ quadRemainder q T_max σ_z := by
  unfold quadRemainder
  positivity

theorem quadRemainder_pos {q T_max σ_z : ℝ} (hq : 0 < q) (hT : 0 < T_max) (hσ : 0 < σ_z) :
    0 < quadRemainder q T_max σ_z := by
  unfold quadRemainder
  positivity

@[simp]
theorem quadRemainder_zero_bond (T_max σ_z : ℝ) :
    quadRemainder 0 T_max σ_z = 0 := by
  unfold quadRemainder
  ring

theorem quadRemainder_scaling (α q T_max σ_z : ℝ) :
    quadRemainder (α * q) T_max σ_z = α ^ 2 * quadRemainder q T_max σ_z := by
  unfold quadRemainder
  ring

theorem criticalBond_nonneg {M_c T_max σ_z : ℝ} (hM : 0 ≤ M_c) (hT : 0 < T_max) (hσ : 0 < σ_z) :
    0 ≤ criticalBond M_c T_max σ_z := by
  unfold criticalBond
  positivity

theorem criticalBond_pos {M_c T_max σ_z : ℝ} (hM : 0 < M_c) (hT : 0 < T_max) (hσ : 0 < σ_z) :
    0 < criticalBond M_c T_max σ_z := by
  unfold criticalBond
  positivity

@[simp]
theorem lowerBound_zero_bond {D_c M_c : ℝ} (hD : 0 ≤ D_c) :
    lowerBound D_c 0 M_c = D_c := by
  unfold lowerBound
  simp [posPart_eq_self hD]

@[simp]
theorem upperBound_zero_bond (D_c M_c T_max σ_z : ℝ) :
    upperBound D_c 0 M_c T_max σ_z = D_c := by
  unfold upperBound
  simp

@[simp]
theorem lowerBound_zero_sep {D_c q : ℝ} (hD : 0 ≤ D_c) :
    lowerBound D_c q 0 = D_c := by
  unfold lowerBound
  simp [posPart_eq_self hD]

theorem upperBound_zero_sep {D_c q T_max σ_z : ℝ} (hT : 0 ≤ T_max) (hσ : 0 < σ_z) :
    upperBound D_c q 0 T_max σ_z = D_c := by
  unfold upperBound
  have hrem := quadRemainder_nonneg (q := q) hT hσ
  have : D_c ≤ D_c + quadRemainder q T_max σ_z := le_add_of_nonneg_right hrem
  simpa using min_eq_left this

/-! ## Section 1: Core Pinsker Quadratic Maximization -/

/-- Generic completing-the-square identity for `q * d - c * d^2`. -/
theorem quad_complete_square {q c d : ℝ} (hc : c ≠ 0) :
    q * d - c * d ^ 2 = q ^ 2 / (4 * c) - c * (d - q / (2 * c)) ^ 2 := by
  field_simp [hc]
  ring

/-- Generic quadratic upper bound `q * d - c * d^2 ≤ q^2 / (4 * c)` for `c > 0`. -/
theorem quad_le_max {q c d : ℝ} (hc : 0 < c) :
    q * d - c * d ^ 2 ≤ q ^ 2 / (4 * c) := by
  rw [quad_complete_square hc.ne']
  have hsq : 0 ≤ c * (d - q / (2 * c)) ^ 2 := by positivity
  linarith

/-- Unique maximizer characterization for `q * d - c * d^2` when `c > 0`. -/
theorem quad_eq_max_iff {q c d : ℝ} (hc : 0 < c) :
    q * d - c * d ^ 2 = q ^ 2 / (4 * c) ↔ d = q / (2 * c) := by
  rw [quad_complete_square hc.ne']
  constructor
  · intro h
    have hzero : c * (d - q / (2 * c)) ^ 2 = 0 := by linarith
    have hsq : (d - q / (2 * c)) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hc.ne'
    have hd : d - q / (2 * c) = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro hd
    simp [hd]

/-- Completing-the-square identity for the Pinsker objective `q * d - (2 * σ_z^2 / T_max) * d^2`. -/
theorem pinsker_quad_complete_square {q T_max σ_z d : ℝ} (hT : 0 < T_max) (hσ : 0 < σ_z) :
    q * d - quadCoeff T_max σ_z * d ^ 2 =
      quadRemainder q T_max σ_z - quadCoeff T_max σ_z * (d - tvMaximizer q T_max σ_z) ^ 2 := by
  unfold quadCoeff quadRemainder tvMaximizer
  field_simp [hT.ne', hσ.ne']
  ring

/-- Core Pinsker quadratic upper bound in the TV variable `d`:
`q * d - (2 * σ_z^2 / T_max) * d^2 ≤ q^2 * T_max / (8 * σ_z^2)`. -/
theorem pinsker_quad_le {q T_max σ_z d : ℝ} (hT : 0 < T_max) (hσ : 0 < σ_z) :
    q * d - quadCoeff T_max σ_z * d ^ 2 ≤ quadRemainder q T_max σ_z := by
  rw [pinsker_quad_complete_square hT hσ]
  have hc : 0 < quadCoeff T_max σ_z := quadCoeff_pos hT hσ
  have hsq : 0 ≤ quadCoeff T_max σ_z * (d - tvMaximizer q T_max σ_z) ^ 2 := by positivity
  linarith

/-- Exact value of the Pinsker quadratic objective at `d* = q * T_max / (4 * σ_z^2)`. -/
theorem pinsker_quad_at_maximizer {q T_max σ_z : ℝ} (hT : 0 < T_max) (hσ : 0 < σ_z) :
    q * tvMaximizer q T_max σ_z - quadCoeff T_max σ_z * (tvMaximizer q T_max σ_z) ^ 2 =
      quadRemainder q T_max σ_z := by
  rw [pinsker_quad_complete_square hT hσ]
  simp

/-- Unique maximizer characterization for the Pinsker quadratic objective. -/
theorem pinsker_quad_eq_iff {q T_max σ_z d : ℝ} (hT : 0 < T_max) (hσ : 0 < σ_z) :
    q * d - quadCoeff T_max σ_z * d ^ 2 = quadRemainder q T_max σ_z ↔
      d = tvMaximizer q T_max σ_z := by
  rw [pinsker_quad_complete_square hT hσ]
  have hc : 0 < quadCoeff T_max σ_z := quadCoeff_pos hT hσ
  constructor
  · intro h
    have hzero : quadCoeff T_max σ_z * (d - tvMaximizer q T_max σ_z) ^ 2 = 0 := by linarith
    have hsq : (d - tvMaximizer q T_max σ_z) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hc.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · intro hd
    simp [hd]

/-- Relationship between the loss variable `L` and the TV proxy `d = sqrt(T_max * L / (2 * σ_z^2))`. -/
theorem loss_eq_quadCoeff_mul_sqrt_sq {T_max σ_z L : ℝ}
    (hT : 0 < T_max) (hσ : 0 < σ_z) (hL : 0 ≤ L) :
    quadCoeff T_max σ_z * (Real.sqrt (T_max * L / (2 * σ_z ^ 2))) ^ 2 = L := by
  have harg : 0 ≤ T_max * L / (2 * σ_z ^ 2) := by positivity
  rw [Real.sq_sqrt harg]
  unfold quadCoeff
  field_simp [hT.ne', hσ.ne']

/-- Completing the square directly in the shortfall variable `L ≥ 0`. -/
theorem pinsker_loss_complete_square {q T_max σ_z L : ℝ}
    (hT : 0 < T_max) (hσ : 0 < σ_z) (hL : 0 ≤ L) :
    q * Real.sqrt (T_max * L / (2 * σ_z ^ 2)) - L =
      quadRemainder q T_max σ_z -
        quadCoeff T_max σ_z * (Real.sqrt (T_max * L / (2 * σ_z ^ 2)) - tvMaximizer q T_max σ_z) ^ 2 := by
  have h := pinsker_quad_complete_square (q := q) (T_max := T_max) (σ_z := σ_z)
    (d := Real.sqrt (T_max * L / (2 * σ_z ^ 2))) hT hσ
  rwa [loss_eq_quadCoeff_mul_sqrt_sq hT hσ hL] at h

/-- Direct Pinsker shortfall bound: for all `L ≥ 0`,
`q * sqrt(T_max * L / (2 * σ_z^2)) - L ≤ q^2 * T_max / (8 * σ_z^2)`. -/
theorem pinsker_loss_le {q T_max σ_z L : ℝ}
    (hT : 0 < T_max) (hσ : 0 < σ_z) (hL : 0 ≤ L) :
    q * Real.sqrt (T_max * L / (2 * σ_z ^ 2)) - L ≤ quadRemainder q T_max σ_z := by
  have h := pinsker_quad_le (q := q) (T_max := T_max) (σ_z := σ_z)
    (d := Real.sqrt (T_max * L / (2 * σ_z ^ 2))) hT hσ
  rwa [loss_eq_quadCoeff_mul_sqrt_sq hT hσ hL] at h

/-- Exact attainment of `quadRemainder` at `L* = q^2 * T_max / (8 * σ_z^2)` for `q ≥ 0`. -/
theorem pinsker_loss_at_maximizer {q T_max σ_z : ℝ}
    (hq : 0 ≤ q) (hT : 0 < T_max) (hσ : 0 < σ_z) :
    q * Real.sqrt (T_max * lossMaximizer q T_max σ_z / (2 * σ_z ^ 2)) -
      lossMaximizer q T_max σ_z = quadRemainder q T_max σ_z := by
  have hL : 0 ≤ lossMaximizer q T_max σ_z := by
    unfold lossMaximizer
    positivity
  have hsqrt : Real.sqrt (T_max * lossMaximizer q T_max σ_z / (2 * σ_z ^ 2)) =
      tvMaximizer q T_max σ_z := by
    have hd : 0 ≤ tvMaximizer q T_max σ_z := by
      unfold tvMaximizer
      positivity
    have hsq : T_max * lossMaximizer q T_max σ_z / (2 * σ_z ^ 2) =
        (tvMaximizer q T_max σ_z) ^ 2 := by
      unfold lossMaximizer tvMaximizer
      field_simp [hT.ne', hσ.ne']
      ring
    rw [hsq, Real.sqrt_sq hd]
  rw [pinsker_loss_complete_square hT hσ hL, hsqrt]
  simp

/-- Unique shortfall maximizer characterization for `q ≥ 0`. -/
theorem pinsker_loss_eq_iff {q T_max σ_z L : ℝ}
    (hq : 0 ≤ q) (hT : 0 < T_max) (hσ : 0 < σ_z) (hL : 0 ≤ L) :
    q * Real.sqrt (T_max * L / (2 * σ_z ^ 2)) - L = quadRemainder q T_max σ_z ↔
      L = lossMaximizer q T_max σ_z := by
  rw [pinsker_loss_complete_square hT hσ hL]
  have hc : 0 < quadCoeff T_max σ_z := quadCoeff_pos hT hσ
  constructor
  · intro h
    have hzero : quadCoeff T_max σ_z *
        (Real.sqrt (T_max * L / (2 * σ_z ^ 2)) - tvMaximizer q T_max σ_z) ^ 2 = 0 := by linarith
    have hsq : (Real.sqrt (T_max * L / (2 * σ_z ^ 2)) - tvMaximizer q T_max σ_z) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hc.ne'
    have hsqrt : Real.sqrt (T_max * L / (2 * σ_z ^ 2)) = tvMaximizer q T_max σ_z := by
      linarith [sq_eq_zero_iff.mp hsq]
    have hL_eq := (loss_eq_quadCoeff_mul_sqrt_sq hT hσ hL).symm
    rw [hsqrt] at hL_eq
    rw [hL_eq]
    unfold quadCoeff tvMaximizer lossMaximizer
    field_simp [hT.ne', hσ.ne']
    ring
  · intro hL_eq
    subst hL_eq
    have h := pinsker_loss_at_maximizer hq hT hσ
    rw [pinsker_loss_complete_square hT hσ hL] at h
    exact h

/-- Exact G02 + Pinsker bridge for any individual deviation `(L, kl, tv, netGain)`:
from G02 entropy localization `kl ≤ T_max * L / σ_z^2`, Pinsker `2 * tv^2 ≤ kl`,
and the detector-adjusted gain bound `netGain ≤ D_c - q * M_c + q * tv - L`,
deduce `netGain ≤ D_c - q * M_c + q^2 * T_max / (8 * σ_z^2)`. -/
theorem pinsker_bridge_deviation {D_c q M_c T_max σ_z L kl tv netGain : ℝ}
    (hT : 0 < T_max) (hσ : 0 < σ_z)
    (hG02 : kl ≤ T_max * L / σ_z ^ 2)
    (hPinsker : 2 * tv ^ 2 ≤ kl)
    (hGain : netGain ≤ D_c - q * M_c + q * tv - L) :
    netGain ≤ D_c - q * M_c + quadRemainder q T_max σ_z := by
  have hL_bound : quadCoeff T_max σ_z * tv ^ 2 ≤ L := by
    have h2 : 2 * tv ^ 2 ≤ T_max * L / σ_z ^ 2 := le_trans hPinsker hG02
    have hmul : 2 * tv ^ 2 * σ_z ^ 2 ≤ T_max * L := by
      have hσ2 : 0 < σ_z ^ 2 := sq_pos_of_pos hσ
      exact (le_div_iff₀ hσ2).mp h2
    unfold quadCoeff
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hT).mpr (by linarith)
  have hquad : q * tv - L ≤ q * tv - quadCoeff T_max σ_z * tv ^ 2 := by linarith
  have hmax : q * tv - quadCoeff T_max σ_z * tv ^ 2 ≤ quadRemainder q T_max σ_z :=
    pinsker_quad_le hT hσ
  linarith

/-! ## Section 2: The Astra v13 Boxed Inequality -/

/-- Structural model packaging the hypotheses of the Astra v13 small-bond regret bound. -/
structure RegretModel where
  D_c : ℝ
  q : ℝ
  M_c : ℝ
  T_max : ℝ
  σ_z : ℝ
  ε_c : ℝ
  T_max_pos : 0 < T_max
  σ_z_pos : 0 < σ_z
  q_nonneg : 0 ≤ q
  D_c_nonneg : 0 ≤ D_c
  M_c_nonneg : 0 ≤ M_c
  obedience_lb : 0 ≤ ε_c
  best_response_lb : D_c - q * M_c ≤ ε_c
  zero_detector_ub : ε_c ≤ D_c
  pinsker_ub : ε_c ≤ D_c - q * M_c + quadRemainder q T_max σ_z

/-- The Astra v13 boxed inequality:
`[D_c - q * M_c]_+ ≤ ε_c ≤ min(D_c, D_c - q * M_c + q^2 * T_max / (8 * σ_z^2))`. -/
theorem astra_v13_boxed (m : RegretModel) :
    lowerBound m.D_c m.q m.M_c ≤ m.ε_c ∧
      m.ε_c ≤ upperBound m.D_c m.q m.M_c m.T_max m.σ_z := by
  refine ⟨?_, ?_⟩
  · exact max_le m.best_response_lb m.obedience_lb
  · exact le_min m.zero_detector_ub m.pinsker_ub

/-- Derive `pinsker_ub` and the full boxed inequality from a deviation-family bound:
if `ε_c` is the least upper bound (or any upper bound) of admissible deviation gains
each satisfying G02 entropy localization and Pinsker's inequality, then the Astra v13
boxed inequality holds. -/
theorem astra_v13_boxed_from_deviation_family {D_c q M_c T_max σ_z ε_c : ℝ}
    {ι : Type*} (L kl tv netGain : ι → ℝ)
    (hT : 0 < T_max) (hσ : 0 < σ_z) (hq : 0 ≤ q)
    (hD : 0 ≤ D_c) (hM : 0 ≤ M_c)
    (hobed : 0 ≤ ε_c)
    (hbr : D_c - q * M_c ≤ ε_c)
    (hzero : ε_c ≤ D_c)
    (hG02 : ∀ i, kl i ≤ T_max * L i / σ_z ^ 2)
    (hPinsker : ∀ i, 2 * (tv i) ^ 2 ≤ kl i)
    (hGain : ∀ i, netGain i ≤ D_c - q * M_c + q * tv i - L i)
    (hSup : ∀ U : ℝ, (∀ i, netGain i ≤ U) → ε_c ≤ U) :
    lowerBound D_c q M_c ≤ ε_c ∧ ε_c ≤ upperBound D_c q M_c T_max σ_z := by
  have hpinsker_ub : ε_c ≤ D_c - q * M_c + quadRemainder q T_max σ_z := by
    apply hSup
    intro i
    exact pinsker_bridge_deviation hT hσ (hG02 i) (hPinsker i) (hGain i)
  exact astra_v13_boxed
    { D_c := D_c, q := q, M_c := M_c, T_max := T_max, σ_z := σ_z, ε_c := ε_c
      T_max_pos := hT, σ_z_pos := hσ, q_nonneg := hq, D_c_nonneg := hD, M_c_nonneg := hM
      obedience_lb := hobed, best_response_lb := hbr
      zero_detector_ub := hzero, pinsker_ub := hpinsker_ub }

/-- Outer implication of Astra v13 §3: for any nonempty menu of contracts satisfying
the boxed inequality with uniform parameters `(q, T_max, σ_z)`, the infimum regret `ε*`
and lower envelope `B = inf_c [D_c - q * M_c]_+` satisfy
`0 ≤ ε* - B ≤ q^2 * T_max / (8 * σ_z^2)`. -/
theorem outer_infimum_band {ι : Type*} [Nonempty ι] {q T_max σ_z : ℝ}
    (D M ε : ι → ℝ)
    (hlb : ∀ i, lowerBound (D i) q (M i) ≤ ε i)
    (hub : ∀ i, ε i ≤ upperBound (D i) q (M i) T_max σ_z) :
    0 ≤ sInf (Set.range ε) - sInf (Set.range (fun i => lowerBound (D i) q (M i))) ∧
      sInf (Set.range ε) - sInf (Set.range (fun i => lowerBound (D i) q (M i))) ≤
        quadRemainder q T_max σ_z := by
  have hB_bdd : BddBelow (Set.range (fun i => lowerBound (D i) q (M i))) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact posPart_nonneg _⟩
  have hε_bdd : BddBelow (Set.range ε) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact le_trans (posPart_nonneg _) (hlb i)⟩
  set B := sInf (Set.range (fun i => lowerBound (D i) q (M i)))
  set εStar := sInf (Set.range ε)
  refine ⟨?_, ?_⟩
  · have hle : B ≤ εStar := by
      apply le_csInf (Set.range_nonempty ε)
      rintro _ ⟨i, rfl⟩
      exact le_trans (csInf_le hB_bdd ⟨i, rfl⟩) (hlb i)
    linarith
  · have hle : εStar ≤ B + quadRemainder q T_max σ_z := by
      have : εStar - quadRemainder q T_max σ_z ≤ B := by
        apply le_csInf (Set.range_nonempty (fun i => lowerBound (D i) q (M i)))
        rintro _ ⟨i, rfl⟩
        have h1 : εStar ≤ ε i := csInf_le hε_bdd ⟨i, rfl⟩
        have h2 : ε i ≤ D i - q * M i + quadRemainder q T_max σ_z :=
          le_trans (hub i) (min_le_right _ _)
        have h5 : εStar - quadRemainder q T_max σ_z ≤ D i - q * M i := by linarith
        unfold lowerBound
        exact le_trans h5 (le_posPart _)
      linarith
    linarith

/-! ## Section 3: Algebraic Consequences & Regime Analysis -/

/-- The regret gap width never exceeds `q^2 * T_max / (8 * σ_z^2)`. -/
theorem regret_band_width_le_quad (D_c q M_c T_max σ_z : ℝ) :
    upperBound D_c q M_c T_max σ_z - lowerBound D_c q M_c ≤ quadRemainder q T_max σ_z := by
  have h1 : upperBound D_c q M_c T_max σ_z ≤ D_c - q * M_c + quadRemainder q T_max σ_z :=
    min_le_right _ _
  have h2 : D_c - q * M_c ≤ lowerBound D_c q M_c := le_posPart _
  linarith

/-- The regret gap width never exceeds `D_c`. -/
theorem regret_band_width_le_D (D_c q M_c T_max σ_z : ℝ) :
    upperBound D_c q M_c T_max σ_z - lowerBound D_c q M_c ≤ D_c := by
  have h1 : upperBound D_c q M_c T_max σ_z ≤ D_c := min_le_left _ _
  have h2 : 0 ≤ lowerBound D_c q M_c := posPart_nonneg _
  linarith

/-- Combined regret gap width bound: `≤ min(D_c, q^2 * T_max / (8 * σ_z^2))`. -/
theorem regret_band_width_le_min (D_c q M_c T_max σ_z : ℝ) :
    upperBound D_c q M_c T_max σ_z - lowerBound D_c q M_c ≤
      min D_c (quadRemainder q T_max σ_z) :=
  le_min (regret_band_width_le_D D_c q M_c T_max σ_z)
    (regret_band_width_le_quad D_c q M_c T_max σ_z)

/-- Explicit `O(q^2)` regret-approximation error bound with constant `C = T_max / (8 * σ_z^2)`. -/
theorem regret_O_q_sq (m : RegretModel) :
    m.ε_c - lowerBound m.D_c m.q m.M_c ≤ (m.T_max / (8 * m.σ_z ^ 2)) * m.q ^ 2 := by
  have hbox := astra_v13_boxed m
  have hw := regret_band_width_le_quad m.D_c m.q m.M_c m.T_max m.σ_z
  have heq : quadRemainder m.q m.T_max m.σ_z = (m.T_max / (8 * m.σ_z ^ 2)) * m.q ^ 2 := by
    unfold quadRemainder
    ring
  linarith

/-- Boundary case `q = 0`: the boxed inequality forces `ε_c = D_c`. -/
theorem boundary_zero_bond (m : RegretModel) (hq : m.q = 0) : m.ε_c = m.D_c := by
  have hbox := astra_v13_boxed m
  rw [hq, lowerBound_zero_bond m.D_c_nonneg, upperBound_zero_bond] at hbox
  linarith

/-- Boundary case `M_c = 0`: the boxed inequality forces `ε_c = D_c`. -/
theorem boundary_zero_separation (m : RegretModel) (hM : m.M_c = 0) : m.ε_c = m.D_c := by
  have hbox := astra_v13_boxed m
  rw [hM, lowerBound_zero_sep m.D_c_nonneg, upperBound_zero_sep m.T_max_pos.le m.σ_z_pos] at hbox
  linarith

/-- Exact crossing equation: the Pinsker upper bound equals `D_c` iff `q = 0` or
`q = criticalBond M_c T_max σ_z = 8 * σ_z^2 * M_c / T_max`. -/
theorem critical_threshold_eq {D_c q M_c T_max σ_z : ℝ} (hT : 0 < T_max) (hσ : 0 < σ_z) :
    D_c - q * M_c + quadRemainder q T_max σ_z = D_c ↔
      q = 0 ∨ q = criticalBond M_c T_max σ_z := by
  unfold quadRemainder criticalBond
  constructor
  · intro h
    have hfac : q * (q * T_max - 8 * σ_z ^ 2 * M_c) = 0 := by
      have hsub : q ^ 2 * T_max / (8 * σ_z ^ 2) - q * M_c = 0 := by linarith
      have h8 : 8 * σ_z ^ 2 ≠ 0 := by positivity
      have := congrArg (fun x => x * (8 * σ_z ^ 2)) hsub
      field_simp [h8] at this
      linarith
    rcases mul_eq_zero.mp hfac with hq | hlin
    · exact Or.inl hq
    · right
      field_simp [hT.ne']
      linarith
  · rintro (rfl | rfl)
    · ring
    · field_simp [hT.ne', hσ.ne']
      ring

/-- Active Pinsker regime: for `0 < q < criticalBond M_c T_max σ_z`, the Pinsker bound
is strictly smaller than `D_c`, so `upperBound = D_c - q * M_c + quadRemainder`. -/
theorem active_pinsker_regime {D_c q M_c T_max σ_z : ℝ}
    (hT : 0 < T_max) (hσ : 0 < σ_z)
    (hq_pos : 0 < q) (hq_lt : q < criticalBond M_c T_max σ_z) :
    D_c - q * M_c + quadRemainder q T_max σ_z < D_c ∧
      upperBound D_c q M_c T_max σ_z = D_c - q * M_c + quadRemainder q T_max σ_z := by
  have hlt : D_c - q * M_c + quadRemainder q T_max σ_z < D_c := by
    unfold quadRemainder criticalBond at *
    have h8 : 0 < 8 * σ_z ^ 2 := by positivity
    have hmul : q * T_max < 8 * σ_z ^ 2 * M_c := (lt_div_iff₀ hT).mp hq_lt
    have hrem : q ^ 2 * T_max < 8 * σ_z ^ 2 * (q * M_c) := by nlinarith
    have hdiv : q ^ 2 * T_max / (8 * σ_z ^ 2) < q * M_c := (div_lt_iff₀ h8).mpr (by linarith)
    linarith
  exact ⟨hlt, min_eq_right hlt.le⟩

/-- Saturation regime: for `q ≥ criticalBond M_c T_max σ_z`, the Pinsker bound lies at or
above `D_c`, so `upperBound` saturates at `D_c`. -/
theorem saturated_regime {D_c q M_c T_max σ_z : ℝ}
    (hT : 0 < T_max) (hσ : 0 < σ_z)
    (hq_nonneg : 0 ≤ q) (hq_ge : criticalBond M_c T_max σ_z ≤ q) :
    D_c ≤ D_c - q * M_c + quadRemainder q T_max σ_z ∧
      upperBound D_c q M_c T_max σ_z = D_c := by
  have hle : D_c ≤ D_c - q * M_c + quadRemainder q T_max σ_z := by
    unfold quadRemainder criticalBond at *
    have h8 : 0 < 8 * σ_z ^ 2 := by positivity
    have hmul : 8 * σ_z ^ 2 * M_c ≤ q * T_max := (div_le_iff₀ hT).mp hq_ge
    have hrem : 8 * σ_z ^ 2 * (q * M_c) ≤ q ^ 2 * T_max := by nlinarith
    have hdiv : q * M_c ≤ q ^ 2 * T_max / (8 * σ_z ^ 2) := (le_div_iff₀ h8).mpr (by linarith)
    linarith
  exact ⟨hle, min_eq_left hle⟩

/-- Small-`q` strict improvement: in the active Pinsker regime, every admissible `ε_c`
is strictly below the zero-sanction regret `D_c`. -/
theorem small_q_strict_improvement (m : RegretModel)
    (hq_pos : 0 < m.q) (hq_lt : m.q < criticalBond m.M_c m.T_max m.σ_z) :
    m.ε_c < m.D_c := by
  have hact := (active_pinsker_regime (D_c := m.D_c) m.T_max_pos m.σ_z_pos hq_pos hq_lt).1
  linarith [m.pinsker_ub]

/-- Relative tightness of the quadratic remainder vs. the linear deterrence term `q * M_c`:
their ratio equals `q / criticalBond M_c T_max σ_z`, vanishing linearly as `q → 0+`. -/
theorem small_q_relative_tightness {q M_c T_max σ_z : ℝ}
    (hq : q ≠ 0) (hM : M_c ≠ 0) (hT : T_max ≠ 0) (hσ : σ_z ≠ 0) :
    quadRemainder q T_max σ_z / (q * M_c) = q / criticalBond M_c T_max σ_z := by
  unfold quadRemainder criticalBond
  field_simp [hq, hM, hT, hσ]

/-! ## Section 4: Concrete Numerical & Semantic Witnesses -/

/-- Active interior witness (`T_max = 4, σ_z = 1, D_c = 1, M_c = 1/2, q = 1/2, ε_c = 13/16`). -/
def activeWitness : RegretModel where
  D_c := 1
  q := 1 / 2
  M_c := 1 / 2
  T_max := 4
  σ_z := 1
  ε_c := 13 / 16
  T_max_pos := by norm_num
  σ_z_pos := by norm_num
  q_nonneg := by norm_num
  D_c_nonneg := by norm_num
  M_c_nonneg := by norm_num
  obedience_lb := by norm_num
  best_response_lb := by norm_num
  zero_detector_ub := by norm_num
  pinsker_ub := by
    unfold quadRemainder
    norm_num

theorem activeWitness_strictly_active :
    lowerBound activeWitness.D_c activeWitness.q activeWitness.M_c = 3 / 4 ∧
      upperBound activeWitness.D_c activeWitness.q activeWitness.M_c
        activeWitness.T_max activeWitness.σ_z = 7 / 8 ∧
      activeWitness.ε_c < activeWitness.D_c ∧
      criticalBond activeWitness.M_c activeWitness.T_max activeWitness.σ_z = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold activeWitness lowerBound posPart; norm_num
  · unfold activeWitness upperBound quadRemainder; norm_num
  · unfold activeWitness; norm_num
  · unfold activeWitness criticalBond; norm_num

/-- Exact Pinsker tightness witness: at `T_max = 4, σ_z = 1, q = 1/2`,
`d* = 1/2` and `L* = 1/8` achieve exact equality `q * d* - L* = quadRemainder = 1/8`. -/
theorem exact_tightness_witness :
    tvMaximizer (1 / 2) 4 1 = 1 / 2 ∧
      lossMaximizer (1 / 2) 4 1 = 1 / 8 ∧
      quadRemainder (1 / 2) 4 1 = 1 / 8 ∧
      (1 / 2 : ℝ) * tvMaximizer (1 / 2) 4 1 -
        quadCoeff 4 1 * (tvMaximizer (1 / 2) 4 1) ^ 2 = quadRemainder (1 / 2) 4 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold tvMaximizer; norm_num
  · unfold lossMaximizer; norm_num
  · unfold quadRemainder; norm_num
  · exact pinsker_quad_at_maximizer (by norm_num) (by norm_num)

/-- Boundary `q = 0` witness: collapses cleanly to `ε_c = D_c = 1`. -/
def zeroBondWitness : RegretModel where
  D_c := 1
  q := 0
  M_c := 1 / 2
  T_max := 4
  σ_z := 1
  ε_c := 1
  T_max_pos := by norm_num
  σ_z_pos := by norm_num
  q_nonneg := by norm_num
  D_c_nonneg := by norm_num
  M_c_nonneg := by norm_num
  obedience_lb := by norm_num
  best_response_lb := by norm_num
  zero_detector_ub := by norm_num
  pinsker_ub := by
    unfold quadRemainder
    norm_num

theorem zeroBondWitness_collapse : zeroBondWitness.ε_c = zeroBondWitness.D_c :=
  boundary_zero_bond zeroBondWitness rfl

/-- Boundary `M_c = 0` witness: collapses cleanly to `ε_c = D_c = 1`. -/
def zeroSepWitness : RegretModel where
  D_c := 1
  q := 1 / 2
  M_c := 0
  T_max := 4
  σ_z := 1
  ε_c := 1
  T_max_pos := by norm_num
  σ_z_pos := by norm_num
  q_nonneg := by norm_num
  D_c_nonneg := by norm_num
  M_c_nonneg := by norm_num
  obedience_lb := by norm_num
  best_response_lb := by norm_num
  zero_detector_ub := by norm_num
  pinsker_ub := by
    unfold quadRemainder
    norm_num

theorem zeroSepWitness_collapse : zeroSepWitness.ε_c = zeroSepWitness.D_c :=
  boundary_zero_separation zeroSepWitness rfl

/-- Saturation witness (`T_max = 4, σ_z = 1, D_c = 1, M_c = 1/2, q = 2 > q_crit = 1`):
`upperBound` saturates at `D_c = 1` and `lowerBound` clamps to `0`. -/
theorem saturation_witness :
    criticalBond (1 / 2) 4 1 = 1 ∧
      lowerBound 1 2 (1 / 2) = 0 ∧
      upperBound 1 2 (1 / 2) 4 1 = 1 ∧
      (1 : ℝ) < 1 - 2 * (1 / 2) + quadRemainder 2 4 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold criticalBond; norm_num
  · unfold lowerBound posPart; norm_num
  · unfold upperBound quadRemainder; norm_num
  · unfold quadRemainder; norm_num

/-- Positive-part clamping witness: when `D_c - q * M_c < 0`, `lowerBound = 0`. -/
theorem posPart_clamp_witness :
    (1 / 4 : ℝ) - 1 * (1 / 2) < 0 ∧ lowerBound (1 / 4) 1 (1 / 2) = 0 := by
  refine ⟨by norm_num, ?_⟩
  unfold lowerBound posPart
  norm_num

/-- Negative / failure witness: dropping the G02 entropy localization hypothesis
`kl ≤ T_max * L / σ_z^2` allows a valid TV distance (`0 ≤ tv ≤ 1`, `2 * tv^2 ≤ kl`)
whose detector-adjusted net gain strictly violates the Pinsker upper bound.
Here `D_c = 1, q = 1, M_c = 1, T_max = 4, σ_z = 1, L = 1/8, kl = 2, tv = 1`:
`T_max * L / σ_z^2 = 1/2 < 2 = kl`, while `netGain = 7/8 > 1/2 = D_c - q * M_c + quadRemainder`. -/
theorem failure_without_g02_entropy_bound :
    ∃ (D_c q M_c T_max σ_z L kl tv netGain : ℝ),
      0 < T_max ∧ 0 < σ_z ∧ 0 ≤ q ∧ 0 ≤ L ∧
      0 ≤ tv ∧ tv ≤ 1 ∧ 2 * tv ^ 2 ≤ kl ∧
      netGain ≤ D_c - q * M_c + q * tv - L ∧
      ¬ (kl ≤ T_max * L / σ_z ^ 2) ∧
      D_c - q * M_c + quadRemainder q T_max σ_z < netGain := by
  refine ⟨1, 1, 1, 4, 1, 1 / 8, 2, 1, 7 / 8, ?_⟩
  unfold quadRemainder
  norm_num

end

end SmallBondRegret
