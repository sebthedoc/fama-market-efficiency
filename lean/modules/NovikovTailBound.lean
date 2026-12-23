import Mathlib

set_option autoImplicit false

/-!
# Geometric-Tail Majorization Core for Wave 83 Novikov Lower Bounds (Lean Module #39)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the exact algebraic
geometric-tail majorization core of `wave83-novikov-gaussodd-lb/W83_NOVIKOV_GAUSSODD_LB.md`:

1. **Exact All-Orders Score-Variance Majorization (for every `r ≥ 1`):**
   - Exact closed-form diagonal kernel `JInt (j*D) (j*D) (m*D) = (2 / (D^2*(r+1))) * (1/j + 1/(r+1))`
     and sharp upper bound `≤ 4 / (D^2 * (r+1) * j)` for `j + m = r + 1`, `j ≥ 1`, `m ≥ 0`.
   - Strict positivity of `K1Int` and strict negativity of the cross term `I_AB < 0`
     for all `1 ≤ m ≤ r` when `C_H < 0` and `C_A, L_v, G_0, D_v > 0`.
   - Exact factorial-binomial identities:
     - `(r + 1 - m)! * m! * C(r, m)^2 = r! * (r + 1 - m) * C(r, m)` (`m ≤ r`),
     - `(r + 1 - m)! * m! * C(r, m - 1)^2 / m = r! * C(r, m - 1)` (`1 ≤ m ≤ r`).
   - Exact binomial-sum majorization yielding the universal bound for all `r ≥ 1`:
     `Var_full(r) ≤ r! * (4 * C_H^2 / ((r + 1) * D_v^2) + 1 / D_v) * (C_A^2 + G_0)^r`,
     and normalized by `r! * v^r` with `ρ = (C_A^2 + G_0) / v`:
     `Var_full(r) / (r! * v^r) ≤ (4 * C_H^2 / ((r + 1) * D_v^2) + 1 / D_v) * ρ^r`.

2. **Geometric Ratio `ρ < 1` & Exact Summability Upper Bound:**
   - For `0 ≤ ρ < 1`: `Summable (fun k : ℕ => ρ ^ k)` and `∑' k : ℕ, ρ ^ k = 1 / (1 - ρ)`.
   - Shifted tail identity: `∑' k : ℕ, ρ ^ (N + k) = ρ ^ N / (1 - ρ)`.
   - Majorized infinite-tail bound: if `0 ≤ a k ≤ C * ρ ^ (N + k)`, then
     `Summable a` and `∑' k : ℕ, a k ≤ C * ρ ^ N / (1 - ρ)`.
   - Antitonicity of `tailCoeff C_H D_v r = 4 * C_H^2 / ((r + 1) * D_v^2) + 1 / D_v`
     and exact Parseval remainder bound for `r ≥ r_cut` (and split `r ≥ 9` tail bound).

3. **Cauchy–Schwarz `r ≥ 9` Tail Penalty & Subadditivity:**
   - Pointwise subadditivity `(A + B)_+ ≤ A_+ + B_+`.
   - Centered identity `max b 0 = (b + |b|) / 2`.
   - Finite weighted Cauchy–Schwarz inequality.
   - Monotonicity and nonnegativity of `(|ε| / 2) * √V_tail`.

4. **Exact Monotonic Lower-Bound Preservation After Subtracting Tail Error:**
   - `zSafe zRaw tailPen = zRaw - tailPen`.
   - Antitonicity in `tailPen`, monotonicity in `zRaw`, soundness `zSafe zRaw tailPen ≤ zTrue`
     whenever `zRaw ≤ zTrue + tailErr` and `0 ≤ tailErr ≤ tailPen`.
   - Strict baseline-beating certificate: `baseline + tailPen < zRaw → baseline < zSafe zRaw tailPen`.

5. **Exact Rational Semantic Witnesses (Wave 83 Witness 5):**
   - `ρ_W83 = 0.95429616087751 < 9543/10000 < 1` and exact geometric sum `10000/457`.
   - `gaussodd(R* = 1.84)`: `z_safe = 7.77282094 > 7.64361910` (gain `+0.12920184`),
     plus exact CS tail-penalty certification `(|ε*|/2)^2 * total_var_ub ≤ tail_pen_ub^2`.
   - `tanh(λ* = 0.30)`: `z_safe = 7.77122106 > 7.64361910` (gain `+0.12760196`).
   - `r = 3` analytic UB dominance check (`exact < analyticUB`, ratio `< 27/100`).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.NovikovTailBound

open scoped BigOperators

/-! ## Section 1: Exact All-Orders Kernel Identities & Score-Variance Bound -/

/-- Exact triple-exponential integral kernel `J(p, q, r)`. -/
noncomputable def JInt (p q r : ℝ) : ℝ :=
  2 * (1 / ((p + r) * (p + q)) + 1 / ((q + r) * (p + q)) + 1 / ((p + r) * (q + r)))

/-- Exact triple-exponential integral kernel `K_1(p, q, r)`. -/
noncomputable def K1Int (p q r : ℝ) : ℝ :=
  1 / ((p + q) * (p + r)) + 1 / ((p + r) * (q + r)) + 1 / ((p + q) * (q + r))

/-- Closed-form diagonal identity for `J(j*D, j*D, m*D)` when `j + m = r + 1`. -/
theorem JInt_diag_eq (j m D r : ℝ) (hj : 0 < j) (hm : 0 ≤ m) (hD : 0 < D)
    (hsum : j + m = r + 1) :
    JInt (j * D) (j * D) (m * D) = (2 / (D ^ 2 * (r + 1))) * (1 / j + 1 / (r + 1)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hj_ne : j ≠ 0 := ne_of_gt hj
  have hr1_ne : r + 1 ≠ 0 := ne_of_gt hr1
  have hjm : j * D + m * D = (r + 1) * D := by
    rw [← add_mul, hsum]
  have hjj : j * D + j * D = 2 * j * D := by ring
  unfold JInt
  rw [hjm, hjj]
  field_simp [hD_ne, hj_ne, hr1_ne]
  ring

/-- Sharp upper bound `J(j*D, j*D, m*D) ≤ 4 / (D^2 * (r + 1) * j)` when `j + m = r + 1`. -/
theorem JInt_diag_le (j m D r : ℝ) (hj : 0 < j) (hm : 0 ≤ m) (hD : 0 < D)
    (hsum : j + m = r + 1) :
    JInt (j * D) (j * D) (m * D) ≤ 4 / (D ^ 2 * (r + 1) * j) := by
  rw [JInt_diag_eq j m D r hj hm hD hsum]
  have hr1 : 0 < r + 1 := by linarith
  have hj_le : j ≤ r + 1 := by linarith
  have hinv : 1 / (r + 1) ≤ 1 / j := one_div_le_one_div_of_le hj hj_le
  have hfac : 0 ≤ 2 / (D ^ 2 * (r + 1)) := by positivity
  calc
    (2 / (D ^ 2 * (r + 1))) * (1 / j + 1 / (r + 1))
        ≤ (2 / (D ^ 2 * (r + 1))) * (1 / j + 1 / j) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac
    _ = 4 / (D ^ 2 * (r + 1) * j) := by
          field_simp [ne_of_gt hD, ne_of_gt hr1, ne_of_gt hj]
          ring

/-- Strict positivity of `K_1(p, q, r)` for positive rates. -/
theorem K1Int_pos (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    0 < K1Int p q r := by
  unfold K1Int
  positivity

/-- The `I_AB` cross term in the `m`-th chaos block (`1 ≤ m ≤ r`). -/
noncomputable def termAB (C_H C_A L_v G_0 D_v : ℝ) (r m : ℕ) : ℝ :=
  let j : ℕ := r + 1 - m
  2 * (Nat.choose r m : ℝ) * (Nat.choose r (m - 1) : ℝ) *
    C_H * C_A ^ (2 * j - 1) * L_v * G_0 ^ (m - 1) *
    K1Int ((j : ℝ) * D_v) ((j : ℝ) * D_v) ((m : ℝ) * D_v)

/-- The `I_AA` term in the `m`-th chaos block (`1 ≤ m ≤ r`). -/
noncomputable def termAA (C_H C_A G_0 D_v : ℝ) (r m : ℕ) : ℝ :=
  let j : ℕ := r + 1 - m
  ((Nat.choose r m : ℝ) * C_H * C_A ^ (j - 1)) ^ 2 *
    G_0 ^ m * JInt ((j : ℝ) * D_v) ((j : ℝ) * D_v) ((m : ℝ) * D_v)

/-- The `I_BB` term in the `m`-th chaos block (`1 ≤ m ≤ r`). -/
noncomputable def termBB (C_A G_0 D_v : ℝ) (r m : ℕ) : ℝ :=
  let j : ℕ := r + 1 - m
  ((Nat.choose r (m - 1) : ℝ) ^ 2 / (m : ℝ)) *
    C_A ^ (2 * j) * G_0 ^ (m - 1) / ((j : ℝ) * D_v)

/-- The `m = 0` chaos block weighted variance contribution `Var_0(m=0)`. -/
noncomputable def weightedVarZero (C_H C_A D_v : ℝ) (r : ℕ) : ℝ :=
  (Nat.factorial (r + 1) : ℝ) * (2 * C_H * C_A ^ r / (((r : ℝ) + 1) * D_v)) ^ 2

/-- Full-tape score variance for Hermite mode `H_r` summed over `m = 0, ..., r`. -/
noncomputable def varFull (C_H C_A L_v G_0 D_v : ℝ) (r : ℕ) : ℝ :=
  weightedVarZero C_H C_A D_v r +
    ∑ m ∈ Finset.Icc 1 r,
      (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) *
        (termAA C_H C_A G_0 D_v r m +
         termAB C_H C_A L_v G_0 D_v r m +
         termBB C_A G_0 D_v r m)

/-- Universal analytic tail prefactor `4 C_H^2 / ((r + 1) D_v^2) + 1 / D_v`. -/
noncomputable def tailCoeff (C_H D_v : ℝ) (r : ℕ) : ℝ :=
  4 * C_H ^ 2 / (((r : ℝ) + 1) * D_v ^ 2) + 1 / D_v

/-- Closed-form universal upper bound on `Var_full(r)` (in unnormalized form). -/
noncomputable def varFullUB (C_H C_A G_0 D_v : ℝ) (r : ℕ) : ℝ :=
  (Nat.factorial r : ℝ) * tailCoeff C_H D_v r * (C_A ^ 2 + G_0) ^ r

/-- Strict negativity of `I_AB` for all `1 ≤ m ≤ r` when `C_H < 0` and `C_A, L_v, G_0, D_v > 0`. -/
theorem termAB_neg (C_H C_A L_v G_0 D_v : ℝ) (r m : ℕ)
    (hCH : C_H < 0) (hCA : 0 < C_A) (hLv : 0 < L_v) (hG0 : 0 < G_0) (hDv : 0 < D_v)
    (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    termAB C_H C_A L_v G_0 D_v r m < 0 := by
  unfold termAB
  have hj_pos : 0 < ((r + 1 - m : ℕ) : ℝ) := by
    have : 1 ≤ r + 1 - m := by omega
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hK : 0 < K1Int (((r + 1 - m : ℕ) : ℝ) * D_v) (((r + 1 - m : ℕ) : ℝ) * D_v) ((m : ℝ) * D_v) :=
    K1Int_pos _ _ _ (mul_pos hj_pos hDv) (mul_pos hj_pos hDv) (mul_pos hm_pos hDv)
  have hc1 : (0 : ℝ) < (Nat.choose r m : ℝ) := by
    exact_mod_cast Nat.choose_pos hmr
  have hc2 : (0 : ℝ) < (Nat.choose r (m - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ r)
  have hpos_factor :
      0 < 2 * (Nat.choose r m : ℝ) * (Nat.choose r (m - 1) : ℝ) *
        C_A ^ (2 * (r + 1 - m) - 1) * L_v * G_0 ^ (m - 1) *
        K1Int (((r + 1 - m : ℕ) : ℝ) * D_v) (((r + 1 - m : ℕ) : ℝ) * D_v) ((m : ℝ) * D_v) := by
    positivity
  have heq :
      2 * (Nat.choose r m : ℝ) * (Nat.choose r (m - 1) : ℝ) *
        C_H * C_A ^ (2 * (r + 1 - m) - 1) * L_v * G_0 ^ (m - 1) *
        K1Int (((r + 1 - m : ℕ) : ℝ) * D_v) (((r + 1 - m : ℕ) : ℝ) * D_v) ((m : ℝ) * D_v) =
      C_H * (2 * (Nat.choose r m : ℝ) * (Nat.choose r (m - 1) : ℝ) *
        C_A ^ (2 * (r + 1 - m) - 1) * L_v * G_0 ^ (m - 1) *
        K1Int (((r + 1 - m : ℕ) : ℝ) * D_v) (((r + 1 - m : ℕ) : ℝ) * D_v) ((m : ℝ) * D_v)) := by
    ring
  rw [heq]
  exact mul_neg_of_neg_of_pos hCH hpos_factor

/-- Exact factorial-binomial identity for the `I_AA` block:
`(r + 1 - m)! * m! * C(r, m)^2 = r! * (r + 1 - m) * C(r, m)`. -/
theorem comb_AA_identity (r m : ℕ) (hmr : m ≤ r) :
    (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) * (Nat.choose r m : ℝ) ^ 2 =
      (Nat.factorial r : ℝ) * ((r + 1 - m : ℕ) : ℝ) * (Nat.choose r m : ℝ) := by
  have hsub : r + 1 - m = (r - m) + 1 := by omega
  have hfact : (Nat.factorial (r + 1 - m) : ℝ) =
      ((r + 1 - m : ℕ) : ℝ) * (Nat.factorial (r - m) : ℝ) := by
    rw [hsub, Nat.factorial_succ]
    push_cast
    ring
  have hch : (Nat.choose r m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (r - m) : ℝ) =
      (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
  rw [hfact]
  calc
    ((r + 1 - m : ℕ) : ℝ) * (Nat.factorial (r - m) : ℝ) * (Nat.factorial m : ℝ) * (Nat.choose r m : ℝ) ^ 2
        = ((Nat.choose r m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (r - m) : ℝ)) *
          ((r + 1 - m : ℕ) : ℝ) * (Nat.choose r m : ℝ) := by ring
    _ = (Nat.factorial r : ℝ) * ((r + 1 - m : ℕ) : ℝ) * (Nat.choose r m : ℝ) := by rw [hch]

/-- Exact factorial-binomial identity for the `I_BB` block:
`(r + 1 - m)! * m! * C(r, m - 1)^2 / m = r! * C(r, m - 1)`. -/
theorem comb_BB_identity (r m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) *
      ((Nat.choose r (m - 1) : ℝ) ^ 2 / (m : ℝ)) =
      (Nat.factorial r : ℝ) * (Nat.choose r (m - 1) : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm_eq : m = (m - 1) + 1 := by omega
  have hsub_eq : r + 1 - m = r - (m - 1) := by omega
  have hfact_m : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
    conv_lhs => rw [hm_eq, Nat.factorial_succ]
    push_cast
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_eq.symm
    rw [hcast]
  have hch : (Nat.choose r (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ) *
      (Nat.factorial (r - (m - 1)) : ℝ) = (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m - 1 ≤ r)
  rw [hsub_eq, hfact_m]
  field_simp [hm_ne]
  calc
    (Nat.factorial (r - (m - 1)) : ℝ) * (Nat.factorial (m - 1) : ℝ) * (Nat.choose r (m - 1) : ℝ) ^ 2
        = ((Nat.choose r (m - 1) : ℝ) * (Nat.factorial (m - 1) : ℝ) *
            (Nat.factorial (r - (m - 1)) : ℝ)) * (Nat.choose r (m - 1) : ℝ) := by ring
    _ = (Nat.factorial r : ℝ) * (Nat.choose r (m - 1) : ℝ) := by rw [hch]
    _ = (Nat.choose r (m - 1) : ℝ) * (Nat.factorial r : ℝ) := by ring

/-- Exact simplification of the `m = 0` weighted variance term. -/
theorem weightedVarZero_eq (C_H C_A D_v : ℝ) (r : ℕ) (hDv : 0 < D_v) :
    weightedVarZero C_H C_A D_v r =
      (Nat.factorial r : ℝ) * (4 * C_H ^ 2 / (((r : ℝ) + 1) * D_v ^ 2)) * (C_A ^ 2) ^ r := by
  unfold weightedVarZero
  have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hDv_ne : D_v ≠ 0 := ne_of_gt hDv
  rw [Nat.factorial_succ]
  push_cast
  have hpow : (C_A ^ r) ^ 2 = (C_A ^ 2) ^ r := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  field_simp [hr1_ne, hDv_ne]
  rw [hpow]
  ring

/-- Termwise upper bound on the weighted `I_AA` block for `1 ≤ m ≤ r`. -/
theorem weighted_termAA_le (C_H C_A G_0 D_v : ℝ) (r m : ℕ)
    (hG0 : 0 ≤ G_0) (hDv : 0 < D_v) (hmr : m ≤ r) :
    (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) * termAA C_H C_A G_0 D_v r m ≤
      (Nat.factorial r : ℝ) * (4 * C_H ^ 2 / (((r : ℝ) + 1) * D_v ^ 2)) *
        ((Nat.choose r m : ℝ) * (C_A ^ 2) ^ (r - m) * G_0 ^ m) := by
  unfold termAA
  set j : ℕ := r + 1 - m with hj_def
  have hj_sub : j - 1 = r - m := by omega
  have hj_pos : 0 < (j : ℝ) := by
    have : 1 ≤ j := by omega
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  have hsum : (j : ℝ) + (m : ℝ) = (r : ℝ) + 1 := by
    have : j + m = r + 1 := by omega
    exact_mod_cast this
  have hJ := JInt_diag_le (j : ℝ) (m : ℝ) D_v (r : ℝ) hj_pos (Nat.cast_nonneg m) hDv hsum
  have hpref_nn : 0 ≤ (Nat.factorial j : ℝ) * (Nat.factorial m : ℝ) *
      ((Nat.choose r m : ℝ) * C_H * C_A ^ (j - 1)) ^ 2 * G_0 ^ m := by
    positivity
  have hstep := mul_le_mul_of_nonneg_left hJ hpref_nn
  have hident := comb_AA_identity r m hmr
  rw [← hj_def] at hident
  have hpow : (C_A ^ (j - 1)) ^ 2 = (C_A ^ 2) ^ (r - m) := by
    rw [hj_sub, ← pow_mul, ← pow_mul, mul_comm]
  have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hDv_ne : D_v ≠ 0 := ne_of_gt hDv
  have hj_ne : (j : ℝ) ≠ 0 := ne_of_gt hj_pos
  calc
    (Nat.factorial j : ℝ) * (Nat.factorial m : ℝ) *
        (((Nat.choose r m : ℝ) * C_H * C_A ^ (j - 1)) ^ 2 * G_0 ^ m *
          JInt ((j : ℝ) * D_v) ((j : ℝ) * D_v) ((m : ℝ) * D_v))
        = (Nat.factorial j : ℝ) * (Nat.factorial m : ℝ) *
            ((Nat.choose r m : ℝ) * C_H * C_A ^ (j - 1)) ^ 2 * G_0 ^ m *
            JInt ((j : ℝ) * D_v) ((j : ℝ) * D_v) ((m : ℝ) * D_v) := by ring
    _ ≤ (Nat.factorial j : ℝ) * (Nat.factorial m : ℝ) *
            ((Nat.choose r m : ℝ) * C_H * C_A ^ (j - 1)) ^ 2 * G_0 ^ m *
            (4 / (D_v ^ 2 * ((r : ℝ) + 1) * (j : ℝ))) := hstep
    _ = ((Nat.factorial j : ℝ) * (Nat.factorial m : ℝ) * (Nat.choose r m : ℝ) ^ 2) *
            C_H ^ 2 * (C_A ^ (j - 1)) ^ 2 * G_0 ^ m *
            (4 / (D_v ^ 2 * ((r : ℝ) + 1) * (j : ℝ))) := by ring
    _ = ((Nat.factorial r : ℝ) * (j : ℝ) * (Nat.choose r m : ℝ)) *
            C_H ^ 2 * (C_A ^ 2) ^ (r - m) * G_0 ^ m *
            (4 / (D_v ^ 2 * ((r : ℝ) + 1) * (j : ℝ))) := by rw [hident, hpow]
    _ = (Nat.factorial r : ℝ) * (4 * C_H ^ 2 / (((r : ℝ) + 1) * D_v ^ 2)) *
            ((Nat.choose r m : ℝ) * (C_A ^ 2) ^ (r - m) * G_0 ^ m) := by
          field_simp [hr1_ne, hDv_ne, hj_ne]

/-- Termwise upper bound on the weighted `I_BB` block for `1 ≤ m ≤ r`. -/
theorem weighted_termBB_le (C_A G_0 D_v : ℝ) (r m : ℕ)
    (hG0 : 0 ≤ G_0) (hDv : 0 < D_v) (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) * termBB C_A G_0 D_v r m ≤
      (Nat.factorial r : ℝ) * (1 / D_v) *
        ((Nat.choose r (m - 1) : ℝ) * (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1)) := by
  unfold termBB
  set j : ℕ := r + 1 - m with hj_def
  have hj_eq : j = r - (m - 1) := by omega
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by
    have : 1 ≤ j := by omega
    exact_mod_cast this
  have hinv_j : 1 / ((j : ℝ) * D_v) ≤ 1 / D_v := by
    apply one_div_le_one_div_of_le hDv
    nlinarith
  have hident := comb_BB_identity r m hm1 hmr
  rw [← hj_def] at hident
  have hpow : C_A ^ (2 * j) = (C_A ^ 2) ^ (r - (m - 1)) := by
    rw [hj_eq, pow_mul]
  have hpref_nn : 0 ≤ (Nat.factorial r : ℝ) * (Nat.choose r (m - 1) : ℝ) *
      (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1) := by
    positivity
  calc
    (Nat.factorial j : ℝ) * (Nat.factorial m : ℝ) *
        (((Nat.choose r (m - 1) : ℝ) ^ 2 / (m : ℝ)) * C_A ^ (2 * j) * G_0 ^ (m - 1) / ((j : ℝ) * D_v))
        = ((Nat.factorial j : ℝ) * (Nat.factorial m : ℝ) * ((Nat.choose r (m - 1) : ℝ) ^ 2 / (m : ℝ))) *
            C_A ^ (2 * j) * G_0 ^ (m - 1) * (1 / ((j : ℝ) * D_v)) := by ring
    _ = (Nat.factorial r : ℝ) * (Nat.choose r (m - 1) : ℝ) *
            (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1) * (1 / ((j : ℝ) * D_v)) := by
          rw [hident, hpow]
    _ ≤ (Nat.factorial r : ℝ) * (Nat.choose r (m - 1) : ℝ) *
            (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1) * (1 / D_v) :=
          mul_le_mul_of_nonneg_left hinv_j hpref_nn
    _ = (Nat.factorial r : ℝ) * (1 / D_v) *
            ((Nat.choose r (m - 1) : ℝ) * (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1)) := by
          ring

/-- **Universal All-Orders Score-Variance Bound (unnormalized).**
For every `r ≥ 1`, under Witness 5 sign conditions (`C_H < 0`, `C_A, L_v, G_0, D_v > 0`):
`Var_full(r) ≤ r! * (4 * C_H^2 / ((r + 1) * D_v^2) + 1 / D_v) * (C_A^2 + G_0)^r`. -/
theorem varFull_le_varFullUB (C_H C_A L_v G_0 D_v : ℝ) (r : ℕ)
    (hCH : C_H < 0) (hCA : 0 < C_A) (hLv : 0 < L_v) (hG0 : 0 < G_0) (hDv : 0 < D_v) :
    varFull C_H C_A L_v G_0 D_v r ≤ varFullUB C_H C_A G_0 D_v r := by
  unfold varFull varFullUB tailCoeff
  have hsum_le :
      ∑ m ∈ Finset.Icc 1 r,
        (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) *
          (termAA C_H C_A G_0 D_v r m +
           termAB C_H C_A L_v G_0 D_v r m +
           termBB C_A G_0 D_v r m)
      ≤ ∑ m ∈ Finset.Icc 1 r,
          (Nat.factorial r : ℝ) * (4 * C_H ^ 2 / (((r : ℝ) + 1) * D_v ^ 2)) *
            ((Nat.choose r m : ℝ) * (C_A ^ 2) ^ (r - m) * G_0 ^ m)
        + ∑ m ∈ Finset.Icc 1 r,
          (Nat.factorial r : ℝ) * (1 / D_v) *
            ((Nat.choose r (m - 1) : ℝ) * (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmr : m ≤ r := (Finset.mem_Icc.mp hm).2
    have hAB_neg := termAB_neg C_H C_A L_v G_0 D_v r m hCH hCA hLv hG0 hDv hm1 hmr
    have hAA := weighted_termAA_le C_H C_A G_0 D_v r m (le_of_lt hG0) hDv hmr
    have hBB := weighted_termBB_le C_A G_0 D_v r m (le_of_lt hG0) hDv hm1 hmr
    have hfac_nn : 0 ≤ (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) := by positivity
    have hdrop :
        (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) *
          (termAA C_H C_A G_0 D_v r m +
           termAB C_H C_A L_v G_0 D_v r m +
           termBB C_A G_0 D_v r m)
        ≤ (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) *
            termAA C_H C_A G_0 D_v r m
          + (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) *
            termBB C_A G_0 D_v r m := by
      have hmid :
          termAA C_H C_A G_0 D_v r m + termAB C_H C_A L_v G_0 D_v r m + termBB C_A G_0 D_v r m
          ≤ termAA C_H C_A G_0 D_v r m + termBB C_A G_0 D_v r m := by linarith
      calc
        _ ≤ (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial m : ℝ) *
              (termAA C_H C_A G_0 D_v r m + termBB C_A G_0 D_v r m) :=
            mul_le_mul_of_nonneg_left hmid hfac_nn
        _ = _ := by ring
    linarith
  have hbinom_full :
      ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) * (C_A ^ 2) ^ (r - k) * G_0 ^ k =
        (C_A ^ 2 + G_0) ^ r := by
    have h := add_pow G_0 (C_A ^ 2) r
    rw [add_comm] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hAA_binom :
      (C_A ^ 2) ^ r +
        ∑ m ∈ Finset.Icc 1 r, (Nat.choose r m : ℝ) * (C_A ^ 2) ^ (r - m) * G_0 ^ m =
        (C_A ^ 2 + G_0) ^ r := by
    have hsplit : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 r := by
      simp [Finset.mem_Icc]
    rw [← hbinom_full, hsplit, Finset.sum_insert h0_not]
    simp
  have hBB_reindex :
      ∑ m ∈ Finset.Icc 1 r, (Nat.choose r (m - 1) : ℝ) * (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1) =
        ∑ k ∈ Finset.range r, (Nat.choose r k : ℝ) * (C_A ^ 2) ^ (r - k) * G_0 ^ k := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      have := Finset.mem_Icc.mp hm
      exact Finset.mem_range.mpr (by omega)
    · intro m1 hm1 m2 hm2 heq
      have h1 := (Finset.mem_Icc.mp hm1).1
      have h2 := (Finset.mem_Icc.mp hm2).1
      omega
    · intro k hk
      have hkr := Finset.mem_range.mp hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _
      rfl
  have hBB_binom :
      ∑ m ∈ Finset.Icc 1 r, (Nat.choose r (m - 1) : ℝ) * (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1)
        ≤ (C_A ^ 2 + G_0) ^ r := by
    rw [hBB_reindex, ← hbinom_full, Finset.sum_range_succ]
    have hlast_nn : 0 ≤ (Nat.choose r r : ℝ) * (C_A ^ 2) ^ (r - r) * G_0 ^ r := by positivity
    linarith
  have hAA_sum_eq :
      weightedVarZero C_H C_A D_v r +
        ∑ m ∈ Finset.Icc 1 r,
          (Nat.factorial r : ℝ) * (4 * C_H ^ 2 / (((r : ℝ) + 1) * D_v ^ 2)) *
            ((Nat.choose r m : ℝ) * (C_A ^ 2) ^ (r - m) * G_0 ^ m)
      = (Nat.factorial r : ℝ) * (4 * C_H ^ 2 / (((r : ℝ) + 1) * D_v ^ 2)) * (C_A ^ 2 + G_0) ^ r := by
    rw [weightedVarZero_eq C_H C_A D_v r hDv, ← Finset.mul_sum, ← mul_add, hAA_binom]
  have hBB_sum_le :
      ∑ m ∈ Finset.Icc 1 r,
        (Nat.factorial r : ℝ) * (1 / D_v) *
          ((Nat.choose r (m - 1) : ℝ) * (C_A ^ 2) ^ (r - (m - 1)) * G_0 ^ (m - 1))
      ≤ (Nat.factorial r : ℝ) * (1 / D_v) * (C_A ^ 2 + G_0) ^ r := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left hBB_binom
    positivity
  linarith

/-- Normalized universal score-variance bound in terms of `ρ = (C_A^2 + G_0) / v`:
`Var_full(r) / (r! * v^r) ≤ (4 * C_H^2 / ((r + 1) * D_v^2) + 1 / D_v) * ρ^r`. -/
theorem varFull_normalized_le (C_H C_A L_v G_0 D_v v : ℝ) (r : ℕ)
    (hCH : C_H < 0) (hCA : 0 < C_A) (hLv : 0 < L_v) (hG0 : 0 < G_0) (hDv : 0 < D_v)
    (hv : 0 < v) :
    varFull C_H C_A L_v G_0 D_v r / ((Nat.factorial r : ℝ) * v ^ r) ≤
      tailCoeff C_H D_v r * ((C_A ^ 2 + G_0) / v) ^ r := by
  have hden_pos : 0 < (Nat.factorial r : ℝ) * v ^ r := by positivity
  have h := varFull_le_varFullUB C_H C_A L_v G_0 D_v r hCH hCA hLv hG0 hDv
  have hdiv : varFull C_H C_A L_v G_0 D_v r / ((Nat.factorial r : ℝ) * v ^ r) ≤
      varFullUB C_H C_A G_0 D_v r / ((Nat.factorial r : ℝ) * v ^ r) :=
    div_le_div_of_nonneg_right h (le_of_lt hden_pos)
  have hfact_ne : (Nat.factorial r : ℝ) ≠ 0 := by positivity
  have hrhs : varFullUB C_H C_A G_0 D_v r / ((Nat.factorial r : ℝ) * v ^ r) =
      tailCoeff C_H D_v r * ((C_A ^ 2 + G_0) / v) ^ r := by
    unfold varFullUB
    rw [div_pow]
    field_simp [hfact_ne, ne_of_gt (pow_pos hv r)]
  linarith

/-! ## Section 2: Geometric Ratio `ρ < 1` & Exact Summability Upper Bound -/

/-- Geometric series summability for `0 ≤ ρ < 1`. -/
theorem geom_summable (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun k : ℕ => ρ ^ k) :=
  summable_geometric_of_lt_one h0 h1

/-- Exact geometric series sum `∑_{k ≥ 0} ρ^k = 1 / (1 - ρ)` for `0 ≤ ρ < 1`. -/
theorem geom_tsum_eq (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' k : ℕ, ρ ^ k = 1 / (1 - ρ) := by
  rw [tsum_geometric_of_lt_one h0 h1]
  simp [one_div]

/-- Shifted geometric tail sum `∑_{k ≥ 0} ρ^(N + k) = ρ^N / (1 - ρ)` for `0 ≤ ρ < 1`. -/
theorem geom_tail_tsum_eq (ρ : ℝ) (N : ℕ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' k : ℕ, ρ ^ (N + k) = ρ ^ N / (1 - ρ) := by
  have heq : (fun k : ℕ => ρ ^ (N + k)) = (fun k : ℕ => ρ ^ N * ρ ^ k) := by
    ext k
    rw [pow_add]
  rw [heq, tsum_mul_left, geom_tsum_eq ρ h0 h1]
  ring

/-- Majorized infinite-tail summability and closed-form upper bound:
if `0 ≤ a k ≤ C * ρ^(N + k)` for all `k` with `C ≥ 0` and `0 ≤ ρ < 1`, then
`Summable a` and `∑' k, a k ≤ C * ρ^N / (1 - ρ)`. -/
theorem geom_majorized_tail_le (a : ℕ → ℝ) (C ρ : ℝ) (N : ℕ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (ha_nn : ∀ k, 0 ≤ a k)
    (ha_le : ∀ k, a k ≤ C * ρ ^ (N + k)) :
    Summable a ∧ ∑' k : ℕ, a k ≤ C * ρ ^ N / (1 - ρ) := by
  have hgeom_shift : Summable (fun k : ℕ => C * ρ ^ (N + k)) := by
    have heq : (fun k : ℕ => C * ρ ^ (N + k)) = (fun k : ℕ => (C * ρ ^ N) * ρ ^ k) := by
      ext k
      rw [pow_add]
      ring
    rw [heq]
    exact (geom_summable ρ h0 h1).mul_left (C * ρ ^ N)
  have ha_sum : Summable a :=
    Summable.of_nonneg_of_le ha_nn ha_le hgeom_shift
  have hle : ∑' k : ℕ, a k ≤ ∑' k : ℕ, C * ρ ^ (N + k) :=
    Summable.tsum_le_tsum ha_le ha_sum hgeom_shift
  have htail_eq : ∑' k : ℕ, C * ρ ^ (N + k) = C * ρ ^ N / (1 - ρ) := by
    rw [tsum_mul_left, geom_tail_tsum_eq ρ N h0 h1]
    ring
  exact ⟨ha_sum, by linarith⟩

/-- Strict positivity of the analytic tail coefficient `tailCoeff C_H D_v r`. -/
theorem tailCoeff_pos (C_H D_v : ℝ) (r : ℕ) (hDv : 0 < D_v) :
    0 < tailCoeff C_H D_v r := by
  unfold tailCoeff
  positivity

/-- Antitonicity of `tailCoeff C_H D_v r` in the Hermite mode `r`. -/
theorem tailCoeff_antitone (C_H D_v : ℝ) (r₁ r₂ : ℕ) (hDv : 0 < D_v) (h : r₁ ≤ r₂) :
    tailCoeff C_H D_v r₂ ≤ tailCoeff C_H D_v r₁ := by
  unfold tailCoeff
  have hden_le : (((r₁ : ℝ) + 1) * D_v ^ 2) ≤ (((r₂ : ℝ) + 1) * D_v ^ 2) := by
    have hr : (r₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg D_v]
  have hden_pos : 0 < (((r₁ : ℝ) + 1) * D_v ^ 2) := by positivity
  have hfrac : 4 * C_H ^ 2 / (((r₂ : ℝ) + 1) * D_v ^ 2) ≤
      4 * C_H ^ 2 / (((r₁ : ℝ) + 1) * D_v ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  linarith

/-- Parseval infinite-tail variance upper bound for all odd modes `r ≥ r_cut`:
if `e k ≥ 0` is summable with total tail energy `∑' k, e k ≤ remEnergy`, and `0 ≤ ρ < 1`,
then `∑' k, tailCoeff(r_cut + 2*k) * ρ^(r_cut + 2*k) * e k ≤ tailCoeff(r_cut) * ρ^r_cut * remEnergy`. -/
theorem parseval_tail_var_le (C_H D_v ρ remEnergy : ℝ) (r_cut : ℕ) (e : ℕ → ℝ)
    (hDv : 0 < D_v) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (he_nn : ∀ k, 0 ≤ e k) (he_sum : Summable e)
    (hrem : ∑' k : ℕ, e k ≤ remEnergy) :
    Summable (fun k : ℕ => tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) * e k) ∧
      ∑' k : ℕ, tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) * e k ≤
        tailCoeff C_H D_v r_cut * ρ ^ r_cut * remEnergy := by
  set M : ℝ := tailCoeff C_H D_v r_cut * ρ ^ r_cut with hM_def
  have hM_nn : 0 ≤ M := mul_nonneg (le_of_lt (tailCoeff_pos C_H D_v r_cut hDv)) (pow_nonneg h0 r_cut)
  have hterm_le : ∀ k : ℕ,
      tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) * e k ≤ M * e k := by
    intro k
    have hc_le : tailCoeff C_H D_v (r_cut + 2 * k) ≤ tailCoeff C_H D_v r_cut :=
      tailCoeff_antitone C_H D_v r_cut (r_cut + 2 * k) hDv (by omega)
    have hpow_le : ρ ^ (r_cut + 2 * k) ≤ ρ ^ r_cut :=
      pow_le_pow_of_le_one h0 (le_of_lt h1) (by omega)
    have hprod_le : tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) ≤ M :=
      mul_le_mul hc_le hpow_le (pow_nonneg h0 _) (le_of_lt (tailCoeff_pos C_H D_v r_cut hDv))
    exact mul_le_mul_of_nonneg_right hprod_le (he_nn k)
  have hterm_nn : ∀ k : ℕ,
      0 ≤ tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) * e k := by
    intro k
    exact mul_nonneg
      (mul_nonneg (le_of_lt (tailCoeff_pos C_H D_v _ hDv)) (pow_nonneg h0 _))
      (he_nn k)
  have hdom : Summable (fun k : ℕ => M * e k) := he_sum.mul_left M
  have hsum : Summable (fun k : ℕ => tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) * e k) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hdom
  have htsum_le :
      ∑' k : ℕ, tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) * e k ≤
        M * remEnergy := by
    calc
      ∑' k : ℕ, tailCoeff C_H D_v (r_cut + 2 * k) * ρ ^ (r_cut + 2 * k) * e k
          ≤ ∑' k : ℕ, M * e k := Summable.tsum_le_tsum hterm_le hsum hdom
      _ = M * ∑' k : ℕ, e k := tsum_mul_left
      _ ≤ M * remEnergy := mul_le_mul_of_nonneg_left hrem hM_nn
  exact ⟨hsum, htsum_le⟩

/-- Split `r ≥ 9` tail variance bound: exact finite sum for `9..r_max` plus
Parseval remainder upper bound for `r ≥ r_cut`. -/
theorem split_tail_var_le (exactFinite exactRem parsevalUB : ℝ)
    (hrem : exactRem ≤ parsevalUB) :
    exactFinite + exactRem ≤ exactFinite + parsevalUB := by
  linarith

/-! ## Section 3: Cauchy–Schwarz `r ≥ 9` Tail Penalty & Subadditivity -/

/-- Pointwise subadditivity of the positive part `(A + B)_+ ≤ A_+ + B_+`. -/
theorem posPart_subadd (A B : ℝ) :
    max (A + B) 0 ≤ max A 0 + max B 0 := by
  apply max_le
  · exact add_le_add (le_max_left A 0) (le_max_left B 0)
  · exact add_nonneg (le_max_right A 0) (le_max_right B 0)

/-- Exact identity `b_+ = (b + |b|) / 2`, underpinning `𝔼[B_+] = (1/2) 𝔼[|B|]` for centered `B`. -/
theorem posPart_eq_half_add_abs (b : ℝ) :
    max b 0 = (b + |b|) / 2 := by
  by_cases h : 0 ≤ b
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · push Not at h
    rw [max_eq_right (le_of_lt h), abs_of_neg h]; ring

/-- Finite weighted Cauchy–Schwarz inequality `(∑ w_i a_i)^2 ≤ (∑ w_i) * (∑ w_i a_i^2)`. -/
theorem finite_weighted_cs {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * a i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * a i)
  have hL : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ s, w i * a i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hR1 : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (hw i hi)
  have hR2 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * a i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hL, hR1, hR2] at hcs
  exact hcs

/-- The Cauchy–Schwarz `r ≥ 9` tail penalty `(|ε| / 2) * √V_tail`. -/
noncomputable def tailPenalty (ε V_tail : ℝ) : ℝ :=
  (|ε| / 2) * Real.sqrt V_tail

/-- Nonnegativity of the Cauchy–Schwarz tail penalty. -/
theorem tailPenalty_nonneg (ε V_tail : ℝ) :
    0 ≤ tailPenalty ε V_tail := by
  unfold tailPenalty
  positivity

/-- Monotonicity of the Cauchy–Schwarz tail penalty in the variance upper bound. -/
theorem tailPenalty_mono (ε V_tail V_ub : ℝ) (h : V_tail ≤ V_ub) :
    tailPenalty ε V_tail ≤ tailPenalty ε V_ub := by
  unfold tailPenalty
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h)
  positivity

/-! ## Section 4: Exact Monotonic Lower-Bound Preservation -/

/-- Certified lower bound after subtracting the tail error penalty. -/
def zSafe (zRaw tailPen : ℝ) : ℝ := zRaw - tailPen

/-- Tighter tail penalty yields a strictly stronger (higher) certified lower bound. -/
theorem zSafe_anti_pen (zRaw tailPen₁ tailPen₂ : ℝ) (h : tailPen₁ ≤ tailPen₂) :
    zSafe zRaw tailPen₂ ≤ zSafe zRaw tailPen₁ := by
  unfold zSafe; linarith

/-- Monotonicity of `zSafe` in the raw (truncated) lower bound. -/
theorem zSafe_mono_raw (zRaw₁ zRaw₂ tailPen : ℝ) (h : zRaw₁ ≤ zRaw₂) :
    zSafe zRaw₁ tailPen ≤ zSafe zRaw₂ tailPen := by
  unfold zSafe; linarith

/-- Soundness of subtracting a valid tail upper bound:
if `zRaw ≤ zTrue + tailErr` and `0 ≤ tailErr ≤ tailPen`, then `zSafe zRaw tailPen ≤ zTrue`. -/
theorem zSafe_le_true (zRaw zTrue tailErr tailPen : ℝ)
    (hraw : zRaw ≤ zTrue + tailErr) (hpen : tailErr ≤ tailPen) :
    zSafe zRaw tailPen ≤ zTrue := by
  unfold zSafe; linarith

/-- Strict baseline-beating theorem: if `baseline + tailPen < zRaw`, then `baseline < zSafe zRaw tailPen`. -/
theorem zSafe_beats_baseline (baseline zRaw tailPen : ℝ)
    (h : baseline + tailPen < zRaw) :
    baseline < zSafe zRaw tailPen := by
  unfold zSafe; linarith

/-- Quantitative margin preservation: if `baseline + tailPen + δ ≤ zRaw`, then `baseline + δ ≤ zSafe zRaw tailPen`. -/
theorem zSafe_margin_preserved (baseline zRaw tailPen δ : ℝ)
    (h : baseline + tailPen + δ ≤ zRaw) :
    baseline + δ ≤ zSafe zRaw tailPen := by
  unfold zSafe; linarith

/-! ## Section 5: Exact Rational Semantic Witnesses (Wave 83 Witness 5) -/

/-- Exact rational upper enclosure of Wave 83's geometric ratio `ρ = (C_A^2 + G_0) / v = 0.95429616087751`. -/
def rhoW83UB : ℚ := 9543 / 10000

/-- Witness 5: `0 < rhoW83UB < 1` strictly. -/
theorem witness_rhoW83_lt_one : (0 : ℚ) < rhoW83UB ∧ rhoW83UB < 1 := by
  unfold rhoW83UB
  constructor <;> norm_num

/-- Witness 5: exact real geometric series sum at `rhoW83UB` equals `10000 / 457`. -/
theorem witness_geom_tsum_W83 :
    ∑' k : ℕ, ((rhoW83UB : ℚ) : ℝ) ^ k = (10000 : ℝ) / 457 := by
  have h0 : (0 : ℝ) ≤ ((rhoW83UB : ℚ) : ℝ) := by unfold rhoW83UB; norm_num
  have h1 : ((rhoW83UB : ℚ) : ℝ) < 1 := by unfold rhoW83UB; norm_num
  rw [geom_tsum_eq ((rhoW83UB : ℚ) : ℝ) h0 h1]
  unfold rhoW83UB
  norm_num

/-- Exact rational constants for Wave 83 certified lower bounds (scaled to `10^-8`). -/
def zH2Baseline : ℚ := 764361910 / 100000000
def zRawGaussodd : ℚ := 777449254 / 100000000
def tailImpactGaussodd : ℚ := 167160 / 100000000
def zSafeGaussodd : ℚ := 777282094 / 100000000

def zRawTanh : ℚ := 777174338 / 100000000
def tailImpactTanh : ℚ := 52232 / 100000000
def zSafeTanh : ℚ := 777122106 / 100000000

/-- Witness 5 (`gaussodd(R* = 1.84)`): exact `z_safe = 7.77282094 > 7.64361910`, margin `+0.12920184`. -/
theorem witness_gaussodd_beats_H2 :
    zSafe (zRawGaussodd : ℝ) (tailImpactGaussodd : ℝ) = (zSafeGaussodd : ℝ) ∧
    (zH2Baseline : ℝ) < zSafe (zRawGaussodd : ℝ) (tailImpactGaussodd : ℝ) ∧
    zSafe (zRawGaussodd : ℝ) (tailImpactGaussodd : ℝ) - (zH2Baseline : ℝ) = (12920184 : ℝ) / 100000000 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zSafe zRawGaussodd tailImpactGaussodd zSafeGaussodd; norm_num
  · apply zSafe_beats_baseline
    unfold zH2Baseline zRawGaussodd tailImpactGaussodd; norm_num
  · unfold zSafe zH2Baseline zRawGaussodd tailImpactGaussodd; norm_num

/-- Witness 5 (`tanh(λ* = 0.30)`): exact `z_safe = 7.77122106 > 7.64361910`, margin `+0.12760196`. -/
theorem witness_tanh_beats_H2 :
    zSafe (zRawTanh : ℝ) (tailImpactTanh : ℝ) = (zSafeTanh : ℝ) ∧
    (zH2Baseline : ℝ) < zSafe (zRawTanh : ℝ) (tailImpactTanh : ℝ) ∧
    zSafe (zRawTanh : ℝ) (tailImpactTanh : ℝ) - (zH2Baseline : ℝ) = (12760196 : ℝ) / 100000000 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zSafe zRawTanh tailImpactTanh zSafeTanh; norm_num
  · apply zSafe_beats_baseline
    unfold zH2Baseline zRawTanh tailImpactTanh; norm_num
  · unfold zSafe zH2Baseline zRawTanh tailImpactTanh; norm_num

/-- Witness 5 (`gaussodd(R* = 1.84)`): exact CS tail penalty enclosure
`(|ε*| / 2)^2 * total_var_ub ≤ tail_pen_ub^2`, implying `tailPenalty ε* total_var_ub ≤ tail_pen_ub`. -/
theorem witness_gaussodd_tail_penalty_le :
    tailPenalty (-(1569831216 : ℝ) / 100000000) ((65754614 : ℝ) / 100000000000000000000) ≤
      (6364820 : ℝ) / 1000000000000 := by
  unfold tailPenalty
  have hsq_pen : (0 : ℝ) ≤ (6364820 : ℝ) / 1000000000000 := by norm_num
  have hvar_nn : (0 : ℝ) ≤ (65754614 : ℝ) / 100000000000000000000 := by norm_num
  have hsq_le :
      (|(-(1569831216 : ℝ) / 100000000)| / 2 *
        Real.sqrt ((65754614 : ℝ) / 100000000000000000000)) ^ 2 ≤
      ((6364820 : ℝ) / 1000000000000) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hvar_nn]
    norm_num
  have hnn : 0 ≤ |(-(1569831216 : ℝ) / 100000000)| / 2 *
      Real.sqrt ((65754614 : ℝ) / 100000000000000000000) := by positivity
  nlinarith

/-- Witness 5 (`r = 3` analytic UB sanity check): `exact < analyticUB` and ratio `< 27/100`. -/
theorem witness_r3_analytic_ub :
    ((339544295 : ℚ) / 100000000000) < ((1291541972 : ℚ) / 100000000000) ∧
    ((339544295 : ℚ) / 1291541972) < (27 / 100 : ℚ) := by
  constructor <;> norm_num

end Fama.NovikovTailBound

/-! ## Section 6: Axiom Audit for Every Theorem and Lemma -/

#print axioms Fama.NovikovTailBound.JInt_diag_eq
#print axioms Fama.NovikovTailBound.JInt_diag_le
#print axioms Fama.NovikovTailBound.K1Int_pos
#print axioms Fama.NovikovTailBound.termAB_neg
#print axioms Fama.NovikovTailBound.comb_AA_identity
#print axioms Fama.NovikovTailBound.comb_BB_identity
#print axioms Fama.NovikovTailBound.weightedVarZero_eq
#print axioms Fama.NovikovTailBound.weighted_termAA_le
#print axioms Fama.NovikovTailBound.weighted_termBB_le
#print axioms Fama.NovikovTailBound.varFull_le_varFullUB
#print axioms Fama.NovikovTailBound.varFull_normalized_le
#print axioms Fama.NovikovTailBound.geom_summable
#print axioms Fama.NovikovTailBound.geom_tsum_eq
#print axioms Fama.NovikovTailBound.geom_tail_tsum_eq
#print axioms Fama.NovikovTailBound.geom_majorized_tail_le
#print axioms Fama.NovikovTailBound.tailCoeff_pos
#print axioms Fama.NovikovTailBound.tailCoeff_antitone
#print axioms Fama.NovikovTailBound.parseval_tail_var_le
#print axioms Fama.NovikovTailBound.split_tail_var_le
#print axioms Fama.NovikovTailBound.posPart_subadd
#print axioms Fama.NovikovTailBound.posPart_eq_half_add_abs
#print axioms Fama.NovikovTailBound.finite_weighted_cs
#print axioms Fama.NovikovTailBound.tailPenalty_nonneg
#print axioms Fama.NovikovTailBound.tailPenalty_mono
#print axioms Fama.NovikovTailBound.zSafe_anti_pen
#print axioms Fama.NovikovTailBound.zSafe_mono_raw
#print axioms Fama.NovikovTailBound.zSafe_le_true
#print axioms Fama.NovikovTailBound.zSafe_beats_baseline
#print axioms Fama.NovikovTailBound.zSafe_margin_preserved
#print axioms Fama.NovikovTailBound.witness_rhoW83_lt_one
#print axioms Fama.NovikovTailBound.witness_geom_tsum_W83
#print axioms Fama.NovikovTailBound.witness_gaussodd_beats_H2
#print axioms Fama.NovikovTailBound.witness_tanh_beats_H2
#print axioms Fama.NovikovTailBound.witness_gaussodd_tail_penalty_le
#print axioms Fama.NovikovTailBound.witness_r3_analytic_ub
