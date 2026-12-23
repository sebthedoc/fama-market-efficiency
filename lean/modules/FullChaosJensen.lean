import Mathlib

set_option autoImplicit false

/-!
# Wave 62 — FullChaosJensen (28th Standalone Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` and `ℚ` capturing the exact algebraic cores of
`wave60-full-chaos-nl/W60_FULL_CHAOS_NL.md` and `wave61-nl-ub-attack/W61_NL_UB_ATTACK.md`:

1. **Distribution-free sharp conditional hinge bound (`W60` §4.1):**
   - For any probability-weighted `Fin n` discrete law (and 2-point law) with
     `E[B] = 0` and `E[B²] = v ≥ 0`, proves
     `E[(A + B)_+] ≤ (A + √(A² + v)) / 2`.
   - Proves exact sharpness at the symmetric 2-point law (`A = 0`, `B = ±√v` w.p. `1/2`),
     and exact sharpness at the extremal 2-point law for general `A : ℝ` and `v > 0`.
   - Proves the wrong-way Jensen inequality `A_+ ≤ E[(A + B)_+]` and ratio inflation
     `(1 - κ B) / E[(A + B)_+] ≤ (1 - κ B) / A_+` (`W60` §1).

2. **Orthogonal Wiener-chaos subadditivity (`W61` §3):**
   - Proves `(A + B3 + B57)_+ ≤ (A + B3)_+ + (B57)_+` pointwise and in finite expectation.
   - Proves orthogonal variance additivity `E[(γ5 B5 + γ7 B7)²] = γ5² v5 + γ7² v7` when
     `E[B5 · B7] = 0`, yielding the full Wave 61 §3 bound:
     `E[(A + B3 + γ5 B5 + γ7 B7)_+] ≤ (A + √(A² + v3)) / 2 + √(γ5² v5 + γ7² v7) / 2`.

3. **Exact Pinsker / Cauchy–Schwarz direction theorem & 2-point counterexample (`W61` §1):**
   - Proves that any upper bound `E[(S - κ)_+] ≤ U` with `U > 0` and `1 - κ B > 0` yields a
     **lower bound** `(1 - κ B) / U ≤ z(S; B)` (never an upper bound).
   - Proves exact algebraic equivalence of the sharp 2nd-moment Cauchy–Schwarz bound `z_CS`
     with `(1 - κ B) / sharpHingeUB (-κ) V`, plus the `κ = 0` Pinsker / Bretagnolle–Huber
     comparison `√(2 / I0) ≤ 2 / √I0 = z_CS I0 0 B`.
   - Proves the exact 2-point counterexample (`S = ±2` w.p. `1/2`, `B < 1/2`):
     `E[S] = 0`, `E[S_+] = 1`, yet `E[F · S] ≤ 2 B < 1` for every `F ≥ 0` with `E[F] ≤ B`.
   - Proves the general finite-discrete `ess sup S < 1 / B` infeasibility theorem.

4. **Concrete semantic witnesses (`ℝ` and `ℚ`).**
-/

namespace FullChaosJensen

open scoped BigOperators

/-! ## Core Definitions -/

/-- Positive-part (hinge) function `x_+ = max(x, 0)`. -/
def hinge (x : ℝ) : ℝ := max x 0

/-- Exact sharp distribution-free conditional hinge upper bound
`(A + √(A² + v)) / 2`. -/
noncomputable def sharpHingeUB (A v : ℝ) : ℝ := (A + Real.sqrt (A ^ 2 + v)) / 2

/-- Expectation under a finitely supported weighted law on `Fin n`. -/
def discreteExp {n : ℕ} (p f : Fin n → ℝ) : ℝ := ∑ i : Fin n, p i * f i

/-- Probability weight predicate on `Fin n`. -/
def IsProbWeights {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1

/-- Two-point expectation with weight `p` on the first atom and `1 - p` on the second. -/
def twoPointExp (p x y : ℝ) : ℝ := p * x + (1 - p) * y

/-- Sharp second-moment Cauchy–Schwarz lower-bound formula from `W61` §1.2. -/
noncomputable def z_CS (V kap B : ℝ) : ℝ := (2 / V) * (1 - kap * B) * (Real.sqrt (V + kap ^ 2) + kap)

/-! ## Section 1: Distribution-Free Sharp Conditional Hinge Bound & Wrong-Way Jensen -/

lemma hinge_eq_add_abs_div_two (x : ℝ) : hinge x = (x + |x|) / 2 := by
  unfold hinge
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]
    ring
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [max_eq_right (le_of_lt hx'), abs_of_neg hx']
    ring

lemma hinge_nonneg (x : ℝ) : 0 ≤ hinge x := le_max_right x 0

lemma le_hinge (x : ℝ) : x ≤ hinge x := le_max_left x 0

lemma hinge_mono {x y : ℝ} (h : x ≤ y) : hinge x ≤ hinge y := max_le_max h le_rfl

lemma hinge_zero : hinge 0 = 0 := max_self 0

lemma hinge_subadditive (x y : ℝ) : hinge (x + y) ≤ hinge x + hinge y := by
  unfold hinge
  exact max_le (add_le_add (le_max_left x 0) (le_max_left y 0))
    (add_nonneg (le_max_right x 0) (le_max_right y 0))

lemma discreteExp_const {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p) (c : ℝ) :
    discreteExp p (fun _ => c) = c := by
  unfold discreteExp
  rw [← Finset.sum_mul, hp.2, one_mul]

lemma discreteExp_add {n : ℕ} (p f g : Fin n → ℝ) :
    discreteExp p (fun i => f i + g i) = discreteExp p f + discreteExp p g := by
  unfold discreteExp
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

lemma discreteExp_smul {n : ℕ} (p f : Fin n → ℝ) (c : ℝ) :
    discreteExp p (fun i => c * f i) = c * discreteExp p f := by
  unfold discreteExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma discreteExp_mono {n : ℕ} {p f g : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hfg : ∀ i, f i ≤ g i) : discreteExp p f ≤ discreteExp p g := by
  unfold discreteExp
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hp i)

lemma discreteExp_nonneg {n : ℕ} {p f : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ discreteExp p f := by
  unfold discreteExp
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)

lemma discreteExp_sq_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (f : Fin n → ℝ) :
    0 ≤ discreteExp p (fun i => f i ^ 2) :=
  discreteExp_nonneg hp fun i => sq_nonneg (f i)

lemma abs_le_sqrt_sq_sum_discrete {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (f : Fin n → ℝ) :
    discreteExp p (fun i => |f i|) ≤ Real.sqrt (discreteExp p (fun i => f i ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (p i))
    (g := fun i => Real.sqrt (p i) * |f i|)
  have hlhs : ∑ i : Fin n, Real.sqrt (p i) * (Real.sqrt (p i) * |f i|) =
      discreteExp p (fun i => |f i|) := by
    unfold discreteExp
    refine Finset.sum_congr rfl fun i _ => ?_
    calc Real.sqrt (p i) * (Real.sqrt (p i) * |f i|)
        = (Real.sqrt (p i) * Real.sqrt (p i)) * |f i| := by ring
      _ = p i * |f i| := by rw [Real.mul_self_sqrt (hp.1 i)]
  have hrhs1 : ∑ i : Fin n, Real.sqrt (p i) ^ 2 = 1 := by
    calc ∑ i : Fin n, Real.sqrt (p i) ^ 2
        = ∑ i : Fin n, p i := by
          refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp.1 i)
      _ = 1 := hp.2
  have hrhs2 : ∑ i : Fin n, (Real.sqrt (p i) * |f i|) ^ 2 =
      discreteExp p (fun i => f i ^ 2) := by
    unfold discreteExp
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hp.1 i), sq_abs]
  rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
  exact Real.le_sqrt_of_sq_le hcs

lemma discreteExp_sq_add_of_mean_zero {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (A : ℝ) (B : Fin n → ℝ) (v : ℝ)
    (hmean : discreteExp p B = 0)
    (hvar : discreteExp p (fun i => B i ^ 2) = v) :
    discreteExp p (fun i => (A + B i) ^ 2) = A ^ 2 + v := by
  have hfun : (fun i => (A + B i) ^ 2) =
      (fun i => (A ^ 2 + (2 * A) * B i) + B i ^ 2) := by
    funext i; ring
  rw [hfun, discreteExp_add, discreteExp_add, discreteExp_const hp,
      discreteExp_smul, hmean, mul_zero, add_zero, hvar]

lemma sharpHingeUB_nonneg {A v : ℝ} (hv : 0 ≤ v) : 0 ≤ sharpHingeUB A v := by
  unfold sharpHingeUB
  have h1 : |A| ≤ Real.sqrt (A ^ 2 + v) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  have h2 : -A ≤ |A| := neg_le_abs A
  linarith

lemma hinge_le_sharpHingeUB {A v : ℝ} (hv : 0 ≤ v) : hinge A ≤ sharpHingeUB A v := by
  rw [hinge_eq_add_abs_div_two]
  unfold sharpHingeUB
  have h1 : |A| ≤ Real.sqrt (A ^ 2 + v) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith
  linarith

/-- **Theorem 1a (Distribution-free sharp conditional hinge bound, `Fin n` discrete law):**
For any probability-weighted finite law with `E[B] = 0` and `E[B²] = v`,
`E[(A + B)_+] ≤ (A + √(A² + v)) / 2`. No Gaussianity assumption is required. -/
theorem sharp_hinge_bound_discrete {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (A : ℝ) (B : Fin n → ℝ) (v : ℝ)
    (hmean : discreteExp p B = 0)
    (hvar : discreteExp p (fun i => B i ^ 2) = v) :
    discreteExp p (fun i => hinge (A + B i)) ≤ sharpHingeUB A v := by
  have hrepr : (fun i => hinge (A + B i)) =
      (fun i => (1 / 2 : ℝ) * ((A + B i) + |A + B i|)) := by
    funext i
    rw [hinge_eq_add_abs_div_two]
    ring
  rw [hrepr, discreteExp_smul, discreteExp_add, discreteExp_add,
      discreteExp_const hp, hmean, add_zero]
  have habs := abs_le_sqrt_sq_sum_discrete hp (fun i => A + B i)
  rw [discreteExp_sq_add_of_mean_zero hp A B v hmean hvar] at habs
  unfold sharpHingeUB
  linarith

/-- Helper: two-point expectation expressed as a `Fin 2` discrete expectation. -/
lemma twoPointExp_eq_discreteExp (p x y : ℝ) :
    twoPointExp p x y = discreteExp ![p, 1 - p] ![x, y] := by
  unfold twoPointExp discreteExp
  simp [Fin.sum_univ_two]

lemma isProbWeights_two_point {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbWeights ![p, 1 - p] := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hp0
    · simpa using sub_nonneg.mpr hp1
  · simp [Fin.sum_univ_two]

/-- **Theorem 1b (Distribution-free sharp conditional hinge bound, 2-point law):**
For any 2-point law with `0 ≤ p ≤ 1`, `E[B] = 0`, and `E[B²] = v`,
`E[(A + B)_+] ≤ (A + √(A² + v)) / 2`. -/
theorem sharp_hinge_bound_two_point {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A b₁ b₂ v : ℝ)
    (hmean : twoPointExp p b₁ b₂ = 0)
    (hvar : twoPointExp p (b₁ ^ 2) (b₂ ^ 2) = v) :
    twoPointExp p (hinge (A + b₁)) (hinge (A + b₂)) ≤ sharpHingeUB A v := by
  have hp := isProbWeights_two_point hp0 hp1
  have hmean' : discreteExp ![p, 1 - p] ![b₁, b₂] = 0 := by
    rw [← twoPointExp_eq_discreteExp]; exact hmean
  have hvar' : discreteExp ![p, 1 - p] (fun i => (![b₁, b₂] i) ^ 2) = v := by
    have hfun : (fun i => (![b₁, b₂] i) ^ 2) = ![b₁ ^ 2, b₂ ^ 2] := by
      funext i; fin_cases i <;> simp
    rw [hfun, ← twoPointExp_eq_discreteExp]
    exact hvar
  have h := sharp_hinge_bound_discrete hp A ![b₁, b₂] v hmean' hvar'
  have hfun_h : (fun i => hinge (A + ![b₁, b₂] i)) =
      ![hinge (A + b₁), hinge (A + b₂)] := by
    funext i; fin_cases i <;> simp
  rw [hfun_h, ← twoPointExp_eq_discreteExp] at h
  exact h

/-- **Theorem 1c (Exact sharpness at the symmetric 2-point law, `A = 0`):**
For any `v ≥ 0`, `B = ±√v` w.p. `1/2` has mean `0`, variance `v`, and attains
`sharpHingeUB 0 v` with exact equality. -/
theorem sharp_hinge_two_point_symm_mean (v : ℝ) :
    twoPointExp (1 / 2) (Real.sqrt v) (-Real.sqrt v) = 0 := by
  unfold twoPointExp; ring

theorem sharp_hinge_two_point_symm_var {v : ℝ} (hv : 0 ≤ v) :
    twoPointExp (1 / 2) (Real.sqrt v ^ 2) ((-Real.sqrt v) ^ 2) = v := by
  unfold twoPointExp
  rw [neg_sq, Real.sq_sqrt hv]
  ring

theorem sharp_hinge_two_point_symm_eq {v : ℝ} (_hv : 0 ≤ v) :
    twoPointExp (1 / 2) (hinge (0 + Real.sqrt v)) (hinge (0 + (-Real.sqrt v))) =
      sharpHingeUB 0 v := by
  unfold twoPointExp hinge sharpHingeUB
  have hs : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  rw [zero_add, zero_add, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  ring

/-- **Theorem 1d (Exact sharpness at the extremal 2-point law, general `A : ℝ`, `v > 0`):**
Setting `r = √(A² + v)`, `p = (r + A) / (2 r)`, `b₁ = r - A`, `b₂ = -r - A` gives a valid
2-point mean-zero law with variance `v` that attains `sharpHingeUB A v` with equality. -/
theorem sharp_hinge_two_point_general_sharp (A : ℝ) {v : ℝ} (hv : 0 < v) :
    let r := Real.sqrt (A ^ 2 + v)
    let p := (r + A) / (2 * r)
    let b₁ := r - A
    let b₂ := -r - A
    (0 ≤ p ∧ p ≤ 1) ∧
    twoPointExp p b₁ b₂ = 0 ∧
    twoPointExp p (b₁ ^ 2) (b₂ ^ 2) = v ∧
    twoPointExp p (hinge (A + b₁)) (hinge (A + b₂)) = sharpHingeUB A v := by
  intro r p b₁ b₂
  have hpos : 0 < A ^ 2 + v := by nlinarith [sq_nonneg A, hv]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = A ^ 2 + v := Real.sq_sqrt (le_of_lt hpos)
  have hA_le_r : |A| ≤ r := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]; linarith
  have hnegA : -r ≤ A := by linarith [neg_le_abs A]
  have hA_le : A ≤ r := by linarith [le_abs_self A]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · show 0 ≤ (r + A) / (2 * r)
    exact div_nonneg (by linarith) (by linarith)
  · show (r + A) / (2 * r) ≤ 1
    rw [div_le_one (by linarith)]
    linarith
  · show ((r + A) / (2 * r)) * (r - A) + (1 - (r + A) / (2 * r)) * (-r - A) = 0
    field_simp [hr_ne]
    ring
  · show ((r + A) / (2 * r)) * (r - A) ^ 2 + (1 - (r + A) / (2 * r)) * (-r - A) ^ 2 = v
    field_simp [hr_ne]
    nlinarith [hr_sq]
  · show ((r + A) / (2 * r)) * hinge (A + (r - A)) +
      (1 - (r + A) / (2 * r)) * hinge (A + (-r - A)) = sharpHingeUB A v
    have h1 : A + (r - A) = r := by ring
    have h2 : A + (-r - A) = -r := by ring
    rw [h1, h2]
    unfold hinge sharpHingeUB
    rw [max_eq_left (le_of_lt hr_pos), max_eq_right (neg_nonpos.mpr (le_of_lt hr_pos))]
    field_simp [hr_ne]
    ring

/-- **Theorem 1e (Wrong-way Jensen inequality, `W60` §1):**
For any mean-zero `B`, projecting it away shrinks the positive-part denominator:
`A_+ ≤ E[(A + B)_+]`. -/
theorem wrong_way_jensen_discrete {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (A : ℝ) (B : Fin n → ℝ) (hmean : discreteExp p B = 0) :
    hinge A ≤ discreteExp p (fun i => hinge (A + B i)) := by
  unfold hinge
  refine max_le ?_ ?_
  · calc A = discreteExp p (fun i => A + B i) := by
          rw [discreteExp_add, discreteExp_const hp, hmean, add_zero]
      _ ≤ discreteExp p (fun i => max (A + B i) 0) :=
          discreteExp_mono hp.1 fun i => le_max_left (A + B i) 0
  · exact discreteExp_nonneg hp.1 fun i => le_max_right (A + B i) 0

/-- **Theorem 1f (Wrong-way Jensen ratio inflation, `W60` §1):**
Dropping `B` artificially inflates the claimed bound `(1 - κ B_bud) / A_+`. -/
theorem wrong_way_jensen_ratio_inflated {A D kap B_bud : ℝ}
    (hA : 0 < hinge A) (hAD : hinge A ≤ D) (hnum : 0 < 1 - kap * B_bud) :
    (1 - kap * B_bud) / D ≤ (1 - kap * B_bud) / hinge A :=
  div_le_div_of_nonneg_left (le_of_lt hnum) hA hAD

/-! ## Section 2: Orthogonal Wiener-Chaos Subadditivity (`W61` §3) -/

/-- **Theorem 2a (Pointwise Wiener-chaos subadditivity):**
`(A + B3 + B57)_+ ≤ (A + B3)_+ + (B57)_+`. -/
theorem chaos_hinge_subadditive_pointwise (A B3 B57 : ℝ) :
    hinge (A + B3 + B57) ≤ hinge (A + B3) + hinge B57 :=
  hinge_subadditive (A + B3) B57

/-- **Theorem 2b (Finite-expectation Wiener-chaos subadditivity):**
`E[(A + B3 + B57)_+] ≤ E[(A + B3)_+] + E[(B57)_+]`. -/
theorem chaos_hinge_subadditive_discrete {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (A : ℝ) (B3 B57 : Fin n → ℝ) :
    discreteExp p (fun i => hinge (A + B3 i + B57 i)) ≤
      discreteExp p (fun i => hinge (A + B3 i)) +
      discreteExp p (fun i => hinge (B57 i)) := by
  rw [← discreteExp_add]
  exact discreteExp_mono hp fun i => chaos_hinge_subadditive_pointwise A (B3 i) (B57 i)

/-- **Theorem 2c (Orthogonal variance additivity):**
If `Cov(B5, B7) = E[B5 · B7] = 0`, then
`E[(γ5 B5 + γ7 B7)²] = γ5² E[B5²] + γ7² E[B7²]`. -/
theorem orthogonal_var_add_discrete {n : ℕ} {p : Fin n → ℝ}
    (B5 B7 : Fin n → ℝ) (g5 g7 : ℝ)
    (horth : discreteExp p (fun i => B5 i * B7 i) = 0) :
    discreteExp p (fun i => (g5 * B5 i + g7 * B7 i) ^ 2) =
      g5 ^ 2 * discreteExp p (fun i => B5 i ^ 2) +
      g7 ^ 2 * discreteExp p (fun i => B7 i ^ 2) := by
  have hfun : (fun i => (g5 * B5 i + g7 * B7 i) ^ 2) =
      (fun i => (g5 ^ 2 * (B5 i ^ 2) + (2 * g5 * g7) * (B5 i * B7 i)) +
        g7 ^ 2 * (B7 i ^ 2)) := by
    funext i; ring
  rw [hfun, discreteExp_add, discreteExp_add,
      discreteExp_smul, discreteExp_smul, discreteExp_smul,
      horth, mul_zero, add_zero]

/-- **Theorem 2d (Full Wave 61 §3 multi-order chaos Jensen-safe bound):**
For mean-zero `B3, B5, B7` with variances `v3, v5, v7` and `E[B5 · B7] = 0`,
`E[(A + B3 + γ5 B5 + γ7 B7)_+] ≤ (A + √(A² + v3)) / 2 + √(γ5² v5 + γ7² v7) / 2`. -/
theorem full_chaos_jensen_subadditive_bound {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (A g5 g7 v3 v5 v7 : ℝ) (B3 B5 B7 : Fin n → ℝ)
    (hmean3 : discreteExp p B3 = 0)
    (hvar3 : discreteExp p (fun i => B3 i ^ 2) = v3)
    (hmean5 : discreteExp p B5 = 0)
    (hvar5 : discreteExp p (fun i => B5 i ^ 2) = v5)
    (hmean7 : discreteExp p B7 = 0)
    (hvar7 : discreteExp p (fun i => B7 i ^ 2) = v7)
    (horth : discreteExp p (fun i => B5 i * B7 i) = 0) :
    discreteExp p (fun i => hinge (A + B3 i + (g5 * B5 i + g7 * B7 i))) ≤
      sharpHingeUB A v3 + Real.sqrt (g5 ^ 2 * v5 + g7 ^ 2 * v7) / 2 := by
  have hsub := chaos_hinge_subadditive_discrete hp.1 A B3 (fun i => g5 * B5 i + g7 * B7 i)
  have h1 := sharp_hinge_bound_discrete hp A B3 v3 hmean3 hvar3
  have hmean57 : discreteExp p (fun i => g5 * B5 i + g7 * B7 i) = 0 := by
    rw [discreteExp_add, discreteExp_smul, discreteExp_smul, hmean5, hmean7]
    ring
  have hvar57 : discreteExp p (fun i => (g5 * B5 i + g7 * B7 i) ^ 2) =
      g5 ^ 2 * v5 + g7 ^ 2 * v7 := by
    rw [orthogonal_var_add_discrete B5 B7 g5 g7 horth, hvar5, hvar7]
  have h2 := sharp_hinge_bound_discrete hp 0 (fun i => g5 * B5 i + g7 * B7 i)
    (g5 ^ 2 * v5 + g7 ^ 2 * v7) hmean57 hvar57
  have h2' : discreteExp p (fun i => hinge (g5 * B5 i + g7 * B7 i)) ≤
      Real.sqrt (g5 ^ 2 * v5 + g7 ^ 2 * v7) / 2 := by
    simpa [sharpHingeUB] using h2
  linarith

/-! ## Section 3: Exact Pinsker / Cauchy–Schwarz Direction Theorem & Counterexample (`W61` §1) -/

/-- **Theorem 3a (Exact inequality direction theorem):**
Any upper bound `E[(S - κ)_+] ≤ U` with `U > 0` and `1 - κ B > 0` yields a **lower bound**
`(1 - κ B) / U ≤ z(S; B)` whenever `(1 - κ B) / E[(S - κ)_+] ≤ z(S; B)`. -/
theorem direction_theorem_lower_bound {D U kap B z : ℝ}
    (hD : 0 < D) (hDU : D ≤ U) (hnum : 0 < 1 - kap * B)
    (hz : (1 - kap * B) / D ≤ z) :
    (1 - kap * B) / U ≤ z :=
  le_trans (div_le_div_of_nonneg_left (le_of_lt hnum) hD hDU) hz

/-- **Theorem 3b (Jensen-safe lower bound from Theorem 1a + Theorem 3a):** -/
theorem jensen_safe_lower_bound_discrete {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (A kap B_bud v z : ℝ) (B : Fin n → ℝ)
    (hmean : discreteExp p B = 0)
    (hvar : discreteExp p (fun i => B i ^ 2) = v)
    (hD : 0 < discreteExp p (fun i => hinge (A + B i)))
    (hnum : 0 < 1 - kap * B_bud)
    (hz : (1 - kap * B_bud) / discreteExp p (fun i => hinge (A + B i)) ≤ z) :
    (1 - kap * B_bud) / sharpHingeUB A v ≤ z :=
  direction_theorem_lower_bound hD (sharp_hinge_bound_discrete hp A B v hmean hvar) hnum hz

/-- **Theorem 3c (Exact algebraic identity for sharp 2nd-moment Cauchy–Schwarz `z_CS`):**
`z_CS V κ B = (1 - κ B) / sharpHingeUB (-κ) V` for all `V > 0`. -/
theorem z_CS_eq_div_sharpHingeUB {V kap B : ℝ} (hV : 0 < V) :
    z_CS V kap B = (1 - kap * B) / sharpHingeUB (-kap) V := by
  unfold z_CS sharpHingeUB
  have hsq : (-kap) ^ 2 + V = V + kap ^ 2 := by ring
  rw [hsq]
  have hr : 0 < Real.sqrt (V + kap ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdenom_pos : 0 < Real.sqrt (V + kap ^ 2) - kap := by
    have hlt : |kap| < Real.sqrt (V + kap ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg kap) (by linarith)
    linarith [le_abs_self kap]
  have hprod : (Real.sqrt (V + kap ^ 2) + kap) * (Real.sqrt (V + kap ^ 2) - kap) = V := by
    have h1 : Real.sqrt (V + kap ^ 2) ^ 2 = V + kap ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [h1]
  have hV_ne : V ≠ 0 := ne_of_gt hV
  have hd_ne : -kap + Real.sqrt (V + kap ^ 2) ≠ 0 := by linarith
  field_simp [hV_ne, hd_ne]
  calc (1 - kap * B) * (Real.sqrt (V + kap ^ 2) + kap) * (-kap + Real.sqrt (V + kap ^ 2))
      = (1 - kap * B) * ((Real.sqrt (V + kap ^ 2) + kap) * (Real.sqrt (V + kap ^ 2) - kap)) := by ring
    _ = (1 - kap * B) * V := by rw [hprod]
    _ = V * (1 - kap * B) := by ring

/-- **Theorem 3d (Pinsker / CS at `κ = 0` equals `2 / √I0`):** -/
theorem pinsker_cs_eq_two_div_sqrt {I0 B : ℝ} (hI0 : 0 < I0) :
    z_CS I0 0 B = 2 / Real.sqrt I0 := by
  unfold z_CS
  simp only [zero_mul, sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hs_ne : Real.sqrt I0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hI0)
  have hI0_ne : I0 ≠ 0 := ne_of_gt hI0
  field_simp [hI0_ne, hs_ne]
  rw [Real.sq_sqrt (le_of_lt hI0)]

/-- **Theorem 3e (Bretagnolle–Huber vs Pinsker at `κ = 0`):**
`√(2 / I0) ≤ 2 / √I0` for all `I0 > 0`. -/
theorem bretagnolle_huber_le_pinsker {I0 : ℝ} (hI0 : 0 < I0) :
    Real.sqrt (2 / I0) ≤ 2 / Real.sqrt I0 := by
  have hrhs_nn : 0 ≤ 2 / Real.sqrt I0 := div_nonneg (by norm_num) (Real.sqrt_nonneg I0)
  have hsq : 2 / I0 ≤ (2 / Real.sqrt I0) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hI0)]
    have h4 : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
    exact div_le_div_of_nonneg_right h4 (le_of_lt hI0)
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq⟩

/-- **Theorem 3f (Sharp 2nd-moment Cauchy–Schwarz yields a lower bound on `z(S; B)`):** -/
theorem sharp_cs_lower_bound_discrete {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (S : Fin n → ℝ) (V kap B z : ℝ)
    (hmean : discreteExp p S = 0)
    (hvar : discreteExp p (fun i => S i ^ 2) = V)
    (hV : 0 < V)
    (hD : 0 < discreteExp p (fun i => hinge ((-kap) + S i)))
    (hnum : 0 < 1 - kap * B)
    (hz : (1 - kap * B) / discreteExp p (fun i => hinge ((-kap) + S i)) ≤ z) :
    z_CS V kap B ≤ z := by
  rw [z_CS_eq_div_sharpHingeUB hV]
  exact jensen_safe_lower_bound_discrete hp (-kap) kap B V z S hmean hvar hD hnum hz

/-- **Theorem 3g (Exact 2-point counterexample, `W61` §1.3):**
Take `S = +2` w.p. `1/2` and `S = -2` w.p. `1/2`. Then `E[S] = 0`, `E[S_+] = 1`,
and for **every** contract `F ≥ 0` with `E[F] ≤ B`, `E[F · S] ≤ 2 B`. When `B < 1/2`,
`E[F · S] < 1`, so no budget-feasible contract achieves `E[F · S] ≥ 1`. -/
theorem twoPoint_counterexample_mean :
    twoPointExp (1 / 2) (2 : ℝ) (-2) = 0 := by
  unfold twoPointExp; ring

theorem twoPoint_counterexample_hinge :
    twoPointExp (1 / 2) (hinge 2) (hinge (-2)) = 1 := by
  unfold twoPointExp hinge
  norm_num

theorem twoPoint_counterexample_ub {f_pos f_neg B : ℝ}
    (_hf_pos : 0 ≤ f_pos) (hf_neg : 0 ≤ f_neg)
    (hbud : twoPointExp (1 / 2) f_pos f_neg ≤ B) :
    twoPointExp (1 / 2) (f_pos * 2) (f_neg * (-2)) ≤ 2 * B := by
  unfold twoPointExp at *
  linarith

theorem twoPoint_counterexample_infeasible {f_pos f_neg B : ℝ}
    (hf_pos : 0 ≤ f_pos) (hf_neg : 0 ≤ f_neg)
    (hbud : twoPointExp (1 / 2) f_pos f_neg ≤ B)
    (hB : B < 1 / 2) :
    twoPointExp (1 / 2) (f_pos * 2) (f_neg * (-2)) < 1 := by
  have hub := twoPoint_counterexample_ub hf_pos hf_neg hbud
  linarith

/-- **Theorem 3h (General `ess sup S < 1 / B` infeasibility, `Fin n` discrete law):**
Whenever `S i ≤ M` everywhere with `M < 1 / B` and `B > 0`, every nonnegative contract
`F` with `E[F] ≤ B` satisfies `E[F · S] ≤ M * B < 1`. -/
theorem discrete_essSup_lt_inv_B_infeasible {n : ℕ} {p : Fin n → ℝ} (hp : IsProbWeights p)
    (F S : Fin n → ℝ) (B M : ℝ)
    (hB : 0 < B)
    (hF : ∀ i, 0 ≤ F i)
    (hS : ∀ i, S i ≤ M)
    (hbud : discreteExp p F ≤ B)
    (hM : M < 1 / B) :
    discreteExp p (fun i => F i * S i) < 1 := by
  have h1 : discreteExp p (fun i => F i * S i) ≤ discreteExp p (fun i => M * F i) :=
    discreteExp_mono hp.1 fun i => by
      have := mul_le_mul_of_nonneg_left (hS i) (hF i)
      linarith
  have h2 : discreteExp p (fun i => M * F i) = M * discreteExp p F :=
    discreteExp_smul p F M
  have h3 : M * discreteExp p F ≤ (1 / B) * discreteExp p F :=
    mul_le_mul_of_nonneg_right (le_of_lt hM) (discreteExp_nonneg hp.1 hF)
  have h4 : (1 / B) * discreteExp p F ≤ (1 / B) * B :=
    mul_le_mul_of_nonneg_left hbud (div_nonneg zero_le_one (le_of_lt hB))
  have h5 : (1 / B) * B = 1 := one_div_mul_cancel (ne_of_gt hB)
  have hstrict : M * discreteExp p F < 1 := by
    by_cases hEF : discreteExp p F = 0
    · rw [hEF, mul_zero]; norm_num
    · have hEF_pos : 0 < discreteExp p F :=
        lt_of_le_of_ne (discreteExp_nonneg hp.1 hF) (Ne.symm hEF)
      have hlt : M * discreteExp p F < (1 / B) * discreteExp p F :=
        mul_lt_mul_of_pos_right hM hEF_pos
      linarith
  linarith

/-! ## Section 4: Concrete Semantic Witnesses -/

/-- Exact rational budget constant at Witness 5 (`v = 0.20`):
`B(v) = 0.06967686299731171 < 1/2`. -/
def B_witness5_q : ℚ := 6967686299731171 / 100000000000000000

theorem witness5_B_lt_half_q : B_witness5_q < 1 / 2 := by
  unfold B_witness5_q; norm_num

/-- Concrete Witness 5 instantiation of the 2-point counterexample (`2 * B(v) < 1`). -/
theorem witness5_twoPoint_infeasible {f_pos f_neg : ℝ}
    (hf_pos : 0 ≤ f_pos) (hf_neg : 0 ≤ f_neg)
    (hbud : twoPointExp (1 / 2) f_pos f_neg ≤ (B_witness5_q : ℝ)) :
    twoPointExp (1 / 2) (f_pos * 2) (f_neg * (-2)) < 1 := by
  have hB : (B_witness5_q : ℝ) < 1 / 2 := by
    unfold B_witness5_q; norm_num
  exact twoPoint_counterexample_infeasible hf_pos hf_neg hbud hB

/-- Concrete semantic witness for symmetric 2-point sharpness at `A = 0, v = 4`:
`E[(±2)_+] = 1 = sharpHingeUB 0 4`. -/
theorem witness_sharp_hinge_symm_v4 :
    twoPointExp (1 / 2) (hinge (0 + Real.sqrt 4)) (hinge (0 + (-Real.sqrt 4))) =
      sharpHingeUB 0 4 ∧
    sharpHingeUB 0 4 = 1 := by
  refine ⟨sharp_hinge_two_point_symm_eq (by norm_num), ?_⟩
  unfold sharpHingeUB
  norm_num

/-- Concrete semantic witness showing strict wrong-way Jensen gap at `A = 0`, `B = ±2`:
dropping `B` shrinks `E[(A + B)_+]` from `1` to `0`. -/
theorem witness_wrong_way_jensen_strict :
    hinge 0 < twoPointExp (1 / 2) (hinge (0 + 2)) (hinge (0 + (-2))) := by
  unfold twoPointExp hinge
  norm_num

/-- Concrete semantic witness showing strict Wiener-chaos subadditivity gap:
at `A = 0, B3 = -1, B57 = 1`, `(A + B3 + B57)_+ = 0 < 1 = (A + B3)_+ + (B57)_+`. -/
theorem witness_chaos_subadd_strict :
    hinge (0 + (-1) + 1) < hinge (0 + (-1)) + hinge 1 := by
  unfold hinge
  norm_num

end FullChaosJensen
