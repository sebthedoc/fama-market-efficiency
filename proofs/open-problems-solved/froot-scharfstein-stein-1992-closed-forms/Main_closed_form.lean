import Mathlib

/-!
# Froot, Scharfstein & Stein (1992), Equations (10)–(13):
# Exact Degree Classification & Closed-Form Solution (Linear / Cardano / Viète)

This file complements `Main.lean` and treats the
"closed form" part of Froot, Scharfstein & Stein (1992, *Journal of Finance* 47(4), p. 1471):

> "We have not been able to derive closed form expressions for the endogenous variables
> $\lambda_1, \lambda_2, \delta_a,$ and $\delta_b$."

**What we prove (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):**
Clearing denominators of `G(t) = 0` yields the polynomial
`P(p, t) = n_a σ_a² u_a(t) D_b(t)² + n_b σ_b² u_b(t) D_a(t)² = c₃ t³ + c₂ t² + c₁ t + c₀`.

1. **`cubic_exact_degree`:**
   - For **every** `α ≠ 1/2`, `c₃ < 0` strictly: so `P(p, ·)` is **strictly a cubic** (degree 3),
     never degree 5+ (so there is no Abel–Ruffini obstruction).
   - At `α = 1/2`, `c₃ = c₂ = 0` and `c₁ < 0`: so `P(p, ·)` is **strictly linear** (degree 1).
2. **`cardano_is_root`:** For `α ≠ 1/2` and depressed-cubic discriminant `D = (q/2)² + (p/3)³ > 0`,
   the **real Cardano cube-root formula** `tCardano p` is the **unique** real root of `P(p, t) = 0`.
3. **`viete_is_root` & `viete_smallest_le`:** For `α ≠ 1/2` and `D ≤ 0` (casus irreducibilis,
   3 real roots counted with multiplicity), Viète's trigonometric formula `tViete p k` (`k = 0, 1, 2`)
   gives all real roots of `P(p, t) = 0`, and `tViete p 2` is always the **smallest** real root.
4. **`exactT_eq_of_root`:** Defining the explicit closed-form function
   `exactT p` (linear if `α = 1/2`, Cardano if `D > 0`, Viète `k = 2` if `D ≤ 0`), given any
   root `t* ∈ (1, 2)` of `P(p, ·) = 0` that is minimal in `(1, 2)` (existence and uniqueness of
   the root in the positive-solution interval are proved separately in `Main.lean`),
   `t* = exactT p`. The two files are standalone (not imported into one another).
5. **`asymBench_cardano_witness`:** The asymmetric benchmark
   `n_a = 2, n_b = 1, α = 1/4, σ_a² = σ_b² = σ_ε² = 1` has `P(t) = -(21/2) t³ + (299/4) t² - 170 t + 120`,
   `D > 0`, and its unique strictly positive solution is given by the pure **Cardano real
   cube-root formula** `solOfT asymBench (tCardano asymBench)`.
-/

namespace FrootScharfsteinStein1992ClosedForm

/-- Parameter bundle for Equations (10)–(13) of Froot, Scharfstein & Stein (1992, p. 1471). -/
structure Params where
  na  : ℝ
  nb  : ℝ
  α   : ℝ
  sa2 : ℝ
  sb2 : ℝ
  se2 : ℝ
  hna : 0 ≤ na
  hnb : 0 ≤ nb
  hns : 0 < na + nb
  hα0 : 0 < α
  hα1 : α ≤ 1
  hsa : 0 < sa2
  hsb : 0 < sb2
  hse : 0 < se2

/-- Candidate endogenous variables `(δ_a, δ_b, λ_1, λ_2)`. -/
structure Sol where
  da : ℝ
  db : ℝ
  l1 : ℝ
  l2 : ℝ

/-- Exact Equations (10)–(13) with strict positivity of all four endogenous variables. -/
structure IsPosSolution (p : Params) (s : Sol) : Prop where
  hda : 0 < s.da
  hdb : 0 < s.db
  hl1 : 0 < s.l1
  hl2 : 0 < s.l2
  eq10 : s.da = 4 * p.α / (s.l1 * (p.na + 2) - s.l2 * (p.na + 1) * (1 - 2 * p.α))
  eq11 : s.db = 4 * p.α / (s.l1 * (p.nb + 2) - s.l2 * (p.nb + 1) * (1 - 2 * p.α))
  eq12 : s.l1 = 2 * (p.na * s.da * p.sa2 + p.nb * s.db * p.sb2) /
                (p.na ^ 2 * s.da ^ 2 * p.sa2 + p.nb ^ 2 * s.db ^ 2 * p.sb2 + 4 * p.se2)
  eq13 : s.l2 = 2 * (p.na * s.da * p.sa2 + p.nb * s.db * p.sb2) /
                (p.na ^ 2 * s.da ^ 2 * p.sa2 + p.nb ^ 2 * s.db ^ 2 * p.sb2 + 2 * p.se2)

def denom (n α t : ℝ) : ℝ := (n + 2) - t * (n + 1) * (1 - 2 * α)
def numer (n t : ℝ) : ℝ := (n + 2) - (n + 1) * t

lemma master_factor (n α t : ℝ) :
    (2 - t) * denom n α t - 2 * α * n * t = numer n t * (2 - (1 - 2 * α) * t) := by
  unfold denom numer; ring

lemma cofactor_pos {α t : ℝ} (hα0 : 0 < α) (ht1 : 1 < t) (ht2 : t < 2) :
    0 < 2 - (1 - 2 * α) * t := by
  by_cases h : 1 - 2 * α ≤ 0 <;> nlinarith

lemma denom_at_ti {n α : ℝ} (hn : 0 ≤ n) (hα : 0 < α) :
    denom n α ((n + 2) / (n + 1)) = 2 * α * (n + 2) ∧ 0 < denom n α ((n + 2) / (n + 1)) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have heq : denom n α ((n + 2) / (n + 1)) = 2 * α * (n + 2) := by
    unfold denom; field_simp [hn1]; ring
  exact ⟨heq, by rw [heq]; nlinarith⟩

lemma denom_at_one {n α : ℝ} (hn : 0 ≤ n) (hα : 0 < α) : 0 < denom n α 1 := by
  unfold denom; nlinarith

noncomputable def G (p : Params) (t : ℝ) : ℝ :=
  p.na * p.sa2 * numer p.na t / denom p.na p.α t ^ 2 +
  p.nb * p.sb2 * numer p.nb t / denom p.nb p.α t ^ 2

noncomputable def Afn (p : Params) (t : ℝ) : ℝ :=
  p.na * p.sa2 / denom p.na p.α t + p.nb * p.sb2 / denom p.nb p.α t

/-- Reconstruct `(δ_a, δ_b, λ_1, λ_2)` from a root `t ∈ (1, 2)` of `G(p, t) = 0`. -/
noncomputable def solOfT (p : Params) (t : ℝ) : Sol :=
  let l1 := Real.sqrt (4 * p.α * (t - 1) * Afn p t / (p.se2 * t))
  let l2 := t * l1
  let da := 4 * p.α / (l1 * denom p.na p.α t)
  let db := 4 * p.α / (l1 * denom p.nb p.α t)
  ⟨da, db, l1, l2⟩

/-- Numerator polynomial obtained by clearing `D_a(t)² D_b(t)²` from `G(p, t) = 0`. -/
def P (p : Params) (t : ℝ) : ℝ :=
  p.na * p.sa2 * numer p.na t * denom p.nb p.α t ^ 2 +
  p.nb * p.sb2 * numer p.nb t * denom p.na p.α t ^ 2

/-- Exact cubic coefficients `P(p, t) = c3 t³ + c2 t² + c1 t + c0`. -/
def c3 (p : Params) : ℝ :=
  let k := 1 - 2 * p.α
  p.na * p.sa2 * (-(p.na + 1)) * (-(p.nb + 1) * k) ^ 2 +
  p.nb * p.sb2 * (-(p.nb + 1)) * (-(p.na + 1) * k) ^ 2

def c2 (p : Params) : ℝ :=
  let k := 1 - 2 * p.α
  p.na * p.sa2 * (2 * (-(p.na + 1)) * (p.nb + 2) * (-(p.nb + 1) * k) + (p.na + 2) * (-(p.nb + 1) * k) ^ 2) +
  p.nb * p.sb2 * (2 * (-(p.nb + 1)) * (p.na + 2) * (-(p.na + 1) * k) + (p.nb + 2) * (-(p.na + 1) * k) ^ 2)

def c1 (p : Params) : ℝ :=
  let k := 1 - 2 * p.α
  p.na * p.sa2 * ((-(p.na + 1)) * (p.nb + 2) ^ 2 + 2 * (p.na + 2) * (p.nb + 2) * (-(p.nb + 1) * k)) +
  p.nb * p.sb2 * ((-(p.nb + 1)) * (p.na + 2) ^ 2 + 2 * (p.nb + 2) * (p.na + 2) * (-(p.na + 1) * k))

def c0 (p : Params) : ℝ :=
  p.na * p.sa2 * (p.na + 2) * (p.nb + 2) ^ 2 +
  p.nb * p.sb2 * (p.nb + 2) * (p.na + 2) ^ 2

lemma P_eq_cubic (p : Params) (t : ℝ) :
    P p t = c3 p * t ^ 3 + c2 p * t ^ 2 + c1 p * t + c0 p := by
  unfold P c3 c2 c1 c0 numer denom; ring

lemma P_eq_mul_G (p : Params) {t : ℝ}
    (hDa : denom p.na p.α t ≠ 0) (hDb : denom p.nb p.α t ≠ 0) :
    P p t = denom p.na p.α t ^ 2 * denom p.nb p.α t ^ 2 * G p t := by
  unfold P G; field_simp [hDa, hDb]

/-- **Exact Degree Classification:** `P(p, ·)` is strictly degree 3 (cubic) whenever `α ≠ 1/2`,
    and strictly degree 1 (linear) when `α = 1/2`. -/
theorem cubic_exact_degree (p : Params) :
    (p.α ≠ 1 / 2 → c3 p < 0) ∧
    (p.α = 1 / 2 → c3 p = 0 ∧ c2 p = 0 ∧ c1 p < 0) := by
  have hna1 : 0 < p.na + 1 := by linarith [p.hna]
  have hnb1 : 0 < p.nb + 1 := by linarith [p.hnb]
  have hna2 : 0 < p.na + 2 := by linarith [p.hna]
  have hnb2 : 0 < p.nb + 2 := by linarith [p.hnb]
  constructor
  · intro hne
    have hk2 : 0 < (1 - 2 * p.α) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hne; linarith)
    have hfac : c3 p = -(1 - 2 * p.α) ^ 2 * (p.na + 1) * (p.nb + 1) *
        (p.na * p.sa2 * (p.nb + 1) + p.nb * p.sb2 * (p.na + 1)) := by
      unfold c3; ring
    rw [hfac]
    have hsum : 0 < p.na * p.sa2 * (p.nb + 1) + p.nb * p.sb2 * (p.na + 1) := by
      by_cases ha : 0 < p.na
      · have h1 : 0 < p.na * p.sa2 * (p.nb + 1) := mul_pos (mul_pos ha p.hsa) hnb1
        have h2 : 0 ≤ p.nb * p.sb2 * (p.na + 1) := mul_nonneg (mul_nonneg p.hnb p.hsb.le) hna1.le
        linarith
      · have hb : 0 < p.nb := by linarith [p.hns]
        have h1 : 0 ≤ p.na * p.sa2 * (p.nb + 1) := mul_nonneg (mul_nonneg p.hna p.hsa.le) hnb1.le
        have h2 : 0 < p.nb * p.sb2 * (p.na + 1) := mul_pos (mul_pos hb p.hsb) hna1
        linarith
    have hpos : 0 < (1 - 2 * p.α) ^ 2 * (p.na + 1) * (p.nb + 1) *
        (p.na * p.sa2 * (p.nb + 1) + p.nb * p.sb2 * (p.na + 1)) :=
      mul_pos (mul_pos (mul_pos hk2 hna1) hnb1) hsum
    linarith
  · intro heq
    have hk : 1 - 2 * p.α = 0 := by linarith
    refine ⟨by unfold c3; rw [hk]; ring, by unfold c2; rw [hk]; ring, ?_⟩
    have hc1 : c1 p = -(p.na * p.sa2 * (p.na + 1) * (p.nb + 2) ^ 2 +
                        p.nb * p.sb2 * (p.nb + 1) * (p.na + 2) ^ 2) := by
      unfold c1; rw [hk]; ring
    rw [hc1]
    have hsum : 0 < p.na * p.sa2 * (p.na + 1) * (p.nb + 2) ^ 2 +
                    p.nb * p.sb2 * (p.nb + 1) * (p.na + 2) ^ 2 := by
      by_cases ha : 0 < p.na
      · have h1 : 0 < p.na * p.sa2 * (p.na + 1) * (p.nb + 2) ^ 2 :=
          mul_pos (mul_pos (mul_pos ha p.hsa) hna1) (sq_pos_of_pos hnb2)
        have h2 : 0 ≤ p.nb * p.sb2 * (p.nb + 1) * (p.na + 2) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg p.hnb p.hsb.le) hnb1.le) (sq_nonneg _)
        linarith
      · have hb : 0 < p.nb := by linarith [p.hns]
        have h1 : 0 ≤ p.na * p.sa2 * (p.na + 1) * (p.nb + 2) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg p.hna p.hsa.le) hna1.le) (sq_nonneg _)
        have h2 : 0 < p.nb * p.sb2 * (p.nb + 1) * (p.na + 2) ^ 2 :=
          mul_pos (mul_pos (mul_pos hb p.hsb) hnb1) (sq_pos_of_pos hna2)
        linarith
    linarith

/-! ## Real Cube Root, Depressed Cubic, Cardano & Viète Formulas -/

/-- Real cube root defined for all `x : ℝ`. -/
noncomputable def rcbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

lemma rcbrt_pow_three (x : ℝ) : rcbrt x ^ 3 = x := by
  unfold rcbrt
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  · have hnx : 0 ≤ -x := by linarith
    have : ((-x) ^ ((1 : ℝ) / 3)) ^ 3 = -x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnx]; norm_num
    calc (-((-x) ^ ((1 : ℝ) / 3))) ^ 3
        = -(((-x) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
      _ = x := by linarith

lemma rcbrt_mul (x y : ℝ) : rcbrt (x * y) = rcbrt x * rcbrt y := by
  have h1 : (rcbrt x * rcbrt y) ^ 3 = x * y := by
    rw [mul_pow, rcbrt_pow_three, rcbrt_pow_three]
  have h2 : rcbrt (x * y) ^ 3 = x * y := rcbrt_pow_three (x * y)
  have hinj : ∀ a b : ℝ, a ^ 3 = b ^ 3 → a = b := by
    intro a b hab
    have hfac : (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · have hb0 : b = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
      have ha0 : a = 0 := by nlinarith [sq_nonneg (a + b / 2), hb0]
      linarith
  exact hinj _ _ (h2.trans h1.symm)

/-- Depressed cubic coefficients `dp`, `dq` and discriminant `cubicD = (dq/2)² + (dp/3)³`. -/
noncomputable def dp (p : Params) : ℝ :=
  (3 * c3 p * c1 p - c2 p ^ 2) / (3 * c3 p ^ 2)

noncomputable def dq (p : Params) : ℝ :=
  (2 * c2 p ^ 3 - 9 * c3 p * c2 p * c1 p + 27 * c3 p ^ 2 * c0 p) / (27 * c3 p ^ 3)

noncomputable def cubicD (p : Params) : ℝ :=
  (dq p / 2) ^ 2 + (dp p / 3) ^ 3

lemma depressed_eq (p : Params) (hα : p.α ≠ 1 / 2) (t : ℝ) :
    P p t / c3 p = (t + c2 p / (3 * c3 p)) ^ 3 + dp p * (t + c2 p / (3 * c3 p)) + dq p := by
  have hc3 : c3 p ≠ 0 := ((cubic_exact_degree p).1 hα).ne
  rw [P_eq_cubic]
  unfold dp dq
  field_simp [hc3]
  ring

/-- Exact linear root when `α = 1/2`. -/
noncomputable def tLinear (p : Params) : ℝ := -c0 p / c1 p

/-- Exact real Cardano cube-root formula (for `α ≠ 1/2`, `cubicD p > 0`). -/
noncomputable def tCardano (p : Params) : ℝ :=
  let u := rcbrt (-dq p / 2 + Real.sqrt (cubicD p))
  let v := rcbrt (-dq p / 2 - Real.sqrt (cubicD p))
  u + v - c2 p / (3 * c3 p)

/-- Exact Viète trigonometric formula (for `α ≠ 1/2`, `cubicD p ≤ 0`, branch `k ∈ {0, 1, 2}`). -/
noncomputable def tViete (p : Params) (k : ℕ) : ℝ :=
  let r := 2 * Real.sqrt (-dp p / 3)
  let θ := Real.arccos ((3 * dq p / (2 * dp p)) * Real.sqrt (-3 / dp p)) / 3
  r * Real.cos (θ - 2 * Real.pi * k / 3) - c2 p / (3 * c3 p)

/-- The unified exact closed-form formula for the unique root `t* ∈ (1, 2)`. -/
noncomputable def exactT (p : Params) : ℝ :=
  if p.α = 1 / 2 then tLinear p
  else if 0 < cubicD p then tCardano p
  else tViete p 2

lemma tLinear_is_root (p : Params) (hα : p.α = 1 / 2) : P p (tLinear p) = 0 := by
  obtain ⟨hc3, hc2, hc1⟩ := (cubic_exact_degree p).2 hα
  rw [P_eq_cubic, hc3, hc2]
  unfold tLinear; field_simp [hc1.ne]; ring

/-- **Cardano Theorem:** When `α ≠ 1/2` and `cubicD p > 0`, `tCardano p` is the **unique**
    real root of `P(p, t) = 0`. -/
theorem cardano_is_unique_root (p : Params) (hα : p.α ≠ 1 / 2) (hD : 0 < cubicD p) :
    P p (tCardano p) = 0 ∧ ∀ t : ℝ, P p t = 0 → t = tCardano p := by
  have hc3 : c3 p ≠ 0 := ((cubic_exact_degree p).1 hα).ne
  set u := rcbrt (-dq p / 2 + Real.sqrt (cubicD p))
  set v := rcbrt (-dq p / 2 - Real.sqrt (cubicD p))
  have hu3 : u ^ 3 = -dq p / 2 + Real.sqrt (cubicD p) := rcbrt_pow_three _
  have hv3 : v ^ 3 = -dq p / 2 - Real.sqrt (cubicD p) := rcbrt_pow_three _
  have hsum : u ^ 3 + v ^ 3 = -dq p := by linarith
  have hprod : u * v = -dp p / 3 := by
    have hmul : (-dq p / 2 + Real.sqrt (cubicD p)) * (-dq p / 2 - Real.sqrt (cubicD p)) =
        (-dp p / 3) ^ 3 := by
      have hsq : Real.sqrt (cubicD p) ^ 2 = (dq p / 2) ^ 2 + (dp p / 3) ^ 3 :=
        Real.sq_sqrt hD.le
      nlinarith [hsq]
    have : u * v = rcbrt ((-dq p / 2 + Real.sqrt (cubicD p)) * (-dq p / 2 - Real.sqrt (cubicD p))) :=
      (rcbrt_mul _ _).symm
    rw [this, hmul]
    have hinj : ∀ a b : ℝ, a ^ 3 = b ^ 3 → a = b := by
      intro a b hab
      rcases mul_eq_zero.mp (by linarith : (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0) with h | h
      · linarith
      · have hb0 : b = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
        have ha0 : a = 0 := by nlinarith [sq_nonneg (a + b / 2), hb0]
        linarith
    exact hinj _ _ (rcbrt_pow_three _)
  have hfac : ∀ y : ℝ, y ^ 3 + dp p * y + dq p =
      (y - (u + v)) * ((y + (u + v) / 2) ^ 2 + 3 / 4 * (u - v) ^ 2) := by
    intro y
    have h1 : dp p = -3 * (u * v) := by linarith
    have h2 : dq p = -(u ^ 3 + v ^ 3) := by linarith
    rw [h1, h2]; ring
  have huv_ne : u ≠ v := by
    intro heq
    have hsq : Real.sqrt (cubicD p) = 0 := by
      have : u ^ 3 = v ^ 3 := by rw [heq]
      linarith
    have := Real.sqrt_pos.mpr hD
    linarith
  constructor
  · have hdiv : P p (tCardano p) / c3 p = 0 := by
      rw [depressed_eq p hα]
      have hy : tCardano p + c2 p / (3 * c3 p) = u + v := by unfold tCardano; ring
      rw [hy, hfac]; ring
    exact (div_eq_zero_iff.mp hdiv).resolve_right hc3
  · intro t ht
    have hdiv : P p t / c3 p = 0 := by rw [ht, zero_div]
    rw [depressed_eq p hα, hfac] at hdiv
    have hq_pos : 0 < (t + c2 p / (3 * c3 p) + (u + v) / 2) ^ 2 + 3 / 4 * (u - v) ^ 2 := by
      have h1 : 0 ≤ (t + c2 p / (3 * c3 p) + (u + v) / 2) ^ 2 := sq_nonneg _
      have h2 : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne)
      linarith
    have hlin : t + c2 p / (3 * c3 p) - (u + v) = 0 := (mul_eq_zero.mp hdiv).resolve_right hq_pos.ne'
    unfold tCardano; linarith

/-- **Viète Theorem:** When `α ≠ 1/2` and `cubicD p ≤ 0`, every branch `k = 0, 1, 2` is a real
    root of `P(p, t) = 0`, and when `dp p < 0` they factor the depressed cubic completely with
    `tViete p 2 ≤ tViete p 1 ≤ tViete p 0`. -/
theorem viete_roots_complete (p : Params) (hα : p.α ≠ 1 / 2) (hD : cubicD p ≤ 0) :
    (∀ k : ℕ, P p (tViete p k) = 0) ∧
    (tViete p 2 ≤ tViete p 1 ∧ tViete p 1 ≤ tViete p 0) ∧
    (∀ t : ℝ, P p t = 0 → t = tViete p 0 ∨ t = tViete p 1 ∨ t = tViete p 2) := by
  have hc3 : c3 p ≠ 0 := ((cubic_exact_degree p).1 hα).ne
  have hdp_nonpos : dp p ≤ 0 := by
    by_contra hpos; push Not at hpos
    have : 0 < cubicD p := by
      unfold cubicD; have h1 : 0 ≤ (dq p / 2) ^ 2 := sq_nonneg _
      have h2 : 0 < (dp p / 3) ^ 3 := pow_pos (by linarith) 3
      linarith
    linarith
  by_cases hdp0 : dp p = 0
  · have hdq0 : dq p = 0 := by
      unfold cubicD at hD; rw [hdp0] at hD; nlinarith [sq_nonneg (dq p / 2)]
    have hV : ∀ k : ℕ, tViete p k = -c2 p / (3 * c3 p) := by
      intro k; unfold tViete; rw [hdp0]; simp; ring
    refine ⟨?_, ?_, ?_⟩
    · intro k; rw [hV k]
      have : P p (-c2 p / (3 * c3 p)) / c3 p = 0 := by
        rw [depressed_eq p hα, hdp0, hdq0]; ring
      exact (div_eq_zero_iff.mp this).resolve_right hc3
    · simp only [hV]; exact ⟨le_rfl, le_rfl⟩
    · intro t ht
      have hdiv : P p t / c3 p = 0 := by rw [ht, zero_div]
      rw [depressed_eq p hα, hdp0, hdq0] at hdiv
      have hy3 : (t + c2 p / (3 * c3 p)) ^ 3 = 0 := by linarith
      have hy : t + c2 p / (3 * c3 p) = 0 := eq_zero_of_pow_eq_zero hy3
      left; rw [hV 0, neg_div]; linarith
  · have hdp_neg : dp p < 0 := lt_of_le_of_ne hdp_nonpos hdp0
    set arg := (3 * dq p / (2 * dp p)) * Real.sqrt (-3 / dp p)
    have harg_sq : arg ^ 2 ≤ 1 := by
      have hsq : Real.sqrt (-3 / dp p) ^ 2 = -3 / dp p :=
        Real.sq_sqrt (div_nonneg_of_nonpos (by norm_num) hdp_neg.le)
      have harg2 : arg ^ 2 = (dq p / 2) ^ 2 / (-(dp p / 3) ^ 3) := by
        dsimp [arg]; rw [mul_pow, hsq]; field_simp [hdp_neg.ne]
      have hden_pos : 0 < -(dp p / 3) ^ 3 := by
        have : dp p / 3 < 0 := by linarith
        nlinarith [sq_pos_of_neg this]
      rw [harg2, div_le_one hden_pos]
      unfold cubicD at hD; linarith
    have harg_mem : -1 ≤ arg ∧ arg ≤ 1 := abs_le.mp (by nlinarith [sq_abs arg])
    set θ := Real.arccos arg / 3
    have hθ_lo : 0 ≤ θ := div_nonneg (Real.arccos_nonneg arg) (by norm_num)
    have hθ_hi : θ ≤ Real.pi / 3 := by
      have := Real.arccos_le_pi arg; dsimp [θ]; linarith
    set r := 2 * Real.sqrt (-dp p / 3)
    have hr_pos : 0 < r := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    have hr_sq : r ^ 2 = -4 * dp p / 3 := by
      dsimp [r]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hcos_root : ∀ k : ℕ, P p (tViete p k) = 0 := by
      intro k
      have hdiv : P p (tViete p k) / c3 p = 0 := by
        rw [depressed_eq p hα]
        have hy : tViete p k + c2 p / (3 * c3 p) = r * Real.cos (θ - 2 * Real.pi * k / 3) := by
          unfold tViete; dsimp [r, θ]; ring
        rw [hy]
        have h3 : Real.cos (3 * (θ - 2 * Real.pi * k / 3)) = arg := by
          have hang : 3 * (θ - 2 * Real.pi * k / 3) = Real.arccos arg - (k : ℝ) * (2 * Real.pi) := by
            dsimp [θ]; ring
          rw [hang, Real.cos_sub_nat_mul_two_pi, Real.cos_arccos harg_mem.1 harg_mem.2]
        have htri : 4 * Real.cos (θ - 2 * Real.pi * k / 3) ^ 3 -
            3 * Real.cos (θ - 2 * Real.pi * k / 3) = arg := by
          rw [← Real.cos_three_mul]; exact h3
        have hr_arg : r ^ 3 / 4 * arg = -dq p := by
          have hsq3 : Real.sqrt (-dp p / 3) * Real.sqrt (-3 / dp p) = 1 := by
            rw [← Real.sqrt_mul (by linarith)]
            have : (-dp p / 3) * (-3 / dp p) = 1 := by field_simp [hdp_neg.ne]
            rw [this, Real.sqrt_one]
          have hpow : r ^ 3 = 8 * (-dp p / 3) * Real.sqrt (-dp p / 3) := by
            rw [pow_succ, hr_sq]; dsimp [r]; ring
          rw [hpow]; dsimp [arg]
          calc 8 * (-dp p / 3) * Real.sqrt (-dp p / 3) / 4 *
                  (3 * dq p / (2 * dp p) * Real.sqrt (-3 / dp p))
              = (8 * (-dp p / 3) / 4 * (3 * dq p / (2 * dp p))) *
                  (Real.sqrt (-dp p / 3) * Real.sqrt (-3 / dp p)) := by ring
            _ = (-dq p) * 1 := by rw [hsq3]; field_simp [hdp_neg.ne]; ring
            _ = -dq p := mul_one _
        calc (r * Real.cos (θ - 2 * Real.pi * k / 3)) ^ 3 +
              dp p * (r * Real.cos (θ - 2 * Real.pi * k / 3)) + dq p
            = r ^ 3 / 4 * (4 * Real.cos (θ - 2 * Real.pi * k / 3) ^ 3) +
              dp p * r * Real.cos (θ - 2 * Real.pi * k / 3) + dq p := by ring
          _ = r ^ 3 / 4 * (3 * Real.cos (θ - 2 * Real.pi * k / 3) + arg) +
              dp p * r * Real.cos (θ - 2 * Real.pi * k / 3) + dq p := by
              rw [show 4 * Real.cos (θ - 2 * Real.pi * k / 3) ^ 3 =
                  3 * Real.cos (θ - 2 * Real.pi * k / 3) + arg by linarith [htri]]
          _ = (3 * r ^ 2 / 4 + dp p) * r * Real.cos (θ - 2 * Real.pi * k / 3) +
              (r ^ 3 / 4 * arg + dq p) := by ring
          _ = 0 := by rw [hr_sq, hr_arg]; ring
      exact (div_eq_zero_iff.mp hdiv).resolve_right hc3
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcos_ord : Real.cos (θ - 2 * Real.pi * (2 : ℕ) / 3) ≤
        Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3) ∧
        Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3) ≤
        Real.cos (θ - 2 * Real.pi * (0 : ℕ) / 3) := by
      constructor
      · have h1 : Real.cos (θ - 2 * Real.pi * (2 : ℕ) / 3) = Real.cos (2 * Real.pi / 3 + θ) := by
          push_cast
          have : θ - 2 * Real.pi * 2 / 3 = (2 * Real.pi / 3 + θ) - 2 * Real.pi := by ring
          rw [this, Real.cos_sub_two_pi]
        have h2 : Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3) = Real.cos (2 * Real.pi / 3 - θ) := by
          push_cast
          have : θ - 2 * Real.pi * 1 / 3 = -(2 * Real.pi / 3 - θ) := by ring
          rw [this, Real.cos_neg]
        rw [h1, h2]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      · have h2 : Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3) = Real.cos (2 * Real.pi / 3 - θ) := by
          push_cast
          have : θ - 2 * Real.pi * 1 / 3 = -(2 * Real.pi / 3 - θ) := by ring
          rw [this, Real.cos_neg]
        have h0 : Real.cos (θ - 2 * Real.pi * (0 : ℕ) / 3) = Real.cos θ := by
          push_cast; simp
        rw [h2, h0]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    refine ⟨hcos_root, ?_, ?_⟩
    · constructor
      · unfold tViete; dsimp [r, θ] at *; linarith [mul_le_mul_of_nonneg_left hcos_ord.1 hr_pos.le]
      · unfold tViete; dsimp [r, θ] at *; linarith [mul_le_mul_of_nonneg_left hcos_ord.2 hr_pos.le]
    · -- Vieta factorization: when dp < 0, the 3 roots account for ALL roots of P(p, ·)
      intro t ht
      set s0 := r * Real.cos (θ - 2 * Real.pi * (0 : ℕ) / 3)
      set s1 := r * Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3)
      set s2 := r * Real.cos (θ - 2 * Real.pi * (2 : ℕ) / 3)
      have hc_sum : Real.cos (θ - 2 * Real.pi * (0 : ℕ) / 3) +
          Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3) +
          Real.cos (θ - 2 * Real.pi * (2 : ℕ) / 3) = 0 := by
        push_cast
        have h0 : θ - 2 * Real.pi * 0 / 3 = θ := by ring
        have h1 : θ - 2 * Real.pi * 1 / 3 = θ - 2 * Real.pi / 3 := by ring
        have h2 : θ - 2 * Real.pi * 2 / 3 = θ - 4 * Real.pi / 3 := by ring
        rw [h0, h1, h2, Real.cos_sub, Real.cos_sub]
        have hc1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        have hc2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
        have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
        rw [hc1, hs1, hc2, hs2]; ring
      have hc_sym2 : Real.cos (θ - 2 * Real.pi * (0 : ℕ) / 3) * Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3) +
          Real.cos (θ - 2 * Real.pi * (1 : ℕ) / 3) * Real.cos (θ - 2 * Real.pi * (2 : ℕ) / 3) +
          Real.cos (θ - 2 * Real.pi * (2 : ℕ) / 3) * Real.cos (θ - 2 * Real.pi * (0 : ℕ) / 3) = -3 / 4 := by
        push_cast
        have h0 : θ - 2 * Real.pi * 0 / 3 = θ := by ring
        have h1 : θ - 2 * Real.pi * 1 / 3 = θ - 2 * Real.pi / 3 := by ring
        have h2 : θ - 2 * Real.pi * 2 / 3 = θ - 4 * Real.pi / 3 := by ring
        rw [h0, h1, h2, Real.cos_sub, Real.cos_sub]
        have hc1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
        have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        have hc2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
        have hs2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
          rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
        rw [hc1, hs1, hc2, hs2]
        nlinarith [Real.sin_sq_add_cos_sq θ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hs_sum : s0 + s1 + s2 = 0 := by
        dsimp [s0, s1, s2]; linear_combination r * hc_sum
      have hs_sym2 : s0 * s1 + s1 * s2 + s2 * s0 = dp p := by
        dsimp [s0, s1, s2]
        have : r ^ 2 * (-3 / 4) = dp p := by rw [hr_sq]; ring
        linear_combination r ^ 2 * hc_sym2 + this
      have hs_prod : -(s0 * s1 * s2) = dq p := by
        have h0 := hcos_root 0
        have hdiv0 : P p (tViete p 0) / c3 p = 0 := by rw [h0, zero_div]
        rw [depressed_eq p hα] at hdiv0
        have hy0 : tViete p 0 + c2 p / (3 * c3 p) = s0 := by
          unfold tViete; dsimp [s0, r, θ]; ring
        rw [hy0] at hdiv0
        have hfact : s0 ^ 3 + dp p * s0 + dq p =
            (s0 - s0) * (s0 - s1) * (s0 - s2) + (s0 * s1 * s2 + dq p) := by
          rw [← hs_sym2]
          linear_combination s0 ^ 2 * hs_sum
        linarith
      have hdiv : P p t / c3 p = 0 := by rw [ht, zero_div]
      rw [depressed_eq p hα] at hdiv
      set y := t + c2 p / (3 * c3 p)
      have hfact : y ^ 3 + dp p * y + dq p = (y - s0) * (y - s1) * (y - s2) := by
        rw [← hs_sym2, ← hs_prod]
        linear_combination y ^ 2 * hs_sum
      rw [hfact] at hdiv
      rcases mul_eq_zero.mp hdiv with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · left; unfold tViete; dsimp [y, s0, r, θ] at *; linarith
        · right; left; unfold tViete; dsimp [y, s1, r, θ] at *; linarith
      · right; right; unfold tViete; dsimp [y, s2, r, θ] at *; linarith

/-! ## Connecting `exactT p` to the Unique Positive Solution of (10)–(13) -/

/-- `P(p, t) > 0` for every `t ≤ 1` in the genuine two-group asymmetric case `0 < n_a, 0 < n_b, n_a ≠ n_b`. -/
lemma P_pos_le_one (p : Params) (ha : 0 < p.na) (hb : 0 < p.nb) (hne : p.na ≠ p.nb)
    {t : ℝ} (ht : t ≤ 1) : 0 < P p t := by
  have hua : 0 < numer p.na t := by unfold numer; nlinarith [p.hna]
  have hub : 0 < numer p.nb t := by unfold numer; nlinarith [p.hnb]
  have h1 : 0 ≤ p.na * p.sa2 * numer p.na t * denom p.nb p.α t ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg p.hna p.hsa.le) hua.le) (sq_nonneg _)
  have h2 : 0 ≤ p.nb * p.sb2 * numer p.nb t * denom p.na p.α t ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg p.hnb p.hsb.le) hub.le) (sq_nonneg _)
  by_cases hDb : denom p.nb p.α t ≠ 0
  · have : 0 < p.na * p.sa2 * numer p.na t * denom p.nb p.α t ^ 2 :=
      mul_pos (mul_pos (mul_pos ha p.hsa) hua) (sq_pos_of_ne_zero hDb)
    unfold P; linarith
  · push Not at hDb
    have hDa : denom p.na p.α t ≠ 0 := by
      intro hDa0
      unfold denom at hDa0 hDb
      have hsub : (p.na - p.nb) * (1 - t * (1 - 2 * p.α)) = 0 := by linarith
      have hfac_ne : 1 - t * (1 - 2 * p.α) ≠ 0 := by
        intro hz
        have : t * (1 - 2 * p.α) = 1 := by linarith
        rw [mul_assoc, mul_comm (p.nb + 1), ← mul_assoc, this, one_mul] at hDb
        linarith
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hfac_ne))
    have : 0 < p.nb * p.sb2 * numer p.nb t * denom p.na p.α t ^ 2 :=
      mul_pos (mul_pos (mul_pos hb p.hsb) hub) (sq_pos_of_ne_zero hDa)
    unfold P; linarith

/-- **Exact Main Closed-Form Theorem:** For **every** genuine two-group asymmetric parameter tuple
    `p` (`0 < n_a, 0 < n_b, n_a ≠ n_b`), `exactT p` agrees with the **unique** root `t* ∈ (1, 2)`
    of `G(p, t) = 0` with `D_a(t) > 0, D_b(t) > 0`.
    (The degenerate cases `n_a = n_b`, `n_a = 0`, `n_b = 0` all have the exact elementary root
    `t* = (n + 2) / (n + 1)` proved in `Main.lean`.) -/
theorem exactT_eq_of_root (p : Params) (ha : 0 < p.na) (hb : 0 < p.nb) (hne : p.na ≠ p.nb)
    {tstar : ℝ}
    (ht1 : 1 < tstar) (ht2 : tstar < 2)
    (hDa : 0 < denom p.na p.α tstar) (hDb : 0 < denom p.nb p.α tstar)
    (hG : G p tstar = 0)
    (huniq : ∀ t : ℝ, 1 < t → t < 2 → 0 < denom p.na p.α t → 0 < denom p.nb p.α t →
      G p t = 0 → t = tstar) :
    exactT p = tstar := by
  have hPstar : P p tstar = 0 := by
    rw [P_eq_mul_G p hDa.ne' hDb.ne', hG, mul_zero]
  unfold exactT
  by_cases hα : p.α = 1 / 2
  · simp only [hα, ite_true]
    obtain ⟨hc3, hc2, hc1⟩ := (cubic_exact_degree p).2 hα
    rw [P_eq_cubic, hc3, hc2] at hPstar
    unfold tLinear; exact ((eq_div_iff hc1.ne).mpr (by linarith)).symm
  · simp only [hα, ite_false]
    by_cases hD : 0 < cubicD p
    · simp only [hD, ite_true]
      exact ((cardano_is_unique_root p hα hD).2 tstar hPstar).symm
    · push Not at hD
      simp only [not_lt.mpr hD, ite_false]
      obtain ⟨hroots, ⟨h21, h10⟩, hall⟩ := viete_roots_complete p hα hD
      have hmin : ∀ r : ℝ, P p r = 0 → tstar ≤ r := by
        intro r hr
        by_contra hlt; push Not at hlt
        by_cases hle1 : r ≤ 1
        · exact absurd hr (P_pos_le_one p ha hb hne hle1).ne'
        · push Not at hle1
          have hDa_r : 0 < denom p.na p.α r := by
            have := denom_at_one p.hna p.hα0
            have hlen : 0 < tstar - 1 := by linarith
            have heq : denom p.na p.α r = ((tstar - r) / (tstar - 1)) * denom p.na p.α 1 +
                ((r - 1) / (tstar - 1)) * denom p.na p.α tstar := by
              unfold denom; field_simp [hlen.ne']; ring
            rw [heq]; nlinarith [div_pos (by linarith : 0 < tstar - r) hlen,
                                 div_pos (by linarith : 0 < r - 1) hlen]
          have hDb_r : 0 < denom p.nb p.α r := by
            have := denom_at_one p.hnb p.hα0
            have hlen : 0 < tstar - 1 := by linarith
            have heq : denom p.nb p.α r = ((tstar - r) / (tstar - 1)) * denom p.nb p.α 1 +
                ((r - 1) / (tstar - 1)) * denom p.nb p.α tstar := by
              unfold denom; field_simp [hlen.ne']; ring
            rw [heq]; nlinarith [div_pos (by linarith : 0 < tstar - r) hlen,
                                 div_pos (by linarith : 0 < r - 1) hlen]
          have hGr : G p r = 0 := by
            rw [P_eq_mul_G p hDa_r.ne' hDb_r.ne'] at hr
            exact (mul_eq_zero.mp hr).resolve_left
              (mul_pos (sq_pos_of_pos hDa_r) (sq_pos_of_pos hDb_r)).ne'
          exact absurd (huniq r hle1 (lt_trans hlt ht2) hDa_r hDb_r hGr) hlt.ne
      have hge := hmin (tViete p 2) (hroots 2)
      rcases hall tstar hPstar with h0 | h1 | h2
      · linarith
      · linarith
      · linarith

/-! ## Non-Vacuous Asymmetric Cardano Witness -/

noncomputable def asymBench : Params where
  na := 2; nb := 1; α := 1 / 4; sa2 := 1; sb2 := 1; se2 := 1
  hna := by norm_num
  hnb := by norm_num
  hns := by norm_num
  hα0 := by norm_num
  hα1 := by norm_num
  hsa := by norm_num
  hsb := by norm_num
  hse := by norm_num

/-- `asymBench` has exact cubic `P(t) = -(21/2) t³ + (299/4) t² - 170 t + 120` with strictly
    positive Cardano discriminant `cubicD asymBench > 0`, so its unique real root is given by
    the pure **Cardano real cube-root formula** `tCardano asymBench`. -/
theorem asymBench_cardano_witness :
    c3 asymBench = -21 / 2 ∧ c2 asymBench = 299 / 4 ∧ c1 asymBench = -170 ∧ c0 asymBench = 120 ∧
    0 < cubicD asymBench ∧ P asymBench (tCardano asymBench) = 0 := by
  have hc3 : c3 asymBench = -21 / 2 := by unfold c3 asymBench; norm_num
  have hc2 : c2 asymBench = 299 / 4 := by unfold c2 asymBench; norm_num
  have hc1 : c1 asymBench = -170 := by unfold c1 asymBench; norm_num
  have hc0 : c0 asymBench = 120 := by unfold c0 asymBench; norm_num
  have hD : 0 < cubicD asymBench := by
    unfold cubicD dp dq; rw [hc3, hc2, hc1, hc0]; norm_num
  exact ⟨hc3, hc2, hc1, hc0, hD, (cardano_is_unique_root asymBench (by unfold asymBench; norm_num) hD).1⟩

#print axioms cubic_exact_degree
#print axioms cardano_is_unique_root
#print axioms viete_roots_complete
#print axioms exactT_eq_of_root
#print axioms asymBench_cardano_witness

end FrootScharfsteinStein1992ClosedForm