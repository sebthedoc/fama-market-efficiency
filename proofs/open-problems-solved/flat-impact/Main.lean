import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

open Finset

set_option linter.all false
set_option linter.deprecated false

/-- entry (i,j) of the matrix of the equilibrium equations -/
noncomputable def ent (G : ℝ → ℝ) (c d : ℝ) (t : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = j then d else if i < j then G (t j - t i) else c * G (t i - t j)

/-- the grid: r+1 dates close together, one date at distance δ, one at distance T -/
noncomputable def grid (r : ℕ) (s δ T : ℝ) (j : ℕ) : ℝ :=
  if j ≤ r then j * s else if j = r + 1 then r * s + δ else r * s + T

section core
variable {G : ℝ → ℝ} {c d s δ T E : ℝ} {r : ℕ} {x : ℕ → ℝ}

/-- sum of the first r+1 trades is bounded -/
lemma mass_bound (hmono : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a) (hnn : ∀ a, 0 ≤ a → 0 ≤ G a)
    (hg : 0 < G 0) (hc : 1 ≤ c) (hd : G 0 ≤ d) (hs : 0 < s) (hδ : 0 < δ) (hT : δ < T)
    (hE : G 0 - G (r * s) ≤ E) (hE2 : E ≤ G 0 / 2)
    (hx : ∀ j, 0 ≤ x j)
    (hrow : ∑ j ∈ range (r + 3), ent G c d (grid r s δ T) r j * x j = 1) :
    ∑ j ∈ range (r + 1), x j ≤ 2 / G 0 := by
  rw [sum_range_succ, sum_range_succ] at hrow
  have h1 : 0 ≤ ent G c d (grid r s δ T) r (r + 1) * x (r + 1) := by
    refine mul_nonneg ?_ (hx _)
    simp only [ent, grid]; simp; exact hnn _ hδ.le
  have h2 : 0 ≤ ent G c d (grid r s δ T) r (r + 2) * x (r + 2) := by
    refine mul_nonneg ?_ (hx _)
    simp only [ent, grid]; simp; exact hnn _ (hδ.trans hT).le
  have h3 : ∑ j ∈ range (r + 1), G 0 / 2 * x j
      ≤ ∑ j ∈ range (r + 1), ent G c d (grid r s δ T) r j * x j := by
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hx j)
    have hj : j ≤ r := by simpa [Nat.lt_succ_iff] using hj
    rcases hj.eq_or_lt with rfl | hlt
    · simp [ent]; linarith
    · have hjr : (j : ℝ) < r := by exact_mod_cast hlt
      have e : ent G c d (grid r s δ T) r j = c * G (r * s - j * s) := by
        simp [ent, grid, hlt.ne', hlt.not_gt, hj]
      have a1 : G (r * s) ≤ G (r * s - j * s) :=
        hmono _ _ (by nlinarith) (by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      have a2 := hnn (r * s - j * s) (by nlinarith)
      rw [e]; nlinarith
  rw [← mul_sum] at h3
  rw [le_div_iff₀ hg]; nlinarith

/-- inside the crowd every trade is at most q times the one before, plus a small amount -/
lemma step_bound (hmono : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a) (hnn : ∀ a, 0 ≤ a → 0 ≤ G a)
    (hg : 0 < G 0) (hc : 1 ≤ c) (hd : G 0 ≤ d) (hs : 0 < s) (hδ : 0 < δ) (hT : δ < T)
    (hE : G 0 - G (r * s) ≤ E) (hE2 : E ≤ G 0 / 2)
    (hx : ∀ j, 0 ≤ x j)
    (hrow : ∀ i < r + 3, ∑ j ∈ range (r + 3), ent G c d (grid r s δ T) i j * x j = 1)
    (i : ℕ) (hi : i + 1 ≤ r) :
    (d - G 0) * x (i + 1) ≤ (d - c * G 0) * x i + c * E * (2 / G 0) := by
  have hE0 : 0 ≤ E := le_trans (sub_nonneg.2 (hmono 0 _ le_rfl (by positivity))) hE
  have hm := mass_bound hmono hnn hg hc hd hs hδ hT hE hE2 hx (hrow r (by omega))
  have key : ∑ j ∈ range (r + 3),
      ((if j ∈ range (r + 1) then -(c * E) * x j else 0) +
        ((if j = i then (c * G 0 - d) * x j else 0) +
         (if j = i + 1 then (d - G 0) * x j else 0)))
      ≤ ∑ j ∈ range (r + 3), (ent G c d (grid r s δ T) (i + 1) j * x j
          - ent G c d (grid r s δ T) i j * x j) := by
    refine sum_le_sum fun j hj => ?_
    have hj3 : j < r + 3 := by simpa using hj
    rw [← sub_mul]
    have xj := hx j
    have hcE : 0 ≤ c * E := by positivity
    have gE : ∀ a, 0 ≤ a → a ≤ r * s → G 0 - E ≤ G a := fun a h0 h1 => by
      have := hmono a _ h0 h1; linarith
    have hir : ((i : ℝ) + 1) ≤ r := by exact_mod_cast hi
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have gi : grid r s δ T i = i * s := by simp [grid, (by omega : i ≤ r)]
    have gi1 : grid r s δ T (i + 1) = (i + 1) * s := by simp [grid, hi]
    rcases lt_trichotomy j i with h | h | h
    · have hjr : j < r + 1 := by omega
      have hji : (j : ℝ) < i := by exact_mod_cast h
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have gj : grid r s δ T j = j * s := by simp [grid, (by omega : j ≤ r)]
      have e1 : ent G c d (grid r s δ T) i j = c * G (i * s - j * s) := by
        simp [ent, gi, gj, h.ne', h.not_gt]
      have e2 : ent G c d (grid r s δ T) (i + 1) j = c * G ((i + 1) * s - j * s) := by
        simp only [ent, gi1, gj, if_neg (by omega : ¬ i + 1 = j), if_neg (by omega : ¬ i + 1 < j)]
      have a1 := gE ((i + 1) * s - j * s) (by nlinarith) (by nlinarith)
      have a2 := hmono 0 (i * s - j * s) le_rfl (by nlinarith)
      rw [if_pos (mem_range.2 hjr), if_neg h.ne, if_neg (by omega : ¬ j = i + 1), add_zero, add_zero, e1, e2]
      refine mul_le_mul_of_nonneg_right ?_ xj
      nlinarith
    · subst h
      have hjr : j < r + 1 := by omega
      have e1 : ent G c d (grid r s δ T) j j = d := by simp [ent]
      have e2 : ent G c d (grid r s δ T) (j + 1) j = c * G ((j + 1) * s - j * s) := by
        simp only [ent, gi1, gi, if_neg (by omega : ¬ j + 1 = j), if_neg (by omega : ¬ j + 1 < j)]
      have a1 := gE ((j + 1) * s - j * s) (by nlinarith) (by nlinarith)
      rw [if_pos (mem_range.2 hjr), if_pos rfl, if_neg (by omega : ¬ j = j + 1), add_zero, e1, e2]
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ xj
      nlinarith
    · rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
      · have h' : j = i + 1 := h'.symm
        subst h'
        have hjr : i + 1 < r + 1 := by omega
        have e1 : ent G c d (grid r s δ T) (i + 1) (i + 1) = d := by simp [ent]
        have e2 : ent G c d (grid r s δ T) i (i + 1) = G ((i + 1) * s - i * s) := by
          simp only [ent, gi1, gi, if_neg (by omega : ¬ i = i + 1), if_pos (by omega : i < i + 1)]
        have a2 := hmono 0 ((i + 1) * s - i * s) le_rfl (by nlinarith)
        rw [if_pos (mem_range.2 hjr), if_neg (by omega : ¬ i + 1 = i), if_pos rfl, zero_add, e1, e2]
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ xj
        nlinarith
      · have h' : i + 1 < j := h'
        have hle : grid r s δ T (i + 1) ≤ grid r s δ T j := by
          rw [gi1]; unfold grid
          split_ifs with h1 h2
          · have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h'.le
            nlinarith
          · nlinarith
          · nlinarith
        have e1 : ent G c d (grid r s δ T) i j = G (grid r s δ T j - grid r s δ T i) := by
          simp only [ent, if_neg (by omega : ¬ i = j), if_pos (by omega : i < j)]
        have e2 : ent G c d (grid r s δ T) (i + 1) j
            = G (grid r s δ T j - grid r s δ T (i + 1)) := by
          simp only [ent, if_neg (by omega : ¬ i + 1 = j), if_pos h']
        have a1 := hmono (grid r s δ T j - grid r s δ T (i + 1))
          (grid r s δ T j - grid r s δ T i) (by linarith) (by rw [gi, gi1]; nlinarith)
        have : 0 ≤ (ent G c d (grid r s δ T) (i + 1) j - ent G c d (grid r s δ T) i j) * x j := by
          rw [e1, e2]; exact mul_nonneg (by linarith) xj
        have n1 : (if j ∈ range (r + 1) then -(c * E) * x j else 0) ≤ 0 := by
          split_ifs
          · nlinarith [mul_nonneg hcE xj]
          · exact le_rfl
        rw [if_neg (by omega : ¬ j = i), if_neg (by omega : ¬ j = i + 1), add_zero, add_zero]
        linarith
  rw [sum_sub_distrib, hrow _ (by omega), hrow _ (by omega), sum_add_distrib, sum_add_distrib,
    sum_ite_eq' (range (r + 3)) i, sum_ite_eq' (range (r + 3)) (i + 1),
    if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega)), ← sum_filter,
    (by ext a; simp; omega : (range (r + 3)).filter (· ∈ range (r + 1)) = range (r + 1)),
    ← mul_sum] at key
  have : c * E * ∑ j ∈ range (r + 1), x j ≤ c * E * (2 / G 0) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  nlinarith

set_option maxHeartbeats 1600000 in
/-- the last three equations cannot hold with nonnegative trades unless the pull of the late
date, `Δ (1 - G T / G 0)`, is small -/
lemma last_three (hmono : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a) (hnn : ∀ a, 0 ≤ a → 0 ≤ G a)
    (hg : 0 < G 0) (hc : 1 ≤ c) (hd : G 0 < d) (hs : 0 < s) (hδ : 0 < δ) (hT : δ < T)
    (hrs : r * s ≤ δ)
    (hE : G 0 - G (r * s) ≤ E) (hE2 : E ≤ G 0 / 2)
    (hx : ∀ j, 0 ≤ x j)
    (hrow : ∀ i < r + 3, ∑ j ∈ range (r + 3), ent G c d (grid r s δ T) i j * x j = 1) :
    (G (T - δ) - G T) * (1 - G T / G 0) ≤
      2 * E + (d + c * G 0 ^ 2 / (d - G 0)) * (d * x r + 2 / G 0 * (G 0 - G (2 * δ)))
        + c * G 0 ^ 2 * x r := by
  have hT0 : 0 < T := hδ.trans hT
  have hrs0 : (0 : ℝ) ≤ r * s := by positivity
  have hE0 : 0 ≤ E := le_trans (sub_nonneg.2 (hmono 0 _ le_rfl hrs0)) hE
  have gr : grid r s δ T r = r * s := by simp [grid]
  have g1 : grid r s δ T (r + 1) = r * s + δ := by simp [grid]
  have g2 : grid r s δ T (r + 2) = r * s + T := by simp [grid]
  have gj : ∀ j < r, grid r s δ T j = j * s := fun j hj => by simp [grid, hj.le]
  have jl : ∀ j < r, 0 ≤ (j : ℝ) * s ∧ (j : ℝ) * s ≤ r * s := fun j hj => by
    have : (j : ℝ) ≤ r := by exact_mod_cast hj.le
    exact ⟨by positivity, by nlinarith⟩
  set S := ∑ j ∈ range r, x j with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => hx j
  have xr := hx r
  have xz := hx (r + 1)
  have xy := hx (r + 2)
  have R0 := hrow r (by omega)
  have R1 := hrow (r + 1) (by omega)
  have R2 := hrow (r + 2) (by omega)
  rw [sum_range_succ, sum_range_succ, sum_range_succ] at R0 R1 R2
  have e00 : ent G c d (grid r s δ T) r r = d := by simp [ent]
  have e01 : ent G c d (grid r s δ T) r (r + 1) = G δ := by simp [ent, gr, g1]
  have e02 : ent G c d (grid r s δ T) r (r + 2) = G T := by simp [ent, gr, g2]
  have e10 : ent G c d (grid r s δ T) (r + 1) r = c * G δ := by simp [ent, gr, g1]
  have e11 : ent G c d (grid r s δ T) (r + 1) (r + 1) = d := by simp [ent]
  have e12 : ent G c d (grid r s δ T) (r + 1) (r + 2) = G (T - δ) := by simp [ent, g1, g2]
  have e20 : ent G c d (grid r s δ T) (r + 2) r = c * G T := by simp [ent, gr, g2]
  have e21 : ent G c d (grid r s δ T) (r + 2) (r + 1) = c * G (T - δ) := by simp [ent, g1, g2]
  have e22 : ent G c d (grid r s δ T) (r + 2) (r + 2) = d := by simp [ent]
  rw [e00, e01, e02] at R0
  rw [e10, e11, e12] at R1
  rw [e20, e21, e22] at R2
  have c0 : 0 ≤ c := by linarith
  have s0 : c * (G 0 - E) * S ≤ ∑ j ∈ range r, ent G c d (grid r s δ T) r j * x j := by
    rw [hS, mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hx j)
    have hj : j < r := by simpa using hj
    have := jl j hj
    have a := hmono (r * s - j * s) (r * s) (by linarith) (by linarith)
    simp only [ent, gr, gj j hj, if_neg (by omega : ¬ r = j), if_neg (by omega : ¬ r < j)]
    exact mul_le_mul_of_nonneg_left (by linarith) c0
  have s1 : (∑ j ∈ range r, ent G c d (grid r s δ T) r j * x j) - c * (G 0 - G (2 * δ)) * S
      ≤ ∑ j ∈ range r, ent G c d (grid r s δ T) (r + 1) j * x j := by
    rw [hS, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj : j < r := by simpa using hj
    have := jl j hj
    have a := hmono 0 (r * s - j * s) le_rfl (by linarith)
    have b := hmono (r * s + δ - j * s) (2 * δ) (by linarith) (by linarith)
    simp only [ent, gr, g1, gj j hj, if_neg (by omega : ¬ r = j), if_neg (by omega : ¬ r < j),
      if_neg (by omega : ¬ r + 1 = j), if_neg (by omega : ¬ r + 1 < j)]
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hx j)
    nlinarith
  have s2 : ∑ j ∈ range r, ent G c d (grid r s δ T) (r + 2) j * x j ≤ c * G T * S := by
    rw [hS, mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hx j)
    have hj : j < r := by simpa using hj
    have := jl j hj
    have a := hmono T (r * s + T - j * s) hT0.le (by linarith)
    simp only [ent, g2, gj j hj, if_neg (by omega : ¬ r + 2 = j), if_neg (by omega : ¬ r + 2 < j)]
    exact mul_le_mul_of_nonneg_left a c0
  set Z := ∑ j ∈ range r, ent G c d (grid r s δ T) r j * x j
  set z := x (r + 1)
  set y := x (r + 2)
  set X := x r
  have Gδ := hmono 0 δ le_rfl hδ.le
  have Gδ0 := hnn δ hδ.le
  have GT := hmono 0 T le_rfl hT0.le
  have GT0 := hnn T hT0.le
  have GTd := hmono 0 (T - δ) le_rfl (by linarith)
  have GTd0 := hnn (T - δ) (by linarith)
  have hF := hmono 0 (2 * δ) le_rfl (by linarith)
  have hΔ := hmono (T - δ) T (by linarith) (by linarith)
  set F := G 0 - G (2 * δ) with hFdef
  set Δ := G (T - δ) - G T with hΔdef
  have hF0 : 0 ≤ F := by linarith
  have hΔ0 : 0 ≤ Δ := by linarith
  have hΔ1 : Δ ≤ G 0 := by linarith
  have d0 : 0 ≤ d := by linarith
  have dX : 0 ≤ d * X := mul_nonneg d0 xr
  have p1 : 0 ≤ G δ * z := mul_nonneg Gδ0 xz
  have p2 : 0 ≤ G T * y := mul_nonneg GT0 xy
  have hcS : c * (G 0 - E) * S ≤ 1 := by linarith
  have hcS2 : c * S ≤ 2 / G 0 := by
    rw [le_div_iff₀ hg]
    have := mul_nonneg (mul_nonneg c0 hS0) (by linarith : (0:ℝ) ≤ G 0 / 2 - E)
    linarith
  -- the difference of the rows r+1 and r
  have D1 : (d - G 0) * z + Δ * y ≤ d * X + 2 / G 0 * F := by
    have : c * F * S ≤ 2 / G 0 * F := by
      have := mul_le_mul_of_nonneg_right hcS2 hF0
      linarith
    have eΔ : Δ * y = G (T - δ) * y - G T * y := by rw [hΔdef]; ring
    have h1 : 0 ≤ c * G δ * X := by positivity
    have h2 : 0 ≤ (G 0 - G δ) * z := mul_nonneg (by linarith) xz
    linarith
  set Q := d * X + 2 / G 0 * F with hQ
  have hdg : 0 < d - G 0 := by linarith
  have hz : z ≤ Q / (d - G 0) := by
    rw [le_div_iff₀ hdg]; linarith [mul_nonneg hΔ0 xy]
  have hΔy : Δ * y ≤ Q := by linarith [mul_nonneg hdg.le xz]
  -- the last row
  have L1 : 1 - G T / G 0 - 2 * E / G 0 - c * G 0 * (X + z) ≤ d * y := by
    have h1 : c * G T * S ≤ G T / G 0 + 2 * E / G 0 := by
      have : c * S * G 0 ≤ 1 + 2 * E / G 0 := by
        have : c * S * E ≤ 2 / G 0 * E := mul_le_mul_of_nonneg_right hcS2 hE0
        have e : 2 / G 0 * E = 2 * E / G 0 := by ring
        linarith
      have e : c * G T * S = (c * S * G 0) * (G T / G 0) := by field_simp
      have q0 : 0 ≤ G T / G 0 := by positivity
      have q1 : G T / G 0 ≤ 1 := by rw [div_le_one hg]; exact GT
      have q2 : 0 ≤ 2 * E / G 0 := by positivity
      have w1 := mul_le_mul_of_nonneg_right this q0
      have w2 := mul_le_of_le_one_right q2 q1
      rw [e]; linarith
    have h2 : c * G T * X ≤ c * G 0 * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left GT c0) xr
    have h3 : c * G (T - δ) * z ≤ c * G 0 * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left GTd c0) xz
    linarith
  have h4 : Δ * (1 - G T / G 0 - 2 * E / G 0 - c * G 0 * (X + z)) ≤ d * Q := by
    have := mul_le_mul_of_nonneg_left L1 hΔ0
    have w := mul_le_mul_of_nonneg_left hΔy d0
    linarith
  have h5 : Δ * (2 * E / G 0) ≤ 2 * E := by
    have : G 0 * (2 * E / G 0) = 2 * E := by field_simp
    have q2 : 0 ≤ 2 * E / G 0 := by positivity
    have := mul_le_mul_of_nonneg_right hΔ1 q2
    linarith
  have h6 : Δ * (c * G 0 * (X + z)) ≤ c * G 0 ^ 2 * X + c * G 0 ^ 2 * (Q / (d - G 0)) := by
    have : 0 ≤ c * G 0 * (X + z) := by positivity
    have a : Δ * (c * G 0 * (X + z)) ≤ G 0 * (c * G 0 * (X + z)) :=
      mul_le_mul_of_nonneg_right hΔ1 this
    have b : c * G 0 ^ 2 * z ≤ c * G 0 ^ 2 * (Q / (d - G 0)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have e : (d + c * G 0 ^ 2 / (d - G 0)) * Q = d * Q + c * G 0 ^ 2 * (Q / (d - G 0)) := by ring
  rw [e]; linarith

end core

section choice
variable {G : ℝ → ℝ}

/-- the last trade of the crowd is as small as we like -/
lemma crowd_small (hmono : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a) (hnn : ∀ a, 0 ≤ a → 0 ≤ G a)
    {c d s δ T E : ℝ} {r : ℕ} {x : ℕ → ℝ}
    (hg : 0 < G 0) (hc : 1 ≤ c) (hd : G 0 < d) (hs : 0 < s) (hδ : 0 < δ) (hT : δ < T)
    (hE : G 0 - G (r * s) ≤ E) (hE2 : E ≤ G 0 / 2) (hx : ∀ j, 0 ≤ x j)
    (hrow : ∀ i < r + 3, ∑ j ∈ range (r + 3), ent G c d (grid r s δ T) i j * x j = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hq : (d - c * G 0) / (d - G 0) ≤ q) :
    x r ≤ q ^ r * (2 / G 0) + E * (c * (2 / G 0) / (d - G 0)) / (1 - q) := by
  have hdg : 0 < d - G 0 := by linarith
  have hE0 : 0 ≤ E := le_trans (sub_nonneg.2 (hmono 0 _ le_rfl (by positivity))) hE
  have hm := mass_bound hmono hnn hg hc hd.le hs hδ hT hE hE2 hx (hrow r (by omega))
  have h0 : x 0 ≤ 2 / G 0 :=
    (single_le_sum (f := x) (fun j _ => hx j) (mem_range.2 (Nat.succ_pos r))).trans hm
  set C := E * (c * (2 / G 0) / (d - G 0)) with hC
  have hC0 : 0 ≤ C := by have : 0 ≤ c := by linarith
                         positivity
  have h1q : 0 < 1 - q := by linarith
  have step : ∀ i, i + 1 ≤ r → x (i + 1) ≤ q * x i + C := fun i hi => by
    have h := step_bound hmono hnn hg hc hd.le hs hδ hT hE hE2 hx hrow i hi
    have h' : x (i + 1) ≤ ((d - c * G 0) * x i + c * E * (2 / G 0)) / (d - G 0) := by
      rw [le_div_iff₀ hdg]; linarith
    have e : ((d - c * G 0) * x i + c * E * (2 / G 0)) / (d - G 0)
        = (d - c * G 0) / (d - G 0) * x i + C := by rw [hC]; ring
    rw [e] at h'
    exact h'.trans (by gcongr; exact hx i)
  have ind : ∀ i, i ≤ r → x i ≤ q ^ i * (2 / G 0) + C / (1 - q) := by
    intro i
    induction i with
    | zero => intro _; have : 0 ≤ C / (1 - q) := by positivity
              simpa using by linarith
    | succ i ih =>
      intro hi
      have a := step i hi
      have b := mul_le_mul_of_nonneg_left (ih (by omega)) hq0
      have e : q * (C / (1 - q)) + C = C / (1 - q) := by field_simp; ring
      calc x (i + 1) ≤ q * x i + C := a
        _ ≤ q * (q ^ i * (2 / G 0) + C / (1 - q)) + C := by linarith
        _ = q ^ (i + 1) * (2 / G 0) + (q * (C / (1 - q)) + C) := by ring
        _ = _ := by rw [e]
  exact ind r le_rfl

/-- somewhere a step of length L/k makes G fall by enough -/
lemma good_step {L : ℝ} (hL : 0 < L) (hmono : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a) (k : ℕ) (hk : 0 < k) :
    ∃ j : ℕ, (G 0 - G L) ^ 2 / (2 * k) ≤
      (G (j * (L / k)) - G ((j + 1 : ℕ) * (L / k))) * (G 0 - G ((j + 1 : ℕ) * (L / k))) := by
  by_contra hcon
  push Not at hcon
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < L / k := by positivity
  have tel := sum_range_sub (fun j : ℕ => (G 0 - G (j * (L / k))) ^ 2) k
  have lt : ∑ j ∈ range k, ((G 0 - G ((j + 1 : ℕ) * (L / k))) ^ 2 - (G 0 - G (j * (L / k))) ^ 2)
      < ∑ j ∈ range k, (G 0 - G L) ^ 2 / k := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 hk.ne') fun j _ => ?_
    have h := hcon j
    have e : (G 0 - G L) ^ 2 / k = 2 * ((G 0 - G L) ^ 2 / (2 * k)) := by field_simp
    rw [e]
    nlinarith [sq_nonneg (G (j * (L / k)) - G ((j + 1 : ℕ) * (L / k)))]
  rw [tel] at lt
  have e : (k : ℝ) * (L / k) = L := by field_simp
  simp only [e, sum_const, card_range, nsmul_eq_mul, Nat.cast_zero, zero_mul, sub_self] at lt
  have e2 : (k : ℝ) * ((G 0 - G L) ^ 2 / k) = (G 0 - G L) ^ 2 := by field_simp
  rw [e2] at lt
  norm_num at lt

set_option maxHeartbeats 1600000 in
/-- Main step: a grid on which the solution of the equilibrium equations has a negative entry. -/
theorem exists_grid (hmono : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a) (hnn : ∀ a, 0 ≤ a → 0 ≤ G a)
    (hflat : ∀ ε > 0, ∃ u₀ > 0, ∀ u, 0 ≤ u → u ≤ u₀ → G 0 - G u ≤ ε * u)
    {L : ℝ} (hL : 0 < L) (hGL : G L < G 0) {c d : ℝ} (hc : 1 < c) (hd : G 0 < d) :
    ∃ (r : ℕ) (s δ T : ℝ), 0 < s ∧ 0 < δ ∧ δ < T ∧ ∀ x : ℕ → ℝ,
      (∀ i < r + 3, ∑ j ∈ range (r + 3), ent G c d (grid r s δ T) i j * x j = 1) →
      ∃ j < r + 3, x j < 0 := by
  have hg : 0 < G 0 := (hnn L hL.le).trans_lt hGL
  have hdg : 0 < d - G 0 := by linarith
  have hd0 : 0 < d := by linarith
  set g := G 0 with hgdef
  set a := g - G L with ha
  have ha0 : 0 < a := by linarith
  set κ := a ^ 2 / (2 * L * g) with hκ
  have hκ0 : 0 < κ := by positivity
  set B := d + c * g ^ 2 / (d - g) with hB
  have hB0 : 0 < B := by positivity
  set K := 2 + B * (d + 2 / g) + c * g ^ 2 with hK
  have hK1 : 1 < K := by have : 0 < B * (d + 2 / g) + c * g ^ 2 := by positivity
                         linarith
  have hK0 : 0 < K := by linarith
  -- the step δ
  obtain ⟨u₀, hu0, hu⟩ := hflat (κ / (4 * K)) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * L / u₀)
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
  set δ := L / k with hδdef
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ ≤ u₀ := by
    rw [div_lt_iff₀ hu0] at hk
    rw [hδdef, ← mul_div_assoc, div_le_iff₀ hk']; linarith
  obtain ⟨j, hj⟩ := good_step hL hmono k hkpos
  rw [← hδdef] at hj
  set T := ((j + 1 : ℕ) : ℝ) * δ with hTdef
  have hTd : (j : ℝ) * δ = T - δ := by rw [hTdef]; push_cast; ring
  rw [hTd] at hj
  have hT0 : 0 < T := by positivity
  have hdrop : κ * δ ≤ (G (T - δ) - G T) * (1 - G T / g) := by
    have e : (G (T - δ) - G T) * (1 - G T / g) = (G (T - δ) - G T) * (g - G T) / g := by
      field_simp
    have e' : κ * δ = (a ^ 2 / (2 * k)) / g := by rw [hκ, hδdef]; field_simp
    rw [e, e']; gcongr
  have hF : g - G (2 * δ) ≤ κ * δ / (2 * K) := by
    have := hu (2 * δ) (by positivity) h2δ
    calc _ ≤ _ := this
      _ = _ := by field_simp; ring
  have hT : δ < T := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exfalso
      have eT : T = δ := by rw [hTdef, h0]; norm_num
      rw [eT, sub_self] at hdrop
      have h1 := hmono δ (2 * δ) hδ.le (by linarith)
      have h2 := hmono 0 δ le_rfl hδ.le
      have h3 : 1 - G δ / g ≤ 1 := by have := hnn δ hδ.le
                                      have : 0 ≤ G δ / g := by positivity
                                      linarith
      have h4 : (G 0 - G δ) * (1 - G δ / g) ≤ κ * δ / (2 * K) := by
        have : 0 ≤ G 0 - G δ := by linarith
        nlinarith
      have h5 : κ * δ / (2 * K) < κ * δ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hκ0 hδ]
      linarith
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
      rw [hTdef]; push_cast; nlinarith
  -- the crowd
  set m := κ * δ / (2 * K) with hm
  have hm0 : 0 < m := by positivity
  set q := max ((d - c * g) / (d - g)) 0 with hq
  have hq0 : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := by
    rw [hq, max_lt_iff]; refine ⟨?_, one_pos⟩
    rw [div_lt_one hdg]; nlinarith
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < m / 2 / (2 / g) by positivity) hq1
  rw [lt_div_iff₀ (by positivity)] at hr
  set C := c * (2 / g) / (d - g) with hC
  have hC0 : 0 < C := by positivity
  set E := min (m / 2 * (1 - q) / C) (min m (g / 2)) with hE
  have hE0 : 0 < E := by positivity
  have hE1 : E * C / (1 - q) ≤ m / 2 := by
    rw [div_le_iff₀ h1q, ← le_div_iff₀ hC0]; exact min_le_left _ _
  have hE2 : E ≤ m := (min_le_right _ _).trans (min_le_left _ _)
  have hE3 : E ≤ g / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u₁, hu1, hu'⟩ := hflat 1 one_pos
  set w := min u₁ (min E δ) with hw
  have hw0 : 0 < w := by positivity
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  set s := w / (r + 1) with hs
  have hs0 : 0 < s := by positivity
  have hrs : r * s ≤ w := by
    rw [hs, ← mul_div_assoc, div_le_iff₀ hr1]; nlinarith
  have hrs0 : (0 : ℝ) ≤ r * s := by positivity
  have hEs : G 0 - G (r * s) ≤ E := by
    have := hu' (r * s) hrs0 (hrs.trans (min_le_left _ _))
    have h2 : w ≤ E := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrsδ : r * s ≤ δ := hrs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r, s, δ, T, hs0, hδ, hT, fun x hx => ?_⟩
  by_contra hneg
  push Not at hneg
  set x' : ℕ → ℝ := fun j => if j < r + 3 then x j else 0 with hx'
  have hx0 : ∀ j, 0 ≤ x' j := fun j => by
    simp only [hx']; split_ifs with h
    · exact hneg j h
    · exact le_rfl
  have hrow : ∀ i < r + 3, ∑ j ∈ range (r + 3), ent G c d (grid r s δ T) i j * x' j = 1 := by
    intro i hi
    rw [← hx i hi]
    exact sum_congr rfl fun j hj => by simp only [hx', if_pos (mem_range.1 hj)]
  have hX := crowd_small hmono hnn hg hc.le hd hs0 hδ hT hEs hE3 hx0 hrow hq0 hq1 (le_max_left _ _)
  have hXm : x' r ≤ m := by linarith
  have fin := last_three hmono hnn hg hc.le hd hs0 hδ hT hrsδ hEs hE3 hx0 hrow
  have up : 2 * E + B * (d * x' r + 2 / g * (g - G (2 * δ))) + c * g ^ 2 * x' r ≤ K * m := by
    have e : K * m = 2 * m + B * (d * m + 2 / g * m) + c * g ^ 2 * m := by rw [hK]; ring
    rw [e]; gcongr
  have e : K * m = κ * δ / 2 := by rw [hm]; field_simp
  have := mul_pos hκ0 hδ
  linarith

end choice

/-! ## The question of the paper -/
section paper
open Matrix

/-- `Γ`: impact between every two dates -/
noncomputable def Gam (G : ℝ → ℝ) {N : ℕ} (t : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  of fun i j => G |t i - t j|

/-- `Γ~`: its lower triangular part, with half of the diagonal -/
noncomputable def GamLow (G : ℝ → ℝ) {N : ℕ} (t : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  of fun i j => if j < i then G |t i - t j| else if i = j then G 0 / 2 else 0

/-- `Γ_θ + (n-1) Γ~` for `n` traders, trading cost `θ`, no risk aversion -/
noncomputable def eqMat (G : ℝ → ℝ) (n : ℕ) (θ : ℝ) {N : ℕ} (t : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Gam G t + (2 * θ) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + ((n : ℝ) - 1) • GamLow G t

/-- the equilibrium vector `v`: what each of `n` traders with one share each sells at each date -/
noncomputable def vVec (G : ℝ → ℝ) (n : ℕ) (θ : ℝ) {N : ℕ} (t : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (1 ⬝ᵥ ((eqMat G n θ t)⁻¹ *ᵥ 1))⁻¹ • ((eqMat G n θ t)⁻¹ *ᵥ 1)

/-- `t ↦ G |t|` is strictly positive definite -/
def StrictPosDefKernel (G : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (t : Fin m → ℝ), Function.Injective t → ∀ z : Fin m → ℝ, z ≠ 0 →
    0 < ∑ i, ∑ j, z i * z j * G |t i - t j|

lemma quad_form (G : ℝ → ℝ) (n : ℕ) (θ : ℝ) {N : ℕ} (t : Fin (N + 1) → ℝ) (z : Fin (N + 1) → ℝ) :
    z ⬝ᵥ (eqMat G n θ t *ᵥ z) =
      ((n : ℝ) + 1) / 2 * (∑ i, ∑ j, z i * z j * G |t i - t j|) + 2 * θ * ∑ i, z i ^ 2 := by
  have h1 : z ⬝ᵥ (Gam G t *ᵥ z) = ∑ i, ∑ j, z i * z j * G |t i - t j| := by
    simp only [dotProduct, mulVec, Gam, of_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : GamLow G t + (GamLow G t)ᵀ = Gam G t := by
    ext i j
    simp only [GamLow, Gam, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne, abs_sub_comm (t j)]
    · subst h; simp
    · simp [h, h.not_gt, h.ne]
  have h3 : z ⬝ᵥ ((GamLow G t)ᵀ *ᵥ z) = z ⬝ᵥ (GamLow G t *ᵥ z) := by
    rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  have h4 : z ⬝ᵥ (GamLow G t *ᵥ z) = (∑ i, ∑ j, z i * z j * G |t i - t j|) / 2 := by
    have := congrArg (fun M => z ⬝ᵥ (M *ᵥ z)) h2
    simp only [add_mulVec, dotProduct_add, h3, h1] at this
    linarith
  have h5 : z ⬝ᵥ z = ∑ i, z i ^ 2 := by simp [dotProduct, sq]
  simp only [eqMat, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, h1, h4, h5,
    smul_eq_mul]
  ring

/-- **Answer to Question 4.3 of Deep and Rachev (2026): yes**, and for every number `n ≥ 2` of
traders. Let the kernel `G` be nonnegative, nonincreasing and nonconstant on `[0, ∞)`, let
`t ↦ G |t|` be strictly positive definite, and let the right derivative of `G` at 0 be 0. Then for
every trading cost `θ ≥ 0` there is a time grid `0 ≤ t_0 < ... < t_N` on which `v` has a negative
component. -/
theorem flat_kernel_negative_trade (G : ℝ → ℝ)
    (hnn : ∀ u, 0 ≤ u → 0 ≤ G u)
    (hmono : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a)
    (hnonconst : ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ G a ≠ G b)
    (hpd : StrictPosDefKernel G)
    (hflat : HasDerivWithinAt G 0 (Set.Ioi 0) 0)
    (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ), 0 ≤ t 0 ∧ StrictMono t ∧ ∃ i, vVec G n θ t i < 0 := by
  -- G falls somewhere
  obtain ⟨L, hL, hGL⟩ : ∃ L, 0 < L ∧ G L < G 0 := by
    by_contra h
    push Not at h
    have e : ∀ u, 0 ≤ u → G u = G 0 := fun u hu => by
      rcases hu.eq_or_lt with h0 | h0
      · rw [← h0]
      · exact le_antisymm (hmono 0 u le_rfl hu) (h u h0)
    obtain ⟨a, b, ha, hb, hab⟩ := hnonconst
    exact hab (by rw [e a ha, e b hb])
  have hflat' : ∀ ε > 0, ∃ u₀ > 0, ∀ u, 0 ≤ u → u ≤ u₀ → G 0 - G u ≤ ε * u := by
    intro ε hε
    have h := (hasDerivWithinAt_iff_isLittleO.1 hflat).def hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨η, hη, h⟩ := h
    refine ⟨η / 2, by positivity, fun u hu0 hu => ?_⟩
    rcases hu0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := h (y := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith) h0
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_of_pos h0] at this
      linarith [neg_abs_le (G u - G 0)]
  have hg : 0 < G 0 := (hnn L hL.le).trans_lt hGL
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set d := ((n : ℝ) + 1) / 2 * G 0 + 2 * θ with hd
  obtain ⟨r, s, δ, T, hs, hδ, hT, key⟩ := exists_grid hmono hnn hflat' hL hGL
    (c := n) (d := d) (by linarith) (by rw [hd]; nlinarith)
  refine ⟨r + 2, fun i => grid r s δ T i, by simp [grid], ?_, ?_⟩
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    have hj := j.2
    have hijr : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij'
    have a1 : (i : ℕ) ≤ r → ((i : ℕ) : ℝ) ≤ r := fun h => by exact_mod_cast h
    show grid r s δ T i < grid r s δ T j
    unfold grid
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first | omega | (have := a1 (by omega); nlinarith) | nlinarith
  · set t : Fin (r + 2 + 1) → ℝ := fun i => grid r s δ T i with ht
    have hmonot : ∀ i j : Fin (r + 2 + 1), i < j → t i < t j := by
      intro i j hij
      have hij' : (i : ℕ) < j := hij
      have hj := j.2
      have hijr : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij'
      have a1 : (i : ℕ) ≤ r → ((i : ℕ) : ℝ) ≤ r := fun h => by exact_mod_cast h
      show grid r s δ T i < grid r s δ T j
      unfold grid
      split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first | omega | (have := a1 (by omega); nlinarith) | nlinarith
    have hsm : StrictMono t := fun i j h => hmonot i j h
    set A := eqMat G n θ t with hA
    have hpos : ∀ z : Fin (r + 2 + 1) → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (A *ᵥ z) := fun z hz => by
      rw [hA, quad_form]
      have h1 := hpd _ t hsm.injective z hz
      have h2 : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
      have : 0 < ((n : ℝ) + 1) / 2 := by linarith
      positivity
    have hunit : IsUnit A := by
      rw [← mulVec_injective_iff_isUnit]
      intro y z hyz
      by_contra hne
      have := hpos (y - z) (sub_ne_zero.2 hne)
      rw [mulVec_sub, hyz, sub_self, dotProduct_zero] at this
      exact lt_irrefl _ this
    set x := A⁻¹ *ᵥ (1 : Fin (r + 2 + 1) → ℝ) with hx
    have hAx : A *ᵥ x = 1 := by
      rw [hx, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hunit), one_mulVec]
    have hx0 : x ≠ 0 := fun h => by
      rw [h, mulVec_zero] at hAx
      exact zero_ne_one (congrFun hAx 0)
    have hsum : 0 < (1 : Fin (r + 2 + 1) → ℝ) ⬝ᵥ x := by
      have := hpos x hx0
      rwa [hAx, dotProduct_comm] at this
    obtain ⟨j, hj, hneg⟩ := key (fun j => if h : j < r + 2 + 1 then x ⟨j, h⟩ else 0) (by
      intro i hi
      have h := congrFun hAx ⟨i, hi⟩
      simp only [mulVec, dotProduct, Pi.one_apply] at h
      rw [← h, ← Fin.sum_univ_eq_sum_range
        (fun j => ent G n d (grid r s δ T) i j * (if h : j < r + 2 + 1 then x ⟨j, h⟩ else 0))]
      refine sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]
      congr 1
      simp only [hA, eqMat, Gam, GamLow, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, ent]
      rcases lt_trichotomy (⟨i, hi⟩ : Fin (r + 2 + 1)) j with hlt | heq | hgt
      · have h' : i < (j : ℕ) := hlt
        have := hmonot _ _ hlt
        rw [if_neg h'.ne, if_pos h', if_neg hlt.ne, if_neg hlt.not_gt, if_neg hlt.ne,
          abs_sub_comm, abs_of_pos (by linarith)]
        simp [ht]
      · subst heq
        simp; rw [hd]; ring
      · have h' : (j : ℕ) < i := hgt
        have := hmonot _ _ hgt
        rw [if_neg h'.ne', if_neg h'.not_gt, if_neg hgt.ne', if_pos hgt, abs_of_pos (by linarith)]
        simp [ht]; ring)
    rw [dif_pos hj] at hneg
    refine ⟨⟨j, hj⟩, ?_⟩
    show (1 ⬝ᵥ x)⁻¹ * x ⟨j, hj⟩ < 0
    exact mul_neg_of_pos_of_neg (inv_pos.2 hsum) hneg

end paper

#print axioms flat_kernel_negative_trade
