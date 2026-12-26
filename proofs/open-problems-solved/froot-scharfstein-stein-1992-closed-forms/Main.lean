import Mathlib

/-!
# Froot, Scharfstein & Stein (1992, *Journal of Finance*):
# Global Existence, Uniqueness, and Exact Closed Form of Equations (10)–(13)

This file treats the equations in:
Kenneth A. Froot, David S. Scharfstein, and Jeremy C. Stein,
*"Herd on the Street: Informational Inefficiencies in a Market with Short-Term Speculation"*,
*The Journal of Finance* 47(4), pp. 1461–1484 (September 1992), p. 1471:

> "We have not been able to derive closed form expressions for the endogenous variables
> $\lambda_1, \lambda_2, \delta_a,$ and $\delta_b$. However, it is worth noting from equations
> (12) and (13) that $\lambda_2$ is greater than $\lambda_1$ as we claimed earlier. Provided
> the four equations, (10)–(13), have a solution, we can calculate the expected utilities
> of $a$- and $b$-speculators for any fixed $n_a$ and $n_b$."

**What we prove (unique positive solution, zero `sorry`, zero calculus, standard axioms only; `α = 0` not covered; mixed-sign equilibria with one `δ < 0` can exist for small `α`):**
For **every** parameter tuple `(n_a, n_b, α, σ_a², σ_b², σ_ε²)` with `n_a, n_b ≥ 0`,
`n_a + n_b > 0`, `α ∈ (0, 1]`, and `σ_a², σ_b², σ_ε² > 0`:
1. **`posSolution_to_root`, `root_to_posSolution`:** Setting `t = λ_2 / λ_1 ∈ (1, 2)` and
   `D_i(t) = (n_i + 2) - t (n_i + 1)(1 - 2α)`, positive solutions of (10)–(13) correspond
   bijectively to roots `t ∈ (1, 2)` of the cubic rational equation
   `G(t) = n_a σ_a² ((n_a + 2) - (n_a + 1) t) / D_a(t)² + n_b σ_b² ((n_b + 2) - (n_b + 1) t) / D_b(t)² = 0`
   satisfying `D_a(t) > 0` and `D_b(t) > 0`.
2. **`sym_closed_form`:** Whenever `n_a = n_b = n > 0`, the exact closed-form solution is
   `δ_a = δ_b = δ = σ_ε * √(2 / (n * (σ_a² + σ_b²)))`,
   `λ_1 = 2 / ((n + 2) * δ)`, `λ_2 = 2 / ((n + 1) * δ)` (so `λ_2 / λ_1 = (n + 2) / (n + 1)`,
   completely independent of `α ∈ (0, 1]`).
3. **`single_group_closed_form`:** Whenever `n_a = n > 0` and `n_b = 0`, the exact closed-form
   solution is `δ_a = σ_ε * √(2 / (n * σ_a²))`, `λ_1 = 2 / ((n + 2) * δ_a)`,
   `λ_2 = 2 / ((n + 1) * δ_a)`, `δ_b = 4α / (λ_1 * (2 - (n + 2)(1 - 2α) / (n + 1)))`.
4. **`existsUnique_positive_solution`:** Equations (10)–(13) **always** have a **unique**
   strictly positive solution `(δ_a, δ_b, λ_1, λ_2) > 0`, with `λ_2 / λ_1 ∈ (1, 2)`.
   (Uniqueness is proved purely algebraically: for `α ≤ 1/2` by strict monotonicity of the
   positive ratio `((-u_a)/u_b) · (D_b/D_a)²`, and for `α > 1/2` by strict monotonicity of each
   term `u_i / D_i²` on `[1, 2]`.)
5. **Non-vacuous concrete witnesses:** `concrete_sym_witness` (`n_a = n_b = 1, α = 1/4,
   σ_a² = σ_b² = σ_ε² = 1`) and `concrete_asym_witness` (`n_a = 2, n_b = 1, α = 1/4,
   σ_a² = σ_b² = σ_ε² = 1`).
-/

namespace FrootScharfsteinStein1992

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

/-- Exact Equations (10)–(13) with strict positivity of all four endogenous variables
    (and nonzero denominators). -/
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

/-- Denominator factor `D(n, α, t) = (n + 2) - t (n + 1)(1 - 2α)`. -/
def denom (n α t : ℝ) : ℝ :=
  (n + 2) - t * (n + 1) * (1 - 2 * α)

/-- Numerator factor `u(n, t) = (n + 2) - (n + 1) t`. -/
def numer (n t : ℝ) : ℝ :=
  (n + 2) - (n + 1) * t

/-- Algebraic factorization identity:
    `(2 - t) * D(n, α, t) - 2 α n t = ((n + 2) - (n + 1) t) * (2 - (1 - 2α) t)`. -/
lemma master_factor (n α t : ℝ) :
    (2 - t) * denom n α t - 2 * α * n * t = numer n t * (2 - (1 - 2 * α) * t) := by
  unfold denom numer; ring

/-- The cofactor `2 - (1 - 2α) t` is strictly positive for all `t ∈ (1, 2)` and `α ∈ (0, 1]`. -/
lemma cofactor_pos {α t : ℝ} (hα0 : 0 < α) (ht1 : 1 < t) (ht2 : t < 2) :
    0 < 2 - (1 - 2 * α) * t := by
  by_cases h : 1 - 2 * α ≤ 0
  · nlinarith
  · nlinarith

/-- At `t = (n + 2) / (n + 1)`, `denom n α t = 2 α (n + 2) > 0`. -/
lemma denom_at_ti {n α : ℝ} (hn : 0 ≤ n) (hα : 0 < α) :
    denom n α ((n + 2) / (n + 1)) = 2 * α * (n + 2) ∧ 0 < denom n α ((n + 2) / (n + 1)) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  have heq : denom n α ((n + 2) / (n + 1)) = 2 * α * (n + 2) := by
    unfold denom; field_simp [hn1]; ring
  exact ⟨heq, by rw [heq]; nlinarith⟩

/-- At `t = 1`, `denom n α 1 > 0`. -/
lemma denom_at_one {n α : ℝ} (hn : 0 ≤ n) (hα : 0 < α) :
    0 < denom n α 1 := by
  unfold denom; nlinarith

/-- Reduced rational master function `G(p, t)`. -/
noncomputable def G (p : Params) (t : ℝ) : ℝ :=
  p.na * p.sa2 * numer p.na t / denom p.na p.α t ^ 2 +
  p.nb * p.sb2 * numer p.nb t / denom p.nb p.α t ^ 2

/-- Weighted denominator `A(p, t) = n_a σ_a² / D_a(t) + n_b σ_b² / D_b(t)`. -/
noncomputable def Afn (p : Params) (t : ℝ) : ℝ :=
  p.na * p.sa2 / denom p.na p.α t + p.nb * p.sb2 / denom p.nb p.α t

/-- Reconstruct `(δ_a, δ_b, λ_1, λ_2)` from a root `t ∈ (1, 2)` of `G(p, t) = 0`. -/
noncomputable def solOfT (p : Params) (t : ℝ) : Sol :=
  let l1 := Real.sqrt (4 * p.α * (t - 1) * Afn p t / (p.se2 * t))
  let l2 := t * l1
  let da := 4 * p.α / (l1 * denom p.na p.α t)
  let db := 4 * p.α / (l1 * denom p.nb p.α t)
  ⟨da, db, l1, l2⟩

/-- **Exact Forward Reduction:** Every positive solution `s` of (10)–(13) yields a root
    `t = λ_2 / λ_1 ∈ (1, 2)` of `G(p, t) = 0` with `D_a(t) > 0`, `D_b(t) > 0`, and
    `s = solOfT p t`. -/
theorem posSolution_to_root (p : Params) (s : Sol) (hs : IsPosSolution p s) :
    let t := s.l2 / s.l1
    1 < t ∧ t < 2 ∧ 0 < denom p.na p.α t ∧ 0 < denom p.nb p.α t ∧
    G p t = 0 ∧ s = solOfT p t := by
  dsimp only
  let t := s.l2 / s.l1
  have hl2_eq : s.l2 = t * s.l1 := by dsimp [t]; field_simp [hs.hl1.ne']
  let S := p.na ^ 2 * s.da ^ 2 * p.sa2 + p.nb ^ 2 * s.db ^ 2 * p.sb2
  let N := p.na * s.da * p.sa2 + p.nb * s.db * p.sb2
  have hS_pos : 0 < S := by
    by_cases ha : 0 < p.na
    · have h1 : 0 < p.na ^ 2 * s.da ^ 2 * p.sa2 :=
        mul_pos (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hs.hda)) p.hsa
      have h2 : 0 ≤ p.nb ^ 2 * s.db ^ 2 * p.sb2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.hsb.le
      dsimp [S]; linarith
    · have hb : 0 < p.nb := by linarith [p.hns]
      have h1 : 0 ≤ p.na ^ 2 * s.da ^ 2 * p.sa2 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.hsa.le
      have h2 : 0 < p.nb ^ 2 * s.db ^ 2 * p.sb2 :=
        mul_pos (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hs.hdb)) p.hsb
      dsimp [S]; linarith
  have hN_pos : 0 < N := by
    by_cases ha : 0 < p.na
    · have h1 : 0 < p.na * s.da * p.sa2 := mul_pos (mul_pos ha hs.hda) p.hsa
      have h2 : 0 ≤ p.nb * s.db * p.sb2 := mul_nonneg (mul_nonneg p.hnb hs.hdb.le) p.hsb.le
      dsimp [N]; linarith
    · have hb : 0 < p.nb := by linarith [p.hns]
      have h1 : 0 ≤ p.na * s.da * p.sa2 := mul_nonneg (mul_nonneg p.hna hs.hda.le) p.hsa.le
      have h2 : 0 < p.nb * s.db * p.sb2 := mul_pos (mul_pos hb hs.hdb) p.hsb
      dsimp [N]; linarith
  have hS4 : 0 < S + 4 * p.se2 := by linarith [p.hse]
  have hS2 : 0 < S + 2 * p.se2 := by linarith [p.hse]
  have ht_eq : t = (S + 4 * p.se2) / (S + 2 * p.se2) := by
    dsimp [t]; rw [hs.eq12, hs.eq13]
    change (2 * N / (S + 2 * p.se2)) / (2 * N / (S + 4 * p.se2)) = _
    field_simp [hN_pos.ne', hS4.ne', hS2.ne']
  have ht1 : 1 < t := by rw [ht_eq, one_lt_div hS2]; linarith [p.hse]
  have ht2 : t < 2 := by rw [ht_eq, div_lt_iff₀ hS2]; linarith [hS_pos]
  have hden_a : s.l1 * (p.na + 2) - s.l2 * (p.na + 1) * (1 - 2 * p.α) =
      s.l1 * denom p.na p.α t := by rw [hl2_eq]; unfold denom; ring
  have hden_b : s.l1 * (p.nb + 2) - s.l2 * (p.nb + 1) * (1 - 2 * p.α) =
      s.l1 * denom p.nb p.α t := by rw [hl2_eq]; unfold denom; ring
  have hDa_pos : 0 < denom p.na p.α t := by
    have h1 := hs.eq10; rw [hden_a] at h1
    have hdne : s.l1 * denom p.na p.α t ≠ 0 := by
      intro hz; rw [hz, div_zero] at h1; linarith [hs.hda]
    have hdpos : 0 < s.l1 * denom p.na p.α t := by
      by_contra hle; push Not at hle
      have hlt : s.l1 * denom p.na p.α t < 0 := lt_of_le_of_ne hle hdne
      have : 4 * p.α / (s.l1 * denom p.na p.α t) < 0 := div_neg_of_pos_of_neg (by linarith [p.hα0]) hlt
      linarith [hs.hda]
    exact (mul_pos_iff_of_pos_left hs.hl1).mp hdpos
  have hDb_pos : 0 < denom p.nb p.α t := by
    have h1 := hs.eq11; rw [hden_b] at h1
    have hdne : s.l1 * denom p.nb p.α t ≠ 0 := by
      intro hz; rw [hz, div_zero] at h1; linarith [hs.hdb]
    have hdpos : 0 < s.l1 * denom p.nb p.α t := by
      by_contra hle; push Not at hle
      have hlt : s.l1 * denom p.nb p.α t < 0 := lt_of_le_of_ne hle hdne
      have : 4 * p.α / (s.l1 * denom p.nb p.α t) < 0 := div_neg_of_pos_of_neg (by linarith [p.hα0]) hlt
      linarith [hs.hdb]
    exact (mul_pos_iff_of_pos_left hs.hl1).mp hdpos
  have hda_eq : s.da = 4 * p.α / (s.l1 * denom p.na p.α t) := by rw [hs.eq10, hden_a]
  have hdb_eq : s.db = 4 * p.α / (s.l1 * denom p.nb p.α t) := by rw [hs.eq11, hden_b]
  have hS_t : S = 2 * p.se2 * (2 - t) / (t - 1) := by
    rw [ht_eq]; field_simp [hS2.ne', p.hse.ne']
    have hden : S + p.se2 * 4 - (S + 2 * p.se2) = 2 * p.se2 := by ring
    have hnum : 2 * p.se2 * (2 * (S + 2 * p.se2) - (S + p.se2 * 4)) = 2 * p.se2 * S := by ring
    rw [hden, hnum, mul_div_cancel_left₀ _ (by linarith [p.hse])]
  have hS4_t : S + 4 * p.se2 = 2 * p.se2 * t / (t - 1) := by
    rw [hS_t]; field_simp [(by linarith : t - 1 ≠ 0)]; ring
  let B := p.na ^ 2 * p.sa2 / denom p.na p.α t ^ 2 + p.nb ^ 2 * p.sb2 / denom p.nb p.α t ^ 2
  have hN_A : N = (4 * p.α / s.l1) * Afn p t := by
    dsimp [N, Afn]; rw [hda_eq, hdb_eq]
    field_simp [hs.hl1.ne', hDa_pos.ne', hDb_pos.ne']
  have hS_B : S = (4 * p.α / s.l1) ^ 2 * B := by
    dsimp [S, B]; rw [hda_eq, hdb_eq]
    field_simp [hs.hl1.ne', hDa_pos.ne', hDb_pos.ne']
  have hl1_sq_A : s.l1 ^ 2 = 4 * p.α * (t - 1) * Afn p t / (p.se2 * t) := by
    have h12 : s.l1 * (S + 4 * p.se2) = 2 * N := by
      have := hs.eq12; change s.l1 = 2 * N / (S + 4 * p.se2) at this
      exact (eq_div_iff hS4.ne').mp this
    rw [hS4_t, hN_A] at h12
    have h12' : s.l1 ^ 2 * (2 * p.se2 * t) = 8 * p.α * (t - 1) * Afn p t := by
      have ht1ne : t - 1 ≠ 0 := by linarith
      field_simp [ht1ne, hs.hl1.ne'] at h12; linarith
    rw [eq_div_iff (mul_pos p.hse (by linarith)).ne']
    linarith
  have hl1_sq_B : s.l1 ^ 2 = 8 * p.α ^ 2 * (t - 1) * B / (p.se2 * (2 - t)) := by
    have h2 : S * s.l1 ^ 2 = 16 * p.α ^ 2 * B := by
      rw [hS_B]; field_simp [hs.hl1.ne']; ring
    rw [hS_t] at h2
    have ht1ne : t - 1 ≠ 0 := by linarith
    have ht2ne : 2 - t ≠ 0 := by linarith
    rw [eq_div_iff (mul_pos p.hse (by linarith)).ne']
    field_simp [ht1ne] at h2; linarith
  have hmaster : (2 - t) * Afn p t - 2 * p.α * t * B = 0 := by
    have heq : 4 * p.α * (t - 1) * Afn p t / (p.se2 * t) =
               8 * p.α ^ 2 * (t - 1) * B / (p.se2 * (2 - t)) := hl1_sq_A.symm.trans hl1_sq_B
    have h1 : 4 * p.α * (t - 1) * ((2 - t) * Afn p t - 2 * p.α * t * B) = 0 := by
      field_simp [p.hse.ne', (by linarith : t ≠ 0), (by linarith : 2 - t ≠ 0)] at heq
      have hmul : 4 * p.α * Afn p t * (2 - t) - p.α ^ 2 * t * 8 * B = 0 := by linarith
      calc 4 * p.α * (t - 1) * ((2 - t) * Afn p t - 2 * p.α * t * B)
          = (t - 1) * (4 * p.α * Afn p t * (2 - t) - p.α ^ 2 * t * 8 * B) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    have hfac_ne : 4 * p.α * (t - 1) ≠ 0 := by nlinarith [p.hα0]
    exact (mul_eq_zero.mp h1).resolve_left hfac_ne
  have hG_eq : (2 - t) * Afn p t - 2 * p.α * t * B =
      (2 - (1 - 2 * p.α) * t) * G p t := by
    dsimp [Afn, B, G]
    have hfa := master_factor p.na p.α t
    have hfb := master_factor p.nb p.α t
    field_simp [hDa_pos.ne', hDb_pos.ne']
    linear_combination p.na * p.sa2 * denom p.nb p.α t ^ 2 * hfa +
                       p.nb * p.sb2 * denom p.na p.α t ^ 2 * hfb
  have hG0 : G p t = 0 := by
    rw [hG_eq] at hmaster
    exact (mul_eq_zero.mp hmaster).resolve_left (cofactor_pos p.hα0 ht1 ht2).ne'
  have hl1_val : s.l1 = Real.sqrt (4 * p.α * (t - 1) * Afn p t / (p.se2 * t)) := by
    rw [← hl1_sq_A, Real.sqrt_sq hs.hl1.le]
  refine ⟨ht1, ht2, hDa_pos, hDb_pos, hG0, ?_⟩
  cases s with
  | mk da db l1 l2 =>
    dsimp only [solOfT, t] at hl2_eq hl1_val hda_eq hdb_eq ⊢
    have hda' : da = 4 * p.α / (Real.sqrt (4 * p.α * (l2 / l1 - 1) * Afn p (l2 / l1) / (p.se2 * (l2 / l1))) *
        denom p.na p.α (l2 / l1)) := by rw [← hl1_val]; exact hda_eq
    have hdb' : db = 4 * p.α / (Real.sqrt (4 * p.α * (l2 / l1 - 1) * Afn p (l2 / l1) / (p.se2 * (l2 / l1))) *
        denom p.nb p.α (l2 / l1)) := by rw [← hl1_val]; exact hdb_eq
    have hl2' : l2 = l2 / l1 * Real.sqrt (4 * p.α * (l2 / l1 - 1) * Afn p (l2 / l1) / (p.se2 * (l2 / l1))) := by
      rw [← hl1_val]; exact hl2_eq
    congr 1

/-- **Exact Reverse Reduction:** Every root `t ∈ (1, 2)` of `G(p, t) = 0` with `D_a(t) > 0`
    and `D_b(t) > 0` produces a valid strictly positive solution `solOfT p t` of (10)–(13)
    with `λ_2 / λ_1 = t`. -/
theorem root_to_posSolution (p : Params) {t : ℝ}
    (ht1 : 1 < t) (ht2 : t < 2)
    (hDa : 0 < denom p.na p.α t) (hDb : 0 < denom p.nb p.α t)
    (hG : G p t = 0) :
    IsPosSolution p (solOfT p t) := by
  have hA_pos : 0 < Afn p t := by
    unfold Afn
    have h1 : 0 ≤ p.na * p.sa2 / denom p.na p.α t :=
      div_nonneg (mul_nonneg p.hna p.hsa.le) hDa.le
    have h2 : 0 ≤ p.nb * p.sb2 / denom p.nb p.α t :=
      div_nonneg (mul_nonneg p.hnb p.hsb.le) hDb.le
    by_cases ha : 0 < p.na
    · have : 0 < p.na * p.sa2 / denom p.na p.α t :=
        div_pos (mul_pos ha p.hsa) hDa
      linarith
    · have hb : 0 < p.nb := by linarith [p.hns]
      have : 0 < p.nb * p.sb2 / denom p.nb p.α t :=
        div_pos (mul_pos hb p.hsb) hDb
      linarith
  have hrad_pos : 0 < 4 * p.α * (t - 1) * Afn p t / (p.se2 * t) :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) p.hα0) (by linarith)) hA_pos)
            (mul_pos p.hse (by linarith))
  set l1 := Real.sqrt (4 * p.α * (t - 1) * Afn p t / (p.se2 * t))
  have hl1_pos : 0 < l1 := Real.sqrt_pos.mpr hrad_pos
  have hl1_sq : l1 ^ 2 = 4 * p.α * (t - 1) * Afn p t / (p.se2 * t) := Real.sq_sqrt hrad_pos.le
  set l2 := t * l1
  have hl2_pos : 0 < l2 := mul_pos (by linarith) hl1_pos
  set da := 4 * p.α / (l1 * denom p.na p.α t)
  set db := 4 * p.α / (l1 * denom p.nb p.α t)
  have hda_pos : 0 < da := div_pos (mul_pos (by norm_num) p.hα0) (mul_pos hl1_pos hDa)
  have hdb_pos : 0 < db := div_pos (mul_pos (by norm_num) p.hα0) (mul_pos hl1_pos hDb)
  let B := p.na ^ 2 * p.sa2 / denom p.na p.α t ^ 2 + p.nb ^ 2 * p.sb2 / denom p.nb p.α t ^ 2
  have hmaster : (2 - t) * Afn p t = 2 * p.α * t * B := by
    have hG_eq : (2 - t) * Afn p t - 2 * p.α * t * B =
        (2 - (1 - 2 * p.α) * t) * G p t := by
      dsimp [Afn, B, G]
      have hfa := master_factor p.na p.α t
      have hfb := master_factor p.nb p.α t
      field_simp [hDa.ne', hDb.ne']
      linear_combination p.na * p.sa2 * denom p.nb p.α t ^ 2 * hfa +
                         p.nb * p.sb2 * denom p.na p.α t ^ 2 * hfb
    rw [hG, mul_zero] at hG_eq; linarith
  have hN_eq : p.na * da * p.sa2 + p.nb * db * p.sb2 = (4 * p.α / l1) * Afn p t := by
    dsimp [da, db, Afn]; field_simp [hl1_pos.ne', hDa.ne', hDb.ne']
  have hS_eq : p.na ^ 2 * da ^ 2 * p.sa2 + p.nb ^ 2 * db ^ 2 * p.sb2 =
      (4 * p.α / l1) ^ 2 * B := by
    dsimp [da, db, B]; field_simp [hl1_pos.ne', hDa.ne', hDb.ne']
  have hS_val : p.na ^ 2 * da ^ 2 * p.sa2 + p.nb ^ 2 * db ^ 2 * p.sb2 =
      2 * p.se2 * (2 - t) / (t - 1) := by
    rw [hS_eq]
    have ht1ne : t - 1 ≠ 0 := by linarith
    have htne : t ≠ 0 := by linarith
    have h1 : l1 ^ 2 * (p.se2 * t) = 4 * p.α * (t - 1) * Afn p t :=
      (eq_div_iff (mul_pos p.hse (by linarith)).ne').mp hl1_sq
    rw [div_pow, eq_div_iff ht1ne]
    have h2 : (4 * p.α) ^ 2 * B * (t - 1) * t = 2 * p.se2 * (2 - t) * l1 ^ 2 * t := by
      have h3 : 2 * p.α * t * B = (2 - t) * Afn p t := hmaster.symm
      calc (4 * p.α) ^ 2 * B * (t - 1) * t
          = 8 * p.α * (t - 1) * (2 * p.α * t * B) := by ring
        _ = 8 * p.α * (t - 1) * ((2 - t) * Afn p t) := by rw [h3]
        _ = 2 * (2 - t) * (4 * p.α * (t - 1) * Afn p t) := by ring
        _ = 2 * (2 - t) * (l1 ^ 2 * (p.se2 * t)) := by rw [h1]
        _ = 2 * p.se2 * (2 - t) * l1 ^ 2 * t := by ring
    field_simp [hl1_pos.ne']
    nlinarith [h2, (by linarith : 0 < t)]
  have hS4_val : p.na ^ 2 * da ^ 2 * p.sa2 + p.nb ^ 2 * db ^ 2 * p.sb2 + 4 * p.se2 =
      2 * p.se2 * t / (t - 1) := by
    rw [hS_val]; field_simp [(by linarith : t - 1 ≠ 0)]; ring
  have hS2_val : p.na ^ 2 * da ^ 2 * p.sa2 + p.nb ^ 2 * db ^ 2 * p.sb2 + 2 * p.se2 =
      2 * p.se2 / (t - 1) := by
    rw [hS_val]; field_simp [(by linarith : t - 1 ≠ 0)]; ring
  have heq12 : l1 = 2 * (p.na * da * p.sa2 + p.nb * db * p.sb2) /
      (p.na ^ 2 * da ^ 2 * p.sa2 + p.nb ^ 2 * db ^ 2 * p.sb2 + 4 * p.se2) := by
    rw [hN_eq, hS4_val]
    have ht1ne : t - 1 ≠ 0 := by linarith
    have htne : t ≠ 0 := by linarith
    have h1 : l1 ^ 2 * (p.se2 * t) = 4 * p.α * (t - 1) * Afn p t :=
      (eq_div_iff (mul_pos p.hse (by linarith)).ne').mp hl1_sq
    field_simp [hl1_pos.ne', p.hse.ne', ht1ne, htne]
    linarith
  have heq13 : l2 = 2 * (p.na * da * p.sa2 + p.nb * db * p.sb2) /
      (p.na ^ 2 * da ^ 2 * p.sa2 + p.nb ^ 2 * db ^ 2 * p.sb2 + 2 * p.se2) := by
    rw [hN_eq, hS2_val]
    have ht1ne : t - 1 ≠ 0 := by linarith
    have h1 : l1 ^ 2 * (p.se2 * t) = 4 * p.α * (t - 1) * Afn p t :=
      (eq_div_iff (mul_pos p.hse (by linarith)).ne').mp hl1_sq
    dsimp [l2]
    field_simp [hl1_pos.ne', p.hse.ne', ht1ne]
    linarith
  refine ⟨hda_pos, hdb_pos, hl1_pos, hl2_pos, ?_, ?_, heq12, heq13⟩
  · show da = 4 * p.α / (l1 * (p.na + 2) - l2 * (p.na + 1) * (1 - 2 * p.α))
    dsimp [da, l2]; congr 1; unfold denom; ring
  · show db = 4 * p.α / (l1 * (p.nb + 2) - l2 * (p.nb + 1) * (1 - 2 * p.α))
    dsimp [db, l2]; congr 1; unfold denom; ring

/-! ## Exact Closed Forms: Equal Group Sizes (`n_a = n_b`) and Single Group (`n_b = 0`) -/

/-- **Exact Closed Form (Equal Group Sizes `n_a = n_b = n > 0`):**
    The ratio `λ_2 / λ_1 = (n + 2) / (n + 1)` and all four endogenous variables are
    completely independent of `α ∈ (0, 1]`. -/
theorem sym_closed_form (p : Params) (heq : p.na = p.nb) :
    let n := p.na
    let δ := Real.sqrt (2 * p.se2 / (n * (p.sa2 + p.sb2)))
    let s : Sol := ⟨δ, δ, 2 / ((n + 2) * δ), 2 / ((n + 1) * δ)⟩
    IsPosSolution p s ∧ s.l2 / s.l1 = (n + 2) / (n + 1) := by
  dsimp only
  have hn_pos : 0 < p.na := by linarith [p.hns, heq]
  have hrad : 0 < 2 * p.se2 / (p.na * (p.sa2 + p.sb2)) :=
    div_pos (mul_pos (by norm_num) p.hse) (mul_pos hn_pos (add_pos p.hsa p.hsb))
  set δ := Real.sqrt (2 * p.se2 / (p.na * (p.sa2 + p.sb2)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hrad
  have hδ_sq : δ ^ 2 * (p.na * (p.sa2 + p.sb2)) = 2 * p.se2 := by
    have hsq : δ ^ 2 = 2 * p.se2 / (p.na * (p.sa2 + p.sb2)) := Real.sq_sqrt hrad.le
    rw [hsq, div_mul_cancel₀ _ (mul_pos hn_pos (add_pos p.hsa p.hsb)).ne']
  have hn1 : 0 < p.na + 1 := by linarith
  have hn2 : 0 < p.na + 2 := by linarith
  refine ⟨⟨hδ_pos, hδ_pos, by positivity, by positivity, ?_, ?_, ?_, ?_⟩, ?_⟩
  · field_simp [hδ_pos.ne', hn1.ne', hn2.ne', p.hα0.ne']; ring
  · rw [← heq]; field_simp [hδ_pos.ne', hn1.ne', hn2.ne', p.hα0.ne']; ring
  · rw [← heq]
    have hS : p.na ^ 2 * δ ^ 2 * p.sa2 + p.na ^ 2 * δ ^ 2 * p.sb2 = 2 * p.na * p.se2 := by
      nlinarith [hδ_sq]
    have hN : p.na * δ * p.sa2 + p.na * δ * p.sb2 = 2 * p.se2 / δ := by
      rw [eq_div_iff hδ_pos.ne']; nlinarith [hδ_sq]
    rw [hS, hN]; field_simp [hδ_pos.ne', p.hse.ne', hn2.ne']; ring
  · rw [← heq]
    have hS : p.na ^ 2 * δ ^ 2 * p.sa2 + p.na ^ 2 * δ ^ 2 * p.sb2 = 2 * p.na * p.se2 := by
      nlinarith [hδ_sq]
    have hN : p.na * δ * p.sa2 + p.na * δ * p.sb2 = 2 * p.se2 / δ := by
      rw [eq_div_iff hδ_pos.ne']; nlinarith [hδ_sq]
    rw [hS, hN]; field_simp [hδ_pos.ne', p.hse.ne', hn1.ne']
  · field_simp [hδ_pos.ne', hn1.ne', hn2.ne']

/-- **Exact Closed Form (Single Group `n_a > 0, n_b = 0`):** -/
theorem single_group_closed_form (p : Params) (hb0 : p.nb = 0) :
    let t := (p.na + 2) / (p.na + 1)
    IsPosSolution p (solOfT p t) ∧ (solOfT p t).l2 / (solOfT p t).l1 = t := by
  dsimp only
  have hn_pos : 0 < p.na := by linarith [p.hns, hb0]
  have ht1 : 1 < (p.na + 2) / (p.na + 1) := by rw [one_lt_div (by linarith)]; linarith
  have ht2 : (p.na + 2) / (p.na + 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hDa : 0 < denom p.na p.α ((p.na + 2) / (p.na + 1)) := (denom_at_ti hn_pos.le p.hα0).2
  have hDb : 0 < denom p.nb p.α ((p.na + 2) / (p.na + 1)) := by
    rw [hb0]; unfold denom
    have := cofactor_pos p.hα0 ht1 ht2
    linarith
  have hG : G p ((p.na + 2) / (p.na + 1)) = 0 := by
    unfold G numer; rw [hb0]; field_simp [(by linarith : p.na + 1 ≠ 0)]; ring
  have hsol := root_to_posSolution p ht1 ht2 hDa hDb hG
  refine ⟨hsol, ?_⟩
  change ((p.na + 2) / (p.na + 1) * (solOfT p ((p.na + 2) / (p.na + 1))).l1) /
         (solOfT p ((p.na + 2) / (p.na + 1))).l1 = (p.na + 2) / (p.na + 1)
  exact mul_div_cancel_right₀ _ hsol.hl1.ne'

/-! ## Global Existence and Uniqueness for ALL Parameters -/

/-- Derivative-free strict decrease of `u_i(t) / D_i(t)²` on `[1, 2]` when `α > 1/2`. -/
lemma term_strictAnti_large_alpha {n α t₁ t₂ : ℝ}
    (hn : 0 ≤ n) (hα : 1 / 2 < α) (_hα1 : α ≤ 1)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ < t₂) (ht2 : t₂ ≤ 2)
    (hD1 : 0 < denom n α t₁) (hD2 : 0 < denom n α t₂) :
    numer n t₂ / denom n α t₂ ^ 2 < numer n t₁ / denom n α t₁ ^ 2 := by
  rw [div_lt_div_iff₀ (sq_pos_of_pos hD2) (sq_pos_of_pos hD1)]
  have hfac : numer n t₁ * denom n α t₂ ^ 2 - numer n t₂ * denom n α t₁ ^ 2 =
      (t₂ - t₁) * (n + 1) *
        ((denom n α t₁ - 2 * (1 - 2 * α) * numer n t₁) * denom n α t₂ +
         (denom n α t₂ - 2 * (1 - 2 * α) * numer n t₂) * denom n α t₁) / 2 := by
    unfold numer denom; ring
  have hlin_pos : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → 0 < denom n α t - 2 * (1 - 2 * α) * numer n t := by
    intro t ht_lo ht_hi
    have heq : denom n α t - 2 * (1 - 2 * α) * numer n t =
        -(n + 2) * (1 - 4 * α) + (n + 1) * (1 - 2 * α) * t := by unfold denom numer; ring
    rw [heq]
    have h1 : 0 < -(n + 2) * (1 - 4 * α) + (n + 1) * (1 - 2 * α) * 1 := by nlinarith
    have h2 : 0 < -(n + 2) * (1 - 4 * α) + (n + 1) * (1 - 2 * α) * 2 := by nlinarith
    have hdec : (n + 1) * (1 - 2 * α) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith
  have hb1 := hlin_pos t₁ ht1 (by linarith)
  have hb2 := hlin_pos t₂ (by linarith) ht2
  have hpos : 0 < (t₂ - t₁) * (n + 1) *
      ((denom n α t₁ - 2 * (1 - 2 * α) * numer n t₁) * denom n α t₂ +
       (denom n α t₂ - 2 * (1 - 2 * α) * numer n t₂) * denom n α t₁) / 2 := by
    have : 0 < (denom n α t₁ - 2 * (1 - 2 * α) * numer n t₁) * denom n α t₂ +
               (denom n α t₂ - 2 * (1 - 2 * α) * numer n t₂) * denom n α t₁ := by positivity
    positivity
  linarith

/-- Linear positivity on a closed interval `[a, b]` from positivity at both endpoints. -/
lemma denom_pos_between {n α a b t : ℝ} (hab : a < b)
    (ha : 0 < denom n α a) (hb : 0 < denom n α b)
    (ht1 : a ≤ t) (ht2 : t ≤ b) : 0 < denom n α t := by
  by_cases hta : t = a
  · rwa [hta]
  · have hlen : 0 < b - a := sub_pos.mpr hab
    have h1nn : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht2) hlen.le
    have h2pos : 0 < (t - a) / (b - a) := div_pos (sub_pos.mpr (lt_of_le_of_ne ht1 (Ne.symm hta))) hlen
    have heq : denom n α t =
        ((b - t) / (b - a)) * denom n α a + ((t - a) / (b - a)) * denom n α b := by
      unfold denom; field_simp [hlen.ne']; ring
    rw [heq]
    nlinarith

/-- Helper: strict existence & uniqueness for the asymmetric case `n_a > n_b > 0`. -/
lemma existsUnique_root_gt (p : Params) (hab : p.nb < p.na) (hb : 0 < p.nb) :
    ∃! t : ℝ, 1 < t ∧ t < 2 ∧ 0 < denom p.na p.α t ∧ 0 < denom p.nb p.α t ∧ G p t = 0 := by
  have ha : 0 < p.na := lt_trans hb hab
  let ta := (p.na + 2) / (p.na + 1)
  let tb := (p.nb + 2) / (p.nb + 1)
  have hta_gt1 : 1 < ta := by dsimp [ta]; rw [one_lt_div (by linarith)]; linarith
  have htb_lt2 : tb < 2 := by dsimp [tb]; rw [div_lt_iff₀ (by linarith)]; linarith
  have htatb : ta < tb := by
    dsimp [ta, tb]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hDa_ta : 0 < denom p.na p.α ta := (denom_at_ti ha.le p.hα0).2
  have hDb_tb : 0 < denom p.nb p.α tb := (denom_at_ti hb.le p.hα0).2
  have hDb_pos_on : ∀ t : ℝ, 1 ≤ t → t ≤ tb → 0 < denom p.nb p.α t :=
    fun t ht1 htb => denom_pos_between (lt_trans hta_gt1 htatb) (denom_at_one hb.le p.hα0) hDb_tb ht1 htb
  -- Locate a point thi ∈ (ta, tb] where Da > 0, Db > 0, and G(p, thi) < 0
  have hex_hi : ∃ thi : ℝ, ta < thi ∧ thi ≤ tb ∧ 0 < denom p.na p.α thi ∧
      0 < denom p.nb p.α thi ∧ G p thi < 0 := by
    by_cases hDa_tb : 0 < denom p.na p.α tb
    · refine ⟨tb, htatb, le_rfl, hDa_tb, hDb_tb, ?_⟩
      unfold G
      have hnb_zero : numer p.nb tb = 0 := by
        unfold numer; dsimp [tb]; field_simp [(by linarith : p.nb + 1 ≠ 0)]; ring
      have hna_neg : numer p.na tb < 0 := by
        unfold numer; have : p.na + 2 < (p.na + 1) * tb := by
          have := (div_lt_iff₀ (by linarith : 0 < p.na + 1)).mp htatb; linarith
        linarith
      rw [hnb_zero, mul_zero, zero_div, add_zero]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos ha p.hsa) hna_neg)
        (sq_pos_of_pos hDa_tb)
    · push Not at hDa_tb
      have hslope : 0 < 1 - 2 * p.α := by
        by_contra hle; push Not at hle
        have : denom p.na p.α ta ≤ denom p.na p.α tb := by
          unfold denom
          have : 0 ≤ (tb - ta) * (p.na + 1) * (-(1 - 2 * p.α)) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          linarith
        linarith
      let tp := (p.na + 2) / ((p.na + 1) * (1 - 2 * p.α))
      have hDa_tp : denom p.na p.α tp = 0 := by
        unfold denom; dsimp [tp]; field_simp [(by linarith : p.na + 1 ≠ 0), hslope.ne']; ring
      have hta_tp : ta < tp := by
        have : denom p.na p.α ta - denom p.na p.α tp = (tp - ta) * (p.na + 1) * (1 - 2 * p.α) := by
          unfold denom; ring
        rw [hDa_tp, sub_zero] at this
        have hpos_m : 0 < (p.na + 1) * (1 - 2 * p.α) := mul_pos (by linarith) hslope
        have : 0 < (tp - ta) * ((p.na + 1) * (1 - 2 * p.α)) := by linarith
        linarith [pos_of_mul_pos_left this hpos_m.le]
      have htp_tb : tp ≤ tb := by
        have : denom p.na p.α tp - denom p.na p.α tb = (tb - tp) * (p.na + 1) * (1 - 2 * p.α) := by
          unfold denom; ring
        rw [hDa_tp, zero_sub] at this
        have hpos_m : 0 < (p.na + 1) * (1 - 2 * p.α) := mul_pos (by linarith) hslope
        have : 0 ≤ (tb - tp) * ((p.na + 1) * (1 - 2 * p.α)) := by linarith
        linarith [nonneg_of_mul_nonneg_left this hpos_m]
      let K := p.nb * p.sb2 * (p.nb + 2) / denom p.nb p.α tb ^ 2 + 1
      have hK_pos : 0 < K := by
        have : 0 ≤ p.nb * p.sb2 * (p.nb + 2) / denom p.nb p.α tb ^ 2 :=
          div_nonneg (mul_nonneg (mul_nonneg hb.le p.hsb.le) (by linarith)) (sq_nonneg _)
        dsimp [K]; linarith
      let mid := (ta + tp) / 2
      have hmid_gt : ta < mid := by dsimp [mid]; linarith
      have hmid_lt : mid < tp := by dsimp [mid]; linarith
      let c_num := p.na * p.sa2 * ((p.na + 1) * mid - (p.na + 2))
      have hc_num_pos : 0 < c_num := by
        dsimp [c_num]
        have : p.na + 2 < (p.na + 1) * mid := by
          have := (div_lt_iff₀ (by linarith : 0 < p.na + 1)).mp hmid_gt; linarith
        exact mul_pos (mul_pos ha p.hsa) (sub_pos.mpr this)
      let eps := min ((tp - mid) / 2) (Real.sqrt (c_num / K) / (2 * (p.na + 1) * (1 - 2 * p.α)))
      have heps_pos : 0 < eps := lt_min (by linarith)
        (div_pos (Real.sqrt_pos.mpr (div_pos hc_num_pos hK_pos))
                 (mul_pos (mul_pos (by norm_num) (by linarith)) hslope))
      let thi := tp - eps
      have hthi_gt_mid : mid < thi := by
        dsimp [thi]; have := min_le_left ((tp - mid) / 2) (Real.sqrt (c_num / K) / (2 * (p.na + 1) * (1 - 2 * p.α))); linarith
      have hthi_lt_tp : thi < tp := by dsimp [thi]; linarith
      have hDa_thi : denom p.na p.α thi = eps * (p.na + 1) * (1 - 2 * p.α) := by
        have : denom p.na p.α thi - denom p.na p.α tp = (tp - thi) * (p.na + 1) * (1 - 2 * p.α) := by
          unfold denom; ring
        rw [hDa_tp, sub_zero] at this
        have : tp - thi = eps := by dsimp [thi]; ring
        linarith
      have hDa_thi_pos : 0 < denom p.na p.α thi := by rw [hDa_thi]; positivity
      have hDb_thi_pos : 0 < denom p.nb p.α thi := hDb_pos_on thi (by linarith) (by linarith)
      have hDb_ge : denom p.nb p.α tb ≤ denom p.nb p.α thi := by
        unfold denom
        have hdiff : 0 ≤ (tb - thi) * (p.nb + 1) * (1 - 2 * p.α) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hslope.le
        linarith
      have hterm_b : p.nb * p.sb2 * numer p.nb thi / denom p.nb p.α thi ^ 2 < K := by
        have h1 : numer p.nb thi ≤ p.nb + 2 := by
          unfold numer
          have : 0 ≤ (p.nb + 1) * thi := mul_nonneg (by linarith) (by linarith)
          linarith
        have h2 : denom p.nb p.α tb ^ 2 ≤ denom p.nb p.α thi ^ 2 :=
          sq_le_sq' (by linarith [hDb_tb]) hDb_ge
        have h3 : p.nb * p.sb2 * numer p.nb thi / denom p.nb p.α thi ^ 2 ≤
            p.nb * p.sb2 * (p.nb + 2) / denom p.nb p.α tb ^ 2 := by
          have hnum_le : p.nb * p.sb2 * numer p.nb thi ≤ p.nb * p.sb2 * (p.nb + 2) :=
            mul_le_mul_of_nonneg_left h1 (mul_pos hb p.hsb).le
          exact div_le_div₀ (by exact mul_nonneg (mul_pos hb p.hsb).le (by linarith))
            hnum_le (sq_pos_of_pos hDb_tb) h2
        dsimp [K]; linarith
      have hterm_a : p.na * p.sa2 * numer p.na thi / denom p.na p.α thi ^ 2 < -K := by
        have hDa_sq_lt : denom p.na p.α thi ^ 2 < c_num / K := by
          have heps_le : eps ≤ Real.sqrt (c_num / K) / (2 * (p.na + 1) * (1 - 2 * p.α)) :=
            min_le_right _ _
          have hDa_le : denom p.na p.α thi ≤ Real.sqrt (c_num / K) / 2 := by
            rw [hDa_thi]
            have hpos_m : 0 < (p.na + 1) * (1 - 2 * p.α) := mul_pos (by linarith) hslope
            have hmul := mul_le_mul_of_nonneg_right heps_le hpos_m.le
            have hrhs : Real.sqrt (c_num / K) / (2 * (p.na + 1) * (1 - 2 * p.α)) *
                ((p.na + 1) * (1 - 2 * p.α)) = Real.sqrt (c_num / K) / 2 := by
              field_simp [hpos_m.ne']
            linarith
          have hdiv_pos : 0 < c_num / K := div_pos hc_num_pos hK_pos
          have hsq_pos : 0 < Real.sqrt (c_num / K) := Real.sqrt_pos.mpr hdiv_pos
          have h1 : denom p.na p.α thi ^ 2 ≤ (Real.sqrt (c_num / K) / 2) ^ 2 :=
            sq_le_sq' (by linarith) hDa_le
          have h2 : (Real.sqrt (c_num / K) / 2) ^ 2 = c_num / K / 4 := by
            rw [div_pow, Real.sq_sqrt hdiv_pos.le]; ring
          linarith
        have hnum_lt : p.na * p.sa2 * numer p.na thi < -c_num := by
          dsimp [c_num]; unfold numer
          have hlt_m : (p.na + 1) * mid < (p.na + 1) * thi :=
            mul_lt_mul_of_pos_left hthi_gt_mid (by linarith)
          have := mul_lt_mul_of_pos_left hlt_m (mul_pos ha p.hsa)
          linarith
        rw [div_lt_iff₀ (sq_pos_of_pos hDa_thi_pos)]
        have : -K * denom p.na p.α thi ^ 2 > -c_num := by
          have := mul_lt_mul_of_pos_left hDa_sq_lt hK_pos
          have hrc : K * (c_num / K) = c_num := mul_div_cancel₀ _ hK_pos.ne'
          linarith
        linarith
      exact ⟨thi, by linarith, by linarith, hDa_thi_pos, hDb_thi_pos, by unfold G; linarith⟩
  obtain ⟨thi, hta_hi, hhi_tb, hDa_hi, hDb_hi, hG_hi⟩ := hex_hi
  -- Existence by IVT on [ta, thi]
  have hG_ta : 0 < G p ta := by
    unfold G
    have hna_zero : numer p.na ta = 0 := by
      unfold numer; dsimp [ta]; field_simp [(by linarith : p.na + 1 ≠ 0)]; ring
    have hnb_pos : 0 < numer p.nb ta := by
      unfold numer; have : ta * (p.nb + 1) < p.nb + 2 :=
        (lt_div_iff₀ (by linarith : 0 < p.nb + 1)).mp htatb
      linarith
    rw [hna_zero, mul_zero, zero_div, zero_add]
    exact div_pos (mul_pos (mul_pos hb p.hsb) hnb_pos)
      (sq_pos_of_pos (hDb_pos_on ta hta_gt1.le htatb.le))
  have hcont : ContinuousOn (G p) (Set.Icc ta thi) := by
    have hDa_ne : ∀ t ∈ Set.Icc ta thi, denom p.na p.α t ≠ 0 :=
      fun t ht => (denom_pos_between hta_hi hDa_ta hDa_hi ht.1 ht.2).ne'
    have hDb_ne : ∀ t ∈ Set.Icc ta thi, denom p.nb p.α t ≠ 0 :=
      fun t ht => (hDb_pos_on t (by linarith [ht.1]) (by linarith [ht.2])).ne'
    have hcn_a : Continuous (fun t => p.na * p.sa2 * numer p.na t) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    have hcd_a : Continuous (fun t => denom p.na p.α t ^ 2) :=
      (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const)).pow 2
    have hcn_b : Continuous (fun t => p.nb * p.sb2 * numer p.nb t) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    have hcd_b : Continuous (fun t => denom p.nb p.α t ^ 2) :=
      (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const)).pow 2
    exact (hcn_a.continuousOn.div hcd_a.continuousOn (fun t ht => pow_ne_zero 2 (hDa_ne t ht))).add
          (hcn_b.continuousOn.div hcd_b.continuousOn (fun t ht => pow_ne_zero 2 (hDb_ne t ht)))
  obtain ⟨tstar, htstar, hGstar⟩ :=
    intermediate_value_Icc' hta_hi.le hcont ⟨hG_hi.le, hG_ta.le⟩
  have hDa_star : 0 < denom p.na p.α tstar :=
    denom_pos_between hta_hi hDa_ta hDa_hi htstar.1 htstar.2
  have hDb_star : 0 < denom p.nb p.α tstar :=
    hDb_pos_on tstar (by linarith [htstar.1]) (by linarith [htstar.2])
  -- Prove uniqueness: no two distinct roots in (1, 2) with Da, Db > 0
  refine ⟨tstar, ⟨by linarith [htstar.1], by linarith [htstar.2], hDa_star, hDb_star, hGstar⟩, ?_⟩
  rintro t' ⟨ht'1, ht'2, hDa', hDb', hG'⟩
  -- First every root lies strictly inside (ta, tb)
  have hloc : ∀ t : ℝ, 1 < t → t < 2 → 0 < denom p.na p.α t → 0 < denom p.nb p.α t →
      G p t = 0 → ta < t ∧ t < tb := by
    intro t _ _ hdat hdbt hgt
    constructor
    · by_contra hle; push Not at hle
      have hua : 0 ≤ numer p.na t := by
        unfold numer; have := (le_div_iff₀ (by linarith : 0 < p.na + 1)).mp hle; linarith
      have hub : 0 < numer p.nb t := by
        unfold numer; have := (lt_div_iff₀ (by linarith : 0 < p.nb + 1)).mp (lt_of_le_of_lt hle htatb)
        linarith
      have : 0 < G p t := by
        unfold G
        have h1 : 0 ≤ p.na * p.sa2 * numer p.na t / denom p.na p.α t ^ 2 :=
          div_nonneg (mul_nonneg (mul_nonneg ha.le p.hsa.le) hua) (sq_nonneg _)
        have h2 : 0 < p.nb * p.sb2 * numer p.nb t / denom p.nb p.α t ^ 2 :=
          div_pos (mul_pos (mul_pos hb p.hsb) hub) (sq_pos_of_pos hdbt)
        linarith
      linarith
    · by_contra hge; push Not at hge
      have hub : numer p.nb t ≤ 0 := by
        unfold numer; have := (div_le_iff₀ (by linarith : 0 < p.nb + 1)).mp hge; linarith
      have hua : numer p.na t < 0 := by
        unfold numer; have := (div_lt_iff₀ (by linarith : 0 < p.na + 1)).mp (lt_of_lt_of_le htatb hge)
        linarith
      have : G p t < 0 := by
        unfold G
        have h1 : p.na * p.sa2 * numer p.na t / denom p.na p.α t ^ 2 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos ha p.hsa) hua) (sq_pos_of_pos hdat)
        have h2 : p.nb * p.sb2 * numer p.nb t / denom p.nb p.α t ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_pos hb p.hsb).le hub)
            (sq_nonneg _)
        linarith
      linarith
  have hno_pair : ∀ t₁ t₂ : ℝ, 1 < t₁ → t₁ < t₂ → t₂ < 2 →
      0 < denom p.na p.α t₁ → 0 < denom p.nb p.α t₁ →
      0 < denom p.na p.α t₂ → 0 < denom p.nb p.α t₂ →
      G p t₁ = 0 → G p t₂ = 0 → False := by
    intro t₁ t₂ h1l h12 h2u hda1 hdb1 hda2 hdb2 hg1 hg2
    by_cases hα : 1 / 2 < p.α
    · have ha_lt := term_strictAnti_large_alpha ha.le hα p.hα1 h1l.le h12 h2u.le hda1 hda2
      have hb_lt := term_strictAnti_large_alpha hb.le hα p.hα1 h1l.le h12 h2u.le hdb1 hdb2
      have h1_lt : p.na * p.sa2 * (numer p.na t₂ / denom p.na p.α t₂ ^ 2) <
                   p.na * p.sa2 * (numer p.na t₁ / denom p.na p.α t₁ ^ 2) :=
        mul_lt_mul_of_pos_left ha_lt (mul_pos ha p.hsa)
      have h2_lt : p.nb * p.sb2 * (numer p.nb t₂ / denom p.nb p.α t₂ ^ 2) <
                   p.nb * p.sb2 * (numer p.nb t₁ / denom p.nb p.α t₁ ^ 2) :=
        mul_lt_mul_of_pos_left hb_lt (mul_pos hb p.hsb)
      have : G p t₂ < G p t₁ := by
        unfold G; simp only [mul_div_assoc]; linarith
      linarith
    · push Not at hα
      have h12_α : 0 ≤ 1 - 2 * p.α := by linarith
      obtain ⟨hta1, h1tb⟩ := hloc t₁ h1l (by linarith) hda1 hdb1 hg1
      obtain ⟨hta2, h2tb⟩ := hloc t₂ (by linarith) h2u hda2 hdb2 hg2
      have hua1 : 0 < -numer p.na t₁ := by
        unfold numer; have := (div_lt_iff₀ (by linarith : 0 < p.na + 1)).mp hta1; linarith
      have hua2 : 0 < -numer p.na t₂ := by
        unfold numer; have := (div_lt_iff₀ (by linarith : 0 < p.na + 1)).mp hta2; linarith
      have hub1 : 0 < numer p.nb t₁ := by
        unfold numer; have := (lt_div_iff₀ (by linarith : 0 < p.nb + 1)).mp h1tb; linarith
      have hub2 : 0 < numer p.nb t₂ := by
        unfold numer; have := (lt_div_iff₀ (by linarith : 0 < p.nb + 1)).mp h2tb; linarith
      have hua_inc : -numer p.na t₁ < -numer p.na t₂ := by unfold numer; nlinarith
      have hub_dec : numer p.nb t₂ < numer p.nb t₁ := by unfold numer; nlinarith
      have hratio_inc : denom p.nb p.α t₁ / denom p.na p.α t₁ ≤
          denom p.nb p.α t₂ / denom p.na p.α t₂ := by
        rw [div_le_div_iff₀ hda1 hda2]
        have hdiff : denom p.nb p.α t₂ * denom p.na p.α t₁ -
            denom p.nb p.α t₁ * denom p.na p.α t₂ =
            (t₂ - t₁) * (1 - 2 * p.α) * (p.na - p.nb) := by unfold denom; ring
        have hnn : 0 ≤ (t₂ - t₁) * (1 - 2 * p.α) * (p.na - p.nb) :=
          mul_nonneg (mul_nonneg (by linarith) h12_α) (by linarith)
        linarith
      have hr1 : p.na * p.sa2 * (-numer p.na t₁) / denom p.na p.α t₁ ^ 2 =
          p.nb * p.sb2 * numer p.nb t₁ / denom p.nb p.α t₁ ^ 2 := by
        unfold G at hg1; rw [mul_neg, neg_div]; linarith
      have hr2 : p.na * p.sa2 * (-numer p.na t₂) / denom p.na p.α t₂ ^ 2 =
          p.nb * p.sb2 * numer p.nb t₂ / denom p.nb p.α t₂ ^ 2 := by
        unfold G at hg2; rw [mul_neg, neg_div]; linarith
      have hprod1 : p.na * p.sa2 * (-numer p.na t₁) * (denom p.nb p.α t₁ / denom p.na p.α t₁) ^ 2 =
          p.nb * p.sb2 * numer p.nb t₁ := by
        have h := hr1
        rw [div_eq_div_iff (sq_pos_of_pos hda1).ne' (sq_pos_of_pos hdb1).ne'] at h
        rw [div_pow, mul_div_assoc', div_eq_iff (sq_pos_of_pos hda1).ne']
        linarith
      have hprod2 : p.na * p.sa2 * (-numer p.na t₂) * (denom p.nb p.α t₂ / denom p.na p.α t₂) ^ 2 =
          p.nb * p.sb2 * numer p.nb t₂ := by
        have h := hr2
        rw [div_eq_div_iff (sq_pos_of_pos hda2).ne' (sq_pos_of_pos hdb2).ne'] at h
        rw [div_pow, mul_div_assoc', div_eq_iff (sq_pos_of_pos hda2).ne']
        linarith
      have hsq_le : (denom p.nb p.α t₁ / denom p.na p.α t₁) ^ 2 ≤
          (denom p.nb p.α t₂ / denom p.na p.α t₂) ^ 2 :=
        sq_le_sq' (by linarith [div_pos hdb1 hda1]) hratio_inc
      have hstep1 : p.na * p.sa2 * (-numer p.na t₁) < p.na * p.sa2 * (-numer p.na t₂) :=
        mul_lt_mul_of_pos_left hua_inc (mul_pos ha p.hsa)
      have hmid1 : p.na * p.sa2 * (-numer p.na t₁) * (denom p.nb p.α t₁ / denom p.na p.α t₁) ^ 2 <
          p.na * p.sa2 * (-numer p.na t₂) * (denom p.nb p.α t₁ / denom p.na p.α t₁) ^ 2 :=
        mul_lt_mul_of_pos_right hstep1 (sq_pos_of_pos (div_pos hdb1 hda1))
      have hmid2 : p.na * p.sa2 * (-numer p.na t₂) * (denom p.nb p.α t₁ / denom p.na p.α t₁) ^ 2 ≤
          p.na * p.sa2 * (-numer p.na t₂) * (denom p.nb p.α t₂ / denom p.na p.α t₂) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (mul_pos (mul_pos ha p.hsa) hua2).le
      have hrhs_gt : p.nb * p.sb2 * numer p.nb t₂ < p.nb * p.sb2 * numer p.nb t₁ :=
        mul_lt_mul_of_pos_left hub_dec (mul_pos hb p.hsb)
      linarith
  rcases lt_trichotomy t' tstar with hlt | heq | hgt
  · exact absurd (hno_pair t' tstar ht'1 hlt (by linarith [htstar.2]) hDa' hDb' hDa_star hDb_star hG' hGstar) id
  · exact heq
  · exact absurd (hno_pair tstar t' (by linarith [htstar.1]) hgt ht'2 hDa_star hDb_star hDa' hDb' hGstar hG') id

/-- Swap parameters `(a ↔ b)`. -/
def Params.swap (p : Params) : Params where
  na := p.nb; nb := p.na; α := p.α; sa2 := p.sb2; sb2 := p.sa2; se2 := p.se2
  hna := p.hnb; hnb := p.hna; hns := by linarith [p.hns]
  hα0 := p.hα0; hα1 := p.hα1; hsa := p.hsb; hsb := p.hsa; hse := p.hse

/-- **Main Theorem (`existsUnique_positive_solution`).**
    For **every** `n_a, n_b ≥ 0` with `n_a + n_b > 0`, **every** `α ∈ (0, 1]`, and
    **every** `σ_a², σ_b², σ_ε² > 0`, Equations (10)–(13) of Froot, Scharfstein & Stein (1992)
    have a **unique** strictly positive solution `(δ_a, δ_b, λ_1, λ_2) > 0`, with
    `λ_2 / λ_1 ∈ (1, 2)`. -/
theorem existsUnique_positive_solution (p : Params) :
    ∃! s : Sol, IsPosSolution p s := by
  have hroot_uniq : ∃! t : ℝ, 1 < t ∧ t < 2 ∧ 0 < denom p.na p.α t ∧
      0 < denom p.nb p.α t ∧ G p t = 0 := by
    by_cases hsym : p.na = p.nb
    · have hn_pos : 0 < p.na := by linarith [p.hns, hsym]
      let t0 := (p.na + 2) / (p.na + 1)
      have ht1 : 1 < t0 := by dsimp [t0]; rw [one_lt_div (by linarith)]; linarith
      have ht2 : t0 < 2 := by dsimp [t0]; rw [div_lt_iff₀ (by linarith)]; linarith
      have hDa0 : 0 < denom p.na p.α t0 := (denom_at_ti hn_pos.le p.hα0).2
      have hDb0 : 0 < denom p.nb p.α t0 := by rwa [← hsym]
      have hG0 : G p t0 = 0 := by
        unfold G numer; rw [← hsym]; dsimp [t0]; field_simp [(by linarith : p.na + 1 ≠ 0)]; ring
      refine ⟨t0, ⟨ht1, ht2, hDa0, hDb0, hG0⟩, ?_⟩
      rintro t ⟨_, _, hda, hdb, hg⟩
      unfold G at hg; rw [← hsym] at hg hdb
      have hnum0 : numer p.na t = 0 := by
        have hpos : 0 < (p.na * p.sa2 + p.na * p.sb2) / denom p.na p.α t ^ 2 := by
          have : 0 < p.sa2 + p.sb2 := add_pos p.hsa p.hsb
          have : 0 < p.na * p.sa2 + p.na * p.sb2 := by nlinarith
          positivity
        have hfac : numer p.na t * ((p.na * p.sa2 + p.na * p.sb2) / denom p.na p.α t ^ 2) = 0 := by
          calc numer p.na t * ((p.na * p.sa2 + p.na * p.sb2) / denom p.na p.α t ^ 2)
              = p.na * p.sa2 * numer p.na t / denom p.na p.α t ^ 2 +
                p.na * p.sb2 * numer p.na t / denom p.na p.α t ^ 2 := by ring
            _ = 0 := hg
        exact (mul_eq_zero.mp hfac).resolve_right hpos.ne'
      unfold numer at hnum0; dsimp [t0]
      exact (eq_div_iff (by linarith : p.na + 1 ≠ 0)).mpr (by linarith)
    · by_cases hb0 : p.nb = 0
      · have hn_pos : 0 < p.na := by linarith [p.hns, hb0]
        let t0 := (p.na + 2) / (p.na + 1)
        have ht1 : 1 < t0 := by dsimp [t0]; rw [one_lt_div (by linarith)]; linarith
        have ht2 : t0 < 2 := by dsimp [t0]; rw [div_lt_iff₀ (by linarith)]; linarith
        have hDa0 : 0 < denom p.na p.α t0 := (denom_at_ti hn_pos.le p.hα0).2
        have hDb0 : 0 < denom p.nb p.α t0 := by
          rw [hb0]; unfold denom; linarith [cofactor_pos p.hα0 ht1 ht2]
        have hG0 : G p t0 = 0 := by
          unfold G numer; rw [hb0]; dsimp [t0]; field_simp [(by linarith : p.na + 1 ≠ 0)]; ring
        refine ⟨t0, ⟨ht1, ht2, hDa0, hDb0, hG0⟩, ?_⟩
        rintro t ⟨_, _, hda, _, hg⟩
        unfold G at hg; rw [hb0] at hg; simp only [zero_mul, zero_div, add_zero] at hg
        have hnum0 : numer p.na t = 0 := by
          have := (div_eq_zero_iff.mp hg).resolve_right (sq_pos_of_pos hda).ne'
          exact (mul_eq_zero.mp this).resolve_left (mul_pos hn_pos p.hsa).ne'
        unfold numer at hnum0; dsimp [t0]
        exact (eq_div_iff (by linarith : p.na + 1 ≠ 0)).mpr (by linarith)
      · by_cases ha0 : p.na = 0
        · have hn_pos : 0 < p.nb := by linarith [p.hns, ha0]
          let t0 := (p.nb + 2) / (p.nb + 1)
          have ht1 : 1 < t0 := by dsimp [t0]; rw [one_lt_div (by linarith)]; linarith
          have ht2 : t0 < 2 := by dsimp [t0]; rw [div_lt_iff₀ (by linarith)]; linarith
          have hDb0 : 0 < denom p.nb p.α t0 := (denom_at_ti hn_pos.le p.hα0).2
          have hDa0 : 0 < denom p.na p.α t0 := by
            rw [ha0]; unfold denom; linarith [cofactor_pos p.hα0 ht1 ht2]
          have hG0 : G p t0 = 0 := by
            unfold G numer; rw [ha0]; dsimp [t0]; field_simp [(by linarith : p.nb + 1 ≠ 0)]; ring
          refine ⟨t0, ⟨ht1, ht2, hDa0, hDb0, hG0⟩, ?_⟩
          rintro t ⟨_, _, _, hdb, hg⟩
          unfold G at hg; rw [ha0] at hg; simp only [zero_mul, zero_div, zero_add] at hg
          have hnum0 : numer p.nb t = 0 := by
            have := (div_eq_zero_iff.mp hg).resolve_right (sq_pos_of_pos hdb).ne'
            exact (mul_eq_zero.mp this).resolve_left (mul_pos hn_pos p.hsb).ne'
          unfold numer at hnum0; dsimp [t0]
          exact (eq_div_iff (by linarith : p.nb + 1 ≠ 0)).mpr (by linarith)
        · have ha_pos : 0 < p.na := lt_of_le_of_ne p.hna (Ne.symm ha0)
          have hb_pos : 0 < p.nb := lt_of_le_of_ne p.hnb (Ne.symm hb0)
          rcases lt_or_gt_of_ne hsym with hlt | hgt
          · have hu := existsUnique_root_gt p.swap hlt ha_pos
            obtain ⟨t0, ⟨h1, h2, hda, hdb, hg⟩, huniq⟩ := hu
            refine ⟨t0, ⟨h1, h2, hdb, hda, by unfold G at hg ⊢; dsimp [Params.swap] at hg; linarith⟩, ?_⟩
            rintro t ⟨h1', h2', hda', hdb', hg'⟩
            exact huniq t ⟨h1', h2', hdb', hda', by unfold G at hg' ⊢; dsimp [Params.swap]; linarith⟩
          · exact existsUnique_root_gt p hgt hb_pos
  obtain ⟨t0, ⟨ht1, ht2, hDa, hDb, hG⟩, huniq⟩ := hroot_uniq
  refine ⟨solOfT p t0, root_to_posSolution p ht1 ht2 hDa hDb hG, ?_⟩
  intro s hs
  obtain ⟨ht1', ht2', hDa', hDb', hG', hseq⟩ := posSolution_to_root p s hs
  have ht_eq : s.l2 / s.l1 = t0 := huniq _ ⟨ht1', ht2', hDa', hDb', hG'⟩
  rw [hseq, ht_eq]

/-! ## Non-Vacuous Concrete Witnesses -/

/-- Symmetric benchmark: `n_a = n_b = 1, α = 1/4, σ_a² = σ_b² = σ_ε² = 1`.
    Exact solution: `δ_a = δ_b = 1`, `λ_1 = 2/3`, `λ_2 = 1`! -/
noncomputable def symBench : Params where
  na := 1; nb := 1; α := 1 / 4; sa2 := 1; sb2 := 1; se2 := 1
  hna := by norm_num
  hnb := by norm_num
  hns := by norm_num
  hα0 := by norm_num
  hα1 := by norm_num
  hsa := by norm_num
  hsb := by norm_num
  hse := by norm_num

theorem concrete_sym_witness : IsPosSolution symBench ⟨1, 1, 2 / 3, 1⟩ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    simp only [symBench] <;> norm_num

/-- Asymmetric benchmark: `n_a = 2, n_b = 1, α = 1/4, σ_a² = σ_b² = σ_ε² = 1`.
    Always has a unique strictly positive solution with `λ_2 / λ_1 ∈ (4/3, 3/2)`. -/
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

theorem concrete_asym_witness : ∃! s : Sol, IsPosSolution asymBench s :=
  existsUnique_positive_solution asymBench

#print axioms posSolution_to_root
#print axioms root_to_posSolution
#print axioms sym_closed_form
#print axioms single_group_closed_form
#print axioms existsUnique_positive_solution
#print axioms concrete_sym_witness
#print axioms concrete_asym_witness

end FrootScharfsteinStein1992
