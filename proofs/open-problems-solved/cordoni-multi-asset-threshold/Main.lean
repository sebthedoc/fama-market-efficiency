import Mathlib

/-!
# Cordoni's Multi-Asset Critical Transaction Cost Conjecture

Source:
- Francesco Cordoni, PhD thesis, Scuola Normale Superiore (2020/21), Section 9.2, p. 139, eq. (9.2).
- Francesco Cordoni and Fabrizio Lillo, "Instabilities in Multi-Asset and Multi-Agent Market
  Impact Games", arXiv:2004.03546 (Annals of Operations Research 336, 2024, pp. 505–539),
  Theorem 3.6, Section 5.3.1, and Section 5.3.2, p. 30, eq. (14).

Conjecture: For M ≥ 1 assets, J ≥ 2 traders, exponential decay kernel G(t) = exp(-t) (so G(0) = 1),
equidistant grid T_N = {k/N : k = 0, ..., N}, symmetric positive definite cross-impact matrix Q
with largest eigenvalue λ_max > 0, and commuting Bachelier covariance Σ ⪰ 0 (in particular Σ = Q),
  sup_{N ≥ 1, γ ≥ 0} θ*(M, J, N, γ) = G(0) * (J - 1) * λ_max / 4 = (J - 1) * λ_max / 4.

What this file proves from first principles (zero sorry, zero external axioms):
  1. `gamma_exp_posDef`: the exponential kernel matrix Γ_{a,b} = r^{|a-b|} (0 < r < 1) is strictly
     positive definite (AR(1) telescoping identity).
  2. `phi_posSemidef`: the Bachelier variance matrix Φ_{a,b} = min(a, b) * h (h ≥ 0) is positive
     semidefinite (layer-cake identity).
  3. `Ac_posDef` and `exists_unique_Ac_sol`: the decoupled virtual-asset matrix A_c is strictly
     positive definite and therefore invertible, giving a unique solution of A_c x = 1 with 1ᵀ x > 0.
  4. `exists_nonneg_nullvec`: any square matrix with nonpositive off-diagonal entries and zero
     column sums admits a nonzero nonnegative nullvector (Schur-complement induction).
  5. `Ac_nonneg_of_theta_ge`: if θ ≥ |c - 1| * λ / 4, then the unique solution of A_c x = 1 is
     componentwise nonnegative.
  6. `Ac_neg_of_theta_lt`: if J ≥ 2, N ≥ 1, γ_i ≥ 0, and 0 ≤ θ < (λ / 2) * (J * exp(-1/N) - (J+1)/2),
     then the unique solution of A_J x = 1 has a strictly negative component.
  7. `cordoni_upper_bound`, `cordoni_lower_bound`, and `cordoni_conjecture_eq`:
     the exact equality sup_{N ≥ 1, γ ≥ 0} θ*(M, J, N, γ) = (J - 1) * λ_max / 4.
  8. `oneFactorQ_eigenvalues` and `cordoni_one_factor_eq`:
     for Q = (1 - q) I_M + q e eᵀ (0 < q < 1), λ_max = 1 + q * (M - 1) and the supremum equals
     (J - 1) * (1 + q * (M - 1)) / 4.

Prior results credited (not assumed as axioms here):
- Cordoni & Lillo (2024, Thm. 3.6 & §5.3.1): spectral decoupling of the multi-asset game.
- Deep & Rachev (2026, arXiv:2612.01403v1, Thms. 2.1 & 2.2): single-asset critical thresholds.
-/

namespace CordoniMultiAsset

open scoped BigOperators Matrix

/-- The exponential kernel matrix Γ_{a,b} = r^{|a - b|} on {0, ..., N}. -/
def gammaMat (N : ℕ) (r : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun a b => r ^ (Int.natAbs ((a : ℤ) - (b : ℤ)))

/-- The Bachelier variance matrix Φ_{a,b} = min(a, b) * h on {0, ..., N}. -/
def phiMat (N : ℕ) (h : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun a b => (min a.val b.val : ℝ) * h

/-- The decoupled virtual-asset matrix A_c(λ, γ_i, θ, N) for kernel λ * exp(-t),
step h = 1/N, mode parameter c ≥ 0 (c = J for v, c = 0 for w), risk-aversion weight γ_i ≥ 0,
and transaction cost θ ≥ 0. -/
noncomputable def AcMat (N : ℕ) (lam c gamma_i theta : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let h : ℝ := 1 / (N : ℝ)
  let r : ℝ := Real.exp (-h)
  let Dc : ℝ := (c + 1) / 2 * lam + 2 * theta
  fun a b =>
    if a.val < b.val then lam * r ^ (b.val - a.val) + gamma_i * (a.val : ℝ) * h
    else if b.val < a.val then c * lam * r ^ (a.val - b.val) + gamma_i * (b.val : ℝ) * h
    else Dc + gamma_i * (a.val : ℝ) * h

/-- Backward-causal AR(1) filter F_k = ∑_{j=0}^k r^{k - j} u_j. -/
def arFilter {N : ℕ} (r : ℝ) (u : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.val ≤ k.val), r ^ (k.val - j.val) * u j

/-- Helper: natural-number sum version of the AR(1) quadratic form identity. -/
private lemma ar1_quad_nat (r : ℝ) (u : ℕ → ℝ) : ∀ N : ℕ,
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b) =
    (∑ j ∈ Finset.range (N + 1), r ^ (N - j) * u j) ^ 2 +
      (1 - r ^ 2) * ∑ k ∈ Finset.range N,
        (∑ j ∈ Finset.range (k + 1), r ^ (k - j) * u j) ^ 2 := by
  intro N
  induction N with
  | zero => simp [sq]
  | succ N ih =>
    have hsplit :
        (∑ a ∈ Finset.range (N + 2), ∑ b ∈ Finset.range (N + 2),
          r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b) =
        (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b) +
        2 * r * u (N + 1) * (∑ j ∈ Finset.range (N + 1), r ^ (N - j) * u j) +
        (u (N + 1)) ^ 2 := by
      rw [Finset.sum_range_succ]
      have hinner :
          ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 2),
            r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b =
          (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
            r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b) +
          ∑ a ∈ Finset.range (N + 1), r ^ (N + 1 - a) * u a * u (N + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_range_succ]
        have haN : a ≤ N + 1 := by
          have := Finset.mem_range.mp ha; omega
        have habs : Int.natAbs ((a : ℤ) - ((N + 1 : ℕ) : ℤ)) = N + 1 - a := by omega
        rw [habs]
      have hlast :
          ∑ b ∈ Finset.range (N + 2),
            r ^ (Int.natAbs (((N + 1 : ℕ) : ℤ) - (b : ℤ))) * u (N + 1) * u b =
          (∑ b ∈ Finset.range (N + 1), r ^ (N + 1 - b) * u b * u (N + 1)) +
          (u (N + 1)) ^ 2 := by
        rw [Finset.sum_range_succ]
        have hdiag : Int.natAbs (((N + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) = 0 := by omega
        rw [hdiag, pow_zero, one_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intro b hb
          have hbN : b ≤ N + 1 := by
            have := Finset.mem_range.mp hb; omega
          have habs : Int.natAbs (((N + 1 : ℕ) : ℤ) - (b : ℤ)) = N + 1 - b := by omega
          rw [habs]; ring
        · ring
      have hpow :
          ∑ a ∈ Finset.range (N + 1), r ^ (N + 1 - a) * u a * u (N + 1) =
          r * u (N + 1) * ∑ j ∈ Finset.range (N + 1), r ^ (N - j) * u j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub : N + 1 - a = (N - a) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hinner, hlast, hpow]
      ring
    rw [hsplit, ih]
    rw [Finset.sum_range_succ (fun k => (∑ j ∈ Finset.range (k + 1), r ^ (k - j) * u j) ^ 2) N]
    have hF :
        (∑ j ∈ Finset.range (N + 2), r ^ (N + 1 - j) * u j) =
        r * (∑ j ∈ Finset.range (N + 1), r ^ (N - j) * u j) + u (N + 1) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : N + 1 - j = (N - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hF]
    ring

/-- The exponential kernel matrix Γ_{a,b} = r^{|a - b|} is strictly positive definite for 0 < r < 1. -/
theorem gamma_exp_posDef (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : Fin (N + 1) → ℝ) (hu : u ≠ 0) :
    0 < ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), gammaMat N r a b * u a * u b := by
  let uN : ℕ → ℝ := fun k => if hk : k < N + 1 then u ⟨k, hk⟩ else 0
  have hsum_eq :
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), gammaMat N r a b * u a * u b) =
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * uN a * uN b := by
    have hL :
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), gammaMat N r a b * u a * u b) =
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * uN a * uN b := by
      have hsub : ∀ a : Fin (N + 1),
          (∑ b : Fin (N + 1), gammaMat N r a b * u a * u b) =
          ∑ b ∈ Finset.range (N + 1),
            r ^ (Int.natAbs ((a.val : ℤ) - (b : ℤ))) * uN a.val * uN b := by
        intro a
        refine Finset.sum_bij (fun b _ => b.val) (fun b _ => Finset.mem_range.mpr b.isLt)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) ?_
        intro b _
        simp [gammaMat, uN, Nat.lt_succ_iff.mp a.isLt, Nat.lt_succ_iff.mp b.isLt]
      simp_rw [hsub]
      refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) ?_
      intro a _
      rfl
    exact hL
  rw [hsum_eq, ar1_quad_nat r uN N]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hnonneg :
      0 ≤ (∑ j ∈ Finset.range (N + 1), r ^ (N - j) * uN j) ^ 2 +
        (1 - r ^ 2) * ∑ k ∈ Finset.range N,
          (∑ j ∈ Finset.range (k + 1), r ^ (k - j) * uN j) ^ 2 := by
    positivity
  apply lt_of_le_of_ne hnonneg
  intro hzero
  have hzero' := hzero.symm
  have hsum_sq_zero :
      ∀ k ∈ Finset.range (N + 1), (∑ j ∈ Finset.range (k + 1), r ^ (k - j) * uN j) = 0 := by
    have hF_last : (∑ j ∈ Finset.range (N + 1), r ^ (N - j) * uN j) = 0 := by
      have : (∑ j ∈ Finset.range (N + 1), r ^ (N - j) * uN j) ^ 2 = 0 := by
        have h2 : 0 ≤ (1 - r ^ 2) * ∑ k ∈ Finset.range N,
            (∑ j ∈ Finset.range (k + 1), r ^ (k - j) * uN j) ^ 2 := by positivity
        nlinarith
      exact sq_eq_zero_iff.mp this
    have hF_prev :
        ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), r ^ (k - j) * uN j) ^ 2 = 0 := by
      have h1 : 0 ≤ (∑ j ∈ Finset.range (N + 1), r ^ (N - j) * uN j) ^ 2 := sq_nonneg _
      nlinarith
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkl : k = N
    · subst hkl; exact hF_last
    · have hklt : k < N := by omega
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hF_prev k
        (Finset.mem_range.mpr hklt)
      exact sq_eq_zero_iff.mp hsq
  have hu_zero : ∀ k, k < N + 1 → uN k = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hsum_sq_zero 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))
      simpa using h0
    | succ k ih =>
      intro hk
      have hk1 := hsum_sq_zero (k + 1) (Finset.mem_range.mpr hk)
      rw [Finset.sum_range_succ] at hk1
      have hprev := hsum_sq_zero k (Finset.mem_range.mpr (by omega))
      have hmul :
          (∑ j ∈ Finset.range (k + 1), r ^ (k + 1 - j) * uN j) =
          r * (∑ j ∈ Finset.range (k + 1), r ^ (k - j) * uN j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hmul, hprev, mul_zero, zero_add] at hk1
      simpa using hk1
  apply hu
  ext i
  have hi := hu_zero i.val i.isLt
  simp [uN] at hi
  exact hi (by omega)

/-- The Bachelier variance matrix Φ_{a,b} = min(a, b) * h is positive semidefinite for h ≥ 0. -/
theorem phi_posSemidef (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : Fin (N + 1) → ℝ) :
    0 ≤ ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), phiMat N h a b * u a * u b := by
  have hlayer :
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), phiMat N h a b * u a * u b) =
      h * ∑ m ∈ Finset.range N,
        (∑ a ∈ Finset.univ.filter (fun a : Fin (N + 1) => m + 1 ≤ a.val), u a) ^ 2 := by
    have hcard : ∀ a b : Fin (N + 1),
        ((Finset.range N).filter (fun m => m + 1 ≤ a.val ∧ m + 1 ≤ b.val)).card =
          min a.val b.val := by
      intro a b
      have hfilt : (Finset.range N).filter (fun m => m + 1 ≤ a.val ∧ m + 1 ≤ b.val) =
          Finset.range (min a.val b.val) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt, Finset.card_range]
    calc
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), phiMat N h a b * u a * u b)
          = ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
              h * (∑ m ∈ Finset.range N,
                if m + 1 ≤ a.val ∧ m + 1 ≤ b.val then u a * u b else 0) := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                hcard a b]
            simp only [phiMat]
            push_cast
            ring
      _ = h * ∑ m ∈ Finset.range N, ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
              if m + 1 ≤ a.val ∧ m + 1 ≤ b.val then u a * u b else 0 := by
            simp_rw [← Finset.mul_sum]
            congr 1
            calc
              (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), ∑ m ∈ Finset.range N,
                if m + 1 ≤ a.val ∧ m + 1 ≤ b.val then u a * u b else 0)
                  = ∑ a : Fin (N + 1), ∑ m ∈ Finset.range N, ∑ b : Fin (N + 1),
                      if m + 1 ≤ a.val ∧ m + 1 ≤ b.val then u a * u b else 0 := by
                    apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
              _ = ∑ m ∈ Finset.range N, ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
                      if m + 1 ≤ a.val ∧ m + 1 ≤ b.val then u a * u b else 0 := Finset.sum_comm
      _ = h * ∑ m ∈ Finset.range N,
            (∑ a ∈ Finset.univ.filter (fun a : Fin (N + 1) => m + 1 ≤ a.val), u a) ^ 2 := by
            congr 1
            apply Finset.sum_congr rfl; intro m _
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro a _
            by_cases ha : m + 1 ≤ a.val
            · simp only [ha, true_and, ite_true]
              rw [Finset.sum_filter]
            · simp [ha]
  rw [hlayer]
  positivity

/-- Quadratic-form decomposition of A_c:
    uᵀ A_c u = λ * ((c + 1)/2) * uᵀ Γ u + 2 θ ∑ u_a² + γ_i * uᵀ Φ u. -/
lemma Ac_quad_eq (N : ℕ) (lam c gamma_i theta : ℝ) (u : Fin (N + 1) → ℝ) :
    (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), AcMat N lam c gamma_i theta a b * u a * u b) =
    lam * ((c + 1) / 2) *
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        gammaMat N (Real.exp (-(1 / (N : ℝ)))) a b * u a * u b) +
    2 * theta * (∑ a : Fin (N + 1), (u a) ^ 2) +
    gamma_i * (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), phiMat N (1 / (N : ℝ)) a b * u a * u b) := by
  set h : ℝ := 1 / (N : ℝ)
  set r : ℝ := Real.exp (-h)
  have hsym_diff :
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        (if a.val < b.val then lam * r ^ (b.val - a.val) * u a * u b
         else if b.val < a.val then c * lam * r ^ (a.val - b.val) * u a * u b
         else 0)) =
      lam * ((c + 1) / 2) *
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          (if a.val = b.val then 0 else r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b)) := by
    have hswap :
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          if b.val < a.val then r ^ (a.val - b.val) * u a * u b else 0) =
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          if a.val < b.val then r ^ (b.val - a.val) * u a * u b else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : a.val < b.val
      · simp [hab, mul_comm, mul_left_comm, mul_assoc]
      · simp [hab]
    have hsplitL :
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          (if a.val < b.val then lam * r ^ (b.val - a.val) * u a * u b
           else if b.val < a.val then c * lam * r ^ (a.val - b.val) * u a * u b
           else 0)) =
        lam * (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          if a.val < b.val then r ^ (b.val - a.val) * u a * u b else 0) +
        c * lam * (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          if b.val < a.val then r ^ (a.val - b.val) * u a * u b else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      by_cases h1 : a.val < b.val
      · have h2 : ¬(b.val < a.val) := not_lt_of_gt h1
        simp [h1, h2]; ring
      · by_cases h2 : b.val < a.val
        · simp [h1, h2]; ring
        · simp [h1, h2]
    have hsplitR :
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          (if a.val = b.val then 0 else r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b)) =
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          if a.val < b.val then r ^ (b.val - a.val) * u a * u b else 0) +
        (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          if b.val < a.val then r ^ (a.val - b.val) * u a * u b else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      by_cases h1 : a.val < b.val
      · have h2 : ¬(b.val < a.val) := not_lt_of_gt h1
        have hne : a.val ≠ b.val := ne_of_lt h1
        have habs : Int.natAbs ((a : ℤ) - (b : ℤ)) = b.val - a.val := by omega
        simp [h1, h2, hne, habs]
      · by_cases h2 : b.val < a.val
        · have hne : a.val ≠ b.val := ne_of_gt h2
          have habs : Int.natAbs ((a : ℤ) - (b : ℤ)) = a.val - b.val := by omega
          simp [h1, h2, hne, habs]
        · have heq : a.val = b.val := by omega
          simp [h1, h2, heq]
    rw [hsplitL, hsplitR, hswap]
    ring
  have hdiag :
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), AcMat N lam c gamma_i theta a b * u a * u b) =
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        (if a.val < b.val then lam * r ^ (b.val - a.val) * u a * u b
         else if b.val < a.val then c * lam * r ^ (a.val - b.val) * u a * u b
         else 0)) +
      (lam * ((c + 1) / 2) + 2 * theta) * (∑ a : Fin (N + 1), (u a) ^ 2) +
      gamma_i * (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), phiMat N h a b * u a * u b) := by
    rw [Finset.mul_sum]
    have hdiag' :
        (lam * ((c + 1) / 2) + 2 * theta) * (∑ a : Fin (N + 1), (u a) ^ 2) =
        ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          if a.val = b.val then (lam * ((c + 1) / 2) + 2 * theta) * u a * u b else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      have : (∑ b : Fin (N + 1),
          if a.val = b.val then (lam * ((c + 1) / 2) + 2 * theta) * u a * u b else 0) =
          (lam * ((c + 1) / 2) + 2 * theta) * u a * u a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          have hne : a.val ≠ b.val := fun heq => hb (Fin.ext heq.symm)
          simp [hne]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [this]; ring
    rw [← Finset.mul_sum, hdiag', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    simp only [AcMat, phiMat]
    change _ = _
    have hr_eq : Real.exp (-(1 / (N : ℝ))) = r := rfl
    have hh_eq : (1 / (N : ℝ)) = h := rfl
    by_cases h1 : a.val < b.val
    · have h2 : ¬(b.val < a.val) := not_lt_of_gt h1
      have hne : a.val ≠ b.val := ne_of_lt h1
      have hmin : min (a.val : ℝ) (b.val : ℝ) = (a.val : ℝ) := min_eq_left (by exact_mod_cast le_of_lt h1)
      simp only [h1, h2, hne, ite_true, ite_false]
      rw [hmin]
      simp only [h, r, one_div]
      ring
    · by_cases h2 : b.val < a.val
      · have hne : a.val ≠ b.val := ne_of_gt h2
        have hmin : min (a.val : ℝ) (b.val : ℝ) = (b.val : ℝ) := min_eq_right (by exact_mod_cast le_of_lt h2)
        simp only [h1, h2, hne, ite_true, ite_false]
        rw [hmin]
        simp only [h, r, one_div]
        ring
      · have heq : a.val = b.val := by omega
        have hmin : min (b.val : ℝ) (b.val : ℝ) = (b.val : ℝ) := min_self _
        simp only [heq, lt_self_iff_false, ite_true, ite_false]
        rw [hmin]
        simp only [h, r, one_div]
        ring
  have hgamma_split :
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), gammaMat N r a b * u a * u b) =
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        (if a.val = b.val then 0 else r ^ (Int.natAbs ((a : ℤ) - (b : ℤ))) * u a * u b)) +
      (∑ a : Fin (N + 1), (u a) ^ 2) := by
    have hd :
        (∑ a : Fin (N + 1), (u a) ^ 2) =
        ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), if a.val = b.val then u a * u b else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single a]
      · simp [sq]
      · intro b _ hb
        have hne : a.val ≠ b.val := fun heq => hb (Fin.ext heq.symm)
        simp [hne]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [hd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    by_cases hab : a.val = b.val
    · have h0 : Int.natAbs ((a : ℤ) - (b : ℤ)) = 0 := by omega
      simp [gammaMat, hab, h0]
    · simp [gammaMat, hab]
  rw [hdiag, hsym_diff, hgamma_split]
  ring

/-- A_c is strictly positive definite whenever N ≥ 1, λ > 0, c ≥ 0, γ_i ≥ 0, and θ ≥ 0. -/
theorem Ac_posDef {N : ℕ} (hN : 1 ≤ N) {lam c gamma_i theta : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (hg : 0 ≤ gamma_i) (hth : 0 ≤ theta)
    (u : Fin (N + 1) → ℝ) (hu : u ≠ 0) :
    0 < ∑ a : Fin (N + 1), u a * (AcMat N lam c gamma_i theta).mulVec u a := by
  have hdot :
      (∑ a : Fin (N + 1), u a * (AcMat N lam c gamma_i theta).mulVec u a) =
      ∑ a : Fin (N + 1), ∑ b : Fin (N + 1), AcMat N lam c gamma_i theta a b * u a * u b := by
    apply Finset.sum_congr rfl; intro a _
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hdot, Ac_quad_eq]
  have hh_pos : 0 < 1 / (N : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hr0 : 0 < Real.exp (-(1 / (N : ℝ))) := Real.exp_pos _
  have hr1 : Real.exp (-(1 / (N : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hGpos := gamma_exp_posDef N hr0 hr1 u hu
  have hPnn := phi_posSemidef N (le_of_lt hh_pos) u
  have hterm1 : 0 < lam * ((c + 1) / 2) *
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        gammaMat N (Real.exp (-(1 / (N : ℝ)))) a b * u a * u b) := by
    have : 0 < lam * ((c + 1) / 2) := by nlinarith
    exact mul_pos this hGpos
  have hterm2 : 0 ≤ 2 * theta * (∑ a : Fin (N + 1), (u a) ^ 2) := by positivity
  have hterm3 : 0 ≤ gamma_i *
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1), phiMat N (1 / (N : ℝ)) a b * u a * u b) :=
    mul_nonneg hg hPnn
  linarith

/-- A_c x = 1 has a unique solution x, and it always satisfies ∑ x_a > 0. -/
theorem exists_unique_Ac_sol {N : ℕ} (hN : 1 ≤ N) {lam c gamma_i theta : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (hg : 0 ≤ gamma_i) (hth : 0 ≤ theta) :
    ∃! x : Fin (N + 1) → ℝ, (AcMat N lam c gamma_i theta).mulVec x = (fun _ => 1) := by
  let A := AcMat N lam c gamma_i theta
  have hinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    have hsub : A.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      change A.mulVecLin x - A.mulVecLin y = 0
      exact sub_eq_zero.mpr hxy
    by_contra hne
    have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos := Ac_posDef hN hlam hc hg hth (x - y) hne'
    have hzero : (∑ a : Fin (N + 1), (x - y) a * A.mulVec (x - y) a) = 0 := by
      simp [hsub]
    linarith
  have hsurj : Function.Surjective A.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x, hx⟩ := hsurj (fun _ => 1)
  refine ⟨x, hx, ?_⟩
  intro y hy
  exact hinj (hy.trans hx.symm)

/-- Nonnegative nullvector lemma for zero-column-sum Z-matrices (Schur-complement induction). -/
theorem exists_nonneg_nullvec : ∀ (n : ℕ) (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    (∀ i j : Fin (n + 1), i ≠ j → K i j ≤ 0) →
    (∀ j : Fin (n + 1), ∑ i : Fin (n + 1), K i j = 0) →
    ∃ y : Fin (n + 1) → ℝ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧ K.mulVec y = 0 := by
  intro n
  induction n with
  | zero =>
    intro K _ hcol
    have h00 : K 0 0 = 0 := by
      have := hcol 0
      simpa [Fin.sum_univ_one] using this
    refine ⟨fun _ => 1, fun _ => zero_le_one, ⟨0, one_pos⟩, ?_⟩
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h00]
  | succ n ih =>
    intro K hoff hcol
    let last : Fin (n + 2) := Fin.last (n + 1)
    let p : ℝ := K last last
    have hp_eq : p = -∑ i : Fin (n + 1), K i.castSucc last := by
      have hc := hcol last
      rw [Fin.sum_univ_castSucc] at hc
      linarith
    have hp_nn : 0 ≤ p := by
      rw [hp_eq]
      have hle : ∑ i : Fin (n + 1), K i.castSucc last ≤ 0 :=
        Finset.sum_nonpos (fun i _ => hoff i.castSucc last (Fin.castSucc_ne_last i))
      linarith
    by_cases hp0 : p = 0
    · -- Case 1: entire last column is zero; take y = e_{last}.
      have hlast_zero : ∀ i : Fin (n + 2), K i last = 0 := by
        have hsum0 : ∑ i : Fin (n + 1), (-K i.castSucc last) = 0 := by
          rw [Finset.sum_neg_distrib]
          linarith
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
          have := hoff i.castSucc last (Fin.castSucc_ne_last i); linarith)).mp hsum0
        intro i
        refine Fin.lastCases hp0 ?_ i
        intro i0
        have := hall i0 (Finset.mem_univ i0)
        linarith
      refine ⟨fun i => if i = last then 1 else 0,
        fun i => by by_cases h : i = last <;> simp [h],
        ⟨last, by simp⟩, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, hlast_zero]
    · -- Case 2: p > 0; take the Schur complement S of size (n + 1).
      have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
      let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        fun i j => K i.castSucc j.castSucc - K i.castSucc last * K last j.castSucc / p
      have hS_off : ∀ i j : Fin (n + 1), i ≠ j → S i j ≤ 0 := by
        intro i j hij
        have h1 : K i.castSucc j.castSucc ≤ 0 :=
          hoff i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective _ h))
        have h2 : K i.castSucc last ≤ 0 := hoff i.castSucc last (Fin.castSucc_ne_last i)
        have h3 : K last j.castSucc ≤ 0 := hoff last j.castSucc (Fin.castSucc_ne_last j).symm
        have hprod : 0 ≤ K i.castSucc last * K last j.castSucc := mul_nonneg_of_nonpos_of_nonpos h2 h3
        have hdiv : 0 ≤ K i.castSucc last * K last j.castSucc / p := div_nonneg hprod (le_of_lt hp_pos)
        simp only [S]
        linarith
      have hS_col : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), S i j = 0 := by
        intro j
        have hc := hcol j.castSucc
        rw [Fin.sum_univ_castSucc] at hc
        have hsum_i : ∑ i : Fin (n + 1), K i.castSucc last = -p := by linarith
        simp only [S, Finset.sum_sub_distrib]
        have hfact :
            ∑ i : Fin (n + 1), K i.castSucc last * K last j.castSucc / p =
            (∑ i : Fin (n + 1), K i.castSucc last) * (K last j.castSucc / p) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hfact, hsum_i]
        field_simp [ne_of_gt hp_pos]
        linarith
      obtain ⟨z, hz_nn, ⟨j0, hj0⟩, hz_null⟩ := ih S hS_off hS_col
      let ylast : ℝ := -(∑ j : Fin (n + 1), K last j.castSucc * z j) / p
      let y : Fin (n + 2) → ℝ := Fin.snoc z ylast
      refine ⟨y, ?_, ⟨j0.castSucc, by simp [y, hj0]⟩, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [y, Fin.snoc_last, ylast]
          have hsum_le : ∑ j : Fin (n + 1), K last j.castSucc * z j ≤ 0 :=
            Finset.sum_nonpos (fun j _ =>
              mul_nonpos_of_nonpos_of_nonneg (hoff last j.castSucc (Fin.castSucc_ne_last j).symm)
                (hz_nn j))
          have : 0 ≤ -(∑ j : Fin (n + 1), K last j.castSucc * z j) := by linarith
          exact div_nonneg this (le_of_lt hp_pos)
        · intro i0
          simpa [y] using hz_nn i0
      · ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [Fin.sum_univ_castSucc]
          simp only [y, Fin.snoc_castSucc, Fin.snoc_last, ylast]
          change (∑ j : Fin (n + 1), K (Fin.last (n + 1)) j.castSucc * z j) +
            p * (-(∑ j : Fin (n + 1), K (Fin.last (n + 1)) j.castSucc * z j) / p) = 0
          rw [mul_div_cancel₀ _ (ne_of_gt hp_pos)]
          ring
        · intro i0
          have hi := congrFun hz_null i0
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [Fin.sum_univ_castSucc]
          simp only [y, Fin.snoc_castSucc, Fin.snoc_last, ylast]
          simp only [Matrix.mulVec, dotProduct, S, Pi.zero_apply] at hi
          have heq :
              (∑ j : Fin (n + 1), K i0.castSucc j.castSucc * z j) +
                K i0.castSucc (Fin.last (n + 1)) *
                  (-(∑ j : Fin (n + 1), K (Fin.last (n + 1)) j.castSucc * z j) / p) =
              ∑ j : Fin (n + 1),
                (K i0.castSucc j.castSucc -
                  K i0.castSucc (Fin.last (n + 1)) * K (Fin.last (n + 1)) j.castSucc / p) * z j := by
            have hsub :
                ∑ j : Fin (n + 1),
                  (K i0.castSucc j.castSucc -
                    K i0.castSucc (Fin.last (n + 1)) * K (Fin.last (n + 1)) j.castSucc / p) * z j =
                (∑ j : Fin (n + 1), K i0.castSucc j.castSucc * z j) -
                  ∑ j : Fin (n + 1),
                    K i0.castSucc (Fin.last (n + 1)) * K (Fin.last (n + 1)) j.castSucc / p * z j := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hsub]
            have hterm :
                ∑ j : Fin (n + 1),
                  K i0.castSucc (Fin.last (n + 1)) * K (Fin.last (n + 1)) j.castSucc / p * z j =
                K i0.castSucc (Fin.last (n + 1)) *
                  (∑ j : Fin (n + 1), K (Fin.last (n + 1)) j.castSucc * z j) / p := by
              rw [Finset.mul_sum, Finset.sum_div]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hterm]
            ring
          change (∑ j : Fin (n + 1), K i0.castSucc j.castSucc * z j) +
            K i0.castSucc (Fin.last (n + 1)) *
              (-(∑ j : Fin (n + 1), K (Fin.last (n + 1)) j.castSucc * z j) / p) = 0
          rw [heq]
          exact hi

/-- Second-difference operator T on ℝ^{N+1}. -/
def diff2Vec {N : ℕ} (y : Fin (N + 1) → ℝ) (a : Fin (N + 1)) : ℝ :=
  if h0 : a.val = 0 then
    y a - y ⟨min 1 N, by omega⟩
  else if hN : a.val = N then
    y a - y ⟨N - 1, by omega⟩
  else
    -y ⟨a.val - 1, by omega⟩ + 2 * y a - y ⟨a.val + 1, by omega⟩

/-- Kernel of diff2Vec is spanned by the constant vector (for N ≥ 1). -/
lemma diff2Vec_eq_zero_imp_const {N : ℕ} (hN : 1 ≤ N) (y : Fin (N + 1) → ℝ)
    (hy : diff2Vec y = 0) : ∃ μ : ℝ, ∀ a : Fin (N + 1), y a = μ := by
  refine ⟨y ⟨0, by omega⟩, ?_⟩
  have hstep : ∀ k : ℕ, (hk : k + 1 ≤ N) →
      y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := congrFun hy ⟨0, by omega⟩
      simp only [diff2Vec, dite_true, Pi.zero_apply] at h0
      have hmin : min 1 N = 1 := Nat.min_eq_left hk
      simp only [hmin] at h0
      linarith
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have ha := congrFun hy ⟨k + 1, by omega⟩
      have hne0 : ¬(k + 1 = 0) := by omega
      have hneN : ¬(k + 1 = N) := by omega
      simp only [diff2Vec, hne0, hneN, dite_false, Pi.zero_apply] at ha
      have hsub : k + 1 - 1 = k := by omega
      simp only [hsub] at ha
      linarith
  intro a
  rcases a with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := hstep k (by omega)
    have hp := ih (by omega)
    linarith

/-- Column sums of diff2Vec are zero (telescoping sum, for N ≥ 1). -/
lemma sum_diff2Vec_eq_zero {N : ℕ} (hN : 1 ≤ N) (y : Fin (N + 1) → ℝ) :
    ∑ a : Fin (N + 1), diff2Vec y a = 0 := by
  let f : ℕ → ℝ := fun k => if hk : k < N + 1 then y ⟨k, hk⟩ else 0
  have htel : ∀ M : ℕ, (hM : M < N) →
      (∑ k ∈ Finset.range (M + 1), if hk : k < N + 1 then diff2Vec y ⟨k, hk⟩ else 0) =
      f M - f (M + 1) := by
    intro M
    induction M with
    | zero =>
      intro hM
      have h0 : 0 < N + 1 := by omega
      have h1 : 1 < N + 1 := by omega
      have hmin : min 1 N = 1 := Nat.min_eq_left (by omega)
      rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one]
      simp [diff2Vec, f, h0, hmin, show ¬(N = 0) by omega]
    | succ M ih =>
      intro hM
      rw [Finset.sum_range_succ, ih (by omega)]
      have hne0 : ¬(M + 1 = 0) := by omega
      have hneN : ¬(M + 1 = N) := by omega
      have ha : M < N + 1 := by omega
      have hb : M + 1 < N + 1 := by omega
      have hc : M + 2 < N + 1 := by omega
      simp only [hb, dite_true, diff2Vec, hne0, hneN, dite_false, f, ha, hc]
      have hsub : M + 1 - 1 = M := by omega
      simp only [hsub]
      ring
  have hsum_eq :
      (∑ a : Fin (N + 1), diff2Vec y a) =
      ∑ k ∈ Finset.range (N + 1), if hk : k < N + 1 then diff2Vec y ⟨k, hk⟩ else 0 := by
    refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.isLt)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) ?_
    intro a _
    simp [a.isLt]
  rw [hsum_eq, Finset.sum_range_succ]
  have hprev :
      (∑ k ∈ Finset.range N, if hk : k < N + 1 then diff2Vec y ⟨k, hk⟩ else 0) =
      f (N - 1) - f ((N - 1) + 1) := by
    have hEq : N - 1 + 1 = N := by omega
    have h := htel (N - 1) (by omega)
    simpa only [hEq] using h
  rw [hprev]
  have hlast_lt : N < N + 1 := by omega
  have hne0 : ¬(N = 0) := by omega
  simp only [hlast_lt, dite_true, diff2Vec, hne0, dite_false, f]
  have hm1 : N - 1 < N + 1 := by omega
  have hm2 : N - 1 + 1 = N := by omega
  simp only [hm1, hm2, hlast_lt, dite_true]
  ring

/-- The matrix K = T * A_c obtained by applying diff2Vec to each column of A_c. -/
noncomputable def KMat (N : ℕ) (lam c gamma_i theta : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun a b => diff2Vec (fun i => AcMat N lam c gamma_i theta i b) a

/-- KMat has nonpositive off-diagonal entries whenever θ ≥ |c - 1| * λ / 4. -/
lemma KMat_off_nonpos {N : ℕ} (hN : 1 ≤ N) {lam c gamma_i theta : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (hg : 0 ≤ gamma_i)
    (hth : |c - 1| * lam / 4 ≤ theta)
    (a b : Fin (N + 1)) (hab : a ≠ b) :
    KMat N lam c gamma_i theta a b ≤ 0 := by
  set h : ℝ := 1 / (N : ℝ)
  set r : ℝ := Real.exp (-h)
  set Dc : ℝ := (c + 1) / 2 * lam + 2 * theta
  have hh_pos : 0 < h := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcl : 0 ≤ c * lam := mul_nonneg hc (le_of_lt hlam)
  have hDc_ge1 : lam ≤ Dc := by
    have h1 : |c - 1| ≤ 4 * theta / lam := (le_div_iff₀ hlam).mpr (by linarith)
    have h2 : -(4 * theta / lam) ≤ c - 1 := (abs_le.mp h1).1
    have h3 : (1 - c) * lam ≤ 4 * theta := by
      have := mul_le_mul_of_nonneg_right h2 (le_of_lt hlam)
      rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hlam)] at this
      linarith
    simp only [Dc]; linarith
  have hDc_gec : c * lam ≤ Dc := by
    have h1 : |c - 1| ≤ 4 * theta / lam := (le_div_iff₀ hlam).mpr (by linarith)
    have h2 : c - 1 ≤ 4 * theta / lam := (abs_le.mp h1).2
    have h3 : (c - 1) * lam ≤ 4 * theta := by
      have := mul_le_mul_of_nonneg_right h2 (le_of_lt hlam)
      rw [div_mul_cancel₀ _ (ne_of_gt hlam)] at this
      linarith
    simp only [Dc]; linarith
  simp only [Dc] at hDc_ge1 hDc_gec
  have hab_val : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
  simp only [KMat, diff2Vec]
  by_cases ha0 : a.val = 0
  · simp only [ha0, dite_true]
    have hmin : min 1 N = 1 := Nat.min_eq_left hN
    have hbpos : 0 < b.val := by omega
    simp only [AcMat, ha0, hmin, hbpos, ite_true, ite_false]
    change _ ≤ 0
    rw [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl,
        show (c + 1) / 2 * lam + 2 * theta = Dc from rfl]
    by_cases hb1 : b.val = 1
    · simp only [hb1, lt_self_iff_false, ite_false, Nat.sub_zero, pow_one,
        Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_one]
      have : r ≤ 1 := le_of_lt hr1
      have hgh : 0 ≤ gamma_i * 1 * h := by positivity
      simp only [Dc]
      nlinarith
    · have hbgt1 : 1 < b.val := by omega
      simp only [hbgt1, ite_true, Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero,
        Nat.cast_one]
      have hsub : b.val = (b.val - 1) + 1 := by omega
      have hpow : r ^ b.val ≤ r ^ (b.val - 1) := by
        calc r ^ b.val = r ^ (b.val - 1) * r := by rw [← pow_succ, ← hsub]
          _ ≤ r ^ (b.val - 1) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (pow_nonneg (le_of_lt hr0) _)
          _ = r ^ (b.val - 1) := mul_one _
      have hgh : 0 ≤ gamma_i * 1 * h := by positivity
      have hlam_pow : lam * r ^ b.val ≤ lam * r ^ (b.val - 1) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hlam)
      linarith
  · by_cases haN : a.val = N
    · have hN0 : ¬(N = 0) := by omega
      simp only [haN, hN0, dite_false, dite_true]
      have hb_ltN : b.val < N := by omega
      have hnot_Nb : ¬(N < b.val) := by omega
      simp only [AcMat, haN, hb_ltN, hnot_Nb, ite_true, ite_false]
      simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl]
      by_cases hbNm1 : b.val = N - 1
      · have hnot_self : ¬(N - 1 < N - 1) := lt_irrefl _
        simp only [hbNm1, hnot_self, ite_false]
        have hsub : N - (N - 1) = 1 := by omega
        simp only [hsub, pow_one]
        have : r ≤ 1 := le_of_lt hr1
        have hr_nn : 0 ≤ c * lam * (1 - r) := by positivity
        nlinarith
      · have hb_lt_Nm1 : b.val < N - 1 := by omega
        have hnot_gt : ¬(N - 1 < b.val) := by omega
        simp only [hb_lt_Nm1, hnot_gt, ite_true, ite_false]
        have hsub : N - b.val = (N - 1 - b.val) + 1 := by omega
        have hpow : r ^ (N - b.val) ≤ r ^ (N - 1 - b.val) := by
          calc r ^ (N - b.val) = r ^ (N - 1 - b.val) * r := by rw [← pow_succ, ← hsub]
            _ ≤ r ^ (N - 1 - b.val) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (pow_nonneg (le_of_lt hr0) _)
            _ = r ^ (N - 1 - b.val) := mul_one _
        have : c * lam * r ^ (N - b.val) ≤ c * lam * r ^ (N - 1 - b.val) :=
          mul_le_mul_of_nonneg_left hpow hcl
        linarith
    · -- Interior row: 1 ≤ a ≤ N - 1
      simp only [ha0, haN, dite_false]
      by_cases hba : a.val < b.val
      · by_cases hba1 : b.val = a.val + 1
        · have hm1 : a.val - 1 < b.val := by omega
          have hnot_b_a : ¬(b.val < a.val) := by omega
          have hnot_b_a1 : ¬(a.val + 1 < b.val) := by omega
          have hnot_a1_b : ¬(b.val < a.val + 1) := by omega
          simp only [AcMat, hm1, hba, hnot_b_a, hnot_b_a1, hnot_a1_b, ite_true, ite_false]
          simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl]
          have hs1 : b.val - (a.val - 1) = 2 := by omega
          have hs2 : b.val - a.val = 1 := by omega
          simp only [hs1, hs2, pow_one]
          have hcast : ((a.val - 1 : ℕ) : ℝ) + ((a.val + 1 : ℕ) : ℝ) = 2 * (a.val : ℝ) := by
            have : (a.val - 1) + (a.val + 1) = 2 * a.val := by omega
            exact_mod_cast this
          have hconv : 0 ≤ (1 - r) ^ 2 := sq_nonneg (1 - r)
          have hgam : -(gamma_i * ((a.val - 1 : ℕ) : ℝ) * h) + 2 * (gamma_i * (a.val : ℝ) * h) -
              (gamma_i * ((a.val + 1 : ℕ) : ℝ) * h) = 0 := by
            have := congrArg (fun t => gamma_i * t * h) hcast
            linarith
          have hlam_conv : -lam * r ^ 2 + 2 * lam * r - lam = -lam * (1 - r) ^ 2 := by ring
          nlinarith
        · have hm1 : a.val - 1 < b.val := by omega
          have hp1 : a.val + 1 < b.val := by omega
          simp only [AcMat, hm1, hba, hp1, ite_true]
          simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl]
          have hs1 : b.val - (a.val - 1) = (b.val - (a.val + 1)) + 2 := by omega
          have hs2 : b.val - a.val = (b.val - (a.val + 1)) + 1 := by omega
          have hcast : ((a.val - 1 : ℕ) : ℝ) + ((a.val + 1 : ℕ) : ℝ) = 2 * (a.val : ℝ) := by
            have : (a.val - 1) + (a.val + 1) = 2 * a.val := by omega
            exact_mod_cast this
          have hpow : -r ^ (b.val - (a.val - 1)) + 2 * r ^ (b.val - a.val) -
              r ^ (b.val - (a.val + 1)) =
              -r ^ (b.val - (a.val + 1)) * (1 - r) ^ 2 := by
            rw [hs1, hs2, pow_add, pow_add, pow_one]; ring
          have hnonneg : 0 ≤ lam * (r ^ (b.val - (a.val + 1)) * (1 - r) ^ 2) := by positivity
          have hgam : -(gamma_i * ((a.val - 1 : ℕ) : ℝ) * h) + 2 * (gamma_i * (a.val : ℝ) * h) -
              (gamma_i * ((a.val + 1 : ℕ) : ℝ) * h) = 0 := by
            have := congrArg (fun t => gamma_i * t * h) hcast
            linarith
          have hmul := congrArg (fun t => lam * t) hpow
          linarith
      · have hblt : b.val < a.val := by omega
        by_cases hba1 : b.val = a.val - 1
        · have hnot_m1 : ¬(a.val - 1 < b.val) := by omega
          have hnot_b_m1 : ¬(b.val < a.val - 1) := by omega
          have hnot_a_b : ¬(a.val < b.val) := by omega
          have hblt_p1 : b.val < a.val + 1 := by omega
          have hnot_p1_b : ¬(a.val + 1 < b.val) := by omega
          simp only [AcMat, hnot_m1, hnot_b_m1, hnot_a_b, hblt, hnot_p1_b, hblt_p1,
            ite_true, ite_false]
          simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl]
          have hs1 : a.val - b.val = 1 := by omega
          have hs2 : a.val + 1 - b.val = 2 := by omega
          simp only [hs1, hs2, pow_one]
          have hcast : ((a.val - 1 : ℕ) : ℝ) = (b.val : ℝ) := by exact_mod_cast hba1.symm
          rw [hcast]
          have hconv : 0 ≤ (1 - r) ^ 2 := sq_nonneg (1 - r)
          nlinarith
        · have hbm1 : b.val < a.val - 1 := by omega
          have hnot_m1 : ¬(a.val - 1 < b.val) := by omega
          have hnot_a_b : ¬(a.val < b.val) := by omega
          have hnot_p1_b : ¬(a.val + 1 < b.val) := by omega
          have hbp1 : b.val < a.val + 1 := by omega
          simp only [AcMat, hnot_m1, hbm1, hnot_a_b, hblt, hnot_p1_b, hbp1, ite_true, ite_false]
          simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl]
          have hs1 : a.val - b.val = (a.val - 1 - b.val) + 1 := by omega
          have hs2 : a.val + 1 - b.val = (a.val - 1 - b.val) + 2 := by omega
          have hpow : -r ^ (a.val - 1 - b.val) + 2 * r ^ (a.val - b.val) -
              r ^ (a.val + 1 - b.val) =
              -r ^ (a.val - 1 - b.val) * (1 - r) ^ 2 := by
            rw [hs1, hs2, pow_add, pow_add, pow_one]; ring
          have hnonneg : 0 ≤ r ^ (a.val - 1 - b.val) * (1 - r) ^ 2 := by positivity
          nlinarith

/-- Column sums of KMat are zero. -/
lemma KMat_col_sum_zero {N : ℕ} (hN : 1 ≤ N) (lam c gamma_i theta : ℝ) (b : Fin (N + 1)) :
    ∑ a : Fin (N + 1), KMat N lam c gamma_i theta a b = 0 :=
  sum_diff2Vec_eq_zero hN (fun i => AcMat N lam c gamma_i theta i b)

/-- Upper bound for a single virtual asset: if θ ≥ |c - 1| * λ / 4, then the unique solution
of A_c x = 1 is componentwise nonnegative and has strictly positive sum. -/
theorem Ac_nonneg_of_theta_ge {N : ℕ} (hN : 1 ≤ N) {lam c gamma_i theta : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) (hg : 0 ≤ gamma_i) (hth : |c - 1| * lam / 4 ≤ theta) :
    ∀ x : Fin (N + 1) → ℝ,
      (AcMat N lam c gamma_i theta).mulVec x = (fun _ => 1) →
      (∀ a, 0 ≤ x a) ∧ 0 < ∑ a, x a := by
  have hth_nn : 0 ≤ theta := by
    have : 0 ≤ |c - 1| * lam / 4 := by positivity
    linarith
  obtain ⟨y, hy_nn, ⟨j0, hj0⟩, hy_null⟩ :=
    exists_nonneg_nullvec N (KMat N lam c gamma_i theta)
      (KMat_off_nonpos hN hlam hc hg hth)
      (KMat_col_sum_zero hN lam c gamma_i theta)
  have hAy_diff : diff2Vec ((AcMat N lam c gamma_i theta).mulVec y) = 0 := by
    ext a
    have ha := congrFun hy_null a
    simp only [Matrix.mulVec, dotProduct, KMat, Pi.zero_apply] at ha ⊢
    simp only [diff2Vec] at ha ⊢
    by_cases ha0 : a.val = 0
    · simp only [ha0, dite_true, Matrix.mulVec, dotProduct] at ha ⊢
      have hlin :
          ∑ x : Fin (N + 1), AcMat N lam c gamma_i theta a x * y x -
            ∑ x : Fin (N + 1), AcMat N lam c gamma_i theta ⟨min 1 N, by omega⟩ x * y x =
          ∑ x : Fin (N + 1),
            (AcMat N lam c gamma_i theta a x -
              AcMat N lam c gamma_i theta ⟨min 1 N, by omega⟩ x) * y x := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; ring
      rw [hlin]; exact ha
    · by_cases haN : a.val = N
      · have hN0 : ¬(N = 0) := by omega
        simp only [haN, hN0, dite_false, dite_true, Matrix.mulVec, dotProduct] at ha ⊢
        have hlin :
            ∑ x : Fin (N + 1), AcMat N lam c gamma_i theta a x * y x -
              ∑ x : Fin (N + 1), AcMat N lam c gamma_i theta ⟨N - 1, by omega⟩ x * y x =
            ∑ x : Fin (N + 1),
              (AcMat N lam c gamma_i theta a x -
                AcMat N lam c gamma_i theta ⟨N - 1, by omega⟩ x) * y x := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; ring
        rw [hlin]; exact ha
      · simp only [ha0, haN, dite_false, Matrix.mulVec, dotProduct] at ha ⊢
        have hlin :
            -∑ x : Fin (N + 1), AcMat N lam c gamma_i theta ⟨a.val - 1, by omega⟩ x * y x +
              2 * ∑ x : Fin (N + 1), AcMat N lam c gamma_i theta a x * y x -
              ∑ x : Fin (N + 1), AcMat N lam c gamma_i theta ⟨a.val + 1, by omega⟩ x * y x =
            ∑ x : Fin (N + 1),
              (-AcMat N lam c gamma_i theta ⟨a.val - 1, by omega⟩ x +
                2 * AcMat N lam c gamma_i theta a x -
                AcMat N lam c gamma_i theta ⟨a.val + 1, by omega⟩ x) * y x := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro x _; ring
        rw [hlin]
        exact ha
  obtain ⟨μ, hμ⟩ := diff2Vec_eq_zero_imp_const hN _ hAy_diff
  have hAy_eq : (AcMat N lam c gamma_i theta).mulVec y = fun _ => μ := funext hμ
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0] at hj0; exact lt_irrefl 0 hj0
  have hpos_quad := Ac_posDef hN hlam hc hg hth_nn y hy_ne
  rw [hAy_eq] at hpos_quad
  have hsum_y_pos : 0 < ∑ a : Fin (N + 1), y a :=
    Finset.sum_pos' (fun a _ => hy_nn a) ⟨j0, Finset.mem_univ j0, hj0⟩
  have hquad_eq : (∑ a : Fin (N + 1), y a * μ) = μ * (∑ a : Fin (N + 1), y a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hquad_eq] at hpos_quad
  have hμ_pos : 0 < μ := by nlinarith
  have hscaled_sol : (AcMat N lam c gamma_i theta).mulVec (fun a => y a / μ) = fun _ => 1 := by
    ext a
    have ha := congrFun hAy_eq a
    simp only [Matrix.mulVec, dotProduct] at ha ⊢
    have : (∑ b : Fin (N + 1), AcMat N lam c gamma_i theta a b * (y b / μ)) =
        (∑ b : Fin (N + 1), AcMat N lam c gamma_i theta a b * y b) / μ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro b _; ring
    rw [this, ha, div_self (ne_of_gt hμ_pos)]
  intro x hx
  obtain ⟨_, _, huniq⟩ := exists_unique_Ac_sol hN hlam hc hg hth_nn
  have hxeq : x = fun a => y a / μ := (huniq x hx).trans (huniq _ hscaled_sol).symm
  rw [hxeq]
  refine ⟨fun a => div_nonneg (hy_nn a) (le_of_lt hμ_pos), ?_⟩
  rw [← Finset.sum_div]
  exact div_pos hsum_y_pos hμ_pos

/-- First-row oscillation theorem: if J ≥ 2, N ≥ 1, λ > 0, γ_i ≥ 0, and
    0 ≤ θ < (λ / 2) * (J * exp(-1/N) - (J + 1)/2),
then the unique solution of A_J x = 1 has a strictly negative component. -/
theorem Ac_neg_of_theta_lt {N : ℕ} (hN : 1 ≤ N) {lam J gamma_i theta : ℝ}
    (hlam : 0 < lam) (hJ : 2 ≤ J) (hg : 0 ≤ gamma_i) (hth_nn : 0 ≤ theta)
    (hth_lt : theta < (lam / 2) * (J * Real.exp (-(1 / (N : ℝ))) - (J + 1) / 2))
    (x : Fin (N + 1) → ℝ)
    (hx : (AcMat N lam J gamma_i theta).mulVec x = (fun _ => 1)) :
    ∃ a : Fin (N + 1), x a < 0 := by
  by_contra hall
  push Not at hall
  set h : ℝ := 1 / (N : ℝ)
  set r : ℝ := Real.exp (-h)
  set DJ : ℝ := (J + 1) / 2 * lam + 2 * theta
  have hh_pos : 0 < h := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrow0 := congrFun hx ⟨0, by omega⟩
  have hrow1 := congrFun hx ⟨1, by omega⟩
  have hdiff :
      ∑ b : Fin (N + 1),
        (AcMat N lam J gamma_i theta ⟨0, by omega⟩ b -
          AcMat N lam J gamma_i theta ⟨1, by omega⟩ b) * x b = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    change (AcMat N lam J gamma_i theta).mulVec x ⟨0, by omega⟩ -
      (AcMat N lam J gamma_i theta).mulVec x ⟨1, by omega⟩ = 0
    rw [hrow0, hrow1, sub_self]
  have hcoef_neg : ∀ b : Fin (N + 1),
      AcMat N lam J gamma_i theta ⟨0, by omega⟩ b -
        AcMat N lam J gamma_i theta ⟨1, by omega⟩ b < 0 := by
    intro b
    by_cases hb0 : b.val = 0
    · have hnot10 : ¬((1 : ℕ) < 0) := by omega
      simp only [AcMat, hb0, lt_self_iff_false, zero_lt_one, hnot10, ite_true, ite_false,
        Nat.sub_zero, pow_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl]
      have hDJ_lt : (J + 1) / 2 * lam + 2 * theta < J * lam * r := by linarith
      linarith
    · by_cases hb1 : b.val = 1
      · simp only [AcMat, hb1, zero_lt_one, lt_self_iff_false, ite_true, ite_false,
          Nat.sub_zero, pow_one, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_one]
        simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl]
        have hgh : 0 ≤ gamma_i * 1 * h := by positivity
        nlinarith
      · have hbgt1 : 1 < b.val := by omega
        have hbpos : 0 < b.val := by omega
        simp only [AcMat, hbpos, hbgt1, ite_true, Nat.sub_zero, Nat.cast_zero, mul_zero,
          zero_mul, add_zero, Nat.cast_one]
        simp only [show 1 / (N : ℝ) = h from rfl, show Real.exp (-h) = r from rfl,
                   show (J + 1) / 2 * lam + 2 * theta = DJ from rfl]
        have hsub : b.val = (b.val - 1) + 1 := by omega
        have hpow : r ^ b.val < r ^ (b.val - 1) := by
          calc r ^ b.val = r ^ (b.val - 1) * r := by rw [← pow_succ, ← hsub]
            _ < r ^ (b.val - 1) * 1 := mul_lt_mul_of_pos_left hr1 (pow_pos hr0 _)
            _ = r ^ (b.val - 1) := mul_one _
        nlinarith
  have hterm_le : ∀ b : Fin (N + 1),
      (AcMat N lam J gamma_i theta ⟨0, by omega⟩ b -
        AcMat N lam J gamma_i theta ⟨1, by omega⟩ b) * x b ≤ 0 := fun b =>
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hcoef_neg b)) (hall b)
  have hall_term0 := (Finset.sum_eq_zero_iff_of_nonpos (fun b _ => hterm_le b)).mp hdiff
  have hx_zero : x = 0 := by
    ext b
    have hb := hall_term0 b (Finset.mem_univ b)
    rcases mul_eq_zero.mp hb with hc | hxb
    · exact (ne_of_lt (hcoef_neg b) hc).elim
    · exact hxb
  rw [hx_zero] at hrow0
  simp [Matrix.mulVec, dotProduct] at hrow0

/-- Multi-asset stability condition: for every virtual asset i ∈ Fin M, both the common-inventory
fundamental vector v_i (solution of A_J x = 1) and the zero-sum-inventory fundamental vector w_i
(solution of A_0 x = 1) are componentwise nonnegative. (By Cordoni & Lillo 2024, Thm. 3.6 and
§5.3.1, this is equivalent to nonnegativity of the normalized fundamental solutions v_i / ∑ v_i
and w_i / ∑ w_i, since ∑ x_a > 0 always holds by positive definiteness of A_c.) -/
def isStable (M N : ℕ) (J gamma theta : ℝ) (lam sig2 : Fin M → ℝ) : Prop :=
  ∀ i : Fin M,
    (∀ x : Fin (N + 1) → ℝ,
      (AcMat N (lam i) J (gamma * sig2 i) theta).mulVec x = (fun _ => 1) →
      ∀ a, 0 ≤ x a) ∧
    (∀ x : Fin (N + 1) → ℝ,
      (AcMat N (lam i) 0 (gamma * sig2 i) theta).mulVec x = (fun _ => 1) →
      ∀ a, 0 ≤ x a)

/-- The critical transaction cost θ*(M, J, N, γ) = inf {θ ≥ 0 : isStable ... θ}. -/
noncomputable def thetaStar (M N : ℕ) (J gamma : ℝ) (lam sig2 : Fin M → ℝ) : ℝ :=
  sInf {theta : ℝ | 0 ≤ theta ∧ isStable M N J gamma theta lam sig2}

/-- Maximum eigenvalue λ_max = max_i λ_i of the cross-impact matrix Q (for M ≥ 1). -/
noncomputable def lamMax {M : ℕ} (hM : 0 < M) (lam : Fin M → ℝ) : ℝ :=
  (Finset.univ.image lam).max' (by
    exact ⟨lam ⟨0, hM⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)

/-- Every eigenvalue λ_i is ≤ λ_max, and some mode m achieves λ_m = λ_max. -/
lemma lamMax_spec {M : ℕ} (hM : 0 < M) (lam : Fin M → ℝ) :
    (∀ i : Fin M, lam i ≤ lamMax hM lam) ∧ (∃ m : Fin M, lam m = lamMax hM lam) := by
  constructor
  · intro i
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · have hmem := Finset.max'_mem (Finset.univ.image lam)
      ⟨lam ⟨0, hM⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact Finset.mem_image.mp hmem |>.imp (fun m hm => hm.2)

/-- Uniform upper bound: θ ≥ (J - 1) * λ_max / 4 implies stability for all N ≥ 1 and γ ≥ 0. -/
theorem cordoni_upper_bound {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) {J gamma theta : ℝ}
    (hJ : 2 ≤ J) (hg : 0 ≤ gamma)
    {lam sig2 : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (hsig : ∀ i, 0 ≤ sig2 i)
    (hth : (J - 1) * lamMax hM lam / 4 ≤ theta) :
    isStable M N J gamma theta lam sig2 := by
  intro i
  have hle : lam i ≤ lamMax hM lam := (lamMax_spec hM lam).1 i
  have hgi : 0 ≤ gamma * sig2 i := mul_nonneg hg (hsig i)
  have hth_v : |J - 1| * lam i / 4 ≤ theta := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hth_w : |(0 : ℝ) - 1| * lam i / 4 ≤ theta := by
    have hlam_pos : 0 < lam i := hlam i
    have hlamMax_pos : 0 < lamMax hM lam := lt_of_lt_of_le hlam_pos hle
    norm_num
    nlinarith
  constructor
  · intro x hx
    exact (Ac_nonneg_of_theta_ge hN (hlam i) (by linarith) hgi hth_v x hx).1
  · intro x hx
    exact (Ac_nonneg_of_theta_ge hN (hlam i) (le_refl 0) hgi hth_w x hx).1

/-- Grid lower bound: θ < (λ_max / 2) * (J * exp(-1/N) - (J + 1)/2) implies instability. -/
theorem cordoni_lower_bound {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) {J gamma theta : ℝ}
    (hJ : 2 ≤ J) (hg : 0 ≤ gamma) (hth_nn : 0 ≤ theta)
    {lam sig2 : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (hsig : ∀ i, 0 ≤ sig2 i)
    (hth_lt : theta < (lamMax hM lam / 2) * (J * Real.exp (-(1 / (N : ℝ))) - (J + 1) / 2)) :
    ¬ isStable M N J gamma theta lam sig2 := by
  obtain ⟨m, hm⟩ := (lamMax_spec hM lam).2
  intro hst
  have hgm : 0 ≤ gamma * sig2 m := mul_nonneg hg (hsig m)
  have hJ_nn : 0 ≤ J := by linarith
  obtain ⟨x, hx, _⟩ := exists_unique_Ac_sol hN (hlam m) hJ_nn hgm hth_nn
  have hlt_m : theta < (lam m / 2) * (J * Real.exp (-(1 / (N : ℝ))) - (J + 1) / 2) := by
    rwa [hm]
  obtain ⟨a, ha⟩ := Ac_neg_of_theta_lt hN (hlam m) hJ hgm hth_nn hlt_m x hx
  have hnn := (hst m).1 x hx a
  linarith

/-- Sandwich bound on θ*(M, J, N, γ) for every N ≥ 1 and γ ≥ 0. -/
theorem thetaStar_bounds {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) {J gamma : ℝ}
    (hJ : 2 ≤ J) (hg : 0 ≤ gamma)
    {lam sig2 : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (hsig : ∀ i, 0 ≤ sig2 i) :
    (lamMax hM lam / 2) * (J * Real.exp (-(1 / (N : ℝ))) - (J + 1) / 2) ≤
      thetaStar M N J gamma lam sig2 ∧
    thetaStar M N J gamma lam sig2 ≤ (J - 1) * lamMax hM lam / 4 := by
  have hlamMax_pos : 0 < lamMax hM lam := by
    obtain ⟨m, hm⟩ := (lamMax_spec hM lam).2
    rw [← hm]; exact hlam m
  have hub_nn : 0 ≤ (J - 1) * lamMax hM lam / 4 := by nlinarith
  have hmem : (J - 1) * lamMax hM lam / 4 ∈
      {theta : ℝ | 0 ≤ theta ∧ isStable M N J gamma theta lam sig2} :=
    ⟨hub_nn, cordoni_upper_bound hM hN hJ hg hlam hsig (le_refl _)⟩
  have hbdd : BddBelow {theta : ℝ | 0 ≤ theta ∧ isStable M N J gamma theta lam sig2} :=
    ⟨0, fun _ h => h.1⟩
  constructor
  · apply le_csInf ⟨_, hmem⟩
    intro theta htheta
    by_contra hlt
    push Not at hlt
    exact cordoni_lower_bound hM hN hJ hg htheta.1 hlam hsig hlt htheta.2
  · exact csInf_le hbdd hmem

/-- Main theorem (Cordoni's conjecture, eq. (9.2) / Cordoni & Lillo 2024 eq. (14)):
for M ≥ 1 assets, J ≥ 2 traders, G(t) = exp(-t) (so G(0) = 1), positive eigenvalues λ_i of Q,
and commuting Bachelier variance eigenvalues σ_i² ≥ 0:
  sup_{N ≥ 1, γ ≥ 0} θ*(M, J, N, γ) = (J - 1) * λ_max / 4. -/
theorem cordoni_conjecture_eq {M : ℕ} (hM : 0 < M) {J : ℝ} (hJ : 2 ≤ J)
    {lam sig2 : Fin M → ℝ} (hlam : ∀ i, 0 < lam i) (hsig : ∀ i, 0 ≤ sig2 i) :
    sSup {s : ℝ | ∃ (N : ℕ) (gamma : ℝ), 1 ≤ N ∧ 0 ≤ gamma ∧
      s = thetaStar M N J gamma lam sig2} =
    (J - 1) * lamMax hM lam / 4 := by
  set S : Set ℝ := {s : ℝ | ∃ (N : ℕ) (gamma : ℝ), 1 ≤ N ∧ 0 ≤ gamma ∧
    s = thetaStar M N J gamma lam sig2}
  set target : ℝ := (J - 1) * lamMax hM lam / 4
  have hlamMax_pos : 0 < lamMax hM lam := by
    obtain ⟨m, hm⟩ := (lamMax_spec hM lam).2
    rw [← hm]; exact hlam m
  have hne : S.Nonempty := ⟨thetaStar M 1 J 0 lam sig2, 1, 0, le_refl 1, le_refl 0, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨target, ?_⟩
    rintro s ⟨N, gamma, hN, hg, rfl⟩
    exact (thetaStar_bounds hM hN hJ hg hlam hsig).2
  apply le_antisymm
  · apply csSup_le hne
    rintro s ⟨N, gamma, hN, hg, rfl⟩
    exact (thetaStar_bounds hM hN hJ hg hlam hsig).2
  · -- Show target - ε ≤ sSup S for every ε > 0 using exp(-1/N) → 1 as N → ∞.
    by_contra hlt
    push Not at hlt
    set ε : ℝ := target - sSup S
    have hε : 0 < ε := by linarith
    have hδ : 0 < 2 * ε / (J * lamMax hM lam) := by positivity
    have htend : Filter.Tendsto (fun N : ℕ => 1 - Real.exp (-(1 / (N : ℝ))))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => -(1 / (N : ℝ))) Filter.atTop (nhds 0) := by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have h2 := (Real.continuous_exp.tendsto 0).comp h1
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
    let N : ℕ := max N0 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hgap : 1 - Real.exp (-(1 / (N : ℝ))) < 2 * ε / (J * lamMax hM lam) :=
      hN0 N (le_max_left _ _)
    have hlb := (thetaStar_bounds hM hN1 hJ (le_refl 0) hlam hsig).1
    have hmem : thetaStar M N J 0 lam sig2 ∈ S := ⟨N, 0, hN1, le_refl 0, rfl⟩
    have hle_sup : thetaStar M N J 0 lam sig2 ≤ sSup S := le_csSup hbdd hmem
    have hstep : target - (lamMax hM lam / 2) * (J * Real.exp (-(1 / (N : ℝ))) - (J + 1) / 2) =
        (J * lamMax hM lam / 2) * (1 - Real.exp (-(1 / (N : ℝ)))) := by
      simp only [target]; ring
    have hmul : (J * lamMax hM lam / 2) * (1 - Real.exp (-(1 / (N : ℝ)))) < ε := by
      have hpos : 0 < J * lamMax hM lam := by positivity
      have := (lt_div_iff₀ hpos).mp hgap
      linarith
    linarith

/-- One-factor cross-impact matrix Q = (1 - q) I_M + q e eᵀ. -/
def oneFactorQ (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j => (if i = j then 1 - q else 0) + q

/-- Spectrum of Q = (1 - q) I_M + q e eᵀ: e is an eigenvector with eigenvalue 1 + q(M - 1),
and every vector orthogonal to e is an eigenvector with eigenvalue 1 - q. -/
theorem oneFactorQ_eigenvalues (M : ℕ) (q : ℝ) :
    ((oneFactorQ M q).mulVec (fun _ => 1) =
      fun _ => (1 + q * ((M : ℝ) - 1)) * 1) ∧
    (∀ u : Fin M → ℝ, (∑ j : Fin M, u j = 0) →
      (oneFactorQ M q).mulVec u = fun i => (1 - q) * u i) := by
  constructor
  · ext i
    simp only [Matrix.mulVec, dotProduct, oneFactorQ, mul_one, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro u hu
    ext i
    simp only [Matrix.mulVec, dotProduct, oneFactorQ, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hu,
      mul_zero, add_zero]

/-- Eigenvalue list of the one-factor matrix Q = (1 - q) I_M + q e eᵀ:
mode 0 has eigenvalue 1 + q(M - 1), modes 1, ..., M - 1 have eigenvalue 1 - q. -/
def oneFactorLam (M : ℕ) (q : ℝ) (i : Fin M) : ℝ :=
  if i.val = 0 then 1 + q * ((M : ℝ) - 1) else 1 - q

/-- Specialization of Cordoni's conjecture to the one-factor matrix Q = (1 - q) I_M + q e eᵀ
with 0 < q < 1 and Σ = Q (as in Cordoni & Lillo 2024, §5.3.2, with q = 1/2):
  sup_{N ≥ 1, γ ≥ 0} θ*(M, J, N, γ) = (J - 1) * (1 + q * (M - 1)) / 4. -/
theorem cordoni_one_factor_eq {M : ℕ} (hM : 0 < M) {J q : ℝ} (hJ : 2 ≤ J)
    (hq0 : 0 < q) (hq1 : q < 1) :
    sSup {s : ℝ | ∃ (N : ℕ) (gamma : ℝ), 1 ≤ N ∧ 0 ≤ gamma ∧
      s = thetaStar M N J gamma (oneFactorLam M q) (oneFactorLam M q)} =
    (J - 1) * (1 + q * ((M : ℝ) - 1)) / 4 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlam_pos : ∀ i : Fin M, 0 < oneFactorLam M q i := by
    intro i
    simp only [oneFactorLam]
    by_cases hi : i.val = 0
    · simp [hi]; nlinarith
    · simp [hi]; linarith
  have hlam_max : lamMax hM (oneFactorLam M q) = 1 + q * ((M : ℝ) - 1) := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [oneFactorLam]
      by_cases hi : i.val = 0
      · simp [hi]
      · simp [hi]; nlinarith
    · exact (lamMax_spec hM (oneFactorLam M q)).1 ⟨0, hM⟩ |>.trans' (by simp [oneFactorLam])
  have hmain := cordoni_conjecture_eq hM hJ hlam_pos (fun i => le_of_lt (hlam_pos i))
  rwa [hlam_max] at hmain

#print axioms gamma_exp_posDef
#print axioms phi_posSemidef
#print axioms Ac_posDef
#print axioms exists_unique_Ac_sol
#print axioms exists_nonneg_nullvec
#print axioms Ac_nonneg_of_theta_ge
#print axioms Ac_neg_of_theta_lt
#print axioms cordoni_upper_bound
#print axioms cordoni_lower_bound
#print axioms cordoni_conjecture_eq
#print axioms oneFactorQ_eigenvalues
#print axioms cordoni_one_factor_eq

end CordoniMultiAsset
