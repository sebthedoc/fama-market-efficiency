import Mathlib
import Fama.ThmJ.KyleEquilibrium

/-!
# Equal-step Kyle equilibrium: the `N → ∞` limit, and uniqueness of the linear equilibrium
(FIDELITY section [AJ]; see FIDELITY.md for the exact scope.)
-/

open Fama.ThmJ.BackOptimality Fama.ThmJ.KyleEquilibrium Filter Topology

namespace Fama.ThmJ.KyleLimit

/-! ## Scalar recursion for `y = 1/(λβ)` -/

lemma ystep_ge {y y' : ℝ} (hy : 2 ≤ y) (h : (y' - 1) * (y - 1) ^ 2 = y * (y - 2) ^ 2) :
    y' + 1 ≤ y := by
  have hp : 0 < (y - 1) ^ 2 := by nlinarith
  have : (y' - 1) * (y - 1) ^ 2 ≤ (y - 2) * (y - 1) ^ 2 := by
    rw [h]; nlinarith [mul_nonneg (sub_nonneg.2 hy) (sq_nonneg (y - 1))]
  have := le_of_mul_le_mul_right this hp
  linarith

lemma ystep_le {y y' : ℝ} (hy : 2 ≤ y) (h : (y' - 1) * (y - 1) ^ 2 = y * (y - 2) ^ 2) :
    (y - y' - 1) * (y - 1) ≤ 1 := by
  have e : (y - y' - 1) * (y - 1) ^ 2 = y - 2 := by linear_combination (-1) * h
  have hp : 0 < y - 1 := by linarith
  have : (y - y' - 1) * (y - 1) * (y - 1) ≤ 1 * (y - 1) := by nlinarith
  exact le_of_mul_le_mul_right this hp

lemma log_succ_ge (m : ℝ) (hm : 1 ≤ m) : 1 / (m + 1) ≤ Real.log (m + 1) - Real.log m := by
  have h0 : 0 < m := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (x := (m + 1) / m) (by positivity)
  rw [Real.log_div (by positivity) h0.ne'] at h
  have : 1 - ((m + 1) / m)⁻¹ = 1 / (m + 1) := by field_simp; ring
  linarith

/-- backward induction on the scalar recursion: `d + 2 ≤ y_i ≤ d + 2 + log (d+1)`, `d = N-1-i`. -/
lemma yseq {N : ℕ} {y : ℕ → ℝ} (hy2 : ∀ i < N, 2 ≤ y i)
    (hrec : ∀ i, i + 1 < N → (y (i+1) - 1) * (y i - 1) ^ 2 = y i * (y i - 2) ^ 2)
    (hend : ∀ i, i + 1 = N → y i = 2) :
    ∀ d i, i + d + 1 = N → (d : ℝ) + 2 ≤ y i ∧ y i ≤ d + 2 + Real.log (d + 1) := by
  intro d
  induction d with
  | zero => intro i hi; have := hend i (by omega); simp [this]
  | succ d ih =>
    intro i hi
    obtain ⟨h1, h2⟩ := ih (i+1) (by omega)
    have hi' : i < N := by omega
    have r := hrec i (by omega)
    have hyi := hy2 i hi'
    have g := ystep_ge hyi r
    have l := ystep_le hyi r
    push_cast
    refine ⟨by linarith, ?_⟩
    have hd : (1:ℝ) ≤ (d:ℝ) + 1 := by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
    have lg := log_succ_ge ((d:ℝ) + 1) hd
    have hyl : (d:ℝ) + 3 ≤ y i := by linarith
    -- (y i - y(i+1) - 1) ≤ 1/(y i - 1) ≤ 1/(d+2)
    have hq : y i - y (i+1) - 1 ≤ 1 / ((d:ℝ) + 2) := by
      have hp : 0 < (d:ℝ) + 2 := by positivity
      rw [le_div_iff₀ hp]
      have hx : 0 ≤ y i - y (i+1) - 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left (show (d:ℝ) + 2 ≤ y i - 1 by linarith) hx]
    have e : (d:ℝ) + 1 + 1 = (d:ℝ) + 1 + 1 := rfl
    have : 1 / ((d:ℝ) + 2) ≤ Real.log ((d:ℝ) + 1 + 1) - Real.log ((d:ℝ) + 1) := by
      have := lg; ring_nf at this ⊢; linarith
    linarith


/-! ## From `Equil` to the scalar recursion -/

section FromEquil
variable {lam sig α δ s : ℕ → ℝ} {N : ℕ} (h : Equil lam sig α δ s N)
include h

/-- the gain-times-load `u_i = λ_i β_i ∈ (0, 1/2]`. -/
lemma u_pos {i : ℕ} (hi : i < N) : 0 < lam i * bet lam α i :=
  mul_pos (h.coeff.hlam i hi) (bet_pos h hi)

lemma u_le {i : ℕ} (hi : i < N) : lam i * bet lam α i ≤ 1 / 2 := by
  have := two_lam_bet_le h hi; linarith

lemma sig_succ_eq {i : ℕ} (hi : i < N) :
    sig (i+1) = (1 - lam i * bet lam α i) * sig i := by
  rw [h.var i hi]; ring

lemma lam_sq_eq {i : ℕ} (hi : i < N) :
    lam i ^ 2 * s i = (lam i * bet lam α i) * sig (i+1) := by
  have := lam_s h hi; linear_combination (lam i) * this

lemma u_eq {i : ℕ} (hi : i < N) :
    2 * (lam i * bet lam α i) * (1 - α (i+1) * lam i) = 1 - 2 * α (i+1) * lam i := by
  have hc := cc_pos h.coeff hi
  have hc' : lam i * (1 - α (i+1) * lam i) ≠ 0 := hc.ne'
  have hl := (h.coeff.hlam i hi).ne'
  have h1 : 1 - α (i+1) * lam i ≠ 0 := by
    have := h.coeff.hsoc i hi; intro hh; linarith
  have h2 : 1 - lam i * α (i+1) ≠ 0 := by rw [mul_comm]; exact h1
  unfold bet cc
  field_simp

/-- `α_i λ_i = (1 − u_i)/2`. -/
lemma alpha_lam {i : ℕ} (hi : i < N) :
    α i * lam i = (1 - lam i * bet lam α i) / 2 := by
  have hl := (h.coeff.hlam i hi).ne'
  have h1 : 0 < 1 - α (i+1) * lam i := by linarith [h.coeff.hsoc i hi]
  have h1' := h1.ne'
  have ha := h.coeff.hα i hi
  have hu : bet lam α i = (1 - 2 * α (i+1) * lam i) / (2 * (lam i * (1 - α (i+1) * lam i))) := rfl
  rw [ha, hu]
  field_simp
  ring

lemma u_last {n : ℕ} (hN : N = n + 1) : lam n * bet lam α n = 1 / 2 := by
  have e1 := sig_succ_eq h (i := n) (by omega)
  have e2 := last_step h hN
  have hp := h.hsig (n+1) (by omega)
  subst hN
  have : (1 - lam n * bet lam α n) * (2 * sig (n+1)) = sig (n+1) := by rw [← e2]; exact e1.symm
  have : (2 * (1 - lam n * bet lam α n) - 1) * sig (n+1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · exact absurd h0 hp.ne'

/-- the recursion for equal step variances (constant `s`), for `i + 1 < N`. -/
lemma u_rec {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) {i : ℕ} (hi : i + 1 < N) :
    (1 - 2 * (lam i * bet lam α i)) ^ 2 * (lam (i+1) * bet lam α (i+1)) =
      (1 - lam i * bet lam α i) ^ 2 * (1 - lam (i+1) * bet lam α (i+1)) *
        (lam i * bet lam α i) := by
  have hi0 : i < N := by omega
  set u := lam i * bet lam α i with hu
  set u' := lam (i+1) * bet lam α (i+1) with hu'
  set q := α (i+1) * lam i with hq
  have hl := h.coeff.hlam i hi0
  have hl' := h.coeff.hlam (i+1) hi
  have R1 := lam_sq_eq h hi0
  have R2 := lam_sq_eq h hi
  have R3 := sig_succ_eq h hi
  rw [hs i hi0] at R1
  rw [hs (i+1) hi] at R2
  have hA : lam i ^ 2 * (u' * (1 - u')) = lam (i+1) ^ 2 * u := by
    have : τ * (lam i ^ 2 * (u' * (1 - u'))) = τ * (lam (i+1) ^ 2 * u) := by
      calc τ * (lam i ^ 2 * (u' * (1 - u'))) = (lam i ^ 2 * τ) * (u' * (1 - u')) := by ring
        _ = u * sig (i+1) * (u' * (1 - u')) := by rw [R1]
        _ = u * (u' * ((1 - u') * sig (i+1))) := by ring
        _ = u * (u' * sig (i+1+1)) := by rw [← R3]
        _ = u * (lam (i+1) ^ 2 * τ) := by rw [← R2]
        _ = τ * (lam (i+1) ^ 2 * u) := by ring
    exact mul_left_cancel₀ hτ.ne' this
  have R4 := alpha_lam h hi
  have hu'le := u_le h hi
  have hu'pos := u_pos h hi
  have hB : 4 * q ^ 2 * lam (i+1) ^ 2 = (1 - u') ^ 2 * lam i ^ 2 := by
    have : 2 * q * lam (i+1) = (1 - u') * lam i := by
      rw [hq]; linear_combination (2 * lam i) * R4
    linear_combination (2 * q * lam (i+1) + (1 - u') * lam i) * this
  have hC : lam (i+1) ^ 2 * (4 * q ^ 2 * u' * (1 - u') - (1 - u') ^ 2 * u) = 0 := by
    linear_combination (u' * (1 - u')) * hB + (1 - u') ^ 2 * hA
  have hC2 : 4 * q ^ 2 * u' * (1 - u') - (1 - u') ^ 2 * u = 0 := by
    rcases mul_eq_zero.1 hC with h0 | h0
    · exact absurd h0 (pow_pos hl' 2).ne'
    · exact h0
  have hC3 : 4 * q ^ 2 * u' = (1 - u') * u := by
    have : (1 - u') * (4 * q ^ 2 * u' - (1 - u') * u) = 0 := by linear_combination hC2
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have hD := u_eq h hi0
  have hD2 : 2 * q * (1 - u) = 1 - 2 * u := by
    rw [hq, hu]; linear_combination hD
  have hE : 4 * q ^ 2 * (1 - u) ^ 2 = (1 - 2 * u) ^ 2 := by
    linear_combination (2 * q * (1 - u) + (1 - 2 * u)) * hD2
  linear_combination (1 - u) ^ 2 * hC3 - u' * hE


/-- the scalar sequence `y_i = 1/(λ_iβ_i)` satisfies the recursion `(y_{i+1}-1)(y_i-1)² = y_i(y_i-2)²`. -/
lemma y_rec {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) {i : ℕ} (hi : i + 1 < N) :
    (1 / (lam (i+1) * bet lam α (i+1)) - 1) * (1 / (lam i * bet lam α i) - 1) ^ 2 =
      1 / (lam i * bet lam α i) * (1 / (lam i * bet lam α i) - 2) ^ 2 := by
  have e := u_rec h hτ hs hi
  have ha := u_pos h (i := i) (by omega)
  have hb := u_pos h hi
  set a := lam i * bet lam α i
  set b := lam (i+1) * bet lam α (i+1)
  have ha' := ha.ne'
  have hb' := hb.ne'
  rw [← sub_eq_zero]
  have : (1 / b - 1) * (1 / a - 1) ^ 2 - 1 / a * (1 / a - 2) ^ 2 =
      ((1 - b) * (1 - a) ^ 2 * a - (1 - 2 * a) ^ 2 * b) / (a ^ 3 * b) := by
    field_simp
  rw [this]
  have : (1 - b) * (1 - a) ^ 2 * a - (1 - 2 * a) ^ 2 * b = 0 := by linear_combination (-1) * e
  rw [this, zero_div]

/-- **Two-sided bound on the loads**: for equal steps, `N+1-i ≤ 1/(λ_iβ_i) ≤ N+1-i+log N`. -/
lemma y_bounds {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) {i : ℕ} (hi : i < N) :
    (N : ℝ) + 1 - i ≤ 1 / (lam i * bet lam α i) ∧
      1 / (lam i * bet lam α i) ≤ (N : ℝ) + 1 - i + Real.log N := by
  have hy2 : ∀ j < N, 2 ≤ 1 / (lam j * bet lam α j) := by
    intro j hj
    have := u_pos h hj; have := u_le h hj
    rw [le_div_iff₀ (by assumption)]; linarith
  have key := yseq (N := N) (y := fun j => 1 / (lam j * bet lam α j)) hy2
    (fun j hj => y_rec h hτ hs hj)
    (fun j hj => by
      have := u_last h (n := j) hj.symm
      simp only [this]; norm_num)
    (N - 1 - i) i (by omega)
  have hd : (N : ℝ) = i + ((N - 1 - i : ℕ) : ℝ) + 1 := by
    have : i + (N - 1 - i) + 1 = N := by omega
    exact_mod_cast this.symm
  obtain ⟨k1, k2⟩ := key
  refine ⟨by linarith, ?_⟩
  have hl : Real.log (((N - 1 - i : ℕ) : ℝ) + 1) ≤ Real.log N := by
    apply Real.log_le_log (by positivity)
    have : i + (N - 1 - i) + 1 = N := by omega
    have : (((N - 1 - i : ℕ) : ℝ)) + 1 ≤ N := by
      have : ((i + (N - 1 - i) + 1 : ℕ) : ℝ) = N := by exact_mod_cast this
      push_cast at this
      have : (0:ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    exact this
  linarith

lemma u_bounds {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) {i : ℕ} (hi : i < N) :
    1 / ((N : ℝ) + 1 - i + Real.log N) ≤ lam i * bet lam α i ∧
      lam i * bet lam α i ≤ 1 / ((N : ℝ) + 1 - i) := by
  obtain ⟨a, b⟩ := y_bounds h hτ hs hi
  have hu := u_pos h hi
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have hpos : 0 < (N:ℝ) + 1 - i := by linarith
  constructor
  · have := one_div_le_one_div_of_le (by positivity) b
    simpa using this
  · have := one_div_le_one_div_of_le hpos a
    simpa using this


/-- **Lower sandwich for the residual variance** (equal steps): `Σ_n ≥ Σ_0 (N+1−n)/(N+1)`. -/
lemma sig_lo {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) :
    ∀ n ≤ N, sig 0 * ((N : ℝ) + 1 - n) / (N + 1) ≤ sig n := by
  intro n
  induction n with
  | zero => intro _; simp [mul_div_assoc, mul_div_cancel_right₀ _ (by positivity : ((N:ℝ)+1) ≠ 0)]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hn' : n < N := by omega
    obtain ⟨_, hu⟩ := u_bounds h hτ hs hn'
    have hnN : (n:ℝ) + 1 ≤ N := by exact_mod_cast hn'
    have hm : 0 < (N:ℝ) + 1 - n := by linarith
    have hS0 := h.hsig 0 (Nat.zero_le _)
    have hSn := h.hsig n hn'.le
    have e := sig_succ_eq h hn'
    have h1 : 1 - 1 / ((N:ℝ) + 1 - n) ≤ 1 - lam n * bet lam α n := by linarith
    have h2 : 0 ≤ 1 - 1 / ((N:ℝ) + 1 - n) := by
      rw [sub_nonneg, div_le_one hm]; linarith
    have h3 : (1 - 1 / ((N:ℝ) + 1 - n)) * sig n ≤ (1 - lam n * bet lam α n) * sig n :=
      mul_le_mul_of_nonneg_right h1 hSn.le
    have h4 : (1 - 1 / ((N:ℝ) + 1 - n)) * (sig 0 * ((N : ℝ) + 1 - n) / (N + 1)) ≤
        (1 - 1 / ((N:ℝ) + 1 - n)) * sig n := mul_le_mul_of_nonneg_left ih' h2
    have h5 : (1 - 1 / ((N:ℝ) + 1 - n)) * (sig 0 * ((N : ℝ) + 1 - n) / (N + 1)) =
        sig 0 * ((N : ℝ) + 1 - ((n + 1 : ℕ) : ℝ)) / (N + 1) := by
      push_cast; field_simp; ring
    rw [e]; linarith

/-- **Upper sandwich**: `Σ_n ≤ Σ_0 (N+log N+1−n)/(N+log N+1)`. -/
lemma sig_hi {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) :
    ∀ n ≤ N, sig n ≤ sig 0 * ((N : ℝ) + Real.log N + 1 - n) / (N + Real.log N + 1) := by
  intro n
  have hN : (1:ℝ) ≤ N ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · right; exact h0
    · left; exact_mod_cast h0
  induction n with
  | zero =>
    intro _
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have : (0:ℝ) < (N:ℝ) + Real.log N + 1 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    simp [mul_div_assoc, mul_div_cancel_right₀ _ this.ne']
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hn' : n < N := by omega
    obtain ⟨hu, _⟩ := u_bounds h hτ hs hn'
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hnN : (n:ℝ) + 1 ≤ N := by exact_mod_cast hn'
    set M : ℝ := (N : ℝ) + 1 - n + Real.log N with hM
    have hm : 1 < M := by rw [hM]; linarith
    have hS0 := h.hsig 0 (Nat.zero_le _)
    have hSn := h.hsig n hn'.le
    have e := sig_succ_eq h hn'
    have h1 : 1 - lam n * bet lam α n ≤ 1 - 1 / M := by linarith
    have h2 : 0 ≤ 1 - 1 / M := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have h3 : (1 - lam n * bet lam α n) * sig n ≤ (1 - 1 / M) * sig n :=
      mul_le_mul_of_nonneg_right h1 hSn.le
    have h4 : (1 - 1 / M) * sig n ≤
        (1 - 1 / M) * (sig 0 * ((N : ℝ) + Real.log N + 1 - n) / (N + Real.log N + 1)) :=
      mul_le_mul_of_nonneg_left ih' h2
    have hMe : (N : ℝ) + Real.log N + 1 - n = M := by rw [hM]; ring
    have hden : (0:ℝ) < (N:ℝ) + Real.log N + 1 := by linarith
    have h5 : (1 - 1 / M) * (sig 0 * ((N : ℝ) + Real.log N + 1 - n) / (N + Real.log N + 1)) =
        sig 0 * ((N : ℝ) + Real.log N + 1 - ((n + 1 : ℕ) : ℝ)) / (N + Real.log N + 1) := by
      rw [hMe]; push_cast
      have : M ≠ 0 := by linarith
      have hM2 : (N : ℝ) + Real.log N + 1 - (n + 1) = M - 1 := by rw [hM]; ring
      rw [hM2]; field_simp
    rw [e]; linarith

end FromEquil


/-! ## Uniqueness of the linear equilibrium -/

/-- the one-step cubic: `2 s λ² (1 − α' λ) = Σ' (1 − 2 α' λ)`. -/
lemma cubic {lam sig α δ s : ℕ → ℝ} {N : ℕ} (h : Equil lam sig α δ s N) {i : ℕ} (hi : i < N) :
    2 * s i * lam i ^ 2 * (1 - α (i+1) * lam i) = sig (i+1) * (1 - 2 * α (i+1) * lam i) := by
  have e1 := lam_s h hi
  have e2 := u_eq h hi
  have e3 : lam i * s i = bet lam α i * sig (i+1) := e1
  have : 2 * s i * lam i ^ 2 * (1 - α (i+1) * lam i) =
      (lam i * s i) * (2 * lam i * (1 - α (i+1) * lam i)) := by ring
  rw [this, e3]
  linear_combination sig (i+1) * e2

/-- the cubic has at most one root in the admissible range `0 < w`, `a w < 1`. -/
lemma root_unique {a k s w w' : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (hs : 0 < s) (hw : 0 < w) (hw' : 0 < w')
    (haw : a * w < 1) (haw' : a * w' < 1)
    (e : 2 * s * w ^ 2 * (1 - a * w) = k * (1 - 2 * a * w))
    (e' : 2 * s * w' ^ 2 * (1 - a * w') = k * (1 - 2 * a * w')) : w = w' := by
  have h1 : 0 < 1 - 2 * a * w := by
    by_contra hc
    have hc := not_lt.1 hc
    have : 0 < 2 * s * w ^ 2 * (1 - a * w) := by
      have : 0 < 1 - a * w := by linarith
      positivity
    nlinarith
  have h1' : 0 < 1 - 2 * a * w' := by
    by_contra hc
    have hc := not_lt.1 hc
    have : 0 < 2 * s * w' ^ 2 * (1 - a * w') := by
      have : 0 < 1 - a * w' := by linarith
      positivity
    nlinarith
  have hB : 0 < -2 * s * a * (w ^ 2 + w * w' + w' ^ 2) + 2 * s * (w + w') + 2 * a * k := by
    have t1 : a * w ^ 2 ≤ w / 2 := by nlinarith
    have t2 : a * (w * w') ≤ w' / 2 := by nlinarith
    have t3 : a * w' ^ 2 ≤ w' / 2 := by nlinarith
    have : a * (w ^ 2 + w * w' + w' ^ 2) ≤ w / 2 + w' := by nlinarith
    nlinarith [mul_nonneg ha hk.le]
  have hd : (w - w') * (-2 * s * a * (w ^ 2 + w * w' + w' ^ 2) + 2 * s * (w + w') + 2 * a * k) = 0 := by
    linear_combination e - e'
  rcases mul_eq_zero.1 hd with h0 | h0
  · linarith
  · linarith

lemma equil_tail {lam sig α δ s : ℕ → ℝ} {N : ℕ} (h : Equil lam sig α δ s (N+1)) :
    Equil (fun i => lam (i+1)) (fun i => sig (i+1)) (fun i => α (i+1)) (fun i => δ (i+1))
      (fun i => s (i+1)) N := by
  have hb : ∀ i, bet (fun j => lam (j+1)) (fun j => α (j+1)) i = bet lam α (i+1) := fun i => rfl
  refine ⟨⟨h.coeff.hN, h.coeff.hδN, fun i hi => h.coeff.hlam (i+1) (by omega),
    fun i hi => h.coeff.hsoc (i+1) (by omega), fun i hi => h.coeff.hα (i+1) (by omega),
    fun i hi => h.coeff.hδ (i+1) (by omega)⟩, fun i hi => h.hs (i+1) (by omega),
    fun i hi => h.hsig (i+1) (by omega), fun i hi => ?_, fun i hi => ?_⟩
  · rw [hb]; exact h.filt (i+1) (by omega)
  · rw [hb]; exact h.var (i+1) (by omega)

lemma equil_unique_aux : ∀ (N : ℕ) (lam sig α δ lam' sig' α' δ' s : ℕ → ℝ),
    Equil lam sig α δ s N → Equil lam' sig' α' δ' s N → sig N = sig' N →
    (∀ i < N, lam i = lam' i) ∧ (∀ i ≤ N, sig i = sig' i ∧ α i = α' i ∧ δ i = δ' i) := by
  intro N
  induction N with
  | zero =>
    intro lam sig α δ lam' sig' α' δ' s h h' hN
    refine ⟨fun i hi => absurd hi (by omega), fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    exact ⟨hN, by rw [h.coeff.hN, h'.coeff.hN], by rw [h.coeff.hδN, h'.coeff.hδN]⟩
  | succ N ih =>
    intro lam sig α δ lam' sig' α' δ' s h h' hN
    obtain ⟨l1, r1⟩ := ih _ _ _ _ _ _ _ _ _ (equil_tail h) (equil_tail h') hN
    have hs0 := h.hs 0 (by omega)
    have hk := h.hsig 1 (by omega)
    obtain ⟨hs1, ha1, hd1⟩ := r1 0 (by omega)
    have hsoc := h.coeff.hsoc 0 (by omega)
    have hsoc' := h'.coeff.hsoc 0 (by omega)
    have ha0 : 0 ≤ α 1 := alpha_nn h (i := 1) (by omega)
    have c1 := cubic h (i := 0) (by omega)
    have c2 := cubic h' (i := 0) (by omega)
    rw [← hs1, ← ha1] at c2
    rw [← ha1] at hsoc'
    have hw : lam 0 = lam' 0 :=
      root_unique ha0 hk hs0 (h.coeff.hlam 0 (by omega)) (h'.coeff.hlam 0 (by omega)) hsoc hsoc'
        c1 c2
    have hb : bet lam α 0 = bet lam' α' 0 := by
      unfold bet cc; rw [← hw, ← ha1]
    have hv := h.var 0 (by omega)
    have hv' := h'.var 0 (by omega)
    have hu : 0 < 1 - lam 0 * bet lam α 0 := by
      have := u_le h (i := 0) (by omega); linarith
    have hsig0 : sig 0 = sig' 0 := by
      have e1 : sig 1 = (1 - lam 0 * bet lam α 0) * sig 0 := by rw [hv]; ring
      have e2 : sig' 1 = (1 - lam' 0 * bet lam' α' 0) * sig' 0 := by rw [hv']; ring
      have hs1' : sig 1 = sig' 1 := hs1
      have : (1 - lam 0 * bet lam α 0) * sig 0 = (1 - lam 0 * bet lam α 0) * sig' 0 := by
        rw [← e1, hs1', e2, ← hw, ← hb]
      exact mul_left_cancel₀ hu.ne' this
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact hw
      | succ j => exact l1 j (by omega)
    · cases i with
      | zero =>
        refine ⟨hsig0, ?_, ?_⟩
        · rw [h.coeff.hα 0 (by omega), h'.coeff.hα 0 (by omega), ← hw, ← ha1]
        · rw [h.coeff.hδ 0 (by omega), h'.coeff.hδ 0 (by omega), ← hw, ← ha1, hd1]
      | succ j => exact r1 j (by omega)

/-- **Uniqueness of the linear equilibrium** (algebraic Kyle system `Equil`): two solutions with the
same prior variance `Σ_0` and the same step variances coincide (`λ_i`, `Σ_i`, `α_i`, `δ_i`; hence
also `β_i`). -/
theorem equil_unique {lam sig α δ lam' sig' α' δ' s : ℕ → ℝ} {N : ℕ}
    (h : Equil lam sig α δ s N) (h' : Equil lam' sig' α' δ' s N) (h0 : sig 0 = sig' 0) :
    (∀ i < N, lam i = lam' i) ∧ (∀ i ≤ N, sig i = sig' i ∧ α i = α' i ∧ δ i = δ' i) ∧
      (∀ i < N, bet lam α i = bet lam' α' i) := by
  have hSN := h.hsig N le_rfl
  have hSN' := h'.hsig N le_rfl
  set r := Real.sqrt (sig' N / sig N) with hr
  have hrp : 0 < r := Real.sqrt_pos.2 (div_pos hSN' hSN)
  have hr2 : r ^ 2 = sig' N / sig N := Real.sq_sqrt (div_pos hSN' hSN).le
  have hsc := equil_scale h hrp
  have hN : r ^ 2 * sig N = sig' N := by rw [hr2]; field_simp
  obtain ⟨l1, r1⟩ := equil_unique_aux N _ _ _ _ _ _ _ _ _ hsc h' hN
  have h00 := (r1 0 (Nat.zero_le _)).1
  have hr1 : r = 1 := by
    have : r ^ 2 * sig 0 = 1 * sig 0 := by rw [one_mul]; simpa [h0] using h00
    have := mul_right_cancel₀ (h.hsig 0 (Nat.zero_le _)).ne' this
    nlinarith
  have hl : ∀ i < N, lam i = lam' i := fun i hi => by simpa [hr1] using l1 i hi
  have hr' : ∀ i ≤ N, sig i = sig' i ∧ α i = α' i ∧ δ i = δ' i := fun i hi => by
    simpa [hr1] using r1 i hi
  refine ⟨hl, hr', fun i hi => ?_⟩
  unfold bet cc
  rw [← hl i hi, ← (hr' (i+1) (by omega)).2.1]

/-! ## Finite-`N` explicit sandwiches (equal steps `s_i = τ`, `N τ = c`) -/

section Sandwich
variable {lam sig α δ s : ℕ → ℝ} {N : ℕ} (h : Equil lam sig α δ s N)
include h

/-- step ratio: `1 < Σ_i/Σ_{i+1} ≤ (N+1−i)/(N−i)`. -/
lemma ratio_bounds {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) {i : ℕ} (hi : i < N) :
    1 < sig i / sig (i+1) ∧ sig i / sig (i+1) ≤ ((N : ℝ) + 1 - i) / (N - i) := by
  have hp := h.hsig (i+1) hi
  have hlt := sig_succ_lt h hi
  obtain ⟨_, hu⟩ := u_bounds h hτ hs hi
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  have hm : 0 < (N:ℝ) + 1 - i := by linarith
  have hm1 : 0 < (N:ℝ) - i := by linarith
  refine ⟨by rw [lt_div_iff₀ hp]; linarith, ?_⟩
  have e := sig_succ_eq h hi
  have hu0 := u_pos h hi
  have h1 : (N:ℝ) - i ≤ (N + 1 - i) * (1 - lam i * bet lam α i) := by
    have : (lam i * bet lam α i) * ((N:ℝ) + 1 - i) ≤ 1 := by
      calc _ ≤ 1 / ((N:ℝ) + 1 - i) * ((N:ℝ) + 1 - i) := mul_le_mul_of_nonneg_right hu hm.le
        _ = 1 := by field_simp
    nlinarith
  rw [div_le_div_iff₀ hp hm1, e]
  nlinarith [h.hsig i hi.le]

/-- explicit two-sided bound for the price-impact coefficient, `c = N τ`:
`N/(N+1−i+log N) · Σ_0 (N−i)/(N+1) ≤ c λ_i² ≤ N/(N+1−i) · Σ_0 (N+log N−i)/(N+log N+1)`. -/
lemma lam_sq_bounds {τ : ℝ} (hτ : 0 < τ) (hs : ∀ i < N, s i = τ) {i : ℕ} (hi : i < N) :
    (N:ℝ) * (1 / ((N : ℝ) + 1 - i + Real.log N)) * (sig 0 * ((N:ℝ) - i) / (N + 1)) ≤
        N * τ * lam i ^ 2 ∧
      N * τ * lam i ^ 2 ≤
        (N:ℝ) * (1 / ((N : ℝ) + 1 - i)) *
          (sig 0 * ((N:ℝ) + Real.log N - i) / (N + Real.log N + 1)) := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  obtain ⟨ul, uh⟩ := u_bounds h hτ hs hi
  have hu0 := u_pos h hi
  have hlo := sig_lo h hτ hs (i+1) hi
  have hhi := sig_hi h hτ hs (i+1) hi
  push_cast at hlo hhi
  have e : N * τ * lam i ^ 2 = N * (lam i * bet lam α i) * sig (i+1) := by
    have := lam_sq_eq h hi; rw [hs i hi] at this; linear_combination (N:ℝ) * this
  have hS0 := h.hsig 0 (Nat.zero_le _)
  have hs1 := h.hsig (i+1) hi
  have hm : 0 < (N:ℝ) + 1 - i := by linarith
  have hlo' : sig 0 * ((N:ℝ) - i) / (N + 1) ≤ sig (i+1) := by
    have : (N:ℝ) + 1 - (i + 1) = N - i := by ring
    rw [this] at hlo; exact hlo
  have hhi' : sig (i+1) ≤ sig 0 * ((N:ℝ) + Real.log N - i) / (N + Real.log N + 1) := by
    have : (N:ℝ) + Real.log N + 1 - (i + 1) = N + Real.log N - i := by ring
    rw [this] at hhi; exact hhi
  have hN0 : (0:ℝ) ≤ N := by positivity
  rw [e]
  constructor
  · calc (N:ℝ) * (1 / ((N : ℝ) + 1 - i + Real.log N)) * (sig 0 * ((N:ℝ) - i) / (N + 1))
        ≤ N * (lam i * bet lam α i) * (sig 0 * ((N:ℝ) - i) / (N + 1)) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ul hN0)
          apply div_nonneg (mul_nonneg hS0.le (by linarith)) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo' (by positivity)
  · calc N * (lam i * bet lam α i) * sig (i+1)
        ≤ N * (1 / ((N : ℝ) + 1 - i)) * sig (i+1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uh hN0) hs1.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hhi' (by positivity)

end Sandwich

/-! ## The limit `N → ∞` -/

section Limit

lemma tendsto_e : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
  exact tendsto_const_div_atTop_nhds_zero_nat 1

lemma tendsto_l : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (𝓝 0) := by
  have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact this.comp tendsto_natCast_atTop_atTop

lemma tendsto_x {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (⌊t * N⌋₊ : ℝ) / N) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht).comp tendsto_natCast_atTop_atTop

section Abs
variable {t : ℝ} (S0 : ℝ) {x e ℓ : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 t))
  (he : Tendsto e atTop (𝓝 0)) (hl : Tendsto ℓ atTop (𝓝 0))
include hx he hl

lemma L1 : Tendsto (fun N => S0 * (1 + e N - x N) / (1 + e N)) atTop (𝓝 (S0 * (1 - t))) := by
  have a := (tendsto_const_nhds (x := S0)).mul (((tendsto_const_nhds (x := (1:ℝ))).add he).sub hx)
  have b := a.div ((tendsto_const_nhds (x := (1:ℝ))).add he) (by norm_num)
  convert b using 2; simp

lemma L2 : Tendsto (fun N => S0 * (1 + ℓ N + e N - x N) / (1 + ℓ N + e N)) atTop
    (𝓝 (S0 * (1 - t))) := by
  have a := (tendsto_const_nhds (x := S0)).mul ((((tendsto_const_nhds (x := (1:ℝ))).add hl).add he).sub hx)
  have b := a.div (((tendsto_const_nhds (x := (1:ℝ))).add hl).add he) (by norm_num)
  convert b using 2; simp

lemma L3 : Tendsto (fun N => S0 * (1 - x N) / (1 + e N)) atTop (𝓝 (S0 * (1 - t))) := by
  have a := (tendsto_const_nhds (x := S0)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hx)
  have b := a.div ((tendsto_const_nhds (x := (1:ℝ))).add he) (by norm_num)
  convert b using 2; simp

lemma L4 : Tendsto (fun N => S0 * (1 + ℓ N - x N) / (1 + ℓ N + e N)) atTop
    (𝓝 (S0 * (1 - t))) := by
  have a := (tendsto_const_nhds (x := S0)).mul ((((tendsto_const_nhds (x := (1:ℝ))).add hl)).sub hx)
  have b := a.div (((tendsto_const_nhds (x := (1:ℝ))).add hl).add he) (by norm_num)
  convert b using 2; simp

lemma L5 (ht : t < 1) : Tendsto (fun N => 1 / (1 + e N - x N)) atTop (𝓝 (1 / (1 - t))) := by
  have a := ((tendsto_const_nhds (x := (1:ℝ))).add he).sub hx
  have b := (tendsto_const_nhds (x := (1:ℝ))).div a (by simp; linarith)
  convert b using 2; simp

lemma L6 (ht : t < 1) : Tendsto (fun N => 1 / (1 + e N - x N + ℓ N)) atTop (𝓝 (1 / (1 - t))) := by
  have a := (((tendsto_const_nhds (x := (1:ℝ))).add he).sub hx).add hl
  have b := (tendsto_const_nhds (x := (1:ℝ))).div a (by simp; linarith)
  convert b using 2; simp

end Abs

/-- A family of equal-step Kyle equilibria: for every `N ≥ 1` an `Equil` with step variances
`s_i = c/N` (`c = σ_u² T`, total noise variance over the horizon) and prior variance `Σ_0 = S0`. -/
structure Fam (S0 c : ℝ) (lam sig α δ : ℕ → ℕ → ℝ) : Prop where
  hS0 : 0 < S0
  hc : 0 < c
  hE : ∀ N, 1 ≤ N → Equil (lam N) (sig N) (α N) (δ N) (fun _ => c / N) N
  h0 : ∀ N, 1 ≤ N → sig N 0 = S0

namespace Fam
variable {S0 c : ℝ} {lam sig α δ : ℕ → ℕ → ℝ} (F : Fam S0 c lam sig α δ)
include F

lemma hτ {N : ℕ} (hN : 1 ≤ N) : 0 < c / (N : ℝ) := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  exact div_pos F.hc this

lemma idx_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {N : ℕ} (hN : 1 ≤ N) : ⌊t * N⌋₊ < N := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_lt (by positivity)]
  nlinarith

end Fam

/-! rewriting the finite-`N` bounds in the variables `x = i/N`, `e = 1/N`, `ℓ = log N / N` -/

lemma fa (N i L : ℝ) (hN : 0 < N) (h : 0 < N + 1 - i + L) :
    1 / (1 + 1 / N - i / N + L / N) = N * (1 / (N + 1 - i + L)) := by
  have : 1 + 1 / N - i / N + L / N = (N + 1 - i + L) / N := by field_simp
  rw [this, one_div_div]; ring

lemma fb (N i : ℝ) (hN : 0 < N) (h : 0 < N + 1 - i) :
    1 / (1 + 1 / N - i / N) = N * (1 / (N + 1 - i)) := by
  have : 1 + 1 / N - i / N = (N + 1 - i) / N := by field_simp
  rw [this, one_div_div]; ring

lemma fc (S N i : ℝ) (hN : 0 < N) :
    S * (1 + 1 / N - i / N) / (1 + 1 / N) = S * (N + 1 - i) / (N + 1) := by
  have h1 : 1 + 1 / N = (N + 1) / N := by field_simp
  have h2 : 1 + 1 / N - i / N = (N + 1 - i) / N := by field_simp
  rw [h2, h1]; field_simp

lemma fd (S N i L : ℝ) (hN : 0 < N) (h : 0 < N + L + 1) :
    S * (1 + L / N + 1 / N - i / N) / (1 + L / N + 1 / N) = S * (N + L + 1 - i) / (N + L + 1) := by
  have h1 : 1 + L / N + 1 / N = (N + L + 1) / N := by field_simp
  have h2 : 1 + L / N + 1 / N - i / N = (N + L + 1 - i) / N := by field_simp
  rw [h2, h1]; field_simp

lemma fe (S N i : ℝ) (hN : 0 < N) :
    S * (1 - i / N) / (1 + 1 / N) = S * (N - i) / (N + 1) := by
  have h1 : 1 + 1 / N = (N + 1) / N := by field_simp
  have h2 : 1 - i / N = (N - i) / N := by field_simp
  rw [h1, h2]; field_simp

lemma ff (S N i L : ℝ) (hN : 0 < N) (h : 0 < N + L + 1) :
    S * (1 + L / N - i / N) / (1 + L / N + 1 / N) = S * (N + L - i) / (N + L + 1) := by
  have h1 : 1 + L / N + 1 / N = (N + L + 1) / N := by field_simp
  have h2 : 1 + L / N - i / N = (N + L - i) / N := by field_simp
  rw [h1, h2]; field_simp

namespace Fam
variable {S0 c : ℝ} {lam sig α δ : ℕ → ℕ → ℝ} (F : Fam S0 c lam sig α δ)
include F

/-- **Full revelation at the final date**: `Σ_N^{(N)} → 0` (with `Σ_N ≤ Σ_0 (1+log N)/(N+log N+1)`). -/
theorem sigma_end : Tendsto (fun N => sig N N) atTop (𝓝 0) := by
  have hl := L2 S0 (t := 1) (x := fun _ => (1:ℝ)) (e := fun N : ℕ => 1 / (N : ℝ))
    (ℓ := fun N : ℕ => Real.log N / N) tendsto_const_nhds tendsto_e tendsto_l
  rw [show S0 * (1 - 1) = 0 by ring] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (F.hE N hN).hsig N le_rfl |>.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hb := sig_hi (F.hE N hN) (F.hτ hN) (fun _ _ => rfl) N le_rfl
    rw [F.h0 N hN] at hb
    have hd : 0 < (N:ℝ) + Real.log N + 1 := by linarith
    have := fd S0 N N (Real.log N) hN0 hd
    rw [div_self hN0.ne'] at this
    rw [this]; exact hb

variable {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
include ht0 ht1

/-- **Residual variance is linear in time**: `Σ_{⌊tN⌋}^{(N)} → Σ_0 (1 − t)`. -/
theorem sigma_mid : Tendsto (fun N => sig N ⌊t * N⌋₊) atTop (𝓝 (S0 * (1 - t))) := by
  have hx := tendsto_x ht0
  have lo := L1 S0 hx tendsto_e tendsto_l
  have hi := L2 S0 hx tendsto_e tendsto_l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hlt := F.idx_lt ht0 ht1 hN
    have hb := sig_lo (F.hE N hN) (F.hτ hN) (fun _ _ => rfl) ⌊t * N⌋₊ hlt.le
    rw [F.h0 N hN] at hb
    rw [fc S0 N _ hN0]; exact hb
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hlt := F.idx_lt ht0 ht1 hN
    have hb := sig_hi (F.hE N hN) (F.hτ hN) (fun _ _ => rfl) ⌊t * N⌋₊ hlt.le
    rw [F.h0 N hN] at hb
    have hd : 0 < (N:ℝ) + Real.log N + 1 := by linarith
    rw [fd S0 N _ (Real.log N) hN0 hd]; exact hb

/-- **Price-impact coefficient**: `c · λ_{⌊tN⌋}² → Σ_0`, i.e. with `c = σ_u² T` and `T = 1`,
`λ → σ_v/σ_u`; the discrete `λ_i` is the Kyle constant in the limit, uniformly in the fraction `t<1`
of the horizon already elapsed (pointwise in `t`). -/
theorem lam_sq_limit : Tendsto (fun N => c * lam N ⌊t * N⌋₊ ^ 2) atTop (𝓝 S0) := by
  have hx := tendsto_x ht0
  have a5 := L5 hx tendsto_e (ℓ := fun N : ℕ => Real.log N / N) tendsto_l ht1
  have a6 := L6 hx tendsto_e (ℓ := fun N : ℕ => Real.log N / N) tendsto_l ht1
  have a3 := L3 S0 hx tendsto_e tendsto_l
  have a4 := L4 S0 hx tendsto_e tendsto_l
  have hne : (1 - t) ≠ 0 := by linarith
  have lo : Tendsto (fun N : ℕ => (1 / (1 + 1 / (N:ℝ) - (⌊t * N⌋₊ : ℝ) / N + Real.log N / N)) *
      (S0 * (1 - (⌊t * N⌋₊ : ℝ) / N) / (1 + 1 / (N:ℝ)))) atTop (𝓝 S0) := by
    have := a6.mul a3
    convert this using 2
    field_simp
  have hi : Tendsto (fun N : ℕ => (1 / (1 + 1 / (N:ℝ) - (⌊t * N⌋₊ : ℝ) / N)) *
      (S0 * (1 + Real.log N / N - (⌊t * N⌋₊ : ℝ) / N) /
        (1 + Real.log N / N + 1 / N))) atTop (𝓝 S0) := by
    have := a5.mul a4
    convert this using 2
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hlt := F.idx_lt ht0 ht1 hN
    have hi' : (⌊t * N⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast hlt
    have hb := (lam_sq_bounds (F.hE N hN) (F.hτ hN) (fun _ _ => rfl) hlt).1
    rw [F.h0 N hN] at hb
    have e1 : (N:ℝ) * (c / N) = c := by field_simp
    rw [e1] at hb
    rw [fa N _ _ hN0 (by linarith), fe S0 N _ hN0]; exact hb
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hlt := F.idx_lt ht0 ht1 hN
    have hi' : (⌊t * N⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast hlt
    have hb := (lam_sq_bounds (F.hE N hN) (F.hτ hN) (fun _ _ => rfl) hlt).2
    rw [F.h0 N hN] at hb
    have e1 : (N:ℝ) * (c / N) = c := by field_simp
    rw [e1] at hb
    have hd : 0 < (N:ℝ) + Real.log N + 1 := by linarith
    rw [fb N _ hN0 (by linarith), ff S0 N _ (Real.log N) hN0 hd]; exact hb

/-- the load `N λ_iβ_i → 1/(1−t)` (the insider's rate is `1/(T−t)` per unit time). -/
theorem load_limit :
    Tendsto (fun N : ℕ => (N : ℝ) * (lam N ⌊t * N⌋₊ * bet (lam N) (α N) ⌊t * N⌋₊)) atTop
      (𝓝 (1 / (1 - t))) := by
  have hx := tendsto_x ht0
  have a5 := L5 hx tendsto_e (ℓ := fun N : ℕ => Real.log N / N) tendsto_l ht1
  have a6 := L6 hx tendsto_e (ℓ := fun N : ℕ => Real.log N / N) tendsto_l ht1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a6 a5 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hlt := F.idx_lt ht0 ht1 hN
    have hi' : (⌊t * N⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast hlt
    have hb := (u_bounds (F.hE N hN) (F.hτ hN) (fun _ _ => rfl) hlt).1
    rw [fa N _ _ hN0 (by linarith)]
    exact mul_le_mul_of_nonneg_left hb hN0.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hlt := F.idx_lt ht0 ht1 hN
    have hi' : (⌊t * N⌋₊ : ℝ) + 1 ≤ N := by exact_mod_cast hlt
    have hb := (u_bounds (F.hE N hN) (F.hτ hN) (fun _ _ => rfl) hlt).2
    rw [fb N _ hN0 (by linarith)]
    exact mul_le_mul_of_nonneg_left hb hN0.le

/-- `λ_iβ_i → 0` while the step ratio `Σ_i/Σ_{i+1} = 1/(1−λ_iβ_i) → 1`. -/
theorem ratio_limit :
    Tendsto (fun N => sig N ⌊t * N⌋₊ / sig N (⌊t * N⌋₊ + 1)) atTop (𝓝 1) := by
  have hu : Tendsto (fun N : ℕ => lam N ⌊t * N⌋₊ * bet (lam N) (α N) ⌊t * N⌋₊) atTop (𝓝 0) := by
    have := (F.load_limit ht0 ht1).mul tendsto_e
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    field_simp
  have this : Tendsto (fun N : ℕ => 1 / (1 - lam N ⌊t * N⌋₊ * bet (lam N) (α N) ⌊t * N⌋₊))
      atTop (𝓝 (1 / (1 - 0))) :=
    (tendsto_const_nhds (x := (1:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).sub hu) (by norm_num)
  rw [sub_zero, div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hlt := F.idx_lt ht0 ht1 hN
  have e := sig_succ_eq (F.hE N hN) hlt
  have hp := (F.hE N hN).hsig ⌊t * N⌋₊ hlt.le
  have hu1 : 0 < 1 - lam N ⌊t * N⌋₊ * bet (lam N) (α N) ⌊t * N⌋₊ := by
    have := u_le (F.hE N hN) hlt; linarith
  rw [e]; field_simp

/-- `α_i λ_i → 1/2` (exactly `α_iλ_i = (1−λ_iβ_i)/2`). -/
theorem alpha_lam_limit :
    Tendsto (fun N => α N ⌊t * N⌋₊ * lam N ⌊t * N⌋₊) atTop (𝓝 (1 / 2)) := by
  have hu : Tendsto (fun N : ℕ => lam N ⌊t * N⌋₊ * bet (lam N) (α N) ⌊t * N⌋₊) atTop (𝓝 0) := by
    have := (F.load_limit ht0 ht1).mul tendsto_e
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    field_simp
  have := ((tendsto_const_nhds (x := (1:ℝ))).sub hu).div_const 2
  simp only [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (alpha_lam (F.hE N hN) (F.idx_lt ht0 ht1 hN)).symm

/-- **Kyle's constant**: `λ_{⌊tN⌋}^{(N)} → √(Σ_0/c)` (`c = σ_u² T`; `= σ_v/(σ_u √T)`), the same value
for every `t ∈ [0,1)`. -/
theorem lam_limit : Tendsto (fun N => lam N ⌊t * N⌋₊) atTop (𝓝 (Real.sqrt (S0 / c))) := by
  have h1 := (F.lam_sq_limit ht0 ht1).div_const c
  have h2 := h1.sqrt
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hl := (F.hE N hN).coeff.hlam ⌊t * N⌋₊ (F.idx_lt ht0 ht1 hN)
  rw [mul_div_cancel_left₀ _ F.hc.ne']
  exact Real.sqrt_sq hl.le

/-- the insider's rate: `N β_{⌊tN⌋} → (1/(1−t)) / √(Σ_0/c)` (`β_i` per unit of the step variance
`s = c/N`; in continuous time `β_t = 1/(λ (T−t))` with `λ = √(Σ_0/c)`). -/
theorem beta_limit :
    Tendsto (fun N : ℕ => (N : ℝ) * bet (lam N) (α N) ⌊t * N⌋₊) atTop
      (𝓝 (1 / (1 - t) / Real.sqrt (S0 / c))) := by
  have hpos : Real.sqrt (S0 / c) ≠ 0 := (Real.sqrt_pos.2 (div_pos F.hS0 F.hc)).ne'
  have := (F.load_limit ht0 ht1).div (F.lam_limit ht0 ht1) hpos
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hl := (F.hE N hN).coeff.hlam ⌊t * N⌋₊ (F.idx_lt ht0 ht1 hN)
  simp only [Pi.div_apply]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hl.ne']

end Fam

end Limit

/-- the hypothesis `Fam` is satisfiable: for every `S0, c > 0` there is a family of equal-step
equilibria (existence, [AH]); by `equil_unique` it is the only one. -/
theorem exists_fam (S0 c : ℝ) (hS0 : 0 < S0) (hc : 0 < c) :
    ∃ lam sig α δ : ℕ → ℕ → ℝ, Fam S0 c lam sig α δ := by
  have : ∀ N : ℕ, ∃ lam sig α δ : ℕ → ℝ, sig 0 = S0 ∧ Equil lam sig α δ (fun _ => c / (N : ℝ)) N := by
    intro N
    refine exists_equil N _ (fun i hi => ?_) S0 hS0
    have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact div_pos hc this
  choose lam sig α δ h0 hE using this
  exact ⟨lam, sig, α, δ, ⟨hS0, hc, fun N _ => hE N, fun N _ => h0 N⟩⟩

end Fama.ThmJ.KyleLimit
