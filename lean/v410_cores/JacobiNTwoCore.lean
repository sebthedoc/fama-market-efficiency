/-
JacobiNTwoCore: no round trips on a transition path with two or more insiders
(`mru:thm:N2`, Theorem 7.84 of the text).

* Part 1: the scalar `K_t = 4 κ_t` in the forms of `mru:lem:forms`, and what a violation
  `K_t > 1` forces (`mru:lem:viol`(i), (ii)).
* Part 2: `K_t ≤ 1` on every solution when `N ≥ 2` (`mru:thm:N2`), and `K_t ≤ 1` for every
  `N` under the gap certificate (`mru:cor:weaker`).
* Part 3: from `K_t ≤ 1` to the sign of the round-trip form, for all sequences whose series
  converges, and for all `x` with `Σ q^n x_n² < ∞` on every solution with `A` bounded above,
  `a = 0` included.
* `Path` assumes `z_n > 0`; `z_pos_of_printed` derives it from the printed conditions.

Indexing as in `JacobiLotCornerCore`: batch `t ≥ 1` of the text is index `n = t - 1`.
Imports Mathlib through `JacobiLotCornerCore`.
-/
import JacobiLotCornerCore

open Real Set Filter Topology

namespace FamaV400.JacobiLot

namespace Path

/-- A product of two numbers at most one, the second nonnegative, is at most one. -/
private theorem le_one_mul {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

variable {α q S iot τ : ℝ} {N : ℕ} {g z lam A : ℕ → ℝ}

/-! ## Part 1: forms of `K_t` -/

/-- `K_t = 4 κ_t = c₁ θ_{t+1}² λ_t / λ_{t+1}`. -/
noncomputable def KK (α q iot : ℝ) (N : ℕ) (g lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  q * α ^ 2 * th α iot N g (n + 1) ^ 2 * lam n / lam (n + 1)

/-- `K_t = u_{t+1} (ψ_t + ρ_t r_t)` with `u = 1 + η`. -/
theorem KK_eq (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    KK α q iot N g lam n =
      (1 + et α iot N g (n + 1)) *
        (1 - et α iot N g n - rr α iot τ g z n + rho α q iot N g n * rr α iot τ g z n) := by
  have s1 := P.signs (n + 1)
  have r1 : 1 - rr α iot τ g z (n + 1) ≠ 0 := (show 0 < 1 - rr α iot τ g z (n + 1) by
    linarith [s1.2.2.2.1]).ne'
  have h4 := P.four_kappa n
  have hrec := P.recursion n
  rw [(P.lemma_a n).2.1] at hrec
  have l1 := s1.2.2.2.2.2.ne'
  have e : KK α q iot N g lam n =
      4 * (q * α ^ 2 * th α iot N g (n + 1) ^ 2 * lam n / (4 * lam (n + 1))) := by
    unfold KK; field_simp
  rw [e, h4, div_eq_iff r1]
  linear_combination (1 + et α iot N g (n + 1)) * hrec

/-- `mru:lem:forms`(b), second form:
`K_t² = α² q ρ_t θ_{t+1}² u_{t+1} η_t / η_{t+1}`. -/
theorem KK_sq (P : Path α q S iot τ N g z lam A) (n : ℕ) :
    KK α q iot N g lam n ^ 2 =
      α ^ 2 * q * rho α q iot N g n * th α iot N g (n + 1) ^ 2 *
        (1 + et α iot N g (n + 1)) * (et α iot N g n / et α iot N g (n + 1)) := by
  obtain ⟨φ0, y0, ey, el, _⟩ := P.bayes n
  obtain ⟨φ1, y1, ey1, el1, _⟩ := P.bayes (n + 1)
  have hN : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by linarith [P.N_real]).ne'
  have S0 := P.S_pos.ne'
  have G0 := (P.gam_pos n).ne'
  have G1 := (P.gam_pos (n + 1)).ne'
  have l0 := (P.signs n).2.2.2.2.2
  have l1 := (P.signs (n + 1)).2.2.2.2.2
  have eg1 : g (n + 1) = phi α iot g n * gam α iot g n := by unfold phi; field_simp
  have eg2 : g (n + 1 + 1) = phi α iot g (n + 1) * gam α iot g (n + 1) := by
    unfold phi; field_simp
  have sq0 : lam n ^ 2 = yy α iot g n * (phi α iot g n * gam α iot g n) / S := by
    have h : lam n ^ 2 = (lam n * (N * z n)) * g (n + 1) / S := by
      rw [sq]; nth_rw 2 [el]; ring
    rw [h, ← ey, eg1]
  have sq1 : lam (n + 1) ^ 2 =
      yy α iot g (n + 1) * (phi α iot g (n + 1) * gam α iot g (n + 1)) / S := by
    have h : lam (n + 1) ^ 2 = (lam (n + 1) * (N * z (n + 1))) * g (n + 1 + 1) / S := by
      rw [sq]; nth_rw 2 [el1]; ring
    rw [h, ← ey1, eg2]
  have eθ : th α iot N g (n + 1) =
      phi α iot g (n + 1) * (1 + et α iot N g (n + 1)) := by
    rw [(P.lemma_a (n + 1)).1]; unfold et; have := φ1.ne'; field_simp
  have eu : 1 + et α iot N g (n + 1) = th α iot N g (n + 1) / phi α iot g (n + 1) := by
    rw [eθ]; have := φ1.ne'; field_simp
  have eK : KK α q iot N g lam n ^ 2 =
      (q * α ^ 2 * th α iot N g (n + 1) ^ 2) ^ 2 * (lam n ^ 2 / lam (n + 1) ^ 2) := by
    unfold KK; ring
  have := φ0.ne'
  have := φ1.ne'
  have := y0.ne'
  have := y1.ne'
  have := P.α_pos.ne'
  rw [eK, sq0, sq1, eu]
  unfold rho vth et
  rw [eg1]
  field_simp

/-- `K_t = u_{t+1} (1 - η_t - r_t (1 - ρ_t))`, so `K_t > 1` forces `ρ_t > 1`
(`mru:lem:viol`(i)). -/
theorem viol_rho (P : Path α q S iot τ N g z lam A) (n : ℕ)
    (h : 1 < KK α q iot N g lam n) : 1 < rho α q iot N g n := by
  by_contra hc
  have hρ : rho α q iot N g n ≤ 1 := not_lt.mp hc
  have s0 := P.signs n
  have e1 := (P.signs (n + 1)).2.1
  have ρ0 := (P.rho_pos n).1
  set x := et α iot N g (n + 1) with hx
  set e := et α iot N g n with he
  set r := rr α iot τ g z n with hr
  set ρ := rho α q iot N g n with hρ'
  have hK := P.KK_eq n
  rw [← hx, ← he, ← hr, ← hρ'] at hK
  -- `η_{t+1} > u_{t+1} η_t`
  have h1 : (1 + x) * e < x := by
    have h2 : (1 + x) * (1 - e - r + ρ * r) ≤ (1 + x) * (1 - e) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := mul_le_mul_of_nonneg_right hρ s0.1.le
      linarith
    linarith [hK ▸ h]
  have hsq := P.KK_sq n
  rw [← hx, ← he, ← hρ'] at hsq
  have t0 := P.th_pos (n + 1)
  have t1 : th α iot N g (n + 1) ≤ 1 := by
    have hN := P.N_real
    have : 0 ≤ yy α iot g (n + 1) * (((N:ℝ) - 1) / N) :=
      mul_nonneg (P.bayes (n + 1)).2.1.le (div_nonneg (by linarith) (by linarith))
    unfold th; linarith
  have ratio : (1 + x) * (e / x) ≤ 1 := by
    rw [mul_div_assoc', div_le_one e1]; exact h1.le
  have c : α ^ 2 * q < 1 := by
    have a : α ^ 2 ≤ 1 := pow_le_one₀ P.α_pos.le P.α_le
    exact lt_of_le_of_lt (mul_le_of_le_one_left P.q_pos.le a) P.q_lt
  have c0 : 0 ≤ α ^ 2 * q := mul_nonneg (sq_nonneg _) P.q_pos.le
  have rt : ρ * th α iot N g (n + 1) ^ 2 ≤ 1 :=
    le_one_mul hρ (sq_nonneg _) (pow_le_one₀ t0.le t1)
  have rt0 : 0 ≤ ρ * th α iot N g (n + 1) ^ 2 := mul_nonneg ρ0.le (sq_nonneg _)
  have ratio0 : 0 ≤ (1 + x) * (e / x) :=
    mul_nonneg (by linarith) (div_nonneg s0.2.1.le e1.le)
  have le : KK α q iot N g lam n ^ 2 ≤ α ^ 2 * q := by
    have e' : KK α q iot N g lam n ^ 2 =
        α ^ 2 * q * ((ρ * th α iot N g (n + 1) ^ 2) * ((1 + x) * (e / x))) := by
      rw [hsq]; ring
    rw [e']
    exact mul_le_of_le_one_right c0 (le_one_mul rt ratio0 ratio)
  have : (1:ℝ) < KK α q iot N g lam n ^ 2 := one_lt_pow₀ h two_ne_zero
  linarith

/-- `mru:lem:viol`(ii): a violation forces `η_{t+1} > N η_t`, and hence `y_{t+1} > y_t`. -/
theorem viol_eta (P : Path α q S iot τ N g z lam A) (n : ℕ)
    (h : 1 < KK α q iot N g lam n) :
    (N:ℝ) * et α iot N g n < et α iot N g (n + 1) ∧ yy α iot g n < yy α iot g (n + 1) := by
  suffices H : (N:ℝ) * et α iot N g n < et α iot N g (n + 1) by
    refine ⟨H, ?_⟩
    have N1 := P.N_real
    have e0 := (P.signs n).2.1
    have lt : et α iot N g n < et α iot N g (n + 1) :=
      lt_of_le_of_lt (le_mul_of_one_le_left e0.le N1) H
    have φ0 := (P.bayes n).1
    have φ1 := (P.bayes (n + 1)).1
    have N0 : (0:ℝ) < N := by linarith
    unfold et at lt
    rw [div_lt_div_iff₀ (mul_pos N0 φ0) (mul_pos N0 φ1)] at lt
    have a : yy α iot g n * phi α iot g (n + 1) < yy α iot g (n + 1) * phi α iot g n := by
      refine lt_of_mul_lt_mul_left (a := (N:ℝ)) ?_ N0.le
      linear_combination lt
    have f : ∀ k, phi α iot g k = 1 - yy α iot g k := fun k => by unfold yy; ring
    rw [f, f] at a
    linear_combination a
  have hρ := P.viol_rho n h
  obtain ⟨φ0, y0, _⟩ := P.bayes n
  obtain ⟨φ1, _⟩ := P.bayes (n + 1)
  have hN : (N:ℝ) ≠ 0 := (show (0:ℝ) < N by linarith [P.N_real]).ne'
  have e1 := (P.signs (n + 1)).2.1
  set x := et α iot N g (n + 1) with hx
  have eθ : th α iot N g (n + 1) = phi α iot g (n + 1) * (1 + x) := by
    rw [hx, (P.lemma_a (n + 1)).1]; unfold et; have := φ1.ne'; field_simp
  have eρ : rho α q iot N g n = (q * vth α iot g n) * (phi α iot g n * (1 + x)) := by
    unfold rho; rw [eθ]; have := φ1.ne'; field_simp
  have v0 : 0 < vth α iot g n :=
    div_pos (mul_pos (pow_pos P.α_pos _) (P.g_pos _)) (P.gam_pos _)
  have v1 : vth α iot g n ≤ 1 := by
    unfold vth
    rw [div_le_one (P.gam_pos _)]
    unfold gam
    linarith [P.iot_nonneg]
  have qv : q * vth α iot g n ≤ 1 := le_one_mul P.q_lt.le v0.le v1
  have w0 : 0 ≤ phi α iot g n * (1 + x) := mul_nonneg φ0.le (by linarith)
  have gt : 1 < phi α iot g n * (1 + x) :=
    lt_of_lt_of_le (eρ ▸ hρ) (mul_le_of_le_one_left w0 qv)
  have ey : (N:ℝ) * et α iot N g n = yy α iot g n / phi α iot g n := by
    unfold et; have := φ0.ne'; field_simp
  have ephi : yy α iot g n = 1 - phi α iot g n := rfl
  rw [ey, div_lt_iff₀ φ0, ephi]
  nlinarith

/-! ## Part 2: the scalar bound -/

/-- `√N (1 + N x) - (1 + x)²` is positive on `[0, 1]` for `N ≥ 2`. -/
theorem sqrt_quad_pos {N x : ℝ} (hN : 2 ≤ N) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 + x) ^ 2 < sqrt N * (1 + N * x) := by
  have s0 : 0 ≤ sqrt N := sqrt_nonneg _
  have s2 : sqrt N ^ 2 = N := sq_sqrt (by linarith)
  have s14 : (7:ℝ) / 5 ≤ sqrt N := by
    refine (le_sqrt (by norm_num) (by linarith)).mpr ?_
    norm_num; linarith
  have e0 : 0 < sqrt N - 1 := by linarith
  have e1 : 0 < sqrt N * (1 + N) - 4 := by
    have : (7:ℝ) / 5 * 3 ≤ sqrt N * (1 + N) :=
      mul_le_mul s14 (by linarith) (by norm_num) s0
    linarith
  have key : sqrt N * (1 + N * x) - (1 + x) ^ 2 =
      (1 - x) * (sqrt N - 1) + x * (sqrt N * (1 + N) - 4) + x * (1 - x) := by ring
  have a : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have b : 0 < (1 - x) * (sqrt N - 1) + x * (sqrt N * (1 + N) - 4) := by
    rcases h1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) e0) (mul_nonneg h0 e1.le)
    · rw [h]; simpa using e1
  linarith

/-- **`mru:thm:N2`, scalar bound**: with `N ≥ 2` insiders `K_t = 4 κ_t ≤ 1` at every batch of
every solution. -/
theorem KK_le_one (P : Path α q S iot τ N g z lam A) (hN : 2 ≤ N) (n : ℕ) :
    KK α q iot N g lam n ≤ 1 := by
  by_contra hc
  have h : 1 < KK α q iot N g lam n := not_le.mp hc
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hρ := P.viol_rho n h
  have heta := (P.viol_eta n h).1
  obtain ⟨φ0, y0, _⟩ := P.bayes n
  obtain ⟨φ1, y1, _⟩ := P.bayes (n + 1)
  have s0 := P.signs n
  have s1 := P.signs (n + 1)
  set x := et α iot N g (n + 1) with hx
  set e := et α iot N g n with he
  have x0 : 0 < x := s1.2.1
  have x1 : x < 1 := by linarith [s1.1, s1.2.2.1]
  have eθ : th α iot N g (n + 1) = phi α iot g (n + 1) * (1 + x) := by
    rw [hx, (P.lemma_a (n + 1)).1]; unfold et; have := φ1.ne'; field_simp
  have eφ : phi α iot g (n + 1) * (1 + N * x) = 1 := by
    rw [hx]; unfold et yy
    have := φ1.ne'
    field_simp
    ring
  have eρ : rho α q iot N g n = (q * vth α iot g n * phi α iot g n) * (1 + x) := by
    unfold rho; rw [eθ]; have := φ1.ne'; field_simp
  have v0 : 0 < vth α iot g n :=
    div_pos (mul_pos (pow_pos P.α_pos _) (P.g_pos _)) (P.gam_pos _)
  have v1 : vth α iot g n ≤ 1 := by
    unfold vth
    rw [div_le_one (P.gam_pos _)]
    unfold gam
    linarith [P.iot_nonneg]
  have φle : phi α iot g n ≤ 1 := by
    have : phi α iot g n = 1 - yy α iot g n := by unfold yy; ring
    linarith
  have ρu : rho α q iot N g n ≤ 1 + x := by
    rw [eρ]
    exact mul_le_of_le_one_left (by linarith)
      (le_one_mul (le_one_mul P.q_lt.le v0.le v1) φ0.le φle)
  have ρ0 := (P.rho_pos n).1
  have c : α ^ 2 * q ≤ 1 := by
    have a : α ^ 2 ≤ 1 := pow_le_one₀ P.α_pos.le P.α_le
    exact (mul_le_of_le_one_left P.q_pos.le a).trans P.q_lt.le
  have ratio : e / x < 1 / N := by
    rw [div_lt_div_iff₀ x0 hN0]; linarith
  set t := th α iot N g (n + 1) with ht
  have t0 : 0 < t := P.th_pos (n + 1)
  have sq_lt : KK α q iot N g lam n ^ 2 < (t * (1 + x)) ^ 2 / N := by
    rw [P.KK_sq n, ← hx, ← he, ← ht]
    have m1 : α ^ 2 * q * rho α q iot N g n ≤ 1 + x :=
      (mul_le_of_le_one_left ρ0.le c).trans ρu
    have m2 : α ^ 2 * q * rho α q iot N g n * t ^ 2 * (1 + x) ≤ (1 + x) * t ^ 2 * (1 + x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (sq_nonneg _)) (by linarith)
    have pos : 0 < (1 + x) * t ^ 2 * (1 + x) :=
      mul_pos (mul_pos (by linarith) (pow_pos t0 _)) (by linarith)
    have r0 : 0 ≤ e / x := div_nonneg s0.2.1.le x0.le
    calc α ^ 2 * q * rho α q iot N g n * t ^ 2 * (1 + x) * (e / x)
        ≤ (1 + x) * t ^ 2 * (1 + x) * (e / x) := mul_le_mul_of_nonneg_right m2 r0
      _ < (1 + x) * t ^ 2 * (1 + x) * (1 / N) := mul_lt_mul_of_pos_left ratio pos
      _ = (t * (1 + x)) ^ 2 / N := by ring
  have one : (1:ℝ) < KK α q iot N g lam n ^ 2 := one_lt_pow₀ h two_ne_zero
  have lt : (N:ℝ) < (t * (1 + x)) ^ 2 := by
    have := lt_trans one sq_lt
    rwa [one_lt_div hN0] at this
  have et2 : t * (1 + x) * (1 + N * x) = (1 + x) ^ 2 := by
    rw [eθ]; linear_combination (1 + x) ^ 2 * eφ
  have d0 : 0 < 1 + N * x := by
    have := mul_pos hN0 x0; linarith
  have lt2 : sqrt N * (1 + N * x) < (1 + x) ^ 2 := by
    have : sqrt N < t * (1 + x) := by
      have := sqrt_lt_sqrt hN0.le lt
      rwa [sqrt_sq (mul_nonneg t0.le (by linarith))] at this
    calc sqrt N * (1 + N * x) < t * (1 + x) * (1 + N * x) := mul_lt_mul_of_pos_right this d0
      _ = (1 + x) ^ 2 := et2
  exact absurd (sqrt_quad_pos hN2 x0.le x1.le) (not_lt.mpr lt2.le)

/-- **`mru:cor:weaker`**: for every `N`, the gap certificate (G1) at `t` implies `κ_t ≤ 1/4`. -/
theorem KK_le_one_of_rho (P : Path α q S iot τ N g z lam A) (n : ℕ)
    (h : rho α q iot N g n ≤ 1) : KK α q iot N g lam n ≤ 1 :=
  le_of_not_gt fun hc => absurd (P.viol_rho n hc) (not_lt.mpr h)

/-! ## Part 3: the round-trip form -/

/-- `K_t ≤ 1` gives the certificate `igr:eq:super` with `ϖ = θ²/2`, so no round trip with a
convergent payoff series pays. -/
theorem no_round_trip_of_KK (P : Path α q S iot τ N g z lam A)
    (h : ∀ n, KK α q iot N g lam n ≤ 1) (x : ℕ → ℝ)
    (hs : Summable (term α q (th α iot N g) lam x)) :
    Qform α q (th α iot N g) lam x ≤ 0 ∧ (x ≠ 0 → Qform α q (th α iot N g) lam x < 0) := by
  set w : ℕ → ℝ := fun n => th α iot N g n ^ 2 / 2 with hw
  have w0 : ∀ n, 0 < w n := fun n => div_pos (pow_pos (P.th_pos n) _) two_pos
  have half : ∀ n, q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) ≤ 1 / 2 := by
    intro n
    have e : q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) = KK α q iot N g lam n / 2 := by
      simp only [hw]; unfold KK; ring
    rw [e]
    linarith [h n]
  have lt1 : ∀ n, q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) < 1 := fun n =>
    lt_of_le_of_lt (half n) (by norm_num)
  refine Qform_neg_of_certificate P.q_pos P.q_lt (fun n => (P.signs n).2.2.2.2.2) w w0 lt1
    (fun n => ?_) x hs
  have d0 : 0 < 1 - q * α ^ 2 * (lam n / lam (n + 1)) * w (n + 1) := sub_pos.mpr (lt1 n)
  rw [div_le_iff₀ (mul_pos four_pos d0)]
  have := mul_le_mul_of_nonneg_left (show 2 ≤ 4 * (1 - q * α ^ 2 *
    (lam n / lam (n + 1)) * w (n + 1)) by linarith [half n]) (w0 n).le
  have e : w n * 2 = th α iot N g n ^ 2 := by simp only [hw]; ring
  linarith

/-- The price coefficient is bounded if `α < 1` or `ι = 0`. -/
theorem lam_bounded (P : Path α q S iot τ N g z lam A) (h : α < 1 ∨ iot = 0) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ n, lam n ≤ Λ := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, g n ≤ M := by
    have step : ∀ n, g (n + 1) ≤ α ^ 2 * g n + iot := by
      intro n
      have e : g (n + 1) = phi α iot g n * gam α iot g n := by
        unfold phi; have := (P.gam_pos n).ne'; field_simp
      have φle : phi α iot g n ≤ 1 := by
        have : phi α iot g n = 1 - yy α iot g n := by unfold yy; ring
        linarith [(P.bayes n).2.1]
      rw [e]
      exact mul_le_of_le_one_left (P.gam_pos n).le φle
    have a1 : α ^ 2 ≤ 1 := pow_le_one₀ P.α_pos.le P.α_le
    rcases h with h | h
    · have a2 : 0 < 1 - α ^ 2 := by
        have : α ^ 2 < 1 := pow_lt_one₀ P.α_pos.le h two_ne_zero
        linarith
      refine ⟨max (g 0) (iot / (1 - α ^ 2)), le_trans P.g0_pos.le (le_max_left _ _), fun n => ?_⟩
      induction n with
      | zero => exact le_max_left _ _
      | succ n ih =>
        set M := max (g 0) (iot / (1 - α ^ 2)) with hM
        have hi : iot ≤ (1 - α ^ 2) * M := by
          have := (div_le_iff₀ a2).mp (le_max_right (g 0) (iot / (1 - α ^ 2)))
          rw [← hM] at this
          linarith
        have := mul_le_mul_of_nonneg_left ih (sq_nonneg α)
        linarith [step n]
    · refine ⟨g 0, P.g0_pos.le, fun n => ?_⟩
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have := mul_le_of_le_one_left (P.g_pos n).le a1
        have := step n
        linarith
  refine ⟨sqrt (M / S), ?_, ?_⟩
  · exact sqrt_nonneg _
  · intro n
    obtain ⟨φ0, y0, ey, el, _⟩ := P.bayes n
    have l0 := (P.signs n).2.2.2.2.2
    have y1 : yy α iot g n ≤ 1 := by unfold yy; linarith
    have e : lam n ^ 2 = yy α iot g n * g (n + 1) / S := by
      have h : lam n ^ 2 = (lam n * (N * z n)) * g (n + 1) / S := by
        rw [sq]; nth_rw 2 [el]; ring
      rw [h, ← ey]
    have le : lam n ^ 2 ≤ M / S := by
      rw [e]
      refine div_le_div_of_nonneg_right ?_ P.S_pos.le
      exact (mul_le_of_le_one_left (P.g_pos _).le y1).trans (hM _)
    exact le_sqrt_of_sq_le le

theorem th_le_one (P : Path α q S iot τ N g z lam A) (n : ℕ) : th α iot N g n ≤ 1 := by
  have hN := P.N_real
  have : 0 ≤ yy α iot g n * (((N:ℝ) - 1) / N) :=
    mul_nonneg (P.bayes n).2.1.le (div_nonneg (by linarith) (by linarith))
  unfold th; linarith

/- One long proof by contradiction, hence the raised limit. -/
set_option maxHeartbeats 2000000 in
/-- The case `a = 0` (`α = 1`): on a solution with `A` bounded above, `λ` is bounded for every
`ι ≥ 0`. Above a level `Γ`, a rise of `γ` would make `λ` decay geometrically, which contradicts
the bound on `A`. -/
theorem lam_bounded_unit {q S iot τ : ℝ} {N : ℕ} {g z lam A : ℕ → ℝ}
    (P : Path 1 q S iot τ N g z lam A) (Ab : ℝ) (hAb : ∀ n, A n ≤ Ab) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ n, lam n ≤ Λ := by
  have N1 := P.N_real
  have N0 : (0:ℝ) < N := by linarith
  have S0 := P.S_pos
  have q0 := P.q_pos
  have q1 := P.q_lt
  have i0 := P.iot_nonneg
  set rq := sqrt q with hsq
  have sq0 : 0 < rq := sqrt_pos.mpr q0
  have sq2 : rq ^ 2 = q := sq_sqrt q0.le
  have sq1 : rq < 1 := by
    have := sqrt_lt_sqrt q0.le q1; rwa [sqrt_one] at this
  set e := (1 - rq) / 2 with he
  have e0 : 0 < e := by rw [he]; linarith
  have e2 : e ≤ 1 / 2 := by rw [he]; linarith
  set M : ℝ := (N:ℝ) + 1 with hM
  have M0 : 0 < M := by rw [hM]; linarith
  have c1 : 0 ≤ 4 * τ ^ 2 * S * M ^ 3 / e ^ 2 := by positivity
  have c2 : 0 ≤ M * iot / e := by positivity
  have c3 : 0 ≤ 2 * M * iot / (1 - q) :=
    div_nonneg (by positivity) (by linarith)
  set Γ := 4 * τ ^ 2 * S * M ^ 3 / e ^ 2 + M * iot / e + 2 * M * iot / (1 - q) + 1 with hΓ
  have Γ0 : 0 < Γ := by rw [hΓ]; linarith
  set γ : ℕ → ℝ := fun n => gam 1 iot g n with hγ
  have γ0 : ∀ n, 0 < γ n := P.gam_pos
  have yb : ∀ n, 0 < yy 1 iot g n ∧ yy 1 iot g n < 1 ∧ phi 1 iot g n = 1 - yy 1 iot g n ∧
      1 / M < phi 1 iot g n ∧ 0 < phi 1 iot g n := by
    intro n
    obtain ⟨φ0, y0, _⟩ := P.bayes n
    have hy := (P.signs n).2.2.2.2.1
    have e1 : phi 1 iot g n = 1 - yy 1 iot g n := by unfold yy; ring
    refine ⟨y0, by linarith, e1, ?_, φ0⟩
    have : (N:ℝ) / (N + 1) = 1 - 1 / M := by rw [hM]; field_simp; ring
    linarith
  have gstep : ∀ n, γ (n + 1) = γ n + iot - yy 1 iot g n * γ n := by
    intro n
    have G := (P.gam_pos n).ne'
    have : g (n + 1) = phi 1 iot g n * γ n := by
      simp only [hγ]; unfold phi; field_simp
    have h1 : γ (n + 1) = g (n + 1) + iot := by simp [hγ, gam]
    rw [h1, this, (yb n).2.2.1]; ring
  have lsq : ∀ n, lam n ^ 2 * S = yy 1 iot g n * phi 1 iot g n * γ n := by
    intro n
    obtain ⟨_, _, ey, el, _⟩ := P.bayes n
    have G := (P.gam_pos n).ne'
    have eg : g (n + 1) = phi 1 iot g n * γ n := by
      simp only [hγ]; unfold phi; field_simp
    have h : lam n ^ 2 = (lam n * (N * z n)) * g (n + 1) / S := by
      rw [sq]; nth_rw 2 [el]; ring
    rw [h, ← ey, eg]; field_simp
  -- beyond `Γ`, `γ` cannot rise
  have noRise : ∀ n, Γ ≤ γ n → γ (n + 1) ≤ γ n := by
    by_contra hc
    push Not at hc
    obtain ⟨n, hn, rise⟩ := hc
    have small : ∀ m, Γ ≤ γ m → γ m < γ (m + 1) →
        lam (m + 1) ≤ rq * lam m ∧ γ (m + 1) < γ (m + 2) := by
      intro m hm hr
      have ym := yb m
      have ym1 := yb (m + 1)
      have yg : yy 1 iot g m * γ m < iot := by linarith [gstep m]
      have yΓ : yy 1 iot g m * Γ ≤ iot := (mul_le_mul_of_nonneg_left hm ym.1.le).trans yg.le
      have rle : rr 1 iot τ g z m ≤ e := by
        have rb := (P.lemma_b m).2
        have r0 := (P.signs m).1
        have h1 : rr 1 iot τ g z m ^ 2 ≤ e ^ 2 := by
          rw [rb, div_le_iff₀ (mul_pos (mul_pos (pow_pos N0 2) (P.gam_pos m))
            (pow_pos ym.2.2.2.2 3))]
          have a : 4 * τ ^ 2 * S * M ^ 3 ≤ e ^ 2 * γ m := by
            have : 4 * τ ^ 2 * S * M ^ 3 / e ^ 2 ≤ γ m := by
              refine le_trans ?_ hm; rw [hΓ]; linarith
            rw [div_le_iff₀ (pow_pos e0 2)] at this; linarith
          have b : 1 ≤ M ^ 3 * phi 1 iot g m ^ 3 := by
            rw [← mul_pow]; refine one_le_pow₀ ?_
            have := ym.2.2.2.1
            rw [div_lt_iff₀ M0] at this; linarith
          have d : 4 * τ ^ 2 * S * yy 1 iot g m ≤ 4 * τ ^ 2 * S := by
            have : 0 ≤ 4 * τ ^ 2 * S := by positivity
            exact mul_le_of_le_one_right this ym.2.1.le
          have f : 4 * τ ^ 2 * S ≤ e ^ 2 * γ m * phi 1 iot g m ^ 3 := by
            have h0 : 0 ≤ 4 * τ ^ 2 * S := by positivity
            have h2 := mul_le_mul_of_nonneg_left b h0
            have h3 := mul_le_mul_of_nonneg_right a (pow_nonneg ym.2.2.2.2.le 3)
            nlinarith
          have g1 : e ^ 2 * γ m * phi 1 iot g m ^ 3 ≤
              e ^ 2 * ((N:ℝ) ^ 2 * gam 1 iot g m * phi 1 iot g m ^ 3) := by
            have h0 : 0 ≤ e ^ 2 * γ m * phi 1 iot g m ^ 3 :=
              mul_nonneg (mul_nonneg (sq_nonneg _) (γ0 m).le) (pow_nonneg ym.2.2.2.2.le 3)
            have h2 : (1:ℝ) ≤ (N:ℝ) ^ 2 := one_le_pow₀ N1
            have := mul_le_mul_of_nonneg_left h2 h0
            simp only [hγ] at this ⊢
            linarith
          linarith
        nlinarith
      have ele : et 1 iot N g m ≤ e := by
        have h1 : et 1 iot N g m ≤ yy 1 iot g m * M := by
          unfold et
          rw [div_le_iff₀ (mul_pos N0 ym.2.2.2.2)]
          have h2 : 1 ≤ M * (N * phi 1 iot g m) := by
            have h3 : 1 < M * phi 1 iot g m := by
              have := ym.2.2.2.1
              rw [div_lt_iff₀ M0] at this; linarith
            have h4 := mul_le_mul_of_nonneg_left N1 (mul_nonneg M0.le ym.2.2.2.2.le)
            nlinarith
          have := mul_le_mul_of_nonneg_left h2 ym.1.le
          linarith
        have h2 : M * iot ≤ e * Γ := by
          have : M * iot / e ≤ Γ := by rw [hΓ]; linarith
          rw [div_le_iff₀ e0] at this; linarith
        have h3 : yy 1 iot g m * M * Γ ≤ e * Γ := by
          have := mul_le_mul_of_nonneg_left yΓ M0.le
          linarith
        exact h1.trans (le_of_mul_le_mul_right h3 Γ0)
      have ψ : rq ≤ ps 1 q lam A m := by
        rw [(P.lemma_a m).2.1]
        have : rq = 1 - 2 * e := by rw [he]; ring
        linarith
      have down : lam (m + 1) ≤ rq * lam m := by
        have a1 := (P.lemma_a (m + 1)).2.2
        have l0 := (P.signs m).2.2.2.2.2
        have l1 := (P.signs (m + 1)).2.2.2.2.2
        have θ1 := P.th_le_one (m + 1)
        have θ0 := P.th_pos (m + 1)
        have φ1 : phi 1 iot g (m + 1) ≤ 1 := by linarith [ym1.1, ym1.2.2.1]
        have τz : 0 ≤ 2 * τ * z (m + 1) :=
          mul_nonneg (mul_nonneg zero_le_two P.τ_pos.le) (P.z_pos _).le
        have le1 : 2 * lam (m + 1) * A (m + 1) ≤ 1 := by
          rw [a1]
          have h1 : phi 1 iot g (m + 1) - 2 * τ * z (m + 1) ≤ 1 := by linarith
          have := mul_le_mul_of_nonneg_left h1 θ0.le
          linarith
        have h1 : ps 1 q lam A m * lam (m + 1) = q * lam m * (2 * lam (m + 1) * A (m + 1)) := by
          unfold ps; ring
        have h2 : rq * lam (m + 1) ≤ q * lam m := by
          have a := mul_le_mul_of_nonneg_right ψ l1.le
          have b := mul_le_mul_of_nonneg_left le1 (mul_nonneg q0.le l0.le)
          linarith
        have h3 : rq * lam (m + 1) ≤ rq * (rq * lam m) := by
          rw [show rq * (rq * lam m) = q * lam m by rw [← sq2]; ring]; exact h2
        exact le_of_mul_le_mul_left h3 sq0
      refine ⟨down, ?_⟩
      have hm1 : Γ ≤ γ (m + 1) := hm.trans hr.le
      have l1 := (P.signs (m + 1)).2.2.2.2.2
      have l0 := (P.signs m).2.2.2.2.2
      have sqd : lam (m + 1) ^ 2 ≤ q * lam m ^ 2 := by
        have := pow_le_pow_left₀ l1.le down 2
        rwa [mul_pow, sq2] at this
      have key : yy 1 iot g (m + 1) * phi 1 iot g (m + 1) * γ (m + 1) ≤
          q * (yy 1 iot g m * phi 1 iot g m * γ m) := by
        rw [← lsq, ← lsq]
        have := mul_le_mul_of_nonneg_right sqd S0.le
        linarith
      have ub : q * (yy 1 iot g m * phi 1 iot g m * γ m) ≤ q * iot := by
        have φm : phi 1 iot g m ≤ 1 := by linarith [ym.1, ym.2.2.1]
        have : yy 1 iot g m * phi 1 iot g m * γ m ≤ yy 1 iot g m * γ m := by
          have h0 : 0 ≤ yy 1 iot g m * γ m := mul_nonneg ym.1.le (γ0 m).le
          have := mul_le_of_le_one_right h0 φm
          linarith
        exact mul_le_mul_of_nonneg_left (this.trans yg.le) q0.le
      have φq : q < phi 1 iot g (m + 1) := by
        have h1 : yy 1 iot g (m + 1) * γ (m + 1) ≤ M * (q * iot) := by
          have h3 : 1 < M * phi 1 iot g (m + 1) := by
            have := ym1.2.2.2.1
            rw [div_lt_iff₀ M0] at this; linarith
          have h0 : 0 ≤ yy 1 iot g (m + 1) * γ (m + 1) := mul_nonneg ym1.1.le (γ0 _).le
          have a := mul_le_mul_of_nonneg_left h3.le h0
          have b := mul_le_mul_of_nonneg_left (key.trans ub) M0.le
          linarith
        have h2 : 2 * M * iot ≤ (1 - q) * Γ := by
          have : 2 * M * iot / (1 - q) ≤ Γ := by rw [hΓ]; linarith
          rw [div_le_iff₀ (by linarith)] at this; linarith
        have h3 : yy 1 iot g (m + 1) * Γ ≤ M * (q * iot) :=
          (mul_le_mul_of_nonneg_left hm1 ym1.1.le).trans h1
        have h4 : yy 1 iot g (m + 1) * Γ < (1 - q) * Γ := by
          rcases i0.lt_or_eq with hi | hi
          · have h5 : M * (q * iot) < 2 * M * iot := by
              have h6 : q * iot < 2 * iot := by
                have := mul_lt_mul_of_pos_right q1 hi
                linarith
              have := mul_lt_mul_of_pos_left h6 M0
              linarith
            linarith
          · have z0 : M * (q * iot) = 0 := by rw [← hi]; ring
            have : 0 < (1 - q) * Γ := mul_pos (by linarith) Γ0
            linarith
        have := lt_of_mul_lt_mul_right h4 Γ0.le
        linarith [ym1.2.2.1]
      have yg1 : yy 1 iot g (m + 1) * γ (m + 1) < iot := by
        have h1 : yy 1 iot g (m + 1) * γ (m + 1) * phi 1 iot g (m + 1) ≤ q * iot := by
          linarith [key.trans ub]
        have h0 : 0 < yy 1 iot g (m + 1) * γ (m + 1) := mul_pos ym1.1 (γ0 _)
        have h2 := mul_lt_mul_of_pos_left φq h0
        have h3 : q * (yy 1 iot g (m + 1) * γ (m + 1)) < q * iot := by linarith
        exact lt_of_mul_lt_mul_left h3 q0.le
      linarith [gstep (m + 1)]
    have all : ∀ k, Γ ≤ γ (n + k) ∧ γ (n + k) < γ (n + k + 1) ∧ lam (n + k) ≤ rq ^ k * lam n := by
      intro k
      induction k with
      | zero => exact ⟨hn, rise, by simp⟩
      | succ k ih =>
        obtain ⟨a, b, c⟩ := ih
        obtain ⟨d, f⟩ := small _ a b
        refine ⟨a.trans b.le, f, ?_⟩
        calc lam (n + (k + 1)) ≤ rq * lam (n + k) := d
          _ ≤ rq * (rq ^ k * lam n) := mul_le_mul_of_nonneg_left c sq0.le
          _ = rq ^ (k + 1) * lam n := by ring
    -- lower bound on `λ` from the bound on `A`
    have rsmall : ∀ m, Γ ≤ γ m → rr 1 iot τ g z m ≤ e := by
      intro m hm
      have ym := yb m
      have rb := (P.lemma_b m).2
      have r0 := (P.signs m).1
      have h1 : rr 1 iot τ g z m ^ 2 ≤ e ^ 2 := by
        rw [rb, div_le_iff₀ (mul_pos (mul_pos (pow_pos N0 2) (P.gam_pos m))
          (pow_pos ym.2.2.2.2 3))]
        have a : 4 * τ ^ 2 * S * M ^ 3 ≤ e ^ 2 * γ m := by
          have : 4 * τ ^ 2 * S * M ^ 3 / e ^ 2 ≤ γ m := by
            refine le_trans ?_ hm; rw [hΓ]; linarith
          rw [div_le_iff₀ (pow_pos e0 2)] at this; linarith
        have b : 1 ≤ M ^ 3 * phi 1 iot g m ^ 3 := by
          rw [← mul_pow]; refine one_le_pow₀ ?_
          have := ym.2.2.2.1
          rw [div_lt_iff₀ M0] at this; linarith
        have d : 4 * τ ^ 2 * S * yy 1 iot g m ≤ 4 * τ ^ 2 * S :=
          mul_le_of_le_one_right (by positivity) ym.2.1.le
        have f : 4 * τ ^ 2 * S ≤ e ^ 2 * γ m * phi 1 iot g m ^ 3 := by
          have h0 : 0 ≤ 4 * τ ^ 2 * S := by positivity
          have h2 := mul_le_mul_of_nonneg_left b h0
          have h3 := mul_le_mul_of_nonneg_right a (pow_nonneg ym.2.2.2.2.le 3)
          nlinarith
        have g1 : e ^ 2 * γ m * phi 1 iot g m ^ 3 ≤
            e ^ 2 * ((N:ℝ) ^ 2 * gam 1 iot g m * phi 1 iot g m ^ 3) := by
          have h0 : 0 ≤ e ^ 2 * γ m * phi 1 iot g m ^ 3 :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (γ0 m).le) (pow_nonneg ym.2.2.2.2.le 3)
          have h2 : (1:ℝ) ≤ (N:ℝ) ^ 2 := one_le_pow₀ N1
          have := mul_le_mul_of_nonneg_left h2 h0
          simp only [hγ] at this ⊢
          linarith
        linarith
      nlinarith
    set c := 1 / (4 * M ^ 2) with hc
    have c0 : 0 < c := by rw [hc]; positivity
    have low : ∀ k, c ≤ lam (n + k) * Ab := by
      intro k
      set m := n + k with hmk
      have hm : Γ ≤ γ m := (all k).1
      have ym := yb m
      have r2 : rr 1 iot τ g z m ≤ 1 / 2 := (rsmall m hm).trans e2
      have a1 := (P.lemma_a m).2.2
      have θφ : phi 1 iot g m ≤ th 1 iot N g m := by
        rw [(P.lemma_a m).1]
        linarith [div_nonneg ym.1.le N0.le]
      have er : phi 1 iot g m - 2 * τ * z m = phi 1 iot g m * (1 - rr 1 iot τ g z m) := by
        unfold rr; have := ym.2.2.2.2.ne'; field_simp
      have h1 : phi 1 iot g m ^ 2 / 2 ≤ 2 * lam m * A m := by
        rw [a1, er]
        have h2 : phi 1 iot g m / 2 ≤ phi 1 iot g m * (1 - rr 1 iot τ g z m) := by
          have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - rr 1 iot τ g z m by linarith)
            ym.2.2.2.2.le
          linarith
        have := mul_le_mul θφ h2 (by linarith [ym.2.2.2.2]) (ym.2.2.2.2.le.trans θφ)
        nlinarith
      have l0 := (P.signs m).2.2.2.2.2
      have h3 : 2 * lam m * A m ≤ 2 * lam m * Ab :=
        mul_le_mul_of_nonneg_left (hAb m) (by positivity)
      have h4 : 1 / M ^ 2 ≤ phi 1 iot g m ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) ym.2.2.2.1.le 2
        rwa [div_pow, one_pow] at this
      have e4 : c = 1 / M ^ 2 / 4 := by rw [hc]; ring_nf
      linarith
    have Ab0 : 0 < Ab := by
      by_contra h
      have h1 := low 0
      have h2 := mul_nonpos_of_nonneg_of_nonpos ((P.signs (n + 0)).2.2.2.2.2).le (not_lt.mp h)
      linarith
    have lim : Tendsto (fun k => rq ^ k * lam n * Ab) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one sq0.le sq1).mul_const (lam n)).mul_const Ab
      simpa using this
    have : c ≤ 0 := ge_of_tendsto' lim fun k =>
      (low k).trans (mul_le_mul_of_nonneg_right (all k).2.2 Ab0.le)
    linarith
  have bnd : ∀ n, γ n ≤ max (γ 0) (Γ + iot) := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      by_cases h : Γ ≤ γ n
      · exact (noRise n h).trans ih
      · refine le_trans ?_ (le_max_right _ _)
        have := mul_nonneg (yb n).1.le (γ0 n).le
        linarith [gstep n, not_le.mp h]
  set B := max (γ 0) (Γ + iot) with hB
  refine ⟨sqrt (B / S), sqrt_nonneg _, fun n => le_sqrt_of_sq_le ?_⟩
  rw [le_div_iff₀ S0, lsq n]
  have ym := yb n
  have φ1 : phi 1 iot g n ≤ 1 := by linarith [ym.1, ym.2.2.1]
  have h1 : yy 1 iot g n * phi 1 iot g n ≤ 1 := by
    have := mul_le_of_le_one_left ym.2.2.2.2.le ym.2.1.le
    linarith
  exact (mul_le_of_le_one_left (γ0 n).le h1).trans (bnd n)

/-- `λ` is bounded on every solution with `A` bounded above, for every `α ∈ (0, 1]`. -/
theorem lam_bounded_of_A (P : Path α q S iot τ N g z lam A) (Ab : ℝ) (hAb : ∀ n, A n ≤ Ab) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ n, lam n ≤ Λ := by
  rcases P.α_le.lt_or_eq with h | h
  · exact P.lam_bounded (Or.inl h)
  · subst h
    exact lam_bounded_unit P Ab hAb

/-- Square-summable orders give a convergent payoff series when `λ` is bounded. -/
theorem summable_term {α q Λ : ℝ} {θ lam x : ℕ → ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hθ0 : ∀ n, 0 ≤ θ n) (hθ1 : ∀ n, θ n ≤ 1)
    (hl0 : ∀ n, 0 ≤ lam n) (hlΛ : ∀ n, lam n ≤ Λ)
    (hx : Summable fun n => q ^ n * x n ^ 2) : Summable (term α q θ lam x) := by
  set s := sqrt q with hs
  have s0 : 0 < s := sqrt_pos.mpr hq0
  have s2 : s ^ 2 = q := sq_sqrt hq0.le
  have s1 : s < 1 := by
    have := sqrt_lt_sqrt hq0.le hq1
    rwa [sqrt_one] at this
  have Λ0 : 0 ≤ Λ := (hl0 0).trans (hlΛ 0)
  set X : ℕ → ℝ := fun n => s ^ n * x n with hX
  set W : ℕ → ℝ := fun n => s ^ n * omg α θ lam x n with hW
  have X2 : ∀ n, X n ^ 2 = q ^ n * x n ^ 2 := by
    intro n
    simp only [hX]
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, s2]
  have sX : Summable fun n => X n ^ 2 := by simpa only [X2] using hx
  set C := Λ ^ 2 / (1 - s) with hC
  have d0 : 0 < 1 - s := sub_pos.mpr s1
  have C0 : 0 ≤ C := div_nonneg (sq_nonneg _) d0.le
  have step : ∀ n, W (n + 1) ^ 2 ≤ s * W n ^ 2 + C * X n ^ 2 := by
    intro n
    have e : W (n + 1) = α * (s * (θ n * W n - lam n * X n)) := by
      simp only [hW, hX, omg, pow_succ]; ring
    have h1 : W (n + 1) ^ 2 ≤ (s * (θ n * W n - lam n * X n)) ^ 2 := by
      rw [e, mul_pow α]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hα0 hα1)
    have h2 : (s * (θ n * W n - lam n * X n)) ^ 2 ≤
        s * (θ n * W n) ^ 2 + s ^ 2 * (lam n * X n) ^ 2 / (1 - s) := by
      rw [← sub_nonneg]
      have e2 : s * (θ n * W n) ^ 2 + s ^ 2 * (lam n * X n) ^ 2 / (1 - s) -
          (s * (θ n * W n - lam n * X n)) ^ 2 =
          s * ((1 - s) * (θ n * W n) + s * (lam n * X n)) ^ 2 / (1 - s) := by
        have := d0.ne'
        field_simp
        ring
      rw [e2]
      exact div_nonneg (mul_nonneg s0.le (sq_nonneg _)) d0.le
    have h3 : s * (θ n * W n) ^ 2 ≤ s * W n ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ s0.le
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hθ0 n) (hθ1 n))
    have h4 : s ^ 2 * (lam n * X n) ^ 2 / (1 - s) ≤ C * X n ^ 2 := by
      have e3 : C * X n ^ 2 = (Λ * X n) ^ 2 / (1 - s) := by rw [hC]; ring
      rw [e3]
      refine div_le_div_of_nonneg_right ?_ d0.le
      have a : (lam n * X n) ^ 2 ≤ (Λ * X n) ^ 2 := by
        rw [mul_pow (lam n), mul_pow Λ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl0 n) (hlΛ n) 2) (sq_nonneg _)
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ s0.le s1.le)).trans a
    linarith
  have sW : Summable fun n => W n ^ 2 := by
    refine summable_of_sum_range_le (c := C * (∑' n, X n ^ 2) / (1 - s))
      (fun n => sq_nonneg _) fun K => ?_
    have W0 : W 0 = 0 := by simp [hW, omg]
    have mono : ∑ n ∈ Finset.range K, W n ^ 2 ≤ ∑ n ∈ Finset.range K, W (n + 1) ^ 2 := by
      have a := Finset.sum_range_succ (fun n => W n ^ 2) K
      have b := Finset.sum_range_succ' (fun n => W n ^ 2) K
      rw [W0] at b
      have : (0:ℝ) ^ 2 = 0 := by norm_num
      rw [this, add_zero] at b
      linarith [sq_nonneg (W K)]
    have sum : ∑ n ∈ Finset.range K, W (n + 1) ^ 2 ≤
        s * ∑ n ∈ Finset.range K, W n ^ 2 + C * ∑ n ∈ Finset.range K, X n ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n _ => step n
    have tail : C * ∑ n ∈ Finset.range K, X n ^ 2 ≤ C * ∑' n, X n ^ 2 :=
      mul_le_mul_of_nonneg_left (sX.sum_le_tsum _ fun n _ => sq_nonneg _) C0
    have := mul_le_mul_of_nonneg_left mono s0.le
    rw [le_div_iff₀ d0]
    linarith
  refine Summable.of_norm_bounded (g := fun n => (1 / 2 + Λ) * X n ^ 2 + 1 / 2 * W n ^ 2)
    ((sX.mul_left _).add (sW.mul_left _)) fun n => ?_
  have e : term α q θ lam x n = X n * (θ n * W n - lam n * X n) := by
    unfold term disp
    simp only [hX, hW]
    rw [show q ^ n = s ^ n * s ^ n by rw [← mul_pow, ← sq, s2]]
    ring
  rw [Real.norm_eq_abs, e]
  have a1 : |θ n * W n| ≤ |W n| := by
    rw [abs_mul, abs_of_nonneg (hθ0 n)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hθ1 n)
  have a2 : |lam n * X n| ≤ Λ * |X n| := by
    rw [abs_mul, abs_of_nonneg (hl0 n)]
    exact mul_le_mul_of_nonneg_right (hlΛ n) (abs_nonneg _)
  have a3 : |X n * (θ n * W n - lam n * X n)| ≤ |X n| * (|W n| + Λ * |X n|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add a1 a2)) (abs_nonneg _)
  have a4 := two_mul_le_add_sq |X n| |W n|
  rw [sq_abs, sq_abs] at a4
  have a5 : |X n| * |X n| = X n ^ 2 := by rw [← sq, sq_abs]
  have e4 : |X n| * (|W n| + Λ * |X n|) = |X n| * |W n| + Λ * (|X n| * |X n|) := by ring
  rw [e4, a5] at a3
  linarith

/-- Every square-summable order sequence has a convergent payoff series on a solution with
`α < 1` or `ι = 0`. -/
theorem summable_of_l2 (P : Path α q S iot τ N g z lam A) (h : α < 1 ∨ iot = 0)
    (x : ℕ → ℝ) (hx : Summable fun n => q ^ n * x n ^ 2) :
    Summable (term α q (th α iot N g) lam x) := by
  obtain ⟨Λ, _, hΛ⟩ := P.lam_bounded h
  exact summable_term P.α_pos.le P.α_le P.q_pos P.q_lt (fun n => (P.th_pos n).le)
    P.th_le_one (fun n => (P.signs n).2.2.2.2.2.le) hΛ hx

/-- **`mru:thm:N2`**: with `N ≥ 2` insiders no round trip with a convergent payoff series pays
on any solution of the transition system. -/
theorem no_round_trip_N2 (P : Path α q S iot τ N g z lam A) (hN : 2 ≤ N) (x : ℕ → ℝ)
    (hs : Summable (term α q (th α iot N g) lam x)) :
    Qform α q (th α iot N g) lam x ≤ 0 ∧ (x ≠ 0 → Qform α q (th α iot N g) lam x < 0) :=
  P.no_round_trip_of_KK (P.KK_le_one hN) x hs

/-- `mru:thm:N2` for every `x` with `Σ q^n x_n² < ∞` when `α < 1` or `ι = 0`; no bound on `A`
is needed here. -/
theorem no_round_trip_N2_l2_decay (P : Path α q S iot τ N g z lam A) (hN : 2 ≤ N)
    (h : α < 1 ∨ iot = 0) (x : ℕ → ℝ) (hx : Summable fun n => q ^ n * x n ^ 2) :
    Summable (term α q (th α iot N g) lam x) ∧
      Qform α q (th α iot N g) lam x ≤ 0 ∧ (x ≠ 0 → Qform α q (th α iot N g) lam x < 0) :=
  have s := P.summable_of_l2 h x hx
  ⟨s, P.no_round_trip_N2 hN x s⟩

/-- **`mru:thm:N2`**: for every `a ≥ 0` and `ι ≥ 0`, on every solution with `A` bounded above
(the meaning of a solution in the text) the payoff series of every `x` with
`Σ q^n x_n² < ∞` converges, and `𝒬(x) < 0` unless `x = 0`. -/
theorem no_round_trip_N2_l2 (P : Path α q S iot τ N g z lam A) (hN : 2 ≤ N) (Ab : ℝ)
    (hAb : ∀ n, A n ≤ Ab) (x : ℕ → ℝ) (hx : Summable fun n => q ^ n * x n ^ 2) :
    Summable (term α q (th α iot N g) lam x) ∧
      Qform α q (th α iot N g) lam x ≤ 0 ∧ (x ≠ 0 → Qform α q (th α iot N g) lam x < 0) := by
  obtain ⟨Λ, _, hΛ⟩ := P.lam_bounded_of_A Ab hAb
  have s : Summable (term α q (th α iot N g) lam x) :=
    summable_term P.α_pos.le P.α_le P.q_pos P.q_lt (fun n => (P.th_pos n).le)
      P.th_le_one (fun n => (P.signs n).2.2.2.2.2.le) hΛ hx
  exact ⟨s, P.no_round_trip_N2 hN x s⟩

/-- The pivot sequence of `igr:thm:chain` is positive on every solution with `N ≥ 2`. -/
theorem hseq_pos_N2 (P : Path α q S iot τ N g z lam A) (hN : 2 ≤ N) (n : ℕ) :
    0 < hseq (diag q lam) (offd α q (th α iot N g) lam) n := by
  refine (no_round_trip_iff P.α_pos P.q_pos P.q_lt P.th_pos
    (fun n => (P.signs n).2.2.2.2.2)).mp (fun x ⟨M, hM⟩ => ?_) n
  have s : Summable (term α q (th α iot N g) lam x) := by
    refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun t ht => ?_
    have : M < t := by rw [Finset.mem_range] at ht; omega
    simp [term, hM t this]
  exact (P.no_round_trip_N2 hN x s).1

end Path

/-- `Path` assumes `z_n > 0`, which the text does not state. It follows from the printed
equations together with `A_n ≥ 0` and `υ_t > 0`. -/
theorem z_pos_of_printed (α q S iot τ : ℝ) (N : ℕ) (g z lam A : ℕ → ℝ)
    (hα : 0 < α) (hq : 0 < q) (hS : 0 < S) (hi : 0 ≤ iot) (hN : 1 ≤ N) (hg0 : 0 < g 0)
    (hA : ∀ n, 0 ≤ A n)
    (price : ∀ n, lam n = N * z n * (α ^ 2 * g n + iot) /
      ((N * z n) ^ 2 * (α ^ 2 * g n + iot) + S))
    (gap : ∀ n, g (n + 1) = (α ^ 2 * g n + iot) * S /
      ((N * z n) ^ 2 * (α ^ 2 * g n + iot) + S))
    (foc : ∀ n, 2 * (lam n + τ - q * α ^ 2 * lam n ^ 2 * A (n + 1)) * z n =
      (1 - lam n * (N * z n) * ((N - 1) / N)) * (1 - 2 * (q * α ^ 2) * lam n * A (n + 1)))
    (ups : ∀ n, 0 < lam n + τ - q * α ^ 2 * lam n ^ 2 * A (n + 1)) :
    ∀ n, 0 < z n := by
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0:ℝ) < N := by linarith
  have g_pos : ∀ n, 0 < g n := by
    intro n
    induction n with
    | zero => exact hg0
    | succ n ih =>
      have hγ : 0 < α ^ 2 * g n + iot := add_pos_of_pos_of_nonneg (by positivity) hi
      rw [gap n]; exact div_pos (mul_pos hγ hS) (by positivity)
  intro n
  by_contra hz
  have hz' : z n ≤ 0 := not_lt.mp hz
  have hγ : 0 < α ^ 2 * g n + iot := add_pos_of_pos_of_nonneg (by have := g_pos n; positivity) hi
  have hD : 0 < (N * z n) ^ 2 * (α ^ 2 * g n + iot) + S := by positivity
  have hl : lam n ≤ 0 := by
    rw [price n]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos N0.le hz') hγ.le
  have hy : lam n * (N * z n) < 1 := by
    rw [price n, div_mul_eq_mul_div, div_lt_one hD]; nlinarith
  have hy0 : 0 ≤ lam n * (N * z n) :=
    mul_nonneg_of_nonpos_of_nonpos hl (mul_nonpos_of_nonneg_of_nonpos N0.le hz')
  have hθ : 0 < 1 - lam n * (N * z n) * ((N - 1) / N) := by
    have h1 : (N - 1 : ℝ) / N ≤ 1 := by rw [div_le_one N0]; linarith
    have h0 : 0 ≤ (N - 1 : ℝ) / N := div_nonneg (by linarith) N0.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hy0]
  have h2 : 0 < 1 - 2 * (q * α ^ 2) * lam n * A (n + 1) := by
    have : 2 * (q * α ^ 2) * lam n * A (n + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hl) (hA _)
    linarith
  have := mul_pos hθ h2
  rw [← foc n] at this
  have : (lam n + τ - q * α ^ 2 * lam n ^ 2 * A (n + 1)) * z n ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ups n).le hz'
  linarith

end FamaV400.JacobiLot
