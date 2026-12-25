import Mathlib

/-!
# Law II with jumps: the floor inequality on a finite history space

`LawIIJumpCore.eventually_gt_of_approx_floor` takes `s² + Φ(V) ≤ V (2a + κV + e)` as its
hypothesis. Here it is derived from state-by-state primitives on a finite probability space:

* histories (and dates) `ω` with weights `p`;
* for each history a finite conditional law `q ω` with estimation error `δ ω` and score `b ω`;
* `V`, the mean posterior variance, and the mean Fisher information are *defined* from them;
* Cauchy-Schwarz (twice) gives `s² ≤ V · E I`; a tangent-line Jensen step gives the jump term.

Still assumed (they need densities and stochastic calculus): the score pairing
`E[δ b | ω] = s`, the entropy-power bound on the jump term `Γ` for each history, the flow bound
on `J`, and the integrated entropy balance.
-/

namespace JumpFloorFinite

open Finset Real

/-- Jump premium `Φ(v) = d λ v log (1 + d N / v)`. -/
noncomputable def Phi (d lam N v : ℝ) : ℝ := d * lam * v * log (1 + d * N / v)

/-- Tangent-line inequality for the convex function `u ↦ log (1 + c/u)`. -/
lemma log_tangent {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v) :
    log (1 + c / v) - c / (v * (v + c)) * (u - v) ≤ log (1 + c / u) := by
  have h1 : 0 < 1 + c / v := by positivity
  have h2 : 0 < 1 + c / u := by positivity
  have h3 := log_le_sub_one_of_pos (div_pos h1 h2)
  rw [log_div h1.ne' h2.ne'] at h3
  have huc : 0 < u + c := by linarith
  have hvc : 0 < v + c := by linarith
  have e : (1 + c / v) / (1 + c / u) - 1 = c * (u - v) / (v * (u + c)) := by
    field_simp
    ring
  have h4 : c * (u - v) / (v * (u + c)) ≤ c / (v * (v + c)) * (u - v) := by
    have e2 : c / (v * (v + c)) * (u - v) - c * (u - v) / (v * (u + c))
        = c * (u - v) ^ 2 / (v * (v + c) * (u + c)) := by
      field_simp
      ring
    have : 0 ≤ c * (u - v) ^ 2 / (v * (v + c) * (u + c)) := by positivity
    linarith
  linarith

variable {Ω β : Type*} [Fintype Ω] [Fintype β]

/-- Jensen over histories for the jump term. -/
lemma jensen_log {p U : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hU : ∀ ω, 0 < U ω) {c : ℝ} (hc : 0 ≤ c) (hV : 0 < ∑ ω, p ω * U ω) :
    log (1 + c / ∑ ω, p ω * U ω) ≤ ∑ ω, p ω * log (1 + c / U ω) := by
  set V := ∑ ω, p ω * U ω with hVd
  set m := c / (V * (V + c)) with hm
  have h := sum_le_sum fun ω (_ : ω ∈ univ) =>
    mul_le_mul_of_nonneg_left (log_tangent hc (hU ω) hV) (hp ω)
  refine le_trans (le_of_eq ?_) h
  have e : ∀ ω, p ω * (log (1 + c / V) - m * (U ω - V))
      = p ω * (log (1 + c / V) + m * V) - m * (p ω * U ω) := fun ω => by ring
  simp_rw [← hm, e]
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hp1, ← hVd]
  ring

/-- Posterior variance of history `ω`. -/
def U (q δ : Ω → β → ℝ) (ω : Ω) : ℝ := ∑ x, q ω x * δ ω x ^ 2
/-- Fisher information (scaled by the diffusion matrix) of history `ω`. -/
def Info (q b : Ω → β → ℝ) (ω : Ω) : ℝ := ∑ x, q ω x * b ω x ^ 2
/-- Mean posterior variance. -/
def V (p : Ω → ℝ) (q δ : Ω → β → ℝ) : ℝ := ∑ ω, p ω * U q δ ω

/-- Score pairing and Cauchy-Schwarz, first within a history, then across histories:
`s² ≤ V · E I`. -/
theorem pairing_bound {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {q δ b : Ω → β → ℝ} (hq : ∀ ω x, 0 ≤ q ω x) {s : ℝ}
    (hpair : ∀ ω, ∑ x, q ω x * (δ ω x * b ω x) = s) :
    s ^ 2 ≤ V p q δ * ∑ ω, p ω * Info q b ω := by
  have hU0 : ∀ ω, 0 ≤ U q δ ω := fun ω =>
    sum_nonneg fun x _ => mul_nonneg (hq ω x) (sq_nonneg _)
  have hI0 : ∀ ω, 0 ≤ Info q b ω := fun ω =>
    sum_nonneg fun x _ => mul_nonneg (hq ω x) (sq_nonneg _)
  have h1 : ∀ ω, s ^ 2 ≤ U q δ ω * Info q b ω := by
    intro ω
    rw [← hpair ω]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun x _ => mul_nonneg (hq ω x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hq ω x) (sq_nonneg _)) (fun x _ => ?_)
    exact le_of_eq (by ring)
  have h2 : (∑ ω, p ω * s) ^ 2 ≤ (∑ ω, p ω * U q δ ω) * ∑ ω, p ω * Info q b ω := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun ω _ => mul_nonneg (hp ω) (hU0 ω)) (fun ω _ => mul_nonneg (hp ω) (hI0 ω))
      (fun ω _ => ?_)
    have := mul_le_mul_of_nonneg_left (h1 ω) (sq_nonneg (p ω))
    nlinarith
  rw [← sum_mul, hp1, one_mul] at h2
  exact h2

/-- **Jump-strengthened floor inequality**, finite history space.
`Δ` stands for `(h_H - h_0)/H`, `J` for the flow power in noise units. -/
theorem floor_inequality {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {q δ b : Ω → β → ℝ} (hq : ∀ ω x, 0 ≤ q ω x) {s : ℝ}
    (hpair : ∀ ω, ∑ x, q ω x * (δ ω x * b ω x) = s)
    (hU : ∀ ω, 0 < U q δ ω) (Γ J : Ω → ℝ) {d lam N a ρ Qbar σz2 Δ : ℝ}
    (hd : 0 ≤ d) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    (hepi : ∀ ω, d * lam / 2 * log (1 + d * N / U q δ ω) ≤ Γ ω)
    (hflow : ∑ ω, p ω * J ω ≤ Qbar / σz2 * V p q δ)
    (hbal : 2 * Δ = ∑ ω, p ω * (-2 * a + Info q b ω + 2 * Γ ω - ρ * U q δ ω - J ω)) :
    s ^ 2 + Phi d lam N (V p q δ)
      ≤ V p q δ * (2 * a + (ρ + Qbar / σz2) * V p q δ + 2 * Δ) := by
  have hV : 0 < V p q δ := by
    have hne : ∃ ω, 0 < p ω := by
      by_contra hc
      push Not at hc
      have : ∑ ω, p ω = 0 := sum_eq_zero fun ω _ => le_antisymm (hc ω) (hp ω)
      rw [hp1] at this
      exact one_ne_zero this
    obtain ⟨ω, hω⟩ := hne
    exact sum_pos' (fun i _ => mul_nonneg (hp i) (hU i).le)
      ⟨ω, mem_univ _, mul_pos hω (hU ω)⟩
  have hpb := pairing_bound hp hp1 hq hpair
  have hbal' : ∑ ω, p ω * Info q b ω
      = 2 * Δ + 2 * a - 2 * (∑ ω, p ω * Γ ω) + ρ * V p q δ + ∑ ω, p ω * J ω := by
    have e : ∀ ω, p ω * (-2 * a + Info q b ω + 2 * Γ ω - ρ * U q δ ω - J ω)
        = -2 * a * p ω + p ω * Info q b ω + 2 * (p ω * Γ ω) - ρ * (p ω * U q δ ω)
          - p ω * J ω := fun ω => by ring
    simp_rw [e] at hbal
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, hp1] at hbal
    unfold V
    linarith
  have hjump : d * lam * log (1 + d * N / V p q δ) ≤ 2 * ∑ ω, p ω * Γ ω := by
    have h1 := jensen_log hp hp1 hU (mul_nonneg hd hN) (show 0 < ∑ ω, p ω * U q δ ω from hV)
    have h2 : d * lam / 2 * ∑ ω, p ω * log (1 + d * N / U q δ ω) ≤ ∑ ω, p ω * Γ ω := by
      rw [mul_sum]
      refine sum_le_sum fun ω _ => ?_
      have := mul_le_mul_of_nonneg_left (hepi ω) (hp ω)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ d * lam / 2 by
      have := mul_nonneg hd hl; linarith)
    unfold V
    linarith
  have hI : ∑ ω, p ω * Info q b ω ≤ 2 * Δ + 2 * a - d * lam * log (1 + d * N / V p q δ)
      + (ρ + Qbar / σz2) * V p q δ := by
    rw [hbal']
    linarith
  have := hpb.trans (mul_le_mul_of_nonneg_left hI hV.le)
  unfold Phi
  linarith

/-- The inequality forces `V` above every level at which it fails. -/
theorem floor_of_violation {d lam N a κ s e v w : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ lam)
    (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hv : 0 < v) (hw : 0 < w)
    (hineq : s ^ 2 + Phi d lam N v ≤ v * (2 * a + κ * v + e))
    (hviol : w * (2 * a + κ * w + e) < s ^ 2 + Phi d lam N w) : w < v := by
  by_contra hc
  rw [not_lt] at hc
  have hlog : log (1 + d * N / w) ≤ log (1 + d * N / v) := by
    have h0 : 0 ≤ d * N := mul_nonneg hd hN
    have h1 : d * N / w ≤ d * N / v := div_le_div_of_nonneg_left h0 hv hc
    exact log_le_log (by have := div_nonneg h0 hw.le; linarith) (by linarith)
  have hs : s ^ 2 / w ≤ s ^ 2 / v := div_le_div_of_nonneg_left (sq_nonneg s) hv hc
  have A : 2 * a + κ * w + e < s ^ 2 / w + d * lam * log (1 + d * N / w) := by
    have h : (2 * a + κ * w + e) * w
        < (s ^ 2 / w + d * lam * log (1 + d * N / w)) * w := by
      have e1 : (s ^ 2 / w + d * lam * log (1 + d * N / w)) * w = s ^ 2 + Phi d lam N w := by
        unfold Phi; field_simp
      rw [e1, mul_comm]; exact hviol
    exact lt_of_mul_lt_mul_right h hw.le
  have B : s ^ 2 / v + d * lam * log (1 + d * N / v) ≤ 2 * a + κ * v + e := by
    have h : (s ^ 2 / v + d * lam * log (1 + d * N / v)) * v ≤ (2 * a + κ * v + e) * v := by
      have e1 : (s ^ 2 / v + d * lam * log (1 + d * N / v)) * v = s ^ 2 + Phi d lam N v := by
        unfold Phi; field_simp
      rw [e1, mul_comm (2 * a + κ * v + e)]; exact hineq
    exact le_of_mul_le_mul_right h hv
  have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hd hl)
  have h2 := mul_le_mul_of_nonneg_left hc hκ
  linarith

/-- Non-vacuity: the primitives of `floor_inequality` hold simultaneously with a non-zero jump
term (one history, two states). -/
theorem nonvacuous :
    ∃ (p : Unit → ℝ) (q δ b : Unit → Bool → ℝ) (Γ J : Unit → ℝ),
      (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ (∀ ω x, 0 ≤ q ω x) ∧
      (∀ ω, ∑ x, q ω x * (δ ω x * b ω x) = 1) ∧ (∀ ω, 0 < U q δ ω) ∧
      (∀ ω, (1 : ℝ) * 1 / 2 * log (1 + 1 * 1 / U q δ ω) ≤ Γ ω) ∧
      ∑ ω, p ω * J ω ≤ (0 : ℝ) / 1 * V p q δ ∧
      2 * (0 : ℝ) = ∑ ω, p ω *
        (-2 * (log 2 / 2) + Info q b ω + 2 * Γ ω - 1 * U q δ ω - J ω) := by
  refine ⟨fun _ => 1, fun _ _ => 1 / 2, fun _ x => if x then 1 else -1,
    fun _ x => if x then 1 else -1, fun _ => log 2 / 2, fun _ => 0, ?_⟩
  have hU : U (fun _ : Unit => fun _ : Bool => (1 / 2 : ℝ))
      (fun _ x => if x then 1 else -1) () = 1 := by norm_num [U]
  refine ⟨fun _ => by norm_num, by simp, fun _ _ => by norm_num, fun _ => by norm_num,
    fun _ => by rw [hU]; norm_num, fun _ => ?_, by simp, ?_⟩
  · rw [hU]; norm_num; exact le_of_eq (by ring)
  · norm_num [U, Info]

end JumpFloorFinite

#print axioms JumpFloorFinite.pairing_bound
#print axioms JumpFloorFinite.floor_inequality
#print axioms JumpFloorFinite.floor_of_violation
#print axioms JumpFloorFinite.nonvacuous
