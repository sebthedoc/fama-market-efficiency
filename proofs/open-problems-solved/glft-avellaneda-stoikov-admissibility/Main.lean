import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unbounded-Inventory Avellaneda–Stoikov (2008) Exact HJB Quotes Are Not Bounded From Below

Formalization of the solution to the open problem stated in
Guéant, Lehalle & Fernandez-Tapia, *"Dealing with the Inventory Risk: A Solution to the
Market Making Problem"*, arXiv:1105.3115v5, pp. 3 and 23:

> "However, in the absence of inventory limits, no proof of optimality is available for
> the quotes claimed to be optimal in [3] and their admissibility appears to be an open
> problem."

Here, in Section 2 (p. 5), the admissible class `𝒜` consists of predictable processes
that are **bounded from below**.

This file proves, for **all** parameters `μ ∈ ℝ`, `σ > 0`, `A > 0`, `k > 0`, `γ > 0`, `T > 0`:
1. **Hamiltonian maximization (`hamiltonian_le_optimal`, `hamiltonian_eq_optimal`):**
   Under the GLFT change of variables `u(t,x,q,s) = -exp(-γ(x+qs)) v_q(t)^(-γ/k)`,
   the exact Avellaneda–Stoikov / GLFT HJB Hamiltonian is uniquely maximized by the
   candidate quote distances `delta_b` and `delta_a`.
2. **Existence and uniqueness (`exists_unique_bounded_isASODESolution`):**
   The infinite tridiagonal linear ODE system on `ℤ × [0, T]` has a **unique** bounded
   strictly positive `C¹` solution `v : ℤ → ℝ → ℝ` (constructed via Picard iteration
   on the Duhamel integral equation).
3. **Non-admissibility (`not_quotesBoundedBelow_of_isASODESolution`):**
   For **every** strictly positive solution `v` of the infinite tridiagonal ODE system
   (not just the bounded one), the candidate quote pair `(delta_b, delta_a)` is **not**
   bounded from below on `[t₀, T] × ℤ` for any `t₀ ∈ [0, T)`.
4. **Open-interval violation (`exists_open_interval_below`):**
   Moreover, for every `M : ℝ`, there exist `q : ℤ` and a non-empty open interval
   `(t₁, t₂) ⊆ (0, T)` on which `delta_b v k γ t q < M ∨ delta_a v k γ t q < M`.
-/

noncomputable section

open Set Real MeasureTheory intervalIntegral Filter Topology

namespace GLFTAdmissibility

/-- Inventory risk coefficient `α = (k/2) γ σ²` in the GLFT linear ODE system. -/
def alpha (k γ σ : ℝ) : ℝ := (k / 2) * γ * σ ^ 2

/-- Effective order-arrival coupling coefficient `η = A (1 + γ/k)^(-(1 + k/γ))`. -/
def eta (A k γ : ℝ) : ℝ := A * (1 + γ / k) ^ (-(1 + k / γ))

/-- Diagonal potential `β_q = α q² - k μ q` at integer inventory `q ∈ ℤ`. -/
def beta (μ σ k γ : ℝ) (q : ℤ) : ℝ :=
  alpha k γ σ * (q : ℝ) ^ 2 - k * μ * (q : ℝ)

/-- Positivity of the inventory risk coefficient `α`. -/
lemma alpha_pos {k γ σ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (hσ : 0 < σ) :
    0 < alpha k γ σ := by
  unfold alpha
  positivity

/-- Positivity of the effective order-arrival coefficient `η`. -/
lemma eta_pos {A k γ : ℝ} (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) :
    0 < eta A k γ := by
  unfold eta
  have hbase : 0 < 1 + γ / k := by positivity
  exact mul_pos hA (rpow_pos_of_pos hbase _)

/-- Predicate saying `v : ℤ → ℝ → ℝ` is a strictly positive solution of the
unconstrained (inventory `q ∈ ℤ`) backward tridiagonal linear ODE system on `[0, T]`:
`v'_q(t) = (α q² - k μ q) v_q(t) - η (v_{q-1}(t) + v_{q+1}(t))`, `v_q(T) = 1`. -/
structure IsASODESolution (μ σ A k γ T : ℝ) (v : ℤ → ℝ → ℝ) : Prop where
  pos : ∀ q : ℤ, ∀ t ∈ Icc 0 T, 0 < v q t
  terminal : ∀ q : ℤ, v q T = 1
  deriv : ∀ q : ℤ, ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (v q)
      (beta μ σ k γ q * v q t - eta A k γ * (v (q - 1) t + v (q + 1) t))
      (Icc 0 T) t

/-- Continuity of each component `t ↦ v q t` on `[0, T]`. -/
lemma IsASODESolution.continuousOn {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v) (q : ℤ) :
    ContinuousOn (v q) (Icc 0 T) :=
  fun t ht => (hv.deriv q t ht).continuousWithinAt

/-- Candidate exact HJB optimal bid quote distance `δ^{b*}(t, q)` from Avellaneda–Stoikov
eqs. (3.4)–(3.7) in the GLFT variables (Theorem 1 extended to all `q ∈ ℤ`). -/
def delta_b (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) : ℝ :=
  (1 / k) * Real.log (v q t / v (q + 1) t) + (1 / γ) * Real.log (1 + γ / k)

/-- Candidate exact HJB optimal ask quote distance `δ^{a*}(t, q)` from Avellaneda–Stoikov
eqs. (3.4)–(3.7) in the GLFT variables (Theorem 1 extended to all `q ∈ ℤ`). -/
def delta_a (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) : ℝ :=
  (1 / k) * Real.log (v q t / v (q - 1) t) + (1 / γ) * Real.log (1 + γ / k)

/-- Uniform lower-boundedness of the candidate quote pair `(δ^{b*}, δ^{a*})` on `[t₀, T] × ℤ`,
matching GLFT's admissible class `𝒜` (predictable processes bounded from below). -/
def QuotesBoundedBelow (v : ℤ → ℝ → ℝ) (k γ t₀ T : ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ∈ Icc t₀ T, ∀ q : ℤ,
    M ≤ delta_b v k γ t q ∧ M ≤ delta_a v k γ t q

/-- Single-side Hamiltonian term in the exact Avellaneda–Stoikov / GLFT HJB equation:
`H(δ) = A exp(-k δ) (φ_q - exp(-γ δ) φ_{q±1})`. -/
def hamiltonian (A k γ φq φq' δ : ℝ) : ℝ :=
  A * Real.exp (-k * δ) * (φq - Real.exp (-γ * δ) * φq')

/-! ### Part 1: Exact pointwise maximization of the HJB Hamiltonian -/

/-- Exact value of the HJB Hamiltonian at the optimal quote offset. -/
lemma hamiltonian_eq_optimal {A k γ vq vq' : ℝ}
    (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (hvq : 0 < vq) (hvq' : 0 < vq') :
    let δstar := (1 / k) * Real.log (vq / vq') + (1 / γ) * Real.log (1 + γ / k)
    hamiltonian A k γ (vq ^ (-γ / k)) (vq' ^ (-γ / k)) δstar =
      (γ / k) * eta A k γ * vq ^ (-γ / k - 1) * vq' := by
  intro δstar
  have h1 : 0 < 1 + γ / k := by positivity
  have hratio : 0 < vq / vq' := div_pos hvq hvq'
  have h_exp_gamma : Real.exp (-γ * δstar) =
      (vq / vq') ^ (-γ / k) * (1 + γ / k)⁻¹ := by
    have hmul : -γ * δstar = (-γ / k) * Real.log (vq / vq') + (-Real.log (1 + γ / k)) := by
      simp only [δstar]; field_simp; ring
    rw [hmul, Real.exp_add, Real.exp_neg, Real.exp_log h1]
    rw [mul_comm (-γ / k), ← Real.rpow_def_of_pos hratio]
  have h_exp_k : Real.exp (-k * δstar) =
      (vq / vq')⁻¹ * (1 + γ / k) ^ (-k / γ) := by
    have hmul : -k * δstar = (-Real.log (vq / vq')) + (-k / γ) * Real.log (1 + γ / k) := by
      simp only [δstar]; field_simp; ring
    rw [hmul, Real.exp_add, Real.exp_neg, Real.exp_log hratio]
    rw [mul_comm (-k / γ), ← Real.rpow_def_of_pos h1]
  have h_term2 : Real.exp (-γ * δstar) * vq' ^ (-γ / k) =
      (1 + γ / k)⁻¹ * vq ^ (-γ / k) := by
    rw [h_exp_gamma, Real.div_rpow hvq.le hvq'.le]
    have hcancel : vq' ^ (-γ / k) ≠ 0 := (rpow_pos_of_pos hvq' _).ne'
    field_simp
  unfold hamiltonian eta
  rw [h_exp_k, h_term2]
  have hdiff : vq ^ (-γ / k) - (1 + γ / k)⁻¹ * vq ^ (-γ / k) =
      (γ / k) * (1 + γ / k)⁻¹ * vq ^ (-γ / k) := by
    have : 1 - (1 + γ / k)⁻¹ = (γ / k) * (1 + γ / k)⁻¹ := by field_simp; ring
    calc vq ^ (-γ / k) - (1 + γ / k)⁻¹ * vq ^ (-γ / k)
        = (1 - (1 + γ / k)⁻¹) * vq ^ (-γ / k) := by ring
      _ = (γ / k) * (1 + γ / k)⁻¹ * vq ^ (-γ / k) := by rw [this]
  rw [hdiff]
  have hpow_eta : (1 + γ / k) ^ (-k / γ) * (1 + γ / k)⁻¹ = (1 + γ / k) ^ (-(1 + k / γ)) := by
    rw [← Real.rpow_neg_one (1 + γ / k), ← Real.rpow_add h1]
    congr 1; ring
  have hpow_v : vq⁻¹ * vq ^ (-γ / k) = vq ^ (-γ / k - 1) := by
    rw [← Real.rpow_neg_one vq, ← Real.rpow_add hvq]
    congr 1; ring
  calc A * ((vq / vq')⁻¹ * (1 + γ / k) ^ (-k / γ)) *
        ((γ / k) * (1 + γ / k)⁻¹ * vq ^ (-γ / k))
      = (γ / k) * (A * ((1 + γ / k) ^ (-k / γ) * (1 + γ / k)⁻¹)) *
        (vq⁻¹ * vq ^ (-γ / k)) * vq' := by rw [inv_div]; field_simp
    _ = (γ / k) * (A * (1 + γ / k) ^ (-(1 + k / γ))) * vq ^ (-γ / k - 1) * vq' := by
        rw [hpow_eta, hpow_v]

/-- The HJB Hamiltonian is bounded above by its value at the optimal quote offset,
for every `δ : ℝ` (proved via weighted AM–GM). -/
theorem hamiltonian_le_optimal {A k γ vq vq' δ : ℝ}
    (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (hvq : 0 < vq) (hvq' : 0 < vq') :
    hamiltonian A k γ (vq ^ (-γ / k)) (vq' ^ (-γ / k)) δ ≤
      (γ / k) * eta A k γ * vq ^ (-γ / k - 1) * vq' := by
  set δstar := (1 / k) * Real.log (vq / vq') + (1 / γ) * Real.log (1 + γ / k)
  rw [← hamiltonian_eq_optimal hA hk hγ hvq hvq']
  set z := Real.exp (-γ * (δ - δstar))
  have hz : 0 < z := Real.exp_pos _
  have h1 : 0 < 1 + γ / k := by positivity
  have hratio : 0 < vq / vq' := div_pos hvq hvq'
  have h_exp_k : Real.exp (-k * δ) = Real.exp (-k * δstar) * z ^ (k / γ) := by
    have : z ^ (k / γ) = Real.exp (-k * (δ - δstar)) := by
      rw [Real.rpow_def_of_pos hz, Real.log_exp]
      congr 1; field_simp
    rw [this, ← Real.exp_add]
    congr 1; ring
  have h_exp_gamma : Real.exp (-γ * δ) = Real.exp (-γ * δstar) * z := by
    rw [← Real.exp_add]
    congr 1; ring
  have h_term2_star : Real.exp (-γ * δstar) * vq' ^ (-γ / k) =
      (1 + γ / k)⁻¹ * vq ^ (-γ / k) := by
    have hmul : -γ * δstar = (-γ / k) * Real.log (vq / vq') + (-Real.log (1 + γ / k)) := by
      simp only [δstar]; field_simp; ring
    rw [hmul, Real.exp_add, Real.exp_neg, Real.exp_log h1,
      mul_comm (-γ / k), ← Real.rpow_def_of_pos hratio, Real.div_rpow hvq.le hvq'.le]
    have hcancel : vq' ^ (-γ / k) ≠ 0 := (rpow_pos_of_pos hvq' _).ne'
    field_simp
  -- Weighted AM–GM: (k/(k+γ)) z^(1 + k/γ) + (γ/(k+γ)) * 1 ≥ z^(k/γ)
  have hw1 : 0 ≤ k / (k + γ) := by positivity
  have hw2 : 0 ≤ γ / (k + γ) := by positivity
  have hw_sum : k / (k + γ) + γ / (k + γ) = 1 := by field_simp
  have hamgm : z ^ (k / γ) ≤ k / (k + γ) * z ^ (1 + k / γ) + γ / (k + γ) := by
    have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (rpow_nonneg hz.le (1 + k / γ)) (by norm_num : (0 : ℝ) ≤ 1) hw_sum
    have hlhs : (z ^ (1 + k / γ)) ^ (k / (k + γ)) * (1 : ℝ) ^ (γ / (k + γ)) = z ^ (k / γ) := by
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul hz.le]
      congr 1; field_simp; ring
    simpa only [hlhs, mul_one] using h
  have hfactor : z ^ (k / γ) * (1 - (1 + γ / k)⁻¹ * z) ≤ 1 - (1 + γ / k)⁻¹ := by
    have hzmul : z ^ (k / γ) * z = z ^ (1 + k / γ) := by
      rw [← Real.rpow_add_one hz.ne']; congr 1; ring
    have heq1 : (1 + γ / k)⁻¹ = k / (k + γ) := by field_simp
    have heq2 : 1 - k / (k + γ) = γ / (k + γ) := by field_simp; ring
    rw [heq1, heq2]
    calc z ^ (k / γ) * (1 - k / (k + γ) * z)
        = z ^ (k / γ) - k / (k + γ) * (z ^ (k / γ) * z) := by ring
      _ = z ^ (k / γ) - k / (k + γ) * z ^ (1 + k / γ) := by rw [hzmul]
      _ ≤ γ / (k + γ) := by linarith
  have hpos_pref : 0 ≤ A * Real.exp (-k * δstar) * vq ^ (-γ / k) := by positivity
  unfold hamiltonian
  calc A * Real.exp (-k * δ) * (vq ^ (-γ / k) - Real.exp (-γ * δ) * vq' ^ (-γ / k))
      = A * Real.exp (-k * δstar) * vq ^ (-γ / k) *
          (z ^ (k / γ) * (1 - (1 + γ / k)⁻¹ * z)) := by
        rw [h_exp_k, h_exp_gamma, mul_assoc (Real.exp (-γ * δstar)), mul_comm z,
          ← mul_assoc (Real.exp (-γ * δstar)), h_term2_star]
        ring
    _ ≤ A * Real.exp (-k * δstar) * vq ^ (-γ / k) * (1 - (1 + γ / k)⁻¹) :=
        mul_le_mul_of_nonneg_left hfactor hpos_pref
    _ = A * Real.exp (-k * δstar) *
          (vq ^ (-γ / k) - Real.exp (-γ * δstar) * vq' ^ (-γ / k)) := by
        rw [h_term2_star]; ring

/-! ### Part 2: Non-admissibility (unboundedness from below) for every positive solution -/

/-- Helper: derivative of `s ↦ T - s` within any set `s`. -/
private lemma hasDerivWithinAt_const_sub_id (T : ℝ) (S : Set ℝ) (x : ℝ) :
    HasDerivWithinAt (fun r : ℝ => T - r) (-1) S x := by
  have h : HasDerivWithinAt (fun r : ℝ => T - r) (0 - 1) S x :=
    (hasDerivWithinAt_const x S T).sub (hasDerivWithinAt_id x S)
  simpa using h

/-- Grönwall-type upper bound on `w_q(τ) = v_q(T - τ)` when both adjacent ratios are bounded. -/
private lemma upper_bound_of_ratio_bound {μ σ A k γ T c : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v)
    (hη : 0 < eta A k γ) (_hc : 0 < c) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T)
    (q : ℤ)
    (h_prev : ∀ t ∈ Icc t₀ T, v (q - 1) t ≤ c⁻¹ * v q t)
    (h_next : ∀ t ∈ Icc t₀ T, v (q + 1) t ≤ c⁻¹ * v q t) :
    ∀ τ ∈ Icc 0 (T - t₀),
      v q (T - τ) ≤ Real.exp ((2 * eta A k γ / c - beta μ σ k γ q) * τ) := by
  set r := 2 * eta A k γ / c - beta μ σ k γ q
  set g : ℝ → ℝ := fun τ => v q (T - τ) * Real.exp (-r * τ)
  have hg_deriv : ∀ τ ∈ Icc 0 (T - t₀),
      HasDerivWithinAt g
        ((eta A k γ * (v (q - 1) (T - τ) + v (q + 1) (T - τ)) -
          (2 * eta A k γ / c) * v q (T - τ)) * Real.exp (-r * τ))
        (Icc 0 (T - t₀)) τ := by
    intro τ hτ
    have hmap : MapsTo (fun s : ℝ => T - s) (Icc 0 (T - t₀)) (Icc 0 T) := by
      intro s hs; exact ⟨by linarith [hs.2, ht₀.1], by linarith [hs.1]⟩
    have hsub : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 (T - t₀)) τ :=
      hasDerivWithinAt_const_sub_id T (Icc 0 (T - t₀)) τ
    have hcomp : HasDerivWithinAt (fun s => v q (T - s))
        (-(beta μ σ k γ q * v q (T - τ) -
          eta A k γ * (v (q - 1) (T - τ) + v (q + 1) (T - τ))))
        (Icc 0 (T - t₀)) τ := by
      have hc' := (hv.deriv q (T - τ) (hmap hτ)).comp τ hsub hmap
      simpa only [Function.comp_def, mul_neg_one] using hc'
    have hexp : HasDerivWithinAt (fun s => Real.exp (-r * s))
        (-r * Real.exp (-r * τ)) (Icc 0 (T - t₀)) τ := by
      have hlin : HasDerivWithinAt (fun s : ℝ => -r * s) (-r) (Icc 0 (T - t₀)) τ := by
        simpa using (hasDerivWithinAt_id τ (Icc 0 (T - t₀))).const_mul (-r)
      simpa [mul_comm] using hlin.exp
    convert hcomp.mul hexp using 1
    simp only [r]; ring
  have hg_antitone : AntitoneOn g (Icc 0 (T - t₀)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (T - t₀))
    · exact fun τ hτ => (hg_deriv τ hτ).continuousWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact ((hg_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_cc : τ ∈ Icc 0 (T - t₀) := Ioo_subset_Icc_self hτ
      have hd := (hg_deriv τ hτ_cc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
      rw [hd.deriv]
      have ht_mem : T - τ ∈ Icc t₀ T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hsum : v (q - 1) (T - τ) + v (q + 1) (T - τ) ≤ 2 * c⁻¹ * v q (T - τ) := by
        linarith [h_prev (T - τ) ht_mem, h_next (T - τ) ht_mem]
      have hneg : eta A k γ * (v (q - 1) (T - τ) + v (q + 1) (T - τ)) -
          (2 * eta A k γ / c) * v q (T - τ) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left hsum hη.le
        have heq : eta A k γ * (2 * c⁻¹ * v q (T - τ)) = (2 * eta A k γ / c) * v q (T - τ) := by
          ring
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
  intro τ hτ
  have hle : g τ ≤ g 0 := hg_antitone ⟨le_rfl, by linarith [ht₀.2]⟩ hτ hτ.1
  have hg0 : g 0 = 1 := by simp [g, hv.terminal q]
  rw [hg0] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (r * τ)).le
  calc v q (T - τ)
      = v q (T - τ) * Real.exp (-r * τ) * Real.exp (r * τ) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp (r * τ) := hmul
    _ = Real.exp (r * τ) := one_mul _

/-- Grönwall-type lower bound on `v_{q-1}(T - τ)` using positivity of `v` and `η`. -/
private lemma lower_bound_of_pos {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v)
    (hη : 0 < eta A k γ) (hT : 0 ≤ T) (q : ℤ) :
    ∀ τ ∈ Icc 0 T, Real.exp (-beta μ σ k γ q * τ) ≤ v q (T - τ) := by
  set b := beta μ σ k γ q
  set h : ℝ → ℝ := fun τ => v q (T - τ) * Real.exp (b * τ)
  have hh_deriv : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt h
        (eta A k γ * (v (q - 1) (T - τ) + v (q + 1) (T - τ)) * Real.exp (b * τ))
        (Icc 0 T) τ := by
    intro τ hτ
    have hmap : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := by
      intro s hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsub : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) τ :=
      hasDerivWithinAt_const_sub_id T (Icc 0 T) τ
    have hcomp : HasDerivWithinAt (fun s => v q (T - s))
        (-(b * v q (T - τ) - eta A k γ * (v (q - 1) (T - τ) + v (q + 1) (T - τ))))
        (Icc 0 T) τ := by
      have hc' := (hv.deriv q (T - τ) (hmap hτ)).comp τ hsub hmap
      change HasDerivWithinAt (fun s => v q (T - s))
        (-(beta μ σ k γ q * v q (T - τ) - eta A k γ * (v (q - 1) (T - τ) + v (q + 1) (T - τ))))
        (Icc 0 T) τ
      simpa only [Function.comp_def, mul_neg_one] using hc'
    have hexp : HasDerivWithinAt (fun s => Real.exp (b * s))
        (b * Real.exp (b * τ)) (Icc 0 T) τ := by
      have hlin : HasDerivWithinAt (fun s : ℝ => b * s) b (Icc 0 T) τ := by
        simpa using (hasDerivWithinAt_id τ (Icc 0 T)).const_mul b
      simpa [mul_comm] using hlin.exp
    convert hcomp.mul hexp using 1
    ring
  have hh_mono : MonotoneOn h (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun τ hτ => (hh_deriv τ hτ).continuousWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact ((hh_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ_cc : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
      have hd := (hh_deriv τ hτ_cc).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
      rw [hd.deriv]
      have ht_mem : T - τ ∈ Icc 0 T := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hp1 : 0 < v (q - 1) (T - τ) := hv.pos (q - 1) (T - τ) ht_mem
      have hp2 : 0 < v (q + 1) (T - τ) := hv.pos (q + 1) (T - τ) ht_mem
      positivity
  intro τ hτ
  have hle : h 0 ≤ h τ := hh_mono ⟨le_rfl, hT⟩ hτ hτ.1
  have hh0 : h 0 = 1 := by simp [h, hv.terminal q]
  rw [hh0] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-b * τ)).le
  calc Real.exp (-b * τ)
      = 1 * Real.exp (-b * τ) := (one_mul _).symm
    _ ≤ v q (T - τ) * Real.exp (b * τ) * Real.exp (-b * τ) := hmul
    _ = v q (T - τ) := by rw [mul_assoc, ← Real.exp_add]; simp

/-- **Main non-admissibility theorem:** For every strictly positive solution `v` of the
unconstrained Avellaneda–Stoikov / GLFT infinite tridiagonal ODE system on `ℤ × [0, T]`,
the candidate exact HJB quote pair `(δ^{b*}, δ^{a*})` is **not** bounded from below on
`[t₀, T] × ℤ` for any `t₀ ∈ [0, T)`. -/
theorem not_quotesBoundedBelow_of_isASODESolution
    {μ σ A k γ T t₀ : ℝ} {v : ℤ → ℝ → ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ)
    (ht₀ : t₀ ∈ Ico 0 T)
    (hv : IsASODESolution μ σ A k γ T v) :
    ¬ QuotesBoundedBelow v k γ t₀ T := by
  intro ⟨M, hM⟩
  set α := alpha k γ σ
  set η := eta A k γ
  have hα : 0 < α := alpha_pos hk hγ hσ
  have hη : 0 < η := eta_pos hA hk hγ
  set c := Real.exp (k * (M - (1 / γ) * Real.log (1 + γ / k)))
  have hc : 0 < c := Real.exp_pos _
  have ht₀_cc : t₀ ∈ Icc 0 T := Ico_subset_Icc_self ht₀
  have hT_nonneg : 0 ≤ T := le_trans ht₀.1 ht₀.2.le
  -- Convert the quote lower bounds into uniform ratio bounds c ≤ v_q / v_{q±1}
  have hratio_a : ∀ t ∈ Icc t₀ T, ∀ q : ℤ, c ≤ v q t / v (q - 1) t := by
    intro t ht q
    have hq_le := (hM t ht q).2
    have hpos_div : 0 < v q t / v (q - 1) t :=
      div_pos (hv.pos q t ⟨le_trans ht₀.1 ht.1, ht.2⟩)
              (hv.pos (q - 1) t ⟨le_trans ht₀.1 ht.1, ht.2⟩)
    have hlog : k * (M - (1 / γ) * Real.log (1 + γ / k)) ≤ Real.log (v q t / v (q - 1) t) := by
      unfold delta_a at hq_le
      have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hq_le) hk.le
      have hsimp : k * ((1 / k) * Real.log (v q t / v (q - 1) t)) =
          Real.log (v q t / v (q - 1) t) := by field_simp
      linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hpos_div)
  have hratio_b : ∀ t ∈ Icc t₀ T, ∀ q : ℤ, c ≤ v q t / v (q + 1) t := by
    intro t ht q
    have hq_le := (hM t ht q).1
    have hpos_div : 0 < v q t / v (q + 1) t :=
      div_pos (hv.pos q t ⟨le_trans ht₀.1 ht.1, ht.2⟩)
              (hv.pos (q + 1) t ⟨le_trans ht₀.1 ht.1, ht.2⟩)
    have hlog : k * (M - (1 / γ) * Real.log (1 + γ / k)) ≤ Real.log (v q t / v (q + 1) t) := by
      unfold delta_b at hq_le
      have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hq_le) hk.le
      have hsimp : k * ((1 / k) * Real.log (v q t / v (q + 1) t)) =
          Real.log (v q t / v (q + 1) t) := by field_simp
      linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hpos_div)
  -- For any q : ℤ, combine the upper bound on v_q(t₀) and lower bound on v_{q-1}(t₀)
  have h_ineq : ∀ q : ℤ,
      Real.log c ≤ (2 * η / c + k * μ - α * (2 * (q : ℝ) - 1)) * (T - t₀) := by
    intro q
    have hprev : ∀ t ∈ Icc t₀ T, v (q - 1) t ≤ c⁻¹ * v q t := by
      intro t ht
      have hpos : 0 < v (q - 1) t := hv.pos (q - 1) t ⟨le_trans ht₀.1 ht.1, ht.2⟩
      have h := (le_div_iff₀ hpos).mp (hratio_a t ht q)
      have := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le
      simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using this
    have hnext : ∀ t ∈ Icc t₀ T, v (q + 1) t ≤ c⁻¹ * v q t := by
      intro t ht
      have hpos : 0 < v (q + 1) t := hv.pos (q + 1) t ⟨le_trans ht₀.1 ht.1, ht.2⟩
      have h := (le_div_iff₀ hpos).mp (hratio_b t ht q)
      have := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le
      simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using this
    have hτ_pos : 0 < T - t₀ := sub_pos.mpr ht₀.2
    have hup := upper_bound_of_ratio_bound hv hη hc ht₀_cc q hprev hnext (T - t₀)
      ⟨hτ_pos.le, le_rfl⟩
    have hlow := lower_bound_of_pos hv hη hT_nonneg (q - 1) (T - t₀)
      ⟨hτ_pos.le, by linarith [ht₀.1]⟩
    have hTsub : T - (T - t₀) = t₀ := by ring
    rw [hTsub] at hup hlow
    have hcv : c * v (q - 1) t₀ ≤ v q t₀ :=
      (le_div_iff₀ (hv.pos (q - 1) t₀ ht₀_cc)).mp (hratio_a t₀ ⟨le_rfl, ht₀.2.le⟩ q)
    have hcomb : c * Real.exp (-beta μ σ k γ (q - 1) * (T - t₀)) ≤
        Real.exp ((2 * η / c - beta μ σ k γ q) * (T - t₀)) :=
      (mul_le_mul_of_nonneg_left hlow hc.le).trans (hcv.trans hup)
    have hlog_ineq : Real.log c + (-beta μ σ k γ (q - 1) * (T - t₀)) ≤
        (2 * η / c - beta μ σ k γ q) * (T - t₀) := by
      have h := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hcomb
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne'] at h
      have h1 : Real.log (Real.exp (-beta μ σ k γ (q - 1) * (T - t₀))) =
          -beta μ σ k γ (q - 1) * (T - t₀) := Real.log_exp _
      have h2 : Real.log (Real.exp ((2 * η / c - beta μ σ k γ q) * (T - t₀))) =
          (2 * η / c - beta μ σ k γ q) * (T - t₀) := Real.log_exp _
      linarith
    have hbeta_diff : beta μ σ k γ (q - 1) - beta μ σ k γ q =
        k * μ - α * (2 * (q : ℝ) - 1) := by
      unfold beta; push_cast; ring
    have heq : (2 * η / c - beta μ σ k γ q) * (T - t₀) -
        (-beta μ σ k γ (q - 1) * (T - t₀)) =
        (2 * η / c + k * μ - α * (2 * (q : ℝ) - 1)) * (T - t₀) := by
      calc (2 * η / c - beta μ σ k γ q) * (T - t₀) - (-beta μ σ k γ (q - 1) * (T - t₀))
          = (2 * η / c + (beta μ σ k γ (q - 1) - beta μ σ k γ q)) * (T - t₀) := by ring
        _ = (2 * η / c + k * μ - α * (2 * (q : ℝ) - 1)) * (T - t₀) := by
            rw [hbeta_diff]; ring
    linarith
  -- Choose q large enough that the right-hand side is strictly less than log c
  have hτ_pos : 0 < T - t₀ := sub_pos.mpr ht₀.2
  set bound := ((2 * η / c + k * μ - Real.log c / (T - t₀)) / α + 1) / 2
  obtain ⟨n, hn⟩ := exists_nat_gt bound
  have hq := h_ineq (n : ℤ)
  have hlin : 2 * η / c + k * μ - α * (2 * (n : ℝ) - 1) < Real.log c / (T - t₀) := by
    have h1 : 2 * η / c + k * μ - Real.log c / (T - t₀) < α * (2 * (n : ℝ) - 1) := by
      have hlt : (2 * η / c + k * μ - Real.log c / (T - t₀)) / α < 2 * (n : ℝ) - 1 := by
        have : bound = ((2 * η / c + k * μ - Real.log c / (T - t₀)) / α + 1) / 2 := rfl
        linarith
      exact (div_lt_iff₀ hα).mp hlt |>.trans_eq (mul_comm _ _)
    linarith
  have hmul : (2 * η / c + k * μ - α * (2 * (n : ℝ) - 1)) * (T - t₀) < Real.log c := by
    have h := mul_lt_mul_of_pos_right hlin hτ_pos
    rwa [div_mul_cancel₀ _ hτ_pos.ne'] at h
  push_cast at hq
  linarith

/-- Corollary at `t₀ = 0`: the exact HJB quote pair is not bounded from below on `[0, T] × ℤ`. -/
theorem not_quotesBoundedBelow_on_full_horizon
    {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (hT : 0 < T)
    (hv : IsASODESolution μ σ A k γ T v) :
    ¬ QuotesBoundedBelow v k γ 0 T :=
  not_quotesBoundedBelow_of_isASODESolution hσ hA hk hγ ⟨le_rfl, hT⟩ hv

/-- Stronger stochastic-process corollary: for every `M : ℝ`, there exist an inventory `q ∈ ℤ`
and a non-empty open interval `(t₁, t₂) ⊆ (0, T)` on which at least one of `δ^{b*}(t, q)`
or `δ^{a*}(t, q)` is strictly below `M`. Thus the feedback quotes cannot even be essentially
bounded from below for a continuous-time jump process visiting all states with positive probability. -/
private lemma exists_subinterval_of_continuousOn_lt {f : ℝ → ℝ} {T t M : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (hcont : ContinuousOn f (Icc 0 T)) (hlt : f t < M) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < T ∧ ∀ s ∈ Ioo t₁ t₂, f s < M := by
  have hopen : f ⁻¹' Iio M ∈ 𝓝[Icc 0 T] t :=
    (hcont t ht).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hlt)
  rw [Metric.mem_nhdsWithin_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen
  set lo := max (t - ε / 2) 0
  set hi := min (t + ε / 2) T
  have hlo_lt_hi : lo < hi := by
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith, by linarith [ht.1]⟩, ⟨by linarith [ht.2], hT⟩⟩
  refine ⟨lo + (hi - lo) / 4, lo + 3 * (hi - lo) / 4, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ lo := le_max_right _ _; linarith
  · linarith
  · have : hi ≤ T := min_le_right _ _; linarith
  · intro s hs
    have hs_lo : lo < s := by linarith [hs.1]
    have hs_hi : s < hi := by linarith [hs.2]
    have hs_cc : s ∈ Icc 0 T :=
      ⟨le_trans (le_max_right _ _) hs_lo.le, le_trans hs_hi.le (min_le_right _ _)⟩
    have hs_dist : dist s t < ε := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t - ε / 2 ≤ lo := le_max_left _ _
      have h2 : hi ≤ t + ε / 2 := min_le_left _ _
      constructor <;> linarith
    exact hball ⟨hs_dist, hs_cc⟩

theorem exists_open_interval_below
    {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (hT : 0 < T)
    (hv : IsASODESolution μ σ A k γ T v) (M : ℝ) :
    ∃ q : ℤ, ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < T ∧
      ∀ t ∈ Ioo t₁ t₂, delta_b v k γ t q < M ∨ delta_a v k γ t q < M := by
  have hnot := not_quotesBoundedBelow_on_full_horizon hσ hA hk hγ hT hv
  have ⟨t, ht, q, hlt⟩ : ∃ t ∈ Icc 0 T, ∃ q : ℤ,
      delta_b v k γ t q < M ∨ delta_a v k γ t q < M := by
    by_contra hall
    push Not at hall
    exact hnot ⟨M, fun t ht q => hall t ht q⟩
  have hcont_b : ContinuousOn (fun s => delta_b v k γ s q) (Icc 0 T) := by
    unfold delta_b
    refine (ContinuousOn.mul continuousOn_const ?_).add continuousOn_const
    refine ContinuousOn.log ?_ ?_
    · exact (hv.continuousOn q).div (hv.continuousOn (q + 1))
        (fun s hs => (hv.pos (q + 1) s hs).ne')
    · exact fun s hs => (div_pos (hv.pos q s hs) (hv.pos (q + 1) s hs)).ne'
  have hcont_a : ContinuousOn (fun s => delta_a v k γ s q) (Icc 0 T) := by
    unfold delta_a
    refine (ContinuousOn.mul continuousOn_const ?_).add continuousOn_const
    refine ContinuousOn.log ?_ ?_
    · exact (hv.continuousOn q).div (hv.continuousOn (q - 1))
        (fun s hs => (hv.pos (q - 1) s hs).ne')
    · exact fun s hs => (div_pos (hv.pos q s hs) (hv.pos (q - 1) s hs)).ne'
  rcases hlt with hb | ha
  · obtain ⟨t₁, t₂, h1, h2, h3, h4⟩ := exists_subinterval_of_continuousOn_lt hT ht hcont_b hb
    exact ⟨q, t₁, t₂, h1, h2, h3, fun s hs => Or.inl (h4 s hs)⟩
  · obtain ⟨t₁, t₂, h1, h2, h3, h4⟩ := exists_subinterval_of_continuousOn_lt hT ht hcont_a ha
    exact ⟨q, t₁, t₂, h1, h2, h3, fun s hs => Or.inr (h4 s hs)⟩

/-! ### Part 3: Existence and uniqueness of a bounded strictly positive solution -/

/-- Shifted non-negative diagonal potential `b_q = β_q + c_μ ≥ 0`, where
`c_μ = (k μ)² / (4 α) ≥ 0`. Scaling `w_q(τ) = exp(-c_μ τ) v_q(T - τ)` turns the ODE into
`w'_q(τ) = -b_q w_q(τ) + η (w_{q-1}(τ) + w_{q+1}(τ))`, `w_q(0) = 1`. -/
private def shiftConst (μ σ k γ : ℝ) : ℝ := (k * μ) ^ 2 / (4 * alpha k γ σ)

private lemma shiftConst_nonneg {μ σ k γ : ℝ} (hσ : 0 < σ) (hk : 0 < k) (hγ : 0 < γ) :
    0 ≤ shiftConst μ σ k γ := by
  unfold shiftConst
  have hα := alpha_pos hk hγ hσ
  positivity

private lemma shifted_beta_nonneg {μ σ k γ : ℝ} (hσ : 0 < σ) (hk : 0 < k) (hγ : 0 < γ)
    (q : ℤ) : 0 ≤ beta μ σ k γ q + shiftConst μ σ k γ := by
  unfold beta shiftConst
  have hα := alpha_pos hk hγ hσ
  have hsq : 0 ≤ (2 * alpha k γ σ * (q : ℝ) - k * μ) ^ 2 := sq_nonneg _
  have heq : alpha k γ σ * (q : ℝ) ^ 2 - k * μ * (q : ℝ) +
      (k * μ) ^ 2 / (4 * alpha k γ σ) =
      (2 * alpha k γ σ * (q : ℝ) - k * μ) ^ 2 / (4 * alpha k γ σ) := by
    field_simp; ring
  rw [heq]
  positivity

/-- Duhamel integral operator for a non-negative potential `b : ℤ → ℝ` and coupling `η > 0`. -/
private def duhamelOp (b : ℤ → ℝ) (η : ℝ) (w : ℤ → ℝ → ℝ) (q : ℤ) (τ : ℝ) : ℝ :=
  Real.exp (-b q * τ) +
    η * ∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) * (w (q - 1) s + w (q + 1) s)

/-- Picard iterates starting from `w₀ = 0`. -/
private def picard (b : ℤ → ℝ) (η : ℝ) : ℕ → ℤ → ℝ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => duhamelOp b η (picard b η n)

/-- Continuity of each Picard iterate on `[0, T]`. -/
private lemma picard_continuousOn (b : ℤ → ℝ) (η T : ℝ) (hT : 0 ≤ T) :
    ∀ n q, ContinuousOn (picard b η n q) (Icc 0 T)
  | 0, _ => continuousOn_const
  | n + 1, q => by
    unfold picard duhamelOp
    have hcont_exp : Continuous (fun τ : ℝ => Real.exp (-b q * τ)) := by fun_prop
    have hcont_sum : ContinuousOn (fun s => Real.exp (b q * s) *
        (picard b η n (q - 1) s + picard b η n (q + 1) s)) (Icc 0 T) :=
      (Continuous.continuousOn (by fun_prop)).mul
        ((picard_continuousOn b η T hT n (q - 1)).add
          (picard_continuousOn b η T hT n (q + 1)))
    have hcont_int : ContinuousOn (fun τ => ∫ s in (0 : ℝ)..τ,
        Real.exp (b q * s) * (picard b η n (q - 1) s + picard b η n (q + 1) s)) (Icc 0 T) := by
      have hint : IntegrableOn (fun s => Real.exp (b q * s) *
          (picard b η n (q - 1) s + picard b η n (q + 1) s)) (uIcc 0 T) volume := by
        rw [uIcc_of_le hT]
        exact hcont_sum.integrableOn_Icc
      have hprim := intervalIntegral.continuousOn_primitive_interval hint
      simpa [uIcc_of_le hT] using hprim
    have heq : ∀ τ : ℝ,
        ∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) *
          (picard b η n (q - 1) s + picard b η n (q + 1) s) =
        Real.exp (-b q * τ) * ∫ s in (0 : ℝ)..τ,
          Real.exp (b q * s) * (picard b η n (q - 1) s + picard b η n (q + 1) s) := by
      intro τ
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hcont_rhs : ContinuousOn (fun τ =>
        Real.exp (-b q * τ) +
        η * (Real.exp (-b q * τ) * ∫ s in (0 : ℝ)..τ,
          Real.exp (b q * s) * (picard b η n (q - 1) s + picard b η n (q + 1) s))) (Icc 0 T) :=
      hcont_exp.continuousOn.add
        (continuousOn_const.mul (hcont_exp.continuousOn.mul hcont_int))
    exact hcont_rhs.congr (fun τ _ => by rw [heq τ])

/-- Integral of `(c * s)^n / n!` from `0` to `τ` when `c > 0`. -/
private lemma integral_pow_div_factorial {c : ℝ} (hc : 0 < c) (τ : ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..τ, (c * s) ^ n / (n.factorial : ℝ) =
      (c * τ) ^ (n + 1) / (c * ((n + 1).factorial : ℝ)) := by
  have hderiv : ∀ s ∈ uIcc 0 τ,
      HasDerivAt (fun r : ℝ => (c * r) ^ (n + 1) / (c * ((n + 1).factorial : ℝ)))
        ((c * s) ^ n / (n.factorial : ℝ)) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ => c * r) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have hpow := (hlin.pow (n + 1)).div_const (c * ((n + 1).factorial : ℝ))
    convert hpow using 1
    rw [Nat.factorial_succ]
    push_cast
    have hne : c ≠ 0 := hc.ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hint : IntervalIntegrable (fun s : ℝ => (c * s) ^ n / (n.factorial : ℝ)) volume 0 τ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 τ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Monotonicity and factorial difference bound for Picard iterates when `b ≥ 0`, `η > 0`. -/
private lemma picard_step_bounds {b : ℤ → ℝ} {η T : ℝ}
    (hb : ∀ q, 0 ≤ b q) (hη : 0 < η) (hT : 0 ≤ T) :
    ∀ n q, ∀ τ ∈ Icc 0 T,
      0 ≤ picard b η (n + 1) q τ - picard b η n q τ ∧
      picard b η (n + 1) q τ - picard b η n q τ ≤ (2 * η * τ) ^ n / (n.factorial : ℝ)
  | 0, q, τ, hτ => by
    simp only [picard, duhamelOp, add_zero, intervalIntegral.integral_zero, mul_zero, sub_zero,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb q)) hτ.1
  | n + 1, q, τ, hτ => by
    have hint1 : IntervalIntegrable (fun s => Real.exp (-b q * (τ - s)) *
        (picard b η (n + 1) (q - 1) s + picard b η (n + 1) (q + 1) s)) volume 0 τ :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (((picard_continuousOn b η T hT (n + 1) (q - 1)).add
          (picard_continuousOn b η T hT (n + 1) (q + 1))).mono
          (Icc_subset_Icc le_rfl hτ.2))).intervalIntegrable_of_Icc hτ.1
    have hint0 : IntervalIntegrable (fun s => Real.exp (-b q * (τ - s)) *
        (picard b η n (q - 1) s + picard b η n (q + 1) s)) volume 0 τ :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (((picard_continuousOn b η T hT n (q - 1)).add
          (picard_continuousOn b η T hT n (q + 1))).mono
          (Icc_subset_Icc le_rfl hτ.2))).intervalIntegrable_of_Icc hτ.1
    have hdiff : picard b η (n + 2) q τ - picard b η (n + 1) q τ =
        η * ∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) *
          ((picard b η (n + 1) (q - 1) s - picard b η n (q - 1) s) +
           (picard b η (n + 1) (q + 1) s - picard b η n (q + 1) s)) := by
      have hp2 : picard b η (n + 2) q τ = duhamelOp b η (picard b η (n + 1)) q τ := rfl
      have hp1 : picard b η (n + 1) q τ = duhamelOp b η (picard b η n) q τ := rfl
      rw [hp2, hp1]
      unfold duhamelOp
      rw [show (Real.exp (-b q * τ) + η * ∫ s in (0 : ℝ)..τ,
            Real.exp (-b q * (τ - s)) * (picard b η (n + 1) (q - 1) s + picard b η (n + 1) (q + 1) s)) -
          (Real.exp (-b q * τ) + η * ∫ s in (0 : ℝ)..τ,
            Real.exp (-b q * (τ - s)) * (picard b η n (q - 1) s + picard b η n (q + 1) s)) =
          η * ((∫ s in (0 : ℝ)..τ,
            Real.exp (-b q * (τ - s)) * (picard b η (n + 1) (q - 1) s + picard b η (n + 1) (q + 1) s)) -
          (∫ s in (0 : ℝ)..τ,
            Real.exp (-b q * (τ - s)) * (picard b η n (q - 1) s + picard b η n (q + 1) s))) by ring]
      rw [← intervalIntegral.integral_sub hint1 hint0]
      congr 1
      refine intervalIntegral.integral_congr (fun s _ => by ring)
    rw [hdiff]
    constructor
    · refine mul_nonneg hη.le (intervalIntegral.integral_nonneg hτ.1 (fun s hs => ?_))
      have hsT : s ∈ Icc 0 T := ⟨hs.1, le_trans hs.2 hτ.2⟩
      have h1 := (picard_step_bounds hb hη hT n (q - 1) s hsT).1
      have h2 := (picard_step_bounds hb hη hT n (q + 1) s hsT).1
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)
    · have hint_maj : IntervalIntegrable
          (fun s => 2 * ((2 * η * s) ^ n / (n.factorial : ℝ))) volume 0 τ :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hτ.1
      have hint_diff : IntervalIntegrable (fun s => Real.exp (-b q * (τ - s)) *
          ((picard b η (n + 1) (q - 1) s - picard b η n (q - 1) s) +
           (picard b η (n + 1) (q + 1) s - picard b η n (q + 1) s))) volume 0 τ :=
        (hint1.sub hint0).congr (fun s _ => by ring)
      have hle : ∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) *
            ((picard b η (n + 1) (q - 1) s - picard b η n (q - 1) s) +
             (picard b η (n + 1) (q + 1) s - picard b η n (q + 1) s)) ≤
          ∫ s in (0 : ℝ)..τ, 2 * ((2 * η * s) ^ n / (n.factorial : ℝ)) := by
        refine intervalIntegral.integral_mono_on hτ.1 hint_diff hint_maj (fun s hs => ?_)
        have hsT : s ∈ Icc 0 T := ⟨hs.1, le_trans hs.2 hτ.2⟩
        have h1 := (picard_step_bounds hb hη hT n (q - 1) s hsT).2
        have h2 := (picard_step_bounds hb hη hT n (q + 1) s hsT).2
        have hsum_nn : 0 ≤ (picard b η (n + 1) (q - 1) s - picard b η n (q - 1) s) +
            (picard b η (n + 1) (q + 1) s - picard b η n (q + 1) s) :=
          add_nonneg (picard_step_bounds hb hη hT n (q - 1) s hsT).1
                     (picard_step_bounds hb hη hT n (q + 1) s hsT).1
        have hexp_le : Real.exp (-b q * (τ - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb q))
            (sub_nonneg.mpr hs.2))
        calc Real.exp (-b q * (τ - s)) *
              ((picard b η (n + 1) (q - 1) s - picard b η n (q - 1) s) +
               (picard b η (n + 1) (q + 1) s - picard b η n (q + 1) s))
            ≤ 1 * ((picard b η (n + 1) (q - 1) s - picard b η n (q - 1) s) +
               (picard b η (n + 1) (q + 1) s - picard b η n (q + 1) s)) :=
              mul_le_mul_of_nonneg_right hexp_le hsum_nn
          _ ≤ 2 * ((2 * η * s) ^ n / (n.factorial : ℝ)) := by linarith
      calc η * ∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) *
              ((picard b η (n + 1) (q - 1) s - picard b η n (q - 1) s) +
               (picard b η (n + 1) (q + 1) s - picard b η n (q + 1) s))
          ≤ η * ∫ s in (0 : ℝ)..τ, 2 * ((2 * η * s) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hle hη.le
        _ = (2 * η) * ∫ s in (0 : ℝ)..τ, (2 * η * s) ^ n / (n.factorial : ℝ) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ = (2 * η * τ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            rw [integral_pow_div_factorial (by linarith : 0 < 2 * η) τ n]
            have h2η : 2 * η ≠ 0 := by linarith
            field_simp

/-- Any solution of the Duhamel integral equation is `C¹` on `[0, T]` and solves the ODE. -/
private lemma hasDerivWithinAt_of_duhamel {b : ℤ → ℝ} {η T : ℝ} {w : ℤ → ℝ → ℝ}
    (_hT : 0 ≤ T)
    (hcont : ∀ q, ContinuousOn (w q) (Icc 0 T))
    (hduh : ∀ q, ∀ τ ∈ Icc 0 T, w q τ = duhamelOp b η w q τ) :
    ∀ q, ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (w q) (-b q * w q τ + η * (w (q - 1) τ + w (q + 1) τ)) (Icc 0 T) τ := by
  intro q τ hτ
  set φ : ℝ → ℝ := fun s => Real.exp (b q * s) * (w (q - 1) s + w (q + 1) s)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul ((hcont (q - 1)).add (hcont (q + 1)))
  set F : ℝ → ℝ := fun s => Real.exp (-b q * s) * (1 + η * ∫ r in (0 : ℝ)..s, φ r)
  have hF_eq : ∀ s ∈ Icc 0 T, w q s = F s := by
    intro s hs
    rw [hduh q s hs]
    unfold duhamelOp
    simp only [F, φ]
    have heq : ∫ r in (0 : ℝ)..s, Real.exp (-b q * (s - r)) * (w (q - 1) r + w (q + 1) r) =
        Real.exp (-b q * s) * ∫ r in (0 : ℝ)..s,
          Real.exp (b q * r) * (w (q - 1) r + w (q + 1) r) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun r _ => ?_)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]; ring
  have hφ_int : IntervalIntegrable φ volume 0 τ :=
    (hφ_cont.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
  have hφ_meas : StronglyMeasurableAtFilter φ (𝓝[Icc 0 T] τ) volume :=
    (hφ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ)
  have hprim : HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, φ r) (φ τ) (Icc 0 T) τ := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcontτ := Metric.continuousWithinAt_iff.mp (hφ_cont τ hτ) (ε / 2) (by linarith)
    obtain ⟨δ, hδ, hδ_bound⟩ := hcontτ
    refine ⟨δ, hδ, fun s hs_mem hs_dist => ?_⟩
    have hs_cc : s ∈ Icc 0 T := hs_mem.1
    have hs_ne : s ≠ τ := hs_mem.2
    have hsplit : (∫ r in (0 : ℝ)..s, φ r) - ∫ r in (0 : ℝ)..τ, φ r =
        ∫ r in τ..s, φ r := by
      have h1 : IntervalIntegrable φ volume 0 τ :=
        (hφ_cont.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
      have h2 : IntervalIntegrable φ volume τ s :=
        (hφ_cont.mono (uIcc_subset_Icc hτ hs_cc)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    have hconst_int : ∫ _r in τ..s, φ τ = (s - τ) * φ τ := by simp
    have hsub_int : ∫ r in τ..s, (φ r - φ τ) =
        (∫ r in τ..s, φ r) - (s - τ) * φ τ := by
      have h2 : IntervalIntegrable φ volume τ s :=
        (hφ_cont.mono (uIcc_subset_Icc hτ hs_cc)).intervalIntegrable
      rw [intervalIntegral.integral_sub h2 intervalIntegrable_const, hconst_int]
    have hslope : slope (fun u => ∫ r in (0 : ℝ)..u, φ r) τ s - φ τ =
        (s - τ)⁻¹ * ∫ r in τ..s, (φ r - φ τ) := by
      rw [slope_def_field, hsplit, hsub_int]
      have hne : s - τ ≠ 0 := sub_ne_zero.mpr hs_ne
      field_simp
    rw [Real.dist_eq, hslope, abs_mul, abs_inv]
    have hnorm_bound : ∀ r ∈ uIoc τ s, ‖φ r - φ τ‖ ≤ ε / 2 := by
      intro r hr
      have hr_uIcc : r ∈ uIcc τ s := Ioc_subset_Icc_self hr
      have hr_cc : r ∈ Icc 0 T := uIcc_subset_Icc hτ hs_cc hr_uIcc
      have hr_dist : dist r τ < δ := by
        rw [Real.dist_eq]
        rw [Real.dist_eq] at hs_dist
        rcases le_total τ s with hle | hle
        · rw [uIcc_of_le hle] at hr_uIcc
          rw [abs_of_nonneg (sub_nonneg.mpr hr_uIcc.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hs_dist
          linarith [hr_uIcc.2]
        · rw [uIcc_of_ge hle] at hr_uIcc
          rw [abs_of_nonpos (sub_nonpos.mpr hr_uIcc.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hs_dist
          linarith [hr_uIcc.1]
      exact (le_of_lt (by simpa [Real.dist_eq] using hδ_bound hr_cc hr_dist))
    have hint_le : |∫ r in τ..s, (φ r - φ τ)| ≤ (ε / 2) * |s - τ| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bound
    have hpos : 0 < |s - τ| := abs_pos.mpr (sub_ne_zero.mpr hs_ne)
    calc |s - τ|⁻¹ * |∫ r in τ..s, (φ r - φ τ)|
        ≤ |s - τ|⁻¹ * ((ε / 2) * |s - τ|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hpos).le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hinner : HasDerivWithinAt (fun s => 1 + η * ∫ r in (0 : ℝ)..s, φ r)
      (η * φ τ) (Icc 0 T) τ := by
    have h := (hasDerivWithinAt_const τ (Icc 0 T) (1 : ℝ)).add (hprim.const_mul η)
    convert h using 1
    · ring
  have hexp : HasDerivWithinAt (fun s => Real.exp (-b q * s))
      (-b q * Real.exp (-b q * τ)) (Icc 0 T) τ := by
    have hlin : HasDerivWithinAt (fun s : ℝ => -b q * s) (-b q) (Icc 0 T) τ := by
      simpa using (hasDerivWithinAt_id τ (Icc 0 T)).const_mul (-b q)
    simpa [mul_comm] using hlin.exp
  have hF_deriv := hexp.mul hinner
  have hval : -b q * Real.exp (-b q * τ) * (1 + η * ∫ r in (0 : ℝ)..τ, φ r) +
      Real.exp (-b q * τ) * (η * φ τ) =
      -b q * w q τ + η * (w (q - 1) τ + w (q + 1) τ) := by
    have h1 : Real.exp (-b q * τ) * (1 + η * ∫ r in (0 : ℝ)..τ, φ r) = w q τ := (hF_eq τ hτ).symm
    have h2 : Real.exp (-b q * τ) * (η * φ τ) = η * (w (q - 1) τ + w (q + 1) τ) := by
      simp only [φ]
      calc Real.exp (-b q * τ) * (η * (Real.exp (b q * τ) * (w (q - 1) τ + w (q + 1) τ)))
          = η * ((Real.exp (-b q * τ) * Real.exp (b q * τ)) * (w (q - 1) τ + w (q + 1) τ)) := by
            ring
        _ = η * (w (q - 1) τ + w (q + 1) τ) := by rw [← Real.exp_add]; simp
    calc -b q * Real.exp (-b q * τ) * (1 + η * ∫ r in (0 : ℝ)..τ, φ r) +
          Real.exp (-b q * τ) * (η * φ τ)
        = -b q * (Real.exp (-b q * τ) * (1 + η * ∫ r in (0 : ℝ)..τ, φ r)) +
          Real.exp (-b q * τ) * (η * φ τ) := by ring
      _ = -b q * w q τ + η * (w (q - 1) τ + w (q + 1) τ) := by rw [h1, h2]
  rw [← hval]
  exact hF_deriv.congr hF_eq (hF_eq τ hτ)

/-- Existence of a bounded strictly positive solution to the shifted forward ODE on `ℤ × [0, T]`. -/
private lemma exists_shifted_solution {b : ℤ → ℝ} {η T : ℝ}
    (hb : ∀ q, 0 ≤ b q) (hη : 0 < η) (hT : 0 ≤ T) :
    ∃ w : ℤ → ℝ → ℝ,
      (∀ q, ∀ τ ∈ Icc 0 T, Real.exp (-b q * τ) ≤ w q τ) ∧
      (∀ q, ∀ τ ∈ Icc 0 T, w q τ ≤ Real.exp (2 * η * τ)) ∧
      (∀ q, w q 0 = 1) ∧
      (∀ q, ContinuousOn (w q) (Icc 0 T)) ∧
      (∀ q, ∀ τ ∈ Icc 0 T,
        HasDerivWithinAt (w q) (-b q * w q τ + η * (w (q - 1) τ + w (q + 1) τ)) (Icc 0 T) τ) := by
  -- Define w(q, τ) = ∑_{n=0}^∞ (picard (n+1) q τ - picard n q τ)
  set d : ℕ → ℤ → ℝ → ℝ := fun n q τ => picard b η (n + 1) q τ - picard b η n q τ
  set w : ℤ → ℝ → ℝ := fun q τ => ∑' n, d n q τ
  have hsum_bound : ∀ n q, ∀ τ ∈ Icc 0 T, ‖d n q τ‖ ≤ (2 * η * T) ^ n / (n.factorial : ℝ) := by
    intro n q τ hτ
    have ⟨hnn, hle⟩ := picard_step_bounds hb hη hT n q τ hτ
    rw [Real.norm_of_nonneg hnn]
    refine hle.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hτ.1) (by nlinarith [hτ.2]) n
  have hsummable_maj : Summable (fun n : ℕ => (2 * η * T) ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (2 * η * T)
  have hsummable_d : ∀ q, ∀ τ ∈ Icc 0 T, Summable (fun n => d n q τ) :=
    fun q τ hτ => Summable.of_norm_bounded hsummable_maj (fun n => hsum_bound n q τ hτ)
  have hcont_d : ∀ n q, ContinuousOn (d n q) (Icc 0 T) :=
    fun n q => (picard_continuousOn b η T hT (n + 1) q).sub (picard_continuousOn b η T hT n q)
  have hcont_w : ∀ q, ContinuousOn (w q) (Icc 0 T) := by
    intro q
    exact continuousOn_tsum (fun n => hcont_d n q) hsummable_maj (fun n τ hτ => hsum_bound n q τ hτ)
  have hpartial : ∀ N q τ, ∑ n ∈ Finset.range N, d n q τ = picard b η N q τ := by
    intro N q τ
    induction N with
    | zero => simp [picard]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp [d]
  have htendsto : ∀ q, ∀ τ ∈ Icc 0 T,
      Tendsto (fun N => picard b η N q τ) atTop (𝓝 (w q τ)) := by
    intro q τ hτ
    have h := (hsummable_d q τ hτ).hasSum.tendsto_sum_nat
    exact h.congr (fun N => hpartial N q τ)
  have hlower : ∀ q, ∀ τ ∈ Icc 0 T, Real.exp (-b q * τ) ≤ w q τ := by
    intro q τ hτ
    have h1 : Real.exp (-b q * τ) = picard b η 1 q τ := by simp [picard, duhamelOp]
    rw [h1]
    refine ge_of_tendsto (htendsto q τ hτ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    induction N, hN using Nat.le_induction with
    | base => exact le_rfl
    | succ N _ ih =>
      have := (picard_step_bounds hb hη hT N q τ hτ).1
      linarith
  have hupper : ∀ q, ∀ τ ∈ Icc 0 T, w q τ ≤ Real.exp (2 * η * τ) := by
    intro q τ hτ
    refine le_of_tendsto' (htendsto q τ hτ) (fun N => ?_)
    have hsum_le : picard b η N q τ ≤ ∑ n ∈ Finset.range N, (2 * η * τ) ^ n / (n.factorial : ℝ) := by
      rw [← hpartial N q τ]
      exact Finset.sum_le_sum (fun n _ => (picard_step_bounds hb hη hT n q τ hτ).2)
    exact hsum_le.trans (Real.sum_le_exp_of_nonneg (mul_nonneg (by linarith) hτ.1) N)
  have hduh : ∀ q, ∀ τ ∈ Icc 0 T, w q τ = duhamelOp b η w q τ := by
    intro q τ hτ
    have hunif_q : ∀ q', TendstoUniformlyOn (fun N s => picard b η N q' s) (w q') atTop (Icc 0 τ) := by
      intro q'
      have h := tendstoUniformlyOn_tsum_nat hsummable_maj (fun n (s : ℝ) (hs : s ∈ Icc 0 τ) =>
        hsum_bound n q' s ⟨hs.1, le_trans hs.2 hτ.2⟩)
      exact h.congr (Eventually.of_forall (fun N s _ => hpartial N q' s))
    have h_int_tend : Tendsto (fun N => ∫ s in (0 : ℝ)..τ,
          Real.exp (-b q * (τ - s)) * (picard b η N (q - 1) s + picard b η N (q + 1) s))
        atTop (𝓝 (∫ s in (0 : ℝ)..τ,
          Real.exp (-b q * (τ - s)) * (w (q - 1) s + w (q + 1) s))) := by
      have hunif_int : TendstoUniformlyOn
          (fun N s => Real.exp (-b q * (τ - s)) * (picard b η N (q - 1) s + picard b η N (q + 1) s))
          (fun s => Real.exp (-b q * (τ - s)) * (w (q - 1) s + w (q + 1) s))
          atTop (Icc 0 τ) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have h1 := Metric.tendstoUniformlyOn_iff.mp (hunif_q (q - 1)) (ε / 2) (by linarith)
        have h2 := Metric.tendstoUniformlyOn_iff.mp (hunif_q (q + 1)) (ε / 2) (by linarith)
        filter_upwards [h1, h2] with N hN1 hN2 s hs
        rw [Real.dist_eq]
        have hexp_le : Real.exp (-b q * (τ - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb q))
            (sub_nonneg.mpr hs.2))
        have hd1 : |w (q - 1) s - picard b η N (q - 1) s| < ε / 2 := by
          simpa [Real.dist_eq] using hN1 s hs
        have hd2 : |w (q + 1) s - picard b η N (q + 1) s| < ε / 2 := by
          simpa [Real.dist_eq] using hN2 s hs
        have hdiff : Real.exp (-b q * (τ - s)) * (w (q - 1) s + w (q + 1) s) -
            Real.exp (-b q * (τ - s)) * (picard b η N (q - 1) s + picard b η N (q + 1) s) =
            Real.exp (-b q * (τ - s)) *
              ((w (q - 1) s - picard b η N (q - 1) s) +
               (w (q + 1) s - picard b η N (q + 1) s)) := by ring
        rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-b q * (τ - s)) *
              |(w (q - 1) s - picard b η N (q - 1) s) +
               (w (q + 1) s - picard b η N (q + 1) s)|
            ≤ 1 * |(w (q - 1) s - picard b η N (q - 1) s) +
               (w (q + 1) s - picard b η N (q + 1) s)| :=
              mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          _ ≤ |w (q - 1) s - picard b η N (q - 1) s| +
              |w (q + 1) s - picard b η N (q + 1) s| := by
              rw [one_mul]; exact abs_add_le _ _
          _ < ε := by linarith
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * Real.exp (2 * η * T)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall (fun N =>
          ((Continuous.continuousOn (by fun_prop)).mul
            (((picard_continuousOn b η T hT N (q - 1)).add
              (picard_continuousOn b η T hT N (q + 1))).mono
              (Icc_subset_Icc le_rfl hτ.2))).aestronglyMeasurable measurableSet_Icc
          |>.mono_set (by rw [uIoc_of_le hτ.1]; exact Ioc_subset_Icc_self))
      · exact Eventually.of_forall (fun N => Eventually.of_forall (fun s hs => by
          rw [uIoc_of_le hτ.1] at hs
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, le_trans hs.2 hτ.2⟩
          have hexp_le : Real.exp (-b q * (τ - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb q))
              (sub_nonneg.mpr hs.2))
          have hnn : ∀ q', 0 ≤ picard b η N q' s := by
            intro q'
            induction N with
            | zero => simp [picard]
            | succ N ih =>
              have := (picard_step_bounds hb hη hT N q' s hsT).1
              linarith
          have hbd : ∀ q', picard b η N q' s ≤ Real.exp (2 * η * T) := by
            intro q'
            have hsum_le : picard b η N q' s ≤
                ∑ n ∈ Finset.range N, (2 * η * s) ^ n / (n.factorial : ℝ) := by
              rw [← hpartial N q' s]
              exact Finset.sum_le_sum (fun n _ => (picard_step_bounds hb hη hT n q' s hsT).2)
            exact hsum_le.trans ((Real.sum_le_exp_of_nonneg (mul_nonneg (by linarith) hsT.1) N).trans
              (Real.exp_le_exp.mpr (by nlinarith [hsT.2])))
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg (hnn _) (hnn _)))]
          nlinarith [hbd (q - 1), hbd (q + 1), hnn (q - 1), hnn (q + 1)]))
      · exact intervalIntegrable_const
      · exact Eventually.of_forall (fun s hs => by
          rw [uIoc_of_le hτ.1] at hs
          exact (hunif_int.tendsto_at ⟨hs.1.le, hs.2⟩))
    have hlhs : Tendsto (fun N => picard b η (N + 1) q τ) atTop (𝓝 (w q τ)) :=
      (htendsto q τ hτ).comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun N => duhamelOp b η (picard b η N) q τ) atTop
        (𝓝 (duhamelOp b η w q τ)) :=
      tendsto_const_nhds.add (h_int_tend.const_mul η)
    exact tendsto_nhds_unique hlhs hrhs
  have hinit : ∀ q, w q 0 = 1 := by
    intro q
    rw [hduh q 0 ⟨le_rfl, hT⟩]
    simp [duhamelOp]
  exact ⟨w, hlower, hupper, hinit, hcont_w, hasDerivWithinAt_of_duhamel hT hcont_w hduh⟩

/-- Uniqueness of bounded solutions to the unconstrained infinite tridiagonal linear ODE system. -/
private lemma unique_bounded_isASODESolution {μ σ A k γ T : ℝ}
    {v₁ v₂ : ℤ → ℝ → ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (_hT : 0 ≤ T)
    (hv₁ : IsASODESolution μ σ A k γ T v₁)
    (hv₂ : IsASODESolution μ σ A k γ T v₂)
    (hb₁ : ∃ B₁ : ℝ, ∀ q : ℤ, ∀ t ∈ Icc 0 T, |v₁ q t| ≤ B₁)
    (hb₂ : ∃ B₂ : ℝ, ∀ q : ℤ, ∀ t ∈ Icc 0 T, |v₂ q t| ≤ B₂) :
    ∀ q : ℤ, ∀ t ∈ Icc 0 T, v₁ q t = v₂ q t := by
  obtain ⟨B₁, hB₁⟩ := hb₁
  obtain ⟨B₂, hB₂⟩ := hb₂
  set cμ := shiftConst μ σ k γ
  set η := eta A k γ
  have hcμ : 0 ≤ cμ := shiftConst_nonneg hσ hk hγ
  have hη : 0 < η := eta_pos hA hk hγ
  set b : ℤ → ℝ := fun q => beta μ σ k γ q + cμ
  have hb : ∀ q, 0 ≤ b q := fun q => shifted_beta_nonneg hσ hk hγ q
  -- Rescale to forward time τ = T - t
  set d : ℤ → ℝ → ℝ := fun q τ => Real.exp (-cμ * τ) * (v₁ q (T - τ) - v₂ q (T - τ))
  have hmap : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := by
    intro s hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd_cont : ∀ q, ContinuousOn (d q) (Icc 0 T) := fun q =>
    (Continuous.continuousOn (by fun_prop)).mul
      (((hv₁.continuousOn q).comp (Continuous.continuousOn (by fun_prop)) hmap).sub
       ((hv₂.continuousOn q).comp (Continuous.continuousOn (by fun_prop)) hmap))
  have hd_duh : ∀ q, ∀ τ ∈ Icc 0 T,
      d q τ = η * ∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) * (d (q - 1) s + d (q + 1) s) := by
    intro q τ hτ
    set G : ℝ → ℝ := fun s => Real.exp (b q * s) * d q s
    have hG_deriv : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt G (η * Real.exp (b q * s) * (d (q - 1) s + d (q + 1) s)) (Icc 0 T) s := by
      intro s hs
      have hsub : HasDerivWithinAt (fun r : ℝ => T - r) (-1) (Icc 0 T) s :=
        hasDerivWithinAt_const_sub_id T (Icc 0 T) s
      have hd1 : HasDerivWithinAt (fun r => v₁ q (T - r))
          (-(beta μ σ k γ q * v₁ q (T - s) - η * (v₁ (q - 1) (T - s) + v₁ (q + 1) (T - s))))
          (Icc 0 T) s := by
        have hc' := (hv₁.deriv q (T - s) (hmap hs)).comp s hsub hmap
        change HasDerivWithinAt (fun r => v₁ q (T - r))
          (-(beta μ σ k γ q * v₁ q (T - s) -
            eta A k γ * (v₁ (q - 1) (T - s) + v₁ (q + 1) (T - s))))
          (Icc 0 T) s
        simpa only [Function.comp_def, mul_neg_one] using hc'
      have hd2 : HasDerivWithinAt (fun r => v₂ q (T - r))
          (-(beta μ σ k γ q * v₂ q (T - s) - η * (v₂ (q - 1) (T - s) + v₂ (q + 1) (T - s))))
          (Icc 0 T) s := by
        have hc' := (hv₂.deriv q (T - s) (hmap hs)).comp s hsub hmap
        change HasDerivWithinAt (fun r => v₂ q (T - r))
          (-(beta μ σ k γ q * v₂ q (T - s) -
            eta A k γ * (v₂ (q - 1) (T - s) + v₂ (q + 1) (T - s))))
          (Icc 0 T) s
        simpa only [Function.comp_def, mul_neg_one] using hc'
      have hexp : HasDerivWithinAt (fun r => Real.exp (beta μ σ k γ q * r))
          (beta μ σ k γ q * Real.exp (beta μ σ k γ q * s)) (Icc 0 T) s := by
        have hlin : HasDerivWithinAt (fun r : ℝ => beta μ σ k γ q * r)
            (beta μ σ k γ q) (Icc 0 T) s := by
          simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_mul (beta μ σ k γ q)
        simpa [mul_comm] using hlin.exp
      have hG_eq : ∀ r : ℝ, G r = Real.exp (beta μ σ k γ q * r) *
          (v₁ q (T - r) - v₂ q (T - r)) := by
        intro r; simp only [G, d, b]
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hprod := hexp.mul (hd1.sub hd2)
      have hval : beta μ σ k γ q * Real.exp (beta μ σ k γ q * s) *
            (v₁ q (T - s) - v₂ q (T - s)) +
          Real.exp (beta μ σ k γ q * s) *
            (-(beta μ σ k γ q * v₁ q (T - s) - η * (v₁ (q - 1) (T - s) + v₁ (q + 1) (T - s))) -
             -(beta μ σ k γ q * v₂ q (T - s) - η * (v₂ (q - 1) (T - s) + v₂ (q + 1) (T - s)))) =
          η * Real.exp (b q * s) * (d (q - 1) s + d (q + 1) s) := by
        simp only [d, b]
        have hexp_split : Real.exp ((beta μ σ k γ q + cμ) * s) * Real.exp (-cμ * s) =
            Real.exp (beta μ σ k γ q * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = η * Real.exp (beta μ σ k γ q * s) *
                ((v₁ (q - 1) (T - s) - v₂ (q - 1) (T - s)) +
                 (v₁ (q + 1) (T - s) - v₂ (q + 1) (T - s))) := by ring
          _ = η * (Real.exp ((beta μ σ k γ q + cμ) * s) * Real.exp (-cμ * s)) *
                ((v₁ (q - 1) (T - s) - v₂ (q - 1) (T - s)) +
                 (v₁ (q + 1) (T - s) - v₂ (q + 1) (T - s))) := by rw [hexp_split]
          _ = _ := by ring
      rw [← hval]
      exact hprod.congr (fun r _ => hG_eq r) (hG_eq s)
    have hcont_rhs : ContinuousOn (fun s => η * Real.exp (b q * s) *
        (d (q - 1) s + d (q + 1) s)) (Icc 0 τ) :=
      (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))).mul
        (((hd_cont (q - 1)).add (hd_cont (q + 1))).mono (Icc_subset_Icc le_rfl hτ.2))
    have hftc : ∫ s in (0 : ℝ)..τ, η * Real.exp (b q * s) * (d (q - 1) s + d (q + 1) s) =
        G τ - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ.1
        (fun s hs => (hG_deriv s ⟨hs.1, le_trans hs.2 hτ.2⟩).continuousWithinAt.mono
          (Icc_subset_Icc le_rfl hτ.2))
        (fun s hs => ((hG_deriv s ⟨hs.1.le, le_trans hs.2.le hτ.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hτ.2))).hasDerivWithinAt)
        (hcont_rhs.intervalIntegrable_of_Icc hτ.1)
    have hG0 : G 0 = 0 := by simp [G, d, hv₁.terminal q, hv₂.terminal q]
    rw [hG0, sub_zero] at hftc
    have hmul := congrArg (fun x => Real.exp (-b q * τ) * x) hftc
    simp only [G, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      one_mul] at hmul
    rw [← hmul, ← intervalIntegral.integral_const_mul]
    rw [show η * ∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) * (d (q - 1) s + d (q + 1) s) =
        ∫ s in (0 : ℝ)..τ, η * (Real.exp (-b q * (τ - s)) * (d (q - 1) s + d (q + 1) s)) by
        rw [intervalIntegral.integral_const_mul]]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have : Real.exp (-b q * τ) * Real.exp (b q * s) = Real.exp (-b q * (τ - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = η * ((Real.exp (-b q * τ) * Real.exp (b q * s)) * (d (q - 1) s + d (q + 1) s)) := by
          ring
      _ = _ := by rw [this]
  set M := max 0 (B₁ + B₂)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hd_ind : ∀ n q, ∀ τ ∈ Icc 0 T, |d q τ| ≤ M * ((2 * η * τ) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro q τ hτ
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      simp only [d, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-cμ * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcμ) hτ.1)
      have h1 := hB₁ q (T - τ) (hmap hτ)
      have h2 := hB₂ q (T - τ) (hmap hτ)
      have habs : |v₁ q (T - τ) - v₂ q (T - τ)| ≤ B₁ + B₂ := by
        calc |v₁ q (T - τ) - v₂ q (T - τ)|
            ≤ |v₁ q (T - τ)| + |v₂ q (T - τ)| := abs_sub _ _
          _ ≤ B₁ + B₂ := add_le_add h1 h2
      calc Real.exp (-cμ * τ) * |v₁ q (T - τ) - v₂ q (T - τ)|
          ≤ 1 * (B₁ + B₂) := mul_le_mul hexp_le habs (abs_nonneg _) zero_le_one
        _ ≤ M := by rw [one_mul]; exact le_max_right _ _
    | succ n ih =>
      intro q τ hτ
      rw [hd_duh q τ hτ, abs_mul, abs_of_pos hη]
      have hint_f : IntervalIntegrable (fun s => |Real.exp (-b q * (τ - s)) *
          (d (q - 1) s + d (q + 1) s)|) volume 0 τ :=
        (((Continuous.continuousOn (by fun_prop)).mul
          (((hd_cont (q - 1)).add (hd_cont (q + 1))).mono
            (Icc_subset_Icc le_rfl hτ.2))).abs).intervalIntegrable_of_Icc hτ.1
      have hint_g : IntervalIntegrable (fun s => 2 * M *
          ((2 * η * s) ^ n / (n.factorial : ℝ))) volume 0 τ :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hτ.1
      calc η * |∫ s in (0 : ℝ)..τ, Real.exp (-b q * (τ - s)) * (d (q - 1) s + d (q + 1) s)|
          ≤ η * ∫ s in (0 : ℝ)..τ, |Real.exp (-b q * (τ - s)) *
              (d (q - 1) s + d (q + 1) s)| :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.abs_integral_le_integral_abs hτ.1) hη.le
        _ ≤ η * ∫ s in (0 : ℝ)..τ, 2 * M * ((2 * η * s) ^ n / (n.factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on hτ.1 hint_f hint_g (fun s hs => ?_)) hη.le
            have hsT : s ∈ Icc 0 T := ⟨hs.1, le_trans hs.2 hτ.2⟩
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp_le : Real.exp (-b q * (τ - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (hb q)) (sub_nonneg.mpr hs.2))
            calc Real.exp (-b q * (τ - s)) * |d (q - 1) s + d (q + 1) s|
                ≤ 1 * |d (q - 1) s + d (q + 1) s| :=
                  mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
              _ ≤ |d (q - 1) s| + |d (q + 1) s| := by rw [one_mul]; exact abs_add_le _ _
              _ ≤ 2 * M * ((2 * η * s) ^ n / (n.factorial : ℝ)) := by
                  linarith [ih (q - 1) s hsT, ih (q + 1) s hsT]
        _ = M * ((2 * η) * ∫ s in (0 : ℝ)..τ, (2 * η * s) ^ n / (n.factorial : ℝ)) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ = M * ((2 * η * τ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            rw [integral_pow_div_factorial (by linarith : 0 < 2 * η) τ n]
            have h2η : 2 * η ≠ 0 := by linarith
            field_simp
  intro q t ht
  have hτ : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlim : Tendsto (fun n : ℕ => M * ((2 * η * (T - t)) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (2 * η * (T - t))).tendsto_atTop_zero.const_mul M
  have hzero : |d q (T - t)| = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall (fun n => hd_ind n q (T - t) hτ)))
      (abs_nonneg _)
  have hd_zero : d q (T - t) = 0 := abs_eq_zero.mp hzero
  have : Real.exp (-cμ * (T - t)) * (v₁ q t - v₂ q t) = 0 := by
    simpa [d] using hd_zero
  have := (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
  linarith

/-- **Existence and uniqueness of the bounded positive solution** to the unconstrained
Avellaneda–Stoikov / GLFT infinite tridiagonal linear ODE system on `ℤ × [0, T]`. -/
theorem exists_unique_bounded_isASODESolution
    {μ σ A k γ T : ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (hT : 0 ≤ T) :
    ∃ v : ℤ → ℝ → ℝ,
      IsASODESolution μ σ A k γ T v ∧
      (∃ B : ℝ, ∀ q : ℤ, ∀ t ∈ Icc 0 T, |v q t| ≤ B) ∧
      (∀ v' : ℤ → ℝ → ℝ,
        IsASODESolution μ σ A k γ T v' →
        (∃ B' : ℝ, ∀ q : ℤ, ∀ t ∈ Icc 0 T, |v' q t| ≤ B') →
        ∀ q : ℤ, ∀ t ∈ Icc 0 T, v' q t = v q t) := by
  set cμ := shiftConst μ σ k γ
  set η := eta A k γ
  have hcμ : 0 ≤ cμ := shiftConst_nonneg hσ hk hγ
  have hη : 0 < η := eta_pos hA hk hγ
  set b : ℤ → ℝ := fun q => beta μ σ k γ q + cμ
  have hb : ∀ q, 0 ≤ b q := fun q => shifted_beta_nonneg hσ hk hγ q
  obtain ⟨w, hlow, hup, hinit, hcont, hderiv⟩ := exists_shifted_solution hb hη hT
  set v : ℤ → ℝ → ℝ := fun q t => Real.exp (cμ * (T - t)) * w q (T - t)
  have hsol : IsASODESolution μ σ A k γ T v := by
    refine ⟨?_, ?_, ?_⟩
    · intro q t ht
      have hτ : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le (Real.exp_pos _) (hlow q (T - t) hτ))
    · intro q; simp [v, hinit q]
    · intro q t ht
      have hmap : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := by
        intro s hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hsub : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) t :=
        hasDerivWithinAt_const_sub_id T (Icc 0 T) t
      have hw_comp : HasDerivWithinAt (fun s => w q (T - s))
          (-(-b q * w q (T - t) + η * (w (q - 1) (T - t) + w (q + 1) (T - t)))) (Icc 0 T) t := by
        have hc' := (hderiv q (T - t) (hmap ht)).comp t hsub hmap
        simpa only [Function.comp_def, mul_neg_one] using hc'
      have hexp : HasDerivWithinAt (fun s => Real.exp (cμ * (T - s)))
          (-cμ * Real.exp (cμ * (T - t))) (Icc 0 T) t := by
        have hlin : HasDerivWithinAt (fun s : ℝ => cμ * (T - s)) (-cμ) (Icc 0 T) t := by
          simpa using hsub.const_mul cμ
        simpa [mul_comm] using hlin.exp
      convert hexp.mul hw_comp using 1
      simp only [v, b]; ring
  have hbd : ∃ B : ℝ, ∀ q : ℤ, ∀ t ∈ Icc 0 T, |v q t| ≤ B := by
    refine ⟨Real.exp ((cμ + 2 * η) * T), fun q t ht => ?_⟩
    have hτ : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hnn : 0 ≤ w q (T - t) := le_trans (Real.exp_pos _).le (hlow q (T - t) hτ)
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    calc Real.exp (cμ * (T - t)) * w q (T - t)
        ≤ Real.exp (cμ * (T - t)) * Real.exp (2 * η * (T - t)) :=
          mul_le_mul_of_nonneg_left (hup q (T - t) hτ) (Real.exp_pos _).le
      _ = Real.exp ((cμ + 2 * η) * (T - t)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((cμ + 2 * η) * T) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.1, hcμ, hη])
  refine ⟨v, hsol, hbd, fun v' hv' hbd' => ?_⟩
  exact unique_bounded_isASODESolution hσ hA hk hγ hT hv' hsol hbd' hbd

/-! ### Final combined theorem -/

/-- **Main Theorem (GLFT 2013 / Avellaneda–Stoikov 2008 without inventory limits):**
For all `μ ∈ ℝ`, `σ > 0`, `A > 0`, `k > 0`, `γ > 0`, and `T > 0`:
1. There exists a **unique** bounded strictly positive `C¹` solution `v : ℤ → ℝ → ℝ`
   of the unconstrained infinite tridiagonal linear ODE system
   `v'_q(t) = ((k/2) γ σ² q² - k μ q) v_q(t) - A (1 + γ/k)^(-(1+k/γ)) (v_{q-1}(t) + v_{q+1}(t))`,
   `v_q(T) = 1`.
2. For **every** strictly positive solution `v` of this ODE system (and in particular for
   the unique bounded solution), the exact HJB candidate quote pair `(δ^{b*}, δ^{a*})` is
   **not** bounded from below on `[t₀, T] × ℤ` for any `t₀ ∈ [0, T)` (and in particular
   not on `[0, T] × ℤ`). Hence the quotes do **not** lie in the GLFT admissible class `𝒜`
   of predictable processes bounded from below. -/
theorem avellaneda_stoikov_unbounded_nonadmissibility
    {μ σ A k γ T : ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (hT : 0 < T) :
    (∃ v : ℤ → ℝ → ℝ,
      IsASODESolution μ σ A k γ T v ∧
      (∃ B : ℝ, ∀ q : ℤ, ∀ t ∈ Icc 0 T, |v q t| ≤ B) ∧
      (∀ v' : ℤ → ℝ → ℝ,
        IsASODESolution μ σ A k γ T v' →
        (∃ B' : ℝ, ∀ q : ℤ, ∀ t ∈ Icc 0 T, |v' q t| ≤ B') →
        ∀ q : ℤ, ∀ t ∈ Icc 0 T, v' q t = v q t)) ∧
    (∀ v : ℤ → ℝ → ℝ,
      IsASODESolution μ σ A k γ T v →
      ∀ t₀ ∈ Ico 0 T, ¬ QuotesBoundedBelow v k γ t₀ T) :=
  ⟨exists_unique_bounded_isASODESolution hσ hA hk hγ hT.le,
   fun _ hv _ ht₀ => not_quotesBoundedBelow_of_isASODESolution hσ hA hk hγ ht₀ hv⟩

/-! ### Part 4: Process-level violation on a set of positive `dt × dP` measure

This section models the controlled pure-jump inventory process directly via the standard
point-process likelihood density for the event that the inventory starts at `q₀ : ℤ`,
receives exactly `n = |q - q₀|` fills on the side leading from `q₀` to `q` at strictly
increasing jump times `τ : Fin n → ℝ` in `(0, t₁)`, zero fills on the opposite side, and
no further fills on `[τ(n-1), T]`.

Model definitions:
- `lambda_b`, `lambda_a`: optimal bid and ask fill intensities `A exp(-k δ*(t, q))`.
- `totalRate`: total fill intensity `lambda_b + lambda_a`.
- `dirRate`: active-side intensity (`lambda_b` if `dir = 1`, `lambda_a` otherwise).
- `invPathLeft`: predictable (left-continuous) inventory path `q_{t-}` given jump times `τ`.
- `pathDensity`: Radon–Nikodym density of the `n`-fill cylinder with respect to Lebesgue
  measure on the simplex of jump times: product of active intensities at jump times times
  `exp(-∫_0^T totalRate(t, q_{t-}) dt)`.
- `simplexBox`: an explicit open hyper-rectangle inside the open simplex
  `{τ : Fin n → ℝ | 0 < τ 0 < ... < τ (n-1) < t₁}`.
- `pathMeasure`: the resulting cylinder probability measure `∫⁻_S pathDensity(τ) dτ`.

We prove that for **every** initial inventory `q₀ : ℤ`, **every** strictly positive solution
`v`, and **every** lower bound `M : ℝ`, there exist a target state `q : ℤ`, a non-empty
open interval `(t₁, t₂) ⊆ (0, T)`, and `n = |q - q₀|` such that:
1. For every `(t, τ) ∈ (t₁, t₂) × simplexBox n t₁`, the left-continuous inventory equals `q`
   and the feedback quote process satisfies `δ^{b*}(t, q_{t-}) < M ∨ δ^{a*}(t, q_{t-}) < M`.
2. Both `volume (Ioo t₁ t₂)` and `pathMeasure ... (simplexBox n t₁)` are strictly positive,
   hence the `dt × dP` product measure of the violation set is strictly positive.
-/

/-- Optimal bid fill intensity `λ^{b*}(t, q) = A exp(-k δ^{b*}(t, q))`. -/
def lambda_b (A : ℝ) (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) : ℝ :=
  A * Real.exp (-k * delta_b v k γ t q)

/-- Optimal ask fill intensity `λ^{a*}(t, q) = A exp(-k δ^{a*}(t, q))`. -/
def lambda_a (A : ℝ) (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) : ℝ :=
  A * Real.exp (-k * delta_a v k γ t q)

/-- Total fill intensity `λ^{b*}(t, q) + λ^{a*}(t, q)`. -/
def totalRate (A : ℝ) (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) : ℝ :=
  lambda_b A v k γ t q + lambda_a A v k γ t q

/-- Active-side fill intensity when moving in direction `dir` (`1` = buy fills, `-1` = sell fills). -/
def dirRate (A : ℝ) (v : ℤ → ℝ → ℝ) (k γ : ℝ) (dir : ℤ) (t : ℝ) (q : ℤ) : ℝ :=
  if dir = 1 then lambda_b A v k γ t q else lambda_a A v k γ t q

/-- Left-continuous (predictable) inventory path `q_{t-}` starting at `q₀` with `n` fills
in direction `dir` at jump times `τ : Fin n → ℝ`. -/
def invPathLeft (q₀ dir : ℤ) {n : ℕ} (τ : Fin n → ℝ) (t : ℝ) : ℤ :=
  q₀ + dir * ((Finset.univ.filter (fun i : Fin n => τ i < t)).card : ℤ)

/-- Standard point-process likelihood density (with respect to `n`-dimensional Lebesgue
measure on the simplex of jump times) of the cylinder path with exactly `n` fills on the
`dir` side at times `τ`, zero fills on the opposite side, and no further fills up to `T`. -/
def pathDensity (A : ℝ) (v : ℤ → ℝ → ℝ) (k γ T : ℝ) (q₀ dir : ℤ)
    {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, dirRate A v k γ dir (τ i) (invPathLeft q₀ dir τ (τ i))) *
  Real.exp (-(∫ t in (0 : ℝ)..T, totalRate A v k γ t (invPathLeft q₀ dir τ t)))

/-- Cylinder probability measure induced by `pathDensity` on sets of jump-time vectors. -/
def pathMeasure (A : ℝ) (v : ℤ → ℝ → ℝ) (k γ T : ℝ) (q₀ dir : ℤ)
    {n : ℕ} (S : Set (Fin n → ℝ)) : ENNReal :=
  ∫⁻ τ in S, ENNReal.ofReal (pathDensity A v k γ T q₀ dir τ) ∂volume

/-- Explicit open hyper-rectangle inside the open simplex
`{τ : Fin n → ℝ | 0 < τ 0 < ... < τ (n-1) < t₁}`. -/
def simplexBox (n : ℕ) (t₁ : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i : Fin n =>
    Ioo (((i.val : ℝ) + 1) * t₁ / ((n : ℝ) + 2))
        (((i.val : ℝ) + 2) * t₁ / ((n : ℝ) + 2)))

lemma lambda_b_pos {A : ℝ} (hA : 0 < A) (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) :
    0 < lambda_b A v k γ t q :=
  mul_pos hA (Real.exp_pos _)

lemma lambda_a_pos {A : ℝ} (hA : 0 < A) (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) :
    0 < lambda_a A v k γ t q :=
  mul_pos hA (Real.exp_pos _)

lemma totalRate_pos {A : ℝ} (hA : 0 < A) (v : ℤ → ℝ → ℝ) (k γ t : ℝ) (q : ℤ) :
    0 < totalRate A v k γ t q :=
  add_pos (lambda_b_pos hA v k γ t q) (lambda_a_pos hA v k γ t q)

lemma dirRate_pos {A : ℝ} (hA : 0 < A) (v : ℤ → ℝ → ℝ) (k γ : ℝ) (dir : ℤ) (t : ℝ) (q : ℤ) :
    0 < dirRate A v k γ dir t q := by
  unfold dirRate
  split_ifs
  · exact lambda_b_pos hA v k γ t q
  · exact lambda_a_pos hA v k γ t q

lemma lambda_b_continuousOn {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v) (q : ℤ) :
    ContinuousOn (fun t => lambda_b A v k γ t q) (Icc 0 T) := by
  unfold lambda_b delta_b
  have hlog : ContinuousOn (fun t => Real.log (v q t / v (q + 1) t)) (Icc 0 T) :=
    ContinuousOn.log
      ((hv.continuousOn q).div (hv.continuousOn (q + 1)) (fun t ht => (hv.pos (q + 1) t ht).ne'))
      (fun t ht => (div_pos (hv.pos q t ht) (hv.pos (q + 1) t ht)).ne')
  exact continuousOn_const.mul
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.mul hlog).add continuousOn_const)))

lemma lambda_a_continuousOn {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v) (q : ℤ) :
    ContinuousOn (fun t => lambda_a A v k γ t q) (Icc 0 T) := by
  unfold lambda_a delta_a
  have hlog : ContinuousOn (fun t => Real.log (v q t / v (q - 1) t)) (Icc 0 T) :=
    ContinuousOn.log
      ((hv.continuousOn q).div (hv.continuousOn (q - 1)) (fun t ht => (hv.pos (q - 1) t ht).ne'))
      (fun t ht => (div_pos (hv.pos q t ht) (hv.pos (q - 1) t ht)).ne')
  exact continuousOn_const.mul
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.mul hlog).add continuousOn_const)))

lemma totalRate_continuousOn {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v) (q : ℤ) :
    ContinuousOn (fun t => totalRate A v k γ t q) (Icc 0 T) :=
  (lambda_b_continuousOn hv q).add (lambda_a_continuousOn hv q)

lemma dirRate_continuousOn {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v) (dir q : ℤ) :
    ContinuousOn (fun t => dirRate A v k γ dir t q) (Icc 0 T) := by
  unfold dirRate
  split_ifs
  · exact lambda_b_continuousOn hv q
  · exact lambda_a_continuousOn hv q

lemma simplexBox_mem_bounds {n : ℕ} {t₁ : ℝ} (ht₁ : 0 < t₁) {τ : Fin n → ℝ}
    (hτ : τ ∈ simplexBox n t₁) (i : Fin n) :
    0 < τ i ∧ τ i < t₁ := by
  have hi := hτ i (Set.mem_univ i)
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  constructor
  · have hlo : 0 < ((i.val : ℝ) + 1) * t₁ / ((n : ℝ) + 2) := by positivity
    exact lt_trans hlo hi.1
  · have hhi : ((i.val : ℝ) + 2) * t₁ / ((n : ℝ) + 2) < t₁ := by
      rw [div_lt_iff₀ hden]
      have : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
      nlinarith
    exact lt_trans hi.2 hhi

lemma simplexBox_strictMono {n : ℕ} {t₁ : ℝ} (ht₁ : 0 < t₁) {τ : Fin n → ℝ}
    (hτ : τ ∈ simplexBox n t₁) :
    StrictMono τ := by
  intro i j hij
  have hi := hτ i (Set.mem_univ i)
  have hj := hτ j (Set.mem_univ j)
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hstep : (i.val : ℝ) + 2 ≤ (j.val : ℝ) + 1 := by
    have : i.val + 1 ≤ j.val := hij
    exact_mod_cast (by omega : i.val + 2 ≤ j.val + 1)
  have hmid : ((i.val : ℝ) + 2) * t₁ / ((n : ℝ) + 2) ≤
      ((j.val : ℝ) + 1) * t₁ / ((n : ℝ) + 2) := by
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_right hstep ht₁.le
  exact lt_trans hi.2 (lt_of_le_of_lt hmid hj.1)

lemma simplexBox_volume_pos {n : ℕ} {t₁ : ℝ} (ht₁ : 0 < t₁) :
    0 < volume (simplexBox n t₁) := by
  unfold simplexBox
  rw [MeasureTheory.volume_pi_pi, pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
  rw [Real.volume_Ioo]
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiff : ((i.val : ℝ) + 2) * t₁ / ((n : ℝ) + 2) -
      ((i.val : ℝ) + 1) * t₁ / ((n : ℝ) + 2) = t₁ / ((n : ℝ) + 2) := by
    field_simp; ring
  rw [hdiff]
  exact (ENNReal.ofReal_pos.mpr (div_pos ht₁ hden)).ne'

lemma invPathLeft_eq_target {q₀ dir : ℤ} {n : ℕ} {t₁ t : ℝ} {τ : Fin n → ℝ}
    (ht₁ : 0 < t₁) (ht : t₁ < t) (hτ : τ ∈ simplexBox n t₁) :
    invPathLeft q₀ dir τ t = q₀ + dir * (n : ℤ) := by
  unfold invPathLeft
  have hfilt : Finset.univ.filter (fun i : Fin n => τ i < t) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_trans (simplexBox_mem_bounds ht₁ hτ i).2 ht
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_lt_measurable {n : ℕ} (τ : Fin n → ℝ) :
    Measurable (fun t : ℝ => (Finset.univ.filter (fun i : Fin n => τ i < t)).card) := by
  have heq : (fun t : ℝ => (Finset.univ.filter (fun i : Fin n => τ i < t)).card) =
      (fun t : ℝ => ∑ i : Fin n, if τ i < t then (1 : ℕ) else 0) := by
    ext t
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  exact measurable_const.ite (measurableSet_Ioi (a := τ i)) measurable_const

private lemma totalRate_intervalIntegrable {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hv : IsASODESolution μ σ A k γ T v) (_hA : 0 < A) (hT : 0 ≤ T)
    (q₀ dir : ℤ) {n : ℕ} (τ : Fin n → ℝ) :
    IntervalIntegrable (fun t => totalRate A v k γ t (invPathLeft q₀ dir τ t)) volume 0 T := by
  -- Express as a finite sum over the possible inventory counts j ∈ Fin (n + 1)
  have hsum_eq : ∀ t : ℝ,
      totalRate A v k γ t (invPathLeft q₀ dir τ t) =
      ∑ j : Fin (n + 1),
        (Set.indicator {s : ℝ | (Finset.univ.filter (fun i : Fin n => τ i < s)).card = j.val}
          (fun s => totalRate A v k γ s (q₀ + dir * (j.val : ℤ)))) t := by
    intro t
    have hlt : (Finset.univ.filter (fun i : Fin n => τ i < t)).card < n + 1 := by
      have hle : (Finset.univ.filter (fun i : Fin n => τ i < t)).card ≤ Finset.univ.card :=
        Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    let j₀ : Fin (n + 1) := ⟨(Finset.univ.filter (fun i : Fin n => τ i < t)).card, hlt⟩
    rw [Finset.sum_eq_single j₀]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, j₀, ↓reduceIte, invPathLeft]
    · intro j _ hne
      have hne' : (Finset.univ.filter (fun i : Fin n => τ i < t)).card ≠ j.val := by
        intro h; apply hne; exact Fin.ext h.symm
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hne', ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hint_j : ∀ j : Fin (n + 1),
      IntervalIntegrable
        (Set.indicator {s : ℝ | (Finset.univ.filter (fun i : Fin n => τ i < s)).card = j.val}
          (fun s => totalRate A v k γ s (q₀ + dir * (j.val : ℤ))))
        volume 0 T := by
    intro j
    have hmeas_set : MeasurableSet
        {s : ℝ | (Finset.univ.filter (fun i : Fin n => τ i < s)).card = j.val} :=
      (card_filter_lt_measurable τ) (measurableSet_singleton j.val)
    have hcont_j := totalRate_continuousOn hv (q₀ + dir * (j.val : ℤ))
    have hint_full : IntegrableOn
        (fun s => totalRate A v k γ s (q₀ + dir * (j.val : ℤ))) (Icc 0 T) volume :=
      hcont_j.integrableOn_Icc
    have hint_ind : IntegrableOn
        (Set.indicator {s : ℝ | (Finset.univ.filter (fun i : Fin n => τ i < s)).card = j.val}
          (fun s => totalRate A v k γ s (q₀ + dir * (j.val : ℤ)))) (Icc 0 T) volume :=
      hint_full.indicator hmeas_set
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hint_ind.mono_set Ioc_subset_Icc_self
  have hsum_int : IntervalIntegrable
      (∑ j : Fin (n + 1),
        Set.indicator {s : ℝ | (Finset.univ.filter (fun i : Fin n => τ i < s)).card = j.val}
          (fun s => totalRate A v k γ s (q₀ + dir * (j.val : ℤ)))) volume 0 T :=
    IntervalIntegrable.sum Finset.univ (fun j _ => hint_j j)
  exact hsum_int.congr (fun t _ => by rw [Finset.sum_apply, ← hsum_eq t])

/-- Uniform positive lower bound on `pathDensity` over `simplexBox n t₁`, giving strictly
positive `pathMeasure` for the `n`-fill cylinder. -/
theorem pathMeasure_simplexBox_pos
    {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hA : 0 < A) (hT : 0 < T)
    (hv : IsASODESolution μ σ A k γ T v)
    (q₀ dir : ℤ) (n : ℕ) {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) :
    0 < pathMeasure A v k γ T q₀ dir (simplexBox n t₁) := by
  have hne_Icc : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT.le⟩
  -- Positive lower bound on dirRate over all states q₀ + dir * j (j ≤ n) and t ∈ [0, T]
  have hm_exists : ∀ j : Fin (n + 1),
      ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc 0 T, m ≤ dirRate A v k γ dir t (q₀ + dir * (j.val : ℤ)) := by
    intro j
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc
      (dirRate_continuousOn hv dir (q₀ + dir * (j.val : ℤ)))
    exact ⟨dirRate A v k γ dir t₀ (q₀ + dir * (j.val : ℤ)),
      dirRate_pos hA v k γ dir t₀ _, fun t ht => hmin ht⟩
  choose m hm_pos hm_le using hm_exists
  set m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hm_min_pos : 0 < m_min := by
    rw [Finset.lt_inf'_iff]
    exact fun j _ => hm_pos j
  -- Finite upper bound on totalRate over all states q₀ + dir * j (j ≤ n) and t ∈ [0, T]
  have hR_exists : ∀ j : Fin (n + 1),
      ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 T, totalRate A v k γ t (q₀ + dir * (j.val : ℤ)) ≤ R := by
    intro j
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc
      (totalRate_continuousOn hv (q₀ + dir * (j.val : ℤ)))
    exact ⟨totalRate A v k γ t₀ (q₀ + dir * (j.val : ℤ)),
      (totalRate_pos hA v k γ t₀ _).le, fun t ht => hmax ht⟩
  choose R hR_nn hR_le using hR_exists
  set R_max : ℝ := Finset.univ.sup' Finset.univ_nonempty R
  -- Uniform lower bound c₀ > 0 on pathDensity over simplexBox n t₁
  set c₀ : ℝ := m_min ^ n * Real.exp (-R_max * T)
  have hc₀_pos : 0 < c₀ := mul_pos (pow_pos hm_min_pos n) (Real.exp_pos _)
  have hcard_fin : ∀ (τ : Fin n → ℝ) (t : ℝ),
      (Finset.univ.filter (fun i : Fin n => τ i < t)).card < n + 1 := by
    intro τ t
    have hle : (Finset.univ.filter (fun i : Fin n => τ i < t)).card ≤ Finset.univ.card :=
      Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hdens_ge : ∀ τ ∈ simplexBox n t₁, c₀ ≤ pathDensity A v k γ T q₀ dir τ := by
    intro τ hτ
    unfold pathDensity
    have hprod_ge : m_min ^ n ≤
        ∏ i : Fin n, dirRate A v k γ dir (τ i) (invPathLeft q₀ dir τ (τ i)) := by
      have hfactor : ∀ i : Fin n,
          m_min ≤ dirRate A v k γ dir (τ i) (invPathLeft q₀ dir τ (τ i)) := by
        intro i
        have hbi := simplexBox_mem_bounds ht₁ hτ i
        have ht_cc : τ i ∈ Icc 0 T := ⟨hbi.1.le, (lt_trans hbi.2 ht₁T).le⟩
        let j : Fin (n + 1) :=
          ⟨(Finset.univ.filter (fun i' : Fin n => τ i' < τ i)).card, hcard_fin τ (τ i)⟩
        exact (Finset.inf'_le m (Finset.mem_univ j)).trans (hm_le j (τ i) ht_cc)
      have hprod_ind : ∀ s : Finset (Fin n),
          ∏ _i ∈ s, m_min ≤ ∏ i ∈ s, dirRate A v k γ dir (τ i) (invPathLeft q₀ dir τ (τ i)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (hfactor a) ih (Finset.prod_nonneg (fun _ _ => hm_min_pos.le))
            (le_trans hm_min_pos.le (hfactor a))
      simpa using hprod_ind Finset.univ
    have hint_le : ∫ t in (0 : ℝ)..T, totalRate A v k γ t (invPathLeft q₀ dir τ t) ≤ R_max * T := by
      have hint := totalRate_intervalIntegrable hv hA hT.le q₀ dir τ
      have hle := intervalIntegral.integral_mono_on hT.le hint
        (intervalIntegrable_const (c := R_max)) (fun t ht => by
          let j : Fin (n + 1) :=
            ⟨(Finset.univ.filter (fun i' : Fin n => τ i' < t)).card, hcard_fin τ t⟩
          exact (hR_le j t ht).trans (Finset.le_sup' R (Finset.mem_univ j)))
      simpa [mul_comm] using hle
    have hexp_ge : Real.exp (-R_max * T) ≤
        Real.exp (-(∫ t in (0 : ℝ)..T, totalRate A v k γ t (invPathLeft q₀ dir τ t))) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hprod_ge hexp_ge (Real.exp_pos _).le
      (Finset.prod_nonneg (fun i _ => (dirRate_pos hA v k γ dir (τ i) _).le))
  -- Lower-bound the Lebesgue integral over simplexBox n t₁ by c₀ * volume (simplexBox n t₁)
  have hle_lint : ENNReal.ofReal c₀ * volume (simplexBox n t₁) ≤
      pathMeasure A v k γ T q₀ dir (simplexBox n t₁) := by
    unfold pathMeasure
    have hconst : ∫⁻ _τ in simplexBox n t₁, ENNReal.ofReal c₀ ∂volume =
        ENNReal.ofReal c₀ * volume (simplexBox n t₁) := by
      rw [MeasureTheory.setLIntegral_const]
    rw [← hconst]
    exact MeasureTheory.setLIntegral_mono_ae'
      (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))
      (Eventually.of_forall (fun τ hτ => ENNReal.ofReal_le_ofReal (hdens_ge τ hτ)))
  have hpos_lhs : 0 < ENNReal.ofReal c₀ * volume (simplexBox n t₁) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' (simplexBox_volume_pos ht₁).ne'
  exact lt_of_lt_of_le hpos_lhs hle_lint

/-- **Process-level non-admissibility theorem:** For every initial inventory `q₀ ∈ ℤ`,
every strictly positive solution `v` of the unconstrained infinite tridiagonal ODE system,
and every candidate lower bound `M ∈ ℝ`, there exist a target inventory `q ∈ ℤ`, a non-empty
open interval `(t₁, t₂) ⊆ (0, T)`, and jump count `n = |q - q₀|` (direction `dir ∈ {1, -1}`)
such that:
1. On the cylinder event `simplexBox n t₁` (strictly ordered jump times in `(0, t₁)`),
   the predictable inventory path satisfies `invPathLeft q₀ dir τ t = q` for all `t ∈ (t₁, t₂)`.
2. For every `(t, τ) ∈ (t₁, t₂) × simplexBox n t₁`, the feedback quote process satisfies
   `δ^{b*}(t, q_{t-}) < M ∨ δ^{a*}(t, q_{t-}) < M`.
3. The `dt × dP` product measure `volume (Ioo t₁ t₂) * pathMeasure ... (simplexBox n t₁)`
   is strictly positive. -/
theorem exists_positive_measure_quote_process_below
    {μ σ A k γ T : ℝ} {v : ℤ → ℝ → ℝ}
    (hσ : 0 < σ) (hA : 0 < A) (hk : 0 < k) (hγ : 0 < γ) (hT : 0 < T)
    (hv : IsASODESolution μ σ A k γ T v) (q₀ : ℤ) (M : ℝ) :
    ∃ (q dir : ℤ) (n : ℕ) (t₁ t₂ : ℝ),
      0 < t₁ ∧ t₁ < t₂ ∧ t₂ < T ∧
      q = q₀ + dir * (n : ℤ) ∧
      (∀ τ ∈ simplexBox n t₁, ∀ t ∈ Ioo t₁ t₂,
        invPathLeft q₀ dir τ t = q ∧
        (delta_b v k γ t (invPathLeft q₀ dir τ t) < M ∨
         delta_a v k γ t (invPathLeft q₀ dir τ t) < M)) ∧
      0 < volume (Ioo t₁ t₂) * pathMeasure A v k γ T q₀ dir (simplexBox n t₁) := by
  obtain ⟨q, t₁, t₂, ht₁_pos, ht₁t₂, ht₂T, hbelow⟩ :=
    exists_open_interval_below hσ hA hk hγ hT hv M
  set dir : ℤ := if q₀ ≤ q then 1 else -1
  set n : ℕ := (q - q₀).natAbs
  have hq_eq : q = q₀ + dir * (n : ℤ) := by
    simp only [dir, n]
    split_ifs with h
    · omega
    · omega
  refine ⟨q, dir, n, t₁, t₂, ht₁_pos, ht₁t₂, ht₂T, hq_eq, ?_, ?_⟩
  · intro τ hτ t ht
    have hinv : invPathLeft q₀ dir τ t = q := by
      rw [invPathLeft_eq_target ht₁_pos ht.1 hτ, ← hq_eq]
    exact ⟨hinv, by rw [hinv]; exact hbelow t ht⟩
  · have hvol_Ioo : 0 < volume (Ioo t₁ t₂) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₁t₂)
    have hpm : 0 < pathMeasure A v k γ T q₀ dir (simplexBox n t₁) :=
      pathMeasure_simplexBox_pos hA hT hv q₀ dir n ht₁_pos (lt_trans ht₁t₂ ht₂T)
    exact ENNReal.mul_pos hvol_Ioo.ne' hpm.ne'

end GLFTAdmissibility

#print axioms GLFTAdmissibility.hamiltonian_eq_optimal
#print axioms GLFTAdmissibility.hamiltonian_le_optimal
#print axioms GLFTAdmissibility.exists_open_interval_below
#print axioms GLFTAdmissibility.avellaneda_stoikov_unbounded_nonadmissibility
#print axioms GLFTAdmissibility.pathMeasure_simplexBox_pos
#print axioms GLFTAdmissibility.exists_positive_measure_quote_process_below
