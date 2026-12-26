import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

open Finset

namespace CFMM

variable {ι : Type} [Fintype ι]

/-- Trades that a constant-function market maker with potential `φ` accepts at reserves `q`:
those that leave the potential unchanged. -/
def ValTrades (φ : (ι → ℝ) → ℝ) (q : ι → ℝ) : Set (ι → ℝ) := {r | φ (q + r) = φ q}

/-- The sum of all reserves, plus the reserve of asset `i` once more. -/
def A (i : ι) (q : ι → ℝ) : ℝ := q i + ∑ k, q k

/-- The potential of the example: the lesser of `q i + ∑ q` and `(∑ q)^3`. -/
noncomputable def pot (i : ι) (q : ι → ℝ) : ℝ := min (A i q) ((∑ k, q k) ^ 3)

lemma cube_strictMono : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow (by decide)

/-- Strictly larger reserves (`q ≤ q'`, `q ≠ q'`) give a strictly larger potential. -/
lemma pot_increasing (i : ι) : StrictMono (pot i) := by
  intro q q' h
  have hs : ∑ k, q k < ∑ k, q' k := Finset.sum_lt_sum (fun k _ => h.le k)
    (by obtain ⟨_, k, hk⟩ := Pi.lt_def.1 h; exact ⟨k, mem_univ k, hk⟩)
  exact min_lt_min (add_lt_add_of_le_of_lt (h.le i) hs) (cube_strictMono hs)

lemma pot_continuous (i : ι) : Continuous (pot i) := by
  unfold pot A; fun_prop

lemma pot_quasiconcave (i : ι) : QuasiconcaveOn ℝ Set.univ (pot i) := by
  intro c x hx y hy a b ha hb hab
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  refine ⟨trivial, ?_⟩
  simp only [pot, le_min_iff] at hx hy ⊢
  have hsum : ∑ k, (a • x + b • y) k = a * ∑ k, x k + b * ∑ k, y k := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · have : A i (a • x + b • y) = a * A i x + b * A i y := by
      unfold A; rw [hsum]; simp; ring
    rw [this]
    calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
  · rw [hsum]
    rcases le_total (∑ k, x k) (∑ k, y k) with h | h
    · refine hx.2.trans (cube_strictMono.monotone ?_)
      calc ∑ k, x k = a * ∑ k, x k + b * ∑ k, x k := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := by gcongr
    · refine hy.2.trans (cube_strictMono.monotone ?_)
      calc ∑ k, y k = a * ∑ k, y k + b * ∑ k, y k := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := by gcongr

variable [DecidableEq ι]

/-- Reserves `u` of asset `i`, `v` of asset `j`, nothing else. -/
def pt (i j : ι) (u v : ℝ) : ι → ℝ := Pi.single i u + Pi.single j v

lemma pot_pt {i j : ι} (hij : i ≠ j) (u v : ℝ) :
    pot i (pt i j u v) = min (u + (u + v)) ((u + v) ^ 3) := by
  have h1 : pt i j u v i = u := by simp [pt, hij]
  have h2 : ∑ k, pt i j u v k = u + v := by simp [pt, Finset.sum_add_distrib]
  simp only [pot, A, h1, h2]

/-- **No increasing potential of the same market maker is concave.** -/
theorem no_concave_potential {i j : ι} (hij : i ≠ j) (ψ : (ι → ℝ) → ℝ) (hψ : StrictMono ψ)
    (hsame : ∀ q, ValTrades ψ q = ValTrades (pot i) q) : ¬ ConcaveOn ℝ Set.univ ψ := by
  intro hc
  have hlev : ∀ q q', pot i q = pot i q' → ψ q = ψ q' := by
    intro q q' h
    have h1 : q - q' ∈ ValTrades (pot i) q' := by
      change pot i (q' + (q - q')) = _; rw [add_sub_cancel]; exact h
    rw [← hsame q'] at h1
    have h2 : ψ (q' + (q - q')) = ψ q' := h1
    rwa [add_sub_cancel] at h2
  -- a line on which the potential is `u`, and a line on which it is `t^3`
  let P : ℝ → ι → ℝ := fun u => pt i j (-2 + u) (4 - u)
  let Q : ℝ → ι → ℝ := fun t => pt i j 10 (t - 10)
  have hPQ : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → ψ (P (t ^ 3)) = ψ (Q t) := by
    intro t h1 h2
    apply hlev
    have h3 : t ^ 3 ≤ 1 := by simpa using cube_strictMono.monotone h2
    simp only [P, Q]
    rw [pot_pt hij, pot_pt hij, min_eq_left (by linarith [h3]), min_eq_right (by linarith [h3])]
    ring
  have hQmono : ψ (Q 0) < ψ (Q 1) := by
    apply hψ
    refine Pi.lt_def.2 ⟨fun k => ?_, j, ?_⟩
    · by_cases hk : k = j
      · subst hk; simp [Q, pt]
      · simp [Q, pt, hk]
    · simp [Q, pt]
  have hM : ψ (P (-1)) < ψ (P 0) := by
    have e1 := hPQ (-1) le_rfl (by norm_num)
    have e0 := hPQ 0 (by norm_num) (by norm_num)
    have : Q (-1) < Q 0 := by
      refine Pi.lt_def.2 ⟨fun k => ?_, j, ?_⟩
      · simp only [Q, pt, Pi.add_apply]
        refine add_le_add le_rfl ?_
        by_cases hk : k = j
        · subst hk; norm_num
        · simp [hk]
      · simp only [Q, pt, Pi.add_apply]
        refine add_lt_add_of_le_of_lt le_rfl ?_
        norm_num
    have := hψ this
    norm_num at e1 e0
    rw [e1, e0]; exact this
  set m := ψ (Q 1) - ψ (Q 0) with hm
  set N := ψ (P 0) - ψ (P (-1)) with hN
  have hm0 : 0 < m := sub_pos.2 hQmono
  have hN0 : 0 < N := sub_pos.2 hM
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → t * m ≤ t ^ 3 * N := by
    intro t h0 h1
    have h1t : 0 < 1 + t := by linarith
    have hQ := hc.2 (Set.mem_univ (Q (-t))) (Set.mem_univ (Q 1))
      (show 0 ≤ 1 / (1 + t) by positivity) (show 0 ≤ t / (1 + t) by positivity)
      (by field_simp)
    have eQ : (1 / (1 + t)) • Q (-t) + (t / (1 + t)) • Q 1 = Q 0 := by
      funext k
      simp only [Q, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> field_simp <;> ring
    rw [eQ] at hQ
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have ht3' : t ^ 3 ≤ 1 := pow_le_one₀ h0.le h1
    have hP := hc.2 (Set.mem_univ (P 0)) (Set.mem_univ (P (-1)))
      (show 0 ≤ 1 - t ^ 3 by linarith) ht3 (by ring)
    have eP : (1 - t ^ 3) • P 0 + (t ^ 3) • P (-1) = P ((-t) ^ 3) := by
      funext k
      simp only [P, pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> ring
    rw [eP, hPQ (-t) (by linarith) (by linarith)] at hP
    have e0 := hPQ 0 (by norm_num) (by norm_num)
    norm_num at e0
    simp only [smul_eq_mul] at hQ hP
    have hQ' : ψ (Q (-t)) + t * ψ (Q 1) ≤ (1 + t) * ψ (Q 0) := by
      have := mul_le_mul_of_nonneg_left hQ h1t.le
      have e : (1 + t) * (1 / (1 + t) * ψ (Q (-t)) + t / (1 + t) * ψ (Q 1))
          = ψ (Q (-t)) + t * ψ (Q 1) := by field_simp
      linarith
    rw [hm, hN]
    rw [e0] at hP ⊢
    nlinarith
  have ht0 : 0 < m / (m + N) := by positivity
  have ht1 : m / (m + N) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h := key _ ht0 ht1
  set t := m / (m + N) with ht
  have e : t * (m + N) = m := div_mul_cancel₀ _ (by positivity)
  have h2 : m ≤ t ^ 2 * N := by
    have : t * m ≤ t * (t ^ 2 * N) := by linarith [h, show t * (t ^ 2 * N) = t ^ 3 * N by ring]
    exact le_of_mul_le_mul_left this ht0
  have h3 : t ^ 2 * N ≤ t * N := by
    apply mul_le_mul_of_nonneg_right _ hN0.le
    nlinarith
  nlinarith [mul_pos ht0 hm0]

/-- **The conjecture of Frongillo, Papireddygari and Waggoner holds**, for every number of
assets from two on (`ι` is the finite set of assets). There is a potential that is increasing,
continuous and quasiconcave on the whole space, so that
(1) no strictly increasing transformation of it is concave, and
(2) no increasing potential at all that accepts the same trades at all reserves is concave. -/
theorem exists_not_concavifiable [Nontrivial ι] :
    ∃ φ : (ι → ℝ) → ℝ, StrictMono φ ∧ Continuous φ ∧ QuasiconcaveOn ℝ Set.univ φ ∧
      (∀ g : ℝ → ℝ, StrictMono g → ¬ ConcaveOn ℝ Set.univ (g ∘ φ)) ∧
      (∀ ψ : (ι → ℝ) → ℝ, StrictMono ψ → (∀ q, ValTrades ψ q = ValTrades φ q) →
        ¬ ConcaveOn ℝ Set.univ ψ) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine ⟨pot i, pot_increasing i, pot_continuous i, pot_quasiconcave i, fun g hg => ?_,
    no_concave_potential hij⟩
  refine no_concave_potential hij _ (hg.comp (pot_increasing i)) fun q => ?_
  ext r
  exact hg.injective.eq_iff

end CFMM

#print axioms CFMM.exists_not_concavifiable
