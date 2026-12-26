import Mathlib

/-!
Learning in generations of agents: the slowest position gains at most 2 - 1/K signals per generation.

Question of Dasaratha and He, Aggregative Efficiency of Bayesian Learning in Networks, arXiv 1911.10116v11, p. 15:
"An unresolved question is whether asymmetric observation sets could let all agents aggregate more than two
signals per generation." Answer: no, for every number K of positions and all observation sets.

Every private log-signal is normalised to mean 1 and variance 1 in state 1; the first generation is number 0.
The results are at the end: `exists_process`, `slowest_position`, `slowest_position_liminf`,
`not_all_more_than_two`, `complete_network_attains`. The proof on paper is PROOF.md, Part A.
-/

namespace TwoSignals

section Analytic
open Finset

/-- The shift factor z(t): the product over t₁ < s ≤ t of 1 - (1 - 1/K) / m(s). -/
noncomputable def zfac (K t₁ : ℕ) (m : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Ioc t₁ t, (1 - (1 - 1 / (K : ℝ)) / m s)

/-- A1. -/
theorem a1_lower (θ s : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hs : 1 ≤ s) :
    (1 - 1 / s) ^ θ ≤ 1 - θ / s := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hp : 0 ≤ 1 - 1 / s := by
    have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs
    linarith
  have h := Real.geom_mean_le_arith_mean2_weighted h0 (by linarith : 0 ≤ 1 - θ)
    hp (by norm_num : (0 : ℝ) ≤ 1) (by ring : θ + (1 - θ) = 1)
  rw [Real.one_rpow, mul_one] at h
  calc (1 - 1 / s) ^ θ ≤ θ * (1 - 1 / s) + (1 - θ) * 1 := h
    _ = 1 - θ / s := by ring

/-- A2. -/
theorem a2_upper (ε s : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hs : 0 ≤ s) :
    1 - ε / (s + 1) ≤ ((s + 1) / (s + 2)) ^ ε := by
  have hs1 : 0 < s + 1 := by linarith
  have hs2 : 0 < s + 2 := by linarith
  have hp : 0 ≤ (s + 2) / (s + 1) := div_nonneg hs2.le hs1.le
  have h := Real.geom_mean_le_arith_mean2_weighted h0 (by linarith : 0 ≤ 1 - ε)
    hp (by norm_num : (0 : ℝ) ≤ 1) (by ring : ε + (1 - ε) = 1)
  rw [Real.one_rpow, mul_one] at h
  have h_up : ((s + 2) / (s + 1)) ^ ε ≤ 1 + ε / (s + 1) := by
    calc ((s + 2) / (s + 1)) ^ ε ≤ ε * ((s + 2) / (s + 1)) + (1 - ε) * 1 := h
      _ = 1 + ε / (s + 1) := by field_simp; ring
  have hpos_eps : 0 < 1 + ε / (s + 1) := by positivity
  have hpow_pos : 0 < ((s + 2) / (s + 1)) ^ ε := Real.rpow_pos_of_pos (div_pos hs2 hs1) ε
  have h_inv : (1 + ε / (s + 1))⁻¹ ≤ (((s + 2) / (s + 1)) ^ ε)⁻¹ :=
    inv_anti₀ hpow_pos h_up
  have h_eq : (((s + 2) / (s + 1)) ^ ε)⁻¹ = ((s + 1) / (s + 2)) ^ ε := by
    rw [← Real.inv_rpow hp, inv_div]
  have h_lhs : 1 - ε / (s + 1) ≤ (1 + ε / (s + 1))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos_eps]
    nlinarith [sq_nonneg (ε / (s + 1))]
  linarith

/-- A3. -/
theorem a3_sum (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (T : ℕ) :
    ∑ s ∈ Ico 1 T, (s : ℝ) ^ (-θ) ≤ (T : ℝ) ^ (1 - θ) / (1 - θ) := by
  have h1θ : 0 < 1 - θ := by linarith
  have h1θ_le : 1 - θ ≤ 1 := by linarith
  have hcc : ∀ n : ℕ, ∑ s ∈ Icc 1 n, (s : ℝ) ^ (-θ) ≤ (n : ℝ) ^ (1 - θ) / (1 - θ) := by
    intro n
    induction n with
    | zero =>
      simp [Real.zero_rpow h1θ.ne']
    | succ n ih =>
      have hins : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : n + 1 ∉ Icc 1 n := by simp
      rw [hins, sum_insert hnot]
      have hstep : ((n + 1 : ℕ) : ℝ) ^ (-θ) ≤
          (((n + 1 : ℕ) : ℝ) ^ (1 - θ) - (n : ℝ) ^ (1 - θ)) / (1 - θ) := by
        by_cases hn : n = 0
        · subst hn
          simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow,
            Real.zero_rpow h1θ.ne', sub_zero]
          rw [le_div_iff₀ h1θ]
          linarith
        · have hs1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          have hspos : (0 : ℝ) < (n + 1 : ℕ) := lt_of_lt_of_le one_pos hs1
          have ha1 := a1_lower (1 - θ) ((n + 1 : ℕ) : ℝ) h1θ.le h1θ_le hs1
          have hpowpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (1 - θ) := Real.rpow_pos_of_pos hspos _
          have hmul := mul_le_mul_of_nonneg_left ha1 hpowpos.le
          have hlhs : ((n + 1 : ℕ) : ℝ) ^ (1 - θ) * (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (1 - θ) =
              (n : ℝ) ^ (1 - θ) := by
            rw [← Real.mul_rpow hspos.le (by
              have : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hspos]; exact hs1
              linarith)]
            congr 1
            push_cast
            field_simp
            ring
          have hrhs : ((n + 1 : ℕ) : ℝ) ^ (1 - θ) * (1 - (1 - θ) / ((n + 1 : ℕ) : ℝ)) =
              ((n + 1 : ℕ) : ℝ) ^ (1 - θ) - (1 - θ) * ((n + 1 : ℕ) : ℝ) ^ (-θ) := by
            rw [mul_sub, mul_one]
            congr 1
            calc ((n + 1 : ℕ) : ℝ) ^ (1 - θ) * ((1 - θ) / ((n + 1 : ℕ) : ℝ))
                = (1 - θ) * (((n + 1 : ℕ) : ℝ) ^ (1 - θ) / ((n + 1 : ℕ) : ℝ) ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
              _ = (1 - θ) * ((n + 1 : ℕ) : ℝ) ^ ((1 - θ) - 1) := by
                  rw [← Real.rpow_sub hspos]
              _ = (1 - θ) * ((n + 1 : ℕ) : ℝ) ^ (-θ) := by congr 2; ring
          rw [hlhs, hrhs] at hmul
          rw [le_div_iff₀ h1θ]
          linarith
      rw [sub_div] at hstep
      push_cast at hstep ⊢
      linarith
  have hsub : Ico 1 T ⊆ Icc 1 T := fun x hx => by simp only [mem_Ico, mem_Icc] at hx ⊢; omega
  calc ∑ s ∈ Ico 1 T, (s : ℝ) ^ (-θ)
      ≤ ∑ s ∈ Icc 1 T, (s : ℝ) ^ (-θ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => Real.rpow_nonneg (Nat.cast_nonneg s) _)
    _ ≤ (T : ℝ) ^ (1 - θ) / (1 - θ) := hcc T

/-- A4. -/
theorem a4_step (ε c x y : ℝ) (h0 : 0 < ε) (hc : 1 ≤ c) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ c * x) :
    ε * c ^ (-1 - ε) * ((y - x) * x ^ (-1 - ε)) ≤ x ^ (-ε) - y ^ (-ε) := by
  by_cases heq : x = y
  · subst heq; simp
  · have hlt : x < y := lt_of_le_of_ne hxy heq
    have hderiv : ∀ t ∈ Set.Icc x y,
        HasDerivAt (fun u : ℝ => u ^ (-ε)) ((-ε) * t ^ (-ε - 1)) t := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hx ht.1
      simpa using Real.hasDerivAt_rpow_const (p := -ε) (Or.inl htpos.ne')
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-ε)) (Set.Icc x y) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (-ε))
      (fun u : ℝ => (-ε) * u ^ (-ε - 1)) hlt hcont (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
    have hξpos : 0 < ξ := lt_trans hx hξ.1
    have hξle : ξ ≤ c * x := le_trans hξ.2.le hy
    have hsubpos : 0 < y - x := sub_pos.mpr hlt
    have hdiff : x ^ (-ε) - y ^ (-ε) = ε * (y - x) * ξ ^ (-1 - ε) := by
      have h1 := (div_eq_iff hsubpos.ne').mp hslope.symm
      rw [show -ε - 1 = -1 - ε by ring] at h1
      linarith
    have hrpow : (c * x) ^ (-1 - ε) ≤ ξ ^ (-1 - ε) :=
      Real.rpow_le_rpow_of_nonpos hξpos hξle (by linarith)
    rw [Real.mul_rpow (by linarith : 0 ≤ c) hx.le] at hrpow
    rw [hdiff]
    have hmul := mul_le_mul_of_nonneg_left hrpow (mul_nonneg h0.le hsubpos.le)
    linarith

/-- A5. Telescoping in steps of N. -/
theorem a5_telescope (u : ℕ → ℝ) (t₁ T N : ℕ) (hu : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) :
    ∑ t ∈ Ioc t₁ T, (u t - u (t + N)) ≤ N := by
  rw [sum_sub_distrib]
  have hshift : ∑ t ∈ Ioc t₁ T, u (t + N) = ∑ s ∈ Ioc (t₁ + N) (T + N), u s := by
    refine sum_nbij (fun t => t + N) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht; simp only [mem_Ioc] at ht ⊢; omega
    · intro a _ b _ hab; dsimp at hab; omega
    · intro s hs
      refine ⟨s - N, ?_, ?_⟩
      · simp only [mem_coe, mem_Ioc] at hs ⊢; omega
      · dsimp; simp only [mem_coe, mem_Ioc] at hs; omega
  rw [hshift]
  have hsplit1 : ∑ t ∈ Ioc t₁ T, u t =
      ∑ t ∈ Ioc t₁ T \ Ioc (t₁ + N) (T + N), u t +
      ∑ t ∈ Ioc t₁ T ∩ Ioc (t₁ + N) (T + N), u t := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hsplit2 : ∑ s ∈ Ioc (t₁ + N) (T + N), u s =
      ∑ s ∈ Ioc (t₁ + N) (T + N) \ Ioc t₁ T, u s +
      ∑ s ∈ Ioc t₁ T ∩ Ioc (t₁ + N) (T + N), u s := by
    rw [inter_comm (Ioc t₁ T), ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [hsplit1, hsplit2]
  have hnonneg : 0 ≤ ∑ s ∈ Ioc (t₁ + N) (T + N) \ Ioc t₁ T, u s :=
    sum_nonneg (fun s _ => hu s)
  have hsub : Ioc t₁ T \ Ioc (t₁ + N) (T + N) ⊆ Ioc t₁ (t₁ + N) := by
    intro t ht; simp only [mem_sdiff, mem_Ioc] at ht ⊢; omega
  have hle : ∑ t ∈ Ioc t₁ T \ Ioc (t₁ + N) (T + N), u t ≤ (N : ℝ) := by
    calc ∑ t ∈ Ioc t₁ T \ Ioc (t₁ + N) (T + N), u t
        ≤ ∑ t ∈ Ioc t₁ (t₁ + N), u t := sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hu t)
      _ ≤ ∑ _t ∈ Ioc t₁ (t₁ + N), (1 : ℝ) := sum_le_sum (fun t _ => hu1 t)
      _ = (Ioc t₁ (t₁ + N)).card := by simp
      _ = (N : ℝ) := by simp
  linarith

private lemma zfac_succ (K t₁ : ℕ) (m : ℕ → ℝ) (t : ℕ) (ht : t₁ ≤ t) :
    zfac K t₁ m (t + 1) = zfac K t₁ m t * (1 - (1 - 1 / (K : ℝ)) / m (t + 1)) := by
  unfold zfac
  have hins : Ioc t₁ (t + 1) = insert (t + 1) (Ioc t₁ t) := by
    ext x; simp only [mem_Ioc, mem_insert]; omega
  rw [hins, prod_insert (by simp), mul_comm]

private lemma zfac_bounds (K t₁ T : ℕ) (a : ℝ) (m : ℕ → ℝ)
    (hK : 2 ≤ K) (ht₁ : 2 ≤ t₁) (ha : 2 - 1 / (K : ℝ) < a)
    (hm : ∀ t, t₁ ≤ t → t ≤ T → a * t ≤ m t)
    (t : ℕ) (ht : t ≤ T) :
    0 < zfac K t₁ m t ∧ zfac K t₁ m t ≤ 1 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hγ0 : 0 < 1 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) hK2
    linarith
  have hγ1 : 1 - 1 / (K : ℝ) < 1 := by
    have : 0 < 1 / (K : ℝ) := one_div_pos.mpr hKpos
    linarith
  have ha1 : 1 < a := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    linarith
  unfold zfac
  have hfac : ∀ s ∈ Ioc t₁ t,
      0 < 1 - (1 - 1 / (K : ℝ)) / m s ∧ 1 - (1 - 1 / (K : ℝ)) / m s < 1 := by
    intro s hs
    simp only [mem_Ioc] at hs
    have hms := hm s (by omega) (by omega)
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hm1 : 1 < m s := by nlinarith
    have hmpos : 0 < m s := by linarith
    constructor
    · have : (1 - 1 / (K : ℝ)) / m s < 1 := by rw [div_lt_one hmpos]; linarith
      linarith
    · have : 0 < (1 - 1 / (K : ℝ)) / m s := div_pos hγ0 hmpos
      linarith
  refine ⟨prod_pos (fun s hs => (hfac s hs).1), ?_⟩
  have haux : ∀ u : Finset ℕ,
      (∀ s ∈ u, 0 ≤ 1 - (1 - 1 / (K : ℝ)) / m s ∧ 1 - (1 - 1 / (K : ℝ)) / m s ≤ 1) →
      ∏ s ∈ u, (1 - (1 - 1 / (K : ℝ)) / m s) ≤ 1 := by
    intro u
    induction u using Finset.induction with
    | empty => intro _; simp
    | @insert x s hx ih =>
      intro hu
      rw [prod_insert hx]
      have hx' := hu x (mem_insert_self x s)
      have hs' : ∀ y ∈ s, 0 ≤ 1 - (1 - 1 / (K : ℝ)) / m y ∧ 1 - (1 - 1 / (K : ℝ)) / m y ≤ 1 :=
        fun y hy => hu y (mem_insert_of_mem hy)
      exact le_trans (mul_le_of_le_one_left (prod_nonneg fun y hy => (hs' y hy).1) hx'.2) (ih hs')
  exact haux (Ioc t₁ t) (fun s hs => ⟨(hfac s hs).1.le, (hfac s hs).2.le⟩)

private lemma zfac_lower (K t₁ T : ℕ) (a : ℝ) (m : ℕ → ℝ)
    (hK : 2 ≤ K) (ht₁ : 2 ≤ t₁) (ha : 2 - 1 / (K : ℝ) < a)
    (hm : ∀ t, t₁ ≤ t → t ≤ T → a * t ≤ m t)
    (t : ℕ) (ht1 : t₁ ≤ t) (htT : t ≤ T) :
    zfac K t₁ m t ^ 2 * ((t : ℝ) / (T : ℝ)) ^ (2 * (1 - 1 / (K : ℝ)) / a) ≤
      zfac K t₁ m T ^ 2 := by
  set γ : ℝ := 1 - 1 / (K : ℝ)
  set θ : ℝ := 2 * γ / a
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hγ0 : 0 < γ := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    linarith
  have ha0 : 0 < a := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [show θ = 2 * γ / a from rfl, div_le_one ha0]
    have hKinv : 0 < 1 / (K : ℝ) := one_div_pos.mpr hKpos
    dsimp [γ]; linarith
  have hstep : ∀ d : ℕ, t + d ≤ T →
      zfac K t₁ m t ^ 2 * ((t : ℝ) / ((t + d : ℕ) : ℝ)) ^ θ ≤ zfac K t₁ m (t + d) ^ 2 := by
    intro d
    induction d with
    | zero =>
      intro _
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      simp [div_self htpos.ne']
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs1 : (1 : ℝ) ≤ (t + d + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ t + d + 1)
      have hspos : (0 : ℝ) < (t + d + 1 : ℕ) := by linarith
      have hdpos : (0 : ℝ) < (t + d : ℕ) := by exact_mod_cast (by omega : 0 < t + d)
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have hms := hm (t + d + 1) (by omega) (by omega)
      have hmpos : 0 < m (t + d + 1) := by nlinarith
      have hfac_ge : (1 - 1 / ((t + d + 1 : ℕ) : ℝ)) ^ θ ≤ (1 - γ / m (t + d + 1)) ^ 2 := by
        calc (1 - 1 / ((t + d + 1 : ℕ) : ℝ)) ^ θ
            ≤ 1 - θ / ((t + d + 1 : ℕ) : ℝ) := a1_lower θ _ hθ0 hθ1 hs1
          _ = 1 - 2 * γ / (a * ((t + d + 1 : ℕ) : ℝ)) := by
              dsimp [θ]; ring
          _ ≤ 1 - 2 * γ / m (t + d + 1) := by
              have : 2 * γ / m (t + d + 1) ≤ 2 * γ / (a * ((t + d + 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_left (by linarith) (mul_pos ha0 hspos) hms
              linarith
          _ ≤ (1 - γ / m (t + d + 1)) ^ 2 := by
              have : 2 * γ / m (t + d + 1) = 2 * (γ / m (t + d + 1)) := by ring
              rw [this]
              nlinarith [sq_nonneg (γ / m (t + d + 1))]
      have hratio : ((t : ℝ) / ((t + d + 1 : ℕ) : ℝ)) ^ θ =
          ((t : ℝ) / ((t + d : ℕ) : ℝ)) ^ θ * (1 - 1 / ((t + d + 1 : ℕ) : ℝ)) ^ θ := by
        have hnonneg1 : 0 ≤ (t : ℝ) / ((t + d : ℕ) : ℝ) := by positivity
        have hnonneg2 : 0 ≤ 1 - 1 / ((t + d + 1 : ℕ) : ℝ) := by
          have : 1 / ((t + d + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hspos]; exact hs1
          linarith
        rw [← Real.mul_rpow hnonneg1 hnonneg2]
        congr 1
        push_cast
        field_simp
        ring
      have hsucc_eq : t + (d + 1) = (t + d) + 1 := by omega
      rw [hsucc_eq, zfac_succ K t₁ m (t + d) (by omega), mul_pow, hratio]
      calc zfac K t₁ m t ^ 2 * (((t : ℝ) / ((t + d : ℕ) : ℝ)) ^ θ *
              (1 - 1 / ((t + d + 1 : ℕ) : ℝ)) ^ θ)
          = (zfac K t₁ m t ^ 2 * ((t : ℝ) / ((t + d : ℕ) : ℝ)) ^ θ) *
              (1 - 1 / ((t + d + 1 : ℕ) : ℝ)) ^ θ := by ring
        _ ≤ zfac K t₁ m (t + d) ^ 2 * (1 - γ / m (t + d + 1)) ^ 2 :=
            mul_le_mul ih' hfac_ge (Real.rpow_nonneg (by
              have : 1 / ((t + d + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hspos]; exact hs1
              linarith) _) (sq_nonneg _)
  have := hstep (T - t) (by omega)
  rwa [show t + (T - t) = T by omega] at this

private lemma zfac_upper (K t₁ T : ℕ) (a : ℝ) (m : ℕ → ℝ)
    (hK : 2 ≤ K) (ht₁ : 2 ≤ t₁) (ha : 2 - 1 / (K : ℝ) < a)
    (hm_lo : ∀ t, t₁ ≤ t → t ≤ T → a * t ≤ m t)
    (hm_hi : ∀ t, t₁ ≤ t → t ≤ T → m t ≤ K * ((t : ℝ) + 1))
    (t : ℕ) (ht1 : t₁ ≤ t) (htT : t ≤ T) :
    zfac K t₁ m t ≤ (((t₁ : ℝ) + 2) / ((t : ℝ) + 2)) ^ ((1 - 1 / (K : ℝ)) / (K : ℝ)) := by
  set γ : ℝ := 1 - 1 / (K : ℝ)
  set ε : ℝ := γ / (K : ℝ)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hγ0 : 0 < γ := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    linarith
  have hγ1 : γ < 1 := by
    have : 0 < 1 / (K : ℝ) := one_div_pos.mpr hKpos
    linarith
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [show ε = γ / (K : ℝ) from rfl, div_le_one hKpos]; linarith
  have hstep : ∀ d : ℕ, t₁ + d ≤ T →
      zfac K t₁ m (t₁ + d) ≤ (((t₁ : ℝ) + 2) / (((t₁ + d : ℕ) : ℝ) + 2)) ^ ε := by
    intro d
    induction d with
    | zero =>
      intro _
      have hpos : (0 : ℝ) < (t₁ : ℝ) + 2 := by positivity
      simp [zfac, div_self hpos.ne']
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := t₁ + d + 1
      have hms_lo := hm_lo (t₁ + d + 1) (by omega) (by omega)
      have hms_hi := hm_hi (t₁ + d + 1) (by omega) (by omega)
      have hmpos : 0 < m (t₁ + d + 1) := by
        have hK2' : (1 : ℝ) < a := by
          have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
          linarith
        have : (1 : ℝ) ≤ (t₁ + d + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ t₁ + d + 1)
        nlinarith
      have hfac_le : 1 - γ / m (t₁ + d + 1) ≤
          ((((t₁ + d : ℕ) : ℝ) + 2) / (((t₁ + d + 1 : ℕ) : ℝ) + 2)) ^ ε := by
        have ha2 := a2_upper ε (((t₁ + d : ℕ) : ℝ) + 1) hε0 hε1 (by positivity)
        have hdiv : ε / (((t₁ + d : ℕ) : ℝ) + 1 + 1) ≤ γ / m (t₁ + d + 1) := by
          have h1 : ε / (((t₁ + d : ℕ) : ℝ) + 1 + 1) =
              γ / ((K : ℝ) * (((t₁ + d + 1 : ℕ) : ℝ) + 1)) := by
            dsimp [ε]; push_cast; field_simp
          rw [h1]
          exact div_le_div_of_nonneg_left hγ0.le hmpos hms_hi
        have hnum : (((t₁ + d : ℕ) : ℝ) + 1 + 1) / (((t₁ + d : ℕ) : ℝ) + 1 + 2) =
            (((t₁ + d : ℕ) : ℝ) + 2) / (((t₁ + d + 1 : ℕ) : ℝ) + 2) := by
          push_cast; ring
        rw [hnum] at ha2
        linarith
      have hz_nn := (zfac_bounds K t₁ T a m hK ht₁ ha hm_lo (t₁ + d) (by omega)).1.le
      have hf_nn : 0 ≤ 1 - γ / m (t₁ + d + 1) := by
        have h1 : γ < 1 := hγ1
        have h2 : 1 < m (t₁ + d + 1) := by
          have hK2' : (1 : ℝ) < a := by
            have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
            linarith
          have : (1 : ℝ) ≤ (t₁ + d + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ t₁ + d + 1)
          nlinarith
        have : γ / m (t₁ + d + 1) < 1 := by rw [div_lt_one hmpos]; linarith
        linarith
      have hratio : (((t₁ : ℝ) + 2) / (((t₁ + d + 1 : ℕ) : ℝ) + 2)) ^ ε =
          (((t₁ : ℝ) + 2) / (((t₁ + d : ℕ) : ℝ) + 2)) ^ ε *
          ((((t₁ + d : ℕ) : ℝ) + 2) / (((t₁ + d + 1 : ℕ) : ℝ) + 2)) ^ ε := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        have hne : ((t₁ + d : ℕ) : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega, zfac_succ K t₁ m (t₁ + d) (by omega), hratio]
      exact mul_le_mul ih' hfac_le hf_nn (by positivity)
  have := hstep (t - t₁) (by omega)
  rwa [show t₁ + (t - t₁) = t by omega] at this

/-- A6. The cost of the shift stays below its gain once T is large, uniformly in m. -/
theorem analytic_lemma (K N t₁ : ℕ) (a : ℝ) (hK : 2 ≤ K) (hN : 1 ≤ N) (ht₁ : 2 ≤ t₁)
    (ha : 2 - 1 / (K : ℝ) < a) (ha2 : a ≤ 2) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ m : ℕ → ℝ,
      (∀ t, t₁ ≤ t → t < T + N → m t ≤ m (t + 1)) →
      (∀ t, t₁ ≤ t → t ≤ T + N → a * t ≤ m t ∧ m t ≤ K * ((t : ℝ) + 1)) →
      (K : ℝ) * ((t₁ : ℝ) + 1)
        + K * ∑ t ∈ Ioc t₁ T, zfac K t₁ m (t - 1) ^ 2
            * (1 / (K : ℝ) + (1 - 1 / (K : ℝ)) * ((m (t + N) - m t) / m t)) ^ 2
        < a * T * zfac K t₁ m T ^ 2 := by
  set γ : ℝ := 1 - 1 / (K : ℝ)
  set θ : ℝ := 2 * γ / a
  set ε : ℝ := γ / (K : ℝ)
  set ρ : ℝ := (1 / (K : ℝ)) / (a - 2 + 2 / (K : ℝ))
  set c : ℝ := (K : ℝ) * ((N : ℝ) + 2) / a
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht1pos : (0 : ℝ) < t₁ := by exact_mod_cast (by omega : 0 < t₁)
  have hγ0 : 0 < γ := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    linarith
  have hγ1 : γ < 1 := by
    have : 0 < 1 / (K : ℝ) := one_div_pos.mpr hKpos
    linarith
  have ha1 : 1 < a := by
    have : 1 / (K : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    linarith
  have ha0 : 0 < a := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    rw [show θ = 2 * γ / a from rfl, div_lt_one ha0]
    dsimp [γ]; linarith
  have h1θ_pos : 0 < 1 - θ := by linarith
  have h1θ_eq : 1 - θ = (a - 2 + 2 / (K : ℝ)) / a := by
    dsimp [θ, γ]; field_simp; ring
  have hden_pos : 0 < a - 2 + 2 / (K : ℝ) := by
    have : 2 / (K : ℝ) = 2 * (1 / (K : ℝ)) := by ring
    have : 0 < 1 / (K : ℝ) := one_div_pos.mpr hKpos
    linarith
  have hρ0 : 0 < ρ := div_pos (one_div_pos.mpr hKpos) hden_pos
  have hρ1 : ρ < 1 := by
    rw [show ρ = (1 / (K : ℝ)) / (a - 2 + 2 / (K : ℝ)) from rfl, div_lt_one hden_pos]
    have : 2 / (K : ℝ) = 2 * (1 / (K : ℝ)) := by ring
    linarith
  have hε0 : 0 < ε := div_pos hγ0 hKpos
  have hc1 : 1 ≤ c := by
    rw [show c = (K : ℝ) * ((N : ℝ) + 2) / a from rfl, le_div_iff₀ ha0]
    nlinarith
  have hc0 : 0 < c := by linarith
  set κ : ℝ := (1 / ρ - 1) / 2
  have hκ0 : 0 < κ := by
    have : 1 < 1 / ρ := (one_lt_div hρ0).mpr hρ1
    dsimp [κ]; linarith
  have hκρ : (1 + κ) * ρ = (1 + ρ) / 2 := by
    dsimp [κ]; field_simp; ring
  have hgap : 0 < (1 - (1 + κ) * ρ) * a * (t₁ : ℝ) ^ θ := by
    have : 0 < 1 - (1 + κ) * ρ := by rw [hκρ]; linarith
    exact mul_pos (mul_pos this ha0) (Real.rpow_pos_of_pos ht1pos θ)
  set C : ℝ := (K : ℝ) * ((t₁ : ℝ) + 1)
    + (K : ℝ) * (1 + 1 / κ) * ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c
      * (ε * c ^ (-1 - ε))⁻¹ * (N : ℝ)
  have htend : Filter.Tendsto (fun T : ℕ => (T : ℝ) ^ (1 - θ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h1θ_pos).comp tendsto_natCast_atTop_atTop
  have hev := htend.eventually (Filter.eventually_gt_atTop (C / ((1 - (1 + κ) * ρ) * a * (t₁ : ℝ) ^ θ)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨max T₁ t₁, fun T hT m hmono hbounds => ?_⟩
  have hT_ge_T1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge_t1 : t₁ ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hm_lo : ∀ t, t₁ ≤ t → t ≤ T → a * t ≤ m t :=
    fun t h1 h2 => (hbounds t h1 (by omega)).1
  have hm_hi : ∀ t, t₁ ≤ t → t ≤ T → m t ≤ K * ((t : ℝ) + 1) :=
    fun t h1 h2 => (hbounds t h1 (by omega)).2
  have hsplit_sum :
      (K : ℝ) * ∑ t ∈ Ioc t₁ T, zfac K t₁ m (t - 1) ^ 2
        * (1 / (K : ℝ) + γ * ((m (t + N) - m t) / m t)) ^ 2
      ≤ (K : ℝ) * ∑ t ∈ Ioc t₁ T,
          zfac K t₁ m (t - 1) ^ 2 * ((1 + κ) * (1 / (K : ℝ)) ^ 2)
        + (K : ℝ) * ∑ t ∈ Ioc t₁ T,
          zfac K t₁ m (t - 1) ^ 2 * ((1 + 1 / κ) * (γ * ((m (t + N) - m t) / m t)) ^ 2) := by
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) hKpos.le
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    set u : ℝ := 1 / (K : ℝ)
    set v : ℝ := γ * ((m (t + N) - m t) / m t)
    have hsq : κ * (u + v) ^ 2 ≤ κ * ((1 + κ) * u ^ 2 + (1 + 1 / κ) * v ^ 2) := by
      have : κ * ((1 + κ) * u ^ 2 + (1 + 1 / κ) * v ^ 2) - κ * (u + v) ^ 2 = (κ * u - v) ^ 2 := by
        field_simp; ring
      nlinarith [sq_nonneg (κ * u - v)]
    exact le_of_mul_le_mul_left hsq hκ0
  have hpart1 :
      (K : ℝ) * ∑ t ∈ Ioc t₁ T,
          zfac K t₁ m (t - 1) ^ 2 * ((1 + κ) * (1 / (K : ℝ)) ^ 2)
      ≤ (1 + κ) * ρ * (a * (T : ℝ) * zfac K t₁ m T ^ 2) := by
    have hfactor :
        (K : ℝ) * ∑ t ∈ Ioc t₁ T,
            zfac K t₁ m (t - 1) ^ 2 * ((1 + κ) * (1 / (K : ℝ)) ^ 2)
        = (1 + κ) / (K : ℝ) * ∑ t ∈ Ioc t₁ T, zfac K t₁ m (t - 1) ^ 2 := by
      rw [← sum_mul]
      field_simp
    rw [hfactor]
    have hz_term : ∑ t ∈ Ioc t₁ T, zfac K t₁ m (t - 1) ^ 2
        ≤ zfac K t₁ m T ^ 2 * (T : ℝ) ^ θ * ∑ t ∈ Ioc t₁ T, ((t - 1 : ℕ) : ℝ) ^ (-θ) := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      simp only [mem_Ioc] at ht
      have hlow := zfac_lower K t₁ T a m hK ht₁ ha hm_lo (t - 1) (by omega) (by omega)
      have hspos : (0 : ℝ) < (t - 1 : ℕ) := by exact_mod_cast (by omega : 0 < t - 1)
      have hdiv_rpow : (((t - 1 : ℕ) : ℝ) / (T : ℝ)) ^ θ =
          ((t - 1 : ℕ) : ℝ) ^ θ / (T : ℝ) ^ θ :=
        Real.div_rpow hspos.le hTpos.le θ
      have hpow_pos : 0 < (((t - 1 : ℕ) : ℝ) / (T : ℝ)) ^ θ :=
        Real.rpow_pos_of_pos (div_pos hspos hTpos) θ
      have hinv_eq : (((t - 1 : ℕ) : ℝ) / (T : ℝ)) ^ θ *
          ((T : ℝ) ^ θ * ((t - 1 : ℕ) : ℝ) ^ (-θ)) = 1 := by
        rw [hdiv_rpow]
        have h1 : ((t - 1 : ℕ) : ℝ) ^ θ * ((t - 1 : ℕ) : ℝ) ^ (-θ) = 1 := by
          rw [← Real.rpow_add hspos, add_neg_cancel, Real.rpow_zero]
        have hTne : (T : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hTpos θ).ne'
        calc ((t - 1 : ℕ) : ℝ) ^ θ / (T : ℝ) ^ θ * ((T : ℝ) ^ θ * ((t - 1 : ℕ) : ℝ) ^ (-θ))
            = ((t - 1 : ℕ) : ℝ) ^ θ * ((t - 1 : ℕ) : ℝ) ^ (-θ) := by field_simp
          _ = 1 := h1
      calc zfac K t₁ m (t - 1) ^ 2
          = (zfac K t₁ m (t - 1) ^ 2 * (((t - 1 : ℕ) : ℝ) / (T : ℝ)) ^ θ) *
              ((T : ℝ) ^ θ * ((t - 1 : ℕ) : ℝ) ^ (-θ)) := by
              rw [mul_assoc, hinv_eq, mul_one]
        _ ≤ zfac K t₁ m T ^ 2 * ((T : ℝ) ^ θ * ((t - 1 : ℕ) : ℝ) ^ (-θ)) :=
              mul_le_mul_of_nonneg_right hlow (by positivity)
        _ = zfac K t₁ m T ^ 2 * (T : ℝ) ^ θ * ((t - 1 : ℕ) : ℝ) ^ (-θ) := by ring
    have hreindex : ∑ t ∈ Ioc t₁ T, ((t - 1 : ℕ) : ℝ) ^ (-θ)
        = ∑ s ∈ Ico t₁ T, (s : ℝ) ^ (-θ) := by
      refine sum_nbij (fun t => t - 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht; simp only [mem_Ioc, mem_Ico] at ht ⊢; omega
      · intro x hx y hy hxy
        simp only [mem_coe, mem_Ioc] at hx hy
        dsimp at hxy; omega
      · intro s hs
        refine ⟨s + 1, ?_, ?_⟩
        · simp only [mem_coe, mem_Ico, mem_Ioc] at hs ⊢; omega
        · dsimp
    have ha3 : ∑ s ∈ Ico t₁ T, (s : ℝ) ^ (-θ) ≤ (T : ℝ) ^ (1 - θ) / (1 - θ) := by
      have hsub : Ico t₁ T ⊆ Ico 1 T := fun s hs => by simp only [mem_Ico] at hs ⊢; omega
      calc ∑ s ∈ Ico t₁ T, (s : ℝ) ^ (-θ)
          ≤ ∑ s ∈ Ico 1 T, (s : ℝ) ^ (-θ) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => Real.rpow_nonneg (Nat.cast_nonneg s) _)
        _ ≤ (T : ℝ) ^ (1 - θ) / (1 - θ) := a3_sum θ hθ0 hθ1 T
    have hpow_mul : (T : ℝ) ^ θ * (T : ℝ) ^ (1 - θ) = (T : ℝ) := by
      rw [← Real.rpow_add hTpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    calc (1 + κ) / (K : ℝ) * ∑ t ∈ Ioc t₁ T, zfac K t₁ m (t - 1) ^ 2
        ≤ (1 + κ) / (K : ℝ) *
            (zfac K t₁ m T ^ 2 * (T : ℝ) ^ θ * ((T : ℝ) ^ (1 - θ) / (1 - θ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ t ∈ Ioc t₁ T, zfac K t₁ m (t - 1) ^ 2
              ≤ zfac K t₁ m T ^ 2 * (T : ℝ) ^ θ * ∑ s ∈ Ico t₁ T, (s : ℝ) ^ (-θ) := by
                rwa [← hreindex]
            _ ≤ zfac K t₁ m T ^ 2 * (T : ℝ) ^ θ * ((T : ℝ) ^ (1 - θ) / (1 - θ)) :=
                mul_le_mul_of_nonneg_left ha3 (by positivity)
      _ = (1 + κ) * ρ * (a * (T : ℝ) * zfac K t₁ m T ^ 2) := by
          have : (T : ℝ) ^ θ * ((T : ℝ) ^ (1 - θ) / (1 - θ)) = (T : ℝ) / (1 - θ) := by
            rw [← mul_div_assoc, hpow_mul]
          rw [mul_assoc (zfac K t₁ m T ^ 2), this, h1θ_eq]
          dsimp [ρ]
          have hden_ne : a - 2 + 2 / (K : ℝ) ≠ 0 := hden_pos.ne'
          field_simp
  have hpart2 :
      (K : ℝ) * ∑ t ∈ Ioc t₁ T,
          zfac K t₁ m (t - 1) ^ 2 * ((1 + 1 / κ) * (γ * ((m (t + N) - m t) / m t)) ^ 2)
      ≤ (K : ℝ) * (1 + 1 / κ) * ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c
          * (ε * c ^ (-1 - ε))⁻¹ * (N : ℝ) := by
    have hm_mono_le : ∀ x y, t₁ ≤ x → x ≤ y → y ≤ T + N → m x ≤ m y := by
      intro x y hx hxy hy
      induction y with
      | zero => omega
      | succ y ih =>
        by_cases h : x = y + 1
        · subst h; exact le_rfl
        · exact le_trans (ih (by omega) (by omega)) (hmono y (by omega) (by omega))
    have hcoeff_pos : 0 < ε * c ^ (-1 - ε) := by positivity
    let u : ℕ → ℝ := fun t => if t₁ ≤ t ∧ t ≤ T + N then (m t) ^ (-ε) else 0
    have hu0 : ∀ t, 0 ≤ u t := by
      intro t; dsimp [u]
      split_ifs with h
      · have hmt : 0 < m t := by
          have h1 := (hbounds t h.1 h.2).1
          have h2 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
          exact lt_of_lt_of_le (mul_pos ha0 (lt_of_lt_of_le one_pos h2)) h1
        exact Real.rpow_nonneg hmt.le _
      · exact le_rfl
    have hu1 : ∀ t, u t ≤ 1 := by
      intro t; dsimp [u]
      split_ifs with h
      · have hmt : 1 ≤ m t := by
          have h1 := (hbounds t h.1 h.2).1
          have h2 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
          exact le_trans (by linarith only [ha1]) (le_trans (mul_le_mul_of_nonneg_left h2 ha0.le) h1)
        exact Real.rpow_le_one_of_one_le_of_nonpos hmt (by linarith only [hε0])
      · exact zero_le_one
    have hterm : ∀ t ∈ Ioc t₁ T,
        zfac K t₁ m (t - 1) ^ 2 * (γ * ((m (t + N) - m t) / m t)) ^ 2
        ≤ ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * (ε * c ^ (-1 - ε))⁻¹ * (u t - u (t + N)) := by
      intro t ht
      simp only [mem_Ioc] at ht
      have hmt_lo := (hbounds t (by omega) (by omega)).1
      have hmt_hi := (hbounds t (by omega) (by omega)).2
      have hmN_hi := (hbounds (t + N) (by omega) (by omega)).2
      have ht1_le : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1_le
      have hmpos : 0 < m t := lt_of_lt_of_le (mul_pos ha0 htpos) hmt_lo
      have hle_m : m t ≤ m (t + N) := hm_mono_le t (t + N) (by omega) (by omega) (by omega)
      have hratio_m : m (t + N) ≤ c * m t := by
        have h1 : (t : ℝ) + (N : ℝ) + 1 ≤ ((N : ℝ) + 2) * (t : ℝ) := by
          nlinarith only [ht1_le, hN1]
        have h2 : m (t + N) ≤ (K : ℝ) * (((N : ℝ) + 2) * (t : ℝ)) := by
          push_cast at hmN_hi
          exact le_trans hmN_hi (mul_le_mul_of_nonneg_left h1 hKpos.le)
        calc m (t + N) ≤ (K : ℝ) * (((N : ℝ) + 2) * (t : ℝ)) := h2
          _ = c * (a * (t : ℝ)) := by dsimp [c]; field_simp
          _ ≤ c * m t := mul_le_mul_of_nonneg_left hmt_lo hc0.le
      set δ : ℝ := (m (t + N) - m t) / m t
      have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hle_m) hmpos.le
      have hδc : δ ≤ c := by
        rw [show δ = (m (t + N) - m t) / m t from rfl, div_le_iff₀ hmpos]
        linarith only [hmpos, hratio_m]
      have hγδ_sq : (γ * δ) ^ 2 ≤ c * δ := by
        have hγδ_le : γ * δ ≤ δ := mul_le_of_le_one_left hδ0 hγ1.le
        have hγδ_nn : 0 ≤ γ * δ := mul_nonneg hγ0.le hδ0
        calc (γ * δ) ^ 2 = (γ * δ) * (γ * δ) := by ring
          _ ≤ δ * δ := mul_le_mul hγδ_le hγδ_le hγδ_nn hδ0
          _ ≤ c * δ := mul_le_mul_of_nonneg_right hδc hδ0
      have hz_bd := zfac_bounds K t₁ T a m hK ht₁ ha hm_lo (t - 1) (by omega)
      have hz_up := zfac_upper K t₁ T a m hK ht₁ ha hm_lo hm_hi (t - 1) (by omega) (by omega)
      have hz_sq : zfac K t₁ m (t - 1) ^ 2 ≤ ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * (m t) ^ (-ε) := by
        calc zfac K t₁ m (t - 1) ^ 2
            ≤ zfac K t₁ m (t - 1) := by
              rw [sq]; exact mul_le_of_le_one_right hz_bd.1.le hz_bd.2
          _ ≤ (((t₁ : ℝ) + 2) / (((t - 1 : ℕ) : ℝ) + 2)) ^ ε := hz_up
          _ = (((t₁ : ℝ) + 2) / ((t : ℝ) + 1)) ^ ε := by
              congr 2; exact_mod_cast (by omega : (t - 1) + 2 = t + 1)
          _ ≤ (((t₁ : ℝ) + 2) / (m t / (K : ℝ))) ^ ε := by
              refine Real.rpow_le_rpow (by positivity) ?_ hε0.le
              refine div_le_div_of_nonneg_left (by positivity) (div_pos hmpos hKpos) ?_
              rw [div_le_iff₀ hKpos]; linarith only [hmt_hi]
          _ = ((K : ℝ) * ((t₁ : ℝ) + 2) / m t) ^ ε := by
              congr 1; field_simp
          _ = ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * (m t) ^ (-ε) := by
              rw [Real.div_rpow (by positivity) hmpos.le, div_eq_mul_inv, ← Real.rpow_neg hmpos.le]
      have ha4 := a4_step ε c (m t) (m (t + N)) hε0 hc1 hmpos hle_m hratio_m
      have hpow_comb : (m t) ^ (-ε) * δ = (m (t + N) - m t) * (m t) ^ (-1 - ε) := by
        dsimp [δ]
        have h1 : (m t) ^ (-ε) / m t = (m t) ^ (-1 - ε) := by
          rw [show -1 - ε = -ε - 1 by ring, Real.rpow_sub hmpos, Real.rpow_one]
        calc (m t) ^ (-ε) * ((m (t + N) - m t) / m t)
            = (m (t + N) - m t) * ((m t) ^ (-ε) / m t) := by ring
          _ = (m (t + N) - m t) * (m t) ^ (-1 - ε) := by rw [h1]
      have hu_eq : u t - u (t + N) = (m t) ^ (-ε) - (m (t + N)) ^ (-ε) := by
        dsimp [u]
        rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]
      have hstep_r : (m (t + N) - m t) * (m t) ^ (-1 - ε) ≤
          (ε * c ^ (-1 - ε))⁻¹ * (u t - u (t + N)) := by
        rw [hu_eq, inv_mul_eq_div, le_div_iff₀ hcoeff_pos]
        linarith only [ha4]
      calc zfac K t₁ m (t - 1) ^ 2 * (γ * δ) ^ 2
          ≤ (((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * (m t) ^ (-ε)) * (c * δ) :=
            mul_le_mul hz_sq hγδ_sq (sq_nonneg _) (by positivity)
        _ = ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * ((m t) ^ (-ε) * δ) := by ring
        _ = ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * ((m (t + N) - m t) * (m t) ^ (-1 - ε)) := by
            rw [hpow_comb]
        _ ≤ ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * ((ε * c ^ (-1 - ε))⁻¹ * (u t - u (t + N))) :=
            mul_le_mul_of_nonneg_left hstep_r (by positivity)
        _ = ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * (ε * c ^ (-1 - ε))⁻¹ * (u t - u (t + N)) := by
            ring
    have htele := a5_telescope u t₁ T N hu0 hu1
    calc (K : ℝ) * ∑ t ∈ Ioc t₁ T,
            zfac K t₁ m (t - 1) ^ 2 * ((1 + 1 / κ) * (γ * ((m (t + N) - m t) / m t)) ^ 2)
        = (K : ℝ) * (1 + 1 / κ) * ∑ t ∈ Ioc t₁ T,
            zfac K t₁ m (t - 1) ^ 2 * (γ * ((m (t + N) - m t) / m t)) ^ 2 := by
          rw [mul_assoc]
          congr 1
          rw [mul_sum]
          apply sum_congr rfl; intro t _; ring
      _ ≤ (K : ℝ) * (1 + 1 / κ) * ∑ t ∈ Ioc t₁ T,
            (((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * (ε * c ^ (-1 - ε))⁻¹ * (u t - u (t + N))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = (K : ℝ) * (1 + 1 / κ) * ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * (ε * c ^ (-1 - ε))⁻¹
            * ∑ t ∈ Ioc t₁ T, (u t - u (t + N)) := by
          rw [← mul_sum]; ring
      _ ≤ (K : ℝ) * (1 + 1 / κ) * ((K : ℝ) * ((t₁ : ℝ) + 2)) ^ ε * c * (ε * c ^ (-1 - ε))⁻¹
            * (N : ℝ) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
  have hT_big : C < (1 - (1 + κ) * ρ) * a * (t₁ : ℝ) ^ θ * (T : ℝ) ^ (1 - θ) := by
    have h := hT₁ T hT_ge_T1
    rwa [div_lt_iff₀ hgap, mul_comm] at h
  have hzT_lb : (t₁ : ℝ) ^ θ * (T : ℝ) ^ (1 - θ) ≤ (T : ℝ) * zfac K t₁ m T ^ 2 := by
    have hlow := zfac_lower K t₁ T a m hK ht₁ ha hm_lo t₁ le_rfl hT_ge_t1
    simp only [zfac, Ioc_self, prod_empty, one_pow, one_mul] at hlow
    have hdiv : ((t₁ : ℝ) / (T : ℝ)) ^ θ = (t₁ : ℝ) ^ θ / (T : ℝ) ^ θ :=
      Real.div_rpow ht1pos.le hTpos.le θ
    rw [hdiv] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow hTpos.le
    have hpow : (T : ℝ) * ((t₁ : ℝ) ^ θ / (T : ℝ) ^ θ) = (t₁ : ℝ) ^ θ * (T : ℝ) ^ (1 - θ) := by
      have h1 : (T : ℝ) / (T : ℝ) ^ θ = (T : ℝ) ^ (1 - θ) := by
        rw [Real.rpow_sub hTpos, Real.rpow_one]
      calc (T : ℝ) * ((t₁ : ℝ) ^ θ / (T : ℝ) ^ θ)
          = (t₁ : ℝ) ^ θ * ((T : ℝ) / (T : ℝ) ^ θ) := by ring
        _ = (t₁ : ℝ) ^ θ * (T : ℝ) ^ (1 - θ) := by rw [h1]
    rwa [hpow] at hmul
  have hgap_mul : C < (1 - (1 + κ) * ρ) * a * ((T : ℝ) * zfac K t₁ m T ^ 2) := by
    have hcoef_nn : 0 ≤ (1 - (1 + κ) * ρ) * a := by
      have : 0 < 1 - (1 + κ) * ρ := by rw [hκρ]; linarith
      positivity
    calc C < (1 - (1 + κ) * ρ) * a * ((t₁ : ℝ) ^ θ * (T : ℝ) ^ (1 - θ)) := by
            linarith only [hT_big]
      _ ≤ (1 - (1 + κ) * ρ) * a * ((T : ℝ) * zfac K t₁ m T ^ 2) :=
            mul_le_mul_of_nonneg_left hzT_lb hcoef_nn
  change (K : ℝ) * ((t₁ : ℝ) + 1)
    + (K : ℝ) * ∑ t ∈ Ioc t₁ T, zfac K t₁ m (t - 1) ^ 2
        * (1 / (K : ℝ) + γ * ((m (t + N) - m t) / m t)) ^ 2
    < a * (T : ℝ) * zfac K t₁ m T ^ 2
  dsimp only [C] at hgap_mul
  linarith only [hsplit_sum, hpart1, hpart2, hgap_mul]

end Analytic

section Network

open Finset Filter

variable {K : ℕ}

/-- Sum of the weights on signals of generations 0..t: the inner product with the all-ones vector. -/
def tot (t : ℕ) (u : ℕ → Fin K → ℝ) : ℝ := ∑ s ∈ range (t + 1), ∑ j, u s j

/-- Inner product on the signals of generations 0..t. -/
def ip (t : ℕ) (u v : ℕ → Fin K → ℝ) : ℝ := ∑ s ∈ range (t + 1), ∑ j, u s j * v s j

/-- The agent's own private signal. -/
def own (t : ℕ) (k : Fin K) : ℕ → Fin K → ℝ := fun s j => if s = t ∧ j = k then 1 else 0

/-- `w t k` is the weight vector of the log-action of position k in generation t. Generation 0 has only
its own signal. Later agents add the best linear reading of what they observe: the coefficients solve
the normal equations (Proposition 1 of the paper). -/
structure IsProcess (Ψ : Fin K → Finset (Fin K)) (w : ℕ → Fin K → ℕ → Fin K → ℝ) : Prop where
  init : ∀ k, w 0 k = own 0 k
  step : ∀ t k, ∃ β : Fin K → ℝ,
    (∀ j ∈ Ψ k, ∑ i ∈ Ψ k, β i * ip t (w t j) (w t i) = tot t (w t j)) ∧
    ∀ s j, w (t + 1) k s j = own (t + 1) k s j + ∑ i ∈ Ψ k, β i * w t i s j

/-- Number of signals aggregated by position k of generation t. -/
def cnt (w : ℕ → Fin K → ℕ → Fin K → ℝ) (t : ℕ) (k : Fin K) : ℝ := tot t (w t k)

variable {Ψ : Fin K → Finset (Fin K)} {w : ℕ → Fin K → ℕ → Fin K → ℝ}

/-- N1. No weight on later signals. -/
theorem n1_support (h : IsProcess Ψ w) (t : ℕ) (k : Fin K) (s : ℕ) (hs : t < s) (j : Fin K) :
    w t k s j = 0 := by
  induction t generalizing k s with
  | zero =>
    rw [h.init k, own]
    simp; omega
  | succ t ih =>
    obtain ⟨β, _, hw⟩ := h.step t k
    rw [hw s j, own]
    have hs1 : s ≠ t + 1 := by omega
    simp only [hs1, false_and, ↓reduceIte, zero_add]
    exact Finset.sum_eq_zero fun i _ => by rw [ih i s (by omega), mul_zero]

private lemma tot_add (t : ℕ) (u v : ℕ → Fin K → ℝ) :
    tot t (fun s j => u s j + v s j) = tot t u + tot t v := by
  simp only [tot, Finset.sum_add_distrib]

private lemma tot_smul (t : ℕ) (c : ℝ) (u : ℕ → Fin K → ℝ) :
    tot t (fun s j => c * u s j) = c * tot t u := by
  simp only [tot, Finset.mul_sum]

private lemma tot_sum {ι : Type*} (t : ℕ) (S : Finset ι) (c : ι → ℝ) (u : ι → ℕ → Fin K → ℝ) :
    tot t (fun s j => ∑ i ∈ S, c i * u i s j) = ∑ i ∈ S, c i * tot t (u i) := by
  simp only [tot]
  calc ∑ s ∈ range (t + 1), ∑ j, ∑ i ∈ S, c i * u i s j
      = ∑ s ∈ range (t + 1), ∑ i ∈ S, ∑ j, c i * u i s j := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ i ∈ S, ∑ s ∈ range (t + 1), ∑ j, c i * u i s j := Finset.sum_comm
    _ = ∑ i ∈ S, c i * ∑ s ∈ range (t + 1), ∑ j, u i s j := by
        refine Finset.sum_congr rfl fun i _ => by simp only [Finset.mul_sum]

private lemma ip_symm (t : ℕ) (u v : ℕ → Fin K → ℝ) :
    ip t u v = ip t v u := by
  simp only [ip, mul_comm]

private lemma ip_add_right (t : ℕ) (u v1 v2 : ℕ → Fin K → ℝ) :
    ip t u (fun s j => v1 s j + v2 s j) = ip t u v1 + ip t u v2 := by
  simp only [ip, mul_add, Finset.sum_add_distrib]

private lemma ip_add_left (t : ℕ) (u1 u2 v : ℕ → Fin K → ℝ) :
    ip t (fun s j => u1 s j + u2 s j) v = ip t u1 v + ip t u2 v := by
  simp only [ip, add_mul, Finset.sum_add_distrib]

private lemma ip_sum_right {ι : Type*} (t : ℕ) (S : Finset ι) (c : ι → ℝ)
    (u : ℕ → Fin K → ℝ) (v : ι → ℕ → Fin K → ℝ) :
    ip t u (fun s j => ∑ i ∈ S, c i * v i s j) = ∑ i ∈ S, c i * ip t u (v i) := by
  simp only [ip]
  calc ∑ s ∈ range (t + 1), ∑ j, u s j * ∑ i ∈ S, c i * v i s j
      = ∑ s ∈ range (t + 1), ∑ j, ∑ i ∈ S, c i * (u s j * v i s j) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ s ∈ range (t + 1), ∑ i ∈ S, ∑ j, c i * (u s j * v i s j) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ i ∈ S, ∑ s ∈ range (t + 1), ∑ j, c i * (u s j * v i s j) := Finset.sum_comm
    _ = ∑ i ∈ S, c i * ∑ s ∈ range (t + 1), ∑ j, u s j * v i s j := by
        refine Finset.sum_congr rfl fun i _ => by simp only [Finset.mul_sum]

private lemma ip_sum_left {ι : Type*} (t : ℕ) (S : Finset ι) (c : ι → ℝ)
    (u : ι → ℕ → Fin K → ℝ) (v : ℕ → Fin K → ℝ) :
    ip t (fun s j => ∑ i ∈ S, c i * u i s j) v = ∑ i ∈ S, c i * ip t (u i) v := by
  rw [ip_symm, ip_sum_right]
  refine Finset.sum_congr rfl fun i _ => by rw [ip_symm]

private lemma tot_succ_of_vanish (t : ℕ) (u : ℕ → Fin K → ℝ) (hu : ∀ j, u (t + 1) j = 0) :
    tot (t + 1) u = tot t u := by
  simp only [tot, Finset.sum_range_succ, hu, Finset.sum_const_zero, add_zero]

private lemma ip_succ_of_vanish_right (t : ℕ) (u v : ℕ → Fin K → ℝ) (hv : ∀ j, v (t + 1) j = 0) :
    ip (t + 1) u v = ip t u v := by
  simp only [ip, Finset.sum_range_succ, hv, mul_zero, Finset.sum_const_zero, add_zero]

private lemma ip_succ_of_vanish_left (t : ℕ) (u v : ℕ → Fin K → ℝ) (hu : ∀ j, u (t + 1) j = 0) :
    ip (t + 1) u v = ip t u v := by
  rw [ip_symm, ip_succ_of_vanish_right t v u hu, ip_symm]

private lemma tot_own (t : ℕ) (k : Fin K) : tot t (own t k) = 1 := by
  simp only [tot, own]
  rw [Finset.sum_range_succ]
  have h1 : ∑ s ∈ range t, ∑ j : Fin K, (if s = t ∧ j = k then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun j _ => ?_
    have : s ≠ t := by
      have := Finset.mem_range.mp hs
      omega
    simp [this]
  rw [h1, zero_add]
  simp

private lemma ip_own_left (t : ℕ) (k : Fin K) (v : ℕ → Fin K → ℝ) :
    ip t (own t k) v = v t k := by
  simp only [ip, own]
  rw [Finset.sum_range_succ]
  have h1 : ∑ s ∈ range t, ∑ j : Fin K, (if s = t ∧ j = k then (1 : ℝ) else 0) * v s j = 0 := by
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun j _ => ?_
    have : s ≠ t := by
      have := Finset.mem_range.mp hs
      omega
    simp [this]
  rw [h1, zero_add]
  simp

private lemma ip_own_right (t : ℕ) (u : ℕ → Fin K → ℝ) (k : Fin K) :
    ip t u (own t k) = u t k := by
  rw [ip_symm, ip_own_left]

private lemma ip_self_nonneg (t : ℕ) (u : ℕ → Fin K → ℝ) : 0 ≤ ip t u u := by
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma cauchy_schwarz_ip (t : ℕ) (u v : ℕ → Fin K → ℝ) :
    ip t u v ^ 2 ≤ ip t u u * ip t v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (range (t + 1) ×ˢ (univ : Finset (Fin K)))
    (fun p => u p.1 p.2) (fun p => v p.1 p.2)
  simpa only [ip, Finset.sum_product, sq] using h

private lemma ip_proj_eq_tot (t : ℕ) (k : Fin K) (β : Fin K → ℝ)
    (hβ : ∀ j ∈ Ψ k, ∑ i ∈ Ψ k, β i * ip t (w t j) (w t i) = tot t (w t j)) :
    ip t (fun s j => ∑ i ∈ Ψ k, β i * w t i s j) (fun s j => ∑ i ∈ Ψ k, β i * w t i s j) =
      tot t (fun s j => ∑ i ∈ Ψ k, β i * w t i s j) := by
  rw [ip_sum_left, tot_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ip_sum_right, hβ j hj]

private lemma cnt_succ_eq_one_add (h : IsProcess Ψ w) (t : ℕ) (k : Fin K) (β : Fin K → ℝ)
    (hw : ∀ s j, w (t + 1) k s j = own (t + 1) k s j + ∑ i ∈ Ψ k, β i * w t i s j) :
    cnt w (t + 1) k = 1 + tot t (fun s j => ∑ i ∈ Ψ k, β i * w t i s j) := by
  have hvan : ∀ j, (∑ i ∈ Ψ k, β i * w t i (t + 1) j) = 0 := fun j =>
    Finset.sum_eq_zero fun i _ => by rw [n1_support h t i (t + 1) (by omega), mul_zero]
  simp only [cnt]
  have hfun : w (t + 1) k = fun s j => own (t + 1) k s j + ∑ i ∈ Ψ k, β i * w t i s j := by
    funext s j; exact hw s j
  rw [hfun, tot_add, tot_own, tot_succ_of_vanish t _ hvan]

/-- N2. (F1) mean equals variance: Definition 1 of the paper holds for `cnt`. -/
theorem n2_mean_eq_var (h : IsProcess Ψ w) (t : ℕ) (k : Fin K) :
    ip t (w t k) (w t k) = cnt w t k := by
  cases t with
  | zero =>
    rw [cnt, h.init k, ip_own_left, tot_own]
    simp [own]
  | succ t =>
    obtain ⟨β, hβ, hw⟩ := h.step t k
    have hvan : ∀ j, (∑ i ∈ Ψ k, β i * w t i (t + 1) j) = 0 := fun j =>
      Finset.sum_eq_zero fun i _ => by rw [n1_support h t i (t + 1) (by omega), mul_zero]
    have hfun : w (t + 1) k = fun s j => own (t + 1) k s j + ∑ i ∈ Ψ k, β i * w t i s j := by
      funext s j; exact hw s j
    rw [cnt_succ_eq_one_add h t k β hw, hfun, ip_add_left, ip_add_right, ip_add_right,
      ip_own_left, ip_own_left, ip_own_right, hvan k,
      ip_succ_of_vanish_right t _ _ hvan, ip_proj_eq_tot t k β hβ]
    simp [own]

private lemma cnt_pos (h : IsProcess Ψ w) (t : ℕ) (k : Fin K) : 0 < cnt w t k := by
  cases t with
  | zero =>
    rw [cnt, h.init k, tot_own]
    norm_num
  | succ t =>
    obtain ⟨β, hβ, hw⟩ := h.step t k
    rw [cnt_succ_eq_one_add h t k β hw, ← ip_proj_eq_tot t k β hβ]
    linarith [ip_self_nonneg t (fun s j => ∑ i ∈ Ψ k, β i * w t i s j)]

/-- N3. (F2) -/
theorem n3_gain (h : IsProcess Ψ w) (t : ℕ) (k j : Fin K) (hj : j ∈ Ψ k) :
    cnt w t j + 1 ≤ cnt w (t + 1) k := by
  obtain ⟨β, hβ, hw⟩ := h.step t k
  set P : ℕ → Fin K → ℝ := fun s l => ∑ i ∈ Ψ k, β i * w t i s l
  have h1 : ip t (w t j) P = cnt w t j := by
    rw [ip_sum_right, hβ j hj, cnt]
  have h2 : ip t P P = tot t P := ip_proj_eq_tot t k β hβ
  have hcs := cauchy_schwarz_ip t (w t j) P
  rw [h1, n2_mean_eq_var h t j, h2] at hcs
  have hpos := cnt_pos h t j
  have hle : cnt w t j ≤ tot t P := by nlinarith
  rw [cnt_succ_eq_one_add h t k β hw]
  linarith

/-- N4. (F3) -/
theorem n4_upper (h : IsProcess Ψ w) (t : ℕ) (k : Fin K) :
    cnt w t k ≤ K * ((t : ℝ) + 1) := by
  have hcs := cauchy_schwarz_ip t (fun _ _ => (1 : ℝ)) (w t k)
  have h1 : ip t (fun _ _ => (1 : ℝ)) (w t k) = cnt w t k := by
    simp only [ip, one_mul, cnt, tot]
  have h2 : ip t (fun (_ : ℕ) (_ : Fin K) => (1 : ℝ)) (fun (_ : ℕ) (_ : Fin K) => (1 : ℝ)) =
      K * ((t : ℝ) + 1) := by
    simp only [ip, mul_one, Finset.sum_const, Finset.card_range, Finset.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h1, h2, n2_mean_eq_var h t k] at hcs
  have hpos := cnt_pos h t k
  nlinarith

/-- The shift vector of Lemma 1. -/
def shift (w : ℕ → Fin K → ℕ → Fin K → ℝ) (z : ℕ → ℝ) : ℕ → Fin K → ℝ
  | 0, _ => z 0
  | t + 1, k => z (t + 1) * cnt w (t + 1) k - z t * (cnt w (t + 1) k - 1)

/-- N5. Lemma 1. -/
theorem n5_shift (h : IsProcess Ψ w) (z : ℕ → ℝ) (t : ℕ) (k : Fin K) :
    ip t (shift w z) (w t k) = z t * cnt w t k := by
  induction t generalizing k with
  | zero =>
    rw [h.init k, ip_own_right, cnt, h.init k, tot_own]
    simp [shift]
  | succ t ih =>
    obtain ⟨β, _, hw⟩ := h.step t k
    have hvan : ∀ j, (∑ i ∈ Ψ k, β i * w t i (t + 1) j) = 0 := fun j =>
      Finset.sum_eq_zero fun i _ => by rw [n1_support h t i (t + 1) (by omega), mul_zero]
    have hfun : w (t + 1) k = fun s j => own (t + 1) k s j + ∑ i ∈ Ψ k, β i * w t i s j := by
      funext s j; exact hw s j
    have hcnt : cnt w (t + 1) k = 1 + tot t (fun s j => ∑ i ∈ Ψ k, β i * w t i s j) :=
      cnt_succ_eq_one_add h t k β hw
    rw [hfun, ip_add_right, ip_own_right, ip_succ_of_vanish_right t _ _ hvan, ip_sum_right]
    have hsum : ∑ i ∈ Ψ k, β i * ip t (shift w z) (w t i) =
        z t * tot t (fun s j => ∑ i ∈ Ψ k, β i * w t i s j) := by
      rw [tot_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i, cnt]
      ring
    rw [hsum, shift, hcnt]
    ring

/-- N6. Weights stay on the active sets. -/
theorem n6_active (h : IsProcess Ψ w) (A : ℕ → Finset (Fin K)) (T : ℕ)
    (hA : ∀ t < T, ∀ i ∈ A (t + 1), Ψ i ⊆ A t) :
    ∀ t ≤ T, ∀ k ∈ A t, ∀ s ≤ t, ∀ j ∉ A s, w t k s j = 0 := by
  intro t
  induction t with
  | zero =>
    intro _ k hk s hs j hj
    have hs0 : s = 0 := by omega
    subst hs0
    have hjk : j ≠ k := fun hjk => hj (hjk ▸ hk)
    rw [h.init k, own]
    simp [hjk]
  | succ t ih =>
    intro ht k hk s hs j hj
    obtain ⟨β, _, hw⟩ := h.step t k
    rw [hw s j]
    by_cases hst : s = t + 1
    · subst hst
      have hjk : j ≠ k := fun hjk => hj (hjk ▸ hk)
      have hown : own (t + 1) k (t + 1) j = 0 := by simp [own, hjk]
      rw [hown, zero_add]
      exact Finset.sum_eq_zero fun i _ => by rw [n1_support h t i (t + 1) (by omega), mul_zero]
    · have hsle : s ≤ t := by omega
      have hown : own (t + 1) k s j = 0 := by simp [own, hst]
      rw [hown, zero_add]
      exact Finset.sum_eq_zero fun i hi => by
        have hiA : i ∈ A t := hA t (by omega) k hk hi
        rw [ih (by omega) i hiA s hsle j hj, mul_zero]

/-- N7. Inequality (1). -/
theorem n7_cauchy (h : IsProcess Ψ w) (z : ℕ → ℝ) (A : ℕ → Finset (Fin K)) (T : ℕ)
    (hA : ∀ t < T, ∀ i ∈ A (t + 1), Ψ i ⊆ A t) (k : Fin K) (hk : k ∈ A T) :
    z T ^ 2 * cnt w T k ≤ ∑ s ∈ range (T + 1), ∑ j ∈ A s, shift w z s j ^ 2 := by
  have hzero : ∀ s ∈ range (T + 1), ∀ j ∉ A s, w T k s j = 0 := fun s hs j hj =>
    n6_active h A T hA T le_rfl k hk s (by have := Finset.mem_range.mp hs; omega) j hj
  have hshift : z T * cnt w T k = ∑ s ∈ range (T + 1), ∑ j ∈ A s, shift w z s j * w T k s j := by
    rw [← n5_shift h z T k, ip]
    refine Finset.sum_congr rfl fun s hs => ?_
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by rw [hzero s hs j hj, mul_zero]
  have hw2 : ∑ s ∈ range (T + 1), ∑ j ∈ A s, w T k s j ^ 2 = cnt w T k := by
    rw [← n2_mean_eq_var h T k, ip]
    refine Finset.sum_congr rfl fun s hs => ?_
    have : ∑ j ∈ A s, w T k s j ^ 2 = ∑ j ∈ A s, w T k s j * w T k s j := by
      refine Finset.sum_congr rfl fun j _ => sq _
    rw [this]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by rw [hzero s hs j hj, mul_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((range (T + 1)).sigma A)
    (fun p => shift w z p.1 p.2) (fun p => w T k p.1 p.2)
  simp only [Finset.sum_sigma] at hcs
  rw [← hshift, hw2] at hcs
  have hpos := cnt_pos h T k
  nlinarith

/-- Positions observed from a set of positions. -/
def F (Ψ : Fin K → Finset (Fin K)) (S : Finset (Fin K)) : Finset (Fin K) := S.biUnion Ψ

/-- N8. Some positive power of a self-map of a finite type is idempotent. -/
theorem n8_idempotent {α : Type*} [Finite α] (f : α → α) :
    ∃ N, 1 ≤ N ∧ ∀ x, f^[N] (f^[N] x) = f^[N] x := by
  have : Finite (α → α) := inferInstance
  obtain ⟨m, n, hmn, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k])
  have hex : ∃ a d : ℕ, 1 ≤ d ∧ f^[a + d] = f^[a] := by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact ⟨m, n - m, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hlt)] using hEq.symm⟩
    · exact ⟨n, m - n, by omega, by simpa [Nat.add_sub_cancel' (le_of_lt hgt)] using hEq⟩
  rcases hex with ⟨a, d, hd, hper⟩
  have hstep : ∀ t, a ≤ t → f^[t + d] = f^[t] := by
    intro t ht
    ext x
    have hsplit : t + d = (t - a) + (a + d) := by omega
    have hsplit' : t = (t - a) + a := by omega
    calc f^[t + d] x
        = f^[(t - a) + (a + d)] x := by rw [hsplit]
      _ = f^[t - a] (f^[a + d] x) := by rw [Function.iterate_add_apply]
      _ = f^[t - a] (f^[a] x) := by rw [hper]
      _ = f^[(t - a) + a] x := by rw [← Function.iterate_add_apply]
      _ = f^[t] x := by rw [← hsplit']
  have hmul : ∀ k t, a ≤ t → f^[t + k * d] = f^[t] := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      have heq : t + (k + 1) * d = (t + k * d) + d := by ring
      rw [heq, hstep (t + k * d) (by omega), ih t ht]
  refine ⟨(a + 1) * d, ?_, ?_⟩
  · nlinarith
  · intro x
    have haN : a ≤ (a + 1) * d := by nlinarith
    have hadd := hmul (a + 1) ((a + 1) * d) haN
    rw [← Function.iterate_add_apply, hadd]

private lemma F_mono (Ψ : Fin K → Finset (Fin K)) {S₁ S₂ : Finset (Fin K)} (h : S₁ ⊆ S₂) :
    F Ψ S₁ ⊆ F Ψ S₂ := by
  intro x hx
  simp only [F, mem_biUnion] at hx ⊢
  rcases hx with ⟨y, hy, hxy⟩
  exact ⟨y, h hy, hxy⟩

private lemma F_iter_mono (Ψ : Fin K → Finset (Fin K)) (n : ℕ) {S₁ S₂ : Finset (Fin K)}
    (h : S₁ ⊆ S₂) : (F Ψ)^[n] S₁ ⊆ (F Ψ)^[n] S₂ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact F_mono Ψ ih

private lemma F_nonempty (hne : ∀ k, (Ψ k).Nonempty) {S : Finset (Fin K)} (hS : S.Nonempty) :
    (F Ψ S).Nonempty := by
  rcases hS with ⟨k, hk⟩
  rcases hne k with ⟨j, hj⟩
  exact ⟨j, mem_biUnion.mpr ⟨k, hk, hj⟩⟩

private lemma F_iter_nonempty (hne : ∀ k, (Ψ k).Nonempty) (n : ℕ) {S : Finset (Fin K)}
    (hS : S.Nonempty) : ((F Ψ)^[n] S).Nonempty := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact F_nonempty hne ih

private lemma F_comm_iter (Ψ : Fin K → Finset (Fin K)) (m n : ℕ) (S : Finset (Fin K)) :
    (F Ψ)^[m] ((F Ψ)^[n] S) = (F Ψ)^[n] ((F Ψ)^[m] S) := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]

private lemma G_iter_mul (Ψ : Fin K → Finset (Fin K)) {N : ℕ}
    (hidem : ∀ S, (F Ψ)^[N] ((F Ψ)^[N] S) = (F Ψ)^[N] S) :
    ∀ m, 1 ≤ m → ∀ S, (F Ψ)^[N * m] S = (F Ψ)^[N] S := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro S
    cases m with
    | zero => simp
    | succ m =>
      have hmul : N * (m + 1 + 1) = N + N * (m + 1) := by ring
      rw [hmul, Function.iterate_add_apply, ih (by omega), hidem]

/-- N9. Section A3: active sets in which every position reaches all of the set N generations earlier. -/
theorem n9_sets (hK : 1 ≤ K) (hne : ∀ k, (Ψ k).Nonempty) :
    ∃ N, 1 ≤ N ∧ ∀ T, N ∣ T → ∃ A : ℕ → Finset (Fin K),
      (∀ t ≤ T + N, (A t).Nonempty) ∧ (∀ t < T + N, F Ψ (A (t + 1)) = A t) ∧
      (∀ t ≤ T, ∀ i ∈ A (t + N), (F Ψ)^[N] {i} = A t) := by
  obtain ⟨N, hN, hidem⟩ := n8_idempotent (F Ψ)
  set G : Finset (Fin K) → Finset (Fin K) := (F Ψ)^[N] with hG_def
  let C : Finset (Finset (Fin K)) := univ.filter (fun S => S.Nonempty ∧ G S = S)
  have huniv_ne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hC_ne : C.Nonempty := by
    refine ⟨G univ, mem_filter.mpr ⟨mem_univ _, ?_, hidem univ⟩⟩
    exact F_iter_nonempty hne N huniv_ne
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image C Finset.card hC_ne
  have hS_props : S.Nonempty ∧ G S = S := (mem_filter.mp hS_mem).2
  have hS_ne : S.Nonempty := hS_props.1
  have hGS : G S = S := hS_props.2
  have hmin_eq : ∀ U : Finset (Fin K), U.Nonempty → G U = U → U ⊆ S → U = S := by
    intro U hU_ne hGU hUS
    have hU_mem : U ∈ C := mem_filter.mpr ⟨mem_univ _, hU_ne, hGU⟩
    exact Finset.eq_of_subset_of_card_le hUS (hS_min U hU_mem)
  -- Lemma 2: for every q ≥ 0 and i ∈ F^[q] S, we have G {i} = F^[q] S.
  have hlem2 : ∀ (q : ℕ) (i : Fin K), i ∈ (F Ψ)^[q] S → G {i} = (F Ψ)^[q] S := by
    intro q i hi
    have hsub : G {i} ⊆ (F Ψ)^[q] S := by
      have h1 : G {i} ⊆ G ((F Ψ)^[q] S) :=
        F_iter_mono Ψ N (singleton_subset_iff.mpr hi)
      rw [hG_def, F_comm_iter, ← hG_def, hGS] at h1
      exact h1
    let m : ℕ := q + 1
    have hm : 1 ≤ m := by omega
    have hq_le : q ≤ N * m := by
      calc q ≤ m := by omega
        _ = 1 * m := by simp
        _ ≤ N * m := Nat.mul_le_mul_right m hN
    let U : Finset (Fin K) := (F Ψ)^[N * m - q] (G {i})
    have hU_ne : U.Nonempty := by
      apply F_iter_nonempty hne (N * m - q)
      exact F_iter_nonempty hne N (singleton_nonempty i)
    have hGU : G U = U := by
      change (F Ψ)^[N] ((F Ψ)^[N * m - q] ((F Ψ)^[N] {i})) = (F Ψ)^[N * m - q] ((F Ψ)^[N] {i})
      rw [F_comm_iter]
      exact congrArg ((F Ψ)^[N * m - q]) (hidem {i})
    have hUS : U ⊆ S := by
      have h1 : U ⊆ (F Ψ)^[N * m - q] ((F Ψ)^[q] S) :=
        F_iter_mono Ψ (N * m - q) hsub
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hq_le,
          G_iter_mul Ψ hidem m hm S, ← hG_def, hGS] at h1
      exact h1
    have hU_eq_S : U = S := hmin_eq U hU_ne hGU hUS
    have happly := congrArg ((F Ψ)^[q]) hU_eq_S
    change (F Ψ)^[q] ((F Ψ)^[N * m - q] ((F Ψ)^[N] {i})) = (F Ψ)^[q] S at happly
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hq_le,
        G_iter_mul Ψ hidem m hm ((F Ψ)^[N] {i})] at happly
    rw [← hG_def, hidem] at happly
    exact happly
  refine ⟨N, hN, ?_⟩
  intro T _hT
  refine ⟨fun t => (F Ψ)^[T + N - t] S, ?_, ?_, ?_⟩
  · intro t _ht
    exact F_iter_nonempty hne (T + N - t) hS_ne
  · intro t ht
    dsimp only
    have hstep : T + N - t = (T + N - (t + 1)) + 1 := by omega
    rw [hstep, Function.iterate_succ_apply']
  · intro t ht i hi
    dsimp only at hi ⊢
    have h1 : T + N - (t + N) = T - t := by omega
    have h2 : T + N - t = (T - t) + N := by omega
    rw [h1] at hi
    rw [h2, Function.iterate_add_apply, ← hG_def, hGS]
    exact hlem2 (T - t) i hi

/-- N10. A chain of n observations gains at least n signals. -/
theorem n10_chain (h : IsProcess Ψ w) (n t : ℕ) (i j : Fin K) (hj : j ∈ (F Ψ)^[n] {i}) :
    cnt w t j + n ≤ cnt w (t + n) i := by
  induction n generalizing t i j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mem_singleton] at hj
    subst hj
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hj
    simp only [F, mem_biUnion] at hj
    obtain ⟨k, hk, hjk⟩ := hj
    have h1 := n3_gain h t k j hjk
    have h2 := ih (t + 1) i k hk
    have hadd : t + 1 + n = t + (n + 1) := by omega
    rw [hadd] at h2
    push_cast
    linarith

/-- The statement proved in Analytic.lean (`analytic_lemma`), named here and proved in `analyticLemma_holds`. -/
noncomputable def zfac' (K t₁ : ℕ) (m : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ Ioc t₁ t, (1 - (1 - 1 / (K : ℝ)) / m s)

def AnalyticLemma : Prop := ∀ (K N t₁ : ℕ) (a : ℝ), 2 ≤ K → 1 ≤ N → 2 ≤ t₁ →
    2 - 1 / (K : ℝ) < a → a ≤ 2 →
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ m : ℕ → ℝ,
      (∀ t, t₁ ≤ t → t < T + N → m t ≤ m (t + 1)) →
      (∀ t, t₁ ≤ t → t ≤ T + N → a * t ≤ m t ∧ m t ≤ K * ((t : ℝ) + 1)) →
      (K : ℝ) * ((t₁ : ℝ) + 1)
        + K * ∑ t ∈ Ioc t₁ T, zfac' K t₁ m (t - 1) ^ 2
            * (1 / (K : ℝ) + (1 - 1 / (K : ℝ)) * ((m (t + N) - m t) / m t)) ^ 2
        < a * T * zfac' K t₁ m T ^ 2

/-- N11. Sections A4 to A6 for K ≥ 2 and no empty observation set. -/
theorem n11_core (hL : AnalyticLemma) (h : IsProcess Ψ w) (hK : 2 ≤ K) (hne : ∀ k, (Ψ k).Nonempty)
    (a : ℝ) (ha : 2 - 1 / (K : ℝ) < a) (ha2 : a ≤ 2) (t₀ : ℕ) :
    ¬ ∀ k, ∀ t ≥ t₀, a * t ≤ cnt w t k := by
  intro hlow
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hγ_nonneg : 0 ≤ 1 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hKpos]; exact_mod_cast hK1
    linarith
  have ha_pos : 0 < a := by
    have : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hKpos]; exact_mod_cast hK1
    linarith
  obtain ⟨N, hN, hsets⟩ := n9_sets (Ψ := Ψ) hK1 hne
  let t₁ : ℕ := max t₀ 2
  have ht₁_2 : 2 ≤ t₁ := le_max_right _ _
  have ht₁_0 : t₀ ≤ t₁ := le_max_left _ _
  obtain ⟨T₀, hT₀⟩ := hL K N t₁ a hK hN ht₁_2 ha ha2
  let T : ℕ := N * max T₀ t₁
  have hT_ge_T₀ : T₀ ≤ T :=
    (le_max_left T₀ t₁).trans <| by
      simpa using Nat.mul_le_mul_right (max T₀ t₁) hN
  have hT_ge_t₁ : t₁ ≤ T :=
    (le_max_right T₀ t₁).trans <| by
      simpa using Nat.mul_le_mul_right (max T₀ t₁) hN
  obtain ⟨A, hAne, hAF, hAchain⟩ := hsets T ⟨max T₀ t₁, rfl⟩
  have hAsub : ∀ t < T + N, ∀ i ∈ A (t + 1), Ψ i ⊆ A t := by
    intro t ht i hi j hj
    rw [← hAF t ht]
    exact Finset.mem_biUnion.mpr ⟨i, hi, hj⟩
  let m : ℕ → ℝ := fun t => if ht : t ≤ T + N then (A t).inf' (hAne t ht) (cnt w t) else 0
  have hm_mono : ∀ t, t₁ ≤ t → t < T + N → m t ≤ m (t + 1) := by
    intro t _ ht
    have ht1 : t ≤ T + N := ht.le
    have ht2 : t + 1 ≤ T + N := by omega
    simp only [m, dite_eq_left ht1, dite_eq_left ht2]
    refine Finset.le_inf' _ _ fun i hi => ?_
    obtain ⟨j, hj⟩ := hne i
    have hjA : j ∈ A t := hAsub t ht i hi hj
    have hinf : (A t).inf' (hAne t ht1) (cnt w t) ≤ cnt w t j := Finset.inf'_le _ hjA
    have hgain : cnt w t j + 1 ≤ cnt w (t + 1) i := n3_gain h t i j hj
    linarith
  have hm_bounds : ∀ t, t₁ ≤ t → t ≤ T + N → a * t ≤ m t ∧ m t ≤ K * ((t : ℝ) + 1) := by
    intro t ht_lo ht_hi
    simp only [m, dite_eq_left ht_hi]
    constructor
    · exact Finset.le_inf' _ _ fun j _ => hlow j t (by omega)
    · obtain ⟨j, hj⟩ := hAne t ht_hi
      exact (Finset.inf'_le _ hj).trans (n4_upper h t j)
  have hcnt_le_mN : ∀ t ≤ T, ∀ j ∈ A t, cnt w t j ≤ m (t + N) := by
    intro t ht j hj
    have htN : t + N ≤ T + N := by omega
    simp only [m, dite_eq_left htN]
    refine Finset.le_inf' _ _ fun i hi => ?_
    have hreach : j ∈ (F Ψ)^[N] {i} := by rwa [hAchain t ht i hi]
    have hch := n10_chain h N t i j hreach
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hanalytic := hT₀ T hT_ge_T₀ m hm_mono hm_bounds
  let z : ℕ → ℝ := zfac' K t₁ m
  have hz_le : ∀ s ≤ t₁, z s = 1 := by
    intro s hs
    simp [z, zfac', Finset.Ioc_eq_empty (by omega : ¬ t₁ < s)]
  obtain ⟨k, hk⟩ := hAne T (by omega)
  have hcauchy := n7_cauchy h z A T (fun t ht => hAsub t (by omega)) k hk
  have hlow_T : a * T * z T ^ 2 ≤ z T ^ 2 * cnt w T k := by
    have := hlow k T (by omega)
    nlinarith [sq_nonneg (z T)]
  have hsplit : ∑ s ∈ range (T + 1), ∑ j ∈ A s, shift w z s j ^ 2 =
      (∑ s ∈ range (t₁ + 1), ∑ j ∈ A s, shift w z s j ^ 2) +
      (∑ t ∈ Ioc t₁ T, ∑ j ∈ A t, shift w z t j ^ 2) := by
    have hunion : range (T + 1) = range (t₁ + 1) ∪ Ioc t₁ T := by
      ext s; simp only [mem_range, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (range (t₁ + 1)) (Ioc t₁ T) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [mem_range, mem_Ioc] at hs1 hs2; omega
    rw [hunion, sum_union hdisj]
  have hpart1 : ∑ s ∈ range (t₁ + 1), ∑ j ∈ A s, shift w z s j ^ 2 ≤ (K : ℝ) * ((t₁ : ℝ) + 1) := by
    calc ∑ s ∈ range (t₁ + 1), ∑ j ∈ A s, shift w z s j ^ 2
        ≤ ∑ s ∈ range (t₁ + 1), ∑ _j ∈ A s, (1 : ℝ) := by
          refine sum_le_sum fun s hs => sum_le_sum fun j _ => ?_
          have hs_le : s ≤ t₁ := by simp only [mem_range] at hs; omega
          have hsh : shift w z s j = 1 := by
            cases s with
            | zero => simp [shift, hz_le 0 (by omega)]
            | succ s' => simp [shift, hz_le (s' + 1) hs_le, hz_le s' (by omega)]
          simp [hsh]
      _ ≤ ∑ _s ∈ range (t₁ + 1), (K : ℝ) := by
          refine sum_le_sum fun s _ => ?_
          simp only [sum_const, nsmul_eq_mul, mul_one]
          have hcard : (A s).card ≤ K := by
            simpa using Finset.card_le_univ (A s)
          exact_mod_cast hcard
      _ = (K : ℝ) * ((t₁ : ℝ) + 1) := by
          simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  have hpart2 : ∑ t ∈ Ioc t₁ T, ∑ j ∈ A t, shift w z t j ^ 2 ≤
      (K : ℝ) * ∑ t ∈ Ioc t₁ T, z (t - 1) ^ 2
        * (1 / (K : ℝ) + (1 - 1 / (K : ℝ)) * ((m (t + N) - m t) / m t)) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ht_lo, ht_hi⟩ := mem_Ioc.mp ht
    have hm_t_lo : a * t ≤ m t := (hm_bounds t ht_lo.le (by omega)).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hm_pos : 0 < m t := by nlinarith
    have hz_step : z t = z (t - 1) * (1 - (1 - 1 / (K : ℝ)) / m t) := by
      have ht1 : t = (t - 1) + 1 := by omega
      dsimp only [z, zfac']
      conv_lhs => rw [ht1]
      rw [Finset.prod_Ioc_succ_top (by omega : t₁ ≤ t - 1), ← ht1]
    have hterm : ∀ j ∈ A t, shift w z t j ^ 2 ≤
        z (t - 1) ^ 2 * (1 / (K : ℝ) + (1 - 1 / (K : ℝ)) * ((m (t + N) - m t) / m t)) ^ 2 := by
      intro j hj
      have hcnt_lo : m t ≤ cnt w t j := by
        simp only [m, dite_eq_left (by omega : t ≤ T + N)]
        exact Finset.inf'_le _ hj
      have hcnt_hi : cnt w t j ≤ m (t + N) := hcnt_le_mN t ht_hi j hj
      set x : ℝ := (cnt w t j - m t) / m t
      set δ : ℝ := (m (t + N) - m t) / m t
      set γ : ℝ := 1 - 1 / (K : ℝ)
      have hx_nn : 0 ≤ x := div_nonneg (by linarith) hm_pos.le
      have hx_le : x ≤ δ := div_le_div_of_nonneg_right (by linarith) hm_pos.le
      have hsh : shift w z t j = z (t - 1) * (1 / (K : ℝ) - γ * x) := by
        have ht1 : t = (t - 1) + 1 := by omega
        rw [ht1, shift, ← ht1, hz_step]
        dsimp [x, γ]
        field_simp [hm_pos.ne']
        ring
      have habs : |1 / (K : ℝ) - γ * x| ≤ 1 / (K : ℝ) + γ * δ := by
        rw [abs_le]
        have h1K : 0 ≤ 1 / (K : ℝ) := by positivity
        constructor <;> nlinarith
      rw [hsh, mul_pow]
      have hsq : (1 / (K : ℝ) - γ * x) ^ 2 ≤ (1 / (K : ℝ) + γ * δ) ^ 2 := by
        rw [← sq_abs (1 / (K : ℝ) - γ * x)]
        exact sq_le_sq' (by linarith [abs_nonneg (1 / (K : ℝ) - γ * x)]) habs
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    calc ∑ j ∈ A t, shift w z t j ^ 2
        ≤ ∑ _j ∈ A t, z (t - 1) ^ 2
            * (1 / (K : ℝ) + (1 - 1 / (K : ℝ)) * ((m (t + N) - m t) / m t)) ^ 2 :=
          sum_le_sum hterm
      _ = ((A t).card : ℝ) * (z (t - 1) ^ 2
            * (1 / (K : ℝ) + (1 - 1 / (K : ℝ)) * ((m (t + N) - m t) / m t)) ^ 2) := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (z (t - 1) ^ 2
            * (1 / (K : ℝ) + (1 - 1 / (K : ℝ)) * ((m (t + N) - m t) / m t)) ^ 2) := by
          gcongr
          have hcard : (A t).card ≤ K := by simpa using Finset.card_le_univ (A t)
          exact_mod_cast hcard
  linarith

/-- N12. The theorem: some position has liminf cnt/t ≤ 2 - 1/K. -/
theorem n12_main (hL : AnalyticLemma) (h : IsProcess Ψ w) (hK : 1 ≤ K) :
    ∃ k, ∀ a : ℝ, 2 - 1 / (K : ℝ) < a → ∃ᶠ t : ℕ in atTop, cnt w t k < a * t := by
  by_cases hK1 : K = 1
  · subst hK1
    refine ⟨⟨0, by omega⟩, fun a ha => ?_⟩
    simp only [Nat.cast_one, div_one] at ha
    have hpos : 0 < a - 1 := by linarith
    refine (eventually_atTop.mpr ?_).frequently
    obtain ⟨T, hT⟩ := exists_nat_gt (1 / (a - 1))
    refine ⟨T, fun t ht => ?_⟩
    have hup := n4_upper h t ⟨0, by omega⟩
    simp only [Nat.cast_one, one_mul] at hup
    have ht_gt : 1 / (a - 1) < (t : ℝ) := hT.trans_le (by exact_mod_cast ht)
    have h1 : 1 < (a - 1) * (t : ℝ) := by
      rw [div_lt_iff₀ hpos] at ht_gt; linarith
    linarith
  · have hK2 : 2 ≤ K := by omega
    by_cases hne : ∀ k, (Ψ k).Nonempty
    · by_contra hall
      push Not at hall
      have hchoice : ∀ k : Fin K, ∃ (a : ℝ) (t₀ : ℕ), 2 - 1 / (K : ℝ) < a ∧
          ∀ t ≥ t₀, a * t ≤ cnt w t k := by
        intro k
        obtain ⟨a, ha, hnf⟩ := hall k
        obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hnf
        exact ⟨a, t₀, ha, ht₀⟩
      choose ak tk hak htk using hchoice
      have hk0 : (⟨0, by omega⟩ : Fin K) ∈ (univ : Finset (Fin K)) := mem_univ _
      let a₀ : ℝ := univ.inf' ⟨⟨0, by omega⟩, hk0⟩ ak
      let t₀ : ℕ := univ.sup tk
      have ha₀ : 2 - 1 / (K : ℝ) < a₀ := (Finset.lt_inf'_iff _).mpr fun k _ => hak k
      let a : ℝ := min a₀ 2
      have ha : 2 - 1 / (K : ℝ) < a := by
        refine lt_min ha₀ ?_
        have : (0 : ℝ) < 1 / (K : ℝ) := by
          have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          positivity
        linarith
      have ha2 : a ≤ 2 := min_le_right _ _
      refine n11_core hL h hK2 hne a ha ha2 t₀ fun k t ht => ?_
      have h1 : a ≤ ak k := (min_le_left _ _).trans (Finset.inf'_le _ (mem_univ k))
      have h2 : tk k ≤ t := (Finset.le_sup (mem_univ k)).trans ht
      exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg t)).trans (htk k t h2)
    · push Not at hne
      obtain ⟨k, hk⟩ := hne
      have hcnt1 : ∀ t : ℕ, cnt w t k = 1 := by
        intro t
        cases t with
        | zero => simp [cnt, tot, h.init, own, Finset.filter_eq']
        | succ t =>
          obtain ⟨β, _, hw⟩ := h.step t k
          have heq : w (t + 1) k = own (t + 1) k := by
            funext s j; rw [hw s j, hk]; simp
          rw [cnt, heq, tot, sum_range_succ]
          have h0 : ∑ s ∈ range (t + 1), ∑ j : Fin K, own (t + 1) k s j = 0 :=
            sum_eq_zero fun s hs => sum_eq_zero fun j _ => by
              simp [own, (mem_range.mp hs).ne]
          rw [h0, zero_add]
          simp [own]
      refine ⟨k, fun a ha => ?_⟩
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have ha_pos : 0 < a := by
        have : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hKpos]; exact_mod_cast hK
        linarith
      refine (eventually_atTop.mpr ?_).frequently
      obtain ⟨T, hT⟩ := exists_nat_gt (1 / a)
      refine ⟨T, fun t ht => ?_⟩
      rw [hcnt1 t]
      have ht_gt : 1 / a < (t : ℝ) := hT.trans_le (by exact_mod_cast ht)
      rw [div_lt_iff₀ ha_pos] at ht_gt
      linarith

/-- N13. The question: it is impossible that from some generation on every position gains more than two. -/
theorem n13_increments (hL : AnalyticLemma) (h : IsProcess Ψ w) (hK : 1 ≤ K) :
    ¬ ∀ k, ∀ᶠ t : ℕ in atTop, 2 < cnt w (t + 1) k - cnt w t k := by
  intro hinc
  obtain ⟨k, hk⟩ := n12_main hL h hK
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hinc k)
  have hlin : ∀ n : ℕ, cnt w t₀ k + 2 * (n : ℝ) ≤ cnt w (t₀ + n) k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := ht₀ (t₀ + n) (Nat.le_add_right _ _)
      have : t₀ + (n + 1) = (t₀ + n) + 1 := by omega
      rw [this]
      push_cast
      linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let a : ℝ := 2 - 1 / (2 * (K : ℝ))
  have ha : 2 - 1 / (K : ℝ) < a := by
    have : 1 / (2 * (K : ℝ)) < 1 / (K : ℝ) :=
      div_lt_div_of_pos_left one_pos hKpos (by linarith)
    dsimp [a]; linarith
  have h2a_pos : 0 < 2 - a := by
    dsimp [a]
    have : 0 < 1 / (2 * (K : ℝ)) := by positivity
    linarith
  obtain ⟨T, hT⟩ := exists_nat_gt ((2 * (t₀ : ℝ) - cnt w t₀ k) / (2 - a))
  obtain ⟨t, ht_ge, ht_lt⟩ := Filter.frequently_atTop.mp (hk a ha) (max t₀ T)
  have ht_ge_t₀ : t₀ ≤ t := (le_max_left _ _).trans ht_ge
  have ht_ge_T : T ≤ t := (le_max_right _ _).trans ht_ge
  have hcnt_lb : cnt w t₀ k + 2 * ((t - t₀ : ℕ) : ℝ) ≤ cnt w t k := by
    have := hlin (t - t₀)
    rwa [Nat.add_sub_of_le ht_ge_t₀] at this
  rw [Nat.cast_sub ht_ge_t₀] at hcnt_lb
  have ht_gt : (2 * (t₀ : ℝ) - cnt w t₀ k) / (2 - a) < (t : ℝ) :=
    hT.trans_le (by exact_mod_cast ht_ge_T)
  rw [div_lt_iff₀ h2a_pos] at ht_gt
  linarith

/-- Helper for N14: the normal equations always have a solution, by orthogonal projection onto the
span of the observed weight vectors in Euclidean space. -/
private lemma exists_normal_eq {t : ℕ} (S : Finset (Fin K)) (v : Fin K → ℕ → Fin K → ℝ) :
    ∃ β : Fin K → ℝ, ∀ j ∈ S, ∑ i ∈ S, β i * ip t (v j) (v i) = tot t (v j) := by
  let E := EuclideanSpace ℝ (Fin (t + 1) × Fin K)
  let toE : (ℕ → Fin K → ℝ) → E := fun u =>
    WithLp.toLp 2 (fun p : Fin (t + 1) × Fin K => u p.1.val p.2)
  have hip : ∀ u₁ u₂ : ℕ → Fin K → ℝ, inner ℝ (toE u₁) (toE u₂) = ip t u₁ u₂ := by
    intro u₁ u₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ p : Fin (t + 1) × Fin K, u₂ p.1.val p.2 * u₁ p.1.val p.2 = _
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun s => ∑ y : Fin K, u₂ s y * u₁ s y) (t + 1)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
  have htot : ∀ u : ℕ → Fin K → ℝ, inner ℝ (toE u) (toE (fun _ _ => 1)) = tot t u := by
    intro u
    exact (hip u (fun _ _ => 1)).trans (by simp [ip, tot])
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range (fun i : S => toE (v i.val)))
  let b : E := toE (fun _ _ => 1)
  let p : E := U.starProjection b
  have hp_mem : p ∈ Submodule.span ℝ (Set.range (fun i : S => toE (v i.val))) :=
    (U.orthogonalProjectionOnto b).property
  rw [Submodule.mem_span_range_iff_exists_fun] at hp_mem
  obtain ⟨c, hc⟩ := hp_mem
  refine ⟨fun i => if hi : i ∈ S then c ⟨i, hi⟩ else 0, ?_⟩
  intro j hj
  have hjU : toE (v j) ∈ U := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have horth : inner ℝ (b - p) (toE (v j)) = 0 :=
    Submodule.starProjection_inner_eq_zero b (toE (v j)) hjU
  have heq : inner ℝ (toE (v j)) p = inner ℝ (toE (v j)) b := by
    rw [real_inner_comm] at horth
    rw [inner_sub_right] at horth
    linarith
  rw [← hc, inner_sum] at heq
  rw [htot] at heq
  rw [← heq]
  have hsum :
      ∑ i ∈ S, (if hi : i ∈ S then c ⟨i, hi⟩ else 0) * ip t (v j) (v i) =
      ∑ i : S, c i * ip t (v j) (v i.val) := by
    rw [← Finset.sum_attach S]
    simp
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, hip]

/-- N14. The process exists for all observation sets. -/
theorem n14_exists (Ψ : Fin K → Finset (Fin K)) : ∃ w, IsProcess Ψ w := by
  let stepFn : ℕ → (Fin K → ℕ → Fin K → ℝ) → (Fin K → ℕ → Fin K → ℝ) := fun t wt k =>
    let β := Classical.choose (exists_normal_eq (t := t) (Ψ k) wt)
    fun s j => own (t + 1) k s j + ∑ i ∈ Ψ k, β i * wt i s j
  let w : ℕ → Fin K → ℕ → Fin K → ℝ := Nat.rec (own 0) stepFn
  refine ⟨w, fun _ => rfl, fun t k => ?_⟩
  refine ⟨Classical.choose (exists_normal_eq (t := t) (Ψ k) (w t)), ?_, fun _ _ => rfl⟩
  exact Classical.choose_spec (exists_normal_eq (t := t) (Ψ k) (w t))

/-- Recursion for `cnt` in the complete network. -/
private noncomputable def completeR (K : ℕ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => 1 + (K : ℝ) * completeR K t ^ 2 / ((K : ℝ) * completeR K t - ((K : ℝ) - 1))

/-- N15. The complete network attains the bound. -/
theorem n15_complete (h : IsProcess (fun _ : Fin K => univ) w) (hK : 1 ≤ K) (k : Fin K) :
    Tendsto (fun t => cnt w (t + 1) k - cnt w t k) atTop (nhds (2 - 1 / (K : ℝ))) := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hlb : ∀ t : ℕ, (t : ℝ) + 1 ≤ completeR K t := by
    intro t
    induction t with
    | zero => simp [completeR]
    | succ t ih =>
      have hr1 : 1 ≤ completeR K t := by
        have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
      have hd : 0 < (K : ℝ) * completeR K t - ((K : ℝ) - 1) := by nlinarith
      have hdiff : completeR K (t + 1) - completeR K t =
          1 + ((K : ℝ) - 1) * completeR K t / ((K : ℝ) * completeR K t - ((K : ℝ) - 1)) := by
        simp only [completeR]
        field_simp [hd.ne']
        ring
      have hfrac : 0 ≤ ((K : ℝ) - 1) * completeR K t / ((K : ℝ) * completeR K t - ((K : ℝ) - 1)) :=
        div_nonneg (by nlinarith) hd.le
      push_cast
      linarith
  have hstate : ∀ t : ℕ,
      (∀ j : Fin K, cnt w t j = completeR K t) ∧
      (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ip t (w t j₁) (w t j₂) = completeR K t - 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
      · simp [cnt, tot, h.init, own, completeR, Finset.filter_eq']
      · simp [ip, h.init, own, completeR, hne.symm]
    | succ t ih =>
      obtain ⟨ih_cnt, ih_off⟩ := ih
      set r : ℝ := completeR K t
      set d : ℝ := (K : ℝ) * r - ((K : ℝ) - 1)
      set β₀ : ℝ := r / d
      have hr1 : 1 ≤ r := by
        have := hlb t
        have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
      have hd : 0 < d := by dsimp [d]; nlinarith
      have hip_eq : ∀ j i : Fin K, ip t (w t j) (w t i) = (r - 1) + if i = j then 1 else 0 := by
        intro j i
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl, n2_mean_eq_var h, ih_cnt]
          ring
        · rw [ite_eq_right hij, ih_off j i (Ne.symm hij)]
          ring
      have hw_eq : ∀ (m : Fin K) s j, w (t + 1) m s j = own (t + 1) m s j + ∑ i : Fin K, β₀ * w t i s j := by
        intro m
        obtain ⟨β, hnorm, hw⟩ := h.step t m
        have hlin : ∀ j : Fin K, (r - 1) * (∑ i : Fin K, β i) + β j = r := by
          intro j
          have hj := hnorm j (mem_univ j)
          simp_rw [hip_eq j] at hj
          have htot_j : tot t (w t j) = r := ih_cnt j
          rw [htot_j] at hj
          have : ∑ i : Fin K, β i * ((r - 1) + if i = j then 1 else 0) =
              (r - 1) * (∑ i : Fin K, β i) + β j := by
            simp_rw [mul_add, sum_add_distrib, ← sum_mul]
            simp [mul_comm]
          linarith
        have hsum_eq : d * (∑ i : Fin K, β i) = (K : ℝ) * r := by
          have := congr_arg (fun f : Fin K → ℝ => ∑ j : Fin K, f j) (funext hlin)
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
          dsimp [d]
          linarith
        have hS : ∑ i : Fin K, β i = (K : ℝ) * r / d := by
          rw [eq_div_iff hd.ne']
          linarith
        have hβ : ∀ j : Fin K, β j = β₀ := by
          intro j
          have := hlin j
          rw [hS] at this
          dsimp [β₀, d] at this ⊢
          have hd' : (K : ℝ) * r - ((K : ℝ) - 1) ≠ 0 := hd.ne'
          have hbj : β j = r - (r - 1) * ((K : ℝ) * r / ((K : ℝ) * r - ((K : ℝ) - 1))) := by linarith
          rw [hbj, sub_eq_iff_eq_add]
          have : (r - 1) * ((K : ℝ) * r / ((K : ℝ) * r - ((K : ℝ) - 1))) +
              r / ((K : ℝ) * r - ((K : ℝ) - 1)) = r := by
            rw [← mul_div_assoc, ← add_div, div_eq_iff hd']
            ring
          linarith
        intro s j
        rw [hw s j]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [hβ i]
      set P : ℕ → Fin K → ℝ := fun s j => ∑ i : Fin K, β₀ * w t i s j
      have hP_top : ∀ j : Fin K, P (t + 1) j = 0 := by
        intro j
        simp [P, n1_support h t _ (t + 1) (Nat.lt_succ_self t) j]
      have htot_P : tot (t + 1) P = completeR K (t + 1) - 1 := by
        rw [tot, sum_range_succ]
        have hzero : ∑ j : Fin K, P (t + 1) j = 0 := by simp [hP_top]
        rw [hzero, add_zero]
        have hswap : ∑ s ∈ range (t + 1), ∑ j : Fin K, P s j =
            ∑ i : Fin K, β₀ * tot t (w t i) := by
          simp only [P, tot, mul_sum]
          calc ∑ s ∈ range (t + 1), ∑ j : Fin K, ∑ i : Fin K, β₀ * w t i s j
              = ∑ s ∈ range (t + 1), ∑ i : Fin K, ∑ j : Fin K, β₀ * w t i s j :=
                sum_congr rfl fun s _ => sum_comm
            _ = ∑ i : Fin K, ∑ s ∈ range (t + 1), ∑ j : Fin K, β₀ * w t i s j := sum_comm
        rw [show (∑ s ∈ range (t + 1), ∑ j : Fin K, P s j) = ∑ i : Fin K, β₀ * tot t (w t i) from hswap]
        simp_rw [show ∀ i : Fin K, tot t (w t i) = r from ih_cnt]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, completeR]
        dsimp [β₀, r, d]
        field_simp [hd.ne']
        ring
      have hown_tot : ∀ m : Fin K, tot (t + 1) (own (t + 1) m) = 1 := by
        intro m
        rw [tot, sum_range_succ]
        have h0 : ∑ s ∈ range (t + 1), ∑ j : Fin K, own (t + 1) m s j = 0 := by
          refine sum_eq_zero fun s hs => sum_eq_zero fun j _ => ?_
          have hne : s ≠ t + 1 := (mem_range.mp hs).ne
          simp [own, hne]
        rw [h0, zero_add]
        simp [own]
      refine ⟨fun m => ?_, fun j₁ j₂ hne => ?_⟩
      · have : cnt w (t + 1) m = tot (t + 1) (own (t + 1) m) + tot (t + 1) P := by
          simp only [cnt, tot, hw_eq m, P, sum_add_distrib]
        rw [this, hown_tot m, htot_P]
        ring
      · have hred : ip (t + 1) (w (t + 1) j₁) (w (t + 1) j₂) = ip t P P := by
          rw [ip, sum_range_succ]
          have htop : ∑ j : Fin K, w (t + 1) j₁ (t + 1) j * w (t + 1) j₂ (t + 1) j = 0 := by
            refine sum_eq_zero fun j _ => ?_
            rw [hw_eq j₁, hw_eq j₂]
            change (own (t + 1) j₁ (t + 1) j + P (t + 1) j) *
              (own (t + 1) j₂ (t + 1) j + P (t + 1) j) = 0
            rw [hP_top j, add_zero, add_zero]
            by_cases h1 : j = j₁
            · subst h1; simp [own, hne]
            · simp [own, h1]
          rw [htop, add_zero, ip]
          refine sum_congr rfl fun s hs => sum_congr rfl fun j _ => ?_
          have hsne : s ≠ t + 1 := (mem_range.mp hs).ne
          rw [hw_eq j₁, hw_eq j₂]
          change (own (t + 1) j₁ s j + P s j) * (own (t + 1) j₂ s j + P s j) = P s j * P s j
          simp [own, hsne]
        rw [hred]
        have hsum_P : ip t P P = ∑ i : Fin K, β₀ * (∑ i' : Fin K, β₀ * ip t (w t i) (w t i')) := by
          simp only [ip, P]
          have h1 : ∀ s j, (∑ i : Fin K, β₀ * w t i s j) * (∑ i' : Fin K, β₀ * w t i' s j) =
              ∑ i : Fin K, ∑ i' : Fin K, β₀ * (β₀ * (w t i s j * w t i' s j)) := by
            intro s j
            rw [sum_mul]
            refine sum_congr rfl fun i _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun i' _ => by ring
          simp_rw [h1]
          rw [sum_comm]
          have : ∑ j : Fin K, ∑ s ∈ range (t + 1), ∑ i : Fin K, ∑ i' : Fin K,
              β₀ * (β₀ * (w t i s j * w t i' s j)) =
              ∑ i : Fin K, ∑ i' : Fin K, β₀ * (β₀ * ∑ s ∈ range (t + 1), ∑ j : Fin K, w t i s j * w t i' s j) := by
            trans ∑ s ∈ range (t + 1), ∑ i : Fin K, ∑ i' : Fin K, ∑ j : Fin K,
                β₀ * (β₀ * (w t i s j * w t i' s j))
            · rw [sum_comm]
              refine sum_congr rfl fun s _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun i _ => ?_
              rw [sum_comm]
            · rw [sum_comm]
              refine sum_congr rfl fun i _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun i' _ => ?_
              simp_rw [mul_sum]
          rw [this]
          simp_rw [mul_sum]
        rw [hsum_P]
        have hinner : ∀ i : Fin K, ∑ i' : Fin K, β₀ * ip t (w t i) (w t i') = r := by
          intro i
          simp_rw [hip_eq i, mul_add, sum_add_distrib, ← sum_mul]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
            sum_ite_eq', mem_univ, ite_true]
          have hd' : (K : ℝ) * r - ((K : ℝ) - 1) ≠ 0 := hd.ne'
          dsimp [β₀, d]
          have : (K : ℝ) * (r / ((K : ℝ) * r - ((K : ℝ) - 1))) * (r - 1) +
              r / ((K : ℝ) * r - ((K : ℝ) - 1)) = r := by
            field_simp [hd']
            ring
          exact this
        simp_rw [hinner]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, completeR]
        dsimp [β₀, r, d]
        field_simp [hd.ne']
        ring
  have hdiff_eq : ∀ t : ℕ, cnt w (t + 1) k - cnt w t k =
      (2 - 1 / (K : ℝ)) +
      ((K : ℝ) - 1) ^ 2 / ((K : ℝ) * ((K : ℝ) * completeR K t - ((K : ℝ) - 1))) := by
    intro t
    rw [(hstate (t + 1)).1 k, (hstate t).1 k]
    have hr1 : 1 ≤ completeR K t := by
      have := hlb t
      have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      linarith
    have hd : 0 < (K : ℝ) * completeR K t - ((K : ℝ) - 1) := by nlinarith
    simp only [completeR]
    field_simp [hKpos.ne', hd.ne']
    ring
  simp_rw [hdiff_eq]
  have hR_atTop : Tendsto (completeR K) atTop atTop :=
    tendsto_atTop_mono hlb (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hden_atTop : Tendsto (fun t : ℕ => (K : ℝ) * ((K : ℝ) * completeR K t - ((K : ℝ) - 1))) atTop atTop := by
    apply Tendsto.const_mul_atTop hKpos
    apply tendsto_atTop_add_const_right atTop (-((K : ℝ) - 1))
    exact hR_atTop.const_mul_atTop hKpos
  have herr : Tendsto (fun t : ℕ =>
      ((K : ℝ) - 1) ^ 2 / ((K : ℝ) * ((K : ℝ) * completeR K t - ((K : ℝ) - 1)))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_atTop
  simpa using herr.const_add (2 - 1 / (K : ℝ))

/-- The hypothesis of N11 to N13 holds. -/
theorem analyticLemma_holds : AnalyticLemma :=
  fun K N t₁ a hK hN ht₁ ha ha2 => analytic_lemma K N t₁ a hK hN ht₁ ha ha2

/-! ## Results -/

/-- The log-actions of the model exist for all observation sets. -/
theorem exists_process (Ψ : Fin K → Finset (Fin K)) : ∃ w, IsProcess Ψ w := n14_exists Ψ

/-- For all observation sets some position k has, for every a > 2 - 1/K, fewer than a * t signals
in infinitely many generations t. -/
theorem slowest_position (h : IsProcess Ψ w) (hK : 1 ≤ K) :
    ∃ k, ∀ a : ℝ, 2 - 1 / (K : ℝ) < a → ∃ᶠ t : ℕ in atTop, cnt w t k < a * t :=
  n12_main analyticLemma_holds h hK

/-- The same with the lower limit of signals per generation. -/
theorem slowest_position_liminf (h : IsProcess Ψ w) (hK : 1 ≤ K) :
    ∃ k, liminf (fun t : ℕ => cnt w t k / t) atTop ≤ 2 - 1 / (K : ℝ) := by
  obtain ⟨k, hk⟩ := slowest_position h hK
  refine ⟨k, le_of_forall_gt_imp_ge_of_dense fun a ha => ?_⟩
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun t : ℕ => cnt w t k / t) :=
    isBoundedUnder_of ⟨0, fun t => div_nonneg (cnt_pos h t k).le (Nat.cast_nonneg t)⟩
  refine liminf_le_of_frequently_le (((hk a ha).and_eventually (eventually_gt_atTop 0)).mono ?_) hb
  rintro t ⟨h1, h2⟩
  have h3 : (0 : ℝ) < t := by exact_mod_cast h2
  exact ((div_lt_iff₀ h3).2 h1).le

/-- The question in print: it is impossible that from some generation on every position gains more than two
signals in every generation. -/
theorem not_all_more_than_two (h : IsProcess Ψ w) (hK : 1 ≤ K) :
    ¬ ∀ k, ∀ᶠ t : ℕ in atTop, 2 < cnt w (t + 1) k - cnt w t k :=
  n13_increments analyticLemma_holds h hK

/-- If every position observes every position, each gains 2 - 1/K signals per generation in the limit. -/
theorem complete_network_attains (h : IsProcess (fun _ : Fin K => univ) w) (hK : 1 ≤ K) (k : Fin K) :
    Tendsto (fun t => cnt w (t + 1) k - cnt w t k) atTop (nhds (2 - 1 / (K : ℝ))) :=
  n15_complete h hK k

end Network

#print axioms exists_process
#print axioms slowest_position
#print axioms slowest_position_liminf
#print axioms not_all_more_than_two
#print axioms complete_network_attains

end TwoSignals
