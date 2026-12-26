import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open Finset

namespace DataPricing

/-! One dataset. A pricing function `p` gives the price `p x` of the fraction `x ∈ [0,1]` of the
records. A buyer has a value `τ` per unit (value `τ * x` of `x`) and a budget `b`. -/

/-- Affordable fractions. -/
def Feasible (p : ℝ → ℝ) (b : ℝ) : Set ℝ := {x | x ∈ Set.Icc (0:ℝ) 1 ∧ p x ≤ b}

/-- The demand set: affordable fractions with the greatest net utility `τ x - p x`. -/
def Demand (p : ℝ → ℝ) (τ b : ℝ) : Set ℝ :=
  {x | x ∈ Feasible p b ∧ ∀ y ∈ Feasible p b, τ * y - p y ≤ τ * x - p x}

/-- Revenue from one buyer: the greatest payment over the demand set (ties go to the seller). -/
noncomputable def revenue (p : ℝ → ℝ) (τ b : ℝ) : ℝ := sSup (p '' Demand p τ b)

/-- Revenue from a finite set `N` of buyers. -/
noncomputable def total {N : Type} [Fintype N] (p : ℝ → ℝ) (τ b : N → ℝ) : ℝ :=
  ∑ i, revenue p (τ i) (b i)

/-- Linear pricing with the price `s` for the whole dataset. -/
def linear (s : ℝ) : ℝ → ℝ := fun x => s * x

/-- Piecewise-linear and convex on `[0,1]`, monotone, continuous, zero at zero: for some `K`,
the function is affine on each piece `[l/K, (l+1)/K]`. -/
structure IsPLC (p : ℝ → ℝ) : Prop where
  zero : p 0 = 0
  mono : MonotoneOn p (Set.Icc 0 1)
  cont : ContinuousOn p (Set.Icc 0 1)
  convex : ConvexOn ℝ (Set.Icc 0 1) p
  pieces : ∃ (K : ℕ) (slope : ℕ → ℝ), 0 < K ∧ ∀ l < K, ∀ x ∈ Set.Icc ((l:ℝ)/K) ((l+1:ℝ)/K),
    p x = p ((l:ℝ)/K) + slope l * (x - (l:ℝ)/K)

/-! ### Linear prices -/

lemma linear_le {s τ b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) :
    revenue (linear s) τ b ≤ if s ≤ τ then min b s else 0 := by
  unfold revenue
  apply Real.sSup_le
  · rintro _ ⟨x, ⟨⟨⟨hx0, hx1⟩, hxb⟩, hopt⟩, rfl⟩
    split_ifs with h
    · refine le_min hxb ?_
      change s * x ≤ s
      nlinarith
    · have h0 := hopt 0 ⟨⟨le_rfl, zero_le_one⟩, by simpa [linear] using hb⟩
      simp only [linear, mul_zero, sub_self] at h0 ⊢
      push Not at h
      have : x ≤ 0 := by
        by_contra hx
        push Not at hx
        nlinarith
      have hx : x = 0 := le_antisymm this hx0
      simp [hx]
  · split_ifs
    · exact le_min hb hs
    · exact le_rfl

/-! ### The convex price: slope `K G^l` on the piece `[l/K, (l+1)/K]` -/

section price
variable (K : ℕ) (G : ℝ)

/-- The part of `[0,x]` that lies in the piece `l`. -/
noncomputable def seg (l : ℕ) (x : ℝ) : ℝ := min (max (x - l / K) 0) (1 / K)

/-- The slope of the piece `l`. It is also the value of the buyers of class `l`. -/
noncomputable def slope (l : ℕ) : ℝ := K * G ^ l

noncomputable def price (x : ℝ) : ℝ := ∑ l ∈ range K, slope K G l * seg K l x

variable {K G}

lemma seg_nonneg (l : ℕ) (x : ℝ) : 0 ≤ seg K l x := le_min (le_max_right _ _) (by positivity)

lemma seg_le (l : ℕ) (x : ℝ) : seg K l x ≤ 1 / K := min_le_right _ _

lemma seg_mono (l : ℕ) : Monotone (seg K l) := fun x y h =>
  min_le_min (max_le_max (by linarith) le_rfl) le_rfl

lemma seg_zero {l : ℕ} {x : ℝ} (h : x ≤ l / K) : seg K l x = 0 := by
  unfold seg
  rw [max_eq_right (by linarith), min_eq_left (by positivity)]

lemma seg_full {l : ℕ} {x : ℝ} (h : (l + 1 : ℝ) / K ≤ x) : seg K l x = 1 / K := by
  unfold seg
  have : (1:ℝ) / K ≤ x - l / K := by
    have : (l + 1 : ℝ) / K = l / K + 1 / K := add_div _ _ _
    linarith
  exact min_eq_right (this.trans (le_max_left _ _))

lemma sum_seg {x : ℝ} (h0 : 0 ≤ x) (n : ℕ) : ∑ l ∈ range n, seg K l x = min x (n / K) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e : ((n + 1 : ℕ) : ℝ) / K = n / K + 1 / K := by push_cast; exact add_div _ _ _
    have hp : (0:ℝ) ≤ 1 / K := by positivity
    rw [e]
    rcases le_total x (n / K) with h | h
    · rw [seg_zero h, min_eq_left h, min_eq_left (by linarith), add_zero]
    · unfold seg
      rw [min_eq_right h, max_eq_left (by linarith), ← min_add_add_left]
      congr 1
      ring

lemma slope_pos (hK : 0 < K) (hG : 1 ≤ G) (l : ℕ) : 0 < slope K G l := by
  have : (0:ℝ) < K := by exact_mod_cast hK
  have : 0 < G := by linarith
  unfold slope; positivity

lemma slope_mono (hG : 1 ≤ G) {l k : ℕ} (h : l ≤ k) : slope K G l ≤ slope K G k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG h) (by positivity)

/-- The slope of a piece supports the price from below. -/
lemma support (hK : 0 < K) (hG : 1 ≤ G) {k : ℕ} {x y : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h1 : (k:ℝ) / K ≤ x) (h2 : x ≤ (k + 1 : ℝ) / K) :
    price K G x + slope K G k * (y - x) ≤ price K G y := by
  have hKK : ((K:ℕ):ℝ) / K = 1 := div_self (by exact_mod_cast hK.ne')
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have e : y - x = ∑ l ∈ range K, (seg K l y - seg K l x) := by
    rw [Finset.sum_sub_distrib, sum_seg hx.1, sum_seg hy.1, hKK, min_eq_left hx.2, min_eq_left hy.2]
  rw [e, Finset.mul_sum]
  unfold price
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rcases lt_trichotomy l k with h | h | h
  · have hc : (l + 1 : ℝ) ≤ k := by exact_mod_cast h
    have hf : seg K l x = 1 / K := seg_full ((div_le_div_of_nonneg_right hc hK'.le).trans h1)
    have h3 := seg_le (K := K) l y
    have h4 := slope_mono (K := K) hG h.le
    rw [hf]; nlinarith
  · subst h; linarith
  · have hc : (k + 1 : ℝ) ≤ l := by exact_mod_cast h
    have hf : seg K l x = 0 := seg_zero (h2.trans (div_le_div_of_nonneg_right hc hK'.le))
    have h3 := seg_nonneg (K := K) l y
    have h4 := slope_mono (K := K) hG h.le
    rw [hf]; nlinarith

/-- Every point of `[0,1]` lies in a piece. -/
lemma exists_piece (hK : 0 < K) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ k : ℕ, (k:ℝ) / K ≤ x ∧ x ≤ (k + 1 : ℝ) / K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨⌊x * K⌋₊, ?_, ?_⟩
  · rw [div_le_iff₀ hK']; exact Nat.floor_le (mul_nonneg hx.1 hK'.le)
  · rw [le_div_iff₀ hK']; exact (Nat.lt_floor_add_one _).le

lemma price_zero : price K G 0 = 0 := by
  unfold price
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [seg_zero (by positivity), mul_zero]

lemma price_cont : Continuous (price K G) := by
  unfold price seg; fun_prop

lemma price_plc (hK : 0 < K) (hG : 1 ≤ G) : IsPLC (price K G) where
  zero := price_zero
  mono := by
    intro x _ y _ h
    exact Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (seg_mono l h) (slope_pos hK hG l).le
  cont := price_cont.continuousOn
  convex := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
    obtain ⟨k, h1, h2⟩ := exists_piece hK hz
    have hX := support hK hG hz hx h1 h2
    have hY := support hK hG hz hy h1 h2
    simp only [smul_eq_mul] at *
    have e : b = 1 - a := by linarith
    subst e
    nlinarith [mul_le_mul_of_nonneg_left hX ha, mul_le_mul_of_nonneg_left hY hb]
  pieces := by
    refine ⟨K, slope K G, hK, fun l hl x hx => ?_⟩
    have hK' : (0:ℝ) < K := by exact_mod_cast hK
    have hl1 : (l + 1 : ℝ) / K ≤ 1 := by
      rw [div_le_one hK']; exact_mod_cast hl
    have hl0 : (0:ℝ) ≤ l / K := by positivity
    have hll : (l:ℝ) / K ≤ (l + 1 : ℝ) / K := hx.1.trans hx.2
    have hx01 : x ∈ Set.Icc (0:ℝ) 1 := ⟨hl0.trans hx.1, hx.2.trans hl1⟩
    have hl01 : (l:ℝ) / K ∈ Set.Icc (0:ℝ) 1 := ⟨hl0, hll.trans hl1⟩
    have h1 := support hK hG hl01 hx01 le_rfl hll
    have h2 := support hK hG hx01 hl01 hx.1 hx.2
    linarith

/-- A buyer of class `k` (value `K G^k`, budget `G^k`) spends the whole budget. -/
lemma exhausts (hK : 0 < K) (hG : 1 ≤ G) {k : ℕ} (hk : k < K) :
    G ^ k ≤ revenue (price K G) (slope K G k) (G ^ k) := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hGk : 0 < G ^ k := pow_pos (by linarith) k
  have hk1 : (k + 1 : ℝ) / K ≤ 1 := by rw [div_le_one hK']; exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ (k + 1 : ℝ) / K := by positivity
  have hbig : G ^ k ≤ price K G ((k + 1 : ℝ) / K) := by
    have h1 : slope K G k * seg K k ((k + 1 : ℝ) / K) ≤ price K G ((k + 1 : ℝ) / K) :=
      Finset.single_le_sum (f := fun l => slope K G l * seg K l ((k + 1 : ℝ) / K))
        (fun l _ => mul_nonneg (slope_pos hK hG l).le (seg_nonneg _ _)) (mem_range.2 hk)
    rw [seg_full le_rfl] at h1
    have : slope K G k * (1 / K) = G ^ k := by unfold slope; field_simp
    linarith
  obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc hk0 (price_cont (K := K) (G := G)).continuousOn
    ⟨by rw [price_zero]; exact hGk.le, hbig⟩
  have hx01 : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hk1⟩
  obtain ⟨j, hj1, hj2, hjk⟩ : ∃ j : ℕ, (j:ℝ) / K ≤ x ∧ x ≤ (j + 1 : ℝ) / K ∧ j ≤ k := by
    by_cases h : (k:ℝ) / K ≤ x
    · exact ⟨k, h, hx.2, le_rfl⟩
    · push Not at h
      obtain ⟨j, h1, h2⟩ := exists_piece hK hx01
      refine ⟨j, h1, h2, ?_⟩
      have h3 := h1.trans_lt h
      rw [div_lt_div_iff_of_pos_right hK'] at h3
      exact (Nat.cast_lt.1 h3).le
  have hdem : x ∈ Demand (price K G) (slope K G k) (G ^ k) := by
    refine ⟨⟨hx01, hpx.le⟩, fun y hy => ?_⟩
    have hs := support hK hG hx01 hy.1 hj1 hj2
    have hpos := slope_pos hK hG j
    have hyx : y ≤ x := by
      by_contra hn
      push Not at hn
      have := hy.2
      rw [← hpx] at this
      nlinarith [mul_pos hpos (sub_pos.2 hn)]
    have hm := slope_mono (K := K) hG hjk
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hyx)]
  have hbdd : BddAbove (price K G '' Demand (price K G) (slope K G k) (G ^ k)) :=
    ⟨G ^ k, by rintro _ ⟨y, hy, rfl⟩; exact hy.1.2⟩
  exact hpx.ge.trans (le_csSup hbdd ⟨x, hdem, rfl⟩)

end price

/-! ### The buyers: `G^(K-1-k)` buyers of class `k`, for `k < K` -/

/-- The buyers of the market. -/
abbrev Buyers (K G : ℕ) : Type := Σ k : Fin K, Fin (G ^ (K - 1 - k))

lemma class_sum (K G : ℕ) (f : ℕ → ℝ) :
    ∑ i : Buyers K G, f i.1 = ∑ k ∈ range K, (G:ℝ) ^ (K - 1 - k) * f k := by
  rw [Fintype.sum_sigma, Finset.sum_range (fun k => (G:ℝ) ^ (K - 1 - k) * f k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- A geometric sum that starts at `k0`. -/
lemma geom (k0 m : ℕ) : ∑ k ∈ range m, (if k0 ≤ k then ((1:ℝ)/2) ^ (k - k0) else 0) ≤ 2 := by
  have h : ∑ k ∈ range m, (if k0 ≤ k then ((1:ℝ)/2) ^ (k - k0) else 0)
      = 2 - 2 * (1/2) ^ (m - k0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : k0 ≤ m
      · rw [ite_eq_left h, Nat.succ_sub h, pow_succ]; ring
      · rw [ite_eq_right h, Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]; ring
  rw [h]
  have : (0:ℝ) ≤ (1/2) ^ (m - k0) := by positivity
  linarith

/-- Whatever the linear price, it earns at most twice what one class can pay. -/
lemma linear_total {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : 0 ≤ s) :
    total (N := Buyers K (2 * K)) (linear s) (fun i => slope K ((2 * K : ℕ) : ℝ) i.1)
      (fun i => ((2 * K : ℕ) : ℝ) ^ (i.1 : ℕ)) ≤ 2 * ((2 * K : ℕ) : ℝ) ^ (K - 1) := by
  set G : ℝ := ((2 * K : ℕ) : ℝ) with hGdef
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hG2 : G = 2 * K := by rw [hGdef]; push_cast; ring
  have hG : 0 < G := by rw [hG2]; linarith
  have h1 : total (N := Buyers K (2 * K)) (linear s) (fun i => slope K G i.1)
      (fun i => G ^ (i.1 : ℕ)) ≤
      ∑ i : Buyers K (2 * K), (fun k : ℕ => if s ≤ slope K G k then min (G ^ k) s else 0) i.1 :=
    Finset.sum_le_sum fun i _ => linear_le hs (by positivity)
  refine h1.trans ?_
  rw [class_sum K (2 * K) (fun k : ℕ => if s ≤ slope K G k then min (G ^ k) s else 0)]
  by_cases hex : ∃ k, s ≤ slope K G k
  · classical
    let k0 := Nat.find hex
    have hk0 : s ≤ slope K G k0 := Nat.find_spec hex
    have hterm : ∀ k ∈ range K, G ^ (K - 1 - k) * (if s ≤ slope K G k then min (G ^ k) s else 0)
        ≤ G ^ (K - 1) * (if k0 ≤ k then ((1:ℝ)/2) ^ (k - k0) else 0) := by
      intro k hk
      have hkK : k ≤ K - 1 := by have := mem_range.1 hk; omega
      have hsplit : G ^ (K - 1) = G ^ (K - 1 - k) * G ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkK]
      by_cases h : k0 ≤ k
      · rw [ite_eq_left h, hsplit, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hle : (if s ≤ slope K G k then min (G ^ k) s else 0) ≤ min (G ^ k) s := by
          split_ifs
          · exact le_rfl
          · exact le_min (by positivity) hs
        refine hle.trans ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_sub_cancel_left]
        rcases j with _ | j
        · simp
        · refine (min_le_right _ _).trans (hk0.trans ?_)
          have e : G ^ (k0 + (j + 1)) * (1/2) ^ (j + 1) = slope K G k0 * (K:ℝ) ^ j := by
            unfold slope
            rw [pow_add, mul_assoc, ← mul_pow, hG2]
            rw [show (2 * (K:ℝ)) * (1/2) = K by ring, pow_succ]
            ring
          rw [e]
          have hsl : 0 ≤ slope K G k0 := by unfold slope; positivity
          exact le_mul_of_one_le_right hsl (one_le_pow₀ hK')
      · rw [ite_eq_right h, ite_eq_right (Nat.find_min hex (not_le.1 h))]
        simp
    calc _ ≤ ∑ k ∈ range K, G ^ (K - 1) * (if k0 ≤ k then ((1:ℝ)/2) ^ (k - k0) else 0) :=
          Finset.sum_le_sum hterm
      _ = G ^ (K - 1) * ∑ k ∈ range K, (if k0 ≤ k then ((1:ℝ)/2) ^ (k - k0) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ G ^ (K - 1) * 2 := mul_le_mul_of_nonneg_left (geom k0 K) (by positivity)
      _ = _ := by ring
  · push Not at hex
    rw [Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (not_le.2 (hex k)), mul_zero]]
    positivity

/-- The convex price takes the whole budget of every buyer. -/
lemma convex_total {K : ℕ} (hK : 0 < K) :
    K * ((2 * K : ℕ) : ℝ) ^ (K - 1) ≤
    total (N := Buyers K (2 * K)) (price K ((2 * K : ℕ) : ℝ))
      (fun i => slope K ((2 * K : ℕ) : ℝ) i.1) (fun i => ((2 * K : ℕ) : ℝ) ^ (i.1 : ℕ)) := by
  set G : ℝ := ((2 * K : ℕ) : ℝ) with hGdef
  have hG : 1 ≤ G := by rw [hGdef]; exact_mod_cast (by omega : 1 ≤ 2 * K)
  calc K * G ^ (K - 1) = ∑ k ∈ range K, G ^ (K - 1 - k) * G ^ k := by
        rw [Finset.sum_congr rfl fun k hk => by
          rw [← pow_add, Nat.sub_add_cancel (by have := mem_range.1 hk; omega : k ≤ K - 1)]]
        simp
    _ = ∑ i : Buyers K (2 * K), (fun k : ℕ => G ^ k) i.1 :=
        (class_sum K (2 * K) fun k : ℕ => G ^ k).symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => exhausts hK hG i.1.2

/-- **The linearity gap has no bound**, already with one dataset. For every number `C` there are
finitely many buyers with positive values and budgets, and a piecewise-linear convex pricing
function that earns more than `C` times what any linear pricing earns. With `C = 2` this
contradicts Conjecture 1 of arXiv 2609.36589; for all `C` together it contradicts Conjecture 1 of
arXiv 2602.13897v1, that the gap is bounded by a constant. -/
theorem linearity_gap_unbounded (C : ℝ) :
    ∃ (n : ℕ) (τ b : Fin n → ℝ) (p : ℝ → ℝ), (∀ i, 0 < τ i) ∧ (∀ i, 0 < b i) ∧ IsPLC p ∧
      0 < total p τ b ∧ ∀ s : ℝ, 0 ≤ s → C * total (linear s) τ b < total p τ b := by
  obtain ⟨K, hKC⟩ := exists_nat_gt (max (2 * C) 0)
  have hK0 : (0:ℝ) < K := (le_max_right _ _).trans_lt hKC
  have hK : 0 < K := by exact_mod_cast hK0
  have hC : 2 * C < K := (le_max_left _ _).trans_lt hKC
  set G : ℝ := ((2 * K : ℕ) : ℝ) with hGdef
  have hG : 1 ≤ G := by rw [hGdef]; exact_mod_cast (by omega : 1 ≤ 2 * K)
  have hP : 0 < G ^ (K - 1) := pow_pos (by linarith) _
  let e := (Fintype.equivFin (Buyers K (2 * K))).symm
  have htot : ∀ q : ℝ → ℝ, total q (fun i => slope K G (e i).1) (fun i => G ^ ((e i).1 : ℕ))
      = total (N := Buyers K (2 * K)) q (fun i => slope K G i.1) (fun i => G ^ (i.1 : ℕ)) :=
    fun q => Equiv.sum_comp e fun i => revenue q (slope K G i.1) (G ^ (i.1 : ℕ))
  have hconv := convex_total hK
  refine ⟨_, fun i => slope K G (e i).1, fun i => G ^ ((e i).1 : ℕ), price K G,
    fun i => slope_pos hK hG _, fun i => pow_pos (by linarith) _, price_plc hK hG, ?_, ?_⟩
  · rw [htot]
    exact (mul_pos hK0 hP).trans_le hconv
  · intro s hs
    rw [htot, htot]
    refine lt_of_lt_of_le ?_ hconv
    have hl := linear_total hK hs
    rcases le_total C 0 with hC0 | hC0
    · have hnn : 0 ≤ total (N := Buyers K (2 * K)) (linear s) (fun i => slope K G i.1)
          (fun i => G ^ (i.1 : ℕ)) := by
        refine Finset.sum_nonneg fun i _ => Real.sSup_nonneg ?_
        rintro _ ⟨x, hx, rfl⟩
        exact mul_nonneg hs hx.1.1.1
      exact (mul_nonpos_of_nonpos_of_nonneg hC0 hnn).trans_lt (mul_pos hK0 hP)
    · calc _ ≤ C * (2 * G ^ (K - 1)) := mul_le_mul_of_nonneg_left hl hC0
        _ = (2 * C) * G ^ (K - 1) := by ring
        _ < K * G ^ (K - 1) := mul_lt_mul_of_pos_right hC hP

end DataPricing

#print axioms DataPricing.linearity_gap_unbounded
