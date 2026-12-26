/-
Yotam Gafni and Aviv Yaish, "Discrete & Bayesian Transaction Fee Mechanisms", arXiv 2210.07793v5, Section 5.2, p. 12.
Claim 5.12: with values uniform on [0,1], independent, and block size B ≤ 10, E[Rev/V] ≥ (n-B)/n in the pay-as-bid auction.
Remark 5.13: "We conjecture that Claim 5.12 generally holds for any B."
The theorem to read is `PayAsBid.revenue_share` at the end: the conjecture for every B < n, together with Claim A.8
(their bid formula is an equilibrium, and their quotient of polynomials is at least 1) for every B < n.
-/
import Mathlib

open Finset MeasureTheory

namespace PayAsBid

/-- The polynomial `P_{n,k}` of Claim A.8, p. 26. -/
noncomputable def P (n k : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range k, (n.choose (n - i) : ℝ) * ((n - i - 1).choose (n - k) : ℝ) * (-v) ^ (k - 1 - i)

/-- The bid of a bidder with value `v` (Claim A.8): `n` bidders, `k` places in the block. -/
noncomputable def bid (n k : ℕ) (v : ℝ) : ℝ := ((n : ℝ) - k) * v / n * (P n k v / P (n - 1) k v)

/-- The uniform distribution on `[0,1]`. -/
noncomputable def U : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- Values of the bidders in `ι`: independent, each uniform on `[0,1]`. -/
noncomputable def values (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => U

/-- Chance that a bid `b` gets one of `k` places against `n - 1` others who follow `s`, if `b` loses every tie. -/
noncomputable def winLow (n k : ℕ) (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  (values (Fin (n - 1))).real {w | #{j | b ≤ s (w j)} < k}

/-- The same chance if `b` wins every tie. -/
noncomputable def winHigh (n k : ℕ) (s : ℝ → ℝ) (b : ℝ) : ℝ :=
  (values (Fin (n - 1))).real {w | #{j | b < s (w j)} < k}

/-- The sum of the `k` highest of the numbers `x i`. -/
noncomputable def topSum {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  sSup ((fun S : Finset (Fin n) => ∑ i ∈ S, x i) '' {S | #S = k})

/-! ### The chance of at most `k - 1` higher values -/

/-- Chance that fewer than `k` of `N` values are above `v`. -/
noncomputable def F (N k : ℕ) (v : ℝ) : ℝ := ∑ i ∈ range k, (N.choose i : ℝ) * v ^ (N - i) * (1 - v) ^ i

lemma F_succ (N k : ℕ) (v : ℝ) : F N (k+1) v = F N k v + (N.choose k : ℝ) * v ^ (N - k) * (1 - v) ^ k := by
  simp [F, sum_range_succ]

lemma F_continuous (N k : ℕ) : Continuous (F N k) := by unfold F; fun_prop

lemma F_nonneg (N k : ℕ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : 0 ≤ F N k v := by
  have : 0 ≤ 1 - v := by linarith
  unfold F; positivity

lemma F_pos (N k : ℕ) (hk : 1 ≤ k) {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : 0 < F N k v := by
  have h2 : 0 ≤ 1 - v := by linarith
  unfold F
  refine sum_pos' (fun i _ => by positivity) ⟨0, mem_range.2 hk, by simp; positivity⟩

lemma F_zero (N k : ℕ) (hk : k ≤ N) : F N k 0 = 0 := by
  unfold F
  refine sum_eq_zero fun i hi => ?_
  have : i < k := mem_range.1 hi
  rw [zero_pow (by omega)]; simp

/-- The last bidder's value is below `v` or not. -/
lemma F_rec (N k : ℕ) (hk : k ≤ N) (v : ℝ) :
    F (N+1) (k+1) v = v * F N (k+1) v + (1 - v) * F N k v := by
  induction k with
  | zero => simp [F, pow_succ]; ring
  | succ k ih =>
    rw [F_succ (N+1) (k+1), ih (by omega), F_succ N (k+1), F_succ N k, Nat.choose_succ_succ]
    obtain ⟨a, rfl⟩ : ∃ a, N = k + 1 + a := ⟨N - (k+1), by omega⟩
    have e1 : k + 1 + a + 1 - (k + 1) = a + 1 := by omega
    have e2 : k + 1 + a - (k + 1) = a := by omega
    have e3 : k + 1 + a - k = a + 1 := by omega
    rw [e1, e2, e3]; push_cast; ring

/-- The two forms of the polynomial. -/
lemma F_eq_P (n j : ℕ) (hj : j < n) (v : ℝ) : F n (j+1) v = v ^ (n - j) * P n (j+1) v := by
  have key : ∀ j, j < n → F n (j+1) v =
      ∑ i ∈ range (j+1), (n.choose i : ℝ) * ((n - i - 1).choose (n - (j+1)) : ℝ) * ((-1) ^ (j - i) * v ^ (n - i)) := by
    intro j
    induction j with
    | zero => intro h; simp [F]
    | succ j ih =>
      intro h
      rw [F_succ, ih (by omega), sum_range_succ _ (j+1)]
      have hb : (n.choose (j+1) : ℝ) * v ^ (n - (j+1)) * (1 - v) ^ (j+1)
          = ∑ i ∈ range (j+1+1), (n.choose i : ℝ) * ((n - i).choose (n - (j+1)) : ℝ) *
              ((-1) ^ (j + 1 - i) * v ^ (n - i)) := by
        rw [sub_eq_add_neg, add_pow, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi' : i ≤ j + 1 := by have := mem_range.1 hi; omega
        have c := Nat.choose_mul (n := n) (k := j+1) (s := i) hi'
        have c2 : (n - i).choose (n - (j+1)) = (n - i).choose (j + 1 - i) := by
          rw [← Nat.choose_symm (show j + 1 - i ≤ n - i by omega)]; congr 1; omega
        have c' : (n.choose (j+1) : ℝ) * ((j+1).choose i : ℝ) = n.choose i * ((n - i).choose (j + 1 - i) : ℝ) := by
          exact_mod_cast c
        have e : v ^ (n - i) = v ^ (n - (j+1)) * v ^ (j + 1 - i) := by rw [← pow_add]; congr 1; omega
        rw [c2, ← c', e, neg_pow]; ring
      rw [hb, sum_range_succ _ (j+1), ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have hi' : i ≤ j := by have := mem_range.1 hi; omega
        have p : (n - i).choose (n - (j+1)) = (n - i - 1).choose (n - (j+1+1)) + (n - i - 1).choose (n - (j+1)) := by
          have a1 : n - i = (n - i - 1) + 1 := by omega
          have a2 : n - (j+1) = (n - (j+1+1)) + 1 := by omega
          conv_lhs => rw [a1, a2, Nat.choose_succ_succ]
          rw [Nat.succ_eq_add_one, ← a2]
        have e : j + 1 - i = (j - i) + 1 := by omega
        rw [p, e]; push_cast; ring
      · have : n - (j+1) - 1 = n - (j+1+1) := by omega
        rw [this]; simp
  rw [key j hj, P, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by have := mem_range.1 hi; omega
  have e : v ^ (n - i) = v ^ (n - j) * v ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [Nat.choose_symm (by omega : i ≤ n), Nat.add_sub_cancel, e, neg_pow v]; ring

lemma F_deriv (N : ℕ) (v : ℝ) : ∀ j, j < N →
    HasDerivAt (F N (j+1)) (((j:ℝ)+1) * (N.choose (j+1) : ℝ) * v ^ (N - (j+1)) * (1 - v) ^ j) v := by
  intro j
  induction j with
  | zero =>
    intro h
    have : F N (0+1) = fun v => v ^ N := by funext v; simp [F]
    rw [this]; simpa using hasDerivAt_pow N v
  | succ j ih =>
    intro h
    have h1 := ih (by omega)
    have : F N (j+1+1) = fun v => F N (j+1) v + (N.choose (j+1) : ℝ) * v ^ (N - (j+1)) * (1 - v) ^ (j+1) := by
      funext v; exact F_succ N (j+1) v
    rw [this]
    have h2 := (((hasDerivAt_pow (N - (j+1)) v).const_mul (N.choose (j+1) : ℝ)).mul
      (((hasDerivAt_id v).const_sub 1).pow (j+1)))
    refine (h1.add h2).congr_deriv ?_
    obtain ⟨a, rfl⟩ : ∃ a, N = j + 1 + (a + 1) := ⟨N - (j+2), by omega⟩
    have c := Nat.choose_succ_right_eq (j + 1 + (a + 1)) (j+1)
    have e1 : j + 1 + (a + 1) - (j + 1) = a + 1 := by omega
    have e2 : j + 1 + (a + 1) - (j + 1 + 1) = a := by omega
    rw [e1] at c ⊢
    rw [e2]
    have c' : ((j + 1 + (a + 1)).choose (j+1+1) : ℝ) * ((j:ℝ)+1+1) = (j + 1 + (a + 1)).choose (j+1) * ((a:ℝ)+1) := by
      exact_mod_cast c
    simp only [Nat.add_sub_cancel, id, Pi.pow_apply]
    push_cast
    linear_combination (-(v ^ a * (1 - v) ^ (j+1))) * c'

/-! ### The equilibrium in terms of `F` -/

/-- Payment weight: bid times chance of winning. -/
noncomputable def G (N k : ℕ) (v : ℝ) : ℝ := ((N:ℝ) + 1 - k) / (N + 1) * F (N+1) k v

lemma G_continuous (N k : ℕ) : Continuous (G N k) := by
  have := F_continuous (N+1) k
  unfold G; fun_prop

lemma bid_mul (N j : ℕ) (hj : j < N) (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    bid (N+1) (j+1) v * F N (j+1) v = G N (j+1) v := by
  rcases h0.eq_or_lt with rfl | hv
  · rw [F_zero N (j+1) hj, G, F_zero (N+1) (j+1) (by omega)]; simp
  have a := F_eq_P N j hj v
  have b := F_eq_P (N+1) j (by omega) v
  have p := F_pos N (j+1) (by omega) hv h1
  have hP : P N (j+1) v ≠ 0 := by intro h; rw [a, h] at p; simp at p
  have e : N + 1 - j = (N - j) + 1 := by omega
  rw [bid, G, a, b, e, Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp

lemma bid_eq (N j : ℕ) (hj : j < N) (v : ℝ) (h0 : 0 < v) (h1 : v ≤ 1) :
    bid (N+1) (j+1) v = G N (j+1) v / F N (j+1) v :=
  eq_div_of_mul_eq (F_pos N (j+1) (by omega) h0 h1).ne' (bid_mul N j hj v h0.le h1)

lemma bid_zero (n k : ℕ) : bid n k 0 = 0 := by simp [bid]

/-- A bidder with value `v` who bids like value `w` does best at `w = v`. -/
lemma best (N j : ℕ) (hj : j < N) (v w : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    v * F N (j+1) w - G N (j+1) w ≤ v * F N (j+1) v - G N (j+1) v := by
  set K : ℝ → ℝ := fun w => v * F N (j+1) w - G N (j+1) w with hK
  set f : ℝ → ℝ := fun w => ((j:ℝ)+1) * (N.choose (j+1) : ℝ) * w ^ (N - (j+1)) * (1 - w) ^ j with hf
  have hd : ∀ w, HasDerivAt K ((v - w) * f w) w := by
    intro w
    have h1 := (F_deriv N w j hj).const_mul v
    have h2 := (F_deriv (N+1) w j (by omega)).const_mul (((N:ℝ) + 1 - ((j+1 : ℕ):ℝ)) / (N + 1))
    refine (h1.sub h2).congr_deriv ?_
    have c := Nat.add_one_mul_choose_eq N j
    have c1 := Nat.choose_succ_right_eq N j
    have c2 : ((N+1).choose (j+1) : ℝ) * ((N:ℝ) - j) = ((N:ℝ)+1) * N.choose (j+1) := by
      have := Nat.choose_mul_succ_eq N (j+1)
      have t : ((N + 1 - (j+1) : ℕ) : ℝ) = (N:ℝ) - j := by
        rw [Nat.add_sub_add_right, Nat.cast_sub hj.le]
      have q : (N.choose (j+1) : ℝ) * ((N:ℝ)+1) = (N+1).choose (j+1) * ((N + 1 - (j+1) : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [t] at q; linarith
    have e : N + 1 - (j+1) = (N - (j+1)) + 1 := by omega
    have hN : (N:ℝ) + 1 ≠ 0 := by positivity
    have c3 : ((N:ℝ) + 1 - ((j+1 : ℕ):ℝ)) / (N + 1) * ((N+1).choose (j+1) : ℝ) = N.choose (j+1) := by
      rw [div_mul_eq_mul_div, div_eq_iff hN]; push_cast; linarith
    simp only [hf]
    rw [e, pow_succ]
    linear_combination (-(((j:ℝ)+1) * w ^ (N - (j+1)) * w * (1 - w) ^ j)) * c3
  have hfn : ∀ w, 0 ≤ w → w ≤ 1 → 0 ≤ f w := by
    intro w h0 h1; have : 0 ≤ 1 - w := by linarith
    simp only [hf]; positivity
  have hc : Continuous K := by
    have a := F_continuous N (j+1); have b := G_continuous N (j+1); simp only [hK]; fun_prop
  rcases le_total w v with h | h
  · have m : MonotoneOn K (Set.Icc 0 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact mul_nonneg (by linarith [hx.2]) (hfn x hx.1.le (by linarith [hx.2]))
    exact m ⟨hw0, h⟩ ⟨hv0, le_rfl⟩ h
  · have m : AntitoneOn K (Set.Icc v 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (hfn x (by linarith [hx.1]) hx.2.le)
    exact m ⟨le_rfl, hv1⟩ ⟨h, hw1⟩ h

lemma F_strict (N j : ℕ) (hj : j < N) {x y : ℝ} (h0 : 0 ≤ x) (hxy : x < y) (h1 : y ≤ 1) :
    F N (j+1) x < F N (j+1) y := by
  have m : StrictMonoOn (F N (j+1)) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (F_continuous _ _).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(F_deriv N x j hj).deriv]
    have a : 0 < 1 - x := by linarith [hx.2]
    have b : 0 < x := hx.1
    have c : 0 < N.choose (j+1) := Nat.choose_pos hj
    positivity
  exact m ⟨h0, by linarith⟩ ⟨by linarith, h1⟩ hxy

/-- Bids are below values. -/
lemma G_lt (N j : ℕ) (hj : j < N) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : G N (j+1) x < x * F N (j+1) x := by
  have a := best N j hj x (x/2) h0.le h1 (by linarith) (by linarith)
  have b := best N j hj (x/2) 0 (by linarith) (by linarith) le_rfl zero_le_one
  have z : G N (j+1) 0 = 0 := by rw [G, F_zero (N+1) (j+1) (by omega), mul_zero]
  rw [F_zero N (j+1) hj, z] at b
  have c := F_pos N (j+1) (by omega) (half_pos h0) (by linarith)
  nlinarith [mul_pos h0 c]

lemma bid_strict (N j : ℕ) (hj : j < N) : StrictMonoOn (bid (N+1) (j+1)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hy0 : 0 < y := lt_of_le_of_lt hx.1 hxy
  have py := F_pos N (j+1) (by omega) hy0 hy.2
  rw [bid_eq N j hj y hy0 hy.2]
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, bid_zero]
    have : 0 < F (N+1) (j+1) y := F_pos _ _ (by omega) hy0 hy.2
    have t : (0:ℝ) < (N:ℝ) + 1 - ((j+1 : ℕ) : ℝ) := by
      have : (j:ℝ) + 1 ≤ N := by exact_mod_cast hj
      push_cast; linarith
    unfold G; positivity
  · have px := F_pos N (j+1) (by omega) hx0 hx.2
    rw [bid_eq N j hj x hx0 hx.2, div_lt_div_iff₀ px py]
    have a := best N j hj x y hx0.le hx.2 hy0.le hy.2
    have b := F_strict N j hj hx.1 hxy hy.2
    have c := G_lt N j hj hx0 hx.2
    have d : x * (F N (j+1) y - F N (j+1) x) ≤ G N (j+1) y - G N (j+1) x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right d px.le, mul_lt_mul_of_pos_right c (sub_pos.2 b)]

/-- The inequality behind the conjecture: a bid is at least the part `(n-k)/n` of the value. -/
lemma share_le_bid (N j : ℕ) (hj : j < N) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    ((N:ℝ) + 1 - ((j+1 : ℕ) : ℝ)) / (N + 1) * v ≤ bid (N+1) (j+1) v := by
  rcases h0.eq_or_lt with rfl | hv
  · rw [bid_zero]; simp
  have p := F_pos N (j+1) (by omega) hv h1
  rw [bid_eq N j hj v hv h1, le_div_iff₀ p, G, mul_assoc]
  have t : (0:ℝ) ≤ (N:ℝ) + 1 - ((j+1 : ℕ) : ℝ) := by
    have : (j:ℝ) + 1 ≤ N := by exact_mod_cast hj
    push_cast; linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [F_rec N j hj.le]
  have := F_nonneg N j h0 h1
  nlinarith [mul_nonneg (sub_nonneg.2 h1) this]

lemma ratio_ge_one (N j : ℕ) (hj : j < N) {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) :
    0 < P N (j+1) v ∧ 1 ≤ P (N+1) (j+1) v / P N (j+1) v := by
  have a := F_eq_P N j hj v
  have b := F_eq_P (N+1) j (by omega) v
  have p := F_pos N (j+1) (by omega) h0 h1
  have q : 0 < v ^ (N - j) := by positivity
  have hP : 0 < P N (j+1) v := by rw [a] at p; exact pos_of_mul_pos_right p q.le
  refine ⟨hP, (one_le_div hP).2 ?_⟩
  have r := F_rec N j hj.le v
  have e : N + 1 - j = (N - j) + 1 := by omega
  rw [b, a, e] at r
  have s := mul_nonneg (sub_nonneg.2 h1) (F_nonneg N j h0.le h1)
  have q' : 0 < v ^ (N - j + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ q'
  rw [r, pow_succ]; nlinarith

/-! ### Chances -/

instance : IsProbabilityMeasure U := ⟨by simp [U]⟩
instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (values ι) := by unfold values; infer_instance

/-- Fewer than `k` of `N` independent values fall in `A`. -/
lemma count_prob (N k : ℕ) (A : Set ℝ) [DecidablePred (· ∈ A)] (hA : MeasurableSet A) :
    (values (Fin N)).real {w | #{j | w j ∈ A} < k}
      = ∑ i ∈ range k, (N.choose i : ℝ) * (1 - U.real A) ^ (N - i) * (U.real A) ^ i := by
  classical
  set E : Finset (Fin N) → Set (Fin N → ℝ) := fun S => Set.univ.pi fun j => if j ∈ S then A else Aᶜ with hE
  have mem : ∀ S w, w ∈ E S ↔ ({j | w j ∈ A} : Finset (Fin N)) = S := by
    intro S w
    simp only [hE, Set.mem_univ_pi, Finset.ext_iff, mem_filter, mem_univ, true_and]
    refine forall_congr' fun j => ?_
    by_cases h : j ∈ S <;> simp [h]
  have hset : {w : Fin N → ℝ | #{j | w j ∈ A} < k} = ⋃ S ∈ (univ.filter fun S : Finset (Fin N) => #S < k), E S := by
    ext w
    simp only [Set.mem_iUnion, mem, mem_filter, mem_univ, true_and, exists_prop, exists_eq_right']
    rfl
  have hmE : ∀ S, MeasurableSet (E S) := fun S => MeasurableSet.univ_pi fun j => by
    by_cases h : j ∈ S <;> simp [h, hA, hA.compl]
  have hP : ∀ S, (values (Fin N)).real (E S) = (1 - U.real A) ^ (N - #S) * U.real A ^ #S := by
    intro S
    have h1 : (values (Fin N)).real (E S) = ∏ j, U.real (if j ∈ S then A else Aᶜ) := by
      simp only [Measure.real, values, hE, Measure.pi_pi, ENNReal.toReal_prod]
    have h2 : ∀ j, U.real (if j ∈ S then A else Aᶜ) = if j ∈ S then U.real A else 1 - U.real A := by
      intro j; by_cases h : j ∈ S
      · simp [h]
      · simp [h, probReal_compl_eq_one_sub hA]
    rw [h1, prod_congr rfl fun j _ => h2 j, prod_ite, prod_const, prod_const, mul_comm]
    congr 2
    · rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]; simp
    · simp
  rw [hset, measureReal_biUnion_finset (fun S _ T _ hST => Set.disjoint_left.2 fun w h1 h2 =>
    hST (((mem S w).1 h1).symm.trans ((mem T w).1 h2))) fun S _ => hmE S, sum_congr rfl fun S _ => hP S]
  have : (univ.filter fun S : Finset (Fin N) => #S < k) = (range k).biUnion fun i => powersetCard i univ := by
    ext S; simp
  rw [this, sum_biUnion fun i _ i' _ h => Finset.disjoint_left.2 fun S a b => h
    ((mem_powersetCard.1 a).2.symm.trans (mem_powersetCard.1 b).2)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2], sum_const, card_powersetCard]
  simp [mul_assoc]

lemma bid_measurable (n k : ℕ) : Measurable (bid n k) := by
  unfold bid P; fun_prop

lemma U_real (A : Set ℝ) (hA : MeasurableSet A) : U.real A = volume.real (A ∩ Set.Icc 0 1) := by
  rw [U, measureReal_restrict_apply hA]

lemma winLow_eq (N j : ℕ) (b : ℝ) :
    winLow (N+1) (j+1) (bid (N+1) (j+1)) b = F N (j+1) (1 - U.real {x | b ≤ bid (N+1) (j+1) x}) := by
  classical
  have := count_prob N (j+1) {x | b ≤ bid (N+1) (j+1) x} (measurableSet_le measurable_const (bid_measurable _ _))
  simp only [winLow, F, sub_sub_cancel]
  simpa using this

lemma winHigh_eq (N j : ℕ) (b : ℝ) :
    winHigh (N+1) (j+1) (bid (N+1) (j+1)) b = F N (j+1) (1 - U.real {x | b < bid (N+1) (j+1) x}) := by
  classical
  have := count_prob N (j+1) {x | b < bid (N+1) (j+1) x} (measurableSet_lt measurable_const (bid_measurable _ _))
  simp only [winHigh, F, sub_sub_cancel]
  simpa using this

lemma winLow_own (N j : ℕ) (hj : j < N) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    winLow (N+1) (j+1) (bid (N+1) (j+1)) (bid (N+1) (j+1) v) = F N (j+1) v := by
  have hs := bid_strict N j hj
  rw [winLow_eq, U_real _ (measurableSet_le measurable_const (bid_measurable _ _))]
  have : {x | bid (N+1) (j+1) v ≤ bid (N+1) (j+1) x} ∩ Set.Icc 0 1 = Set.Icc v 1 := by
    ext x
    constructor
    · rintro ⟨h, hx⟩; exact ⟨(hs.le_iff_le hv hx).1 h, hx.2⟩
    · rintro ⟨h, hx⟩
      have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hv.1.trans h, hx⟩
      exact ⟨(hs.le_iff_le hv hx').2 h, hx'⟩
  rw [this, Real.volume_real_Icc_of_le hv.2, sub_sub_cancel]

/-- No bid does better, however ties are broken. -/
lemma deviation (N j : ℕ) (hj : j < N) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (b : ℝ) :
    (v - b) * winHigh (N+1) (j+1) (bid (N+1) (j+1)) b ≤ v * F N (j+1) v - G N (j+1) v := by
  have hs := bid_strict N j hj
  have hm : MeasurableSet {x | b < bid (N+1) (j+1) x} := measurableSet_lt measurable_const (bid_measurable _ _)
  rw [winHigh_eq]
  set p := U.real {x | b < bid (N+1) (j+1) x} with hp
  have p0 : 0 ≤ p := measureReal_nonneg
  have p1 : p ≤ 1 := measureReal_le_one
  -- everybody with a value below `1 - p` bids at most `b`
  have hx : ∀ x ∈ Set.Ico 0 (1 - p), G N (j+1) x ≤ b * F N (j+1) x := by
    intro x hx
    have hx1 : x ≤ 1 := by linarith [hx.2]
    rw [← bid_mul N j hj x hx.1 hx1]
    refine mul_le_mul_of_nonneg_right ?_ (F_nonneg _ _ hx.1 hx1)
    by_contra h
    push Not at h
    have sub : Set.Icc x 1 ⊆ {x | b < bid (N+1) (j+1) x} ∩ Set.Icc 0 1 := fun y hy =>
      ⟨h.trans_le (hs.monotoneOn ⟨hx.1, hx1⟩ ⟨hx.1.trans hy.1, hy.2⟩ hy.1), hx.1.trans hy.1, hy.2⟩
    have := measureReal_mono (μ := volume) sub
      (ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_right))
    rw [← U_real _ hm, ← hp, Real.volume_real_Icc_of_le hx1] at this
    linarith [hx.2]
  have hw : G N (j+1) (1 - p) ≤ b * F N (j+1) (1 - p) := by
    rcases (show 0 ≤ 1 - p by linarith).eq_or_lt with h | h
    · rw [← h, F_zero N (j+1) hj, G, F_zero (N+1) (j+1) (by omega)]; simp
    · have cl : IsClosed {x | G N (j+1) x ≤ b * F N (j+1) x} :=
        isClosed_le (G_continuous _ _) (continuous_const.mul (F_continuous _ _))
      have : closure (Set.Ico 0 (1 - p)) ⊆ {x | G N (j+1) x ≤ b * F N (j+1) x} := cl.closure_subset_iff.2 hx
      rw [closure_Ico h.ne] at this
      exact this ⟨h.le, le_rfl⟩
  have := best N j hj v (1 - p) hv.1 hv.2 (by linarith) (by linarith)
  linarith

/-! ### Revenue and surplus -/

lemma topSum_isLUB {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    IsLUB ((fun S : Finset (Fin n) => ∑ i ∈ S, x i) '' {S | #S = k}) (topSum k x) := by
  refine isLUB_csSup ?_ (Set.toFinite _).bddAbove
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa using hk)
  exact ⟨_, S, hS, rfl⟩

lemma topSum_mono {n k : ℕ} (hk : k ≤ n) {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) : topSum k x ≤ topSum k y := by
  refine (topSum_isLUB hk x).2 ?_
  rintro _ ⟨S, hS, rfl⟩
  exact (sum_le_sum fun i _ => h i).trans ((topSum_isLUB hk y).1 ⟨S, hS, rfl⟩)

lemma topSum_mul {n k : ℕ} (hk : k ≤ n) {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    c * topSum k x ≤ topSum k fun i => c * x i := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa using hk)
    have := (topSum_isLUB hk fun i => 0 * x i).1 ⟨S, hS, rfl⟩
    simpa using this
  · rw [← le_div_iff₀' hc]
    refine (topSum_isLUB hk x).2 ?_
    rintro _ ⟨S, hS, rfl⟩
    rw [le_div_iff₀' hc]
    have := (topSum_isLUB hk fun i => c * x i).1 ⟨S, hS, rfl⟩
    simpa [mul_sum] using this

lemma topSum_pos {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {x : Fin n → ℝ} (h : ∀ i, 0 < x i) : 0 < topSum k x := by
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa using hk)
  refine lt_of_lt_of_le ?_ ((topSum_isLUB hk x).1 ⟨S, hS, rfl⟩)
  exact sum_pos (fun i _ => h i) (card_pos.1 (by omega))

lemma topSum_measurable {n : ℕ} (k : ℕ) : Measurable (topSum (n := n) k) := by
  have : (topSum (n := n) k) = fun x => ⨆ S : {S : Finset (Fin n) // #S = k}, ∑ i ∈ S.1, x i := by
    funext x; rw [topSum, sSup_image']; rfl
  rw [this]
  exact Measurable.iSup fun S => by fun_prop

lemma ae_values (n : ℕ) : ∀ᵐ v ∂(values (Fin n)), ∀ i, 0 < v i ∧ v i ≤ 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂U, 0 < x ∧ x ≤ 1 := by
    have h1 : ∀ᵐ x ∂U, x ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ x ∂U, x ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [h1, h2] with x a b
    exact ⟨lt_of_le_of_ne a.1 (Ne.symm b), a.2⟩
  exact (measurePreserving_eval (fun _ : Fin n => U) i).quasiMeasurePreserving.ae h

/-- **Remark 5.13 of Gafni and Yaish, for every block size.** `n` bidders with independent values, uniform on `[0,1]`;
`k` places in the block, `1 ≤ k < n`; the `k` highest bids win and each winner pays the own bid. Then
(1) the quotient of polynomials in their bid formula has a positive denominator and is at least 1 on `(0,1]`;
(2) their formula is a Bayesian Nash equilibrium: against others who follow it, no bidder with any value `v` in `[0,1]`
gains by any other bid `b`, whatever chance `q`, `q'` of winning the tie rule gives between losing and winning all ties;
(3) the expected part of the surplus (the sum of the `k` highest values) that is paid (the sum of the `k` highest bids)
is at least `(n-k)/n`. -/
theorem revenue_share (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    (∀ v ∈ Set.Ioc (0:ℝ) 1, 0 < P (n - 1) k v ∧ 1 ≤ P n k v / P (n - 1) k v) ∧
    (∀ v ∈ Set.Icc (0:ℝ) 1, ∀ b q q' : ℝ,
      q ∈ Set.Icc (winLow n k (bid n k) b) (winHigh n k (bid n k) b) →
      q' ∈ Set.Icc (winLow n k (bid n k) (bid n k v)) (winHigh n k (bid n k) (bid n k v)) →
      (v - b) * q ≤ (v - bid n k v) * q') ∧
    Integrable (fun v => topSum k (fun i => bid n k (v i)) / topSum k v) (values (Fin n)) ∧
    ((n:ℝ) - k) / n ≤ ∫ v, topSum k (fun i => bid n k (v i)) / topSum k v ∂(values (Fin n)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j < N := by omega
  have le_val : ∀ v ∈ Set.Icc (0:ℝ) 1, bid (N+1) (j+1) v ≤ v := by
    intro v hv
    rcases hv.1.eq_or_lt with h | h
    · rw [← h, bid_zero]
    · rw [bid_eq N j hj v h hv.2, div_le_iff₀ (F_pos N (j+1) (by omega) h hv.2)]
      exact (G_lt N j hj h hv.2).le
  refine ⟨fun v hv => by simpa using ratio_ge_one N j hj hv.1 hv.2, ?_, ?_⟩
  · intro v hv b q q' hq hq'
    have e : (v - bid (N+1) (j+1) v) * F N (j+1) v = v * F N (j+1) v - G N (j+1) v := by
      rw [sub_mul, bid_mul N j hj v hv.1 hv.2]
    have h0 : 0 ≤ v - bid (N+1) (j+1) v := sub_nonneg.2 (le_val v hv)
    have r : v * F N (j+1) v - G N (j+1) v ≤ (v - bid (N+1) (j+1) v) * q' := by
      rw [← e]
      refine mul_le_mul_of_nonneg_left ?_ h0
      rw [← winLow_own N j hj hv]; exact hq'.1
    refine le_trans ?_ r
    rcases le_total b v with hb | hb
    · exact (mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.2 hb)).trans (deviation N j hj hv b)
    · have q0 : 0 ≤ q := le_trans measureReal_nonneg hq.1
      have : (v - b) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) q0
      rw [← e]
      exact this.trans (mul_nonneg h0 (F_nonneg _ _ hv.1 hv.2))
  · set c : ℝ := (((N+1 : ℕ) : ℝ) - ((j+1 : ℕ) : ℝ)) / ((N+1 : ℕ) : ℝ) with hc
    have c0 : 0 ≤ c := by
      have : ((j+1 : ℕ) : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast hkn.le
      exact div_nonneg (by linarith) (by positivity)
    have low : ∀ᵐ v ∂(values (Fin (N+1))), c ≤ topSum (j+1) (fun i => bid (N+1) (j+1) (v i)) / topSum (j+1) v := by
      filter_upwards [ae_values (N+1)] with v hv
      rw [le_div_iff₀ (topSum_pos hk hkn.le fun i => (hv i).1)]
      refine (topSum_mul hkn.le c0 v).trans (topSum_mono hkn.le fun i => ?_)
      have := share_le_bid N j hj (hv i).1.le (hv i).2
      rw [hc]; push_cast at this ⊢; exact this
    have high : ∀ᵐ v ∂(values (Fin (N+1))), topSum (j+1) (fun i => bid (N+1) (j+1) (v i)) / topSum (j+1) v ≤ 1 := by
      filter_upwards [ae_values (N+1)] with v hv
      rw [div_le_one (topSum_pos hk hkn.le fun i => (hv i).1)]
      exact topSum_mono hkn.le fun i => le_val _ ⟨(hv i).1.le, (hv i).2⟩
    have meas : Measurable fun v : Fin (N+1) → ℝ =>
        topSum (j+1) (fun i => bid (N+1) (j+1) (v i)) / topSum (j+1) v := by
      refine Measurable.div ((topSum_measurable (j+1)).comp ?_) (topSum_measurable (j+1))
      refine Measurable.of_eval fun i => ?_
      exact (bid_measurable (N+1) (j+1)).comp (measurable_pi_apply i)
    have int : Integrable (fun v : Fin (N+1) → ℝ =>
        topSum (j+1) (fun i => bid (N+1) (j+1) (v i)) / topSum (j+1) v) (values (Fin (N+1))) := by
      refine Integrable.of_bound meas.aestronglyMeasurable 1 ?_
      filter_upwards [low, high] with v a b
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, b⟩
    refine ⟨int, ?_⟩
    have := integral_mono_ae (integrable_const c) int low
    simpa using this

end PayAsBid

#print axioms PayAsBid.revenue_share
