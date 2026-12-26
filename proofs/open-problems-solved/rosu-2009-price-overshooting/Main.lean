import Mathlib

/-!
I. Rosu, "A Dynamic Model of the Limit Order Book", Review of Financial Studies 22(11), 2009,
p. 4621, footnote 34: "The price overshooting result probably holds under no restrictions, but I
was not able to prove it in full generality."  It does not hold without restrictions.
-/

open Finset

namespace Rosu

/-- The recursive system (14), p. 4619, with the resilient-market condition. States are integers;
`μs i` is the arrival rate of `i`-unit buyers, `M` the largest number of sellers. -/
structure Book (k : ℕ) (M : ℤ) (μ r ν A B : ℝ) (μs : ℕ → ℝ) (f : ℤ → ℝ) : Prop where
  hk : 1 < k
  hM : 0 < M
  hμ : 0 < μ
  hr : 0 < r
  hν : 0 ≤ ν
  hAB : B < A
  hμs : ∀ i ∈ Icc 1 k, 0 < μs i
  resilient : ∑ i ∈ Icc 1 k, (i:ℝ) * μs i < μ
  low : ∀ m : ℤ, 1 - (k:ℤ) ≤ m → m ≤ 0 → f m = A
  step : ∀ m : ℤ, 1 ≤ m → m ≤ M - 1 →
    f m = μ / (μ + ∑ i ∈ Icc 1 k, μs i) * f (m+1)
      + ∑ i ∈ Icc 1 k, μs i / (μ + ∑ i ∈ Icc 1 k, μs i) * f (m - i)
      - r / (μ + ∑ i ∈ Icc 1 k, μs i)
  top : f M = (μs 1 + ν) / (∑ i ∈ Icc 1 k, μs i + ν) * f (M-1)
      + ∑ i ∈ Icc 2 k, μs i / (∑ i ∈ Icc 1 k, μs i + ν) * f (M - i)
      - r / (∑ i ∈ Icc 1 k, μs i + ν)
  top' : f M = B

/-- The level (16) of the `i`th limit order from the bottom, with `m` sellers. -/
noncomputable def a (k : ℕ) (μs : ℕ → ℝ) (f : ℤ → ℝ) (i : ℕ) (m : ℤ) : ℝ :=
  (∑ j ∈ Icc i k, μs j * f (m - j)) / ∑ j ∈ Icc i k, μs j

/-- Temporary and permanent price impact (Definition 3). -/
noncomputable def temp (k : ℕ) (μs : ℕ → ℝ) (f : ℤ → ℝ) (m : ℤ) (i : ℕ) : ℝ :=
  a k μs f (i+1) m - a k μs f 1 m
noncomputable def perm (k : ℕ) (μs : ℕ → ℝ) (f : ℤ → ℝ) (m : ℤ) (i : ℕ) : ℝ :=
  a k μs f 1 (m - i) - a k μs f 1 m

/-- With at least one seller the expected utility is below the upper bound `A`. -/
theorem Book.lt_A {k : ℕ} {M : ℤ} {μ r ν A B : ℝ} {μs : ℕ → ℝ} {f : ℤ → ℝ}
    (H : Book k M μ r ν A B μs f) : ∀ m : ℤ, 1 ≤ m → m ≤ M → f m < A := by
  obtain ⟨x, hx, hmax⟩ := (Icc 1 M).exists_max_image f ⟨M, by simp; exact H.hM⟩
  rw [Finset.mem_Icc] at hx
  suffices h : f x < A from fun m h1 h2 =>
    (hmax m (Finset.mem_Icc.2 ⟨h1, h2⟩)).trans_lt h
  by_contra hc
  push Not at hc
  have hle : ∀ m : ℤ, 1 - (k:ℤ) ≤ m → m ≤ M → f m ≤ f x := by
    intro m h1 h2
    rcases le_or_gt m 0 with h | h
    · rw [H.low m h1 h]; exact hc
    · exact hmax m (Finset.mem_Icc.2 ⟨by omega, h2⟩)
  have hxM : x ≤ M - 1 := by
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, H.top'] at hc; linarith [H.hAB]
    · omega
  have hS : 0 < ∑ i ∈ Icc 1 k, μs i :=
    Finset.sum_pos H.hμs ⟨1, Finset.mem_Icc.2 ⟨le_refl _, H.hk.le⟩⟩
  have hD : 0 < μ + ∑ i ∈ Icc 1 k, μs i := by linarith [H.hμ]
  have h1 : μ / (μ + ∑ i ∈ Icc 1 k, μs i) * f (x+1) ≤
      μ / (μ + ∑ i ∈ Icc 1 k, μs i) * f x :=
    mul_le_mul_of_nonneg_left (hle _ (by omega) (by omega)) (div_pos H.hμ hD).le
  have h2 : ∑ i ∈ Icc 1 k, μs i / (μ + ∑ i ∈ Icc 1 k, μs i) * f (x - i) ≤
      ∑ i ∈ Icc 1 k, μs i / (μ + ∑ i ∈ Icc 1 k, μs i) * f x := by
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (div_pos (H.hμs i hi) hD).le
    rw [Finset.mem_Icc] at hi
    exact hle _ (by omega) (by omega)
  rw [← Finset.sum_mul, ← Finset.sum_div] at h2
  have h3 := H.step x hx.1 hxM
  have h4 : 0 < r / (μ + ∑ i ∈ Icc 1 k, μs i) := div_pos H.hr hD
  have h5 : μ / (μ + ∑ i ∈ Icc 1 k, μs i) * f x
      + (∑ i ∈ Icc 1 k, μs i) / (μ + ∑ i ∈ Icc 1 k, μs i) * f x = f x := by
    rw [← add_mul, ← add_div, div_self hD.ne', one_mul]
  linarith

/-- **Overshooting fails for all arrival rates.** In every equilibrium whose book can hold at
least `k+1` sellers, a market order for `k-1` units that meets `k+1` sellers has a temporary
impact strictly below its permanent impact. -/
theorem no_overshooting {k : ℕ} {M : ℤ} {μ r ν A B : ℝ} {μs : ℕ → ℝ} {f : ℤ → ℝ}
    (H : Book k M μ r ν A B μs f) (_hM : (k:ℤ) + 1 ≤ M) :
    temp k μs f (k+1) (k-1) < perm k μs f (k+1) (k-1) := by
  have hk := H.hk
  have h1A : f 1 < A := H.lt_A 1 (le_refl _) H.hM
  have hS : 0 < ∑ j ∈ Icc 1 k, μs j :=
    Finset.sum_pos H.hμs ⟨1, Finset.mem_Icc.2 ⟨le_refl _, hk.le⟩⟩
  have e1 : a k μs f (k-1+1) (k+1) = f 1 := by
    have hkk : k - 1 + 1 = k := by omega
    have hp : μs k ≠ 0 := (H.hμs k (Finset.mem_Icc.2 ⟨hk.le, le_refl _⟩)).ne'
    unfold a
    rw [hkk, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
      show ((k:ℤ) + 1 - k) = 1 by ring]
    field_simp
  have e2 : f 1 < a k μs f 1 ((k:ℤ) + 1 - ((k-1 : ℕ):ℤ)) := by
    have hc : ((k-1 : ℕ):ℤ) = k - 1 := by omega
    unfold a
    rw [lt_div_iff₀ hS, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨2, Finset.mem_Icc.2 ⟨by omega, hk⟩, ?_⟩
    · have hj' := Finset.mem_Icc.1 hj
      have : f 1 ≤ f ((k:ℤ) + 1 - ((k-1 : ℕ):ℤ) - j) := by
        rcases eq_or_lt_of_le hj'.1 with h | h
        · subst h; rw [hc]; apply le_of_eq; congr 1; push_cast; ring
        · rw [H.low ((k:ℤ) + 1 - ((k-1 : ℕ):ℤ) - j) (by omega) (by omega)]; exact h1A.le
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left this (H.hμs j hj).le
    · have : f ((k:ℤ) + 1 - ((k-1 : ℕ):ℤ) - (2:ℕ)) = A := H.low _ (by omega) (by omega)
      rw [this, mul_comm]
      exact mul_lt_mul_of_pos_left h1A (H.hμs 2 (Finset.mem_Icc.2 ⟨by omega, hk⟩))
  unfold temp perm
  rw [e1]
  linarith

/-- One step: with a nondecreasing hazard rate of the order size, dropping the smallest size lowers
the average as much as removing one seller. -/
theorem a_step {k : ℕ} {μs : ℕ → ℝ} {f : ℤ → ℝ} {N : ℤ} (hpos : ∀ i ∈ Icc 1 k, 0 < μs i)
    (hf : ∀ x y : ℤ, x ≤ y → y ≤ N → f y ≤ f x)
    (hz : ∀ i, 1 ≤ i → i < k → μs i / ∑ j ∈ Icc i k, μs j ≤ μs (i+1) / ∑ j ∈ Icc (i+1) k, μs j) :
    ∀ n i : ℕ, i + n + 1 = k → 1 ≤ i → ∀ m : ℤ, m - (i+1) ≤ N →
      a k μs f (i+1) m ≤ a k μs f i (m-1) := by
  have T : ∀ i, 1 ≤ i → i ≤ k → 0 < ∑ j ∈ Icc i k, μs j := fun i h1 h2 =>
    Finset.sum_pos (fun j hj => hpos j (Finset.mem_Icc.2
      ⟨h1.trans (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2⟩)) ⟨i, Finset.mem_Icc.2 ⟨le_refl _, h2⟩⟩
  -- every level is at least the utility just below it
  have low : ∀ i, 1 ≤ i → i ≤ k → ∀ m : ℤ, m - i ≤ N → f (m - i) ≤ a k μs f i m := by
    intro i h1 h2 m hm
    unfold a
    rw [le_div_iff₀ (T i h1 h2), Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_Icc.1 hj
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hf _ _ (by omega) hm)
      (hpos j (Finset.mem_Icc.2 ⟨h1.trans hj'.1, hj'.2⟩)).le
  have split : ∀ i, 1 ≤ i → i < k → ∀ m : ℤ, a k μs f i m =
      μs i / (∑ j ∈ Icc i k, μs j) * f (m - i)
        + (1 - μs i / ∑ j ∈ Icc i k, μs j) * a k μs f (i+1) m := by
    intro i h1 h2 m
    have t1 := T i h1 h2.le
    have t2 := T (i+1) (by omega) h2
    have e : ∀ g : ℕ → ℝ, ∑ j ∈ Icc i k, g j = g i + ∑ j ∈ Icc (i+1) k, g j := by
      intro g
      rw [← Finset.insert_Icc_add_one_left_eq_Icc h2.le, Finset.sum_insert (by simp)]
    have e1 := e μs
    unfold a
    rw [e (fun j => μs j * f (m - j))]
    have : 1 - μs i / ∑ j ∈ Icc i k, μs j = (∑ j ∈ Icc (i+1) k, μs j) / ∑ j ∈ Icc i k, μs j := by
      rw [eq_div_iff t1.ne', sub_mul, div_mul_cancel₀ _ t1.ne', e1]; ring
    rw [this]
    field_simp
  intro n
  induction n with
  | zero =>
    intro i hi h1 m hm
    have hik : i + 1 = k := by omega
    have e : a k μs f (i+1) m = f (m - (i+1 : ℕ)) := by
      have hp : μs k ≠ 0 := (hpos k (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩)).ne'
      unfold a
      rw [hik, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
      field_simp
    rw [e, show m - ((i+1 : ℕ):ℤ) = m - 1 - i by push_cast; ring]
    exact low i h1 (by omega) _ (by omega)
  | succ n ih =>
    intro i hi h1 m hm
    have s1 := split (i+1) (by omega) (by omega) m
    have s2 := split i h1 (by omega) (m-1)
    have i1 := ih (i+1) (by omega) (by omega) m (by push_cast; omega)
    have l1 := low (i+1) (by omega) (by omega) (m-1) (by push_cast; omega)
    have m1 : f (m - 1 - i) ≤ f (m - 1 - ((i+1 : ℕ):ℤ)) :=
      hf _ _ (by push_cast; omega) (by omega)
    have t := T (i+1) (by omega) (by omega)
    have h1' : μs (i+1) / ∑ j ∈ Icc (i+1) k, μs j ≤ 1 := by
      rw [div_le_one t]
      exact Finset.single_le_sum (f := μs) (fun j hj => (hpos j (Finset.mem_Icc.2
        ⟨by have := (Finset.mem_Icc.1 hj).1; omega, (Finset.mem_Icc.1 hj).2⟩)).le)
        (Finset.mem_Icc.2 ⟨le_refl _, by omega⟩)
    have hz' := hz i h1 (by omega)
    rw [show m - ((i+1 : ℕ):ℤ) = m - 1 - i by push_cast; ring] at s1
    rw [s1, s2]
    have q1 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 h1')
    have q2 := mul_nonneg (sub_nonneg.2 hz') (sub_nonneg.2 (m1.trans l1))
    linarith

/-- **When large orders are not rare, no order overshoots.** If the hazard rate
`μ_i / (μ_i + … + μ_k)` of the order size is nondecreasing (equal rates, for instance) and `f` is
decreasing, then the temporary impact is at most the permanent impact for every order size. -/
theorem never_overshoots {k : ℕ} {μs : ℕ → ℝ} {f : ℤ → ℝ} {M : ℤ}
    (hpos : ∀ i ∈ Icc 1 k, 0 < μs i) (hf : ∀ x y : ℤ, x ≤ y → y ≤ M → f y ≤ f x)
    (hz : ∀ i, 1 ≤ i → i < k → μs i / ∑ j ∈ Icc i k, μs j ≤ μs (i+1) / ∑ j ∈ Icc (i+1) k, μs j)
    {m : ℤ} (hm : m ≤ M) {i : ℕ} (hik : i + 1 ≤ k) :
    temp k μs f m i ≤ perm k μs f m i := by
  have main : ∀ i : ℕ, i + 1 ≤ k → ∀ m : ℤ, m ≤ M → a k μs f (i+1) m ≤ a k μs f 1 (m - i) := by
    intro i
    induction i with
    | zero => intro _ m _; simp
    | succ i ih =>
      intro h m hm
      have s := a_step hpos hf hz (k - (i+1) - 1) (i+1) (by omega) (by omega) m (by push_cast; omega)
      have s' := ih (by omega) (m-1) (by omega)
      rw [show m - 1 - (i:ℤ) = m - ((i+1 : ℕ):ℤ) by push_cast; ring] at s'
      exact s.trans s'
  unfold temp perm
  linarith [main i hik m hm]

/-- Equal arrival rates have a nondecreasing hazard rate. -/
theorem equal_rates_hazard {k : ℕ} {c : ℝ} (hc : 0 < c) (i : ℕ) (_h1 : 1 ≤ i) (h2 : i < k) :
    c / ∑ _j ∈ Icc i k, c ≤ c / ∑ _j ∈ Icc (i+1) k, c := by
  apply div_le_div_of_nonneg_left hc.le
  · simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : (0:ℝ) < ((k + 1 - (i+1) : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k + 1 - (i+1))
    positivity
  · simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hc.le
    exact_mod_cast (by omega : k + 1 - (i+1) ≤ k + 1 - i)

/-- The utilities of the example: 2, 1, 3/4, 5/8. -/
noncomputable def fx (m : ℤ) : ℝ :=
  if m ≤ 0 then 2 else if m = 1 then 1 else if m = 2 then 3/4 else 5/8

/-- An exact equilibrium with one-unit and two-unit orders at the same rate, three sellers at
most: `μ = 4`, `μ₁ = μ₂ = 1`, `r = 1`, `ν = 4`, `A = 2`, `B = 5/8`. -/
theorem example_book : Book 2 3 4 1 4 2 (5/8) (fun _ => 1) fx := by
  have s : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  constructor
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro i _; norm_num
  · rw [s]; norm_num
  · intro m _ h; simp [fx, h]
  · intro m h1 h2
    have : m = 1 ∨ m = 2 := by omega
    rw [s]
    rcases this with h | h <;> subst h <;> norm_num [fx]
  · rw [s]; norm_num [fx]
  · norm_num [fx]

/-- In the example the ask moves from 7/8 to 1 after a one-unit order and then on to 3/2. -/
theorem example_prices : a 2 (fun _ => 1) fx 1 3 = 7/8 ∧ a 2 (fun _ => 1) fx 2 3 = 1 ∧
    a 2 (fun _ => 1) fx 1 2 = 3/2 ∧
    temp 2 (fun _ => 1) fx 3 1 = 1/8 ∧ perm 2 (fun _ => 1) fx 3 1 = 5/8 := by
  have s : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h1 : a 2 (fun _ => 1) fx 1 3 = 7/8 := by unfold a; rw [s]; norm_num [fx]
  have h2 : a 2 (fun _ => 1) fx 2 3 = 1 := by unfold a; norm_num [fx]
  have h3 : a 2 (fun _ => 1) fx 1 2 = 3/2 := by unfold a; rw [s]; norm_num [fx]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold temp; rw [h1]; norm_num [h2]
  · unfold perm; rw [h1]; norm_num [h3]

/-- So the result of Proposition 8 does not hold without restrictions. -/
theorem footnote34_false : ¬ ∀ (k : ℕ) (M : ℤ) (μ r ν A B : ℝ) (μs : ℕ → ℝ) (f : ℤ → ℝ),
    Book k M μ r ν A B μs f → ∀ (m : ℤ) (i : ℕ), 1 ≤ i → i + 1 ≤ k → (i:ℤ) + 1 ≤ m → m ≤ M →
      perm k μs f m i < temp k μs f m i := by
  intro h
  have := h 2 3 4 1 4 2 (5/8) (fun _ => 1) fx example_book 3 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [example_prices.2.2.2.1, example_prices.2.2.2.2] at this
  norm_num at this

end Rosu

#print axioms Rosu.no_overshooting
#print axioms Rosu.never_overshoots
#print axioms Rosu.equal_rates_hazard
#print axioms Rosu.example_book
#print axioms Rosu.footnote34_false
