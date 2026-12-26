import Mathlib

/-!
# A conjecture of Arieli, Babichenko and Mueller-Frank on naive sequential learning fails

Source: I. Arieli, Y. Babichenko, M. Mueller-Frank, "Sequential Naive Learning".
* arXiv:2101.02897v1 (8 January 2021), Section 6, page 20: "one may conjecture that observational
  equivalence with DeGroot prior formation paired with probability matching is a necessary
  condition for adequate learning within the class of size-invariant prior formation functions."
* Version of February 2024 (SSRN 3753401), Section 4, page 15: "We conjecture that observational
  equivalence with proportional social belief formation paired with probability matching is a
  necessary condition for universal asymptotic learning within the class of size-invariant
  social belief formation functions."

In plain words. Agents act one after another in one of two states. Each sees the share `x` of
earlier agents who chose action 1 and a private signal. The agent turns the share into a prior
`g x`, joins it with the signal by Bayes' rule, and plays action 1 with probability `σ` of the
posterior. The rule learns (adequately, or universally) when, whatever the signals are as long
as their laws in the two states differ, the chance that a late agent picks the action matching
the state tends to 1. The source proves that `g = id` with `σ = id` does this, and conjectures
that every pair `(g, σ)` which does it makes the agents act exactly as under `(id, id)`.

This file gives a pair that learns and does not act as `(id, id)`:
`g x = x² / (x² + (1-x)²)` and `σ y = √y / (√y + √(1-y))`.

How the model is written here.
* An information structure is a probability measure `ν` on the signals (their law under the even
  prior, that is the mean of the two laws `F₀`, `F₁`) and a measurable `p` with values in
  `[0, 1]`, the private belief: the probability of state 1 given the signal under the even prior.
  Then `F₁` has density `2 p` and `F₀` has density `2 (1 - p)` with respect to `ν`, so `p` has
  mean 1/2. The two laws differ exactly when `p ≠ 1/2` with positive probability. Signals that
  reveal the state (`p = 0` or `p = 1`) are allowed.
* `urn1 g σ ν p x` and `urn0 g σ ν p x` are the chances of action 1 at share `x` in state 1
  and in state 0.
* `Ev f t k m h` is the expected value of `h` of the record after `t` more agents, when the
  record holds `k` ones and `m` zeros and the next action is 1 with chance `f (k/(k+m))`.
  So `Ev f t k0 m0 (fun k m => f (share k m))` is the chance that the agent acting after `t`
  others plays 1, when the process starts from the record `(k0, m0)`.

The final theorem is `conjecture_fails`, at the end.
-/

open Filter Topology Finset

noncomputable section

/-- Expected value of `h k m` after `t` more agents have acted, when the record now holds `k`
actions 1 and `m` actions 0 and each next action is 1 with probability `f (k/(k+m))`. -/
def Ev (f : ℝ → ℝ) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℝ) → ℝ
  | 0, k, m, h => h k m
  | t+1, k, m, h =>
      f ((k:ℝ)/((k:ℝ)+(m:ℝ))) * Ev f t (k+1) m h
        + (1 - f ((k:ℝ)/((k:ℝ)+(m:ℝ)))) * Ev f t k (m+1) h

/-- the share of actions 1 on the record -/
def share (k m : ℕ) : ℝ := (k:ℝ)/((k:ℝ)+(m:ℝ))

lemma share_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) : 0 < share k m ∧ share k m < 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold share
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

lemma Ev_mono (f : ℝ → ℝ) (hf0 : ∀ x, 0 < x → x < 1 → 0 ≤ f x) (hf1 : ∀ x, 0 < x → x < 1 → f x ≤ 1)
    (h h' : ℕ → ℕ → ℝ) (hh : ∀ k m, 1 ≤ k → 1 ≤ m → h k m ≤ h' k m) :
    ∀ t k m, 1 ≤ k → 1 ≤ m → Ev f t k m h ≤ Ev f t k m h' := by
  intro t
  induction t with
  | zero => intro k m hk hm; simpa [Ev] using hh k m hk hm
  | succ t ih =>
    intro k m hk hm
    obtain ⟨hx0, hx1⟩ := share_pos hk hm
    have a0 := hf0 _ hx0 hx1
    have a1 := hf1 _ hx0 hx1
    have i1 := ih (k+1) m (by omega) hm
    have i2 := ih k (m+1) hk (by omega)
    simp only [Ev]
    unfold share at a0 a1
    nlinarith [mul_le_mul_of_nonneg_left i1 a0, mul_le_mul_of_nonneg_left i2 (sub_nonneg.mpr a1)]

lemma Ev_one_sub (f : ℝ → ℝ) (h : ℕ → ℕ → ℝ) :
    ∀ t k m, Ev f t k m (fun k m => 1 - h k m) = 1 - Ev f t k m h := by
  intro t
  induction t with
  | zero => intro k m; simp [Ev]
  | succ t ih => intro k m; simp only [Ev, ih]; ring

lemma Ev_const (f : ℝ → ℝ) (c : ℝ) : ∀ t k m, Ev f t k m (fun _ _ => c) = c := by
  intro t
  induction t with
  | zero => intro k m; simp [Ev]
  | succ t ih => intro k m; simp only [Ev, ih]; ring

/-- The weight used in the proof: zeros over (ones minus one plus `lam`). -/
def W (lam : ℝ) (k m : ℕ) : ℝ := (m:ℝ)/((k:ℝ) - 1 + lam)

/-- One step: the expected weight falls by the factor `1 - c/n`. -/
lemma step_ineq (d c lam fx k m : ℝ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hc : 0 < c) (hlam : 0 < lam) (hlc : lam * (1 + c) ≤ d - c)
    (hf : k/(k+m) + d * (k/(k+m)) * (1 - k/(k+m)) ≤ fx) :
    fx * (m/((k+1) - 1 + lam)) + (1 - fx) * ((m+1)/(k - 1 + lam))
      ≤ (1 - c/(k+m)) * (m/(k - 1 + lam)) := by
  have hn : 0 < k + m := by linarith
  have ha : 0 < k + lam := by linarith
  have hb : 0 < k - 1 + lam := by linarith
  have hd : c ≤ d := by nlinarith
  -- the bound on fx without divisions
  have hf' : k * (k+m) + d * k * m ≤ fx * (k+m)^2 := by
    have e : k/(k+m) + d * (k/(k+m)) * (1 - k/(k+m)) = (k * (k+m) + d * k * m)/(k+m)^2 := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at hf
    exact hf
  have key : (k+lam) * ((k+m) + c * m) ≤ fx * ((k+m) + lam) * (k+m) := by
    have h1 : (k+lam) * ((k+m) + c*m) * (k+m) ≤ (k * (k+m) + d * k * m) * ((k+m) + lam) := by
      have h2 : 0 ≤ m * ((k+m) * ((d - c) * k - lam - lam * c) + d * k * lam) := by
        have : 0 ≤ (d - c) * k - lam - lam * c := by nlinarith
        have hd0 : 0 ≤ d := by linarith
        exact mul_nonneg (by linarith)
          (add_nonneg (mul_nonneg hn.le this) (mul_nonneg (mul_nonneg hd0 (by linarith)) hlam.le))
      nlinarith
    have h3 : (k * (k+m) + d * k * m) * ((k+m) + lam) ≤ fx * (k+m)^2 * ((k+m) + lam) :=
      mul_le_mul_of_nonneg_right hf' (by linarith)
    have h4 : (k+lam) * ((k+m) + c*m) * (k+m) ≤ (fx * ((k+m) + lam) * (k+m)) * (k+m) := by
      nlinarith
    exact le_of_mul_le_mul_right h4 hn
  have e1 : (k+1) - 1 + lam = k + lam := by ring
  rw [e1]
  have : (1 - c/(k+m)) * (m/(k - 1 + lam)) - (fx * (m/(k + lam)) + (1 - fx) * ((m+1)/(k - 1 + lam)))
      = (fx * ((k+m) + lam) * (k+m) - (k+lam) * ((k+m) + c * m)) / ((k - 1 + lam) * (k + lam) * (k+m)) := by
    field_simp; ring
  have h5 : 0 ≤ (fx * ((k+m) + lam) * (k+m) - (k+lam) * ((k+m) + c * m)) / ((k - 1 + lam) * (k + lam) * (k+m)) := by
    apply div_nonneg (by linarith) (by positivity)
  linarith

lemma Ev_W (f : ℝ → ℝ) (d c lam : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hlam : 0 < lam)
    (hlc : lam * (1 + c) ≤ d - c)
    (hf1 : ∀ x, 0 < x → x < 1 → f x ≤ 1)
    (hf : ∀ x, 0 < x → x < 1 → x + d * x * (1 - x) ≤ f x) :
    ∀ t k m, 1 ≤ k → 1 ≤ m →
      Ev f t k m (W lam) ≤ W lam k m * ∏ i ∈ range t, (1 - c/((k:ℝ)+(m:ℝ)+(i:ℝ))) := by
  have hd : 0 < d := by nlinarith
  intro t
  induction t with
  | zero => intro k m hk hm; simp [Ev]
  | succ t ih =>
    intro k m hk hm
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    obtain ⟨hx0, hx1⟩ := share_pos hk hm
    unfold share at hx0 hx1
    have a1 := hf1 _ hx0 hx1
    have alow := hf _ hx0 hx1
    have a0 : 0 ≤ f ((k:ℝ)/((k:ℝ)+(m:ℝ))) := by
      have : 0 ≤ d * ((k:ℝ)/((k:ℝ)+(m:ℝ))) * (1 - (k:ℝ)/((k:ℝ)+(m:ℝ))) := by
        apply mul_nonneg (mul_nonneg hd.le hx0.le); linarith
      linarith
    have i1 := ih (k+1) m (by omega) hm
    have i2 := ih k (m+1) hk (by omega)
    set Q : ℝ := ∏ i ∈ range t, (1 - c/((k:ℝ)+(m:ℝ)+1+(i:ℝ))) with hQ
    have hQ0 : 0 ≤ Q := by
      apply prod_nonneg
      intro i _
      have : c/((k:ℝ)+(m:ℝ)+1+(i:ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0:ℝ) ≤ i := by positivity
        linarith
      linarith
    have e1 : (∏ i ∈ range t, (1 - c/(((k+1:ℕ):ℝ)+(m:ℝ)+(i:ℝ)))) = Q := by
      apply prod_congr rfl; intro i _; push_cast; ring_nf
    have e2 : (∏ i ∈ range t, (1 - c/((k:ℝ)+((m+1:ℕ):ℝ)+(i:ℝ)))) = Q := by
      apply prod_congr rfl; intro i _; push_cast; ring_nf
    rw [e1] at i1
    rw [e2] at i2
    have e3 : (∏ i ∈ range (t+1), (1 - c/((k:ℝ)+(m:ℝ)+(i:ℝ)))) = (1 - c/((k:ℝ)+(m:ℝ))) * Q := by
      rw [prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      apply prod_congr rfl; intro i _; ring_nf
    rw [e3]
    have st := step_ineq d c lam (f ((k:ℝ)/((k:ℝ)+(m:ℝ)))) k m hk' hm' hc hlam hlc alow
    simp only [Ev]
    have w1 : W lam (k+1) m = (m:ℝ)/(((k:ℝ)+1) - 1 + lam) := by simp [W]
    have w2 : W lam k (m+1) = ((m:ℝ)+1)/((k:ℝ) - 1 + lam) := by simp [W]
    have w3 : W lam k m = (m:ℝ)/((k:ℝ) - 1 + lam) := rfl
    rw [w1] at i1
    rw [w2] at i2
    rw [w3]
    calc f ((k:ℝ)/((k:ℝ)+(m:ℝ))) * Ev f t (k+1) m (W lam)
          + (1 - f ((k:ℝ)/((k:ℝ)+(m:ℝ)))) * Ev f t k (m+1) (W lam)
        ≤ f ((k:ℝ)/((k:ℝ)+(m:ℝ))) * ((m:ℝ)/(((k:ℝ)+1) - 1 + lam) * Q)
          + (1 - f ((k:ℝ)/((k:ℝ)+(m:ℝ)))) * (((m:ℝ)+1)/((k:ℝ) - 1 + lam) * Q) := by
          nlinarith [mul_le_mul_of_nonneg_left i1 a0, mul_le_mul_of_nonneg_left i2 (sub_nonneg.mpr a1)]
      _ = (f ((k:ℝ)/((k:ℝ)+(m:ℝ))) * ((m:ℝ)/(((k:ℝ)+1) - 1 + lam))
          + (1 - f ((k:ℝ)/((k:ℝ)+(m:ℝ)))) * (((m:ℝ)+1)/((k:ℝ) - 1 + lam))) * Q := by ring
      _ ≤ ((1 - c/((k:ℝ)+(m:ℝ))) * ((m:ℝ)/((k:ℝ) - 1 + lam))) * Q :=
          mul_le_mul_of_nonneg_right st hQ0
      _ = (m:ℝ)/((k:ℝ) - 1 + lam) * ((1 - c/((k:ℝ)+(m:ℝ))) * Q) := by ring

lemma prod_tendsto_zero (c n0 : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hn0 : 1 ≤ n0) :
    Tendsto (fun t : ℕ => ∏ i ∈ range t, (1 - c/(n0+(i:ℝ)))) atTop (𝓝 0) := by
  have hle : ∀ t : ℕ, ∏ i ∈ range t, (1 - c/(n0+(i:ℝ)))
      ≤ Real.exp (-(c/n0) * ∑ i ∈ range t, (1 / ((i:ℝ) + 1))) := by
    intro t
    rw [mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i _
      have : c/(n0+(i:ℝ)) ≤ 1 := by
        have : (0:ℝ) ≤ i := by positivity
        rw [div_le_one (by linarith)]
        linarith
      linarith
    · intro i _
      have hi : (0:ℝ) ≤ i := by positivity
      have h1 : -(c/n0) * (1/((i:ℝ)+1)) + 1 ≤ Real.exp (-(c/n0) * (1/((i:ℝ)+1))) := Real.add_one_le_exp _
      have h2 : c/n0 * (1/((i:ℝ)+1)) ≤ c/(n0+(i:ℝ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith [mul_nonneg hc.le (mul_nonneg hi (sub_nonneg.mpr hn0))]
      linarith
  have hlim : Tendsto (fun t : ℕ => Real.exp (-(c/n0) * ∑ i ∈ range t, (1 / ((i:ℝ) + 1)))) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hcn : 0 < c/n0 := div_pos hc (by linarith)
    exact Tendsto.const_mul_atTop_of_neg (by linarith) this
  apply squeeze_zero _ hle hlim
  intro t
  apply prod_nonneg
  intro i _
  have : c/(n0+(i:ℝ)) ≤ 1 := by
    have : (0:ℝ) ≤ i := by positivity
    rw [div_le_one (by linarith)]
    linarith
  linarith

/-- The chain learns: if the chance of action 1 at share `x` is at least `x + d x (1-x)`
for some `d > 0`, then from any record with at least one action of each kind the chance that
the agent after `t` others plays 1 tends to 1. -/
theorem chain_learns (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (k0 m0 : ℕ) (hk0 : 1 ≤ k0) (hm0 : 1 ≤ m0)
    (hf1 : ∀ x, 0 < x → x < 1 → f x ≤ 1)
    (hf : ∀ x, 0 < x → x < 1 → x + d * x * (1 - x) ≤ f x) :
    Tendsto (fun t => Ev f t k0 m0 (fun k m => f (share k m))) atTop (𝓝 1) := by
  set c : ℝ := d/2 with hc
  set lam : ℝ := (d - c)/(1 + c) with hlam
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by linarith
  have hlam0 : 0 < lam := by
    apply div_pos <;> linarith
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by linarith)]; linarith
  have hlc : lam * (1 + c) ≤ d - c := by
    rw [hlam, div_mul_cancel₀]; linarith
  have hf0 : ∀ x, 0 < x → x < 1 → 0 ≤ f x := by
    intro x h0 h1
    have := hf x h0 h1
    have : 0 ≤ d * x * (1 - x) := by
      apply mul_nonneg (mul_nonneg hd.le h0.le); linarith
    linarith
  -- lower bound
  have low : ∀ t, 1 - W lam k0 m0 * ∏ i ∈ range t, (1 - c/((k0:ℝ)+(m0:ℝ)+(i:ℝ)))
      ≤ Ev f t k0 m0 (fun k m => f (share k m)) := by
    intro t
    have h1 := Ev_W f d c lam hc0 hc1 hlam0 hlc hf1 hf t k0 m0 hk0 hm0
    have h2 : Ev f t k0 m0 (fun k m => 1 - W lam k m) ≤ Ev f t k0 m0 (fun k m => f (share k m)) := by
      apply Ev_mono f hf0 hf1 _ _ _ t k0 m0 hk0 hm0
      intro k m hk hm
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      obtain ⟨hx0, hx1⟩ := share_pos hk hm
      have h3 := hf _ hx0 hx1
      have h4 : 0 ≤ d * share k m * (1 - share k m) := by
        apply mul_nonneg (mul_nonneg hd.le hx0.le); linarith
      have h5 : 1 - W lam k m ≤ share k m := by
        unfold W share
        have hb : 0 < (k:ℝ) - 1 + lam := by linarith
        have hn : 0 < (k:ℝ) + m := by linarith
        have : (m:ℝ)/((k:ℝ)+m) ≤ (m:ℝ)/((k:ℝ) - 1 + lam) := by
          apply div_le_div_of_nonneg_left (by linarith) hb (by linarith)
        have e : (k:ℝ)/((k:ℝ)+m) = 1 - (m:ℝ)/((k:ℝ)+m) := by field_simp; ring
        rw [e]; linarith
      linarith
    rw [Ev_one_sub] at h2
    linarith
  have up : ∀ t, Ev f t k0 m0 (fun k m => f (share k m)) ≤ 1 := by
    intro t
    have := Ev_mono f hf0 hf1 (fun k m => f (share k m)) (fun _ _ => 1)
      (fun k m hk hm => hf1 _ (share_pos hk hm).1 (share_pos hk hm).2) t k0 m0 hk0 hm0
    rwa [Ev_const] at this
  have lim : Tendsto (fun t : ℕ => 1 - W lam k0 m0 * ∏ i ∈ range t, (1 - c/((k0:ℝ)+(m0:ℝ)+(i:ℝ))))
      atTop (𝓝 1) := by
    have hk0' : (1:ℝ) ≤ k0 := by exact_mod_cast hk0
    have hm0' : (1:ℝ) ≤ m0 := by exact_mod_cast hm0
    have := (prod_tendsto_zero c ((k0:ℝ)+(m0:ℝ)) hc0 hc1 (by linarith)).const_mul (W lam k0 m0)
    have := this.const_sub 1
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds low up


open MeasureTheory

lemma Ev_congr (f : ℝ → ℝ) (h h' : ℕ → ℕ → ℝ) (hh : ∀ k m, 1 ≤ k → 1 ≤ m → h k m = h' k m) :
    ∀ t k m, 1 ≤ k → 1 ≤ m → Ev f t k m h = Ev f t k m h' := by
  intro t
  induction t with
  | zero => intro k m hk hm; simpa [Ev] using hh k m hk hm
  | succ t ih =>
    intro k m hk hm
    simp only [Ev]
    rw [ih (k+1) m (by omega) hm, ih k (m+1) hk (by omega)]

/-- Swapping the names of the two actions. -/
lemma Ev_mirror (f : ℝ → ℝ) (h : ℕ → ℕ → ℝ) :
    ∀ t k m, 1 ≤ k → 1 ≤ m →
      Ev f t k m h = Ev (fun x => 1 - f (1 - x)) t m k (fun a b => h b a) := by
  intro t
  induction t with
  | zero => intro k m _ _; simp [Ev]
  | succ t ih =>
    intro k m hk hm
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have e : 1 - (m:ℝ)/((m:ℝ)+(k:ℝ)) = (k:ℝ)/((k:ℝ)+(m:ℝ)) := by
      have : (m:ℝ)+(k:ℝ) ≠ 0 := by linarith
      have : (k:ℝ)+(m:ℝ) ≠ 0 := by linarith
      field_simp; ring
    simp only [Ev]
    rw [ih (k+1) m (by omega) hm, ih k (m+1) hk (by omega), e]
    ring

/-! ## The model of the source -/

/-- Bayes' rule: the posterior probability of state 1 from the prior `b` and the private
belief `p` (the probability of state 1 given the signal alone, under the even prior). -/
def bayes (b p : ℝ) : ℝ := p * b / (p * b + (1 - p) * (1 - b))

/-- The chance that an agent plays action 1 when the share of actions 1 on the record is `x`
and the signal gives the private belief `p`: prior `gg x`, Bayes' rule, then the decision
rule `ss`. -/
def actProb (gg ss : ℝ → ℝ) (x p : ℝ) : ℝ := ss (bayes (gg x) p)

/-- The chance of action 1 at share `x` in state 1. Here `ν` is the law of the signal under the
even prior and `p s` the private belief at signal `s`, so the law of the signal in state 1
has density `2 p` with respect to `ν`. -/
def urn1 {S : Type*} [MeasurableSpace S] (gg ss : ℝ → ℝ) (ν : Measure S) (p : S → ℝ) (x : ℝ) : ℝ :=
  ∫ s, 2 * p s * actProb gg ss x (p s) ∂ν

/-- The chance of action 1 at share `x` in state 0 (density `2 (1 - p)` with respect to `ν`). -/
def urn0 {S : Type*} [MeasurableSpace S] (gg ss : ℝ → ℝ) (ν : Measure S) (p : S → ℝ) (x : ℝ) : ℝ :=
  ∫ s, 2 * (1 - p s) * actProb gg ss x (p s) ∂ν

/-- The prior formation of the counterexample: prior odds are the square of the odds of the shares. -/
def gPrior (x : ℝ) : ℝ := x ^ 2 / (x ^ 2 + (1 - x) ^ 2)

/-- The decision rule of the counterexample: the odds of playing 1 are the square root of the
posterior odds. -/
def sigmaRule (y : ℝ) : ℝ := Real.sqrt y / (Real.sqrt y + Real.sqrt (1 - y))

lemma rq_pos (x p : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < x * Real.sqrt p + (1 - x) * Real.sqrt (1 - p) := by
  have hr := Real.sqrt_nonneg p
  have hq := Real.sqrt_nonneg (1 - p)
  have er := Real.sq_sqrt hp0
  have eq := Real.sq_sqrt (show (0:ℝ) ≤ 1 - p by linarith)
  by_contra h
  rw [not_lt] at h
  have h1 : 0 ≤ x * Real.sqrt p := mul_nonneg hx0.le hr
  have h2 : 0 ≤ (1 - x) * Real.sqrt (1 - p) := mul_nonneg (by linarith) hq
  have a0 : x * Real.sqrt p = 0 := by linarith
  have b0 : (1 - x) * Real.sqrt (1 - p) = 0 := by linarith
  have a1 : Real.sqrt p = 0 := by
    rcases mul_eq_zero.mp a0 with h | h
    · linarith
    · exact h
  have b1 : Real.sqrt (1 - p) = 0 := by
    rcases mul_eq_zero.mp b0 with h | h
    · linarith
    · exact h
  rw [a1] at er
  rw [b1] at eq
  nlinarith

/-- What the agent of the counterexample does, in closed form. -/
lemma act_eq (x p : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    actProb gPrior sigmaRule x p
      = x * Real.sqrt p / (x * Real.sqrt p + (1 - x) * Real.sqrt (1 - p)) := by
  set r := Real.sqrt p with hr
  set q := Real.sqrt (1 - p) with hq
  have hr0 : 0 ≤ r := Real.sqrt_nonneg p
  have hq0 : 0 ≤ q := Real.sqrt_nonneg (1 - p)
  have er : p = r ^ 2 := (Real.sq_sqrt hp0).symm
  have eq : 1 - p = q ^ 2 := (Real.sq_sqrt (show (0:ℝ) ≤ 1 - p by linarith)).symm
  have hpos := rq_pos x p hx0 hx1 hp0 hp1
  have h1x : 0 < 1 - x := by linarith
  have hD : 0 < (r * x) ^ 2 + (q * (1 - x)) ^ 2 := by
    by_contra h
    rw [not_lt] at h
    have a0 : (r * x) ^ 2 = 0 := by nlinarith [sq_nonneg (r * x), sq_nonneg (q * (1 - x))]
    have b0 : (q * (1 - x)) ^ 2 = 0 := by nlinarith [sq_nonneg (r * x), sq_nonneg (q * (1 - x))]
    have a1 : r * x = 0 := by simpa using a0
    have b1 : q * (1 - x) = 0 := by simpa using b0
    nlinarith
  have h1 : 0 < x ^ 2 + (1 - x) ^ 2 := by positivity
  have hy : bayes (gPrior x) p = (r * x) ^ 2 / ((r * x) ^ 2 + (q * (1 - x)) ^ 2) := by
    unfold bayes gPrior
    have h3 : p * (x ^ 2 / (x ^ 2 + (1 - x) ^ 2)) + (1 - p) * (1 - x ^ 2 / (x ^ 2 + (1 - x) ^ 2))
        = ((r * x) ^ 2 + (q * (1 - x)) ^ 2) / (x ^ 2 + (1 - x) ^ 2) := by
      rw [eq, er]; field_simp; ring
    rw [h3, er]
    field_simp
  have hy1 : 1 - (r * x) ^ 2 / ((r * x) ^ 2 + (q * (1 - x)) ^ 2)
      = (q * (1 - x)) ^ 2 / ((r * x) ^ 2 + (q * (1 - x)) ^ 2) := by
    have hDne := hD.ne'
    rw [eq_div_iff hDne, sub_mul, div_mul_cancel₀ _ hDne]; ring
  unfold actProb sigmaRule
  rw [hy, hy1, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_nonneg hq0 h1x.le)]
  have hs : 0 < Real.sqrt ((r * x) ^ 2 + (q * (1 - x)) ^ 2) := Real.sqrt_pos.mpr hD
  rw [← add_div, div_div_div_cancel_right₀ hs.ne']
  congr 1 <;> ring

/-- Pointwise inequality behind the drift in state 1 (`r = √p`, `q = √(1-p)`). -/
lemma point1 (x r q : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hr : 0 ≤ r) (_hq : 0 ≤ q)
    (hD : 0 < x * r + (1 - x) * q) :
    2 * r ^ 2 * x + x * (1 - x) * (r ^ 2 - q ^ 2) + x * (1 - x) * (r - q) ^ 2
      ≤ 2 * r ^ 2 * (x * r / (x * r + (1 - x) * q)) := by
  rw [mul_div_assoc', le_div_iff₀ hD]
  have e : 2 * r ^ 2 * (x * r) - (2 * r ^ 2 * x + x * (1 - x) * (r ^ 2 - q ^ 2)
      + x * (1 - x) * (r - q) ^ 2) * (x * r + (1 - x) * q) = 2 * x * (1 - x) ^ 2 * (r - q) ^ 2 * r := by
    ring
  have : 0 ≤ 2 * x * (1 - x) ^ 2 * (r - q) ^ 2 * r := by positivity
  linarith

/-- Pointwise inequality behind the drift in state 0. -/
lemma point0 (x r q : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (_hr : 0 ≤ r) (hq : 0 ≤ q)
    (hD : 0 < x * r + (1 - x) * q) :
    2 * q ^ 2 * (x * r / (x * r + (1 - x) * q))
      ≤ 2 * q ^ 2 * x + x * (1 - x) * (r ^ 2 - q ^ 2) - x * (1 - x) * (r - q) ^ 2 := by
  rw [mul_div_assoc', div_le_iff₀ hD]
  have e : (2 * q ^ 2 * x + x * (1 - x) * (r ^ 2 - q ^ 2) - x * (1 - x) * (r - q) ^ 2)
      * (x * r + (1 - x) * q) - 2 * q ^ 2 * (x * r) = 2 * x ^ 2 * (1 - x) * (r - q) ^ 2 * q := by
    ring
  have : 0 ≤ 2 * x ^ 2 * (1 - x) * (r - q) ^ 2 * q := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  linarith

/-! ## The drift under any information structure -/

section drift
set_option linter.unusedSectionVars false
variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] (p : S → ℝ)

/-- The mean of `(√p - √(1-p))²`: twice the squared Hellinger distance of the two signal laws. -/
def hell : ℝ := ∫ s, (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν

variable (hm : Measurable p) (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hint : ∫ s, p s ∂ν = 1/2)
include hm hp hint

/-- a measurable function with values in `[-C, C]` is integrable -/
lemma bdd_int (f : S → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ s, |f s| ≤ C) : Integrable f ν := by
  apply Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun s => by rw [Real.norm_eq_abs]; exact hC s)

lemma r_facts (s : S) :
    0 ≤ Real.sqrt (p s) ∧ 0 ≤ Real.sqrt (1 - p s) ∧ Real.sqrt (p s) ^ 2 = p s ∧
    Real.sqrt (1 - p s) ^ 2 = 1 - p s ∧ Real.sqrt (p s) ≤ 1 ∧ Real.sqrt (1 - p s) ≤ 1 := by
  obtain ⟨h0, h1⟩ := hp s
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sq_sqrt h0, Real.sq_sqrt (by linarith), ?_, ?_⟩
  · exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  · exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩

lemma p_int : Integrable p ν :=
  bdd_int ν p hm hp hint p hm 1 (fun s => by rw [abs_le]; constructor <;> linarith [(hp s).1, (hp s).2])

lemma sq_int : Integrable (fun s => (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ν := by
  apply bdd_int ν p hm hp hint _ ((hm.sqrt.sub (measurable_const.sub hm).sqrt).pow_const 2) 1
  intro s
  obtain ⟨a, b, c, d, e, f⟩ := r_facts ν p hm hp hint s
  show |(Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2| ≤ 1
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.sqrt (p s) - Real.sqrt (1 - p s)), mul_nonneg a b]

lemma hell_pos (hinf : ν {s | p s ≠ 1/2} ≠ 0) : 0 < hell ν p := by
  unfold hell
  rw [integral_pos_iff_support_of_nonneg (fun s => sq_nonneg _) (sq_int ν p hm hp hint)]
  have hsupp : Function.support (fun s => (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2)
      = {s | p s ≠ 1/2} := by
    ext s
    obtain ⟨a, b, c, d, e, f⟩ := r_facts ν p hm hp hint s
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
      Set.mem_ofPred_eq, sub_eq_zero]
    constructor
    · intro h h1; apply h; rw [h1]; norm_num
    · intro h h1; apply h
      rw [h1] at c; linarith
  rw [hsupp]
  exact pos_iff_ne_zero.mpr hinf

lemma hell_le_one : hell ν p ≤ 1 := by
  unfold hell
  have : ∫ s, (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν ≤ ∫ _ : S, (1:ℝ) ∂ν := by
    apply integral_mono (sq_int ν p hm hp hint) (integrable_const (1:ℝ))
    intro s
    obtain ⟨a, b, c, d, e, f⟩ := r_facts ν p hm hp hint s
    show (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ≤ 1
    nlinarith [mul_nonneg a b]
  simpa using this

/-- the closed form of the agent's choice -/
def Acl (x : ℝ) (s : S) : ℝ :=
  x * Real.sqrt (p s) / (x * Real.sqrt (p s) + (1 - x) * Real.sqrt (1 - p s))

lemma A_meas (x : ℝ) : Measurable (Acl p x) :=
  (measurable_const.mul hm.sqrt).div
    ((measurable_const.mul hm.sqrt).add (measurable_const.mul (measurable_const.sub hm).sqrt))

lemma A_bounds (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (s : S) : 0 ≤ Acl p x s ∧ Acl p x s ≤ 1 := by
  obtain ⟨a, b, c, d, e, f⟩ := r_facts ν p hm hp hint s
  have hD := rq_pos x (p s) hx0 hx1 (hp s).1 (hp s).2
  unfold Acl
  constructor
  · exact div_nonneg (mul_nonneg hx0.le a) hD.le
  · rw [div_le_one hD]
    have : 0 ≤ (1 - x) * Real.sqrt (1 - p s) := mul_nonneg (by linarith) b
    linarith

lemma urn1_eq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    urn1 gPrior sigmaRule ν p x = ∫ s, 2 * p s * Acl p x s ∂ν := by
  unfold urn1 Acl
  congr 1; funext s; rw [act_eq x (p s) hx0 hx1 (hp s).1 (hp s).2]

lemma urn0_eq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    urn0 gPrior sigmaRule ν p x = ∫ s, 2 * (1 - p s) * Acl p x s ∂ν := by
  unfold urn0 Acl
  congr 1; funext s; rw [act_eq x (p s) hx0 hx1 (hp s).1 (hp s).2]

lemma pA_int (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : Integrable (fun s => 2 * p s * Acl p x s) ν := by
  apply bdd_int ν p hm hp hint _ ((measurable_const.mul hm).mul (A_meas ν p hm hp hint x)) 2
  intro s
  obtain ⟨h0, h1⟩ := A_bounds ν p hm hp hint x hx0 hx1 s
  obtain ⟨p0, p1⟩ := hp s
  show |2 * p s * Acl p x s| ≤ 2
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg p0 h0, mul_le_mul p1 h1 h0 zero_le_one]

lemma qA_int (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Integrable (fun s => 2 * (1 - p s) * Acl p x s) ν := by
  apply bdd_int ν p hm hp hint _
    ((measurable_const.mul (measurable_const.sub hm)).mul (A_meas ν p hm hp hint x)) 2
  intro s
  obtain ⟨h0, h1⟩ := A_bounds ν p hm hp hint x hx0 hx1 s
  obtain ⟨p0, p1⟩ := hp s
  show |2 * (1 - p s) * Acl p x s| ≤ 2
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr p1) h0, mul_le_mul (show 1 - p s ≤ 1 by linarith) h1 h0 zero_le_one]

/-- Drift in state 1: the chance of action 1 exceeds the share by at least `hell · x (1-x)`. -/
lemma drift1 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    x + hell ν p * x * (1 - x) ≤ urn1 gPrior sigmaRule ν p x := by
  have hi := p_int ν p hm hp hint
  have hsq := sq_int ν p hm hp hint
  rw [urn1_eq ν p hm hp hint x hx0 hx1]
  have i1 : Integrable (fun s => 2 * x * p s) ν := hi.const_mul _
  have i2 : Integrable (fun s => x * (1 - x) * (2 * p s - 1)) ν :=
    ((hi.const_mul 2).sub (integrable_const (1:ℝ))).const_mul _
  have i3 : Integrable (fun s => x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ν :=
    hsq.const_mul _
  have hle : ∫ s, (2 * x * p s + x * (1 - x) * (2 * p s - 1)
        + x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ∂ν
      ≤ ∫ s, 2 * p s * Acl p x s ∂ν := by
    apply integral_mono ((i1.add i2).add i3) (pA_int ν p hm hp hint x hx0 hx1)
    intro s
    obtain ⟨a, b, c, d, e, f⟩ := r_facts ν p hm hp hint s
    have := point1 x (Real.sqrt (p s)) (Real.sqrt (1 - p s)) hx0 hx1 a b
      (rq_pos x (p s) hx0 hx1 (hp s).1 (hp s).2)
    rw [c, d] at this
    show 2 * x * p s + x * (1 - x) * (2 * p s - 1)
        + x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ≤ 2 * p s * Acl p x s
    unfold Acl
    linarith
  have hval : ∫ s, (2 * x * p s + x * (1 - x) * (2 * p s - 1)
        + x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ∂ν
      = x + hell ν p * x * (1 - x) := by
    have e1 : ∫ s, (2 * x * p s + x * (1 - x) * (2 * p s - 1)
          + x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ∂ν
        = (∫ s, (2 * x * p s + x * (1 - x) * (2 * p s - 1)) ∂ν)
          + ∫ s, x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν :=
      integral_add (i1.add i2) i3
    have e2 : ∫ s, (2 * x * p s + x * (1 - x) * (2 * p s - 1)) ∂ν
        = (∫ s, 2 * x * p s ∂ν) + ∫ s, x * (1 - x) * (2 * p s - 1) ∂ν := integral_add i1 i2
    have e3 : ∫ s, 2 * x * p s ∂ν = 2 * x * ∫ s, p s ∂ν := integral_const_mul _ _
    have e4 : ∫ s, x * (1 - x) * (2 * p s - 1) ∂ν = x * (1 - x) * ∫ s, (2 * p s - 1) ∂ν :=
      integral_const_mul _ _
    have e5 : ∫ s, (2 * p s - 1) ∂ν = (∫ s, 2 * p s ∂ν) - ∫ _ : S, (1:ℝ) ∂ν :=
      integral_sub (hi.const_mul 2) (integrable_const (1:ℝ))
    have e5' : ∫ s, 2 * p s ∂ν = 2 * ∫ s, p s ∂ν := integral_const_mul _ _
    have e6 : ∫ _ : S, (1:ℝ) ∂ν = 1 := by simp
    have e7 : ∫ s, x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν
        = x * (1 - x) * ∫ s, (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν := integral_const_mul _ _
    rw [e1, e2, e3, e4, e5, e5', e6, e7, hint]
    unfold hell
    ring
  linarith

/-- Drift in state 0: the chance of action 1 is below the share by at least `hell · x (1-x)`. -/
lemma drift0 (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    urn0 gPrior sigmaRule ν p x ≤ x - hell ν p * x * (1 - x) := by
  have hi := p_int ν p hm hp hint
  have hsq := sq_int ν p hm hp hint
  rw [urn0_eq ν p hm hp hint x hx0 hx1]
  have i1 : Integrable (fun s => 2 * x * (1 - p s)) ν := ((integrable_const (1:ℝ)).sub hi).const_mul _
  have i2 : Integrable (fun s => x * (1 - x) * (2 * p s - 1)) ν :=
    ((hi.const_mul 2).sub (integrable_const (1:ℝ))).const_mul _
  have i3 : Integrable (fun s => x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ν :=
    hsq.const_mul _
  have hle : ∫ s, 2 * (1 - p s) * Acl p x s ∂ν
      ≤ ∫ s, (2 * x * (1 - p s) + x * (1 - x) * (2 * p s - 1)
        - x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ∂ν := by
    apply integral_mono (qA_int ν p hm hp hint x hx0 hx1) ((i1.add i2).sub i3)
    intro s
    obtain ⟨a, b, c, d, e, f⟩ := r_facts ν p hm hp hint s
    have := point0 x (Real.sqrt (p s)) (Real.sqrt (1 - p s)) hx0 hx1 a b
      (rq_pos x (p s) hx0 hx1 (hp s).1 (hp s).2)
    rw [c, d] at this
    show 2 * (1 - p s) * Acl p x s ≤ 2 * x * (1 - p s) + x * (1 - x) * (2 * p s - 1)
        - x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2
    unfold Acl
    linarith
  have hval : ∫ s, (2 * x * (1 - p s) + x * (1 - x) * (2 * p s - 1)
        - x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ∂ν
      = x - hell ν p * x * (1 - x) := by
    have e1 : ∫ s, (2 * x * (1 - p s) + x * (1 - x) * (2 * p s - 1)
          - x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2) ∂ν
        = (∫ s, (2 * x * (1 - p s) + x * (1 - x) * (2 * p s - 1)) ∂ν)
          - ∫ s, x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν :=
      integral_sub (i1.add i2) i3
    have e2 : ∫ s, (2 * x * (1 - p s) + x * (1 - x) * (2 * p s - 1)) ∂ν
        = (∫ s, 2 * x * (1 - p s) ∂ν) + ∫ s, x * (1 - x) * (2 * p s - 1) ∂ν := integral_add i1 i2
    have e3 : ∫ s, 2 * x * (1 - p s) ∂ν = 2 * x * ∫ s, (1 - p s) ∂ν := integral_const_mul _ _
    have e3' : ∫ s, (1 - p s) ∂ν = (∫ _ : S, (1:ℝ) ∂ν) - ∫ s, p s ∂ν :=
      integral_sub (integrable_const (1:ℝ)) hi
    have e4 : ∫ s, x * (1 - x) * (2 * p s - 1) ∂ν = x * (1 - x) * ∫ s, (2 * p s - 1) ∂ν :=
      integral_const_mul _ _
    have e5 : ∫ s, (2 * p s - 1) ∂ν = (∫ s, 2 * p s ∂ν) - ∫ _ : S, (1:ℝ) ∂ν :=
      integral_sub (hi.const_mul 2) (integrable_const (1:ℝ))
    have e5' : ∫ s, 2 * p s ∂ν = 2 * ∫ s, p s ∂ν := integral_const_mul _ _
    have e6 : ∫ _ : S, (1:ℝ) ∂ν = 1 := by simp
    have e7 : ∫ s, x * (1 - x) * (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν
        = x * (1 - x) * ∫ s, (Real.sqrt (p s) - Real.sqrt (1 - p s)) ^ 2 ∂ν := integral_const_mul _ _
    rw [e1, e2, e3, e3', e4, e5, e5', e6, e7, hint]
    unfold hell
    ring
  linarith

lemma urn1_le_one (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : urn1 gPrior sigmaRule ν p x ≤ 1 := by
  have hi := p_int ν p hm hp hint
  rw [urn1_eq ν p hm hp hint x hx0 hx1]
  have : ∫ s, 2 * p s * Acl p x s ∂ν ≤ ∫ s, 2 * p s ∂ν := by
    apply integral_mono (pA_int ν p hm hp hint x hx0 hx1) (hi.const_mul 2)
    intro s
    obtain ⟨h0, h1⟩ := A_bounds ν p hm hp hint x hx0 hx1 s
    show 2 * p s * Acl p x s ≤ 2 * p s
    nlinarith [(hp s).1]
  have e : ∫ s, 2 * p s ∂ν = 2 * ∫ s, p s ∂ν := integral_const_mul _ _
  rw [e, hint] at this
  linarith

lemma urn0_nonneg (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ urn0 gPrior sigmaRule ν p x := by
  rw [urn0_eq ν p hm hp hint x hx0 hx1]
  apply integral_nonneg
  intro s
  have := (A_bounds ν p hm hp hint x hx0 hx1 s).1
  have := (hp s).2
  show 0 ≤ 2 * (1 - p s) * Acl p x s
  positivity

/-- **Learning under every information structure.** Let the signals tell something
(`p ≠ 1/2` with positive probability) and let the record start with `k0 ≥ 1` actions 1 and
`m0 ≥ 1` actions 0. Then in state 1 the chance that the agent who acts after `t` others plays 1
tends to 1, and in state 0 the chance that this agent plays 0 tends to 1. -/
theorem learns_each_state (hinf : ν {s | p s ≠ 1/2} ≠ 0) (k0 m0 : ℕ) (hk0 : 1 ≤ k0) (hm0 : 1 ≤ m0) :
    Tendsto (fun t => Ev (urn1 gPrior sigmaRule ν p) t k0 m0
        (fun k m => urn1 gPrior sigmaRule ν p (share k m))) atTop (𝓝 1) ∧
    Tendsto (fun t => Ev (urn0 gPrior sigmaRule ν p) t k0 m0
        (fun k m => 1 - urn0 gPrior sigmaRule ν p (share k m))) atTop (𝓝 1) := by
  have hd := hell_pos ν p hm hp hint hinf
  have hd1 := hell_le_one ν p hm hp hint
  constructor
  · exact chain_learns _ (hell ν p) hd hd1 k0 m0 hk0 hm0 (urn1_le_one ν p hm hp hint)
      (drift1 ν p hm hp hint)
  · have key := chain_learns (fun x => 1 - urn0 gPrior sigmaRule ν p (1 - x)) (hell ν p) hd hd1
      m0 k0 hm0 hk0
      (fun x h0 h1 => by
        have := urn0_nonneg ν p hm hp hint (1 - x) (by linarith) (by linarith)
        linarith)
      (fun x h0 h1 => by
        have := drift0 ν p hm hp hint (1 - x) (by linarith) (by linarith)
        nlinarith)
    refine key.congr (fun t => ?_)
    rw [Ev_mirror (urn0 gPrior sigmaRule ν p) _ t k0 m0 hk0 hm0]
    apply Ev_congr _ _ _ _ t m0 k0 hm0 hk0
    intro k m hk hm'
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hm'' : (1:ℝ) ≤ m := by exact_mod_cast hm'
    show 1 - urn0 gPrior sigmaRule ν p (1 - share k m) = 1 - urn0 gPrior sigmaRule ν p (share m k)
    have : 1 - share k m = share m k := by
      unfold share
      have : (k:ℝ)+(m:ℝ) ≠ 0 := by linarith
      have : (m:ℝ)+(k:ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [this]

end drift
/-! ## The pair belongs to the class of the source -/

lemma g_den_pos (x : ℝ) : 0 < x ^ 2 + (1 - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - 1)]

lemma g_continuous : ContinuousOn gPrior (Set.Icc 0 1) := by
  have : Continuous gPrior := by
    show Continuous fun x : ℝ => x ^ 2 / (x ^ 2 + (1 - x) ^ 2)
    exact (continuous_id.pow 2).div
      ((continuous_id.pow 2).add ((continuous_const.sub continuous_id).pow 2))
      (fun x => (g_den_pos x).ne')
  exact this.continuousOn

lemma g_strictMono : StrictMonoOn gPrior (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold gPrior
  rw [div_lt_div_iff₀ (g_den_pos a) (g_den_pos b)]
  have hu : 0 ≤ a * (1 - b) := mul_nonneg ha.1 (by linarith [hb.2])
  have huv : a * (1 - b) < b * (1 - a) := by nlinarith
  have h2 : (a * (1 - b)) ^ 2 < (b * (1 - a)) ^ 2 := pow_lt_pow_left₀ huv hu (by norm_num)
  nlinarith [h2]

lemma g_mapsTo : Set.MapsTo gPrior (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x _
  unfold gPrior
  constructor
  · exact div_nonneg (sq_nonneg _) (g_den_pos x).le
  · rw [div_le_one (g_den_pos x)]; nlinarith [sq_nonneg (1 - x)]

lemma s_den_pos (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : 0 < Real.sqrt y + Real.sqrt (1 - y) := by
  have h1 := Real.sqrt_nonneg y
  have h2 := Real.sqrt_nonneg (1 - y)
  have e1 := Real.sq_sqrt hy.1
  have e2 := Real.sq_sqrt (show (0:ℝ) ≤ 1 - y by linarith [hy.2])
  by_contra h
  rw [not_lt] at h
  have a0 : Real.sqrt y = 0 := by linarith
  have b0 : Real.sqrt (1 - y) = 0 := by linarith
  rw [a0] at e1
  rw [b0] at e2
  nlinarith

lemma s_continuous : ContinuousOn sigmaRule (Set.Icc 0 1) := by
  have h1 : Continuous fun y : ℝ => Real.sqrt y := Real.continuous_sqrt
  have h2 : Continuous fun y : ℝ => Real.sqrt (1 - y) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  exact (h1.continuousOn).div ((h1.add h2).continuousOn) (fun y hy => (s_den_pos y hy).ne')

lemma s_strictMono : StrictMonoOn sigmaRule (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold sigmaRule
  rw [div_lt_div_iff₀ (s_den_pos a ha) (s_den_pos b hb)]
  have hp0 := Real.sqrt_nonneg a
  have hq'0 := Real.sqrt_nonneg (1 - b)
  have hpp : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.1 hab
  have hqq : Real.sqrt (1 - b) < Real.sqrt (1 - a) :=
    Real.sqrt_lt_sqrt (by linarith [hb.2]) (by linarith)
  have hq0 : 0 < Real.sqrt (1 - a) := lt_of_le_of_lt hq'0 hqq
  nlinarith [mul_le_mul_of_nonneg_left hqq.le hp0, mul_lt_mul_of_pos_right hpp hq0]

lemma s_mapsTo : Set.MapsTo sigmaRule (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro y hy
  unfold sigmaRule
  have h1 := Real.sqrt_nonneg y
  have h2 := Real.sqrt_nonneg (1 - y)
  have hd := s_den_pos y hy
  constructor
  · exact div_nonneg h1 hd.le
  · rw [div_le_one hd]; linarith

/-! ## Not observationally equivalent to DeGroot with probability matching -/

/-- Two signals, each with probability 1/2 under the even prior. -/
def nuEx : Measure Bool := (1/2 : NNReal) • Measure.dirac true + (1/2 : NNReal) • Measure.dirac false

/-- Private beliefs 4/5 and 1/5. -/
def pEx (b : Bool) : ℝ := if b then 4/5 else 1/5

lemma int_ex (f : Bool → ℝ) : ∫ b, f b ∂nuEx = 1/2 * f true + 1/2 * f false := by
  unfold nuEx
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

instance : IsProbabilityMeasure nuEx := by
  constructor
  unfold nuEx
  simp only [add_apply, smul_apply, measure_univ]
  rw [ENNReal.smul_def]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, add_halves (1 : NNReal), ENNReal.coe_one]

/-- At share 1/2 in state 1 the pair plays action 1 with chance 3/5; DeGroot with probability
matching plays it with chance 17/25. -/
theorem not_equivalent :
    urn1 gPrior sigmaRule nuEx pEx (1/2) ≠ urn1 id id nuEx pEx (1/2) := by
  have ht : 0 < Real.sqrt (1/5) := Real.sqrt_pos.mpr (by norm_num)
  have s45 : Real.sqrt (4/5) = 2 * Real.sqrt (1/5) := by
    rw [show (4/5:ℝ) = 2 ^ 2 * (1/5) by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have e1 : urn1 gPrior sigmaRule nuEx pEx (1/2) = 3/5 := by
    unfold urn1
    rw [int_ex]
    simp only [pEx, ite_true, Bool.false_eq_true, ite_false]
    rw [act_eq (1/2) (4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      act_eq (1/2) (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (1:ℝ) - 4/5 = 1/5 by norm_num, show (1:ℝ) - 1/5 = 4/5 by norm_num, s45]
    have hne : Real.sqrt (1/5) ≠ 0 := ht.ne'
    field_simp
    ring
  have e2 : urn1 id id nuEx pEx (1/2) = 17/25 := by
    unfold urn1
    rw [int_ex]
    simp only [pEx, ite_true, Bool.false_eq_true, ite_false, actProb, bayes, id]
    norm_num
  rw [e1, e2]
  norm_num

/-! ## The result -/

/-- **The conjecture of Arieli, Babichenko and Mueller-Frank fails.**
(arXiv 2101.02897v1, Section 6; in the version of February 2024, Section 4, p. 15.)

1. The pair (`gPrior`, `sigmaRule`) is in the class: both are continuous and strictly increasing
   maps of the unit interval into itself.
2. It learns under every information structure whose two signal laws differ: from any record
   with at least one action of each kind, in state 1 the chance that the agent after `t` others
   plays 1 tends to 1, in state 0 the chance that this agent plays 0 tends to 1, and so for
   every prior probability `μ` of state 1 the chance that the action equals the state tends to 1.
3. It is not observationally equivalent to (`id`, `id`), DeGroot prior formation with
   probability matching: for one information structure, at share 1/2 in state 1, the chance
   of action 1 differs. -/
theorem conjecture_fails :
    (ContinuousOn gPrior (Set.Icc 0 1) ∧ StrictMonoOn gPrior (Set.Icc 0 1)
      ∧ Set.MapsTo gPrior (Set.Icc 0 1) (Set.Icc 0 1)) ∧
    (ContinuousOn sigmaRule (Set.Icc 0 1) ∧ StrictMonoOn sigmaRule (Set.Icc 0 1)
      ∧ Set.MapsTo sigmaRule (Set.Icc 0 1) (Set.Icc 0 1)) ∧
    (∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] (p : S → ℝ),
      Measurable p → (∀ s, 0 ≤ p s ∧ p s ≤ 1) → ∫ s, p s ∂ν = 1/2 → ν {s | p s ≠ 1/2} ≠ 0 →
      ∀ k0 m0 : ℕ, 1 ≤ k0 → 1 ≤ m0 →
        Tendsto (fun t => Ev (urn1 gPrior sigmaRule ν p) t k0 m0
            (fun k m => urn1 gPrior sigmaRule ν p (share k m))) atTop (𝓝 1) ∧
        Tendsto (fun t => Ev (urn0 gPrior sigmaRule ν p) t k0 m0
            (fun k m => 1 - urn0 gPrior sigmaRule ν p (share k m))) atTop (𝓝 1) ∧
        ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
          Tendsto (fun t => μ * Ev (urn1 gPrior sigmaRule ν p) t k0 m0
                (fun k m => urn1 gPrior sigmaRule ν p (share k m))
              + (1 - μ) * Ev (urn0 gPrior sigmaRule ν p) t k0 m0
                (fun k m => 1 - urn0 gPrior sigmaRule ν p (share k m))) atTop (𝓝 1)) ∧
    (∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S) (_ : IsProbabilityMeasure ν) (p : S → ℝ),
      Measurable p ∧ (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∫ s, p s ∂ν = 1/2 ∧ ν {s | p s ≠ 1/2} ≠ 0 ∧
        ∃ x : ℝ, 0 < x ∧ x < 1 ∧ urn1 gPrior sigmaRule ν p x ≠ urn1 id id ν p x) := by
  refine ⟨⟨g_continuous, g_strictMono, g_mapsTo⟩, ⟨s_continuous, s_strictMono, s_mapsTo⟩, ?_, ?_⟩
  · intro S _ ν _ p hm hp hint hinf k0 m0 hk0 hm0
    obtain ⟨h1, h0⟩ := learns_each_state ν p hm hp hint hinf k0 m0 hk0 hm0
    refine ⟨h1, h0, ?_⟩
    intro μ _ _
    have := (h1.const_mul μ).add (h0.const_mul (1 - μ))
    simpa using this
  · refine ⟨Bool, inferInstance, nuEx, inferInstance, pEx, Measurable.of_discrete, ?_, ?_, ?_,
      1/2, by norm_num, by norm_num, not_equivalent⟩
    · intro b; cases b <;> simp [pEx] <;> norm_num
    · rw [int_ex]; simp [pEx]; norm_num
    · have : {s | pEx s ≠ 1/2} = Set.univ := by
        ext b
        cases b
        · simp [pEx]
        · simp [pEx]; norm_num
      rw [this, measure_univ]; exact one_ne_zero

end

#print axioms conjecture_fails
