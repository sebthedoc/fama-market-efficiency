import Mathlib

/-!
# Whole Negative Answer to Deaton & Laroque (1996, *JPE* p. 903)

Formalizes a counterexample in exact rational numbers.

Source: Angus Deaton and Guy Laroque, *"Competitive Storage and Commodity Price Dynamics"*,
*Journal of Political Economy* 104(5), October 1996, pp. 896–923:
- Eq. (3) (p. 900): linear inverse demand $P(q) = 260 - q$ (so $P^{-1}(p) = 260 - p$).
- Eq. (4) (p. 900): linear AR(1) harvest $z_{t+1} - \mu = \rho(z_t - \mu) + \sigma e_{t+1}$
  with $\mu = 110$, $\rho = -9/10 \in (-1, 0)$, $\sigma = 10$, and i.i.d. symmetric
  innovations $e_{t+1} \in \{-1, +1\}$ with probability $1/2$ each.
  The invariant support is $[z_{\min}, z_{\max}] = [10, 210]$.
- Depreciation $\delta = 1/2$, interest rate $r = 1/20$ ($r + \delta = 11/20 > 0$),
  discount factor $\beta = \frac{1 - \delta}{1 + r} = \frac{10}{21}$, survival $s = 1 - \delta = \frac{1}{2}$.
- Eq. (8) (p. 902): equilibrium price function $f(x, z)$ on
  $\Omega := \{(x, z) \mid 10 \le z \le 210,\; z \le x\}$ solves
  $$f(x, z) = \max\!\left\{\beta\,\frac{f(z_- + s I,\, z_-) + f(z_+ + s I,\, z_+)}{2},\; P(x)\right\},$$
  where $I = x - P^{-1}(f(x, z)) = f(x, z) - P(x)$ and $z_\pm = 110 - \frac{9}{10}(z - 110) \pm 10$.

## Main Results
1. `inv_support`: `z ∈ [10, 210] → z_- ∈ [10, 210] ∧ z_+ ∈ [10, 210]`.
2. `apriori_bound`: Any solution `f` of eq. (8) bounded above on `Ω` satisfies
   `f x z ≤ 250 = P(10)` everywhere on `Ω`.
3. `antitone_fixed_point_unique`: A nonincreasing function `h : ℝ → ℝ` has at most one fixed point.
4. `deaton_laroque_counterexample`: For **every** `f : ℝ → ℝ → ℝ` solving eq. (8) on `Ω`
   that is bounded above and nonincreasing in availability `x`:
   - `f 220 10 = 27100 / 571` ($\approx 47.4606$),
   - `f 220 20 = 26740 / 571` ($\approx 46.8301$),
   - **`f 220 20 < f 220 10`** (difference $-360/571 < 0$), with `10 < 20`,
     `(220, 10) ∈ Ω`, `(220, 20) ∈ Ω`.
   All storage/stockout branches of eq. (8) are verified strictly by exact rational arithmetic
   (storage active at both roots and all 4 children; stockout active at all 8 grandchildren;
   all prices and quantities strictly positive with zero truncation).
-/

namespace DeatonLaroque1996

/-! ## Parameters (Exact Rationals) -/

def a : ℝ := 260
noncomputable def rho : ℝ := -9 / 10
def mu : ℝ := 110
def sig : ℝ := 10
noncomputable def delta : ℝ := 1 / 2
noncomputable def rRate : ℝ := 1 / 20
noncomputable def β : ℝ := (1 - delta) / (1 + rRate)
noncomputable def s : ℝ := 1 - delta

lemma β_eq : β = 10 / 21 := by unfold β delta rRate; norm_num
lemma s_eq : s = 1 / 2 := by unfold s delta; norm_num
lemma params_valid :
    -1 < rho ∧ rho < 0 ∧ 0 < rRate + delta ∧ 0 < β ∧ β < 1 ∧ 0 < s := by
  rw [β_eq, s_eq]; unfold rho rRate delta; norm_num

def P (x : ℝ) : ℝ := a - x
def zLo : ℝ := 10
def zHi : ℝ := 210

noncomputable def zMinus (z : ℝ) : ℝ := mu + rho * (z - mu) - sig
noncomputable def zPlus (z : ℝ) : ℝ := mu + rho * (z - mu) + sig

lemma zMinus_eq (z : ℝ) : zMinus z = 199 - 9 / 10 * z := by unfold zMinus mu rho sig; ring
lemma zPlus_eq (z : ℝ) : zPlus z = 219 - 9 / 10 * z := by unfold zPlus mu rho sig; ring

/-- Invariant support: `z ∈ [10, 210]` maps into `[10, 210]`. -/
theorem inv_support {z : ℝ} (hz0 : zLo ≤ z) (hz1 : z ≤ zHi) :
    (zLo ≤ zMinus z ∧ zMinus z ≤ zHi) ∧ (zLo ≤ zPlus z ∧ zPlus z ≤ zHi) := by
  rw [zMinus_eq, zPlus_eq]; unfold zLo zHi at *
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- State space `Ω = {(x, z) | 10 ≤ z ≤ 210 ∧ z ≤ x}`. -/
def InOmega (x z : ℝ) : Prop := zLo ≤ z ∧ z ≤ zHi ∧ z ≤ x

/-- Equilibrium condition (eq. (8) of Deaton & Laroque 1996, p. 902). -/
def SatisfiesEq8 (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x z, InOmega x z →
    f x z = max
      (β * ((f (zMinus z + s * (f x z - P x)) (zMinus z) +
             f (zPlus z + s * (f x z - P x)) (zPlus z)) / 2))
      (P x)

/-- Any function solving eq. (8) satisfies `P x ≤ f x z` on `Ω`. -/
lemma P_le_f {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f) {x z : ℝ} (hΩ : InOmega x z) :
    P x ≤ f x z := by
  rw [hf x z hΩ]; exact le_max_right _ _

/-- Next states stay in `Ω` whenever `P x ≤ f x z` and `(x, z) ∈ Ω`. -/
lemma nxt_inOmega {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f) {x z : ℝ} (hΩ : InOmega x z) :
    InOmega (zMinus z + s * (f x z - P x)) (zMinus z) ∧
    InOmega (zPlus z + s * (f x z - P x)) (zPlus z) := by
  have hI : 0 ≤ f x z - P x := sub_nonneg.mpr (P_le_f hf hΩ)
  have hs : 0 ≤ s := by rw [s_eq]; norm_num
  have ⟨hm, hp⟩ := inv_support hΩ.1 hΩ.2.1
  exact ⟨⟨hm.1, hm.2, by nlinarith⟩, ⟨hp.1, hp.2, by nlinarith⟩⟩

/-- **A priori bound:** Any solution of eq. (8) bounded above on `Ω` satisfies `f x z ≤ 250 = P(10)`. -/
theorem apriori_bound {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f)
    {M : ℝ} (hM : ∀ x z, InOmega x z → f x z ≤ M) :
    ∀ x z, InOmega x z → f x z ≤ 250 := by
  have hstep : ∀ B : ℝ, (∀ x z, InOmega x z → f x z ≤ B) →
      ∀ x z, InOmega x z → f x z ≤ max 250 (β * B) := by
    intro B hB x z hΩ
    have ⟨hn1, hn2⟩ := nxt_inOmega hf hΩ
    have hP : P x ≤ 250 := by
      unfold P a; unfold InOmega zLo at hΩ; linarith [hΩ.1, hΩ.2.2]
    have hE : β * ((f (zMinus z + s * (f x z - P x)) (zMinus z) +
                    f (zPlus z + s * (f x z - P x)) (zPlus z)) / 2) ≤ β * B := by
      have h1 := hB _ _ hn1
      have h2 := hB _ _ hn2
      rw [β_eq] at *; linarith
    rw [hf x z hΩ]
    exact max_le (le_trans hE (le_max_right _ _)) (le_trans hP (le_max_left _ _))
  have hiter : ∀ k : ℕ, ∀ x z, InOmega x z → f x z ≤ max 250 (β ^ k * max M 0) := by
    intro k
    induction k with
    | zero =>
      intro x z hΩ
      simp only [pow_zero, one_mul]
      exact le_trans (hM x z hΩ) (le_trans (le_max_left M 0) (le_max_right _ _))
    | succ k ih =>
      intro x z hΩ
      have h := hstep _ ih x z hΩ
      have hmax : max 250 (β * max 250 (β ^ k * max M 0)) ≤ max 250 (β ^ (k + 1) * max M 0) := by
        apply max_le (le_max_left _ _)
        rw [β_eq]
        have hβ_pos : (0 : ℝ) ≤ 10 / 21 := by norm_num
        have h1 : (10 / 21 : ℝ) * 250 ≤ 250 := by norm_num
        calc (10 / 21 : ℝ) * max 250 ((10 / 21) ^ k * max M 0)
            = max ((10 / 21) * 250) ((10 / 21) ^ (k + 1) * max M 0) := by
              rw [mul_max_of_nonneg _ _ hβ_pos]; ring_nf
          _ ≤ max 250 ((10 / 21) ^ (k + 1) * max M 0) := max_le_max_right _ h1
      exact le_trans h hmax
  intro x z hΩ
  have hlim : Filter.Tendsto (fun k : ℕ => max 250 (β ^ k * max M 0)) Filter.atTop (nhds (max 250 0)) := by
    apply Filter.Tendsto.max tendsto_const_nhds
    have hpow : Filter.Tendsto (fun k : ℕ => β ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [β_eq]; norm_num) (by rw [β_eq]; norm_num)
    simpa using hpow.mul_const (max M 0)
  have hle : f x z ≤ max 250 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall (fun k => hiter k x z hΩ))
  simpa using hle

/-- **One-line uniqueness:** any antitone function has at most one fixed point. -/
lemma antitone_fixed_point_unique {h : ℝ → ℝ} (hh : Antitone h) {p q : ℝ}
    (hp : p = h p) (hq : q = h q) : p = q := by
  apply le_antisymm
  · by_contra hc; push Not at hc; linarith [hh hc.le]
  · by_contra hc; push Not at hc; linarith [hh hc.le]

/-- At any `(x, z) ∈ Ω` with `P x ≥ 2500 / 21`, stockout binds: `f x z = P x`. -/
lemma stockout_of_high_P {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f)
    (h250 : ∀ x z, InOmega x z → f x z ≤ 250)
    {x z : ℝ} (hΩ : InOmega x z) (hP : 2500 / 21 ≤ P x) : f x z = P x := by
  have ⟨hn1, hn2⟩ := nxt_inOmega hf hΩ
  have hE : β * ((f (zMinus z + s * (f x z - P x)) (zMinus z) +
                  f (zPlus z + s * (f x z - P x)) (zPlus z)) / 2) ≤ P x := by
    have h1 := h250 _ _ hn1
    have h2 := h250 _ _ hn2
    rw [β_eq]; linarith
  rw [hf x z hΩ, max_eq_right hE]

/-- At any `(x, z) ∈ Ω` where both next harvests satisfy `P(z_±) ≤ 2500 / 21` (i.e. `z_± ≥ 2960/21`),
    we have `f x z ≤ 2500 / 21`. -/
lemma high_z_bound {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f)
    (h250 : ∀ x z, InOmega x z → f x z ≤ 250)
    {x z : ℝ} (hΩ : InOmega x z) (hz : 2960 / 21 ≤ z) : f x z ≤ 2500 / 21 := by
  have ⟨hn1, hn2⟩ := nxt_inOmega hf hΩ
  have h1 := h250 _ _ hn1
  have h2 := h250 _ _ hn2
  have hP : P x ≤ 2500 / 21 := by unfold P a; linarith [hΩ.2.2]
  have hE : β * ((f (zMinus z + s * (f x z - P x)) (zMinus z) +
                  f (zPlus z + s * (f x z - P x)) (zPlus z)) / 2) ≤ 2500 / 21 := by
    rw [β_eq]; linarith
  rw [hf x z hΩ]; exact max_le hE hP

/-- At any grandchild `(xv, v) ∈ Ω` with `v ≤ 60` and `P(xv) ≥ 25000 / 441` (≈ 56.69),
    stockout binds: `f xv v = P xv`. -/
lemma grandchild_stockout {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f)
    (h250 : ∀ x z, InOmega x z → f x z ≤ 250)
    {xv v : ℝ} (hΩ : InOmega xv v) (hv : v ≤ 60) (hP : 25000 / 441 ≤ P xv) :
    f xv v = P xv := by
  have ⟨hn1, hn2⟩ := nxt_inOmega hf hΩ
  have hm_ge : 2960 / 21 ≤ zMinus v := by rw [zMinus_eq]; linarith
  have hp_ge : 2960 / 21 ≤ zPlus v := by rw [zPlus_eq]; linarith
  have h1 := high_z_bound hf h250 hn1 hm_ge
  have h2 := high_z_bound hf h250 hn2 hp_ge
  have hE : β * ((f (zMinus v + s * (f xv v - P xv)) (zMinus v) +
                  f (zPlus v + s * (f xv v - P xv)) (zPlus v)) / 2) ≤ P xv := by
    rw [β_eq]; linarith
  rw [hf xv v hΩ, max_eq_right hE]

/-- Exact uniqueness helper for a **child** node whose two grandchildren are stock-outs
    for all candidate prices `p ∈ [P x, 250]`. -/
lemma child_eq {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f)
    (h250 : ∀ x z, InOmega x z → f x z ≤ 250)
    (hanti : ∀ z x1 x2, InOmega x1 z → InOmega x2 z → x1 ≤ x2 → f x2 z ≤ f x1 z)
    {x z p0 : ℝ} (hΩ : InOmega x z)
    (hzm_hi : zMinus z ≤ 60) (hzp_hi : zPlus z ≤ 60)
    (hp0_gt : P x < p0) (_hp0_le : p0 ≤ 250)
    (hp0_eq : p0 = β * ((P (zMinus z + s * (p0 - P x)) + P (zPlus z + s * (p0 - P x))) / 2))
    (hPm_ok : 25000 / 441 ≤ P (zMinus z + s * (p0 - P x)))
    (hPp_ok : 25000 / 441 ≤ P (zPlus z + s * (p0 - P x))) :
    f x z = p0 := by
  let g : ℝ → ℝ := fun p =>
    max (β * ((f (zMinus z + s * (p - P x)) (zMinus z) +
               f (zPlus z + s * (p - P x)) (zPlus z)) / 2)) (P x)
  have hp0_ge : P x ≤ p0 := hp0_gt.le
  have hI0 : 0 ≤ p0 - P x := sub_nonneg.mpr hp0_ge
  have ⟨hm_sup, hp_sup⟩ := inv_support hΩ.1 hΩ.2.1
  have hΩm0 : InOmega (zMinus z + s * (p0 - P x)) (zMinus z) :=
    ⟨hm_sup.1, hm_sup.2, by rw [s_eq]; nlinarith⟩
  have hΩp0 : InOmega (zPlus z + s * (p0 - P x)) (zPlus z) :=
    ⟨hp_sup.1, hp_sup.2, by rw [s_eq]; nlinarith⟩
  have hfm0 : f (zMinus z + s * (p0 - P x)) (zMinus z) = P (zMinus z + s * (p0 - P x)) :=
    grandchild_stockout hf h250 hΩm0 hzm_hi hPm_ok
  have hfp0 : f (zPlus z + s * (p0 - P x)) (zPlus z) = P (zPlus z + s * (p0 - P x)) :=
    grandchild_stockout hf h250 hΩp0 hzp_hi hPp_ok
  have hp0_fix : p0 = g p0 := by
    dsimp [g]; rw [hfm0, hfp0, ← hp0_eq, max_eq_left hp0_gt.le]
  have hf_fix : f x z = g (f x z) := hf x z hΩ
  have hf_ge : P x ≤ f x z := P_le_f hf hΩ
  -- Compare f x z and p0 directly using antitonicity of f in x!
  apply le_antisymm
  · by_contra hc; push Not at hc
    have hΩm : InOmega (zMinus z + s * (f x z - P x)) (zMinus z) :=
      ⟨hm_sup.1, hm_sup.2, by rw [s_eq]; nlinarith⟩
    have hΩp : InOmega (zPlus z + s * (f x z - P x)) (zPlus z) :=
      ⟨hp_sup.1, hp_sup.2, by rw [s_eq]; nlinarith⟩
    have h1 := hanti _ _ _ hΩm0 hΩm (by rw [s_eq]; linarith)
    have h2 := hanti _ _ _ hΩp0 hΩp (by rw [s_eq]; linarith)
    have hgle : g (f x z) ≤ g p0 := max_le_max_right _ (by rw [β_eq]; linarith)
    linarith
  · by_contra hc; push Not at hc
    have hΩm : InOmega (zMinus z + s * (f x z - P x)) (zMinus z) :=
      ⟨hm_sup.1, hm_sup.2, by rw [s_eq]; nlinarith⟩
    have hΩp : InOmega (zPlus z + s * (f x z - P x)) (zPlus z) :=
      ⟨hp_sup.1, hp_sup.2, by rw [s_eq]; nlinarith⟩
    have h1 := hanti _ _ _ hΩm hΩm0 (by rw [s_eq]; linarith)
    have h2 := hanti _ _ _ hΩp hΩp0 (by rw [s_eq]; linarith)
    have hgle : g p0 ≤ g (f x z) := max_le_max_right _ (by rw [β_eq]; linarith)
    linarith

/-- Exact uniqueness helper for a **root** node whose two children satisfy `child_eq`. -/
lemma root_eq {f : ℝ → ℝ → ℝ} (hf : SatisfiesEq8 f)
    (_h250 : ∀ x z, InOmega x z → f x z ≤ 250)
    (hanti : ∀ z x1 x2, InOmega x1 z → InOmega x2 z → x1 ≤ x2 → f x2 z ≤ f x1 z)
    {x z p0 cm cp : ℝ} (hΩ : InOmega x z)
    (hp0_gt : P x < p0)
    (hcm_eq : f (zMinus z + s * (p0 - P x)) (zMinus z) = cm)
    (hcp_eq : f (zPlus z + s * (p0 - P x)) (zPlus z) = cp)
    (hp0_eq : p0 = β * ((cm + cp) / 2)) :
    f x z = p0 := by
  let g : ℝ → ℝ := fun p =>
    max (β * ((f (zMinus z + s * (p - P x)) (zMinus z) +
               f (zPlus z + s * (p - P x)) (zPlus z)) / 2)) (P x)
  have hp0_ge : P x ≤ p0 := hp0_gt.le
  have ⟨hm_sup, hp_sup⟩ := inv_support hΩ.1 hΩ.2.1
  have hΩm0 : InOmega (zMinus z + s * (p0 - P x)) (zMinus z) :=
    ⟨hm_sup.1, hm_sup.2, by rw [s_eq]; nlinarith⟩
  have hΩp0 : InOmega (zPlus z + s * (p0 - P x)) (zPlus z) :=
    ⟨hp_sup.1, hp_sup.2, by rw [s_eq]; nlinarith⟩
  have hp0_fix : p0 = g p0 := by
    dsimp [g]; rw [hcm_eq, hcp_eq, ← hp0_eq, max_eq_left hp0_gt.le]
  have hf_fix : f x z = g (f x z) := hf x z hΩ
  have hf_ge : P x ≤ f x z := P_le_f hf hΩ
  apply le_antisymm
  · by_contra hc; push Not at hc
    have hΩm : InOmega (zMinus z + s * (f x z - P x)) (zMinus z) :=
      ⟨hm_sup.1, hm_sup.2, by rw [s_eq]; nlinarith⟩
    have hΩp : InOmega (zPlus z + s * (f x z - P x)) (zPlus z) :=
      ⟨hp_sup.1, hp_sup.2, by rw [s_eq]; nlinarith⟩
    have h1 := hanti _ _ _ hΩm0 hΩm (by rw [s_eq]; linarith)
    have h2 := hanti _ _ _ hΩp0 hΩp (by rw [s_eq]; linarith)
    have hgle : g (f x z) ≤ g p0 := max_le_max_right _ (by rw [β_eq]; linarith)
    linarith
  · by_contra hc; push Not at hc
    have hΩm : InOmega (zMinus z + s * (f x z - P x)) (zMinus z) :=
      ⟨hm_sup.1, hm_sup.2, by rw [s_eq]; nlinarith⟩
    have hΩp : InOmega (zPlus z + s * (f x z - P x)) (zPlus z) :=
      ⟨hp_sup.1, hp_sup.2, by rw [s_eq]; nlinarith⟩
    have h1 := hanti _ _ _ hΩm hΩm0 (by rw [s_eq]; linarith)
    have h2 := hanti _ _ _ hΩp hΩp0 (by rw [s_eq]; linarith)
    have hgle : g p0 ≤ g (f x z) := max_le_max_right _ (by rw [β_eq]; linarith)
    linarith

/-! ## Main Theorem: Whole Negative Answer to Deaton & Laroque (1996, p. 903) -/

/-- **Main Counterexample Theorem (`deaton_laroque_counterexample`):**
    Under Deaton & Laroque's linear AR(1) model with `ρ = -9/10 < 0`, `μ = 110`, `σ = 10`,
    `e = ±1`, `P(q) = 260 - q`, `δ = 1/2`, `r = 1/20`,
    **every** equilibrium price function `f` solving eq. (8) that is bounded above and
    nonincreasing in availability `x` on `Ω` satisfies:
    - `f 220 10 = 27100 / 571` (`≈ 47.4606`),
    - `f 220 20 = 26740 / 571` (`≈ 46.8301`),
    - **`f 220 20 < f 220 10`** (strictly decreasing in harvest `z` at `x = 220`!). -/
theorem deaton_laroque_counterexample {f : ℝ → ℝ → ℝ}
    (hf : SatisfiesEq8 f)
    {M : ℝ} (hM : ∀ x z, InOmega x z → f x z ≤ M)
    (hanti : ∀ z x1 x2, InOmega x1 z → InOmega x2 z → x1 ≤ x2 → f x2 z ≤ f x1 z) :
    InOmega 220 10 ∧ InOmega 220 20 ∧ (10 : ℝ) < 20 ∧
    f 220 10 = 27100 / 571 ∧
    f 220 20 = 26740 / 571 ∧
    f 220 20 < f 220 10 ∧
    f 220 20 - f 220 10 = -360 / 571 := by
  have h250 := apriori_bound hf hM
  have hΩ1 : InOmega 220 10 := by unfold InOmega zLo zHi; norm_num
  have hΩ2 : InOmega 220 20 := by unfold InOmega zLo zHi; norm_num
  -- Root (220, 10): children (110620/571, 190) and (122040/571, 210)
  have hf1 : f 220 10 = 27100 / 571 := by
    have hc1m : f (zMinus 10 + s * (27100 / 571 - P 220)) (zMinus 10) = 728410 / 7423 := by
      apply child_eq hf h250 hanti
      · unfold InOmega zLo zHi; rw [zMinus_eq, s_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zMinus_eq]; norm_num
      · rw [zPlus_eq, zMinus_eq]; norm_num
      · rw [zMinus_eq, s_eq]; unfold P a; norm_num
      · norm_num
      · rw [β_eq, s_eq, zMinus_eq, zPlus_eq, zMinus_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zMinus_eq, s_eq]; unfold P a; norm_num
      · rw [zPlus_eq, zMinus_eq, s_eq]; unfold P a; norm_num
    have hc1p : f (zPlus 10 + s * (27100 / 571 - P 220)) (zPlus 10) = 751250 / 7423 := by
      apply child_eq hf h250 hanti
      · unfold InOmega zLo zHi; rw [zPlus_eq, s_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zPlus_eq]; norm_num
      · rw [zPlus_eq, zPlus_eq]; norm_num
      · rw [zPlus_eq, s_eq]; unfold P a; norm_num
      · norm_num
      · rw [β_eq, s_eq, zMinus_eq, zPlus_eq, zPlus_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zPlus_eq, s_eq]; unfold P a; norm_num
      · rw [zPlus_eq, zPlus_eq, s_eq]; unfold P a; norm_num
    exact root_eq hf h250 hanti hΩ1 (by unfold P a; norm_num) hc1m hc1p (by rw [β_eq]; norm_num)
  -- Root (220, 20): children (105301/571, 181) and (116721/571, 201)
  have hf2 : f 220 20 = 26740 / 571 := by
    have hc2m : f (zMinus 20 + s * (26740 / 571 - P 220)) (zMinus 20) = 718582 / 7423 := by
      apply child_eq hf h250 hanti
      · unfold InOmega zLo zHi; rw [zMinus_eq, s_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zMinus_eq]; norm_num
      · rw [zPlus_eq, zMinus_eq]; norm_num
      · rw [zMinus_eq, s_eq]; unfold P a; norm_num
      · norm_num
      · rw [β_eq, s_eq, zMinus_eq, zPlus_eq, zMinus_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zMinus_eq, s_eq]; unfold P a; norm_num
      · rw [zPlus_eq, zMinus_eq, s_eq]; unfold P a; norm_num
    have hc2p : f (zPlus 20 + s * (26740 / 571 - P 220)) (zPlus 20) = 741422 / 7423 := by
      apply child_eq hf h250 hanti
      · unfold InOmega zLo zHi; rw [zPlus_eq, s_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zPlus_eq]; norm_num
      · rw [zPlus_eq, zPlus_eq]; norm_num
      · rw [zPlus_eq, s_eq]; unfold P a; norm_num
      · norm_num
      · rw [β_eq, s_eq, zMinus_eq, zPlus_eq, zPlus_eq]; unfold P a; norm_num
      · rw [zMinus_eq, zPlus_eq, s_eq]; unfold P a; norm_num
      · rw [zPlus_eq, zPlus_eq, s_eq]; unfold P a; norm_num
    exact root_eq hf h250 hanti hΩ2 (by unfold P a; norm_num) hc2m hc2p (by rw [β_eq]; norm_num)
  exact ⟨hΩ1, hΩ2, by norm_num, hf1, hf2, by rw [hf1, hf2]; norm_num, by rw [hf1, hf2]; norm_num⟩

#print axioms inv_support
#print axioms apriori_bound
#print axioms antitone_fixed_point_unique
#print axioms deaton_laroque_counterexample

end DeatonLaroque1996
