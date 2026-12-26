import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

/-!
Kyle (1989), Review of Economic Studies 56, p. 329: "We conjecture that the theorem could be
generalized to remove this constraint [symmetry] by constructing a proof which allows traders to
conjecture linear strategy functions which differ from trader to trader, then prove that they are
all the same in equilibrium".

N informed traders, M uninformed traders.  Value v ~ N(0, 1/τv), signals i_n = v + e_n with
e_n ~ N(0, 1/τe), noise demand z ~ N(0, σz), all independent.  Risk aversion ρI (informed), ρU.
Informed n submits X_n(p, i_n) = μ n + β n * i_n - γ n * p, uninformed m submits
Y_m(p) = ν m - δ m * p.  All may differ from trader to trader.
-/

open Finset

namespace Kyle

variable {N M : ℕ}

/-- Aggregate slope of all demand schedules. -/
def Γ (γ : Fin N → ℝ) (δ : Fin M → ℝ) : ℝ := (∑ k, γ k) + ∑ k, δ k

/-- What informed trader `n` reads from the residual supply curve is `s = Binf·v + noise`. -/
def Binf (β : Fin N → ℝ) (n : Fin N) : ℝ := ∑ k ∈ univ.erase n, β k
/-- Variance of the noise in that signal. -/
noncomputable def Winf (τe σz : ℝ) (β : Fin N → ℝ) (n : Fin N) : ℝ :=
  (∑ k ∈ univ.erase n, β k ^ 2) / τe + σz
/-- Precision of v given own signal and residual supply. -/
noncomputable def Tinf (τv τe σz : ℝ) (β : Fin N → ℝ) (n : Fin N) : ℝ :=
  τv + τe + Binf β n ^ 2 / Winf τe σz β n
/-- The same three objects for an uninformed trader. -/
def Bun (β : Fin N → ℝ) : ℝ := ∑ k, β k
noncomputable def Wun (τe σz : ℝ) (β : Fin N → ℝ) : ℝ := (∑ k, β k ^ 2) / τe + σz
noncomputable def Tun (τv τe σz : ℝ) (β : Fin N → ℝ) : ℝ := τv + Bun β ^ 2 / Wun τe σz β

/-- The conditional mean and variance used below are the Gaussian projection: with
`i = v + e`, `s = B v + η`, `Var η = W`, the error `v - a i - b s` is uncorrelated with `i` and `s`
and has variance `1/T`. -/
theorem projection (τv τe W B : ℝ) (hv : 0 < τv) (he : 0 < τe) (hW : 0 < W) :
    let T := τv + τe + B ^ 2 / W
    let a := τe / T
    let b := B / W / T
    -- Cov(v - a i - b s, i) = 0
    1 / τv - a * (1 / τv + 1 / τe) - b * (B / τv) = 0 ∧
    -- Cov(v - a i - b s, s) = 0
    B / τv - a * (B / τv) - b * (B ^ 2 / τv + W) = 0 ∧
    -- Var(v - a i - b s) = Cov(v - a i - b s, v) = 1/T
    1 / τv - a * (1 / τv) - b * (B / τv) = 1 / T := by
  intro T a b
  have hT : 0 < T := by
    have : 0 ≤ B ^ 2 / W := div_nonneg (sq_nonneg _) hW.le
    simp only [T]; linarith
  have hT' : T * W = (τv + τe) * W + B ^ 2 := by
    simp only [T]; field_simp
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [a, b]
      field_simp
      first
        | linear_combination hT'
        | linear_combination B * hT'
        | linear_combination (-1) * hT'
        | linear_combination (-B) * hT'

/-- The quantity a linear schedule `μ + β i - γ p` trades against the residual supply curve
`p = l (s + C + x)`. -/
noncomputable def clear (μ β γ l C i s : ℝ) : ℝ := (μ + β * i - γ * l * (s + C)) / (1 + γ * l)

/-- It does solve schedule and market clearing together. -/
theorem clear_spec (μ β γ l C i s : ℝ) (h : 1 + γ * l ≠ 0) :
    clear μ β γ l C i s = μ + β * i - γ * (l * (s + C + clear μ β γ l C i s)) := by
  unfold clear; field_simp; ring

/-- Certainty equivalent of CARA profit `(v - p) x` with `E v = mean`, `Var v = 1/T`. -/
noncomputable def ce (ρ T mean l C s x : ℝ) : ℝ :=
  (mean - l * (s + C + x)) * x - ρ / (2 * T) * x ^ 2

/-- Linear equilibrium, strategies free to differ across traders.  As in Kyle (p. 329-330) the
aggregate slope and every residual supply slope are finite.  Each trader's schedule trades, for
every own signal `i` and every residual supply `s`, a quantity no other quantity beats. -/
def Equilibrium (τv τe σz ρI ρU : ℝ) (μ β γ : Fin N → ℝ) (ν δ : Fin M → ℝ) : Prop :=
  Γ γ δ ≠ 0 ∧
  (∀ n, Γ γ δ - γ n ≠ 0 ∧ ∀ i s x : ℝ,
    let l := 1 / (Γ γ δ - γ n)
    let C := (∑ k ∈ univ.erase n, μ k) + ∑ k, ν k
    let T := Tinf τv τe σz β n
    let mean := τe / T * i + Binf β n / Winf τe σz β n / T * s
    ce ρI T mean l C s x ≤ ce ρI T mean l C s (clear (μ n) (β n) (γ n) l C i s)) ∧
  (∀ m, Γ γ δ - δ m ≠ 0 ∧ ∀ s x : ℝ,
    let l := 1 / (Γ γ δ - δ m)
    let C := (∑ k, μ k) + ∑ k ∈ univ.erase m, ν k
    let T := Tun τv τe σz β
    let mean := Bun β / Wun τe σz β / T * s
    ce ρU T mean l C s x ≤ ce ρU T mean l C s (clear (ν m) 0 (δ m) l C 0 s))

/-- A quadratic maximised at `y`: second-order and first-order conditions. -/
theorem foc (ρ T mean l C s y : ℝ)
    (h : ∀ x, ce ρ T mean l C s x ≤ ce ρ T mean l C s y) :
    0 ≤ 2 * l + ρ / T ∧ mean - l * (s + C) = (2 * l + ρ / T) * y := by
  set A := 2 * l + ρ / T with hA
  set d := mean - l * (s + C) - A * y with hd
  have key : ∀ t : ℝ, t * d - A / 2 * t ^ 2 ≤ 0 := by
    intro t
    have := h (y + t)
    have e : ce ρ T mean l C s (y + t) - ce ρ T mean l C s y = t * d - A / 2 * t ^ 2 := by
      have : ρ / (2 * T) = ρ / T / 2 := by rw [div_div, mul_comm]
      simp only [ce, d, A, this]; ring
    linarith
  have hd0 : d = 0 := by
    by_contra hne
    have hpos : 0 < |A| + 1 := by positivity
    have := key (d / (|A| + 1))
    have e : d / (|A| + 1) * d - A / 2 * (d / (|A| + 1)) ^ 2
        = d ^ 2 / (|A| + 1) ^ 2 * (|A| + 1 - A / 2) := by
      field_simp
    have h1 : 0 < |A| + 1 - A / 2 := by
      have := le_abs_self A
      have := abs_nonneg A
      linarith
    have h2 : 0 < d ^ 2 / (|A| + 1) ^ 2 := by
      have : 0 < d ^ 2 := by positivity
      positivity
    have := mul_pos h2 h1
    linarith
  refine ⟨?_, by simp only [d] at hd0; linarith⟩
  have := key 1
  rw [hd0] at this
  linarith

/-- The relations each informed trader's best response gives.  `u = λ·T`, `r = B/W`,
`g = Γ·λ`, `D = u + r + ρ`. -/
theorem informed_rel {τv τe σz ρI ρU : ℝ} {μ β γ : Fin N → ℝ} {ν δ : Fin M → ℝ}
    (hv : 0 < τv) (he : 0 < τe) (hz : 0 < σz)
    (h : Equilibrium τv τe σz ρI ρU μ β γ ν δ) (n : Fin N) :
    ∃ l g : ℝ, l ≠ 0 ∧ g ≠ 0 ∧ l * (Γ γ δ - γ n) = 1 ∧ g = Γ γ δ * l ∧ γ n * l = g - 1 ∧
      let u := l * Tinf τv τe σz β n
      let r := Binf β n / Winf τe σz β n
      0 < 2 * u + ρI ∧ β n * (u + r + ρI) = τe ∧ g * (u + r + ρI) = 2 * u + ρI ∧
      μ n * (u + r + ρI) = -r * (((∑ k, μ k) + ∑ k, ν k) - μ n) := by
  obtain ⟨hΓ, hI, -⟩ := h
  obtain ⟨hG, hbr⟩ := hI n
  set T := Tinf τv τe σz β n with hTdef
  set r := Binf β n / Winf τe σz β n with hrdef
  have hW : 0 < Winf τe σz β n := by
    have : 0 ≤ (∑ k ∈ univ.erase n, β k ^ 2) / τe :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Winf; linarith
  have hT : 0 < T := by
    have : 0 ≤ Binf β n ^ 2 / Winf τe σz β n := div_nonneg (sq_nonneg _) hW.le
    simp only [T, Tinf]; linarith
  set l := 1 / (Γ γ δ - γ n) with hl
  have hl0 : l ≠ 0 := one_div_ne_zero hG
  have hlG : l * (Γ γ δ - γ n) = 1 := by rw [hl]; field_simp
  set g := Γ γ δ * l with hg
  have hg0 : g ≠ 0 := mul_ne_zero hΓ hl0
  have hγ : γ n * l = g - 1 := by rw [hg]; linear_combination -hlG
  have h1g : 1 + γ n * l = g := by rw [hγ]; ring
  set C := (∑ k ∈ univ.erase n, μ k) + ∑ k, ν k with hC
  have hCM : C = ((∑ k, μ k) + ∑ k, ν k) - μ n := by
    have := sum_erase_add univ μ (mem_univ n)
    rw [hC]; linarith
  have F : ∀ i s : ℝ, 0 ≤ 2 * l + ρI / T ∧
      τe / T * i + r / T * s - l * (s + C)
        = (2 * l + ρI / T) * ((μ n + β n * i - (g - 1) * (s + C)) / g) := by
    intro i s
    have := foc ρI T (τe / T * i + r / T * s) l C s (clear (μ n) (β n) (γ n) l C i s)
      (fun x => hbr i s x)
    unfold clear at this
    rwa [h1g, hγ] at this
  set u := l * T with hu
  have hA : 2 * l + ρI / T = (2 * u + ρI) / T := by rw [hu]; field_simp
  have G : ∀ i s : ℝ, (τe * i + r * s - u * (s + C)) * g
      = (2 * u + ρI) * (μ n + β n * i - (g - 1) * (s + C)) := by
    intro i s
    have := (F i s).2
    rw [hA] at this
    have e1 : τe / T * i + r / T * s - l * (s + C) = (τe * i + r * s - u * (s + C)) / T := by
      rw [hu]; field_simp
    rw [e1] at this
    field_simp at this
    linear_combination this
  have g00 := G 0 0
  have g10 := G 1 0
  have g01 := G 0 1
  have hi : τe * g = (2 * u + ρI) * β n := by linear_combination g10 - g00
  have hs : g * (u + r + ρI) = 2 * u + ρI := by linear_combination g01 - g00
  have hA0 : 0 ≤ 2 * u + ρI := by
    have := (F 0 0).1
    rw [hA] at this
    have := mul_nonneg this hT.le
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  have hApos : 0 < 2 * u + ρI := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hi
      exact absurd hi (mul_ne_zero he.ne' hg0)
  have hβ : β n * (u + r + ρI) = τe := by
    apply mul_left_cancel₀ hg0
    linear_combination (β n) * hs - hi
  have hμ : μ n * (u + r + ρI) = -r * C := by
    apply mul_left_cancel₀ hg0
    linear_combination (μ n + C) * hs - g00
  refine ⟨l, g, hl0, hg0, hlG, rfl, hγ, hApos, hβ, hs, ?_⟩
  rw [← hCM]; exact hμ

theorem uninformed_rel {τv τe σz ρI ρU : ℝ} {μ β γ : Fin N → ℝ} {ν δ : Fin M → ℝ}
    (hv : 0 < τv) (he : 0 < τe) (hz : 0 < σz)
    (h : Equilibrium τv τe σz ρI ρU μ β γ ν δ) (m : Fin M) :
    ∃ l g : ℝ, l ≠ 0 ∧ g ≠ 0 ∧ l * (Γ γ δ - δ m) = 1 ∧ g = Γ γ δ * l ∧ δ m * l = g - 1 ∧
      let u := l * Tun τv τe σz β
      let r := Bun β / Wun τe σz β
      0 ≤ 2 * u + ρU ∧ g * (u + r + ρU) = 2 * u + ρU ∧
      ν m * (u + r + ρU) = -r * (((∑ k, μ k) + ∑ k, ν k) - ν m) := by
  obtain ⟨hΓ, -, hU⟩ := h
  obtain ⟨hG, hbr⟩ := hU m
  set T := Tun τv τe σz β with hTdef
  set r := Bun β / Wun τe σz β with hrdef
  have hW : 0 < Wun τe σz β := by
    have : 0 ≤ (∑ k, β k ^ 2) / τe := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Wun; linarith
  have hT : 0 < T := by
    have : 0 ≤ Bun β ^ 2 / Wun τe σz β := div_nonneg (sq_nonneg _) hW.le
    simp only [T, Tun]; linarith
  set l := 1 / (Γ γ δ - δ m) with hl
  have hl0 : l ≠ 0 := one_div_ne_zero hG
  have hlG : l * (Γ γ δ - δ m) = 1 := by rw [hl]; field_simp
  set g := Γ γ δ * l with hg
  have hg0 : g ≠ 0 := mul_ne_zero hΓ hl0
  have hδ : δ m * l = g - 1 := by rw [hg]; linear_combination -hlG
  have h1g : 1 + δ m * l = g := by rw [hδ]; ring
  set C := (∑ k, μ k) + ∑ k ∈ univ.erase m, ν k with hC
  have hCM : C = ((∑ k, μ k) + ∑ k, ν k) - ν m := by
    have := sum_erase_add univ ν (mem_univ m)
    rw [hC]; linarith
  have F : ∀ s : ℝ, 0 ≤ 2 * l + ρU / T ∧
      r / T * s - l * (s + C) = (2 * l + ρU / T) * ((ν m - (g - 1) * (s + C)) / g) := by
    intro s
    have := foc ρU T (r / T * s) l C s (clear (ν m) 0 (δ m) l C 0 s) (fun x => hbr s x)
    unfold clear at this
    rw [h1g, hδ] at this
    simpa using this
  set u := l * T with hu
  have hA : 2 * l + ρU / T = (2 * u + ρU) / T := by rw [hu]; field_simp
  have G : ∀ s : ℝ, (r * s - u * (s + C)) * g = (2 * u + ρU) * (ν m - (g - 1) * (s + C)) := by
    intro s
    have := (F s).2
    rw [hA] at this
    have e1 : r / T * s - l * (s + C) = (r * s - u * (s + C)) / T := by
      rw [hu]; field_simp
    rw [e1] at this
    field_simp at this
    linear_combination this
  have g0 := G 0
  have g1 := G 1
  have hs : g * (u + r + ρU) = 2 * u + ρU := by linear_combination g1 - g0
  have hA0 : 0 ≤ 2 * u + ρU := by
    have := (F 0).1
    rw [hA] at this
    have := mul_nonneg this hT.le
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  have hν : ν m * (u + r + ρU) = -r * C := by
    apply mul_left_cancel₀ hg0
    linear_combination (ν m + C) * hs - g0
  refine ⟨l, g, hl0, hg0, hlG, rfl, hδ, hA0, hs, ?_⟩
  rw [← hCM]; exact hν

/-- Every slope is positive when `g - 1` and `λ` have the same sign. -/
theorem slope_pos {d l g : ℝ} (hd : d * l = g - 1) (h : 0 < (g - 1) * l) (hl : l ≠ 0) : 0 < d := by
  have : (g - 1) * l = d * l ^ 2 := by rw [← hd]; ring
  rw [this] at h
  exact pos_of_mul_pos_left h (sq_nonneg l)

/-- No informed trader can trade against their signal. -/
theorem beta_pos {τv τe σz ρI ρU : ℝ} {μ β γ : Fin N → ℝ} {ν δ : Fin M → ℝ}
    (hv : 0 < τv) (he : 0 < τe) (hz : 0 < σz) (hρI : 0 ≤ ρI) (hρU : 0 ≤ ρU)
    (h : Equilibrium τv τe σz ρI ρU μ β γ ν δ) : ∀ n, 0 < β n := by
  have hΓ : Γ γ δ ≠ 0 := h.1
  have hβ0 : ∀ n, β n ≠ 0 := by
    intro n h0
    obtain ⟨l, g, -, -, -, -, -, -, hb, -⟩ := informed_rel hv he hz h n
    rw [h0, zero_mul] at hb
    exact he.ne' hb.symm
  have hW : ∀ n, 0 < Winf τe σz β n := by
    intro n
    have : 0 ≤ (∑ k ∈ univ.erase n, β k ^ 2) / τe :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Winf; linarith
  have hWu : 0 < Wun τe σz β := by
    have : 0 ≤ (∑ k, β k ^ 2) / τe := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Wun; linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨n0, hn0⟩ := hcon
  have hn0' : β n0 < 0 := lt_of_le_of_ne hn0 (hβ0 n0)
  rcases lt_or_gt_of_ne hΓ with hΓneg | hΓpos
  · -- negative aggregate slope: look at the negative `β` smallest in size
    set P := univ.filter (fun k => β k < 0) with hP
    have hPne : P.Nonempty := ⟨n0, by simp [P, hn0']⟩
    obtain ⟨j, hjP, hjmax⟩ := exists_max_image P β hPne
    have hj : β j < 0 := (mem_filter.mp hjP).2
    obtain ⟨l, g, hl0, hg0, -, hg, -, hA, hb, hgD, -⟩ := informed_rel hv he hz h j
    set u := l * Tinf τv τe σz β j with hu
    set r := Binf β j / Winf τe σz β j with hr
    have hD : u + r + ρI < 0 := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hj.le hc
      linarith
    have hgneg : g < 0 := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hc hD.le
      linarith
    have hlpos : 0 < l := by
      rcases lt_or_gt_of_ne hl0 with h' | h'
      · have := mul_pos_of_neg_of_neg hΓneg h'
        linarith
      · exact h'
    have hT : 0 < Tinf τv τe σz β j := by
      have : 0 ≤ Binf β j ^ 2 / Winf τe σz β j := div_nonneg (sq_nonneg _) (hW j).le
      unfold Tinf; linarith
    have hupos : 0 < u := mul_pos hlpos hT
    -- hence `β j * B > τe * W`
    have hbig : τe < β j * r := by
      have : τe = β j * r + β j * (u + ρI) := by rw [← hb]; ring
      have : β j * (u + ρI) < 0 := mul_neg_of_neg_of_pos hj (by linarith)
      linarith
    have hbig' : τe * Winf τe σz β j < β j * Binf β j := by
      have := mul_lt_mul_of_pos_right hbig (hW j)
      rwa [hr, mul_assoc, div_mul_cancel₀ _ (hW j).ne'] at this
    have hQ : (∑ k ∈ univ.erase j, β k ^ 2) ≤ τe * Winf τe σz β j := by
      have : τe * Winf τe σz β j = (∑ k ∈ univ.erase j, β k ^ 2) + τe * σz := by
        unfold Winf; field_simp
      have := mul_pos he hz
      linarith
    have hle : β j * Binf β j ≤ ∑ k ∈ univ.erase j, β k ^ 2 := by
      unfold Binf
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      rcases lt_or_ge (β k) 0 with hk | hk
      · have hkj : β k ≤ β j := hjmax k (by simp [P, hk])
        nlinarith [mul_nonneg (sub_nonneg.mpr hkj) (neg_nonneg.mpr hk.le)]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hj.le hk, sq_nonneg (β k)]
    linarith
  · -- positive aggregate slope: then every schedule slopes down, which is impossible
    obtain ⟨l, g, hl0, hg0, hlG, hg, -, hA, hb, hgD, -⟩ := informed_rel hv he hz h n0
    set u := l * Tinf τv τe σz β n0 with hu
    set r := Binf β n0 / Winf τe σz β n0 with hr
    have hD : u + r + ρI < 0 := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hn0'.le hc
      linarith
    have hgneg : g < 0 := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hc hD.le
      linarith
    have hlneg : l < 0 := by
      rcases lt_or_gt_of_ne hl0 with h' | h'
      · exact h'
      · have := mul_pos hΓpos h'
        linarith
    have hT : ∀ n, 0 < Tinf τv τe σz β n := by
      intro n
      have : 0 ≤ Binf β n ^ 2 / Winf τe σz β n := div_nonneg (sq_nonneg _) (hW n).le
      unfold Tinf; linarith
    have huneg : u < 0 := mul_neg_of_neg_of_pos hlneg (hT n0)
    have hrneg : r < 0 := by linarith
    have hB0 : Binf β n0 < 0 := by
      by_contra hc
      push Not at hc
      have := div_nonneg hc (hW n0).le
      linarith
    have hsum : ∀ n, Binf β n + β n = Bun β := fun n => sum_erase_add univ β (mem_univ n)
    have hBun : Bun β < 0 := by have := hsum n0; linarith
    have key : ∀ (d l g u r ρ : ℝ), 0 ≤ ρ → l ≠ 0 → g ≠ 0 → g = Γ γ δ * l → d * l = g - 1 →
        0 ≤ 2 * u + ρ → g * (u + r + ρ) = 2 * u + ρ → (0 < u ↔ 0 < l) → r < 0 → 0 < d := by
      intro d l g u r ρ hρ hl0 hg0 hg hd hA hgD hul hr
      apply slope_pos hd _ hl0
      rcases lt_or_gt_of_ne hl0 with hl | hl
      · have : g < 0 := by rw [hg]; exact mul_neg_of_pos_of_neg hΓpos hl
        exact mul_pos_of_neg_of_neg (by linarith) hl
      · have hgp : 0 < g := by rw [hg]; exact mul_pos hΓpos hl
        have hu : 0 < u := hul.mpr hl
        have h2 : 0 < 2 * u + ρ := by linarith
        have hDp : 0 < u + r + ρ := pos_of_mul_pos_right (hgD ▸ h2) hgp.le
        have : (g - 1) * (u + r + ρ) = u - r := by linear_combination hgD
        have : 0 < g - 1 := pos_of_mul_pos_left (by rw [this]; linarith) hDp.le
        exact mul_pos this hl
    have hγ : ∀ n, 0 < γ n := by
      intro n
      obtain ⟨l, g, hl0, hg0, -, hg, hd, hA, hb, hgD, -⟩ := informed_rel hv he hz h n
      have hr : Binf β n / Winf τe σz β n < 0 := by
        rcases lt_or_gt_of_ne (hβ0 n) with hbn | hbn
        · have hDn : l * Tinf τv τe σz β n + Binf β n / Winf τe σz β n + ρI < 0 := by
            by_contra hc
            push Not at hc
            have := mul_nonpos_of_nonpos_of_nonneg hbn.le hc
            linarith
          have hgn : g < 0 := by
            by_contra hc
            push Not at hc
            have := mul_nonpos_of_nonneg_of_nonpos hc hDn.le
            linarith
          have hln : l < 0 := by
            rcases lt_or_gt_of_ne hl0 with h' | h'
            · exact h'
            · have := mul_pos hΓpos h'
              linarith
          have := mul_neg_of_neg_of_pos hln (hT n)
          linarith
        · have := hsum n
          exact div_neg_of_neg_of_pos (by linarith) (hW n)
      exact key _ l g _ _ ρI hρI hl0 hg0 hg hd hA.le hgD (mul_pos_iff_of_pos_right (hT n)) hr
    have hTu : 0 < Tun τv τe σz β := by
      have : 0 ≤ Bun β ^ 2 / Wun τe σz β := div_nonneg (sq_nonneg _) hWu.le
      unfold Tun; linarith
    have hδ : ∀ m, 0 < δ m := by
      intro m
      obtain ⟨l, g, hl0, hg0, -, hg, hd, hA, hgD, -⟩ := uninformed_rel hv he hz h m
      exact key _ l g _ _ ρU hρU hl0 hg0 hg hd hA hgD (mul_pos_iff_of_pos_right hTu)
        (div_neg_of_neg_of_pos hBun hWu)
    have h1 : γ n0 ≤ ∑ k, γ k := single_le_sum (fun k _ => (hγ k).le) (mem_univ n0)
    have h2 : 0 ≤ ∑ k, δ k := sum_nonneg fun k _ => (hδ k).le
    have h3 : 0 ≤ Γ γ δ - γ n0 := by unfold Γ; linarith
    have := mul_nonpos_of_nonpos_of_nonneg hlneg.le h3
    linarith

/-- With every `β` positive: the aggregate slope and every price impact are positive. -/
theorem signs {τv τe σz ρI ρU : ℝ} {μ β γ : Fin N → ℝ} {ν δ : Fin M → ℝ}
    (hv : 0 < τv) (he : 0 < τe) (hz : 0 < σz) (hρI : 0 ≤ ρI) (hρU : 0 ≤ ρU)
    (h : Equilibrium τv τe σz ρI ρU μ β γ ν δ) : 0 < Γ γ δ := by
  have hβ := beta_pos hv he hz hρI hρU h
  have hΓ : Γ γ δ ≠ 0 := h.1
  rcases lt_or_gt_of_ne hΓ with hneg | hpos
  swap
  · exact hpos
  exfalso
  have key : ∀ (d l g u r ρ : ℝ), 0 ≤ ρ → l ≠ 0 → g ≠ 0 → g = Γ γ δ * l → d * l = g - 1 →
      0 ≤ 2 * u + ρ → g * (u + r + ρ) = 2 * u + ρ → (u < 0 ↔ l < 0) → u ≠ 0 → 0 ≤ r → 0 < d := by
    intro d l g u r ρ hρ hl0 hg0 hg hd hA hgD hul hu0 hr
    have hDp : 0 < u + r + ρ := by
      by_contra hc
      push Not at hc
      exact hu0 (by linarith)
    have hgp : 0 < g := by
      rcases lt_or_gt_of_ne hg0 with h' | h'
      · have h1 := mul_neg_of_neg_of_pos h' hDp
        linarith
      · exact h'
    have hl : l < 0 := by
      rcases lt_or_gt_of_ne hl0 with h' | h'
      · exact h'
      · have := mul_neg_of_neg_of_pos hneg h'
        linarith
    have hu : u < 0 := hul.mpr hl
    have : (g - 1) * (u + r + ρ) = u - r := by linear_combination hgD
    have h1 : (g - 1) * (u + r + ρ) < 0 := by rw [this]; linarith
    have : g - 1 < 0 := neg_of_mul_neg_left h1 hDp.le
    exact slope_pos hd (mul_pos_of_neg_of_neg this hl) hl0
  have hW : ∀ n, 0 < Winf τe σz β n := by
    intro n
    have : 0 ≤ (∑ k ∈ univ.erase n, β k ^ 2) / τe :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Winf; linarith
  have hWu : 0 < Wun τe σz β := by
    have : 0 ≤ (∑ k, β k ^ 2) / τe := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Wun; linarith
  have hγ : ∀ n, 0 < γ n := by
    intro n
    obtain ⟨l, g, hl0, hg0, -, hg, hd, hA, hb, hgD, -⟩ := informed_rel hv he hz h n
    have hT : 0 < Tinf τv τe σz β n := by
      have : 0 ≤ Binf β n ^ 2 / Winf τe σz β n := div_nonneg (sq_nonneg _) (hW n).le
      unfold Tinf; linarith
    have hr : 0 ≤ Binf β n / Winf τe σz β n :=
      div_nonneg (sum_nonneg fun k _ => (hβ k).le) (hW n).le
    refine key _ l g _ _ ρI hρI hl0 hg0 hg hd hA.le hgD ?_ (mul_ne_zero hl0 hT.ne') hr
    constructor
    · intro h'
      by_contra hc
      push Not at hc
      have := mul_nonneg hc hT.le
      linarith
    · intro h'; exact mul_neg_of_neg_of_pos h' hT
  have hδ : ∀ m, 0 < δ m := by
    intro m
    obtain ⟨l, g, hl0, hg0, -, hg, hd, hA, hgD, -⟩ := uninformed_rel hv he hz h m
    have hT : 0 < Tun τv τe σz β := by
      have : 0 ≤ Bun β ^ 2 / Wun τe σz β := div_nonneg (sq_nonneg _) hWu.le
      unfold Tun; linarith
    have hr : 0 ≤ Bun β / Wun τe σz β :=
      div_nonneg (sum_nonneg fun k _ => (hβ k).le) hWu.le
    refine key _ l g _ _ ρU hρU hl0 hg0 hg hd hA hgD ?_ (mul_ne_zero hl0 hT.ne') hr
    constructor
    · intro h'
      by_contra hc
      push Not at hc
      have := mul_nonneg hc hT.le
      linarith
    · intro h'; exact mul_neg_of_neg_of_pos h' hT
  have h1 : 0 ≤ ∑ k, γ k := sum_nonneg fun k _ => (hγ k).le
  have h2 : 0 ≤ ∑ k, δ k := sum_nonneg fun k _ => (hδ k).le
  unfold Γ at hneg
  linarith

/-- `x·r(x)` is monotone and `x·T(x)` is strictly monotone across two informed traders. -/
theorem compare (a b C Q s z t : ℝ) (hb : 0 < b) (hab : b < a) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hs : 0 < s) (hz : 0 < z) (ht : 1 ≤ t * s) :
    b * ((C + a) / (s * (a ^ 2 + Q) + z)) ≤ a * ((C + b) / (s * (b ^ 2 + Q) + z)) ∧
    b * (t + (C + a) ^ 2 / (s * (a ^ 2 + Q) + z)) < a * (t + (C + b) ^ 2 / (s * (b ^ 2 + Q) + z)) := by
  have ha : 0 < a := hb.trans hab
  set K := s * Q + z with hK
  have hKp : 0 < K := by have := mul_nonneg hs.le hQ; linarith
  have ea : s * (a ^ 2 + Q) + z = K + s * a ^ 2 := by rw [hK]; ring
  have eb : s * (b ^ 2 + Q) + z = K + s * b ^ 2 := by rw [hK]; ring
  rw [ea, eb]
  have hWa : 0 < K + s * a ^ 2 := by positivity
  have hWb : 0 < K + s * b ^ 2 := by positivity
  have ht0 : 0 < t := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hs.le
    linarith
  constructor
  · rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hWa hWb]
    have hnum : b * (C + a) ≤ a * (C + b) := by
      nlinarith [mul_nonneg hC (sub_nonneg.mpr hab.le)]
    have hden : K + s * b ^ 2 ≤ K + s * a ^ 2 := by
      have : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hab.le 2
      have := mul_le_mul_of_nonneg_left this hs.le
      linarith
    exact mul_le_mul hnum hden hWb.le (mul_nonneg ha.le (add_nonneg hC hb.le))
  · have e : a * (t + (C + b) ^ 2 / (K + s * b ^ 2)) - b * (t + (C + a) ^ 2 / (K + s * a ^ 2))
        = (a - b) * (t * (K + s * a ^ 2) * (K + s * b ^ 2) + K * (C ^ 2 - a * b)
            + s * (C ^ 2 * (a ^ 2 + a * b + b ^ 2) + 2 * C * a * b * (a + b) + a ^ 2 * b ^ 2))
          / ((K + s * a ^ 2) * (K + s * b ^ 2)) := by
      field_simp
      ring
    have h1 : K * (a * b) < t * (K + s * a ^ 2) * (K + s * b ^ 2) := by
      have h2 : K * (a ^ 2 + b ^ 2) ≤ t * s * (K * (a ^ 2 + b ^ 2)) :=
        le_mul_of_one_le_left (by positivity) ht
      have h3 : t * s * (K * (a ^ 2 + b ^ 2)) ≤ t * (K + s * a ^ 2) * (K + s * b ^ 2) := by
        have : t * (K + s * a ^ 2) * (K + s * b ^ 2)
            = t * s * (K * (a ^ 2 + b ^ 2)) + t * (K ^ 2 + s ^ 2 * a ^ 2 * b ^ 2) := by ring
        have : 0 ≤ t * (K ^ 2 + s ^ 2 * a ^ 2 * b ^ 2) := by positivity
        linarith
      have h4 : K * (a * b) < K * (a ^ 2 + b ^ 2) := by
        apply mul_lt_mul_of_pos_left _ hKp
        nlinarith [mul_pos ha hb, sq_nonneg (a - b)]
      linarith
    have h5 : 0 ≤ s * (C ^ 2 * (a ^ 2 + a * b + b ^ 2) + 2 * C * a * b * (a + b)
        + a ^ 2 * b ^ 2) := by positivity
    have h6 : 0 ≤ K * C ^ 2 := by positivity
    have hpos : 0 < t * (K + s * a ^ 2) * (K + s * b ^ 2) + K * (C ^ 2 - a * b)
        + s * (C ^ 2 * (a ^ 2 + a * b + b ^ 2) + 2 * C * a * b * (a + b) + a ^ 2 * b ^ 2) := by
      have : K * (C ^ 2 - a * b) = K * C ^ 2 - K * (a * b) := by ring
      linarith
    have := div_pos (mul_pos (sub_pos.mpr hab) hpos) (mul_pos hWa hWb)
    rw [← e] at this
    linarith

set_option maxHeartbeats 1000000 in
/-- **Kyle's conjecture.**  In every linear equilibrium, even when each trader may use their own
schedule, all informed traders use the same schedule and all uninformed traders use the same
schedule.  Moreover the intercepts vanish, informed demand rises with the signal, and the
aggregate schedule slopes down. -/
theorem kyle_conjecture {τv τe σz ρI ρU : ℝ} {μ β γ : Fin N → ℝ} {ν δ : Fin M → ℝ}
    (hv : 0 < τv) (he : 0 < τe) (hz : 0 < σz) (hρI : 0 ≤ ρI) (hρU : 0 ≤ ρU)
    (h : Equilibrium τv τe σz ρI ρU μ β γ ν δ) :
    (∀ n n', μ n = μ n' ∧ β n = β n' ∧ γ n = γ n') ∧
    (∀ m m', ν m = ν m' ∧ δ m = δ m') ∧
    (∀ n, μ n = 0) ∧ (∀ m, ν m = 0) ∧ (∀ n, 0 < β n) ∧ 0 < Γ γ δ := by
  have hβ := beta_pos hv he hz hρI hρU h
  have hΓ := signs hv he hz hρI hρU h
  have hW : ∀ n, 0 < Winf τe σz β n := by
    intro n
    have : 0 ≤ (∑ k ∈ univ.erase n, β k ^ 2) / τe :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Winf; linarith
  have hWu : 0 < Wun τe σz β := by
    have : 0 ≤ (∑ k, β k ^ 2) / τe := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) he.le
    unfold Wun; linarith
  have hT : ∀ n, 0 < Tinf τv τe σz β n := by
    intro n
    have : 0 ≤ Binf β n ^ 2 / Winf τe σz β n := div_nonneg (sq_nonneg _) (hW n).le
    unfold Tinf; linarith
  have hTu : 0 < Tun τv τe σz β := by
    have : 0 ≤ Bun β ^ 2 / Wun τe σz β := div_nonneg (sq_nonneg _) hWu.le
    unfold Tun; linarith
  have hr : ∀ n, 0 ≤ Binf β n / Winf τe σz β n := fun n =>
    div_nonneg (sum_nonneg fun k _ => (hβ k).le) (hW n).le
  have hru : 0 ≤ Bun β / Wun τe σz β := div_nonneg (sum_nonneg fun k _ => (hβ k).le) hWu.le
  -- informed: price impact positive, and the common equation
  have I : ∀ n, ∃ l : ℝ, 0 < l ∧ l * (Γ γ δ - γ n) = 1 ∧
      β n * (l * Tinf τv τe σz β n + Binf β n / Winf τe σz β n + ρI) = τe ∧
      Γ γ δ * τe = β n * Tinf τv τe σz β n * (2 + ρI / (l * Tinf τv τe σz β n)) ∧
      μ n * (l * Tinf τv τe σz β n + ρI)
        = -(Binf β n / Winf τe σz β n) * ((∑ k, μ k) + ∑ k, ν k) := by
    intro n
    obtain ⟨l, g, hl0, hg0, hlG, hg, -, hA, hb, hgD, hμ⟩ := informed_rel hv he hz h n
    set T := Tinf τv τe σz β n with hTdef
    set r := Binf β n / Winf τe σz β n with hrdef
    have hD : 0 < l * T + r + ρI := pos_of_mul_pos_right (hb.symm ▸ he) (hβ n).le
    have hgp : 0 < g := pos_of_mul_pos_left (hgD.symm ▸ hA) hD.le
    have hl : 0 < l := by
      rw [hg] at hgp
      exact pos_of_mul_pos_right hgp hΓ.le
    have hu : 0 < l * T := mul_pos hl (hT n)
    refine ⟨l, hl, hlG, hb, ?_, by linear_combination hμ⟩
    have e : Γ γ δ * τe * (l * T) = β n * T * (2 * (l * T) + ρI) := by
      have e1 : Γ γ δ * l * (l * T + r + ρI) = 2 * (l * T) + ρI := by rw [← hg]; exact hgD
      linear_combination (β n * T) * e1 - (Γ γ δ * l * T) * hb
    have hu0 : l * T ≠ 0 := hu.ne'
    have hT0 : T ≠ 0 := (hT n).ne'
    field_simp
    apply mul_left_cancel₀ hT0
    linear_combination e
  have U : ∀ m, ∃ l : ℝ, 0 < l ∧ l * (Γ γ δ - δ m) = 1 ∧
      Γ γ δ * l * (l * Tun τv τe σz β + Bun β / Wun τe σz β + ρU)
        = 2 * (l * Tun τv τe σz β) + ρU ∧
      ν m * (l * Tun τv τe σz β + ρU)
        = -(Bun β / Wun τe σz β) * ((∑ k, μ k) + ∑ k, ν k) := by
    intro m
    obtain ⟨l, g, hl0, hg0, hlG, hg, -, hA, hgD, hν⟩ := uninformed_rel hv he hz h m
    set T := Tun τv τe σz β with hTdef
    set r := Bun β / Wun τe σz β with hrdef
    have hu0 : l * T ≠ 0 := mul_ne_zero hl0 hTu.ne'
    have hD : 0 < l * T + r + ρU := by
      by_contra hc
      push Not at hc
      exact hu0 (by linarith)
    have hgp : 0 < g := by
      rcases lt_or_gt_of_ne hg0 with h' | h'
      · have h1 := mul_neg_of_neg_of_pos h' hD
        linarith
      · exact h'
    have hl : 0 < l := by
      rw [hg] at hgp
      exact pos_of_mul_pos_right hgp hΓ.le
    exact ⟨l, hl, hlG, by rw [← hg]; exact hgD, by linear_combination hν⟩
  choose l hl hlG hb hF hμ using I
  choose k hk hkG hk2 hν using U
  -- informed `β` are equal
  have hle : ∀ n n', ¬ β n' < β n := by
    intro a b hab
    -- `b` here is the smaller one
    set x := β a with hx
    set y := β b with hy
    have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hab
    set rest := (univ.erase a).erase b with hrest
    set C := ∑ j ∈ rest, β j with hC
    set Q := ∑ j ∈ rest, β j ^ 2 with hQ
    have hbm : b ∈ univ.erase a := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
    have ham : a ∈ univ.erase b := mem_erase.mpr ⟨hne, mem_univ _⟩
    have hrest' : (univ.erase b).erase a = rest := by rw [hrest, erase_right_comm]
    have Ba : Binf β a = C + y := by
      unfold Binf; rw [← sum_erase_add _ _ hbm]
    have Bb : Binf β b = C + x := by
      unfold Binf; rw [← sum_erase_add _ _ ham, hrest']
    have Wa : Winf τe σz β a = 1 / τe * (y ^ 2 + Q) + σz := by
      unfold Winf; rw [← sum_erase_add _ _ hbm]
      rw [← hrest, ← hy, ← hQ]; ring
    have Wb : Winf τe σz β b = 1 / τe * (x ^ 2 + Q) + σz := by
      unfold Winf; rw [← sum_erase_add _ _ ham, hrest', ← hx, ← hQ]; ring
    -- names: `x = β a` is the larger
    have hxy : y < x := hab
    have hC0 : 0 ≤ C := sum_nonneg fun j _ => (hβ j).le
    have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => sq_nonneg _
    have htx : 1 ≤ (τv + τe) * (1 / τe) := by
      rw [mul_one_div, le_div_iff₀ he]; linarith
    obtain ⟨c1, c2⟩ := compare x y C Q (1 / τe) σz (τv + τe) (hβ b) hxy hC0 hQ0
      (one_div_pos.mpr he) hz htx
    have m1 : y * (Binf β b / Winf τe σz β b) ≤ x * (Binf β a / Winf τe σz β a) := by
      rw [Ba, Bb, Wa, Wb]; exact c1
    have m2 : y * Tinf τv τe σz β b < x * Tinf τv τe σz β a := by
      unfold Tinf; rw [Ba, Bb, Wa, Wb]; exact c2
    set ua := l a * Tinf τv τe σz β a with hua
    set ub := l b * Tinf τv τe σz β b with hub
    have hua0 : 0 < ua := mul_pos (hl a) (hT a)
    have hub0 : 0 < ub := mul_pos (hl b) (hT b)
    have eab : x * ua < y * ub := by
      have e1 : x * (ua + Binf β a / Winf τe σz β a + ρI) = τe := hb a
      have e2 : y * (ub + Binf β b / Winf τe σz β b + ρI) = τe := hb b
      have : y * ρI ≤ x * ρI := mul_le_mul_of_nonneg_right hxy.le hρI
      rcases hρI.lt_or_eq with hρ | hρ
      · have : y * ρI < x * ρI := mul_lt_mul_of_pos_right hxy hρ
        nlinarith
      · -- risk neutral: `x r` is strictly monotone
        have hstr : y * (Binf β b / Winf τe σz β b) < x * (Binf β a / Winf τe σz β a) := by
          rw [Ba, Bb, Wa, Wb, mul_div_assoc', mul_div_assoc']
          have hWa : 0 < 1 / τe * (y ^ 2 + Q) + σz := by rw [← Wa]; exact hW a
          have hWb : 0 < 1 / τe * (x ^ 2 + Q) + σz := by rw [← Wb]; exact hW b
          rw [div_lt_div_iff₀ hWb hWa]
          have hnum : y * (C + x) ≤ x * (C + y) := by
            nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hxy.le)]
          have hden : 1 / τe * (y ^ 2 + Q) + σz < 1 / τe * (x ^ 2 + Q) + σz := by
            have : y ^ 2 < x ^ 2 := pow_lt_pow_left₀ hxy (hβ b).le two_ne_zero
            have := mul_lt_mul_of_pos_left this (one_div_pos.mpr he)
            linarith
          have hpos : 0 < x * (C + y) := mul_pos (hβ a) (by have := hβ b; rw [← hy] at this; linarith)
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hnum hWa.le)
            (mul_lt_mul_of_pos_left hden hpos)
        rw [← hρ] at e1 e2
        nlinarith
    have hu : ua < ub := by
      have h1 : y * ub < x * ub := mul_lt_mul_of_pos_right hxy hub0
      exact lt_of_mul_lt_mul_left (eab.trans h1) (hβ a).le
    have hρu : ρI / ub ≤ ρI / ua := div_le_div_of_nonneg_left hρI hua0 hu.le
    have E1 : Γ γ δ * τe = x * Tinf τv τe σz β a * (2 + ρI / ua) := hF a
    have E2 : Γ γ δ * τe = y * Tinf τv τe σz β b * (2 + ρI / ub) := hF b
    have : y * Tinf τv τe σz β b * (2 + ρI / ub) < x * Tinf τv τe σz β a * (2 + ρI / ua) := by
      apply mul_lt_mul m2 (by linarith) _ (mul_pos (hβ a) (hT a)).le
      have := div_nonneg hρI hub0.le
      linarith
    linarith
  have hβeq : ∀ n n', β n = β n' := fun n n' =>
    le_antisymm (not_lt.mp (hle n n')) (not_lt.mp (hle n' n))
  have hBeq : ∀ n n', Binf β n = Binf β n' := by
    intro n n'
    have h1 : Binf β n + β n = ∑ k, β k := sum_erase_add univ β (mem_univ n)
    have h2 : Binf β n' + β n' = ∑ k, β k := sum_erase_add univ β (mem_univ n')
    have := hβeq n n'
    linarith
  have hWeq : ∀ n n', Winf τe σz β n = Winf τe σz β n' := by
    intro n n'
    have h1 : (∑ k ∈ univ.erase n, β k ^ 2) + β n ^ 2 = ∑ k, β k ^ 2 :=
      sum_erase_add univ (fun k => β k ^ 2) (mem_univ n)
    have h2 : (∑ k ∈ univ.erase n', β k ^ 2) + β n' ^ 2 = ∑ k, β k ^ 2 :=
      sum_erase_add univ (fun k => β k ^ 2) (mem_univ n')
    rw [hβeq n n'] at h1
    unfold Winf
    rw [show (∑ k ∈ univ.erase n, β k ^ 2) = ∑ k ∈ univ.erase n', β k ^ 2 by linarith]
  have hTeq : ∀ n n', Tinf τv τe σz β n = Tinf τv τe σz β n' := by
    intro n n'; unfold Tinf; rw [hBeq n n', hWeq n n']
  have hleq : ∀ n n', l n = l n' := by
    intro n n'
    have e1 := hb n
    have e2 := hb n'
    rw [hβeq n n', hBeq n n', hWeq n n', hTeq n n'] at e1
    have := mul_left_cancel₀ (hβ n').ne' (e1.trans e2.symm)
    have : l n * Tinf τv τe σz β n' = l n' * Tinf τv τe σz β n' := by linarith
    exact mul_right_cancel₀ (hT n').ne' this
  have hγeq : ∀ n n', γ n = γ n' := by
    intro n n'
    have e1 := hlG n
    have e2 := hlG n'
    rw [hleq n n'] at e1
    have := mul_left_cancel₀ (hl n').ne' (e1.trans e2.symm)
    linarith
  -- uninformed: one positive root
  have hkeq : ∀ m m', k m = k m' := by
    intro m m'
    set T := Tun τv τe σz β with hTdef
    set r := Bun β / Wun τe σz β with hrdef
    have key : ∀ a b : ℝ, 0 < a → 0 < b →
        Γ γ δ * a * (a * T + r + ρU) = 2 * (a * T) + ρU →
        Γ γ δ * b * (b * T + r + ρU) = 2 * (b * T) + ρU → a = b := by
      intro a b ha hb' ea eb
      by_contra hne
      have h1 : (a - b) * (Γ γ δ * (a * T + b * T + r + ρU) - 2 * T) = 0 := by
        linear_combination ea - eb
      have h2 : Γ γ δ * (a * T + b * T + r + ρU) - 2 * T = 0 :=
        (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
      have h3 : Γ γ δ * a * b * T + ρU = 0 := by linear_combination a * h2 - ea
      have : 0 < Γ γ δ * a * b * T := by
        have := mul_pos (mul_pos (mul_pos hΓ ha) hb') hTu
        simpa [hTdef] using this
      linarith
    exact key _ _ (hk m) (hk m') (hk2 m) (hk2 m')
  have hδeq : ∀ m m', δ m = δ m' := by
    intro m m'
    have e1 := hkG m
    have e2 := hkG m'
    rw [hkeq m m'] at e1
    have := mul_left_cancel₀ (hk m').ne' (e1.trans e2.symm)
    linarith
  -- intercepts
  set S := (∑ k, μ k) + ∑ k, ν k with hS
  set a : Fin N → ℝ := fun n =>
    (Binf β n / Winf τe σz β n) / (l n * Tinf τv τe σz β n + ρI) with ha
  set c : Fin M → ℝ := fun m =>
    (Bun β / Wun τe σz β) / (k m * Tun τv τe σz β + ρU) with hc
  have hpa : ∀ n, 0 < l n * Tinf τv τe σz β n + ρI := fun n =>
    add_pos_of_pos_of_nonneg (mul_pos (hl n) (hT n)) hρI
  have hpc : ∀ m, 0 < k m * Tun τv τe σz β + ρU := fun m =>
    add_pos_of_pos_of_nonneg (mul_pos (hk m) hTu) hρU
  have hμa : ∀ n, μ n = -(a n) * S := by
    intro n
    have h0 := (hpa n).ne'
    simp only [a]
    rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff h0]
    linear_combination hμ n
  have hνc : ∀ m, ν m = -(c m) * S := by
    intro m
    have h0 := (hpc m).ne'
    simp only [c]
    rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff h0]
    linear_combination hν m
  have hS0 : S = 0 := by
    have h1 : S = -((∑ n, a n) + ∑ m, c m) * S := by
      conv_lhs => rw [hS]
      rw [sum_congr rfl (fun n _ => hμa n), sum_congr rfl (fun m _ => hνc m),
        ← sum_mul, ← sum_mul, sum_neg_distrib, sum_neg_distrib]
      ring
    have h2 : 0 ≤ ∑ n, a n := sum_nonneg fun n _ => div_nonneg (hr n) (hpa n).le
    have h3 : 0 ≤ ∑ m, c m := sum_nonneg fun m _ => div_nonneg hru (hpc m).le
    have h4 : (1 + ((∑ n, a n) + ∑ m, c m)) * S = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h4).resolve_left (by positivity)
  have hμ0 : ∀ n, μ n = 0 := fun n => by rw [hμa n, hS0, mul_zero]
  have hν0 : ∀ m, ν m = 0 := fun m => by rw [hνc m, hS0, mul_zero]
  exact ⟨fun n n' => ⟨by rw [hμ0, hμ0], hβeq n n', hγeq n n'⟩,
    fun m m' => ⟨by rw [hν0, hν0], hδeq m m'⟩, hμ0, hν0, hβ, hΓ⟩

/-- The definition is not empty: three informed, risk neutral, `τv = τe = 1`, noise variance 6. -/
theorem example_informed :
    Equilibrium (N := 3) (M := 0) 1 1 6 0 0 (fun _ => 0) (fun _ => 1) (fun _ => 5/3)
      (fun _ => 0) (fun _ => 0) := by
  have hΓ : Γ (N := 3) (M := 0) (fun _ => (5:ℝ)/3) (fun _ => 0) = 5 := by
    simp [Γ]; norm_num
  have hB : ∀ n : Fin 3, Binf (fun _ => (1:ℝ)) n = 2 := by
    intro n; simp [Binf]
  have hW : ∀ n : Fin 3, Winf 1 6 (fun _ => (1:ℝ)) n = 8 := by
    intro n; simp [Winf]; norm_num
  have hT : ∀ n : Fin 3, Tinf 1 1 6 (fun _ => (1:ℝ)) n = 5/2 := by
    intro n; unfold Tinf; rw [hB, hW]; norm_num
  refine ⟨by rw [hΓ]; norm_num, fun n => ⟨by rw [hΓ]; norm_num, fun i s x => ?_⟩,
    fun m => m.elim0⟩
  simp only [hΓ, hB, hW, hT, ce, clear, sum_const_zero, add_zero]
  ring_nf
  nlinarith [sq_nonneg (x - (2 * i - s) / 3)]

end Kyle

#print axioms Kyle.kyle_conjecture
#print axioms Kyle.projection
#print axioms Kyle.example_informed
