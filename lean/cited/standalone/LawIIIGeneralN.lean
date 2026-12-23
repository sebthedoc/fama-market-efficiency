/-
# Track D4: Law III General-N Observed-Entry Mixed-Equilibrium Limit

Standalone end-to-end Lean 4 formalization of the symmetric `N`-insider
observed-entry game (`N ≥ 2`) and its market-efficiency (expected posterior
variance) consequences.

## Economic primitives
- Number of insiders `N : ℕ` with `2 ≤ N`.
- Prior variance `Σ₀ > 0`.
- Monopoly gross profit `Gmax > 0`.
- Entry cost `k` with `0 < k < Gmax`.
- Entry-cost ratio `z = k / Gmax ∈ (0, 1)`.
- Symmetric gross trading payoffs conditional on the number `m` of entrants:
  - `m = 0` (no entry): payoff `0`, posterior variance `V₀ = Σ₀`.
  - `m = 1` (monopoly): `π₁ = Gmax > 0`, posterior variance `V₁ = Σ₀ / 3`.
  - `m ≥ 2` (competition): `πₘ = 0` (Bertrand/competitive dissipation),
    posterior variance `Vₘ = 0`.

## Main results
1. For any `N ≥ 2` and general symmetric `N`-player entry game where an entrant
   earns `π₁` alone and `π₂` with one or more rival entrants (`π₂ < k < π₁`),
   the expected net payoff to entering with probability `q` against rivals
   playing `p` is `q * ((1 - p)^(N-1) * π₁ + (1 - (1 - p)^(N-1)) * π₂ - k)`.
   Neither pure profile `p = 0` nor `p = 1` is a symmetric Nash equilibrium,
   and there is a **unique** symmetric Nash equilibrium on `[0, 1]`, given by
   `p* = 1 - ((k - π₂) / (π₁ - π₂))^(1 / (N - 1)) ∈ (0, 1)`.
2. Specializing to the observed-entry game (`π₁ = Gmax`, `π₂ = 0`), the unique
   symmetric Nash equilibrium is `p* = 1 - z^(1 / (N - 1)) ∈ (0, 1)`.
3. The binomial entry-count probabilities sum to `1`, and the exact expected
   posterior variance equals
   `V̄(p) = (1 - p)^N * Σ₀ + N * p * (1 - p)^(N - 1) * (Σ₀ / 3)`.
4. **Exact headline formula:** at equilibrium `p*`, the normalized expected
   posterior variance satisfies
   `V_N(z) := V̄(p*) / Σ₀ = (N / 3) * z - ((N - 3) / 3) * z^(N / (N - 1))`.
5. **Specializations:**
   - `N = 2` matches Wave 1: `V_2(z) = (z² + 2z) / 3`.
   - `N = 3` is exactly linear: `V_3(z) = z`.
6. **Monopoly-floor (`1/3`) crossovers:**
   - For `N = 2`: `1/3 < V_2(z) ↔ √2 - 1 < z`.
   - For `N = 3`: `1/3 < V_3(z) ↔ 1/3 < z` (and `V_3(1/3) = 1/3`).
7. **Vanishing-cost limit:** for every `N ≥ 2`, `V_N(z) → 0` as `z → 0⁺`
   (and for fixed `Gmax > 0`, `V_N(k / Gmax) → 0` as `k → 0⁺`).
8. Bundled headline theorem `lawIII_generalN_observed_entry_headline`.

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`, or `extern`.
-/
import Mathlib

namespace Fama.TrackD.LawIIIGeneralN

open Set Filter Topology

/-! ### Part 1: General symmetric N-player entry game -/

/-- Primitives of a symmetric `N`-player binary entry game (`N ≥ 2`) where
entering incurs fixed cost `k` and yields gross payoff `π₁` if alone
(`0` other entrants) or `π₂` if one or more rivals also enter. -/
structure SymEntryGameN where
  N : ℕ
  hN : 2 ≤ N
  π₁ : ℝ
  π₂ : ℝ
  k : ℝ
  hπ₂_lt_k : π₂ < k
  hk_lt_π₁ : k < π₁

namespace SymEntryGameN

/-- Normalized cost ratio `r = (k - π₂) / (π₁ - π₂)`. -/
noncomputable def costRatio (g : SymEntryGameN) : ℝ :=
  (g.k - g.π₂) / (g.π₁ - g.π₂)

/-- Expected net payoff to a player choosing entry probability `q` when each of
the `N - 1` other players independently chooses entry probability `p`. -/
noncomputable def expectedPayoff (g : SymEntryGameN) (p q : ℝ) : ℝ :=
  q * ((1 - p) ^ (g.N - 1) * g.π₁ + (1 - (1 - p) ^ (g.N - 1)) * g.π₂ - g.k)

/-- Best-response symmetric Nash equilibrium predicate on `[0, 1]`. -/
def IsSymEntryNE (g : SymEntryGameN) (p : ℝ) : Prop :=
  p ∈ Icc (0 : ℝ) 1 ∧ ∀ q ∈ Icc (0 : ℝ) 1, g.expectedPayoff p q ≤ g.expectedPayoff p p

/-- Interior (mixed) symmetric Nash equilibrium predicate on `(0, 1)`. -/
def IsInteriorSymEntryNE (g : SymEntryGameN) (p : ℝ) : Prop :=
  p ∈ Ioo (0 : ℝ) 1 ∧ ∀ q ∈ Icc (0 : ℝ) 1, g.expectedPayoff p q ≤ g.expectedPayoff p p

/-- Closed-form unique mixed entry probability
`p* = 1 - ((k - π₂) / (π₁ - π₂))^(1 / (N - 1))`. -/
noncomputable def pStar (g : SymEntryGameN) : ℝ :=
  1 - g.costRatio ^ ((1 : ℝ) / ((g.N - 1 : ℕ) : ℝ))

lemma denom_pos (g : SymEntryGameN) : 0 < g.π₁ - g.π₂ :=
  sub_pos.mpr (lt_trans g.hπ₂_lt_k g.hk_lt_π₁)

lemma Nm1_pos (g : SymEntryGameN) : 0 < g.N - 1 :=
  Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) g.hN)

lemma Nm1_cast_pos (g : SymEntryGameN) : (0 : ℝ) < ((g.N - 1 : ℕ) : ℝ) :=
  Nat.cast_pos.mpr g.Nm1_pos

lemma Nm1_cast_ne_zero (g : SymEntryGameN) : ((g.N - 1 : ℕ) : ℝ) ≠ 0 :=
  ne_of_gt g.Nm1_cast_pos

lemma costRatio_mem_Ioo (g : SymEntryGameN) : g.costRatio ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < g.π₁ - g.π₂ := g.denom_pos
  constructor
  · exact div_pos (sub_pos.mpr g.hπ₂_lt_k) hd
  · rw [costRatio, div_lt_one hd]
    linarith [g.hk_lt_π₁]

lemma pStar_mem_Ioo (g : SymEntryGameN) : g.pStar ∈ Ioo (0 : ℝ) 1 := by
  have hr := g.costRatio_mem_Ioo
  have hexp : (0 : ℝ) < 1 / ((g.N - 1 : ℕ) : ℝ) := div_pos one_pos g.Nm1_cast_pos
  have hpow_pos : 0 < g.costRatio ^ ((1 : ℝ) / ((g.N - 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hr.1 _
  have hpow_lt_one : g.costRatio ^ ((1 : ℝ) / ((g.N - 1 : ℕ) : ℝ)) < 1 :=
    Real.rpow_lt_one (le_of_lt hr.1) hr.2 hexp
  exact ⟨by unfold pStar; linarith, by unfold pStar; linarith⟩

/-- Marginal net payoff from entering when rivals play `p`. -/
noncomputable def marginalPayoff (g : SymEntryGameN) (p : ℝ) : ℝ :=
  (1 - p) ^ (g.N - 1) * g.π₁ + (1 - (1 - p) ^ (g.N - 1)) * g.π₂ - g.k

/-- The indifference condition `marginalPayoff p = 0` on `[0, 1]` holds iff
`p = pStar`. -/
lemma indiff_iff_eq_pStar (g : SymEntryGameN) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    g.marginalPayoff p = 0 ↔ p = g.pStar := by
  have hd : g.π₁ - g.π₂ ≠ 0 := ne_of_gt g.denom_pos
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have h1m : 1 - g.pStar = g.costRatio ^ ((1 : ℝ) / ((g.N - 1 : ℕ) : ℝ)) := by
    unfold pStar; ring
  have h1ms_nn : 0 ≤ 1 - g.pStar := by
    rw [h1m]
    exact Real.rpow_nonneg (le_of_lt g.costRatio_mem_Ioo.1) _
  have hpow_iff : (1 - p) ^ (g.N - 1) = g.costRatio ↔ p = g.pStar := by
    have hr_pos : 0 < g.costRatio := g.costRatio_mem_Ioo.1
    have hpow_pStar : (1 - g.pStar) ^ (g.N - 1) = g.costRatio := by
      rw [h1m, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]
      have hmul : (1 : ℝ) / ((g.N - 1 : ℕ) : ℝ) * ((g.N - 1 : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel g.Nm1_cast_ne_zero
      rw [hmul, Real.rpow_one]
    constructor
    · intro h
      have heq : (1 - p) ^ (g.N - 1) = (1 - g.pStar) ^ (g.N - 1) := by
        rw [h, hpow_pStar]
      have hbase : 1 - p = 1 - g.pStar := by
        exact (pow_left_inj₀ h1mp_nn h1ms_nn (Nat.ne_of_gt g.Nm1_pos)).mp heq
      linarith
    · intro h
      rw [h, hpow_pStar]
  rw [← hpow_iff]
  unfold marginalPayoff costRatio
  constructor
  · intro h
    have : (1 - p) ^ (g.N - 1) * (g.π₁ - g.π₂) = g.k - g.π₂ := by linarith
    exact (eq_div_iff hd).mpr this
  · intro h
    have : (1 - p) ^ (g.N - 1) * (g.π₁ - g.π₂) = g.k - g.π₂ :=
      (eq_div_iff hd).mp h
    linarith

/-- An interior strategy profile is a symmetric NE iff the indifference
condition holds. -/
theorem isInteriorSymEntryNE_iff_indiff (g : SymEntryGameN) (p : ℝ) :
    g.IsInteriorSymEntryNE p ↔ p ∈ Ioo (0 : ℝ) 1 ∧ g.marginalPayoff p = 0 := by
  constructor
  · rintro ⟨hp, hbr⟩
    refine ⟨hp, ?_⟩
    set m : ℝ := g.marginalPayoff p
    have h0 : g.expectedPayoff p 0 ≤ g.expectedPayoff p p :=
      hbr 0 ⟨le_rfl, zero_le_one⟩
    have h1 : g.expectedPayoff p 1 ≤ g.expectedPayoff p p :=
      hbr 1 ⟨zero_le_one, le_rfl⟩
    have h0' : 0 ≤ p * m := by
      simpa [expectedPayoff, marginalPayoff, m] using h0
    have h1' : m ≤ p * m := by
      simpa [expectedPayoff, marginalPayoff, m] using h1
    have hle : m ≤ 0 := by
      have : (1 - p) * m ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right this (sub_pos.mpr hp.2)
    have hge : 0 ≤ m := nonneg_of_mul_nonneg_right h0' hp.1
    linarith
  · rintro ⟨hp, hind⟩
    refine ⟨hp, ?_⟩
    intro q _
    unfold expectedPayoff
    have hm : (1 - p) ^ (g.N - 1) * g.π₁ + (1 - (1 - p) ^ (g.N - 1)) * g.π₂ - g.k = 0 := hind
    simp [hm]

/-- Neither pure profile `p = 0` nor `p = 1` is a symmetric Nash equilibrium. -/
theorem zero_not_isSymEntryNE (g : SymEntryGameN) : ¬ g.IsSymEntryNE 0 := by
  rintro ⟨_, hbr⟩
  have h1 := hbr 1 ⟨zero_le_one, le_rfl⟩
  simp only [expectedPayoff, zero_mul, one_mul, sub_zero, one_pow, sub_self] at h1
  linarith [g.hk_lt_π₁]

theorem one_not_isSymEntryNE (g : SymEntryGameN) : ¬ g.IsSymEntryNE 1 := by
  rintro ⟨_, hbr⟩
  have h0 := hbr 0 ⟨le_rfl, zero_le_one⟩
  have hpow : (1 - (1 : ℝ)) ^ (g.N - 1) = 0 := by
    rw [sub_self, zero_pow (Nat.ne_of_gt g.Nm1_pos)]
  simp only [expectedPayoff, zero_mul, one_mul, hpow, sub_zero] at h0
  linarith [g.hπ₂_lt_k]

/-- **Uniqueness of symmetric Nash equilibrium on `[0, 1]`.**
Every symmetric Nash equilibrium equals `p* = 1 - ((k - π₂) / (π₁ - π₂))^(1/(N-1))`,
and `p*` itself is an interior symmetric Nash equilibrium. -/
theorem existsUnique_isSymEntryNE (g : SymEntryGameN) :
    ∃! p, g.IsSymEntryNE p := by
  refine ⟨g.pStar, ?_, ?_⟩
  · have hmem : g.pStar ∈ Ioo (0 : ℝ) 1 := g.pStar_mem_Ioo
    have hind : g.marginalPayoff g.pStar = 0 :=
      (g.indiff_iff_eq_pStar ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩).mpr rfl
    have hint : g.IsInteriorSymEntryNE g.pStar :=
      (g.isInteriorSymEntryNE_iff_indiff g.pStar).mpr ⟨hmem, hind⟩
    exact ⟨⟨le_of_lt hmem.1, le_of_lt hmem.2⟩, hint.2⟩
  · intro p ⟨hp, hbr⟩
    have hp0 : p ≠ 0 := fun h => g.zero_not_isSymEntryNE (h ▸ ⟨hp, hbr⟩)
    have hp1 : p ≠ 1 := fun h => g.one_not_isSymEntryNE (h ▸ ⟨hp, hbr⟩)
    have hmem : p ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0), lt_of_le_of_ne hp.2 hp1⟩
    have hind : g.marginalPayoff p = 0 :=
      ((g.isInteriorSymEntryNE_iff_indiff p).mp ⟨hmem, hbr⟩).2
    exact (g.indiff_iff_eq_pStar hp).mp hind

end SymEntryGameN

/-! ### Part 2: General-N observed-entry game and expected posterior variance -/

/-- Binomial probability of observing exactly `m` entrants out of `N` when each
insider enters independently with probability `p`. -/
noncomputable def binomProb (N m : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose N m : ℝ) * p ^ m * (1 - p) ^ (N - m)

/-- Binomial entry-count probabilities sum to `1` for every `N : ℕ` and `p : ℝ`. -/
lemma sum_binomProb_eq_one (N : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (N + 1), binomProb N m p = 1 := by
  have h := add_pow p (1 - p) N
  have hsum : p + (1 - p) = 1 := by ring
  rw [hsum, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro m _
  unfold binomProb
  ring

/-- Conditional posterior variance given `m` entrants:
`Σ₀` if `m = 0`, `Σ₀ / 3` if `m = 1`, and `0` if `m ≥ 2`. -/
noncomputable def condVar (Sigma0 : ℝ) : ℕ → ℝ
  | 0 => Sigma0
  | 1 => Sigma0 / 3
  | _ + 2 => 0

/-- Exact expansion of the expected posterior variance from the full binomial
sum over `m ∈ {0, …, N}` for any `N ≥ 2`. -/
lemma sum_binomProb_condVar_eq (N : ℕ) (hN : 2 ≤ N) (Sigma0 p : ℝ) :
    ∑ m ∈ Finset.range (N + 1), binomProb N m p * condVar Sigma0 m =
      (1 - p) ^ N * Sigma0 + (N : ℝ) * p * (1 - p) ^ (N - 1) * (Sigma0 / 3) := by
  have hmem0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have h1mem : 1 ∈ (Finset.range (N + 1)).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  rw [← Finset.add_sum_erase _ _ hmem0]
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hrest :
      ∑ m ∈ ((Finset.range (N + 1)).erase 0).erase 1,
          binomProb N m p * condVar Sigma0 m = 0 := by
    refine Finset.sum_eq_zero ?_
    intro m hm
    have hm1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    cases m with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero => contradiction
      | succ j => simp [condVar]
  rw [hrest, add_zero]
  simp [binomProb, condVar]

/-- Closed-form normalized expected posterior variance function:
`V_N(z) = (N / 3) * z - ((N - 3) / 3) * z^(N / (N - 1))`. -/
noncomputable def normVarFn (N : ℕ) (z : ℝ) : ℝ :=
  ((N : ℝ) / 3) * z - (((N : ℝ) - 3) / 3) * z ^ ((N : ℝ) / ((N : ℝ) - 1))

/-- Primitives of the general-`N` observed-entry game (`N ≥ 2`) with
competitive dissipation (`πₘ = 0`, `Vₘ = 0` for `m ≥ 2`) and monopoly
benchmark (`π₁ = Gmax`, `V₁ = Σ₀ / 3`). -/
structure ObservedEntryGameN where
  N : ℕ
  hN : 2 ≤ N
  Sigma0 : ℝ
  Gmax : ℝ
  k : ℝ
  hSigma0_pos : 0 < Sigma0
  hGmax_pos : 0 < Gmax
  hk_pos : 0 < k
  hk_lt_Gmax : k < Gmax

namespace ObservedEntryGameN

/-- Induced symmetric `N`-player entry game (`π₁ = Gmax`, `π₂ = 0`). -/
def toSymEntryGameN (g : ObservedEntryGameN) : SymEntryGameN where
  N := g.N
  hN := g.hN
  π₁ := g.Gmax
  π₂ := 0
  k := g.k
  hπ₂_lt_k := g.hk_pos
  hk_lt_π₁ := g.hk_lt_Gmax

/-- Entry-cost ratio `z = k / Gmax`. -/
noncomputable def z (g : ObservedEntryGameN) : ℝ :=
  g.k / g.Gmax

lemma z_mem_Ioo (g : ObservedEntryGameN) : g.z ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos g.hk_pos g.hGmax_pos, (div_lt_one g.hGmax_pos).mpr g.hk_lt_Gmax⟩

/-- Equilibrium mixed entry probability `p* = 1 - z^(1 / (N - 1))`. -/
noncomputable def pStar (g : ObservedEntryGameN) : ℝ :=
  1 - g.z ^ ((1 : ℝ) / ((g.N - 1 : ℕ) : ℝ))

lemma toSymEntryGameN_pStar_eq (g : ObservedEntryGameN) :
    g.toSymEntryGameN.pStar = g.pStar := by
  simp [SymEntryGameN.pStar, SymEntryGameN.costRatio, toSymEntryGameN, pStar, z]

lemma pStar_mem_Ioo (g : ObservedEntryGameN) : g.pStar ∈ Ioo (0 : ℝ) 1 := by
  rw [← g.toSymEntryGameN_pStar_eq]
  exact g.toSymEntryGameN.pStar_mem_Ioo

/-- Expected posterior variance under symmetric independent entry probability `p`. -/
noncomputable def Vbar (g : ObservedEntryGameN) (p : ℝ) : ℝ :=
  (1 - p) ^ g.N * g.Sigma0 + (g.N : ℝ) * p * (1 - p) ^ (g.N - 1) * (g.Sigma0 / 3)

/-- `Vbar` agrees identically with the full binomial expectation over
`m ∈ {0, …, N}` with conditional variances `Σ₀, Σ₀/3, 0, …, 0`. -/
theorem Vbar_eq_binom_expectation (g : ObservedEntryGameN) (p : ℝ) :
    g.Vbar p = ∑ m ∈ Finset.range (g.N + 1), binomProb g.N m p * condVar g.Sigma0 m :=
  (sum_binomProb_condVar_eq g.N g.hN g.Sigma0 p).symm

/-- Normalized expected posterior variance `V̄(p) / Σ₀`. -/
noncomputable def normVbar (g : ObservedEntryGameN) (p : ℝ) : ℝ :=
  g.Vbar p / g.Sigma0

/-- Unique symmetric Nash equilibrium of the observed-entry game is
`p* = 1 - z^(1 / (N - 1)) ∈ (0, 1)`. -/
theorem existsUnique_ne_eq_pStar (g : ObservedEntryGameN) :
    g.toSymEntryGameN.IsSymEntryNE g.pStar ∧
      ∀ p, g.toSymEntryGameN.IsSymEntryNE p → p = g.pStar := by
  obtain ⟨p, hp, huniq⟩ := g.toSymEntryGameN.existsUnique_isSymEntryNE
  have heq : p = g.pStar := by
    rw [← g.toSymEntryGameN_pStar_eq]
    have hmem := g.toSymEntryGameN.pStar_mem_Ioo
    have hind : g.toSymEntryGameN.marginalPayoff g.toSymEntryGameN.pStar = 0 :=
      (g.toSymEntryGameN.indiff_iff_eq_pStar ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩).mpr rfl
    have hne_pStar : g.toSymEntryGameN.IsSymEntryNE g.toSymEntryGameN.pStar :=
      ⟨⟨le_of_lt hmem.1, le_of_lt hmem.2⟩,
        ((g.toSymEntryGameN.isInteriorSymEntryNE_iff_indiff g.toSymEntryGameN.pStar).mpr
          ⟨hmem, hind⟩).2⟩
    exact (huniq g.toSymEntryGameN.pStar hne_pStar).symm
  refine ⟨heq ▸ hp, ?_⟩
  intro q hq
  rw [huniq q hq, heq]

/-- Neither pure profile `p = 0` nor `p = 1` is a symmetric Nash equilibrium. -/
theorem zero_not_isSymEntryNE (g : ObservedEntryGameN) :
    ¬ g.toSymEntryGameN.IsSymEntryNE 0 :=
  g.toSymEntryGameN.zero_not_isSymEntryNE

theorem one_not_isSymEntryNE (g : ObservedEntryGameN) :
    ¬ g.toSymEntryGameN.IsSymEntryNE 1 :=
  g.toSymEntryGameN.one_not_isSymEntryNE

/-- **Exact general-`N` normalized expected posterior variance at equilibrium.**
For all `N ≥ 2`,
`V̄(p*) / Σ₀ = (N / 3) * z - ((N - 3) / 3) * z^(N / (N - 1))`. -/
theorem normVbar_pStar_eq (g : ObservedEntryGameN) :
    g.normVbar g.pStar = normVarFn g.N g.z := by
  have hS : g.Sigma0 ≠ 0 := ne_of_gt g.hSigma0_pos
  have hz_pos : 0 < g.z := g.z_mem_Ioo.1
  have hNm1_cast : ((g.N - 1 : ℕ) : ℝ) = (g.N : ℝ) - 1 := by
    have h1 : 1 ≤ g.N := le_trans (by norm_num) g.hN
    exact Nat.cast_sub h1
  have hNm1_ne : (g.N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (g.N : ℝ) := by exact_mod_cast g.hN
    linarith
  have h1mp : 1 - g.pStar = g.z ^ ((1 : ℝ) / ((g.N : ℝ) - 1)) := by
    unfold pStar
    rw [hNm1_cast]
    ring
  have hpow_Nm1 : (1 - g.pStar) ^ (g.N - 1) = g.z := by
    rw [h1mp, ← Real.rpow_natCast, hNm1_cast, ← Real.rpow_mul (le_of_lt hz_pos)]
    have hmul : (1 : ℝ) / ((g.N : ℝ) - 1) * ((g.N : ℝ) - 1) = 1 :=
      one_div_mul_cancel hNm1_ne
    rw [hmul, Real.rpow_one]
  have hpow_N : (1 - g.pStar) ^ g.N = g.z ^ ((g.N : ℝ) / ((g.N : ℝ) - 1)) := by
    have hsplit : g.N = (g.N - 1) + 1 := by
      have h1 : 1 ≤ g.N := le_trans (by norm_num) g.hN
      omega
    calc
      (1 - g.pStar) ^ g.N
          = (1 - g.pStar) ^ (g.N - 1) * (1 - g.pStar) := by
              conv_lhs => rw [hsplit, pow_succ]
      _ = g.z * g.z ^ ((1 : ℝ) / ((g.N : ℝ) - 1)) := by
              rw [hpow_Nm1, h1mp]
      _ = g.z ^ ((1 : ℝ) + (1 : ℝ) / ((g.N : ℝ) - 1)) := by
              rw [Real.rpow_add hz_pos, Real.rpow_one]
      _ = g.z ^ ((g.N : ℝ) / ((g.N : ℝ) - 1)) := by
              congr 1
              field_simp [hNm1_ne]
              ring
  unfold normVbar Vbar normVarFn
  rw [hpow_N, hpow_Nm1]
  have hp_eq : g.pStar * g.z = g.z - g.z ^ ((g.N : ℝ) / ((g.N : ℝ) - 1)) := by
    have : g.pStar = 1 - (1 - g.pStar) := by ring
    calc
      g.pStar * g.z = (1 - g.z ^ ((1 : ℝ) / ((g.N : ℝ) - 1))) * g.z := by
          unfold pStar; rw [hNm1_cast]
      _ = g.z - g.z * g.z ^ ((1 : ℝ) / ((g.N : ℝ) - 1)) := by ring
      _ = g.z - g.z ^ ((1 : ℝ) + (1 : ℝ) / ((g.N : ℝ) - 1)) := by
          rw [Real.rpow_add hz_pos, Real.rpow_one]
      _ = g.z - g.z ^ ((g.N : ℝ) / ((g.N : ℝ) - 1)) := by
          congr 2
          field_simp [hNm1_ne]
          ring
  have hrearr :
      (g.N : ℝ) * g.pStar * g.z * (g.Sigma0 / 3) =
        (g.N : ℝ) * (g.pStar * g.z) * (g.Sigma0 / 3) := by ring
  rw [hrearr, hp_eq]
  field_simp [hS]
  ring

end ObservedEntryGameN

/-! ### Part 3: Specializations (`N = 2`, `N = 3`), monopoly-floor crossovers, and limit -/

/-- **`N = 2` specialization matches Wave 1:** `V_2(z) = (z² + 2z) / 3`. -/
theorem normVarFn_two (z : ℝ) : normVarFn 2 z = (z ^ 2 + 2 * z) / 3 := by
  unfold normVarFn
  norm_num
  ring

/-- **`N = 3` linear specialization:** `V_3(z) = z`. -/
theorem normVarFn_three (z : ℝ) : normVarFn 3 z = z := by
  unfold normVarFn
  norm_num

/-- **Monopoly-floor crossover for `N = 2`:**
for `z ≥ 0`, `1/3 < V_2(z) ↔ √2 - 1 < z`. -/
theorem normVarFn_two_gt_one_third_iff {z : ℝ} (hz : 0 ≤ z) :
    (1 : ℝ) / 3 < normVarFn 2 z ↔ Real.sqrt 2 - 1 < z := by
  rw [normVarFn_two]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos_z1 : 0 < z + 1 := by linarith
  have hpos_s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have h2 : 2 < (z + 1) ^ 2 := by nlinarith
    have h3 : Real.sqrt 2 < z + 1 := by nlinarith [hsq, hpos_z1, hpos_s2]
    linarith
  · intro h
    have h3 : Real.sqrt 2 < z + 1 := by linarith
    have h2 : 2 < (z + 1) ^ 2 := by nlinarith [hsq, hpos_z1, hpos_s2]
    nlinarith

/-- **Monopoly-floor crossover for `N = 3`:**
`1/3 < V_3(z) ↔ 1/3 < z` (with exact equality `V_3(1/3) = 1/3`). -/
theorem normVarFn_three_gt_one_third_iff (z : ℝ) :
    (1 : ℝ) / 3 < normVarFn 3 z ↔ (1 : ℝ) / 3 < z := by
  rw [normVarFn_three]

theorem normVarFn_three_at_one_third :
    normVarFn 3 (1 / 3) = 1 / 3 := by
  rw [normVarFn_three]

/-- **Vanishing-cost limit for ALL `N ≥ 2`:**
as `z → 0⁺`, `V_N(z) → 0`. -/
theorem tendsto_normVarFn_zero {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (normVarFn N) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have he_pos : (0 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) :=
    div_pos (lt_trans one_pos hN_gt1) (sub_pos.mpr hN_gt1)
  have hcont : Continuous (normVarFn N) := by
    unfold normVarFn
    refine Continuous.sub ?_ ?_
    · exact continuous_const.mul continuous_id
    · exact continuous_const.mul (Real.continuous_rpow_const (le_of_lt he_pos))
  have h0 : normVarFn N 0 = 0 := by
    unfold normVarFn
    rw [Real.zero_rpow (ne_of_gt he_pos)]
    ring
  have ht : Tendsto (normVarFn N) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [h0] using hcont.tendsto 0
  exact ht.mono_left nhdsWithin_le_nhds

/-- Parametric vanishing-cost limit for fixed `Gmax > 0` as `k → 0⁺`. -/
theorem tendsto_normVarFn_cost_zero {N : ℕ} (hN : 2 ≤ N) {Gmax : ℝ} (_hG : 0 < Gmax) :
    Tendsto (fun k : ℝ => normVarFn N (k / Gmax)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have he_pos : (0 : ℝ) < (N : ℝ) / ((N : ℝ) - 1) :=
    div_pos (lt_trans one_pos hN_gt1) (sub_pos.mpr hN_gt1)
  have hcont : Continuous (fun k : ℝ => normVarFn N (k / Gmax)) := by
    unfold normVarFn
    have hdiv : Continuous (fun k : ℝ => k / Gmax) := continuous_id.div_const Gmax
    refine Continuous.sub ?_ ?_
    · exact continuous_const.mul hdiv
    · exact continuous_const.mul (hdiv.rpow_const (fun _ => Or.inr (le_of_lt he_pos)))
  have h0 : normVarFn N 0 = 0 := by
    unfold normVarFn
    rw [Real.zero_rpow (ne_of_gt he_pos)]
    ring
  have ht : Tendsto (fun k : ℝ => normVarFn N (k / Gmax)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have := hcont.tendsto 0
    simpa [h0] using this
  exact ht.mono_left nhdsWithin_le_nhds

/-- **Headline Theorem: Law III General-`N` Observed-Entry Mixed-Equilibrium Limit.**
Bundles equilibrium existence/uniqueness, exclusion of both pure profiles,
exact binomial-expectation correspondence, exact general-`N` normalized variance
formula, `N = 2` and `N = 3` specializations, exact monopoly-floor (`1/3`)
crossovers, and the vanishing-cost limit `z → 0⁺` for all `N ≥ 2`. -/
theorem lawIII_generalN_observed_entry_headline (g : ObservedEntryGameN) :
    g.pStar ∈ Ioo (0 : ℝ) 1 ∧
    g.toSymEntryGameN.IsSymEntryNE g.pStar ∧
    (∀ p, g.toSymEntryGameN.IsSymEntryNE p → p = g.pStar) ∧
    (¬ g.toSymEntryGameN.IsSymEntryNE 0 ∧ ¬ g.toSymEntryGameN.IsSymEntryNE 1) ∧
    (∀ p, g.Vbar p = ∑ m ∈ Finset.range (g.N + 1), binomProb g.N m p * condVar g.Sigma0 m) ∧
    g.normVbar g.pStar =
      ((g.N : ℝ) / 3) * g.z - (((g.N : ℝ) - 3) / 3) * g.z ^ ((g.N : ℝ) / ((g.N : ℝ) - 1)) ∧
    (∀ z : ℝ, normVarFn 2 z = (z ^ 2 + 2 * z) / 3) ∧
    (∀ z : ℝ, normVarFn 3 z = z) ∧
    (∀ z : ℝ, 0 ≤ z → ((1 : ℝ) / 3 < normVarFn 2 z ↔ Real.sqrt 2 - 1 < z)) ∧
    (∀ z : ℝ, (1 : ℝ) / 3 < normVarFn 3 z ↔ (1 : ℝ) / 3 < z) ∧
    normVarFn 3 (1 / 3) = 1 / 3 ∧
    Tendsto (normVarFn g.N) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨hne, huniq⟩ := g.existsUnique_ne_eq_pStar
  exact ⟨g.pStar_mem_Ioo, hne, huniq, ⟨g.zero_not_isSymEntryNE, g.one_not_isSymEntryNE⟩,
    g.Vbar_eq_binom_expectation, g.normVbar_pStar_eq,
    normVarFn_two, normVarFn_three,
    fun z hz => normVarFn_two_gt_one_third_iff hz,
    normVarFn_three_gt_one_third_iff,
    normVarFn_three_at_one_third,
    tendsto_normVarFn_zero g.hN⟩

end Fama.TrackD.LawIIIGeneralN
