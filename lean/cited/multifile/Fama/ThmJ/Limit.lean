import Fama.ThmJ.Equilibrium

/-!
# Theorem J: the limit `V_N → 2k` and Theorem E1' (symmetry of interior equilibria)

Namespace `Fama.ThmJ.Limit`.  Hypotheses throughout: `a > 0`, `k > 0`, `Sig > 4ak`
(and `λ > 0`, `u > 1` where stated).
-/
namespace Fama.ThmJ.Limit

open Set Filter Topology Fama.ThmJ

noncomputable section

variable {Sig a k : ℝ}

/-- the `N`-dependent term of `h_N` is at most `q/(2 N a)`. -/
lemma term_le (ha : 0 < a) {N q : ℝ} (hN1 : 1 ≤ N) (hq : 0 ≤ q) :
    q / (2 * (N * a + (N - 1) * q)) ≤ q / (2 * (N * a)) := by
  have hNa : 0 < N * a := mul_pos (by linarith) ha
  apply div_le_div_of_nonneg_left hq (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hN1) hq]

/-- For every `ε > 0` (with `2k+ε` inside the admissible range) `h_N(2k+ε) > 0` for large `N`. -/
lemma hN_pos_eventually (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) {ε : ℝ}
    (hε : 0 < ε) (hεv : 2 * k + ε < Sig / (2 * a)) :
    ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N → 0 < hN Sig a k N (2 * k + ε) := by
  set V := 2 * k + ε with hVdef
  have hV0 : 0 < V := by linarith
  have hVm : V ∈ Ioo 0 (Sig / (2 * a)) := ⟨hV0, hεv⟩
  have hq := qfun_pos ha hVm
  set q := qfun Sig a V
  have hs : 1 < Real.sqrt (V / (2 * k)) := by
    rw [Real.lt_sqrt (by norm_num)]
    rw [one_pow, lt_div_iff₀ (by linarith)]; linarith
  set δ := Real.sqrt (V / (2 * k)) - 1 with hδ
  have hδp : 0 < δ := by linarith
  refine ⟨max 1 (q / (a * δ) + 1), le_max_left _ _, fun N hNN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hNN
  have hN2 : q / (a * δ) + 1 ≤ N := le_trans (le_max_right _ _) hNN
  have hNa : 0 < N * a := mul_pos (by linarith) ha
  have h1 := term_le ha hN1 hq.le
  have h2 : q / (2 * (N * a)) < δ := by
    rw [div_lt_iff₀ (by linarith)]
    have : q / (a * δ) < N := by linarith
    rw [div_lt_iff₀ (mul_pos ha hδp)] at this
    nlinarith
  unfold hN
  linarith

/-- **Limit statement for real `N`.**  If `V N` is a root of `h_N` in `(2k, Σ/2a)` for each `N ≥ 1`,
then `V N → 2k` as `N → ∞`. -/
theorem tendsto_real (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) (V : ℝ → ℝ)
    (hV : ∀ N : ℝ, 1 ≤ N → V N ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N (V N) = 0) :
    Tendsto V atTop (𝓝 (2 * k)) := by
  have hS : 0 < Sig := by nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- shrink ε so that 2k + ε' is admissible
  have hvm := vmax_gt ha hk hSig
  set ε' := min (ε / 2) ((Sig / (2 * a) - 2 * k) / 2) with hε'
  have hε'p : 0 < ε' := lt_min (by linarith) (by linarith)
  have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ (Sig / (2 * a) - 2 * k) / 2 := min_le_right _ _
  obtain ⟨N0, hN0, hpos⟩ := hN_pos_eventually ha hk hSig hε'p (by linarith)
  refine ⟨N0, fun N hNN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN0 hNN
  obtain ⟨hVm, hVz⟩ := hV N hN1
  have hlt : V N < 2 * k + ε' := by
    by_contra hc; push_neg at hc
    have hm := hN_strictMonoOn ha hk hS (N := N) hN1
    have hI : ∀ x, x ∈ Ioc (2 * k) (Sig / (2 * a)) → x ∈ Ioc 0 (Sig / (2 * a)) :=
      fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have := hm.monotoneOn (hI _ ⟨by linarith, by linarith⟩)
      (hI _ ⟨hVm.1, hVm.2.le⟩) hc
    have hp := hpos N hNN
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hVm.1]

/-- **Theorem (limit).**  For `a > 0`, `Σ > 4ak`: if `V n` (`n ≥ 1`) is the unique root of `h_n`
in `(2k, Σ/2a)`, then `V n → 2k` as `n → ∞`, `V` is strictly decreasing and bounded below by `2k`
(so converges monotonically from above, limit exactly `2k`). -/
theorem tendsto_nat (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) (V : ℕ → ℝ)
    (hV : ∀ n : ℕ, 1 ≤ n → V n ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k (n : ℝ) (V n) = 0) :
    Tendsto V atTop (𝓝 (2 * k)) := by
  -- extend to a real-indexed family by choice, then compose with the cast
  classical
  let W : ℝ → ℝ := fun N =>
    if h : 1 ≤ N then Classical.choose (E1_existsUnique ha hk hSig h).exists else 0
  have hW : ∀ N : ℝ, 1 ≤ N → W N ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k N (W N) = 0 := by
    intro N h
    simp only [W, dif_pos h]
    exact Classical.choose_spec (E1_existsUnique ha hk hSig h).exists
  have hT := tendsto_real ha hk hSig W hW
  have hc : Tendsto (fun n : ℕ => W (n : ℝ)) atTop (𝓝 (2 * k)) :=
    hT.comp tendsto_natCast_atTop_atTop
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (E1_existsUnique ha hk hSig h1).unique (hW _ h1) (hV n hn)

/-- strict monotone decrease of the roots (restates `E1_V_strictAnti_N`, `n ≥ 1`) and the bound `2k < V`. -/
theorem strictAntiOn_nat (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) (V : ℕ → ℝ)
    (hV : ∀ n : ℕ, 1 ≤ n → V n ∈ Ioo (2 * k) (Sig / (2 * a)) ∧ hN Sig a k (n : ℝ) (V n) = 0) :
    (∀ n : ℕ, 1 ≤ n → V (n + 1) < V n) ∧ (∀ n : ℕ, 1 ≤ n → 2 * k < V n) := by
  refine ⟨fun n hn => ?_, fun n hn => (hV n hn).1.1⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact E1_V_strictAnti_N ha hk hSig h1 h2 (hV n hn).1 (hV n hn).2
    (hV (n + 1) (by omega)).1 (hV (n + 1) (by omega)).2

/-! ## Theorem E1': symmetry of interior linear equilibria (algebraic core) -/

section E1prime

/-- the best-response relation `y ↦ y / (2 (a + q − y))`. -/
def rel (a q y : ℝ) : ℝ := y / (2 * (a + q - y))

/-- strictly increasing in `y` on `y < a + q`. -/
theorem rel_strictMonoOn (a q : ℝ) : StrictMonoOn (rel a q) (Ioo 0 (a + q)) := by
  intro x hx y hy hxy
  have hx' : 0 < a + q - x := by linarith [hx.2]
  have hy' : 0 < a + q - y := by linarith [hy.2]
  have hpos : 0 < a + q := by linarith [hx.1, hx.2]
  unfold rel
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hxy) hpos]

/-- `y` is determined by `rel`: injectivity on `y < a + q`. -/
theorem rel_injOn (a q : ℝ) : InjOn (rel a q) (Ioo 0 (a + q)) := (rel_strictMonoOn a q).injOn

/-- From the best response `T = β + λβ²/(2a')` with `T = uβ`, `β > 0`, `a' > 0`:
`u − 1 = (λβ)/(2a')`. -/
theorem br_to_rel {u β T lam a' : ℝ} (hβ : 0 < β) (ha' : 0 < a')
    (hT : T = u * β) (hBR : T = β + lam * β ^ 2 / (2 * a')) :
    u - 1 = lam * β / (2 * a') := by
  have : u * β = β + lam * β ^ 2 / (2 * a') := hT ▸ hBR
  field_simp at this ⊢
  have h : (u - 1) * β * (2 * a') = lam * β * β := by nlinarith
  have := mul_right_cancel₀ hβ.ne' (by nlinarith : ((u - 1) * (2 * a')) * β = (lam * β) * β)
  linarith

/-- **Theorem E1' (algebraic core).**  Let `ι` index insiders with identical `k`; `lam > 0`,
`a > 0`, common `u > 1`, `q ≥ 0`.  If for every `i`: `β i > 0`, `y i = lam β i`,
`a'_i = a + q − y i > 0`, `T i = u β i` and the best response `T i = β i + lam β_i²/(2 a'_i)` hold,
then all `β i`, `y i`, `T i` coincide. -/
theorem E1_prime_symmetric {ι : Type*} (a q lam u : ℝ) (ha : 0 < a) (hq : 0 ≤ q) (hlam : 0 < lam)
    (β T : ι → ℝ) (hβ : ∀ i, 0 < β i)
    (hpos : ∀ i, 0 < a + q - lam * β i)
    (hT : ∀ i, T i = u * β i)
    (hBR : ∀ i, T i = β i + lam * β i ^ 2 / (2 * (a + q - lam * β i))) :
    ∀ i j, β i = β j ∧ T i = T j ∧ lam * β i = lam * β j := by
  have hrel : ∀ i, u - 1 = rel a q (lam * β i) := by
    intro i
    have := br_to_rel (hβ i) (hpos i) (hT i) (hBR i)
    unfold rel; rw [this]
  intro i j
  have hy : lam * β i = lam * β j := by
    apply (rel_injOn a q) ⟨mul_pos hlam (hβ i), by linarith [hpos i]⟩ ⟨mul_pos hlam (hβ j), by linarith [hpos j]⟩
    rw [← hrel i, ← hrel j]
  have hb : β i = β j := mul_left_cancel₀ hlam.ne' hy
  exact ⟨hb, by rw [hT, hT, hb], hy⟩

/-- **Corner profiles are not equilibria (marginal condition).**  If `V_M > 2k` the marginal
capacity profit of an inactive insider, `V_M/2 − k`, is strictly positive. -/
theorem corner_marginal_pos {VM : ℝ} (hVM : 2 * k < VM) : 0 < VM / 2 - k := by linarith

/-- `V_M > 2k` holds for the unique root of `h_M` (`E1`), so the corner condition applies. -/
theorem corner_marginal_pos_of_root (ha : 0 < a) (hk : 0 < k) (hSig : 4 * a * k < Sig) {M : ℝ}
    (hM : 1 ≤ M) {V : ℝ} (hV : V ∈ Ioo (2 * k) (Sig / (2 * a))) (h : hN Sig a k M V = 0) :
    0 < V / 2 - k := corner_marginal_pos hV.1

end E1prime

end
end Fama.ThmJ.Limit
