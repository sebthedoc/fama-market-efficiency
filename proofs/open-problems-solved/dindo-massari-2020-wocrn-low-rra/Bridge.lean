import Statement
import Dynamics
import Equilibrium
import Probability
import MainCore

/-!
# Proof of `EquilibriumBoundHyp`

Connects `IsConsensusEquilibrium` through `Equilibrium`, `Dynamics`, `Probability`, and `Main`
to prove `EquilibriumBoundHyp` (taking `CertificateHyp` as its premise).

Zero `sorry`, zero new axioms, zero assumed theorems. Does not modify `Statement.lean`.
-/

namespace DindoMassariLowRRA

open scoped BigOperators

/-! ### 1. Finite Cauchy–Schwarz (Jensen for squaring) -/

/-- For any `a : ℕ → ℝ` and `T > 0`, `((1/T) ∑_{t<T} a t)^2 ≤ (1/T) ∑_{t<T} (a t)^2`. -/
theorem avg_sq_le_avg_of_sq (a : ℕ → ℝ) {T : ℕ} (hT : 0 < T) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, a t) ^ 2 ≤
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (a t) ^ 2 := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set μ : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, a t
  have hvar : 0 ≤ ∑ t ∈ Finset.range T, (a t - μ) ^ 2 :=
    Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hexp : ∑ t ∈ Finset.range T, (a t - μ) ^ 2 =
      (∑ t ∈ Finset.range T, (a t) ^ 2) - 2 * μ * (∑ t ∈ Finset.range T, a t) + (T : ℝ) * μ ^ 2 := by
    have h1 : ∀ t, (a t - μ) ^ 2 = (a t) ^ 2 - 2 * μ * a t + μ ^ 2 := fun t => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
             Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexp] at hvar
  have hsum : ∑ t ∈ Finset.range T, a t = (T : ℝ) * μ := by
    dsimp [μ]; field_simp [hTpos.ne']
  rw [hsum] at hvar
  have hmul : (T : ℝ) * μ ^ 2 ≤ ∑ t ∈ Finset.range T, (a t) ^ 2 := by linarith
  calc μ ^ 2 = (1 / (T : ℝ)) * ((T : ℝ) * μ ^ 2) := by field_simp [hTpos.ne']
    _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (a t) ^ 2 :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

/-! ### 2. Azuma–Hoeffding SLLN on the fair coin measure -/

/-- Cumulative sum of an adapted increment `d : History → ℝ` along `h`. -/
def sumInc (d : History → ℝ) (h : History) : ℝ :=
  (List.range h.length).foldl (fun acc t => acc + d (h.take (t + 1))) 0

lemma sumInc_append (d : History → ℝ) (h : History) (s : Bool) :
    sumInc d (h ++ [s]) = sumInc d h + d (h ++ [s]) := by
  dsimp [sumInc]
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have htake_last : (h ++ [s]).take (h.length + 1) = h ++ [s] :=
    List.take_of_length_le (by simp)
  have hfold_eq :
      (List.range h.length).foldl (fun acc t => acc + d ((h ++ [s]).take (t + 1))) 0 =
      (List.range h.length).foldl (fun acc t => acc + d (h.take (t + 1))) 0 := by
    apply List.foldl_ext
    intro acc t ht
    have ht' : t + 1 ≤ h.length := by rw [List.mem_range] at ht; omega
    rw [List.take_append_of_le_length ht']
  rw [hfold_eq, htake_last]

/-- One-sided Azuma–Hoeffding tail bound on `IsFairCoinMeasure`. -/
lemma fairCoin_azuma_tail_pos (μ : MeasureTheory.Measure (ℕ → Bool)) (hμ : IsFairCoinMeasure μ)
    (d : History → ℝ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ)
    (hmean : ∀ h, d (h ++ [true]) + d (h ++ [false]) = 0)
    (hbound : ∀ h, |d (h ++ [true])| ≤ B) (T : ℕ) :
    μ {ω : ℕ → Bool | δ * (T : ℝ) ≤ sumInc d (histPrefix ω T)} ≤
    ENNReal.ofReal (Real.exp (-(T : ℝ) * (δ ^ 2 / (2 * B ^ 2)))) := by
  have hprob : MeasureTheory.IsProbabilityMeasure μ := hμ.1
  let lam : ℝ := δ / B ^ 2
  have hlam : 0 < lam := div_pos hδ (pow_pos hB 2)
  have hreal : (μ {ω : ℕ → Bool | δ * (T : ℝ) ≤ sumInc d (histPrefix ω T)}).toReal ≤
      Real.exp (-(T : ℝ) * (δ ^ 2 / (2 * B ^ 2))) := by
    rw [fairCoin_measure_bad_eq_fairExpect μ hμ (fun h => δ * (T : ℝ) ≤ sumInc d h) T]
    have hm : fairExpect T (fun h => if δ * (T : ℝ) ≤ sumInc d h then (1 : ℝ) else 0) ≤
        fairExpect T (fun h => Real.exp (lam * sumInc d h)) / Real.exp (lam * (δ * (T : ℝ))) := by
      have hBexp : 0 < Real.exp (lam * (δ * (T : ℝ))) := Real.exp_pos _
      have h1 : fairExpect T (fun h => Real.exp (lam * (δ * (T : ℝ))) *
          (if δ * (T : ℝ) ≤ sumInc d h then (1 : ℝ) else 0)) ≤
          fairExpect T (fun h => Real.exp (lam * sumInc d h)) := by
        apply fairExpect_mono T
        intro h _
        by_cases ha : δ * (T : ℝ) ≤ sumInc d h
        · simp only [ha, ite_true, mul_one]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hlam.le)
        · simp only [ha, ite_false, mul_zero]; exact (Real.exp_pos _).le
      rw [fairExpect_const_mul T (Real.exp (lam * (δ * (T : ℝ))))] at h1
      exact (le_div_iff₀' hBexp).mpr h1
    have hmgf := fairExpect_azuma_mgf d B lam hmean hbound T
    calc fairExpect T (fun h => if δ * (T : ℝ) ≤ sumInc d h then (1 : ℝ) else 0)
        ≤ fairExpect T (fun h => Real.exp (lam * sumInc d h)) / Real.exp (lam * (δ * (T : ℝ))) := hm
      _ ≤ Real.exp ((T : ℝ) * (lam ^ 2 * B ^ 2 / 2)) / Real.exp (lam * (δ * (T : ℝ))) :=
          div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
      _ = Real.exp ((T : ℝ) * (lam ^ 2 * B ^ 2 / 2) - lam * (δ * (T : ℝ))) := (Real.exp_sub _ _).symm
      _ = Real.exp (-(T : ℝ) * (δ ^ 2 / (2 * B ^ 2))) := by
          congr 1; dsimp [lam]; field_simp; ring
  rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Strong law of large numbers for bounded martingale differences on any `IsFairCoinMeasure`:
`μ {ω | Tendsto (fun T => sumInc d (histPrefix ω T) / T) atTop (nhds 0)} = 1`. -/
theorem fairCoin_azuma_tendsto_zero (μ : MeasureTheory.Measure (ℕ → Bool))
    (hμ : IsFairCoinMeasure μ) (d : History → ℝ) {B : ℝ} (hB : 0 < B)
    (hmean : ∀ h, d (h ++ [true]) + d (h ++ [false]) = 0)
    (hbound : ∀ h, |d (h ++ [true])| ≤ B) :
    μ {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d (histPrefix ω T) / (T : ℝ))
      Filter.atTop (nhds 0)} = 1 := by
  have hprob : MeasureTheory.IsProbabilityMeasure μ := hμ.1
  have hupper_null : ∀ δ : ℝ, 0 < δ →
      μ {ω : ℕ → Bool | ∃ᶠ T : ℕ in Filter.atTop, δ * (T : ℝ) ≤ sumInc d (histPrefix ω T)} = 0 := by
    intro δ hδ
    let A : ℕ → Set (ℕ → Bool) := fun T => {ω | δ * (T : ℝ) ≤ sumInc d (histPrefix ω T)}
    have hsum : (∑' T : ℕ, μ (A T)) ≠ ⊤ := by
      let r : ℝ := Real.exp (-(δ ^ 2 / (2 * B ^ 2)))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
        have : 0 < δ ^ 2 / (2 * B ^ 2) := div_pos (pow_pos hδ 2) (by positivity)
        linarith)
      have hle : ∀ T : ℕ, μ (A T) ≤ ENNReal.ofReal (r ^ T) := by
        intro T
        have ht := fairCoin_azuma_tail_pos μ hμ d hB hδ hmean hbound T
        have hpow : r ^ T = Real.exp (-(T : ℝ) * (δ ^ 2 / (2 * B ^ 2))) := by
          dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        rwa [← hpow] at ht
      have htsum_lt : (∑' T : ℕ, ENNReal.ofReal (r ^ T)) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun T => pow_nonneg hr0 T)
          (summable_geometric_of_lt_one hr0 hr1)]
        exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top htsum_lt.ne (tsum_le_tsum hle)
    have hset : {ω : ℕ → Bool | ∃ᶠ T : ℕ in Filter.atTop, δ * (T : ℝ) ≤ sumInc d (histPrefix ω T)} =
        Filter.limsup A Filter.atTop := by
      ext ω; simp [Filter.mem_limsup_iff_frequently_mem, A]
    rw [hset]
    exact MeasureTheory.measure_limsup_atTop_eq_zero hsum
  have hlower_null : ∀ δ : ℝ, 0 < δ →
      μ {ω : ℕ → Bool | ∃ᶠ T : ℕ in Filter.atTop, sumInc d (histPrefix ω T) ≤ -(δ * (T : ℝ))} = 0 := by
    intro δ hδ
    have hneg_mean : ∀ h, (-d (h ++ [true])) + (-d (h ++ [false])) = 0 := fun h => by linarith [hmean h]
    have hneg_bnd : ∀ h, |-d (h ++ [true])| ≤ B := fun h => by simpa [abs_neg] using hbound h
    have hsum_neg : ∀ h, sumInc (fun g => -d g) h = -sumInc d h := by
      intro h
      induction h using List.reverseRecOn with
      | nil => simp [sumInc]
      | append_singleton l s ih =>
        rw [sumInc_append, sumInc_append, ih]; ring
    let A : ℕ → Set (ℕ → Bool) := fun T => {ω | δ * (T : ℝ) ≤ sumInc (fun g => -d g) (histPrefix ω T)}
    have hsum : (∑' T : ℕ, μ (A T)) ≠ ⊤ := by
      let r : ℝ := Real.exp (-(δ ^ 2 / (2 * B ^ 2)))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
        have : 0 < δ ^ 2 / (2 * B ^ 2) := div_pos (pow_pos hδ 2) (by positivity)
        linarith)
      have hle : ∀ T : ℕ, μ (A T) ≤ ENNReal.ofReal (r ^ T) := by
        intro T
        have ht := fairCoin_azuma_tail_pos μ hμ (fun g => -d g) hB hδ hneg_mean hneg_bnd T
        have hpow : r ^ T = Real.exp (-(T : ℝ) * (δ ^ 2 / (2 * B ^ 2))) := by
          dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        rwa [← hpow] at ht
      have htsum_lt : (∑' T : ℕ, ENNReal.ofReal (r ^ T)) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun T => pow_nonneg hr0 T)
          (summable_geometric_of_lt_one hr0 hr1)]
        exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top htsum_lt.ne (tsum_le_tsum hle)
    have hnull := MeasureTheory.measure_limsup_atTop_eq_zero hsum
    have hset : {ω : ℕ → Bool | ∃ᶠ T : ℕ in Filter.atTop, sumInc d (histPrefix ω T) ≤ -(δ * (T : ℝ))} =
        Filter.limsup A Filter.atTop := by
      ext ω
      simp only [Set.mem_ofPred_eq, Filter.mem_limsup_iff_frequently_mem, A, hsum_neg]
      exact Filter.frequently_congr (Filter.Eventually.of_forall fun T => by constructor <;> intro h <;> linarith)
    rw [hset]; exact hnull
  -- Intersect over δ = 1/(k+1) for all k : ℕ.
  let badSet : ℕ → Set (ℕ → Bool) := fun k =>
    {ω | ∃ᶠ T : ℕ in Filter.atTop, (1 / ((k : ℝ) + 1)) * (T : ℝ) ≤ sumInc d (histPrefix ω T)} ∪
    {ω | ∃ᶠ T : ℕ in Filter.atTop, sumInc d (histPrefix ω T) ≤ -((1 / ((k : ℝ) + 1)) * (T : ℝ))}
  have hbad_null : μ (⋃ k : ℕ, badSet k) = 0 := by
    refine MeasureTheory.measure_iUnion_null (fun k => ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact MeasureTheory.measure_union_null (hupper_null _ hk) (hlower_null _ hk)
  have hcompl_sub : (⋃ k : ℕ, badSet k)ᶜ ⊆
      {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d (histPrefix ω T) / (T : ℝ))
        Filter.atTop (nhds 0)} := by
    intro ω hω
    change Filter.Tendsto (fun T : ℕ => sumInc d (histPrefix ω T) / (T : ℝ))
      Filter.atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hnot : ω ∉ badSet k := fun h => hω (Set.mem_iUnion.mpr ⟨k, h⟩)
    simp only [badSet, Set.mem_union, Set.mem_ofPred_eq, not_or, Filter.not_frequently, not_le] at hnot
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hnot.1
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hnot.2
    refine ⟨max (max N₁ N₂) 1, fun T hT => ?_⟩
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have h1 := hN₁ T (by omega)
    have h2 := hN₂ T (by omega)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hTpos, div_lt_iff₀ hTpos]
    have habs : |sumInc d (histPrefix ω T)| < (1 / ((k : ℝ) + 1)) * (T : ℝ) :=
      abs_lt.mpr ⟨h2, h1⟩
    exact lt_trans habs (mul_lt_mul_of_pos_right hk hTpos)
  have h_le : μ {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d (histPrefix ω T) / (T : ℝ))
      Filter.atTop (nhds 0)} ≤ 1 :=
    (MeasureTheory.measure_mono (Set.subset_univ _)).trans MeasureTheory.measure_univ.le
  have h_ge : (1 : ENNReal) ≤ μ {ω : ℕ → Bool |
      Filter.Tendsto (fun T : ℕ => sumInc d (histPrefix ω T) / (T : ℝ))
      Filter.atTop (nhds 0)} := by
    have h1 : μ (⋃ k : ℕ, badSet k)ᶜ = 1 := by
      have hm_freq : ∀ (P : History → ℕ → Prop),
          MeasurableSet {ω : ℕ → Bool | ∃ᶠ T : ℕ in Filter.atTop, P (histPrefix ω T) T} := by
        intro P
        have heq : {ω : ℕ → Bool | ∃ᶠ T : ℕ in Filter.atTop, P (histPrefix ω T) T} =
            ⋂ N : ℕ, ⋃ T ≥ N, {ω : ℕ → Bool | P (histPrefix ω T) T} := by
          ext ω; simp [Filter.frequently_atTop]
        rw [heq]
        exact MeasurableSet.iInter (fun N => MeasurableSet.iUnion (fun T =>
          MeasurableSet.iUnion (fun _ => measurableSet_pred_histPrefix (fun g => P g T) T)))
      have hmU : MeasurableSet (⋃ k : ℕ, badSet k) :=
        MeasurableSet.iUnion (fun k => MeasurableSet.union
          (hm_freq (fun g T => (1 / ((k : ℝ) + 1)) * (T : ℝ) ≤ sumInc d g))
          (hm_freq (fun g T => sumInc d g ≤ -((1 / ((k : ℝ) + 1)) * (T : ℝ)))))
      rw [MeasureTheory.measure_compl hmU (MeasureTheory.measure_ne_top μ _),
          MeasureTheory.measure_univ, hbad_null, tsub_zero]
    exact h1 ▸ MeasureTheory.measure_mono hcompl_sub
  exact le_antisymm h_le h_ge

/-! ### 3. Step 1: Strict positivity of consumption (`c i h > 0`) from Inada -/

lemma statePrice_pos {q : History → Bool → ℝ} (hq : ∀ h s, 0 < q h s) :
    ∀ h : History, 0 < statePrice q h
  | [] => by simp [statePrice]
  | s :: rest => by
    simp only [statePrice]
    exact mul_pos (hq [] s) (statePrice_pos (fun h' s' => hq (s :: h') s') rest)

lemma pathProb_pos {E : Economy} {r : History → ℝ} {i : Fin 3}
    (hb : ∀ h s, 0 < beliefOfBool E (r h) i s) :
    ∀ h : History, 0 < pathProb E r i h
  | [] => by simp [pathProb]
  | s :: rest => by
    simp only [pathProb]
    exact mul_pos (hb [] s) (pathProb_pos (fun h' => hb (s :: h')) rest)

lemma statePrice_append_singleton (q : History → Bool → ℝ) :
    ∀ (h : History) (s : Bool), statePrice q (h ++ [s]) = statePrice q h * q h s
  | [], s => by simp [statePrice]
  | a :: rest, s => by
    simp only [List.cons_append, statePrice]
    rw [statePrice_append_singleton (fun h' => q (a :: h')) rest s]
    ring

lemma pathProb_append_singleton (E : Economy) (r : History → ℝ) (i : Fin 3) :
    ∀ (h : History) (s : Bool),
      pathProb E r i (h ++ [s]) = pathProb E r i h * beliefOfBool E (r h) i s
  | [], s => by simp [pathProb]
  | a :: rest, s => by
    simp only [List.cons_append, pathProb]
    rw [pathProb_append_singleton E (fun h' => r (a :: h')) i rest s]
    ring

private lemma summable_single (h : History) (v : ℝ) :
    Summable (fun g : History => if g = h then v else 0) :=
  (hasSum_ite_eq h v).summable

private lemma mExp_ne : mExp ≠ 0 := by unfold mExp; omega

private lemma pow_pos_gen {x : ℝ} (hx : 0 < x) : ∀ n : ℕ, 0 < x ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ]; exact mul_pos (pow_pos_gen hx n) hx

/-- At every node in `ceEconomy abar`, every agent consumes strictly positively (`0 < c i h`). -/
theorem isConsensusEquilibrium_c_pos {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    {c : Fin 3 → History → ℝ} {q : History → Bool → ℝ} {r : History → ℝ}
    (hE : IsConsensusEquilibrium (ceEconomy abar) c q r) :
    ∀ i h, 0 < c i h := by
  have hQpos : ∀ h, 0 < statePrice q h := statePrice_pos hE.q_pos
  obtain ⟨ε, hε, hbel⟩ := ceEconomy_A3 abar ha0 ha1 hE
  have hPpos : ∀ i h, 0 < pathProb (ceEconomy abar) r i h := fun i h =>
    pathProb_pos (fun h' s => lt_trans hε (hbel h' i s)) h
  intro i h
  by_contra hnot
  push Not at hnot
  have hcz : c i h = 0 := le_antisymm hnot (hE.c_nonneg i h)
  -- Since presentValue q (c i) = presentValue q (fun _ => e i) > 0, there exists h₁ with c i h₁ > 0.
  have he_pos : 0 < (ceEconomy abar).e i := by
    fin_cases i <;> simp [ceEconomy] <;> norm_num
  have hpv_pos : 0 < presentValue q (c i) := by
    rw [hE.budget_eq i]
    unfold presentValue
    exact lt_of_lt_of_le (by simpa [statePrice] using he_pos)
      ((hE.endowment_pv_summable i).le_tsum [] (fun g _ => mul_nonneg (hQpos g).le he_pos.le))
  have hex_pos : ∃ h₁ : History, 0 < c i h₁ := by
    by_contra hall
    push Not at hall
    have hzero : presentValue q (c i) = 0 := by
      unfold presentValue
      have : ∀ g, statePrice q g * c i g = 0 := fun g => by
        have := le_antisymm (hall g) (hE.c_nonneg i g); simp [this]
      simp [this]
    linarith
  obtain ⟨h₁, hc1⟩ := hex_pos
  have hne : h ≠ h₁ := fun heq => by rw [heq] at hcz; linarith
  -- Transfer δ > 0 of budget from h₁ to h to contradict optimality (Inada slope at 0).
  let E := ceEconomy abar
  let ah : ℝ := E.β ^ h.length * pathProb E r i h
  let a1 : ℝ := E.β ^ h₁.length * pathProb E r i h₁
  have hah : 0 < ah := mul_pos (pow_pos (by norm_num [E, ceEconomy]) _) (hPpos i h)
  have ha1_pos : 0 < a1 := mul_pos (pow_pos (by norm_num [E, ceEconomy]) _) (hPpos i h₁)
  let Qh : ℝ := statePrice q h
  let Q1 : ℝ := statePrice q h₁
  have hQh : 0 < Qh := hQpos h
  have hQ1 : 0 < Q1 := hQpos h₁
  -- Choose δ small enough that (δ/Q1) ≤ c1/2 and marginal gain at h dominates marginal loss at h₁.
  let c1 := c i h₁
  let M : ℝ := a1 * (c1 / 2) ^ (-(1 / 100 : ℝ)) / Q1
  have hM : 0 < M := by positivity
  -- We need ah * (1/Qh) * (δ/Qh)^(-1/100) > 2 * M, i.e., δ < Qh * (ah / (2*M*Qh))^100.
  let δ : ℝ := min (Q1 * c1 / 2) (Qh * (ah / (2 * M * Qh)) ^ (100 : ℝ))
  have hden_pos : 0 < 2 * M * Qh := mul_pos (mul_pos (by norm_num) hM) hQh
  have hpow_d : 0 < (ah / (2 * M * Qh)) ^ (100 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos hah hden_pos) _
  have hδ : 0 < δ := lt_min (div_pos (mul_pos hQ1 hc1) (by norm_num)) (mul_pos hQh hpow_d)
  have hδ1 : δ / Q1 ≤ c1 / 2 := by
    have := min_le_left (Q1 * c1 / 2) (Qh * (ah / (2 * M * Qh)) ^ (100 : ℝ))
    rw [div_le_div_iff₀ hQ1 (by norm_num : (0 : ℝ) < 2)]
    linarith
  let c' : History → ℝ := fun g =>
    if g = h then δ / Qh else if g = h₁ then c1 - δ / Q1 else c i g
  have hc'_nn : ∀ g, 0 ≤ c' g := by
    intro g; dsimp [c']
    split_ifs with hg1 hg2
    · exact (div_pos hδ hQh).le
    · linarith
    · exact hE.c_nonneg i g
  have hdiff_cost : ∀ g, statePrice q g * c' g - statePrice q g * c i g =
      (if g = h then δ else 0) - (if g = h₁ then δ else 0) := by
    intro g; dsimp [c']
    by_cases hgh : g = h
    · subst hgh; simp [hne, hcz, Qh]; exact mul_div_cancel₀ δ (hQpos g).ne'
    · by_cases hgh1 : g = h₁
      · subst hgh1; simp [hgh, Q1, c1]; rw [mul_sub, mul_div_cancel₀ δ (hQpos g).ne']; ring
      · simp [hgh, hgh1]
  have hcost_sum : Summable (fun g => statePrice q g * c' g) := by
    have hfin : Summable (fun g => (if g = h then δ else 0) - (if g = h₁ then δ else 0)) :=
      (summable_single h δ).sub (summable_single h₁ δ)
    exact ((hE.budget_summable i).add hfin).congr (fun g => by linarith [hdiff_cost g])
  have hcost_eq : presentValue q c' = presentValue q (c i) := by
    unfold presentValue
    have hfin_eq : ∑' g, ((if g = h then δ else 0) - (if g = h₁ then δ else 0)) = 0 := by
      rw [Summable.tsum_sub (summable_single h δ) (summable_single h₁ δ),
          tsum_ite_eq, tsum_ite_eq, sub_self]
    have hrew : (fun g => statePrice q g * c' g) =
        (fun g => statePrice q g * c i g + ((if g = h then δ else 0) - (if g = h₁ then δ else 0))) := by
      funext g; linarith [hdiff_cost g]
    rw [hrew, Summable.tsum_add (hE.budget_summable i)
      ((summable_single h δ).sub (summable_single h₁ δ)),
      hfin_eq, add_zero]
  let dutil : History → ℝ := fun g =>
    E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c' g) -
    E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c i g)
  have hdutil_zero : ∀ g, g ≠ h → g ≠ h₁ → dutil g = 0 := by
    intro g hg1 hg2; simp [dutil, c', hg1, hg2]
  have hdutil_sum : Summable dutil := by
    have hsub : dutil = fun g =>
        (if g = h then dutil h else 0) + (if g = h₁ then dutil h₁ else 0) := by
      funext g
      by_cases hg1 : g = h
      · subst hg1; simp [hne]
      · by_cases hg2 : g = h₁
        · subst hg2; simp [hg1]
        · simp [hg1, hg2, hdutil_zero g hg1 hg2]
    rw [hsub]
    exact (summable_single h (dutil h)).add (summable_single h₁ (dutil h₁))
  have hutil_sum : Summable (fun g => E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c' g)) :=
    ((hE.utility_summable i).add hdutil_sum).congr (fun g => by dsimp [dutil]; ring)
  have hgain_pos : 0 < dutil h + dutil h₁ := by
    have hd_h : dutil h = ah * ((δ / Qh) ^ (99 / 100 : ℝ) / (99 / 100 : ℝ)) := by
      simp [dutil, c', hcz, ah, crraUtility, E, ceEconomy]
      rw [show (1 - 100⁻¹ : ℝ) = 99 / 100 by norm_num, Real.zero_rpow (by norm_num)]
      ring
    have hd_h1 : -(M * δ) ≤ dutil h₁ := by
      have hmvt : ∃ ξ ∈ Set.Icc (c1 - δ / Q1) c1,
          crraU (1 / 100) c1 - crraU (1 / 100) (c1 - δ / Q1) =
          ξ ^ (-(1 / 100 : ℝ)) * (δ / Q1) := by
        have hlt_c : c1 - δ / Q1 < c1 := by linarith [div_pos hδ hQ1]
        have hcont : ContinuousOn (crraU (1 / 100)) (Set.Icc (c1 - δ / Q1) c1) :=
          fun x hx => (hasDerivAt_crraU (by norm_num) (by linarith [hx.1, hδ1])).continuousAt.continuousWithinAt
        have hdiff : ∀ x ∈ Set.Ioo (c1 - δ / Q1) c1,
            HasDerivAt (crraU (1 / 100)) (x ^ (-(1 / 100 : ℝ))) x :=
          fun x hx => hasDerivAt_crraU (by norm_num) (by linarith [hx.1, hδ1])
        obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (crraU (1 / 100))
          (fun x => x ^ (-(1 / 100 : ℝ))) hlt_c hcont hdiff
        refine ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
        have hne_sub : c1 - (c1 - δ / Q1) ≠ 0 := by linarith [div_pos hδ hQ1]
        have hmul := (eq_div_iff hne_sub).mp heq
        linarith
      obtain ⟨ξ, hξ, heq⟩ := hmvt
      have hξ_ge : c1 / 2 ≤ ξ := by linarith [hξ.1, hδ1]
      have hpow_le : ξ ^ (-(1 / 100 : ℝ)) ≤ (c1 / 2) ^ (-(1 / 100 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), ← one_div, ← one_div]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) (1 / 100 : ℝ))
          (Real.rpow_le_rpow (by linarith) hξ_ge (by norm_num))
      have hd1_eq : dutil h₁ = -a1 * (crraU (1 / 100) c1 - crraU (1 / 100) (c1 - δ / Q1)) := by
        simp [dutil, c', hne.symm, a1, crraUtility, crraU, E, ceEconomy]; ring
      rw [hd1_eq, heq]
      have hmul_le : a1 * (ξ ^ (-(1 / 100 : ℝ)) * (δ / Q1)) ≤ M * δ := by
        dsimp [M]
        have : a1 * (ξ ^ (-(1 / 100 : ℝ)) * (δ / Q1)) =
            (a1 * ξ ^ (-(1 / 100 : ℝ)) / Q1) * δ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le ha1_pos.le) hQ1.le)
          hδ.le
      linarith
    -- Show dutil h > M * δ using δ ≤ Qh * (ah / (2 * M * Qh))^100.
    have hd_h_gt : M * δ < dutil h := by
      rw [hd_h]
      have hδ_hi : δ / Qh ≤ (ah / (2 * M * Qh)) ^ (100 : ℝ) := by
        have := min_le_right (Q1 * c1 / 2) (Qh * (ah / (2 * M * Qh)) ^ (100 : ℝ))
        exact (div_le_iff₀' hQh).mpr this
      have hrpow_le : (δ / Qh) ^ (1 / 100 : ℝ) ≤ ah / (2 * M * Qh) := by
        calc (δ / Qh) ^ (1 / 100 : ℝ)
            ≤ ((ah / (2 * M * Qh)) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) :=
              Real.rpow_le_rpow (div_pos hδ hQh).le hδ_hi (by norm_num)
          _ = ah / (2 * M * Qh) := by
              rw [← Real.rpow_mul (by positivity)]
              norm_num
      have hpow_split : (δ / Qh) ^ (99 / 100 : ℝ) = (δ / Qh) / (δ / Qh) ^ (1 / 100 : ℝ) := by
        have hpos_r : 0 < δ / Qh := div_pos hδ hQh
        rw [eq_div_iff (Real.rpow_pos_of_pos hpos_r _).ne', ← Real.rpow_add hpos_r]
        norm_num
      have hfrac : 2 * M * Qh / ah ≤ 1 / (δ / Qh) ^ (1 / 100 : ℝ) := by
        rw [div_le_div_iff₀ hah (Real.rpow_pos_of_pos (div_pos hδ hQh) _)]
        have := (le_div_iff₀ (by positivity : 0 < 2 * M * Qh)).mp hrpow_le
        linarith
      have hkey : 2 * M * δ ≤ ah * (δ / Qh) ^ (99 / 100 : ℝ) := by
        rw [hpow_split]
        have : ah * (δ / Qh / (δ / Qh) ^ (1 / 100 : ℝ)) =
            (ah * (δ / Qh)) * (1 / (δ / Qh) ^ (1 / 100 : ℝ)) := by ring
        rw [this]
        calc 2 * M * δ = (ah * (δ / Qh)) * (2 * M * Qh / ah) := by field_simp [hah.ne', hQh.ne']
          _ ≤ (ah * (δ / Qh)) * (1 / (δ / Qh) ^ (1 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
      have hdiv_gt : ah * (δ / Qh) ^ (99 / 100 : ℝ) ≤
          ah * ((δ / Qh) ^ (99 / 100 : ℝ) / (99 / 100 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hah.le
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 99 / 100)]
        have : 0 ≤ (δ / Qh) ^ (99 / 100 : ℝ) := (Real.rpow_pos_of_pos (div_pos hδ hQh) _).le
        linarith
      linarith [mul_pos hM hδ]
    linarith
  have hutil_gt : expectedUtility E r i (c i) < expectedUtility E r i c' := by
    unfold expectedUtility
    have hrew : (fun g => E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c' g)) =
        (fun g => E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c i g) + dutil g) := by
      funext g; dsimp [dutil]; ring
    have htsum_dutil : ∑' g, dutil g = dutil h + dutil h₁ := by
      have hsub : dutil = fun g =>
          (if g = h then dutil h else 0) + (if g = h₁ then dutil h₁ else 0) := by
        funext g
        by_cases hg1 : g = h
        · subst hg1; simp [hne]
        · by_cases hg2 : g = h₁
          · subst hg2; simp [hg1]
          · simp [hg1, hg2, hdutil_zero g hg1 hg2]
      rw [hsub, Summable.tsum_add (summable_single h (dutil h))
          (summable_single h₁ (dutil h₁)), tsum_ite_eq, tsum_ite_eq]
      simp [hne, hne.symm]
    rw [hrew, Summable.tsum_add (hE.utility_summable i) hdutil_sum, htsum_dutil]
    linarith
  have hopt := hE.optimal i c' hc'_nn hcost_sum hutil_sum (by rw [hcost_eq, hE.budget_eq i])
  linarith

/-! ### 4. Step 2: Equilibrium FOC, recursion, and `PsiM = 0` at every node -/

/-- One-step CRRA Euler / consumption-growth equation from `IsConsensusEquilibrium`. -/
theorem isConsensusEquilibrium_euler {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    {c : Fin 3 → History → ℝ} {q : History → Bool → ℝ} {r : History → ℝ}
    (hE : IsConsensusEquilibrium (ceEconomy abar) c q r)
    (i : Fin 3) (h : History) (s : Bool) :
    c i (h ++ [s]) = c i h *
      ((ceEconomy abar).β * beliefOfBool (ceEconomy abar) (r h) i s / q h s) ^ mExp := by
  let E := ceEconomy abar
  have hc_pos := isConsensusEquilibrium_c_pos ha0 ha1 hE
  obtain ⟨ε, hε, hbel⟩ := ceEconomy_A3 abar ha0 ha1 hE
  have hne : h ≠ h ++ [s] := by
    intro heq
    have := congrArg List.length heq
    simp at this
  have hQh : 0 < statePrice q h := statePrice_pos hE.q_pos h
  have hQs : 0 < q h s := hE.q_pos h s
  have hQhs : statePrice q (h ++ [s]) = statePrice q h * q h s :=
    statePrice_append_singleton q h s
  have hPh : 0 < pathProb E r i h := pathProb_pos (fun h' s' => lt_trans hε (hbel h' i s')) h
  have hPhs : pathProb E r i (h ++ [s]) = pathProb E r i h * beliefOfBool E (r h) i s :=
    pathProb_append_singleton E r i h s
  have hfoc := crra_two_node_foc (γ := 1 / 100)
    (p₁ := E.β ^ h.length * pathProb E r i h)
    (p₂ := E.β ^ (h ++ [s]).length * pathProb E r i (h ++ [s]))
    (q₁ := statePrice q h)
    (q₂ := statePrice q (h ++ [s]))
    (c₁ := c i h) (c₂ := c i (h ++ [s]))
    (by norm_num) hQh (by rw [hQhs]; positivity) (hc_pos i h) (hc_pos i (h ++ [s]))
    (fun x₁ x₂ hx₁ hx₂ hbud => by
      let c' : History → ℝ := fun g =>
        if g = h then x₁ else if g = h ++ [s] then x₂ else c i g
      have hc'_nn : ∀ g, 0 ≤ c' g := by
        intro g; dsimp [c']; split_ifs <;> first | exact hx₁ | exact hx₂ | exact hE.c_nonneg i g
      have hdiff_c : ∀ g, statePrice q g * c' g - statePrice q g * c i g =
          (if g = h then statePrice q h * (x₁ - c i h) else 0) +
          (if g = h ++ [s] then statePrice q (h ++ [s]) * (x₂ - c i (h ++ [s])) else 0) := by
        intro g; dsimp [c']
        by_cases hg1 : g = h
        · subst hg1; simp [hne]; ring
        · by_cases hg2 : g = h ++ [s]
          · subst hg2; simp [hg1]; ring
          · simp [hg1, hg2]
      have hfin_c : Summable (fun g =>
          (if g = h then statePrice q h * (x₁ - c i h) else 0) +
          (if g = h ++ [s] then statePrice q (h ++ [s]) * (x₂ - c i (h ++ [s])) else 0)) :=
        (summable_single h _).add (summable_single (h ++ [s]) _)
      have hcsum : Summable (fun g => statePrice q g * c' g) :=
        ((hE.budget_summable i).add hfin_c).congr (fun g => by linarith [hdiff_c g])
      have hcpv : presentValue q c' = presentValue q (fun _ => E.e i) := by
        rw [← hE.budget_eq i]; unfold presentValue
        have hzero : ∑' g,
            ((if g = h then statePrice q h * (x₁ - c i h) else 0) +
             (if g = h ++ [s] then statePrice q (h ++ [s]) * (x₂ - c i (h ++ [s])) else 0)) = 0 := by
          rw [Summable.tsum_add (summable_single h _) (summable_single (h ++ [s]) _),
              tsum_ite_eq, tsum_ite_eq]
          linarith
        have hrew : (fun g => statePrice q g * c' g) = (fun g => statePrice q g * c i g +
            ((if g = h then statePrice q h * (x₁ - c i h) else 0) +
             (if g = h ++ [s] then statePrice q (h ++ [s]) * (x₂ - c i (h ++ [s])) else 0))) := by
          funext g; linarith [hdiff_c g]
        rw [hrew, Summable.tsum_add (hE.budget_summable i) hfin_c, hzero, add_zero]
      let du : History → ℝ := fun g =>
        E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c' g) -
        E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c i g)
      have hdu_eq : du = fun g => (if g = h then du h else 0) + (if g = h ++ [s] then du (h ++ [s]) else 0) := by
        funext g
        by_cases hg1 : g = h
        · subst hg1; simp [hne]
        · by_cases hg2 : g = h ++ [s]
          · subst hg2; simp [hg1]
          · simp [du, c', hg1, hg2]
      have hdu_sum : Summable du := by
        rw [hdu_eq]; exact (summable_single h _).add (summable_single (h ++ [s]) _)
      have husum : Summable (fun g => E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c' g)) :=
        ((hE.utility_summable i).add hdu_sum).congr (fun g => by dsimp [du]; ring)
      have hopt := hE.optimal i c' hc'_nn hcsum husum hcpv.le
      unfold expectedUtility at hopt
      have hrew_u : (fun g => E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c' g)) =
          (fun g => E.β ^ g.length * pathProb E r i g * crraUtility E.γ (c i g) + du g) := by
        funext g; dsimp [du]; ring
      rw [hrew_u, Summable.tsum_add (hE.utility_summable i) hdu_sum, hdu_eq,
          Summable.tsum_add (summable_single h _) (summable_single (h ++ [s]) _),
          tsum_ite_eq, tsum_ite_eq] at hopt
      have hsum_le : du h + du (h ++ [s]) ≤ 0 := by linarith
      simp only [du, c', ite_true, hne.symm, ite_false] at hsum_le
      have hU : ∀ x, crraUtility E.γ x = crraU (1 / 100) x := fun _ => rfl
      simp only [hU] at hsum_le
      linarith)
  -- Simplify hfoc and raise to power mExp = 100.
  have hβ_pos : 0 < E.β := by norm_num [E, ceEconomy]
  have hfactor_pos : 0 < E.β ^ h.length * pathProb E r i h / statePrice q h :=
    div_pos (mul_pos (pow_pos hβ_pos _) hPh) hQh
  have hsim : c i h ^ (-(1 / 100 : ℝ)) =
      (E.β * beliefOfBool E (r h) i s / q h s) * c i (h ++ [s]) ^ (-(1 / 100 : ℝ)) := by
    rw [List.length_append, List.length_singleton, pow_succ, hPhs, hQhs] at hfoc
    have h1 : (E.β ^ h.length * pathProb E r i h / statePrice q h) * c i h ^ (-(1 / 100 : ℝ)) =
        (E.β ^ h.length * pathProb E r i h / statePrice q h) *
        ((E.β * beliefOfBool E (r h) i s / q h s) * c i (h ++ [s]) ^ (-(1 / 100 : ℝ))) := by
      have hl : E.β ^ h.length * pathProb E r i h * c i h ^ (-(1 / 100 : ℝ)) / statePrice q h =
          (E.β ^ h.length * pathProb E r i h / statePrice q h) * c i h ^ (-(1 / 100 : ℝ)) := by ring
      have hr : E.β ^ h.length * E.β * (pathProb E r i h * beliefOfBool E (r h) i s) *
          c i (h ++ [s]) ^ (-(1 / 100 : ℝ)) / (statePrice q h * q h s) =
          (E.β ^ h.length * pathProb E r i h / statePrice q h) *
          ((E.β * beliefOfBool E (r h) i s / q h s) * c i (h ++ [s]) ^ (-(1 / 100 : ℝ))) := by ring
      linarith
    exact mul_left_cancel₀ hfactor_pos.ne' h1
  have hrat : c i (h ++ [s]) ^ (1 / 100 : ℝ) =
      c i h ^ (1 / 100 : ℝ) * (E.β * beliefOfBool E (r h) i s / q h s) := by
    have hp1 : 0 < c i h ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos (hc_pos i h) _
    have hp2 : 0 < c i (h ++ [s]) ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos (hc_pos i (h ++ [s])) _
    rw [Real.rpow_neg (hc_pos i h).le, Real.rpow_neg (hc_pos i (h ++ [s])).le] at hsim
    have hmul := congrArg (fun x => x * (c i h ^ (1 / 100 : ℝ) * c i (h ++ [s]) ^ (1 / 100 : ℝ))) hsim
    field_simp [hp1.ne', hp2.ne'] at hmul
    rw [← mul_div_assoc, eq_div_iff hQs.ne']
    linarith
  have hpow := congrArg (fun x : ℝ => x ^ mExp) hrat
  have hlhs : (c i (h ++ [s]) ^ (1 / 100 : ℝ)) ^ mExp = c i (h ++ [s]) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hc_pos i (h ++ [s])).le]
    norm_num [mExp]
  have hrhs : (c i h ^ (1 / 100 : ℝ) * (E.β * beliefOfBool E (r h) i s / q h s)) ^ mExp =
      c i h * (E.β * beliefOfBool E (r h) i s / q h s) ^ mExp := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hc_pos i h).le]
    norm_num [mExp]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- At every node `h` in `ceEconomy abar`, `r h` solves `PsiM 100 abar (c · h) (r h) = 0`,
and lies strictly in `(1/10, 9/10)`. -/
theorem isConsensusEquilibrium_Psi_zero {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    {c : Fin 3 → History → ℝ} {q : History → Bool → ℝ} {r : History → ℝ}
    (hE : IsConsensusEquilibrium (ceEconomy abar) c q r) (h : History) :
    PsiM mExp abar (fun i => c i h) (r h) = 0 ∧ 1 / 10 < r h ∧ r h < 9 / 10 := by
  let E := ceEconomy abar
  have hc_pos := isConsensusEquilibrium_c_pos ha0 ha1 hE
  have he_sum : (∑ i : Fin 3, E.e i) = 1 := by simp [E, ceEconomy, Fin.sum_univ_three]; norm_num
  have hcsum : (∑ i : Fin 3, c i h) = 1 := (hE.market_clearing h).trans he_sum
  have hqu_pow : q h true ^ mExp =
      E.β ^ mExp * ∑ i : Fin 3, c i h * beliefOfBool E (r h) i true ^ mExp := by
    apply state_price_pow_eq (hE.q_pos h true)
    have hmk := (hE.market_clearing (h ++ [true])).trans he_sum
    rw [← hmk]
    exact Finset.sum_congr rfl (fun i _ => (isConsensusEquilibrium_euler ha0 ha1 hE i h true).symm)
  have hqd_pow : q h false ^ mExp =
      E.β ^ mExp * ∑ i : Fin 3, c i h * beliefOfBool E (r h) i false ^ mExp := by
    apply state_price_pow_eq (hE.q_pos h false)
    have hmk := (hE.market_clearing (h ++ [false])).trans he_sum
    rw [← hmk]
    exact Finset.sum_congr rfl (fun i _ => (isConsensusEquilibrium_euler ha0 ha1 hE i h false).symm)
  have hru : 0 < r h := by rw [hE.r_eq h]; exact div_pos (hE.q_pos h true) (add_pos (hE.q_pos h true) (hE.q_pos h false))
  have hrd : 0 < 1 - r h := by
    rw [hE.r_eq h, sub_pos, div_lt_one (add_pos (hE.q_pos h true) (hE.q_pos h false))]
    linarith [hE.q_pos h false]
  have hr_eq_ratio : q h true / q h false = r h / (1 - r h) := by
    rw [hE.r_eq h]
    have hsum_pos : 0 < q h true + q h false := add_pos (hE.q_pos h true) (hE.q_pos h false)
    field_simp [hsum_pos.ne', (hE.q_pos h false).ne']
    ring
  have hβ_pos : 0 < E.β := by norm_num [E, ceEconomy]
  have hbeta_ne : E.β ^ mExp ≠ 0 := pow_ne_zero mExp hβ_pos.ne'
  have hdiv_pow : (r h / (1 - r h)) ^ mExp *
      (∑ i : Fin 3, c i h * beliefOfBool E (r h) i false ^ mExp) =
      ∑ i : Fin 3, c i h * beliefOfBool E (r h) i true ^ mExp := by
    have h1 : (q h true / q h false) ^ mExp * q h false ^ mExp = q h true ^ mExp := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero mExp (hE.q_pos h false).ne')]
    rw [hr_eq_ratio, hqu_pow, hqd_pow] at h1
    have h2 : E.β ^ mExp * ((r h / (1 - r h)) ^ mExp *
        (∑ i : Fin 3, c i h * beliefOfBool E (r h) i false ^ mExp)) =
        E.β ^ mExp * (∑ i : Fin 3, c i h * beliefOfBool E (r h) i true ^ mExp) := by linarith
    exact mul_left_cancel₀ hbeta_ne h2
  have hPsi : PsiM mExp abar (fun i => c i h) (r h) = 0 := by
    have hrm : r h ^ mExp ≠ 0 := pow_ne_zero mExp hru.ne'
    have hdiv_eq : (∑ i : Fin 3, c i h * beliefOfBool E (r h) i true ^ mExp) / r h ^ mExp -
        (∑ i : Fin 3, c i h * beliefOfBool E (r h) i false ^ mExp) / (1 - r h) ^ mExp = 0 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero mExp hrd.ne')] at hdiv_pow
      field_simp [hrm, pow_ne_zero mExp hrd.ne']
      linarith
    have hrew : PsiM mExp abar (fun i => c i h) (r h) =
        (∑ i : Fin 3, c i h * beliefOfBool E (r h) i true ^ mExp) / r h ^ mExp -
        (∑ i : Fin 3, c i h * beliefOfBool E (r h) i false ^ mExp) / (1 - r h) ^ mExp := by
      unfold PsiM
      simp only [Fin.sum_univ_three, beliefOfBool, beliefU, E, ceEconomy, p1U, p2U,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ite_true, Bool.false_eq_true, ite_false]
      have h25 : (1 - (1 : ℝ)) * r h + 1 * (2 / 5) = 2 / 5 := by ring
      have h35 : (1 : ℝ) - 2 / 5 = 3 / 5 := by norm_num
      rw [h25, h35]
      simp only [div_pow]
      ring
    rw [hrew, hdiv_eq]
  have hbounds : ∀ (m : ℕ), m ≠ 0 → PsiM m abar (fun i => c i h) (r h) = 0 →
      1 / 10 < r h ∧ r h < 9 / 10 := by
    intro m hm hP
    have hanti := PsiM_strictAntiOn hm ha0 (by linarith) (fun i => (hc_pos i h).le) hcsum
    constructor
    · by_contra hle; push Not at hle
      have hpos := PsiM_one_tenth_pos hm ha0 (by linarith)
        (fun i => (hc_pos i h).le) (Or.inl (hc_pos 1 h))
      by_cases heq : r h = 1 / 10
      · rw [heq] at hP; linarith
      · have := hanti ⟨hru, by linarith⟩ ⟨by norm_num, by norm_num⟩ (lt_of_le_of_ne hle heq)
        linarith
    · by_contra hge; push Not at hge
      have hneg := PsiM_nine_tenths_neg hm ha0 (by linarith)
        (fun i => (hc_pos i h).le) (Or.inl (hc_pos 0 h))
      by_cases heq : r h = 9 / 10
      · rw [heq] at hP; linarith
      · have := hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (lt_of_le_of_ne hge (Ne.symm heq))
        linarith
  obtain ⟨hlo, hhi⟩ := hbounds mExp mExp_ne hPsi
  exact ⟨hPsi, hlo, hhi⟩

/-! ### 5. Step 3: Date-0 initial-share bounds from `IsConsensusEquilibrium` -/

/-- For any `t : ℕ`, the sum of Arrow–Debreu prices over all histories of length `t` is at most
`(18 / 100)^t` in `ceEconomy abar`. -/
lemma sum_statePrice_le_pow {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    {c : Fin 3 → History → ℝ} {q : History → Bool → ℝ} {r : History → ℝ}
    (hE : IsConsensusEquilibrium (ceEconomy abar) c q r) :
    ∀ t : ℕ, ((historiesOfLen t).map (statePrice q)).sum ≤ (18 / 100 : ℝ) ^ t
  | 0 => by simp [historiesOfLen, statePrice]
  | t + 1 => by
    have hstep : ∀ h : History, q h true + q h false ≤ 18 / 100 := by
      intro h
      let E := ceEconomy abar
      have hc_pos := isConsensusEquilibrium_c_pos ha0 ha1 hE
      have he_sum : (∑ i : Fin 3, E.e i) = 1 := by simp [E, ceEconomy, Fin.sum_univ_three]; norm_num
      have hcsum : (∑ i : Fin 3, c i h) = 1 := (hE.market_clearing h).trans he_sum
      have ⟨_, hrl, hrh⟩ := isConsensusEquilibrium_Psi_zero ha0 ha1 hE h
      have hbel_bound : ∀ (s : Bool) (i : Fin 3),
          0 ≤ beliefOfBool E (r h) i s ∧ beliefOfBool E (r h) i s ≤ 9 / 10 := by
        intro s i
        fin_cases i <;> cases s <;>
          simp [beliefOfBool, beliefU, E, ceEconomy] <;>
          constructor <;> nlinarith
      have hq_le : ∀ s : Bool, q h s ≤ (9 / 10 : ℝ) * (1 / 10) := by
        intro s
        have hpow : q h s ^ mExp =
            E.β ^ mExp * ∑ i : Fin 3, c i h * beliefOfBool E (r h) i s ^ mExp := by
          apply state_price_pow_eq (hE.q_pos h s)
          have hmk := (hE.market_clearing (h ++ [s])).trans he_sum
          rw [← hmk]
          exact Finset.sum_congr rfl (fun i _ => (isConsensusEquilibrium_euler ha0 ha1 hE i h s).symm)
        exact state_price_le_nine_tenths mExp_ne (by norm_num [E, ceEconomy])
          (fun i => (hc_pos i h).le) hcsum
          (fun i => (hbel_bound s i).1) (fun i => (hbel_bound s i).2) hpow
      exact bond_price_le_eighteen_hundredths (hq_le true) (hq_le false)
    have hsplit : ((historiesOfLen (t + 1)).map (statePrice q)).sum =
        ((historiesOfLen t).map (fun h => statePrice q h * (q h true + q h false))).sum := by
      have haux : ∀ l : List History,
          ((l.flatMap (fun h => [h ++ [true], h ++ [false]])).map (statePrice q)).sum =
          (l.map (fun h => statePrice q h * (q h true + q h false))).sum := by
        intro l; induction l with
        | nil => simp
        | cons h rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, add_zero, statePrice_append_singleton, ih]
          ring
      exact haux (historiesOfLen t)
    rw [hsplit]
    calc ((historiesOfLen t).map (fun h => statePrice q h * (q h true + q h false))).sum
        ≤ ((historiesOfLen t).map (fun h => statePrice q h * (18 / 100 : ℝ))).sum := by
          have hpw : ∀ l : List History,
              (l.map (fun h => statePrice q h * (q h true + q h false))).sum ≤
              (l.map (fun h => statePrice q h * (18 / 100 : ℝ))).sum := by
            intro l; induction l with
            | nil => simp
            | cons h rest ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (hstep h) (statePrice_pos hE.q_pos h).le) ih
          exact hpw _
      _ = ((historiesOfLen t).map (statePrice q)).sum * (18 / 100 : ℝ) := by
          have hfac : ∀ l : List History,
              (l.map (fun h => statePrice q h * (18 / 100 : ℝ))).sum =
              (l.map (statePrice q)).sum * (18 / 100 : ℝ) := by
            intro l; induction l with
            | nil => simp
            | cons h rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
          exact hfac _
      _ ≤ (18 / 100 : ℝ) ^ t * (18 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_statePrice_le_pow ha0 ha1 hE t) (by norm_num)
      _ = (18 / 100 : ℝ) ^ (t + 1) := by rw [pow_succ]

/-- Every element of `historiesOfLen t` is distinct. -/
lemma historiesOfLen_nodup : ∀ t : ℕ, (historiesOfLen t).Nodup
  | 0 => by simp [historiesOfLen]
  | t + 1 => by
    simp only [historiesOfLen]
    rw [List.nodup_flatMap]
    refine ⟨fun h _ => ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        and_true, List.nodup_nil]
      intro heq
      have := List.append_inj_right heq rfl
      simp at this
    · exact (historiesOfLen_nodup t).imp_of_mem (fun {h₁ h₂} hm1 hm2 hne => by
        show List.Disjoint [h₁ ++ [true], h₁ ++ [false]] [h₂ ++ [true], h₂ ++ [false]]
        rw [List.disjoint_left]
        intro g hg1 hg2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1 hg2
        have hlen1 := length_of_mem_historiesOfLen hm1
        have hlen2 := length_of_mem_historiesOfLen hm2
        rcases hg1 with rfl | rfl <;> rcases hg2 with heq | heq <;>
          exact hne (List.append_inj_left heq (by omega)))

/-- Total discounted state-price sum `∑' h, statePrice q h ≤ 50 / 41`. -/
lemma tsum_statePrice_le {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    {c : Fin 3 → History → ℝ} {q : History → Bool → ℝ} {r : History → ℝ}
    (hE : IsConsensusEquilibrium (ceEconomy abar) c q r) :
    (∑' h : History, statePrice q h) ≤ 50 / 41 := by
  have hQnn : ∀ h, 0 ≤ statePrice q h := fun h => (statePrice_pos hE.q_pos h).le
  have hsum_q : Summable (statePrice q) := by
    have he0 := hE.endowment_pv_summable 0
    have hpos : (ceEconomy abar).e 0 ≠ 0 := by simp [ceEconomy]
    exact (he0.mul_right ((ceEconomy abar).e 0)⁻¹).congr (fun h => by
      change statePrice q h * (ceEconomy abar).e 0 * ((ceEconomy abar).e 0)⁻¹ = statePrice q h
      field_simp [hpos])
  -- Bound every finite sum `∑ h ∈ s, statePrice q h ≤ 50 / 41` by grouping by length ≤ maxLen.
  refine hsum_q.tsum_le_of_sum_le (fun s => ?_)
  let M : ℕ := s.sup List.length
  let allUpTo : Finset History := (Finset.range (M + 1)).biUnion (fun t => (historiesOfLen t).toFinset)
  have hsub : s ⊆ allUpTo := by
    intro h hh
    refine Finset.mem_biUnion.mpr ⟨h.length, Finset.mem_range.mpr (by
      have := Finset.le_sup (f := List.length) hh; omega), ?_⟩
    exact List.mem_toFinset.mpr (by
      have : ∀ (l : History), l ∈ historiesOfLen l.length := by
        intro l
        induction l using List.reverseRecOn with
        | nil => simp [historiesOfLen]
        | append_singleton l b ih =>
          simp only [List.length_append, List.length_singleton, historiesOfLen,
            List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨l, ih, by cases b <;> simp⟩
      exact this h)
  have hbi_le : ∀ (K : ℕ),
      ∑ h ∈ (Finset.range K).biUnion (fun t => (historiesOfLen t).toFinset), statePrice q h ≤
      ∑ t ∈ Finset.range K, ∑ h ∈ (historiesOfLen t).toFinset, statePrice q h := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert (by simp)]
      have hunion_le : ∀ (s t : Finset History),
          ∑ h ∈ s ∪ t, statePrice q h ≤ ∑ h ∈ s, statePrice q h + ∑ h ∈ t, statePrice q h := by
        intro s t
        have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := statePrice q)
        have hnn : 0 ≤ ∑ h ∈ s ∩ t, statePrice q h := Finset.sum_nonneg (fun h _ => hQnn h)
        linarith
      exact (hunion_le _ _).trans (add_le_add le_rfl ih)
  calc ∑ h ∈ s, statePrice q h
      ≤ ∑ h ∈ allUpTo, statePrice q h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hQnn h)
    _ ≤ ∑ t ∈ Finset.range (M + 1), ∑ h ∈ (historiesOfLen t).toFinset, statePrice q h := hbi_le (M + 1)
    _ = ∑ t ∈ Finset.range (M + 1), ((historiesOfLen t).map (statePrice q)).sum := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        exact List.sum_toFinset (statePrice q) (historiesOfLen_nodup t)
    _ ≤ ∑ t ∈ Finset.range (M + 1), (18 / 100 : ℝ) ^ t :=
        Finset.sum_le_sum (fun t _ => sum_statePrice_le_pow ha0 ha1 hE t)
    _ ≤ ∑' t : ℕ, (18 / 100 : ℝ) ^ t :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
          (Finset.range (M + 1)) (fun t _ => by positivity)
    _ = 50 / 41 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Lemma 2 of `PROOF.md`: in every competitive equilibrium at `abar ∈ (0, 8 × 10^{-5}]`,
`x [] ≤ log(1/10000) - 1` and `z [] ≥ 2/25`. -/
theorem isConsensusEquilibrium_initial_bounds {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    {c : Fin 3 → History → ℝ} {q : History → Bool → ℝ} {r : History → ℝ}
    (hE : IsConsensusEquilibrium (ceEconomy abar) c q r) :
    Real.log (c 0 [] / c 1 []) ≤ Real.log (1 / 10000) - 1 ∧
    (2 / 25 : ℝ) ≤ (1 / 100 : ℝ) * Real.log (c 2 [] / (abar * c 1 [])) := by
  let E := ceEconomy abar
  have hc_pos := isConsensusEquilibrium_c_pos ha0 ha1 hE
  have hQnn : ∀ h, 0 ≤ statePrice q h := fun h => (statePrice_pos hE.q_pos h).le
  have hsum_q : Summable (statePrice q) := by
    have he0 := hE.endowment_pv_summable 0
    have hpos : E.e 0 ≠ 0 := by simp [E, ceEconomy]
    exact (he0.mul_right (E.e 0)⁻¹).congr (fun h => by
      change statePrice q h * E.e 0 * (E.e 0)⁻¹ = statePrice q h
      field_simp [hpos])
  have htot_le : (∑' h : History, statePrice q h) ≤ 50 / 41 :=
    tsum_statePrice_le ha0 ha1 hE
  let tailQ : ℝ := ∑' h : History, if h = [] then 0 else statePrice q h
  have hQ_split : (∑' h : History, statePrice q h) = 1 + tailQ := by
    have hrew : statePrice q = fun h =>
        (if h = [] then statePrice q [] else 0) + (if h = [] then 0 else statePrice q h) := by
      funext h; by_cases hh : h = [] <;> simp [hh]
    have hs1 : Summable (fun h : History => if h = [] then statePrice q [] else 0) :=
      summable_single [] _
    have hs2 : Summable (fun h : History => if h = [] then 0 else statePrice q h) :=
      (hsum_q.sub hs1).congr (fun h => by by_cases hh : h = [] <;> simp [hh])
    conv_lhs => rw [hrew]
    rw [Summable.tsum_add hs1 hs2, tsum_ite_eq]; simp [statePrice, tailQ]
  have htail_le : tailQ ≤ 9 / 41 := by linarith
  have hbud_i : ∀ i : Fin 3,
      let tail_i : ℝ := ∑' h : History, if h = [] then 0 else statePrice q h * c i h
      c i [] + tail_i = E.e i * (1 + tailQ) ∧ 0 ≤ tail_i ∧ tail_i ≤ tailQ := by
    intro i tail_i
    have hrew : (fun h : History => statePrice q h * c i h) = fun h =>
        (if h = [] then statePrice q [] * c i [] else 0) +
        (if h = [] then 0 else statePrice q h * c i h) := by
      funext h; by_cases hh : h = [] <;> simp [hh]
    have hs1 : Summable (fun h : History => if h = [] then statePrice q [] * c i [] else 0) :=
      summable_single [] _
    have hs2 : Summable (fun h : History => if h = [] then 0 else statePrice q h * c i h) :=
      ((hE.budget_summable i).sub hs1).congr (fun h => by by_cases hh : h = [] <;> simp [hh])
    have heq_pv : c i [] + tail_i = E.e i * (1 + tailQ) := by
      have hb := hE.budget_eq i
      unfold presentValue at hb
      rw [hrew, Summable.tsum_add hs1 hs2, tsum_ite_eq] at hb
      simp only [statePrice, one_mul] at hb
      have he_tsum : (∑' h : History, statePrice q h * E.e i) = E.e i * (∑' h : History, statePrice q h) := by
        rw [tsum_mul_right]; ring
      rw [he_tsum, hQ_split] at hb
      exact hb
    have hnn : 0 ≤ tail_i := tsum_nonneg (fun h => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hQnn h) (hE.c_nonneg i h))
    have hc_le1 : ∀ h, c i h ≤ 1 := by
      intro h
      have hmk : (∑ j : Fin 3, c j h) = 1 :=
        (hE.market_clearing h).trans (by simp [ceEconomy, Fin.sum_univ_three]; norm_num)
      have := Finset.single_le_sum (fun j _ => hE.c_nonneg j h) (Finset.mem_univ i)
      linarith
    have hle : tail_i ≤ tailQ := by
      have hsQ2 : Summable (fun h : History => if h = [] then 0 else statePrice q h) :=
        (hsum_q.sub (summable_single [] (statePrice q []))).congr (fun h => by by_cases hh : h = [] <;> simp [hh])
      exact Summable.tsum_le_tsum (fun h => by
        split_ifs
        · exact le_rfl
        · exact (mul_le_mul_of_nonneg_left (hc_le1 h) (hQnn h)).trans (by simp)) hs2 hsQ2
    exact ⟨heq_pv, hnn, hle⟩
  have hb0 := hbud_i 0
  have hb1 := hbud_i 1
  have hb2 := hbud_i 2
  have hc1_le1 : c 1 [] ≤ 1 := by
    have hmk : (∑ j : Fin 3, c j []) = 1 :=
      (hE.market_clearing []).trans (by simp [ceEconomy, Fin.sum_univ_three]; norm_num)
    have := Finset.single_le_sum (fun j _ => hE.c_nonneg j []) (Finset.mem_univ (1 : Fin 3))
    linarith
  have hres := initial_share_bounds ha0 ha1 (hc_pos 0 []) hc1_le1
    hb0.2.1 hb1.2.2 hb2.2.2 htail_le
    (by simpa [E, ceEconomy] using hb0.1)
    (by simpa [E, ceEconomy] using hb1.1)
    (by simpa [E, ceEconomy] using hb2.1)
  exact ⟨hres.2.2.2.1, hres.2.2.2.2⟩

/-! ### 6. Main theorem: `equilibriumBound_proved : EquilibriumBoundHyp` -/

/-- The absorbing exit predicate `bad xOf h`: `xOf` exceeded `log(1/10000)` at some prefix `t ≤ |h|`. -/
def badHist (xOf : History → ℝ) (h : History) : Prop :=
  ∃ t ≤ h.length, Real.log (1 / 10000) < xOf (h.take t)

lemma badHist_append (xOf : History → ℝ) (h : History) (s : Bool) :
    badHist xOf h → badHist xOf (h ++ [s]) := by
  rintro ⟨t, ht, hgt⟩
  refine ⟨t, by simp; omega, ?_⟩
  rwa [List.take_append_of_le_length ht]

/-- Recursive stopped process `stopProc bad f`: freezes at the first node where `bad` holds. -/
noncomputable def stopProc (bad : History → Prop) [DecidablePred bad] (f : History → ℝ)
    (h : History) : ℝ :=
  if bad h then
    match _hrev : h.reverse with
    | [] => f []
    | _ :: rev => if bad rev.reverse then stopProc bad f rev.reverse else f h
  else f h
termination_by h.length
decreasing_by
  have hlen : h.reverse.length = rev.length + 1 := by simp [_hrev]
  simp at hlen ⊢
  omega

lemma stopProc_of_not_bad (bad : History → Prop) [DecidablePred bad] (f : History → ℝ)
    {h : History} (hn : ¬ bad h) : stopProc bad f h = f h := by
  unfold stopProc; simp [hn]

lemma stopProc_append_of_bad (bad : History → Prop) [DecidablePred bad] (f : History → ℝ)
    {h : History} (hb : bad h) (habs : ∀ g s, bad g → bad (g ++ [s])) (s : Bool) :
    stopProc bad f (h ++ [s]) = stopProc bad f h := by
  have hbs : bad (h ++ [s]) := habs h s hb
  rw [stopProc]
  simp only [hbs, ite_true]
  split
  · rename_i hrev; simp at hrev
  · rename_i a rev hrev
    have hrev_eq : rev = h.reverse := (by simpa using hrev : s = a ∧ h.reverse = rev).2.symm
    subst hrev_eq
    simp [hb]

private lemma bad_of_take (bad : History → Prop)
    (habs : ∀ g s, bad g → bad (g ++ [s])) :
    ∀ (u : History) (k : ℕ), k ≤ u.length → bad (u.take k) → bad u := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro k hk hbk
    have : k = 0 := by simpa using hk
    subst this
    simpa using hbk
  | append_singleton u' b ihu =>
    intro k hk hbk
    by_cases heq : k = (u' ++ [b]).length
    · rwa [heq, List.take_length] at hbk
    · have hku : k ≤ u'.length := by simp at hk heq; omega
      rw [List.take_append_of_le_length hku] at hbk
      exact habs u' b (ihu k hku hbk)

lemma stopProc_ge_of_bad (bad : History → Prop) [DecidablePred bad] (f : History → ℝ)
    (habs : ∀ g s, bad g → bad (g ++ [s]))
    {B : ℝ} (hf : ∀ g, bad g → (∀ t < g.length, ¬ bad (g.take t)) → B ≤ f g) :
    ∀ h : History, bad h → B ≤ stopProc bad f h := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro hb; unfold stopProc; simp [hb]
    exact hf [] hb (fun t ht => by simp at ht)
  | append_singleton l s ih =>
    intro hb
    rw [stopProc]
    simp only [hb, ite_true]
    split
    · rename_i hrev; simp at hrev
    · rename_i a rev hrev
      have hrev_eq : rev = l.reverse := (by simpa using hrev : s = a ∧ l.reverse = rev).2.symm
      subst hrev_eq
      simp only [List.reverse_reverse]
      split_ifs with hbl
      · exact ih hbl
      · refine hf (l ++ [s]) hb (fun t ht hbt => ?_)
        have htl : t ≤ l.length := by simp at ht; omega
        rw [List.take_append_of_le_length htl] at hbt
        exact hbl (bad_of_take bad habs l t htl hbt)

private lemma equilibrium_r_gt_two_fifths {m : ℕ} (hm_ne : m ≠ 0) {abar : ℝ}
    (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    {φ : Fin 3 → ℝ} {rh : ℝ} (hφ0 : ∀ i, 0 < φ i) (hsum : (∑ i : Fin 3, φ i) = 1)
    (hφ01 : φ 0 ≤ φ 1) (hPsi : PsiM m abar φ rh = 0)
    (hrl0 : 1 / 10 < rh) (hrh : rh < 9 / 10) :
    2 / 5 < rh := by
  by_contra hle; push Not at hle
  have ha1_le_one : abar ≤ 1 := ha1.trans (by norm_num)
  have hpos : 0 < PsiM m abar φ (2 / 5) :=
    PsiM_two_fifths_pos hm_ne ha0 ha1_le_one (hφ0 1) hφ01
  have hanti : StrictAntiOn (PsiM m abar φ) (Set.Ioo 0 1) :=
    PsiM_strictAntiOn hm_ne ha0 ha1_le_one (fun i => (hφ0 i).le) hsum
  by_cases heq : rh = 2 / 5
  · rw [heq] at hPsi; linarith
  · have hrh_mem : rh ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_trans (by norm_num) hrl0, lt_trans hrh (by norm_num)⟩
    have h25_mem : (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hlt_psi := hanti hrh_mem h25_mem (lt_of_le_of_ne hle heq)
    linarith

set_option maxHeartbeats 800000 in
/-- **Proof of `EquilibriumBoundHyp`:** takes `CertificateHyp` as its premise and proves the
per-equilibrium divergence lower bound with explicit constants `η = etaConst` and
`c' = 1 / 7200000` (both independent of `ᾱ`). -/
theorem equilibriumBound_proved : EquilibriumBoundHyp := by
  intro hCert μ hμ
  have hprob : MeasureTheory.IsProbabilityMeasure μ := hμ.1
  let c' : ℝ := 1 / 7200000
  have hc'_pos : 0 < c' := by norm_num [c']
  refine ⟨etaConst, c', etaConst_pos, hc'_pos, ?_⟩
  intro abar ha0 ha1 c q r hE
  classical
  have hc_pos := isConsensusEquilibrium_c_pos ha0 ha1 hE
  let xOf : History → ℝ := fun h => Real.log (c 0 h / c 1 h)
  let zOf : History → ℝ := fun h => (1 / 100 : ℝ) * Real.log (c 2 h / (abar * c 1 h))
  let NOf : History → ℝ := fun h => xOf h - kScale * abar * Hcorr (zOf h)
  let bad : History → Prop := badHist xOf
  let sExp : ℝ := c' / abar
  have hs_pos : 0 < sExp := div_pos hc'_pos ha0
  -- Exact one-step recursions for xOf and zOf from Euler.
  have hx_step : ∀ (h : History) (s : Bool),
      xOf (h ++ [s]) - xOf h =
      100 * Real.log (beliefOfBool (ceEconomy abar) (r h) 0 s /
                      beliefOfBool (ceEconomy abar) (r h) 1 s) := by
    intro h s
    have he0 := isConsensusEquilibrium_euler ha0 ha1 hE 0 h s
    have he1 := isConsensusEquilibrium_euler ha0 ha1 hE 1 h s
    have hb0 : 0 < beliefOfBool (ceEconomy abar) (r h) 0 s := by
      obtain ⟨ε, hε, hb⟩ := ceEconomy_A3 abar ha0 ha1 hE; exact lt_trans hε (hb h 0 s)
    have hb1 : 0 < beliefOfBool (ceEconomy abar) (r h) 1 s := by
      obtain ⟨ε, hε, hb⟩ := ceEconomy_A3 abar ha0 ha1 hE; exact lt_trans hε (hb h 1 s)
    have hrec := share_ratio_log_recursion (m := mExp)
      (β := (ceEconomy abar).β) (q := q h s)
      (ci := c 0 h) (cj := c 1 h)
      (pi := beliefOfBool (ceEconomy abar) (r h) 0 s)
      (pj := beliefOfBool (ceEconomy abar) (r h) 1 s)
      (by norm_num [ceEconomy]) (hE.q_pos h s) (hc_pos 0 h) (hc_pos 1 h) hb0 hb1
    dsimp [xOf]
    rw [he0, he1]
    have hrec' := hrec
    change Real.log _ = Real.log _ + (mExp : ℝ) * Real.log _ at hrec'
    rw [hrec', show (mExp : ℝ) = 100 by norm_num [mExp]]
    ring
  have hz_step : ∀ (h : History) (s : Bool),
      zOf (h ++ [s]) - zOf h =
      -Real.log (beliefOfBool (ceEconomy abar) (r h) 1 s /
                 beliefOfBool (ceEconomy abar) (r h) 2 s) := by
    intro h s
    have he1 := isConsensusEquilibrium_euler ha0 ha1 hE 1 h s
    have he2 := isConsensusEquilibrium_euler ha0 ha1 hE 2 h s
    have hb1 : 0 < beliefOfBool (ceEconomy abar) (r h) 1 s := by
      obtain ⟨ε, hε, hb⟩ := ceEconomy_A3 abar ha0 ha1 hE; exact lt_trans hε (hb h 1 s)
    have hb2 : 0 < beliefOfBool (ceEconomy abar) (r h) 2 s := by
      obtain ⟨ε, hε, hb⟩ := ceEconomy_A3 abar ha0 ha1 hE; exact lt_trans hε (hb h 2 s)
    have hrec := share_ratio_log_recursion (m := mExp)
      (β := (ceEconomy abar).β) (q := q h s)
      (ci := c 2 h) (cj := abar * c 1 h)
      (pi := beliefOfBool (ceEconomy abar) (r h) 2 s)
      (pj := beliefOfBool (ceEconomy abar) (r h) 1 s)
      (by norm_num [ceEconomy]) (hE.q_pos h s) (hc_pos 2 h) (mul_pos ha0 (hc_pos 1 h)) hb2 hb1
    dsimp [zOf]
    rw [he2, he1]
    have hmul : abar * (c 1 h * ((ceEconomy abar).β * beliefOfBool (ceEconomy abar) (r h) 1 s / q h s) ^ mExp) =
        (abar * c 1 h) * ((ceEconomy abar).β * beliefOfBool (ceEconomy abar) (r h) 1 s / q h s) ^ mExp := by ring
    rw [hmul, hrec]
    have hlog_inv : Real.log (beliefOfBool (ceEconomy abar) (r h) 2 s /
        beliefOfBool (ceEconomy abar) (r h) 1 s) =
      -Real.log (beliefOfBool (ceEconomy abar) (r h) 1 s /
        beliefOfBool (ceEconomy abar) (r h) 2 s) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv, show (mExp : ℝ) = 100 by norm_num [mExp]]
    ring
  -- Initial bounds from Lemma 2.
  have ⟨hx0_hi, hz0_lo⟩ := isConsensusEquilibrium_initial_bounds ha0 ha1 hE
  have hnot_bad0 : ¬ bad [] := by
    rintro ⟨t, ht, hgt⟩
    have : t = 0 := by simpa using ht
    subst this; simp at hgt; dsimp [xOf] at hgt
    have hlog_inv : Real.log (1 / 10000 : ℝ) = -Real.log 10000 := by
      rw [one_div, Real.log_inv]
    linarith
  -- Local properties when ¬ bad h: v ≤ 10^{-4}, r ∈ (2/5, 9/10), drift ≤ -5 abar, |ΔN| ≤ 6000 abar.
  have hgood_node : ∀ h : History, ¬ bad h →
      2 / 5 < r h ∧ r h < 9 / 10 ∧
      (1 / 2 : ℝ) * (NOf (h ++ [true]) - NOf h) + (1 / 2 : ℝ) * (NOf (h ++ [false]) - NOf h) ≤ -5 * abar ∧
      |NOf (h ++ [true]) - NOf h| ≤ 6000 * abar ∧
      |NOf (h ++ [false]) - NOf h| ≤ 6000 * abar ∧
      |xOf (h ++ [true]) - xOf h| ≤ 800 * abar ∧
      |xOf (h ++ [false]) - xOf h| ≤ 800 * abar ∧
      |(1 / 2 : ℝ) * (xOf (h ++ [true]) - xOf h) + (1 / 2 : ℝ) * (xOf (h ++ [false]) - xOf h) +
       80 * abar * gFactor (r h)| ≤ 5528 * abar ^ 2 := by
    intro h hnb
    have hxh : xOf h ≤ Real.log (1 / 10000) := by
      by_contra hgt; push Not at hgt
      exact hnb ⟨h.length, le_rfl, by simpa using hgt⟩
    have hv_le : c 0 h / c 1 h ≤ 1 / 10000 := by
      have hexp := Real.exp_le_exp.mpr hxh
      rwa [Real.exp_log (div_pos (hc_pos 0 h) (hc_pos 1 h)), Real.exp_log (by norm_num)] at hexp
    have hc0_le_c1 : c 0 h ≤ c 1 h := by
      have := (div_le_iff₀ (hc_pos 1 h)).mp hv_le
      linarith [hc_pos 1 h]
    have ⟨hPsi, hrl0, hrh⟩ := isConsensusEquilibrium_Psi_zero ha0 ha1 hE h
    have he_sum : (∑ i : Fin 3, (ceEconomy abar).e i) = 1 := by
      simp [ceEconomy, Fin.sum_univ_three]; norm_num
    have hrl : 2 / 5 < r h :=
      equilibrium_r_gt_two_fifths (m := mExp) (by norm_num [mExp]) ha0 ha1 (fun i => hc_pos i h)
        ((hE.market_clearing h).trans he_sum) hc0_le_c1 hPsi hrl0 hrh
    have hPsi_v : PsiM 100 abar ![c 0 h / c 1 h, 1, abar * Real.exp (100 * zOf h)] (r h) = 0 := by
      have hexp_z : abar * Real.exp (100 * zOf h) = c 2 h / c 1 h := by
        dsimp [zOf]
        rw [show (100 : ℝ) * ((1 / 100 : ℝ) * Real.log (c 2 h / (abar * c 1 h))) =
            Real.log (c 2 h / (abar * c 1 h)) by ring,
            Real.exp_log (div_pos (hc_pos 2 h) (mul_pos ha0 (hc_pos 1 h)))]
        field_simp [ha0.ne', (hc_pos 1 h).ne']
      have hscale : PsiM mExp abar (fun i => c i h) (r h) =
          c 1 h * PsiM 100 abar ![c 0 h / c 1 h, 1, abar * Real.exp (100 * zOf h)] (r h) := by
        unfold PsiM
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, hexp_z, mExp]
        field_simp [(hc_pos 1 h).ne']
      rw [hscale] at hPsi
      exact (mul_eq_zero.mp hPsi).resolve_left (hc_pos 1 h).ne'
    have hJ := hCert abar (zOf h) (c 0 h / c 1 h) (r h) ha0 ha1
      (div_pos (hc_pos 0 h) (hc_pos 1 h)).le hv_le hrl hrh hPsi_v
    have hdxu_eq : xOf (h ++ [true]) - xOf h = 100 * Real.log (p1U abar (r h) / p2U abar (r h)) := by
      simpa [beliefOfBool, beliefU, ceEconomy, p1U, p2U] using hx_step h true
    have hdxd_eq : xOf (h ++ [false]) - xOf h =
        100 * Real.log ((1 - p1U abar (r h)) / (1 - p2U abar (r h))) := by
      simpa [beliefOfBool, beliefU, ceEconomy, p1U, p2U] using hx_step h false
    have hdzu_eq : zOf (h ++ [true]) - zOf h = -Real.log (p2U abar (r h) / (2 / 5)) := by
      simpa [beliefOfBool, beliefU, ceEconomy, p2U] using hz_step h true
    have hdzd_eq : zOf (h ++ [false]) - zOf h = -Real.log ((1 - p2U abar (r h)) / (3 / 5)) := by
      have h13 : (1 : ℝ) - 2 / 5 = 3 / 5 := by norm_num
      simpa [beliefOfBool, beliefU, ceEconomy, p2U, h13] using hz_step h false
    have hdxu_b : |xOf (h ++ [true]) - xOf h| ≤ 800 * abar := by
      rw [hdxu_eq]; exact dx_u_abs_bound ha0 ha1 hrl hrh
    have hdxd_b : |xOf (h ++ [false]) - xOf h| ≤ 800 * abar := by
      rw [hdxd_eq]; exact dx_d_abs_bound ha0 ha1 hrl hrh
    have hdzu_b : |zOf (h ++ [true]) - zOf h| ≤ Real.log 6 := by
      rw [hdzu_eq, abs_neg]; exact dz_u_abs_bound ha0 ha1 hrl hrh
    have hdzd_b : |zOf (h ++ [false]) - zOf h| ≤ Real.log 6 := by
      rw [hdzd_eq, abs_neg]; exact dz_d_abs_bound ha0 ha1 hrl hrh
    have hdNu_b : |NOf (h ++ [true]) - NOf h| ≤ 6000 * abar := by
      have hbnd := dN_abs_bound ha0 hdxu_b hdzu_b (z := zOf h)
      have heq : NOf (h ++ [true]) - NOf h =
          (xOf (h ++ [true]) - xOf h) -
          kScale * abar * (Hcorr (zOf h + (zOf (h ++ [true]) - zOf h)) - Hcorr (zOf h)) := by
        dsimp [NOf]; rw [add_sub_cancel]; ring
      rw [heq]; exact hbnd
    have hdNd_b : |NOf (h ++ [false]) - NOf h| ≤ 6000 * abar := by
      have hbnd := dN_abs_bound ha0 hdxd_b hdzd_b (z := zOf h)
      have heq : NOf (h ++ [false]) - NOf h =
          (xOf (h ++ [false]) - xOf h) -
          kScale * abar * (Hcorr (zOf h + (zOf (h ++ [false]) - zOf h)) - Hcorr (zOf h)) := by
        dsimp [NOf]; rw [add_sub_cancel]; ring
      rw [heq]; exact hbnd
    have hrem : |(1 / 2 : ℝ) * (xOf (h ++ [true]) - xOf h) +
                 (1 / 2 : ℝ) * (xOf (h ++ [false]) - xOf h) +
                 80 * abar * gFactor (r h)| ≤ 5528 * abar ^ 2 := by
      rw [hdxu_eq, hdxd_eq]
      have h := drift_eq_and_rem_bound ha0 ha1 hrl hrh
      convert h using 2
      ring
    have hdrift : (1 / 2 : ℝ) * (NOf (h ++ [true]) - NOf h) +
                  (1 / 2 : ℝ) * (NOf (h ++ [false]) - NOf h) ≤ -5 * abar := by
      have hrem_hi := (abs_le.mp hrem).2
      have hN_avg :
          (1 / 2 : ℝ) * (NOf (h ++ [true]) - NOf h) +
          (1 / 2 : ℝ) * (NOf (h ++ [false]) - NOf h) =
          ((1 / 2 : ℝ) * (xOf (h ++ [true]) - xOf h) +
           (1 / 2 : ℝ) * (xOf (h ++ [false]) - xOf h) + 80 * abar * gFactor (r h)) -
          80 * abar * (gFactor (r h) +
            (1 / 2 : ℝ) * (Hcorr (zOf (h ++ [true])) + Hcorr (zOf (h ++ [false]))) - Hcorr (zOf h)) := by
        dsimp [NOf, kScale]; ring
      rw [hN_avg]
      rw [show zOf (h ++ [true]) = zOf h - Real.log (p2U abar (r h) / (2 / 5)) by linarith [hdzu_eq],
          show zOf (h ++ [false]) = zOf h - Real.log ((1 - p2U abar (r h)) / (3 / 5)) by linarith [hdzd_eq]]
      nlinarith
    exact ⟨hrl, hrh, hdrift, hdNu_b, hdNd_b, hdxu_b, hdxd_b, hrem⟩
  -- Exit probability bound via the stopped exponential supermartingale M h = exp(sExp * stopProc bad NOf h).
  let Nstop : History → ℝ := stopProc bad NOf
  let Mproc : History → ℝ := fun h => Real.exp (sExp * Nstop h)
  have hexit_prob : (μ {ω : ℕ → Bool | ∃ t : ℕ, bad (histPrefix ω t)}).toReal ≤ Real.exp (-c' / abar) := by
    let B : ℝ := Real.exp (sExp * Real.log (1 / 10000))
    have hB : 0 < B := Real.exp_pos _
    have hM_bad : ∀ h, bad h → B ≤ Mproc h := by
      intro h hb
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs_pos.le)
      refine stopProc_ge_of_bad bad NOf (badHist_append xOf) (fun g hg hfirst => ?_) h hb
      have hH := Hcorr_nonpos (zOf g)
      have hx_gt : Real.log (1 / 10000) ≤ xOf g := by
        obtain ⟨t, ht, hgt⟩ := hg
        by_cases heq : t = g.length
        · rw [heq, List.take_length] at hgt; exact hgt.le
        · have htl : t < g.length := lt_of_le_of_ne ht heq
          exfalso
          exact hfirst t htl ⟨t, by simp [Nat.min_eq_left ht], by
            have : (g.take t).take t = g.take t := by simp
            rwa [this]⟩
      dsimp [NOf, kScale]; nlinarith
    have hsub : ∀ h, (1 / 2 : ℝ) * Mproc (h ++ [true]) + (1 / 2 : ℝ) * Mproc (h ++ [false]) ≤ Mproc h := by
      intro h
      by_cases hb : bad h
      · have h1 : Nstop (h ++ [true]) = Nstop h :=
          stopProc_append_of_bad bad NOf hb (badHist_append xOf) true
        have h2 : Nstop (h ++ [false]) = Nstop h :=
          stopProc_append_of_bad bad NOf hb (badHist_append xOf) false
        dsimp [Mproc]; rw [h1, h2]; linarith
      · obtain ⟨_, _, hdrift, hbu, hbd, _, _, _⟩ := hgood_node h hb
        have hstep_eq : ∀ s : Bool, Nstop (h ++ [s]) = NOf h + (NOf (h ++ [s]) - NOf h) := by
          intro s
          by_cases hbs : bad (h ++ [s])
          · dsimp [Nstop]; rw [stopProc]; simp only [hbs, ite_true]
            split
            · rename_i hrev; simp at hrev
            · rename_i a rev hrev
              have hrev_eq : rev = h.reverse := (by simpa using hrev : s = a ∧ h.reverse = rev).2.symm
              subst hrev_eq
              simp only [List.reverse_reverse, hb, ite_false]; ring
          · dsimp [Nstop]; rw [stopProc_of_not_bad bad NOf hbs]; ring
        have hNh : Nstop h = NOf h := stopProc_of_not_bad bad NOf hb
        dsimp [Mproc]
        rw [hstep_eq true, hstep_eq false, hNh, mul_add, mul_add, Real.exp_add, Real.exp_add]
        have hmgf := mgf_step_le_one ha0 hdrift hbu hbd
        calc (1 / 2 : ℝ) * (Real.exp (sExp * NOf h) * Real.exp (sExp * (NOf (h ++ [true]) - NOf h))) +
             (1 / 2 : ℝ) * (Real.exp (sExp * NOf h) * Real.exp (sExp * (NOf (h ++ [false]) - NOf h)))
            = ((1 / 2 : ℝ) * Real.exp (sExp * (NOf (h ++ [true]) - NOf h)) +
               (1 / 2 : ℝ) * Real.exp (sExp * (NOf (h ++ [false]) - NOf h))) *
              Real.exp (sExp * NOf h) := by ring
          _ ≤ 1 * Real.exp (sExp * NOf h) := mul_le_mul_of_nonneg_right hmgf (Real.exp_pos _).le
          _ = Real.exp (sExp * NOf h) := one_mul _
    have hraw := fairCoin_exit_prob_le μ hμ Mproc bad hB (fun _ => (Real.exp_pos _).le) hM_bad
      (badHist_append xOf) hsub
    have hratio : Mproc [] / B ≤ Real.exp (-c' / abar) := by
      have hN0 : Nstop [] = xOf [] := by
        dsimp [Nstop]
        rw [stopProc_of_not_bad bad NOf hnot_bad0]
        have hH0 : Hcorr (zOf []) = 0 := Hcorr_eq_zero_of_ge hz0_lo
        simp [NOf, hH0]
      dsimp [Mproc, B]; rw [hN0, ← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have : sExp * xOf [] - sExp * Real.log (1 / 10000) ≤ -sExp := by nlinarith
      have hneg : -sExp = -c' / abar := by dsimp [sExp]; ring
      linarith
    exact hraw.trans hratio
  -- Stopped martingale differences for NOf and xOf.
  let d1 : History → ℝ := fun g =>
    match g.reverse with
    | [] => 0
    | s :: rev =>
      let h := rev.reverse
      if bad h then 0
      else (NOf (h ++ [s]) - NOf h) -
           ((1 / 2 : ℝ) * (NOf (h ++ [true]) - NOf h) + (1 / 2 : ℝ) * (NOf (h ++ [false]) - NOf h))
  let d2 : History → ℝ := fun g =>
    match g.reverse with
    | [] => 0
    | s :: rev =>
      let h := rev.reverse
      if bad h then 0
      else (xOf (h ++ [s]) - xOf h) -
           ((1 / 2 : ℝ) * (xOf (h ++ [true]) - xOf h) + (1 / 2 : ℝ) * (xOf (h ++ [false]) - xOf h))
  have hd1_mean : ∀ h, d1 (h ++ [true]) + d1 (h ++ [false]) = 0 := by
    intro h; dsimp [d1]; simp only [List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_reverse]
    split_ifs <;> ring
  have hd2_mean : ∀ h, d2 (h ++ [true]) + d2 (h ++ [false]) = 0 := by
    intro h; dsimp [d2]; simp only [List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_reverse]
    split_ifs <;> ring
  have hd1_bnd : ∀ h, |d1 (h ++ [true])| ≤ 12000 * abar := by
    intro h; dsimp [d1]; simp only [List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_reverse]
    split_ifs with hb
    · simp; linarith
    · obtain ⟨_, _, _, hbu, hbd, _, _, _⟩ := hgood_node h hb
      have heq : (NOf (h ++ [true]) - NOf h) -
          ((1 / 2 : ℝ) * (NOf (h ++ [true]) - NOf h) + (1 / 2 : ℝ) * (NOf (h ++ [false]) - NOf h)) =
          (1 / 2 : ℝ) * ((NOf (h ++ [true]) - NOf h) - (NOf (h ++ [false]) - NOf h)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_sub (NOf (h ++ [true]) - NOf h) (NOf (h ++ [false]) - NOf h)]
  have hd2_bnd : ∀ h, |d2 (h ++ [true])| ≤ 1600 * abar := by
    intro h; dsimp [d2]; simp only [List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_reverse]
    split_ifs with hb
    · simp; linarith
    · obtain ⟨_, _, _, _, _, hxu, hxd, _⟩ := hgood_node h hb
      have heq : (xOf (h ++ [true]) - xOf h) -
          ((1 / 2 : ℝ) * (xOf (h ++ [true]) - xOf h) + (1 / 2 : ℝ) * (xOf (h ++ [false]) - xOf h)) =
          (1 / 2 : ℝ) * ((xOf (h ++ [true]) - xOf h) - (xOf (h ++ [false]) - xOf h)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_sub (xOf (h ++ [true]) - xOf h) (xOf (h ++ [false]) - xOf h)]
  have hslln1 := fairCoin_azuma_tendsto_zero μ hμ d1 (by linarith : 0 < 12000 * abar) hd1_mean hd1_bnd
  have hslln2 := fairCoin_azuma_tendsto_zero μ hμ d2 (by linarith : 0 < 1600 * abar) hd2_mean hd2_bnd
  -- Combine {∀ t, ¬ bad (histPrefix ω t)} ∩ {S₁/T → 0} ∩ {S₂/T → 0}.
  let good : Set (ℕ → Bool) :=
    {ω | ∀ t : ℕ, ¬ bad (histPrefix ω t)} ∩
    {ω | Filter.Tendsto (fun T : ℕ => sumInc d1 (histPrefix ω T) / (T : ℝ)) Filter.atTop (nhds 0)} ∩
    {ω | Filter.Tendsto (fun T : ℕ => sumInc d2 (histPrefix ω T) / (T : ℝ)) Filter.atTop (nhds 0)}
  have hgood_sub : good ⊆ {ω : ℕ → Bool | etaConst ≤ dBarLower r ω} := by
    intro ω ⟨⟨hnb_all, ht1⟩, ht2⟩
    -- On good, prove ∀ ε > 0, eventually (1/T) ∑ klHalf (r (histPrefix ω t)) ≥ etaConst - ε.
    change etaConst ≤ Filter.liminf (fun T : ℕ =>
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t))) Filter.atTop
    -- First show `∀ t, NOf (histPrefix ω t) - NOf [] ≤ -5 * abar * t + sumInc d1 (histPrefix ω t)`.
    have hN_tel : ∀ T : ℕ,
        NOf (histPrefix ω T) - NOf [] ≤ -5 * abar * (T : ℝ) + sumInc d1 (histPrefix ω T) := by
      intro T
      induction T with
      | zero => simp [histPrefix, sumInc]
      | succ T ih =>
        have hpref : histPrefix ω (T + 1) = histPrefix ω T ++ [ω T] := by
          simp [histPrefix, List.range_succ]
        rw [hpref, sumInc_append]
        have hnbT := hnb_all T
        obtain ⟨_, _, hdrift, _, _, _, _, _⟩ := hgood_node (histPrefix ω T) hnbT
        have hd1_eq : d1 (histPrefix ω T ++ [ω T]) =
            (NOf (histPrefix ω T ++ [ω T]) - NOf (histPrefix ω T)) -
            ((1 / 2 : ℝ) * (NOf (histPrefix ω T ++ [true]) - NOf (histPrefix ω T)) +
             (1 / 2 : ℝ) * (NOf (histPrefix ω T ++ [false]) - NOf (histPrefix ω T))) := by
          dsimp [d1]; simp [hnbT]
        rw [hd1_eq]; push_cast; linarith
    -- Next show `∀ T, 80*abar*∑ gFactor r_t ≥ -(xOf_T - xOf_0) - 5528*abar^2*T + sumInc d2_T`.
    have hx_tel : ∀ T : ℕ,
        80 * abar * (∑ t ∈ Finset.range T, gFactor (r (histPrefix ω t))) ≥
        -(xOf (histPrefix ω T) - xOf []) - 5528 * abar ^ 2 * (T : ℝ) + sumInc d2 (histPrefix ω T) := by
      intro T
      induction T with
      | zero => simp [histPrefix, sumInc]
      | succ T ih =>
        have hpref : histPrefix ω (T + 1) = histPrefix ω T ++ [ω T] := by
          simp [histPrefix, List.range_succ]
        rw [hpref, sumInc_append, Finset.sum_range_succ]
        have hnbT := hnb_all T
        obtain ⟨_, _, _, _, _, _, _, hrem⟩ := hgood_node (histPrefix ω T) hnbT
        have hd2_eq : d2 (histPrefix ω T ++ [ω T]) =
            (xOf (histPrefix ω T ++ [ω T]) - xOf (histPrefix ω T)) -
            ((1 / 2 : ℝ) * (xOf (histPrefix ω T ++ [true]) - xOf (histPrefix ω T)) +
             (1 / 2 : ℝ) * (xOf (histPrefix ω T ++ [false]) - xOf (histPrefix ω T))) := by
          dsimp [d2]; simp [hnbT]
        have hrem_lo := (abs_le.mp hrem).1
        rw [hd2_eq]; push_cast; linarith
    -- Combine: for every T > 0, (1/T) ∑ gFactor ≥ 1/32 - (S1_T - S2_T)/(80*abar*T).
    have hg_avg : ∀ T : ℕ, 0 < T →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gFactor (r (histPrefix ω t)) ≥
        (1 / 32 : ℝ) - (sumInc d1 (histPrefix ω T) / (T : ℝ) -
                        sumInc d2 (histPrefix ω T) / (T : ℝ)) / (80 * abar) := by
      intro T hT
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hH0 : Hcorr (zOf []) = 0 := Hcorr_eq_zero_of_ge hz0_lo
      have hN0_eq : NOf [] = xOf [] := by simp [NOf, hH0]
      have hx_le_N : xOf (histPrefix ω T) ≤ NOf (histPrefix ω T) := by
        have := Hcorr_nonpos (zOf (histPrefix ω T)); dsimp [NOf, kScale]; nlinarith
      have h1 := hN_tel T
      have h2 := hx_tel T
      have h5528 : 5528 * abar ^ 2 ≤ (5 / 2 : ℝ) * abar := by nlinarith
      have hmul : (5 / 2 : ℝ) * abar * (T : ℝ) - sumInc d1 (histPrefix ω T) +
                  sumInc d2 (histPrefix ω T) ≤
                  80 * abar * ∑ t ∈ Finset.range T, gFactor (r (histPrefix ω t)) := by
        nlinarith [hN0_eq, hx_le_N]
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 80 * abar * T)
      field_simp [ha0.ne', hTpos.ne'] at hdiv ⊢
      linarith
    -- Apply liminf_le_of_eventually: eventually for any ε > 0, avg(klHalf) ≥ etaConst - ε.
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hev : ∀ᶠ T : ℕ in Filter.atTop,
        etaConst - ε ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t)) := by
      let δ : ℝ := min (1 / 64) (ε * (80 * abar))
      -- Use tendency of `(S1 - S2)/(80*abar*T) → 0`.
      have hdiff_lim : Filter.Tendsto
          (fun T : ℕ => (sumInc d1 (histPrefix ω T) / (T : ℝ) -
                         sumInc d2 (histPrefix ω T) / (T : ℝ)) / (80 * abar))
          Filter.atTop (nhds 0) := by
        have h := (ht1.sub ht2).div_const (80 * abar)
        simpa using h
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hdiff_lim
        (min (1 / 64) ε) (lt_min (by norm_num) hε)
      refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun T hT => ?_⟩
      have hTpos : 0 < T := by omega
      have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
      have herr : (sumInc d1 (histPrefix ω T) / (T : ℝ) -
                   sumInc d2 (histPrefix ω T) / (T : ℝ)) / (80 * abar) < min (1 / 64) ε := by
        have hdist := hN₀ T (by omega)
        rw [Real.dist_eq, sub_zero] at hdist
        exact (abs_lt.mp hdist).2
      have hgl : (1 / 32 : ℝ) - min (1 / 64) ε ≤
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gFactor (r (histPrefix ω t)) := by
        linarith [hg_avg T hTpos]
      have hkl_ge : ∀ t : ℕ, 2 * (1 / 2 - r (histPrefix ω t)) ^ 2 ≤
          klHalf (r (histPrefix ω t)) := fun t => by
        have ⟨_, hrl, hrh⟩ := isConsensusEquilibrium_Psi_zero ha0 ha1 hE (histPrefix ω t)
        exact klHalfDyn_ge_pinsker (by linarith) (by linarith)
      have hgbar_le : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gFactor (r (histPrefix ω t)) ≤
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)|) / (9 / 100) := by
        have hsum_le : ∑ t ∈ Finset.range T, gFactor (r (histPrefix ω t)) ≤
            ∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)| / (9 / 100) :=
          Finset.sum_le_sum (fun t _ => by
            have ⟨_, hrl, hrh⟩ := isConsensusEquilibrium_Psi_zero ha0 ha1 hE (histPrefix ω t)
            exact gFactor_le_abs_div hrl hrh)
        rw [← Finset.sum_div] at hsum_le
        calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, gFactor (r (histPrefix ω t))
            ≤ (1 / (T : ℝ)) * ((∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)|) / (9 / 100)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)|) / (9 / 100) := by ring
      have habs_avg : (9 / 100 : ℝ) * ((1 / 32 : ℝ) - min (1 / 64) ε) ≤
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)| := by
        have := hgl.trans hgbar_le
        linarith
      have hsq_avg := avg_sq_le_avg_of_sq (fun t => |1 / 2 - r (histPrefix ω t)|) hTpos
      have hkl_avg : 2 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)|) ^ 2 ≤
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t)) := by
        have hsum_kl : 2 * ∑ t ∈ Finset.range T, (|1 / 2 - r (histPrefix ω t)|) ^ 2 ≤
            ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun t _ => by simpa [sq_abs] using hkl_ge t)
        calc 2 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)|) ^ 2
            ≤ 2 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (|1 / 2 - r (histPrefix ω t)|) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_avg (by norm_num)
          _ = (1 / (T : ℝ)) * (2 * ∑ t ∈ Finset.range T, (|1 / 2 - r (histPrefix ω t)|) ^ 2) := by ring
          _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t)) :=
              mul_le_mul_of_nonneg_left hsum_kl (by positivity)
      have hlhs_sq : etaConst - ε ≤ 2 * ((9 / 100 : ℝ) * ((1 / 32 : ℝ) - min (1 / 64) ε)) ^ 2 := by
        have hm1 : min (1 / 64 : ℝ) ε ≤ ε := min_le_right _ _
        have hm2 : min (1 / 64 : ℝ) ε ≤ 1 / 64 := min_le_left _ _
        have hm0 : 0 ≤ min (1 / 64 : ℝ) ε := le_min (by norm_num) hε.le
        dsimp [etaConst]
        nlinarith
      have hpos_m : 0 ≤ (9 / 100 : ℝ) * ((1 / 32 : ℝ) - min (1 / 64 : ℝ) ε) := by
        have hm2 : min (1 / 64 : ℝ) ε ≤ 1 / 64 := min_le_left _ _
        linarith
      have hsq_mono : ((9 / 100 : ℝ) * ((1 / 32 : ℝ) - min (1 / 64) ε)) ^ 2 ≤
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |1 / 2 - r (histPrefix ω t)|) ^ 2 :=
        pow_le_pow_left₀ hpos_m habs_avg 2
      linarith
    have hkl_le_log5 : ∀ T : ℕ,
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t)) ≤ Real.log 5 := by
      intro T
      by_cases hT : T = 0
      · simp [hT]; exact Real.log_nonneg (by norm_num)
      · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
        have hterm : ∀ t : ℕ, klHalf (r (histPrefix ω t)) ≤ Real.log 5 := by
          intro t
          have ⟨_, hrl, hrh⟩ := isConsensusEquilibrium_Psi_zero ha0 ha1 hE (histPrefix ω t)
          unfold klHalf
          have h1 : Real.log ((1 / 2 : ℝ) / r (histPrefix ω t)) ≤ Real.log 5 :=
            Real.log_le_log (div_pos (by norm_num) (by linarith)) (by rw [div_le_iff₀ (by linarith)]; linarith)
          have h2 : Real.log ((1 / 2 : ℝ) / (1 - r (histPrefix ω t))) ≤ Real.log 5 :=
            Real.log_le_log (div_pos (by norm_num) (by linarith)) (by rw [div_le_iff₀ (by linarith)]; linarith)
          linarith
        calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t))
            ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, Real.log 5 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => hterm t)) (by positivity)
          _ = Real.log 5 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp [hTpos.ne']
    have hbdd_up : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun T : ℕ => (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t))) :=
      ⟨Real.log 5, Filter.eventually_map.mpr (Filter.Eventually.of_forall hkl_le_log5)⟩
    have hlim_ge : etaConst - ε ≤ Filter.liminf (fun T : ℕ =>
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, klHalf (r (histPrefix ω t))) Filter.atTop :=
      Filter.le_liminf_of_le hbdd_up.isCoboundedUnder_ge hev
    linarith
  -- Measure lower bound: μ good ≥ 1 - exp(-c'/abar).
  have hmeas_good : 1 - Real.exp (-c' / abar) ≤ (μ good).toReal := by
    have hcompl_eq : goodᶜ =
        {ω : ℕ → Bool | ∃ t : ℕ, bad (histPrefix ω t)} ∪
        {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d1 (histPrefix ω T) / (T : ℝ))
          Filter.atTop (nhds 0)}ᶜ ∪
        {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d2 (histPrefix ω T) / (T : ℝ))
          Filter.atTop (nhds 0)}ᶜ := by
      ext ω; simp [good, not_forall]
    have hnull1 : μ {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d1 (histPrefix ω T) / (T : ℝ))
        Filter.atTop (nhds 0)}ᶜ = 0 := by
      have hm1 : MeasurableSet {ω : ℕ → Bool |
          Filter.Tendsto (fun T : ℕ => sumInc d1 (histPrefix ω T) / (T : ℝ))
          Filter.atTop (nhds 0)} := by
        have heq : {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d1 (histPrefix ω T) / (T : ℝ))
            Filter.atTop (nhds 0)} =
            ⋂ k : ℕ, ⋃ N : ℕ, ⋂ T ≥ N, {ω | |sumInc d1 (histPrefix ω T) / (T : ℝ)| < 1 / ((k : ℝ) + 1)} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
            Real.dist_eq, sub_zero]
          constructor
          · intro h k
            obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
            exact ⟨N, fun T hT => hN T hT⟩
          · intro h ε hε
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
            obtain ⟨N, hN⟩ := h k
            exact ⟨N, fun T hT => lt_trans (hN T hT) hk⟩
        rw [heq]
        exact MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun _ =>
          MeasurableSet.iInter (fun T => MeasurableSet.iInter (fun _ =>
            measurableSet_pred_histPrefix (fun g => |sumInc d1 g / (T : ℝ)| < 1 / ((k : ℝ) + 1)) T))))
      rw [MeasureTheory.measure_compl hm1 (MeasureTheory.measure_ne_top μ _),
          MeasureTheory.measure_univ, hslln1, tsub_self]
    have hnull2 : μ {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d2 (histPrefix ω T) / (T : ℝ))
        Filter.atTop (nhds 0)}ᶜ = 0 := by
      have hm2 : MeasurableSet {ω : ℕ → Bool |
          Filter.Tendsto (fun T : ℕ => sumInc d2 (histPrefix ω T) / (T : ℝ))
          Filter.atTop (nhds 0)} := by
        have heq : {ω : ℕ → Bool | Filter.Tendsto (fun T : ℕ => sumInc d2 (histPrefix ω T) / (T : ℝ))
            Filter.atTop (nhds 0)} =
            ⋂ k : ℕ, ⋃ N : ℕ, ⋂ T ≥ N, {ω | |sumInc d2 (histPrefix ω T) / (T : ℝ)| < 1 / ((k : ℝ) + 1)} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
            Real.dist_eq, sub_zero]
          constructor
          · intro h k
            obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
            exact ⟨N, fun T hT => hN T hT⟩
          · intro h ε hε
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
            obtain ⟨N, hN⟩ := h k
            exact ⟨N, fun T hT => lt_trans (hN T hT) hk⟩
        rw [heq]
        exact MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun _ =>
          MeasurableSet.iInter (fun T => MeasurableSet.iInter (fun _ =>
            measurableSet_pred_histPrefix (fun g => |sumInc d2 g / (T : ℝ)| < 1 / ((k : ℝ) + 1)) T))))
      rw [MeasureTheory.measure_compl hm2 (MeasureTheory.measure_ne_top μ _),
          MeasureTheory.measure_univ, hslln2, tsub_self]
    have hcompl_le : μ goodᶜ ≤ ENNReal.ofReal (Real.exp (-c' / abar)) := by
      rw [hcompl_eq]
      calc μ ({ω | ∃ t, bad (histPrefix ω t)} ∪ _ ∪ _)
          ≤ μ ({ω | ∃ t, bad (histPrefix ω t)} ∪ _) + μ _ := MeasureTheory.measure_union_le _ _
        _ ≤ (μ {ω | ∃ t, bad (histPrefix ω t)} + μ _) + μ _ :=
            add_le_add_left (MeasureTheory.measure_union_le _ _) _
        _ = μ {ω | ∃ t, bad (histPrefix ω t)} := by simp only [hnull1, hnull2, add_zero]
        _ ≤ ENNReal.ofReal (Real.exp (-c' / abar)) := by
            rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ _)]
            exact ENNReal.ofReal_le_ofReal hexit_prob
    have hcov := MeasureTheory.measure_union_le (μ := μ) good goodᶜ
    rw [Set.union_compl_self, MeasureTheory.measure_univ] at hcov
    have hreal : (1 : ℝ) ≤ (μ good).toReal + (μ goodᶜ).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨MeasureTheory.measure_ne_top μ _, MeasureTheory.measure_ne_top μ _⟩) hcov
      rwa [ENNReal.toReal_one, ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _)
        (MeasureTheory.measure_ne_top μ _)] at this
    have hc_real : (μ goodᶜ).toReal ≤ Real.exp (-c' / abar) :=
      ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hcompl_le
    linarith
  have hmono : (μ good).toReal ≤ (μ {ω : ℕ → Bool | etaConst ≤ dBarLower r ω}).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_mono hgood_sub)
  linarith

end DindoMassariLowRRA
