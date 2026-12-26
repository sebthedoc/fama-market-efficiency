import Mathlib

/-!
Grossman and Stiglitz (1980), Conjecture 6, in the economy of Section I: traders identical beforehand, no noise.

"In the limit, when there is no noise, prices convey all information, and there is no incentive to purchase
information. Hence, the only possible equilibrium is one with no information. But if everyone is uninformed,
it clearly pays some individual to become informed. Thus, there does not exist a competitive equilibrium."

Part 1 (general): at a positive cost no equilibrium has a positive share informed; an equilibrium exists
exactly if at some price nobody gains by buying; if at the only such price the information is worth something,
there is no equilibrium at small cost.
Part 2 (example, strictly concave utility): a market in which the price conveys nothing and an equilibrium with
nobody informed exists at every positive cost.
-/

open Finset

namespace GS6

/-! ## Part 1 -/

/-- A market: finitely many states with probabilities `μ`, a signal `θ` that can be bought at cost `c`, a risky
payoff `u`, a common utility `U`, the same endowment `m` (safe) and `xb` (risky) for all, supply `S` per head. -/
structure Market (Ω Θ : Type) [Fintype Ω] where
  μ : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ μ ω
  total : ∑ ω, μ ω = 1
  θ : Ω → Θ
  u : Ω → ℝ
  U : ℝ → ℝ
  mono : StrictMono U
  cont : Continuous U
  m : ℝ
  xb : ℝ
  S : ℝ

variable {Ω Θ : Type} [Fintype Ω] (M : Market Ω Θ)

/-- Expected utility of a buyer: price `P θ`, demand `dI θ`. -/
noncomputable def EUI (c : ℝ) (P dI : Θ → ℝ) : ℝ :=
  ∑ ω, M.μ ω * M.U (M.m + P (M.θ ω) * M.xb - c + dI (M.θ ω) * (M.u ω - P (M.θ ω)))

/-- Expected utility of a trader who has not bought: the demand `g` depends on the price only. -/
noncomputable def EUU (P : Θ → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ ω, M.μ ω * M.U (M.m + P (M.θ ω) * M.xb + g (P (M.θ ω)) * (M.u ω - P (M.θ ω)))

/-- Overall rational expectations equilibrium with a share `lam` of buyers. With nobody informed the price does
not depend on the signal (their (10b)). -/
structure Equilibrium (c lam : ℝ) (P dI : Θ → ℝ) (dU : ℝ → ℝ) : Prop where
  share : lam ∈ Set.Icc (0:ℝ) 1
  clears : ∀ t, lam * dI t + (1 - lam) * dU (P t) = M.S
  uninformed_best : ∀ g, EUU M P g ≤ EUU M P dU
  informed_best : 0 < lam → ∀ d, EUI M c P d ≤ EUI M c P dI
  stay_buyer : 0 < lam → EUU M P dU ≤ EUI M c P dI
  stay_out : lam < 1 → ∀ d, EUI M c P d ≤ EUU M P dU
  nobody : lam = 0 → ∃ p0, ∀ t, P t = p0

/-- **There is no incentive to purchase information.** With a positive share of buyers and no noise, market
clearing makes the buyers' demand a function of the price; a trader who has not bought can copy it and is
strictly better off. Whatever the price reveals. -/
theorem copy_is_better {c lam : ℝ} (hc : 0 < c) (hl : 0 < lam) (P dI : Θ → ℝ) (dU : ℝ → ℝ)
    (clear : ∀ t, lam * dI t + (1 - lam) * dU (P t) = M.S) : ∃ g, EUI M c P dI < EUU M P g := by
  refine ⟨fun p => (M.S - (1 - lam) * dU p) / lam, ?_⟩
  have copy : ∀ t, (M.S - (1 - lam) * dU (P t)) / lam = dI t := fun t => by
    rw [div_eq_iff hl.ne']; linear_combination -(clear t)
  obtain ⟨ω0, h0⟩ : ∃ ω, 0 < M.μ ω := by
    by_contra h
    push Not at h
    have : ∑ ω, M.μ ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (M.nonneg ω)
    rw [M.total] at this; exact one_ne_zero this
  unfold EUI EUU
  simp only [copy]
  refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (M.mono.monotone (by linarith)) (M.nonneg ω))
    ⟨ω0, Finset.mem_univ _, mul_lt_mul_of_pos_left (M.mono (by linarith)) h0⟩

/-- **The only possible equilibrium is one with no information.** -/
theorem only_nobody {c lam : ℝ} (hc : 0 < c) {P dI : Θ → ℝ} {dU : ℝ → ℝ}
    (e : Equilibrium M c lam P dI dU) : lam = 0 := by
  by_contra h
  have hl : 0 < lam := lt_of_le_of_ne e.share.1 (Ne.symm h)
  obtain ⟨g, lt⟩ := copy_is_better M hc hl P dI dU e.clears
  exact absurd ((e.uninformed_best g).trans (e.stay_buyer hl)) (not_le.mpr lt)

/-- The uninformed market at price `p0`: a best demand `g0` that clears, and nobody gains by buying. -/
def Quiet (c p0 : ℝ) (g0 : ℝ → ℝ) : Prop :=
  g0 p0 = M.S ∧ (∀ g, EUU M (fun _ => p0) g ≤ EUU M (fun _ => p0) g0)
    ∧ ∀ d, EUI M c (fun _ => p0) d ≤ EUU M (fun _ => p0) g0

/-- **When the whole sentence holds.** An equilibrium exists exactly if at some price nobody gains by buying. -/
theorem exists_iff {c : ℝ} (hc : 0 < c) :
    (∃ lam P dI dU, Equilibrium M c lam P dI dU) ↔ ∃ p0 g0, Quiet M c p0 g0 := by
  constructor
  · rintro ⟨lam, P, dI, dU, e⟩
    have z := only_nobody M hc e
    obtain ⟨p0, hp⟩ := e.nobody z
    have P0 : P = fun _ => p0 := funext hp
    refine ⟨p0, dU, ?_, ?_, ?_⟩
    · have := e.clears (M.θ (Classical.choice (show Nonempty Ω from ?_)))
      · rw [z, hp] at this; simpa using this
      · by_contra h
        rw [not_nonempty_iff] at h
        have := M.total
        rw [Finset.univ_eq_empty, Finset.sum_empty] at this
        exact zero_ne_one this
    · intro g; rw [← P0]; exact e.uninformed_best g
    · intro d; rw [← P0]; exact e.stay_out (by rw [z]; exact one_pos) d
  · rintro ⟨p0, g0, h1, h2, h3⟩
    refine ⟨0, fun _ => p0, fun _ => 0, g0, ⟨⟨le_rfl, zero_le_one⟩, fun t => by rw [h1]; ring, h2,
      fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ d => h3 d, fun _ => ⟨p0, fun _ => rfl⟩⟩⟩

/-- **If information is worth something, there is no equilibrium at small cost.** `p0` is the only price at
which the uninformed market can clear with best demands, and at cost zero some buyer's plan beats every plan
that does not use the signal. -/
theorem no_equilibrium (p0 : ℝ) (g0 : ℝ → ℝ) (d0 : Θ → ℝ)
    (only : ∀ p g, g p = M.S → (∀ g', EUU M (fun _ => p) g' ≤ EUU M (fun _ => p) g) → p = p0)
    (best : ∀ g, EUU M (fun _ => p0) g ≤ EUU M (fun _ => p0) g0)
    (worth : EUU M (fun _ => p0) g0 < EUI M 0 (fun _ => p0) d0) :
    ∃ cbar > 0, ∀ c, 0 < c → c < cbar → ¬ ∃ lam P dI dU, Equilibrium M c lam P dI dU := by
  have hc : Continuous fun c => EUI M c (fun _ => p0) d0 := by
    have := M.cont
    unfold EUI
    fun_prop
  have := (hc.tendsto 0).eventually_const_lt worth
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨δ, δ0, fun c c0 cd ex => ?_⟩
  obtain ⟨p, g, q1, q2, q3⟩ := (exists_iff M c0).mp ex
  have pp := only p g q1 q2
  subst pp
  have gain := h (y := c) (by rw [Real.dist_eq, sub_zero, abs_of_pos c0]; exact cd)
  exact absurd ((q3 d0).trans (best g)) (not_le.mpr gain)

/-! ## Part 2: the sentence fails in a market with strictly concave utility -/

noncomputable def f (w : ℝ) : ℝ := if w ≤ 55/2 then 28 - w else (1/2) / (1 + 2 * (w - 55/2))
noncomputable def U (w : ℝ) : ℝ := ∫ t in (0:ℝ)..w, f t

lemma f_cont : Continuous f := by
  refine continuous_if_le continuous_id continuous_const (continuous_const.sub continuous_id).continuousOn
    (continuousOn_const.div (continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn fun w hw => ?_) fun w hw => ?_
  · have : (55/2 : ℝ) ≤ w := hw
    exact ne_of_gt (show (0:ℝ) < 1 + 2 * (w - 55/2) by linarith)
  · have h : w = 55/2 := hw
    subst h; norm_num

lemma f_pos (w : ℝ) : 0 < f w := by
  unfold f; split_ifs with h
  · linarith
  · push Not at h
    exact div_pos (by norm_num) (by linarith)

lemma f_strict : StrictAnti f := by
  intro x y h
  unfold f
  split_ifs with hy hx hx
  · linarith
  · exfalso; push Not at hx; linarith
  · push Not at hy
    have : (1/2) / (1 + 2 * (y - 55/2)) < (1/2 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  · push Not at hx
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

lemma U_deriv (w : ℝ) : HasDerivAt U (f w) w := (f_cont.integral_hasStrictDerivAt 0 w).hasDerivAt
lemma U_mono : StrictMono U := strictMono_of_hasDerivAt_pos U_deriv f_pos
lemma U_cont : Continuous U := continuous_iff_continuousAt.mpr fun w => (U_deriv w).continuousAt
theorem U_strictConcave : StrictConcaveOn ℝ Set.univ U := by
  refine StrictAnti.strictConcaveOn_univ_of_deriv U_cont ?_
  rw [show deriv U = f from funext fun w => (U_deriv w).deriv]
  exact f_strict

lemma U_tangent (w0 w : ℝ) : U w ≤ U w0 + f w0 * (w - w0) := by
  have h : U w - U w0 = ∫ t in w0..w, f t := by
    unfold U
    exact intervalIntegral.integral_interval_sub_left (f_cont.intervalIntegrable _ _) (f_cont.intervalIntegrable _ _)
  have key : ∫ t in w0..w, f t ≤ ∫ _ in w0..w, f w0 := by
    rcases le_total w0 w with c | c
    · exact intervalIntegral.integral_mono_on c (f_cont.intervalIntegrable _ _) intervalIntegrable_const
        fun t ht => f_strict.antitone ht.1
    · rw [intervalIntegral.integral_symm w, intervalIntegral.integral_symm w (b := w0), neg_le_neg_iff]
      exact intervalIntegral.integral_mono_on c intervalIntegrable_const (f_cont.intervalIntegrable _ _)
        fun t ht => f_strict.antitone ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at key
  linarith

/-- States: signal (first) and noise (second). Payoff `θ + ε`, `θ` 19 or 25, `ε` 1 or -16. -/
noncomputable def example6 : Market (Fin 2 × Fin 2) (Fin 2) where
  μ ω := ![8/17, 1/34] ω.2
  nonneg ω := by rcases ω with ⟨a, b⟩; fin_cases b <;> norm_num
  total := by
    rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two]; norm_num
  θ := Prod.fst
  u ω := ![19, 25] ω.1 + ![1, -16] ω.2
  U := U
  mono := U_mono
  cont := U_cont
  m := 1
  xb := 1
  S := 1

/-- Holding one unit is best in each signal at price 17. -/
lemma opt (t : Fin 2) (X : ℝ) :
    ∑ e : Fin 2, ![8/17, 1/34] e * U (1 + 17 * 1 - 0 + X * ((![19, 25] t + ![1, -16] e) - 17))
      ≤ ∑ e : Fin 2, ![8/17, 1/34] e * U (1 + 17 * 1 - 0 + 1 * ((![19, 25] t + ![1, -16] e) - 17)) := by
  have foc : ∑ e : Fin 2, ![8/17, 1/34] e * (f (1 + 17 * 1 - 0 + 1 * ((![19, 25] t + ![1, -16] e) - 17))
      * ((![19, 25] t + ![1, -16] e) - 17)) = 0 := by
    fin_cases t <;> simp [Fin.sum_univ_two, f] <;> norm_num
  have h : ∀ e : Fin 2, (![8/17, 1/34] e : ℝ) * U (1 + 17 * 1 - 0 + X * ((![19, 25] t + ![1, -16] e) - 17))
      ≤ ![8/17, 1/34] e * U (1 + 17 * 1 - 0 + 1 * ((![19, 25] t + ![1, -16] e) - 17))
        + (X - 1) * (![8/17, 1/34] e * (f (1 + 17 * 1 - 0 + 1 * ((![19, 25] t + ![1, -16] e) - 17))
          * ((![19, 25] t + ![1, -16] e) - 17))) := by
    intro e
    have hp : (0:ℝ) ≤ ![8/17, 1/34] e := by fin_cases e <;> norm_num
    have := mul_le_mul_of_nonneg_left (U_tangent (1 + 17 * 1 - 0 + 1 * ((![19, 25] t + ![1, -16] e) - 17))
      (1 + 17 * 1 - 0 + X * ((![19, 25] t + ![1, -16] e) - 17))) hp
    linear_combination this
  refine (Finset.sum_le_sum fun e _ => h e).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, foc, mul_zero, add_zero]

/-- **Conjecture 6 fails here**: at every positive cost there is an equilibrium with nobody informed, and in it
the price is 17 whatever the signal, so it conveys nothing. -/
theorem fails (c : ℝ) (hc : 0 < c) : ∃ g0, Quiet example6 c 17 g0 := by
  have best : ∀ d : Fin 2 → ℝ, EUI example6 0 (fun _ => 17) d ≤ EUU example6 (fun _ => 17) (fun _ => 1) := by
    intro d
    unfold EUI EUU
    simp only [example6]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun t _ => ?_
    have := opt t (d t)
    simp only [sub_zero] at this ⊢
    exact this
  refine ⟨fun _ => 1, rfl, fun g => ?_, fun d => ?_⟩
  · have e : EUU example6 (fun _ => 17) g = EUI example6 0 (fun _ => 17) (fun _ => g 17) := by
      unfold EUI EUU; simp only [sub_zero]
    rw [e]; exact best _
  · refine le_trans (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (U_mono.monotone ?_)
      (example6.nonneg ω)) (best d)
    linarith

/-- **Prices need not convey the information.** At cost zero the price 17 clears the market at every share of
informed traders: everyone holds one unit, informed or not. -/
theorem price_hides (lam : ℝ) (hl : lam ∈ Set.Icc (0:ℝ) 1) :
    ∃ dU, Equilibrium example6 0 lam (fun _ => 17) (fun _ => 1) dU := by
  have best : ∀ d : Fin 2 → ℝ, EUI example6 0 (fun _ => 17) d ≤ EUI example6 0 (fun _ => 17) (fun _ => 1) := by
    intro d
    unfold EUI
    simp only [example6]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun t _ => ?_
    have := opt t (d t)
    simp only [sub_zero] at this ⊢
    exact this
  have e : ∀ g : ℝ → ℝ, EUU example6 (fun _ => 17) g = EUI example6 0 (fun _ => 17) (fun _ => g 17) := by
    intro g; unfold EUI EUU; simp only [sub_zero]
  have one : EUU example6 (fun _ => 17) (fun _ => 1) = EUI example6 0 (fun _ => 17) (fun _ => 1) :=
    e (fun _ => 1)
  refine ⟨fun _ => 1, ?_⟩
  constructor
  case share => exact hl
  case clears => intro t; show lam * 1 + (1 - lam) * 1 = (1:ℝ); ring
  case uninformed_best =>
    intro g
    exact le_of_eq_of_le (e g) (le_of_le_of_eq (best (fun _ => g 17)) one.symm)
  case informed_best => intro _ d; exact best d
  case stay_buyer => intro _; exact le_of_eq one
  case stay_out => intro _ d; exact le_of_le_of_eq (best d) one.symm
  case nobody => intro _; exact ⟨17, fun _ => rfl⟩

theorem example_has_equilibrium (c : ℝ) (hc : 0 < c) :
    ∃ lam P dI dU, Equilibrium example6 c lam P dI dU := by
  obtain ⟨g0, h⟩ := fails c hc
  exact (exists_iff example6 hc).mpr ⟨17, g0, h⟩

/-! ## Part 3: the final theorem, with the no-information price named

Traders alike when they trade: each holds `m` safe and `S` risky units, and the supply per head is `S`. -/

section Final
variable (du : ℝ → ℝ)

/-- The no-information price: the payoff weighted by marginal utility at the wealth `m + S u`. -/
noncomputable def pstar : ℝ :=
  (∑ ω, M.μ ω * du (M.m + M.S * M.u ω) * M.u ω) / ∑ ω, M.μ ω * du (M.m + M.S * M.u ω)

lemma weight_pos (pos : ∀ w, 0 < du w) : 0 < ∑ ω, M.μ ω * du (M.m + M.S * M.u ω) := by
  obtain ⟨ω0, h0⟩ : ∃ ω, 0 < M.μ ω := by
    by_contra h
    push Not at h
    have : ∑ ω, M.μ ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (M.nonneg ω)
    rw [M.total] at this; exact one_ne_zero this
  exact Finset.sum_pos' (fun ω _ => mul_nonneg (M.nonneg ω) (pos _).le)
    ⟨ω0, Finset.mem_univ _, mul_pos h0 (pos _)⟩

lemma foc_iff (pos : ∀ w, 0 < du w) (p : ℝ) :
    ∑ ω, M.μ ω * (du (M.m + M.S * M.u ω) * (M.u ω - p)) = 0 ↔ p = pstar M du := by
  have h := (weight_pos M du pos).ne'
  have e : ∑ ω, M.μ ω * (du (M.m + M.S * M.u ω) * (M.u ω - p))
      = (∑ ω, M.μ ω * du (M.m + M.S * M.u ω) * M.u ω) - p * ∑ ω, M.μ ω * du (M.m + M.S * M.u ω) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [e, pstar, sub_eq_zero, eq_div_iff h, eq_comm]

/-- A price that clears the market of the uninformed is the no-information price. -/
lemma price_of_best (deriv : ∀ w, HasDerivAt M.U (du w) w) (pos : ∀ w, 0 < du w) (alike : M.xb = M.S)
    (p : ℝ) (g : ℝ → ℝ) (clear : g p = M.S) (best : ∀ g', EUU M (fun _ => p) g' ≤ EUU M (fun _ => p) g) :
    p = pstar M du := by
  refine (foc_iff M du pos p).mp ?_
  set F : ℝ → ℝ := fun X => ∑ ω, M.μ ω * M.U (M.m + p * M.xb + X * (M.u ω - p)) with hF
  have max : IsLocalMax F M.S := by
    refine Filter.Eventually.of_forall fun X => ?_
    have := best fun _ => X
    unfold EUU at this
    simp only [clear] at this
    exact this
  have d : HasDerivAt F (∑ ω, M.μ ω * (du (M.m + p * M.xb + M.S * (M.u ω - p)) * (M.u ω - p))) M.S := by
    refine HasDerivAt.fun_sum fun ω _ => HasDerivAt.const_mul _ ?_
    have i : HasDerivAt (fun X => M.m + p * M.xb + X * (M.u ω - p)) (M.u ω - p) M.S := by
      simpa using ((hasDerivAt_id M.S).mul_const (M.u ω - p)).const_add (M.m + p * M.xb)
    exact (deriv _).comp M.S i
  have z := max.hasDerivAt_eq_zero d
  have w : ∀ ω, M.m + p * M.xb + M.S * (M.u ω - p) = M.m + M.S * M.u ω := fun ω => by rw [alike]; ring
  simpa only [w] using z

/-- At the no-information price, holding one's own endowment is best for a trader who knows nothing. -/
lemma best_at_pstar (tangent : ∀ w0 w, M.U w ≤ M.U w0 + du w0 * (w - w0)) (pos : ∀ w, 0 < du w)
    (alike : M.xb = M.S) (g : ℝ → ℝ) :
    EUU M (fun _ => pstar M du) g ≤ EUU M (fun _ => pstar M du) (fun _ => M.S) := by
  set p := pstar M du with hp
  have foc := (foc_iff M du pos p).mpr hp
  have w : ∀ ω, M.m + p * M.xb + M.S * (M.u ω - p) = M.m + M.S * M.u ω := fun ω => by rw [alike]; ring
  unfold EUU
  have h : ∀ ω, M.μ ω * M.U (M.m + p * M.xb + g p * (M.u ω - p))
      ≤ M.μ ω * M.U (M.m + p * M.xb + M.S * (M.u ω - p))
        + (g p - M.S) * (M.μ ω * (du (M.m + M.S * M.u ω) * (M.u ω - p))) := by
    intro ω
    have := mul_le_mul_of_nonneg_left (tangent (M.m + p * M.xb + M.S * (M.u ω - p))
      (M.m + p * M.xb + g p * (M.u ω - p))) (M.nonneg ω)
    rw [w] at this ⊢
    refine this.trans (le_of_eq ?_)
    rw [← w ω]; ring
  refine (Finset.sum_le_sum fun ω _ => h ω).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, foc, mul_zero, add_zero]

/-- **The final theorem.** Traders alike when they trade, no noise, a positive cost, a strictly increasing
concave differentiable utility: an equilibrium exists if and only if nobody gains from becoming informed at the
no-information price. -/
theorem equilibrium_iff (deriv : ∀ w, HasDerivAt M.U (du w) w) (pos : ∀ w, 0 < du w)
    (tangent : ∀ w0 w, M.U w ≤ M.U w0 + du w0 * (w - w0)) (alike : M.xb = M.S) {c : ℝ} (hc : 0 < c) :
    (∃ lam P dI dU, Equilibrium M c lam P dI dU)
      ↔ ∀ d, EUI M c (fun _ => pstar M du) d ≤ EUU M (fun _ => pstar M du) (fun _ => M.S) := by
  rw [exists_iff M hc]
  constructor
  · rintro ⟨p0, g0, h1, h2, h3⟩ d
    have e := price_of_best M du deriv pos alike p0 g0 h1 h2
    subst e
    refine (h3 d).trans (le_of_eq ?_)
    unfold EUU
    simp only [h1]
  · intro h
    exact ⟨pstar M du, fun _ => M.S, rfl, best_at_pstar M du tangent pos alike, h⟩

end Final

/-! ## Part 4: one market, two costs

Signal 0: payoff 12 or 17; signal 1: 14 or 20; all four equally likely. Every trader holds one risky unit. -/

noncomputable def two : Market (Fin 2 × Fin 2) (Fin 2) where
  μ _ := 1/4
  nonneg _ := by norm_num
  total := by simp [Finset.sum_const, Finset.card_univ]
  θ := Prod.fst
  u ω := ![![12, 17], ![14, 20]] ω.1 ω.2
  U := U
  mono := U_mono
  cont := U_cont
  m := 0
  xb := 1
  S := 1

lemma two_pstar : pstar two f = 15 := by
  unfold pstar two
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, f]
  norm_num

/-- The buyer's demand at price 15. -/
def dstar : Fin 2 → ℝ := ![-1, 2]

lemma two_values (d : Fin 2 → ℝ) (c : ℝ) : EUI two c (fun _ => 15) d
    = 1/4 * (U (15 - c + d 0 * (12 - 15)) + U (15 - c + d 0 * (17 - 15))
      + U (15 - c + d 1 * (14 - 15)) + U (15 - c + d 1 * (20 - 15))) := by
  unfold EUI two
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma two_uninformed : EUU two (fun _ => 15) (fun _ => 1) = 1/4 * (U 12 + U 17 + U 14 + U 20) := by
  unfold EUU two
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  ring

lemma U_quad {w : ℝ} (h0 : 0 ≤ w) (h : w ≤ 55/2) : U w = 28 * w - w^2 / 2 := by
  unfold U
  have : ∫ t in (0:ℝ)..w, f t = ∫ t in (0:ℝ)..w, (28 - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le h0] at ht
    simp only [f, ite_eq_left (ht.2.trans h)]
  rw [this, intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The gain from the signal at no cost is `39/4`. -/
lemma two_gain : EUI two 0 (fun _ => 15) dstar = EUU two (fun _ => 15) (fun _ => 1) + 39/4 := by
  rw [two_values, two_uninformed]
  simp only [dstar, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  rw [U_quad (w := 18), U_quad (w := 13), U_quad (w := 25), U_quad (w := 12), U_quad (w := 17),
    U_quad (w := 14), U_quad (w := 20)] <;> norm_num

/-- **No equilibrium at small cost** in this market. -/
theorem two_none : ∃ cbar > 0, ∀ c, 0 < c → c < cbar → ¬ ∃ lam P dI dU, Equilibrium two c lam P dI dU := by
  refine no_equilibrium two 15 (fun _ => 1) dstar (fun p g h1 h2 => ?_) (fun g => ?_) ?_
  · exact (price_of_best two f U_deriv f_pos rfl p g h1 h2).trans two_pstar
  · have := best_at_pstar two f U_tangent f_pos rfl g
    rwa [two_pstar] at this
  · rw [two_gain]; linarith

/-- **An equilibrium at cost 1** in the same market: nobody gains by buying. -/
theorem two_some : ∃ lam P dI dU, Equilibrium two 1 lam P dI dU := by
  refine (equilibrium_iff two f U_deriv f_pos U_tangent rfl one_pos).mpr fun d => ?_
  rw [two_pstar]
  have key : EUI two 1 (fun _ => 15) d ≤ EUI two 0 (fun _ => 15) dstar - 43/4 := by
    rw [two_values, two_values]
    simp only [dstar, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    have a := U_tangent 18 (15 - 1 + d 0 * (12 - 15))
    have b := U_tangent 13 (15 - 1 + d 0 * (17 - 15))
    have c := U_tangent 13 (15 - 1 + d 1 * (14 - 15))
    have e := U_tangent 25 (15 - 1 + d 1 * (20 - 15))
    norm_num [f] at a b c e ⊢
    linarith
  rw [two_gain] at key
  change EUI two 1 (fun _ => 15) d ≤ EUU two (fun _ => 15) (fun _ => 1)
  linarith

end GS6

#print axioms GS6.copy_is_better
#print axioms GS6.only_nobody
#print axioms GS6.exists_iff
#print axioms GS6.no_equilibrium
#print axioms GS6.U_strictConcave
#print axioms GS6.example_has_equilibrium
#print axioms GS6.equilibrium_iff
#print axioms GS6.two_none
#print axioms GS6.two_some
#print axioms GS6.price_hides
