import Mathlib

set_option linter.unusedSectionVars false

/-!
Bond and Eraslan (2010, JET 145), Appendix B, p. 1700: "we conjecture that with a finer offer set P
there exist equilibria with trade at a large number of different prices."
The buyer names a price from a finite set P, the seller accepts or keeps the asset, and the owner then acts.
-/

open MeasureTheory Set Filter Topology

namespace BondEraslan

/-- Signal densities given the fundamentals a and b, as on p. 1680. -/
structure Signal where
  fa : ℝ → ℝ
  fb : ℝ → ℝ
  ca : Continuous fa
  cb : Continuous fb
  pa : ∀ s, 0 < fa s
  pb : ∀ s, 0 < fb s
  ia : ∫ s, fa s = 1
  ib : ∫ s, fb s = 1
  mlrp : StrictMono fun s => fa s / fb s
  low : Tendsto (fun s => fa s / fb s) atBot (𝓝 0)
  high : Tendsto (fun s => fa s / fb s) atTop atTop

/-- The environment: prior of a, compact action set `X`, payoffs, signals of seller (1) and buyer (2). -/
structure Env (X : Type) [TopologicalSpace X] where
  prior : ℝ
  prior_pos : 0 < prior
  prior_lt : prior < 1
  va : X → ℝ
  vb : X → ℝ
  cva : Continuous va
  cvb : Continuous vb
  s1 : Signal
  s2 : Signal

variable {X : Type} [TopologicalSpace X]

/-- Value of the asset to an owner who gives probability `q` to a: the best action, eq. (2). -/
noncomputable def Env.V (E : Env X) (q : ℝ) : ℝ :=
  sSup ((fun x => q * E.va x + (1 - q) * E.vb x) '' univ)

/-- Bayes' rule: probability of a from weights `x` (under a) and `y` (under b). -/
noncomputable def Env.post (E : Env X) (x y : ℝ) : ℝ :=
  E.prior * x / (E.prior * x + (1 - E.prior) * y)

/-- Mass of a set of signals under a density. -/
noncomputable def mass (f : ℝ → ℝ) (S : Set ℝ) : ℝ := ∫ s in S, f s

/-- Expected profit of a buyer with signal `s` who offers `p` when the seller types in `S` accept:
probability of acceptance times (value given acceptance minus price). -/
noncomputable def Env.profit (E : Env X) (S : Set ℝ) (s p : ℝ) : ℝ :=
  (E.post (E.s2.fa s) (E.s2.fb s) * mass E.s1.fa S
    + (1 - E.post (E.s2.fa s) (E.s2.fb s)) * mass E.s1.fb S)
  * (E.V (E.post (E.s2.fa s * mass E.s1.fa S) (E.s2.fb s * mass E.s1.fb S)) - p)

/-- Perfect Bayesian equilibrium of the buyer-posted price mechanism with offer set `P`.
`offer` is the buyer's strategy, `acc p` the seller types that accept `p`, and `wa p`, `wb p` the
seller's weights on the offer `p` under a and b (Bayes' rule whenever `p` is offered with positive
probability; positive weights otherwise). -/
structure Env.IsEquilibrium (E : Env X) (P : Finset ℝ) (offer : ℝ → ℝ) (acc : ℝ → Set ℝ)
    (wa wb : ℝ → ℝ) : Prop where
  offer_mem : ∀ s, offer s ∈ P
  offer_meas : ∀ p, MeasurableSet {s | offer s = p}
  acc_meas : ∀ p, MeasurableSet (acc p)
  weights_pos : ∀ p ∈ P, 0 < wa p ∧ 0 < wb p
  bayes : ∀ p ∈ P, 0 < volume {s | offer s = p} →
    wa p = mass E.s2.fa {s | offer s = p} ∧ wb p = mass E.s2.fb {s | offer s = p}
  seller_acc : ∀ p ∈ P, ∀ s ∈ acc p, E.V (E.post (E.s1.fa s * wa p) (E.s1.fb s * wb p)) ≤ p
  seller_rej : ∀ p ∈ P, ∀ s ∉ acc p, p ≤ E.V (E.post (E.s1.fa s * wa p) (E.s1.fb s * wb p))
  buyer : ∀ s, ∀ p ∈ P, E.profit (acc p) s p ≤ E.profit (acc (offer s)) s (offer s)

/-- Probability that the asset is sold at price `p`. -/
noncomputable def Env.tradeProb (E : Env X) (offer : ℝ → ℝ) (acc : ℝ → Set ℝ) (p : ℝ) : ℝ :=
  E.prior * (mass E.s1.fa (acc p) * mass E.s2.fa {s | offer s = p})
    + (1 - E.prior) * (mass E.s1.fb (acc p) * mass E.s2.fb {s | offer s = p})

/-- Symmetric environment. The value has its minimum only at 1/2, and that minimum is positive. -/
structure Env.Symmetric (E : Env X) : Prop where
  prior_half : E.prior = 1 / 2
  m1 : ∀ s, E.s1.fa (-s) = E.s1.fb s
  m2 : ∀ s, E.s2.fa (-s) = E.s2.fb s
  V_symm : ∀ q ∈ Icc (0 : ℝ) 1, E.V (1 - q) = E.V q
  V_min : ∀ q ∈ Icc (0 : ℝ) 1, q ≠ 1 / 2 → E.V (1 / 2) < E.V q
  V_pos : 0 < E.V (1 / 2)

/-! ### Signals -/

namespace Signal
variable (σ : Signal)

lemma inta : Integrable σ.fa := by
  by_contra h; have := integral_undef h; rw [σ.ia] at this; exact one_ne_zero this
lemma intb : Integrable σ.fb := by
  by_contra h; have := integral_undef h; rw [σ.ib] at this; exact one_ne_zero this

lemma mass_pos {f : ℝ → ℝ} (hf : Integrable f) (hp : ∀ s, 0 < f s) {S : Set ℝ}
    (hS : 0 < volume S) : 0 < mass f S := by
  unfold mass
  rw [integral_pos_iff_support_of_nonneg (fun s => (hp s).le) hf.integrableOn]
  have : Function.support f = univ := by ext s; simp [(hp s).ne']
  rw [this]; simpa using hS

/-- Probability of a given the signal alone, prior 1/2. -/
noncomputable def q (s : ℝ) : ℝ := σ.fa s / (σ.fa s + σ.fb s)

lemma q_cont : Continuous σ.q :=
  σ.ca.div (σ.ca.add σ.cb) fun s => (add_pos (σ.pa s) (σ.pb s)).ne'

lemma q_mem (s : ℝ) : σ.q s ∈ Icc (0 : ℝ) 1 := by
  have h1 := σ.pa s; have h2 := σ.pb s
  exact ⟨by unfold q; positivity, by unfold q; rw [div_le_one (by positivity)]; linarith⟩

variable (hm : ∀ s, σ.fa (-s) = σ.fb s)
include hm

lemma q_neg (s : ℝ) : σ.q (-s) = 1 - σ.q s := by
  have h1 := σ.pa s; have h2 := σ.pb s
  have h3 : σ.fb (-s) = σ.fa s := by rw [← hm (-s), neg_neg]
  unfold q; rw [hm, h3]; field_simp; ring

lemma q_zero : σ.q 0 = 1 / 2 := by have := σ.q_neg hm 0; rw [neg_zero] at this; linarith

lemma q_half {s : ℝ} (h : σ.q s = 1 / 2) : s = 0 := by
  have key : ∀ t, σ.q t = 1 / 2 → σ.fa t / σ.fb t = 1 := by
    intro t ht
    have h1 := σ.pa t; have h2 := σ.pb t
    unfold q at ht; rw [div_eq_div_iff (by positivity) two_ne_zero] at ht
    rw [div_eq_one_iff_eq h2.ne']; linarith
  exact σ.mlrp.injective ((key s h).trans (key 0 (σ.q_zero hm)).symm)

lemma mass_symm {S : Set ℝ} (hS : MeasurableSet S) (hsym : ∀ s, -s ∈ S ↔ s ∈ S) :
    mass σ.fb S = mass σ.fa S := by
  unfold mass
  rw [← integral_indicator hS, ← integral_indicator hS, ← integral_neg_eq_self]
  congr 1; ext s
  by_cases h : s ∈ S
  · have h' := (hsym s).2 h
    rw [indicator_of_mem h', indicator_of_mem h, ← hm, neg_neg]
  · have h' := fun x => h ((hsym s).1 x)
    rw [indicator_of_notMem h', indicator_of_notMem h]

omit hm in
lemma q_top : Tendsto σ.q atTop (𝓝 1) := by
  have h : σ.q = fun s => 1 - (1 + σ.fa s / σ.fb s)⁻¹ := by
    ext s; have h1 := σ.pa s; have h2 := σ.pb s
    unfold q; field_simp; ring
  rw [h]
  have := (tendsto_atTop_add_const_left atTop (1 : ℝ) σ.high).inv_tendsto_atTop
  simpa using this.const_sub 1

end Signal

/-! ### The symmetric environment -/

section General
variable [CompactSpace X] (E : Env X)

lemma V_cont : Continuous E.V := by
  apply IsCompact.continuous_sSup isCompact_univ
  have h1 := E.cva; have h2 := E.cvb
  simp only [Function.HasUncurry.uncurry, id]
  fun_prop

/-- Value of the asset to the seller alone and to the buyer alone. -/
noncomputable def W1 (s : ℝ) : ℝ := E.V (E.s1.q s)
noncomputable def W2 (s : ℝ) : ℝ := E.V (E.s2.q s)
/-- Seller types that sell at `p`, and their probability. -/
def Acc (p : ℝ) : Set ℝ := {s | W1 E s < p}
noncomputable def A (p : ℝ) : ℝ := mass E.s1.fa (Acc E p)

lemma W1_cont : Continuous (W1 E) := (V_cont E).comp E.s1.q_cont
lemma W2_cont : Continuous (W2 E) := (V_cont E).comp E.s2.q_cont
lemma Acc_meas (p : ℝ) : MeasurableSet (Acc E p) := (isOpen_lt (W1_cont E) continuous_const).measurableSet

lemma A_nonneg (p : ℝ) : 0 ≤ A E p :=
  setIntegral_nonneg (Acc_meas E p) fun s _ => (E.s1.pa s).le

lemma A_mono : Monotone (A E) := fun p p' h =>
  setIntegral_mono_set E.s1.inta.integrableOn (ae_of_all _ fun s => (E.s1.pa s).le)
    (Eventually.of_forall fun s (hs : W1 E s < p) => show W1 E s < p' from lt_of_lt_of_le hs h)

variable {E} (H : E.Symmetric)
include H

lemma post_eq {x y w : ℝ} (hw : w ≠ 0) : E.post (x * w) (y * w) = x / (x + y) := by
  unfold Env.post; rw [H.prior_half]
  have : 1 / 2 * (x * w) + (1 - 1 / 2) * (y * w) = (x + y) * (w / 2) := by ring
  rw [this, show 1 / 2 * (x * w) = x * (w / 2) by ring, mul_div_mul_right _ _ (by simpa using hw)]

lemma post_one {x y : ℝ} : E.post x y = x / (x + y) := by
  simpa using post_eq H (x := x) (y := y) one_ne_zero

lemma V_ge {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : E.V (1 / 2) ≤ E.V q := by
  by_cases h : q = 1 / 2
  · rw [h]
  · exact (H.V_min q hq h).le

lemma W1_neg (s : ℝ) : W1 E (-s) = W1 E s := by
  unfold W1; rw [E.s1.q_neg H.m1, H.V_symm _ (E.s1.q_mem s)]
lemma W2_neg (s : ℝ) : W2 E (-s) = W2 E s := by
  unfold W2; rw [E.s2.q_neg H.m2, H.V_symm _ (E.s2.q_mem s)]

lemma mass_b (p : ℝ) : mass E.s1.fb (Acc E p) = A E p :=
  E.s1.mass_symm H.m1 (Acc_meas E p) fun s => by simp [Acc, W1_neg H]

lemma A_low {p : ℝ} (hp : p ≤ E.V (1 / 2)) : A E p = 0 := by
  have : Acc E p = ∅ := by
    ext s; simp only [Acc, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact hp.trans (V_ge H (E.s1.q_mem s))
  simp [A, this, mass]

lemma A_pos {p : ℝ} (hp : E.V (1 / 2) < p) : 0 < A E p := by
  apply Signal.mass_pos E.s1.inta E.s1.pa
  refine IsOpen.measure_pos volume (isOpen_lt (W1_cont E) continuous_const) ?_
  exact ⟨0, show E.V (E.s1.q 0) < p by rw [E.s1.q_zero H.m1]; exact hp⟩

lemma A_small {ε : ℝ} (hε : 0 < ε) : ∃ m, E.V (1 / 2) < m ∧ A E m < ε := by
  have hanti : Antitone fun n : ℕ => Acc E (E.V (1 / 2) + 1 / ((n : ℝ) + 1)) := by
    intro n k h s (hs : W1 E s < _)
    exact lt_of_lt_of_le hs (add_le_add_right (Nat.one_div_le_one_div (α := ℝ) h) _)
  have ht := tendsto_setIntegral_of_antitone (μ := volume) (f := E.s1.fa)
    (fun n : ℕ => Acc_meas E (E.V (1 / 2) + 1 / ((n : ℝ) + 1))) hanti ⟨0, E.s1.inta.integrableOn⟩
  have h0 : ∫ s in ⋂ n : ℕ, Acc E (E.V (1 / 2) + 1 / ((n : ℝ) + 1)), E.s1.fa s = 0 := by
    apply setIntegral_measure_zero
    refine measure_mono_null (t := {0}) ?_ (by simp)
    intro s hs
    rw [mem_iInter] at hs
    have hle : W1 E s ≤ E.V (1 / 2) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := this.const_add (E.V (1 / 2))
      rw [add_zero] at h2
      exact ge_of_tendsto' h2 fun n => le_of_lt (hs n)
    by_contra hne
    exact absurd (H.V_min _ (E.s1.q_mem s) fun h => hne (E.s1.q_half H.m1 h)) (not_lt.2 hle)
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
               linarith, hn⟩

lemma profit_eq (s p : ℝ) : E.profit (Acc E p) s p = A E p * (W2 E s - p) := by
  unfold Env.profit
  rw [mass_b H, show mass E.s1.fa (Acc E p) = A E p from rfl]
  by_cases h : A E p = 0
  · simp [h]
  · rw [post_eq H h, show E.V (E.s2.fa s / (E.s2.fa s + E.s2.fb s)) = W2 E s from rfl]; ring

omit H in
lemma exists_best (P : Finset ℝ) (hP : P.Nonempty) (m : ℝ) :
    ∃ p ∈ P, (∀ p' ∈ P, A E p' * (m - p') ≤ A E p * (m - p)) ∧
      ∀ p' ∈ P, (∀ r ∈ P, A E r * (m - r) ≤ A E p' * (m - p')) → p ≤ p' := by
  classical
  obtain ⟨p0, h0, h0'⟩ := P.exists_max_image (fun p => A E p * (m - p)) hP
  let B := P.filter fun p => ∀ r ∈ P, A E r * (m - r) ≤ A E p * (m - p)
  have hB : B.Nonempty := ⟨p0, Finset.mem_filter.2 ⟨h0, h0'⟩⟩
  have hm := Finset.mem_filter.1 (B.min'_mem hB)
  exact ⟨B.min' hB, hm.1, hm.2, fun p' h1 h2 => B.min'_le _ (Finset.mem_filter.2 ⟨h1, h2⟩)⟩

/-- The lowest best offer of a buyer whose own value is `m`. -/
noncomputable def best (E : Env X) (P : Finset ℝ) (hP : P.Nonempty) (m : ℝ) : ℝ :=
  (exists_best (E := E) P hP m).choose

omit H in
lemma best_spec (P : Finset ℝ) (hP : P.Nonempty) (m : ℝ) :
    best E P hP m ∈ P ∧ (∀ p' ∈ P, A E p' * (m - p') ≤ A E (best E P hP m) * (m - best E P hP m)) ∧
      ∀ p' ∈ P, (∀ r ∈ P, A E r * (m - r) ≤ A E p' * (m - p')) → best E P hP m ≤ p' :=
  (exists_best (E := E) P hP m).choose_spec

omit H in
lemma offer_meas (P : Finset ℝ) (hP : P.Nonempty) (p : ℝ) :
    MeasurableSet {s | best E P hP (W2 E s) = p} := by
  by_cases hp : p ∈ P
  swap
  · have : {s | best E P hP (W2 E s) = p} = ∅ :=
      eq_empty_of_forall_notMem fun s (h : best E P hP (W2 E s) = p) => hp (h ▸ (best_spec P hP _).1)
    rw [this]; exact MeasurableSet.empty
  have hB : ∀ p, MeasurableSet {s | ∀ r ∈ P, A E r * (W2 E s - r) ≤ A E p * (W2 E s - p)} := by
    intro p
    have : {s | ∀ r ∈ P, A E r * (W2 E s - r) ≤ A E p * (W2 E s - p)}
        = ⋂ r ∈ P, {s | A E r * (W2 E s - r) ≤ A E p * (W2 E s - p)} := by ext; simp
    rw [this]
    refine Finset.measurableSet_biInter _ fun r _ => IsClosed.measurableSet ?_
    have := W2_cont E
    exact isClosed_le (by fun_prop) (by fun_prop)
  have : {s | best E P hP (W2 E s) = p}
      = {s | ∀ r ∈ P, A E r * (W2 E s - r) ≤ A E p * (W2 E s - p)} ∩
        ⋂ p' ∈ P.filter (· < p), {s | ∀ r ∈ P, A E r * (W2 E s - r) ≤ A E p' * (W2 E s - p')}ᶜ := by
    ext s
    obtain ⟨b1, b2, b3⟩ := best_spec (E := E) P hP (W2 E s)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_filter]
    constructor
    · rintro rfl
      exact ⟨b2, fun p' hp' h => absurd (b3 p' hp'.1 h) (not_le.2 hp'.2)⟩
    · rintro ⟨h1, h2⟩
      refine le_antisymm (b3 p hp h1) (not_lt.1 fun h => h2 _ ⟨b1, h⟩ b2)
  rw [this]
  exact (hB p).inter (Finset.measurableSet_biInter _ fun p' _ => (hB p').compl)

/-- For any finite offer set the lowest best offers and `Acc` form an equilibrium. -/
lemma equilibrium (P : Finset ℝ) (hP : P.Nonempty) :
    ∃ wa wb, E.IsEquilibrium P (fun s => best E P hP (W2 E s)) (Acc E) wa wb := by
  classical
  let T : ℝ → Set ℝ := fun p => {s | best E P hP (W2 E s) = p}
  let w : ℝ → ℝ := fun p => if 0 < volume (T p) then mass E.s2.fa (T p) else 1
  have hw : ∀ p, 0 < w p := by
    intro p; by_cases h : 0 < volume (T p)
    · simp only [w, h, ite_true]; exact Signal.mass_pos E.s2.inta E.s2.pa h
    · simp [w, h]
  have hV : ∀ p s, E.V (E.post (E.s1.fa s * w p) (E.s1.fb s * w p)) = W1 E s := fun p s => by
    rw [post_eq H (hw p).ne']; rfl
  refine ⟨w, w, ⟨fun s => (best_spec P hP _).1, offer_meas P hP, Acc_meas E, fun p _ => ⟨hw p, hw p⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · intro p _ h
    have h' : 0 < volume (T p) := h
    have hb : mass E.s2.fb (T p) = mass E.s2.fa (T p) :=
      E.s2.mass_symm H.m2 (offer_meas P hP p) fun s => by simp [T, W2_neg H]
    have : w p = mass E.s2.fa (T p) := by simp [w, h']
    exact ⟨this, this.trans hb.symm⟩
  · intro p _ s hs; rw [hV]; exact le_of_lt hs
  · intro p _ s hs; rw [hV]; exact not_lt.1 hs
  · intro s p hp; rw [profit_eq H, profit_eq H]; exact (best_spec P hP _).2.1 p hp

/-- Buyers with values between `(c + M)/2` and `M` name prices between some `M' > c` and `M`. -/
lemma step {M : ℝ} (hM : E.V (1 / 2) < M) (hM1 : M ≤ E.V 1) :
    ∃ M' δ, E.V (1 / 2) < M' ∧ M' < M ∧ 0 < δ ∧ ∀ (P : Finset ℝ) (hP : P.Nonempty),
      (∀ x ∈ Icc (E.V (1 / 2)) (E.V 1), ∃ p ∈ P, |p - x| < δ) →
      ∀ m, (E.V (1 / 2) + M) / 2 < m → m < M → M' < best E P hP m ∧ best E P hP m < M := by
  set c := E.V (1 / 2) with hc
  have hd : 0 < M - c := sub_pos.2 hM
  have hA : 0 < A E (c + (M - c) / 8) := A_pos H (by linarith)
  set u := A E (c + (M - c) / 8) * ((M - c) / 8) with hu
  have hu0 : 0 < u := by positivity
  obtain ⟨m0, h1, h2⟩ := A_small H (ε := u / (M - c)) (by positivity)
  refine ⟨min m0 ((c + M) / 2), (M - c) / 8, lt_min h1 (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), by positivity, ?_⟩
  intro P hP hfine m hm1 hm2
  obtain ⟨p, hp, hpx⟩ := hfine (c + (M - c) / 4) ⟨by linarith, by linarith⟩
  rw [abs_lt] at hpx
  obtain ⟨-, b2, -⟩ := best_spec (E := E) P hP m
  set b := best E P hP m
  have hge : u ≤ A E b * (m - b) := by
    refine le_trans ?_ (b2 p hp)
    exact mul_le_mul (A_mono E (by linarith)) (by linarith) (by positivity) (A_nonneg E _)
  have hAb : 0 < A E b := by
    rcases (A_nonneg E b).lt_or_eq with h | h
    · exact h
    · rw [← h] at hge; linarith
  have hbm : b < m := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hAb.le (by linarith : m - b ≤ 0)
    linarith
  have hcb : c < b := by
    by_contra h; rw [A_low H (not_lt.1 h)] at hAb; exact lt_irrefl _ hAb
  refine ⟨?_, by linarith⟩
  by_contra h
  have h3 : A E b < u / (M - c) :=
    lt_of_le_of_lt (A_mono E ((not_lt.1 h).trans (min_le_left _ _))) h2
  rw [lt_div_iff₀ hd] at h3
  have : A E b * (m - b) ≤ A E b * (M - c) := mul_le_mul_of_nonneg_left (by linarith) hAb.le
  linarith

lemma types_pos {L M : ℝ} (hL : E.V (1 / 2) ≤ L) (hLM : L < M) (hM : M ≤ E.V 1) :
    0 < volume {s | L < W2 E s ∧ W2 E s < M} := by
  have hW := W2_cont E
  refine IsOpen.measure_pos volume ((isOpen_lt continuous_const hW).inter (isOpen_lt hW continuous_const)) ?_
  have ht : Tendsto (W2 E) atTop (𝓝 (E.V 1)) := ((V_cont E).tendsto 1).comp E.s2.q_top
  have hmid : (L + M) / 2 < E.V 1 := by linarith
  obtain ⟨t, ht1, ht0⟩ := ((ht.eventually (lt_mem_nhds hmid)).and (eventually_ge_atTop 0)).exists
  have h0 : W2 E 0 = E.V (1 / 2) := by simp [W2, E.s2.q_zero H.m2]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0 hW.continuousOn
    (show (L + M) / 2 ∈ Icc (W2 E 0) (W2 E t) from ⟨by rw [h0]; linarith, ht1.le⟩)
  exact ⟨s, by show L < W2 E s; rw [hs]; linarith, by show W2 E s < M; rw [hs]; linarith⟩

lemma many (n : ℕ) : ∀ M, E.V (1 / 2) < M → M ≤ E.V 1 → ∃ δ > 0, ∀ (P : Finset ℝ) (hP : P.Nonempty),
    (∀ x ∈ Icc (E.V (1 / 2)) (E.V 1), ∃ p ∈ P, |p - x| < δ) →
    ∃ T ⊆ P, T.card = n ∧ ∀ p ∈ T, E.V (1 / 2) < p ∧ p < M ∧
      0 < volume {s | best E P hP (W2 E s) = p} := by
  classical
  induction n with
  | zero => exact fun M _ _ => ⟨1, one_pos, fun P _ _ => ⟨∅, by simp, by simp, by simp⟩⟩
  | succ n ih =>
    intro M hM hM1
    obtain ⟨M', δ1, h1, h2, h3, h4⟩ := step H hM hM1
    obtain ⟨δ2, h5, h6⟩ := ih M' h1 (h2.le.trans hM1)
    refine ⟨min δ1 δ2, lt_min h3 h5, fun P hP hf => ?_⟩
    obtain ⟨T, hT, hcard, hT2⟩ := h6 P hP fun x hx =>
      (hf x hx).imp fun p hp => ⟨hp.1, hp.2.trans_le (min_le_right _ _)⟩
    have h7 := h4 P hP fun x hx => (hf x hx).imp fun p hp => ⟨hp.1, hp.2.trans_le (min_le_left _ _)⟩
    set I := {s | (E.V (1 / 2) + M) / 2 < W2 E s ∧ W2 E s < M} with hI
    have hIpos : 0 < volume I := types_pos H (by linarith) (by linarith) hM1
    obtain ⟨p, hp, hpos⟩ : ∃ p ∈ P, 0 < volume (I ∩ {s | best E P hP (W2 E s) = p}) := by
      by_contra hcon
      push Not at hcon
      have : volume (⋃ p ∈ P, I ∩ {s | best E P hP (W2 E s) = p}) = 0 :=
        (measure_biUnion_null_iff P.countable_toSet).2 fun p hp => le_antisymm (hcon p hp) zero_le
      refine hIpos.ne' (measure_mono_null (fun s hs => ?_) this)
      simp only [mem_iUnion]
      exact ⟨_, (best_spec P hP (W2 E s)).1, hs, rfl⟩
    obtain ⟨s, hsI, hsp⟩ := nonempty_of_measure_ne_zero hpos.ne'
    have h8 := h7 _ hsI.1 hsI.2
    rw [show best E P hP (W2 E s) = p from hsp] at h8
    have hnot : p ∉ T := fun h => absurd (hT2 p h).2.1 (not_lt.2 h8.1.le)
    refine ⟨insert p T, Finset.insert_subset hp hT, by rw [Finset.card_insert_of_notMem hnot, hcard], ?_⟩
    intro r hr
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact ⟨h1.trans h8.1, h8.2, hpos.trans_le (measure_mono inter_subset_right)⟩
    · exact ⟨(hT2 r hr).1, (hT2 r hr).2.1.trans h2, (hT2 r hr).2.2⟩

/-- In a symmetric environment, for every `n`, every finite offer set that contains 0 and is fine
enough between the lowest and the highest value of the asset has an equilibrium in which trade takes
place, with positive probability each, at `n` or more different prices. -/
theorem trade_at_many_prices (n : ℕ) :
    ∃ δ > 0, ∀ P : Finset ℝ, 0 ∈ P →
      (∀ x ∈ Icc (E.V (1 / 2)) (E.V 1), ∃ p ∈ P, |p - x| < δ) →
      ∃ offer acc wa wb, E.IsEquilibrium P offer acc wa wb ∧
        ∃ T ⊆ P, n ≤ T.card ∧ ∀ p ∈ T,
          E.V (1 / 2) < p ∧ p < min (E.V 0) (E.V 1) ∧ 0 < E.tradeProb offer acc p := by
  have h01 : E.V 0 = E.V 1 := by simpa using H.V_symm 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := many H n (E.V 1) (H.V_min 1 ⟨zero_le_one, le_rfl⟩ (by norm_num)) le_rfl
  refine ⟨δ, hδ, fun P h0 hf => ?_⟩
  have hP : P.Nonempty := ⟨0, h0⟩
  obtain ⟨wa, wb, he⟩ := equilibrium H P hP
  obtain ⟨T, hT, hc, hT2⟩ := h P hP hf
  refine ⟨_, _, wa, wb, he, T, hT, hc.ge, fun p hp => ⟨(hT2 p hp).1, ?_, ?_⟩⟩
  · rw [h01, min_self]; exact (hT2 p hp).2.1
  · have a1 := A_pos H (hT2 p hp).1
    have a2 := Signal.mass_pos E.s2.inta E.s2.pa (hT2 p hp).2.2
    have a3 := Signal.mass_pos E.s2.intb E.s2.pb (hT2 p hp).2.2
    unfold Env.tradeProb
    rw [mass_b H, show mass E.s1.fa (Acc E p) = A E p from rfl]
    have := E.prior_pos; have := sub_pos.2 E.prior_lt
    positivity

end General

/-! ### An example -/

open ProbabilityTheory

lemma ratio : (fun s => gaussianPDFReal 1 1 s / gaussianPDFReal (-1) 1 s) = fun s => Real.exp (2 * s) := by
  ext s
  have hc : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≠ 0 := by positivity
  unfold gaussianPDFReal
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1; push_cast; ring

lemma mirror (s : ℝ) : gaussianPDFReal 1 1 (-s) = gaussianPDFReal (-1) 1 s := by
  unfold gaussianPDFReal; congr 2; ring

/-- Normal signals with mean 1 under a, mean -1 under b, variance 1. -/
noncomputable def normalSignal : Signal where
  fa := gaussianPDFReal 1 1
  fb := gaussianPDFReal (-1) 1
  ca := by unfold gaussianPDFReal; fun_prop
  cb := by unfold gaussianPDFReal; fun_prop
  pa := fun s => gaussianPDFReal_pos _ _ _ one_ne_zero
  pb := fun s => gaussianPDFReal_pos _ _ _ one_ne_zero
  ia := integral_gaussianPDFReal_eq_one _ one_ne_zero
  ib := integral_gaussianPDFReal_eq_one _ one_ne_zero
  mlrp := by rw [ratio]; exact fun a b h => Real.exp_lt_exp.2 (by linarith)
  low := by
    rw [ratio]; exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  high := by
    rw [ratio]; exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)

/-- Two actions; an action pays 1 if it fits the fundamental and 0 otherwise. Prior 1/2. -/
noncomputable def example1 : Env Bool where
  prior := 1 / 2
  prior_pos := by norm_num
  prior_lt := by norm_num
  va := fun x => if x then 1 else 0
  vb := fun x => if x then 0 else 1
  cva := continuous_of_discreteTopology
  cvb := continuous_of_discreteTopology
  s1 := normalSignal
  s2 := normalSignal

lemma example1_V (q : ℝ) : example1.V q = max q (1 - q) := by
  unfold Env.V
  have : (fun x : Bool => q * example1.va x + (1 - q) * example1.vb x) '' univ = {q, 1 - q} := by
    ext y; simp [example1, eq_comm, or_comm]
  rw [this, csSup_pair]

theorem example1_symmetric : example1.Symmetric where
  prior_half := rfl
  m1 := mirror
  m2 := mirror
  V_symm := fun q _ => by rw [example1_V, example1_V, max_comm]; congr 1; ring
  V_min := fun q _ h => by
    rw [example1_V, example1_V]
    rcases lt_or_gt_of_ne h with h | h
    · exact lt_max_of_lt_right (by norm_num; linarith)
    · exact lt_max_of_lt_left (by norm_num; linarith)
  V_pos := by rw [example1_V]; norm_num

/-- The theorem is not empty: with normal signals and two actions, every fine offer set has an
equilibrium with trade at `n` or more prices between 1/2 and 1. -/
theorem example1_many (n : ℕ) :
    ∃ δ > 0, ∀ P : Finset ℝ, 0 ∈ P → (∀ x ∈ Icc (1 / 2 : ℝ) 1, ∃ p ∈ P, |p - x| < δ) →
      ∃ offer acc wa wb, example1.IsEquilibrium P offer acc wa wb ∧
        ∃ T ⊆ P, n ≤ T.card ∧ ∀ p ∈ T, 1 / 2 < p ∧ p < 1 ∧ 0 < example1.tradeProb offer acc p := by
  have h := trade_at_many_prices example1_symmetric n
  have h1 : example1.V (1 / 2) = 1 / 2 := by rw [example1_V]; norm_num
  have h2 : example1.V 0 = 1 := by rw [example1_V]; norm_num
  have h3 : example1.V 1 = 1 := by rw [example1_V]; norm_num
  rw [h1, h2, h3, min_self] at h
  exact h

end BondEraslan

#print axioms BondEraslan.trade_at_many_prices
#print axioms BondEraslan.example1_many
