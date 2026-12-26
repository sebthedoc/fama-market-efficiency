import Mathlib

/-!
Pagano and Roell (1996), J. Finance 51(2), p. 597, second open question, arbitrary laws.

The value has any symmetric law `G` with finite mean, a noise order any symmetric law `F` with finite
mean, both on the whole real line: discrete, continuous or mixed. One insider knows the value; there
are `m ≥ 1` noise traders. Dealer market: each order is priced alone. Transparent auction: all `m+1`
orders are seen, without names. The insider's (mixed) strategy is a symmetric equilibrium strategy in
each market. Theorem `PRG.main`: the average expected payment of a noise trader is not higher in the
auction. No density and no finiteness of the set of sizes is assumed. (Finite laws: Main.lean.)

Assumptions that the print does not state: `E|V X|` finite, `E|Y|` finite, and the insider's expected
price in the auction exists at every order. That all payments are integrable is proved, not assumed.
`PRG.Example`: the assumptions can be met, for every symmetric law with a second moment, normal laws
included.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PRG

/-- The `m` noise orders: independent, each with law `F`. -/
noncomputable abbrev noise (F : Measure ℝ) (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => F

/-- Joint law of value, insider's order, and the noise orders: `((V, X), (Y₁, …, Y_m))`.
`V` has law `G`, `X` is drawn from `k V`, the noise orders are independent of both. -/
noncomputable abbrev joint (G F : Measure ℝ) (k : Kernel ℝ ℝ) (m : ℕ) :
    Measure ((ℝ × ℝ) × (Fin m → ℝ)) := (G ⊗ₘ k).prod (noise F m)

/-- all `m+1` orders, the insider's at place `0` -/
def orders {m : ℕ} (ω : (ℝ × ℝ) × (Fin m → ℝ)) : Fin (m+1) → ℝ := Fin.cons ω.1.2 ω.2

/-- The primitives: `G` is the law of the value, `F` the law of a noise order. Both are arbitrary
symmetric laws on the real line with a finite mean (which is then `0`). -/
structure Env (G F : Measure ℝ) : Prop where
  probG : IsProbabilityMeasure G
  probF : IsProbabilityMeasure F
  symG : G.map (fun v => -v) = G
  symF : F.map (fun y => -y) = F
  intV : Integrable (fun v => v) G
  intY : Integrable (fun y => y) F

/-- A mixed strategy: the order of type `v` has law `k v`. Symmetric as in Assumption X(i),
and with finite `E|V X|`. -/
structure Strat (G : Measure ℝ) (k : Kernel ℝ ℝ) : Prop where
  markov : IsMarkovKernel k
  sym : ∀ᵐ v ∂G, k (-v) = (k v).map (fun x => -x)
  intVX : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (G ⊗ₘ k)

/-- `k` is optimal against the insider's expected price `p`: for almost every pair of a value and an
order used, no order `x'` whatsoever does better. -/
def Best (G : Measure ℝ) (k : Kernel ℝ ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ᵐ z ∂(G ⊗ₘ k), ∀ x' : ℝ, x' * (z.1 - p x') ≤ z.2 * (z.1 - p z.2)

/-- Dealer market: each order is priced alone, at the expected value given that order (weak form of
Bayes' rule: the insider's order and every noise order are met by the same price function). -/
structure DealerPrice (G F : Measure ℝ) (k : Kernel ℝ ℝ) (m : ℕ) (P : ℝ → ℝ) : Prop where
  meas : Measurable P
  intX : Integrable (fun ω => P ω.1.2) (joint G F k m)
  intY : ∀ j, Integrable (fun ω => P (ω.2 j)) (joint G F k m)
  bayes : ∀ φ : ℝ → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
    ∫ ω, (φ ω.1.2 * P ω.1.2 + ∑ j, φ (ω.2 j) * P (ω.2 j)) ∂(joint G F k m)
      = ∫ ω, ω.1.1 * (φ ω.1.2 + ∑ j, φ (ω.2 j)) ∂(joint G F k m)

/-- a function of the orders that does not see who sent them -/
def Anon {m : ℕ} (φ : (Fin (m+1) → ℝ) → ℝ) : Prop :=
  ∀ (e : Equiv.Perm (Fin (m+1))) z, φ (z ∘ e) = φ z

/-- Transparent auction: the price is the expected value given all orders without names. -/
structure AuctionPrice (G F : Measure ℝ) (k : Kernel ℝ ℝ) (m : ℕ)
    (P : (Fin (m+1) → ℝ) → ℝ) : Prop where
  meas : Measurable P
  anon : Anon P
  int : Integrable (fun ω => P (orders ω)) (joint G F k m)
  bayes : ∀ φ : (Fin (m+1) → ℝ) → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) → Anon φ →
    ∫ ω, φ (orders ω) * P (orders ω) ∂(joint G F k m) = ∫ ω, φ (orders ω) * ω.1.1 ∂(joint G F k m)

/-- the insider's expected price for order `x` in the auction -/
noncomputable def expP (F : Measure ℝ) (m : ℕ) (P : (Fin (m+1) → ℝ) → ℝ) (x : ℝ) : ℝ :=
  ∫ y, P (Fin.cons x y) ∂(noise F m)

/-- average (over the `m` noise traders) expected payment, dealer market -/
noncomputable def costD (G F : Measure ℝ) (k : Kernel ℝ ℝ) (m : ℕ) (P : ℝ → ℝ) : ℝ :=
  (∫ ω, ∑ j, ω.2 j * P (ω.2 j) ∂(joint G F k m)) / m

/-- average (over the `m` noise traders) expected payment, transparent auction -/
noncomputable def costA (G F : Measure ℝ) (k : Kernel ℝ ℝ) (m : ℕ) (P : (Fin (m+1) → ℝ) → ℝ) : ℝ :=
  (∫ ω, ∑ j, ω.2 j * P (orders ω) ∂(joint G F k m)) / m

end PRG

namespace PRG
/-- Bayes' rule extends from bounded test functions to all with a finite `E|ψ V|`. -/
lemma extend {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] (ν : Measure E) (M : Measure Ω)
    (Z : Ω → E) (hZ : Measurable Z) (V : Ω → ℝ) (hV : Integrable V M) (P : E → ℝ) (hP : Measurable P)
    (hPi : Integrable P ν) (A : (E → ℝ) → Prop)
    (bayes : ∀ φ : E → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) → A φ →
      ∫ x, φ x * P x ∂ν = ∫ ω, φ (Z ω) * V ω ∂M)
    (ψ : E → ℝ) (hψ : Measurable ψ) (hA : ∀ f : ℝ → ℝ → ℝ, A fun x => f (ψ x) (P x))
    (hi : Integrable (fun ω => ψ (Z ω) * V ω) M) :
    Integrable (fun x => ψ x * P x) ν ∧ ∫ x, ψ x * P x ∂ν = ∫ ω, ψ (Z ω) * V ω ∂M := by
  let S : ℕ → Set E := fun n => {x | |ψ x| ≤ n}
  have mS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le hψ.abs measurable_const
  have cov : AECover ν atTop S :=
    ⟨.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge |ψ x|
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN.trans (by exact_mod_cast hn), mS⟩
  have cov' : AECover M atTop (fun n => Z ⁻¹' S n) :=
    ⟨.of_forall fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge |ψ (Z x)|
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN.trans (by exact_mod_cast hn), fun n => hZ (mS n)⟩
  have on : ∀ n, IntegrableOn (fun x => ψ x * P x) (S n) ν := fun n => by
    refine Integrable.mono' (hPi.norm.const_mul (n:ℝ)).integrableOn (hψ.mul hP).aestronglyMeasurable ?_
    refine (ae_restrict_iff' (mS n)).2 (.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have trunc : ∀ n (s : ℝ → ℝ → ℝ), Measurable (fun x => s (ψ x) (P x)) → (∀ a b, |s a b| ≤ |a|) →
      ∫ x in S n, s (ψ x) (P x) * P x ∂ν = ∫ ω in Z ⁻¹' S n, s (ψ (Z ω)) (P (Z ω)) * V ω ∂M := by
    intro n s ms hs
    have h := bayes (fun x => (fun a b => if |a| ≤ (n:ℝ) then s a b else 0) (ψ x) (P x))
      (Measurable.ite (mS n) ms measurable_const)
      ⟨n, fun x => by
        dsimp only; split_ifs with h
        · exact (hs _ _).trans h
        · simp⟩ (hA (fun a b => if |a| ≤ (n:ℝ) then s a b else 0))
    rw [← integral_indicator (mS n), ← integral_indicator (hZ (mS n))]
    convert h using 2
    · funext x; by_cases hx : |ψ x| ≤ n
      · rw [Set.indicator_of_mem (show x ∈ S n from hx)]; simp [hx]
      · rw [Set.indicator_of_notMem (show x ∉ S n from hx)]; simp [hx]
    · funext x; by_cases hx : |ψ (Z x)| ≤ n
      · rw [Set.indicator_of_mem (show x ∈ Z ⁻¹' S n from hx)]; simp [hx]
      · rw [Set.indicator_of_notMem (show x ∉ Z ⁻¹' S n from hx)]; simp [hx]
  have bound : ∀ n, ∫ x in S n, ‖ψ x * P x‖ ∂ν ≤ ∫ ω, |ψ (Z ω) * V ω| ∂M := by
    intro n
    let s : ℝ → ℝ → ℝ := fun a b => if 0 ≤ b then |a| else -|a|
    have ms : Measurable (fun x => s (ψ x) (P x)) :=
      Measurable.ite (measurableSet_le measurable_const hP) hψ.abs hψ.abs.neg
    have hs : ∀ a b, |s a b| = |a| := by intro a b; dsimp only [s]; split_ifs <;> simp
    have e : ∀ x, ‖ψ x * P x‖ = s (ψ x) (P x) * P x := by
      intro x; rw [Real.norm_eq_abs, abs_mul]; dsimp only [s]; split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (not_le.1 h)]; ring
    simp_rw [e]
    rw [trunc n s ms fun a b => (hs a b).le]
    have i1 : Integrable (fun ω => s (ψ (Z ω)) (P (Z ω)) * V ω) M := by
      refine hi.norm.mono' ((ms.comp hZ).aestronglyMeasurable.mul hV.1) (.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hs]
    calc _ ≤ ∫ ω in Z ⁻¹' S n, |ψ (Z ω) * V ω| ∂M := by
          refine integral_mono i1.integrableOn hi.abs.integrableOn fun ω => ?_
          refine (le_abs_self _).trans ?_
          simp only [abs_mul, hs, le_refl]
      _ ≤ _ := setIntegral_le_integral hi.abs (.of_forall fun ω => abs_nonneg _)
  have I := cov.integrable_of_integral_norm_bounded _ on (.of_forall bound)
  refine ⟨I, tendsto_nhds_unique (cov.integral_tendsto_of_countably_generated I) ?_⟩
  have t := cov'.integral_tendsto_of_countably_generated hi
  refine t.congr fun n => (trunc n (fun a _ => a) hψ fun a _ => le_rfl).symm
end PRG

namespace PRG
variable {G F : Measure ℝ} {k : Kernel ℝ ℝ} {m : ℕ}

lemma int_odd {μ : Measure ℝ} (h : μ.map (fun v => -v) = μ) (f : ℝ → ℝ) (hf : ∀ x, f (-x) = - f x) :
    ∫ v, f v ∂μ = 0 := by
  have : ∫ v, f v ∂μ = - ∫ v, f v ∂μ := by
    conv_lhs => rw [← h]
    have e := (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := μ) f
    have e' : ∫ y, f y ∂(μ.map fun v => -v) = ∫ x, f (-x) ∂μ := e
    rw [e']; simp_rw [hf]; rw [integral_neg]
  linarith

/-- the joint law of value and order is symmetric -/
lemma sym_joint (E : Env G F) (S : Strat G k) :
    (G ⊗ₘ k).map (fun z : ℝ × ℝ => (-z.1, -z.2)) = G ⊗ₘ k := by
  have := E.probG; have := S.markov
  have mn : Measurable (fun z : ℝ × ℝ => (-z.1, -z.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply mn hs, Measure.compProd_apply (mn hs), Measure.compProd_apply hs]
  conv_rhs => rw [← E.symG]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_neg]
  refine lintegral_congr_ae ?_
  filter_upwards [S.sym] with v hv
  rw [hv, Measure.map_apply measurable_neg (measurable_prodMk_left hs)]
  rfl

lemma V_int (E : Env G F) (S : Strat G k) : Integrable (fun z : ℝ × ℝ => z.1) (G ⊗ₘ k) := by
  have := E.probG; have := S.markov
  have h : (G ⊗ₘ k).map Prod.fst = G := Measure.fst_compProd G k
  have i := E.intV; rw [← h] at i
  exact i.comp_measurable measurable_fst

lemma V_mean (E : Env G F) (S : Strat G k) : ∫ z, z.1 ∂(G ⊗ₘ k) = 0 := by
  have := E.probG; have := S.markov
  have h : (G ⊗ₘ k).map Prod.fst = G := Measure.fst_compProd G k
  rw [← integral_map (f := fun v : ℝ => v) measurable_fst.aemeasurable (by fun_prop), h]
  exact int_odd E.symG _ fun x => rfl

/-- Signs: an order and the value behind it have the same sign. -/
lemma sign (E : Env G F) (S : Strat G k) (p : ℝ → ℝ) (hB : Best G k p) :
    ∀ᵐ z ∂(G ⊗ₘ k), 0 ≤ z.2 * z.1 := by
  have mn : Measurable (fun z : ℝ × ℝ => (-z.1, -z.2)) := by fun_prop
  have h2 : ∀ᵐ z ∂(G ⊗ₘ k), ∀ x' : ℝ, x' * (-z.1 - p x') ≤ -z.2 * (-z.1 - p (-z.2)) := by
    have h := hB; unfold Best at h; rw [← sym_joint E S] at h
    exact ae_of_ae_map mn.aemeasurable h
  filter_upwards [hB, h2] with z a b
  have a := a (-z.2); have b := b z.2
  nlinarith

/-- Dealer market, Bayes' rule in one line: the noise orders carry no value. -/
lemma dealer_red (E : Env G F) (S : Strat G k) {P : ℝ → ℝ} (D : DealerPrice G F k m P) :
    Integrable P ((G ⊗ₘ k).map Prod.snd + (m : ℝ≥0∞) • F) ∧
    ∀ φ : ℝ → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) → True →
      ∫ x, φ x * P x ∂((G ⊗ₘ k).map Prod.snd + (m : ℝ≥0∞) • F) = ∫ z, φ z.2 * z.1 ∂(G ⊗ₘ k) := by
  have := E.probG; have := E.probF; have := S.markov
  have i1 : Integrable (fun z : ℝ × ℝ => P z.2) (G ⊗ₘ k) := by
    have h := D.intX
    have e : (joint G F k m).map Prod.fst = G ⊗ₘ k := by
      rw [Measure.map_fst_prod]; simp
    rw [← e]
    exact (integrable_map_measure (by exact (D.meas.comp measurable_snd).aestronglyMeasurable)
      measurable_fst.aemeasurable).2 h
  have ex : ∀ j : Fin m, (joint G F k m).map (fun ω => ω.2 j) = F := by
    intro j
    rw [show (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => ω.2 j) = (Function.eval j) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod]
    simp [(measurePreserving_eval (fun _ : Fin m => F) j).map_eq]
  have i2 : 0 < m → Integrable P F := by
    intro hm
    have h := D.intY ⟨0, hm⟩
    rw [← ex ⟨0, hm⟩]
    exact (integrable_map_measure D.meas.aestronglyMeasurable (by fun_prop)).2 h
  have i1' : Integrable P ((G ⊗ₘ k).map Prod.snd) :=
    (integrable_map_measure D.meas.aestronglyMeasurable measurable_snd.aemeasurable).2 i1
  have i2' : Integrable P ((m : ℝ≥0∞) • F) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · exact (i2 h).smul_measure (by simp)
  refine ⟨i1'.add_measure i2', ?_⟩
  rintro φ mφ ⟨C, hC⟩ -
  have bd : ∀ {μ : Measure ℝ}, Integrable P μ → Integrable (fun x => φ x * P x) μ := fun h =>
    h.bdd_mul mφ.aestronglyMeasurable (.of_forall fun x => by simpa using hC x)
  have b := D.bayes φ mφ ⟨C, hC⟩
  have jx : Integrable (fun ω => φ ω.1.2 * P ω.1.2) (joint G F k m) :=
    D.intX.bdd_mul (c := C) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _)
  have jy : ∀ j, Integrable (fun ω => φ (ω.2 j) * P (ω.2 j)) (joint G F k m) := fun j =>
    (D.intY j).bdd_mul (c := C) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _)
  have jv : Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => ω.1.1) (joint G F k m) :=
    (V_int E S).comp_fst _
  have jvx : Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => ω.1.1 * φ ω.1.2) (joint G F k m) :=
    jv.mul_bdd (c := C) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _)
  have jvy : ∀ j, Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => ω.1.1 * φ (ω.2 j)) (joint G F k m) :=
    fun j => jv.mul_bdd (c := C) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _)
  rw [integral_add jx (integrable_finsetSum _ fun j _ => jy j), integral_finsetSum _ fun j _ => jy j] at b
  simp_rw [mul_add, Finset.mul_sum] at b
  rw [integral_add jvx (integrable_finsetSum _ fun j _ => jvy j),
    integral_finsetSum _ fun j _ => jvy j] at b
  have z : ∀ j, ∫ ω, ω.1.1 * φ (ω.2 j) ∂(joint G F k m) = 0 := by
    intro j
    have := integral_prod_mul (μ := G ⊗ₘ k) (ν := noise F m) (fun z : ℝ × ℝ => z.1) (fun y => φ (y j))
    rw [this, V_mean E S, zero_mul]
  have y : ∀ j, ∫ ω, φ (ω.2 j) * P (ω.2 j) ∂(joint G F k m) = ∫ x, φ x * P x ∂F := by
    intro j
    conv_rhs => rw [← ex j]
    exact (integral_map (f := fun x => φ x * P x) (by fun_prop) (mφ.mul D.meas).aestronglyMeasurable).symm
  have x1 : ∫ ω, φ ω.1.2 * P ω.1.2 ∂(joint G F k m) = ∫ x, φ x * P x ∂((G ⊗ₘ k).map Prod.snd) := by
    rw [integral_map (f := fun x => φ x * P x) measurable_snd.aemeasurable
      (mφ.mul D.meas).aestronglyMeasurable]
    have := integral_fun_fst (μ := G ⊗ₘ k) (ν := noise F m) (fun z : ℝ × ℝ => φ z.2 * P z.2)
    simpa using this
  have x2 : ∫ ω, ω.1.1 * φ ω.1.2 ∂(joint G F k m) = ∫ z, φ z.2 * z.1 ∂(G ⊗ₘ k) := by
    have := integral_fun_fst (μ := G ⊗ₘ k) (ν := noise F m) (fun z : ℝ × ℝ => z.1 * φ z.2)
    simp_rw [mul_comm (φ _)]; simpa using this
  simp only [z, y, x1, x2, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at b
  rw [integral_add_measure (bd i1') (bd i2'), integral_smul_measure, ← b]
  simp
end PRG

namespace PRG

lemma int_compProd {μ : Measure ℝ} [SFinite μ] {κ : Kernel ℝ ℝ} [IsSFiniteKernel κ] {f : ℝ × ℝ → ℝ}
    (h : Integrable f (μ ⊗ₘ κ)) : Integrable (fun x => ∫ y, f (x, y) ∂(κ x)) μ := by
  have := Integrable.integral_compProd (κ := Kernel.const Unit μ) (η := Kernel.prodMkLeft Unit κ)
    (a := ()) h
  simpa using this

/-- The value of an order: a regression function `u` of `V` on the order. -/
lemma regression (Λ : Measure (ℝ × ℝ)) [IsFiniteMeasure Λ] (hV : Integrable (fun z => z.1) Λ) :
    ∃ u : ℝ → ℝ, Measurable u ∧ Integrable u (Λ.map Prod.snd) ∧
      (∀ g : ℝ → ℝ, Measurable g → Integrable (fun z => g z.2 * z.1) Λ →
        Integrable (fun x => g x * u x) (Λ.map Prod.snd) ∧
        ∫ x, g x * u x ∂(Λ.map Prod.snd) = ∫ z, g z.2 * z.1 ∂Λ) := by
  let ρ : Measure (ℝ × ℝ) := Λ.map Prod.swap
  have hρ : ρ.fst = Λ.map Prod.snd := by
    simp only [ρ, Measure.fst]; rw [Measure.map_map measurable_fst measurable_swap]; rfl
  have dis : (Λ.map Prod.snd) ⊗ₘ ρ.condKernel = ρ := by rw [← hρ]; exact ρ.disintegrate _
  have tr : ∀ f : ℝ × ℝ → ℝ, Measurable f → (Integrable f ρ ↔ Integrable (fun z => f z.swap) Λ) :=
    fun f hf => integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable
  have tri : ∀ f : ℝ × ℝ → ℝ, Measurable f → ∫ z, f z ∂ρ = ∫ z, f z.swap ∂Λ :=
    fun f hf => integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable
  refine ⟨fun x => ∫ v, v ∂(ρ.condKernel x), ?_, ?_, ?_⟩
  · exact (StronglyMeasurable.integral_kernel (κ := ρ.condKernel) stronglyMeasurable_id).measurable
  · have h := (tr (fun z => z.2) measurable_snd).2 hV
    rw [← dis] at h
    exact int_compProd h
  · intro g mg hg
    have q : ∀ x, ∫ v, g x * v ∂(ρ.condKernel x) = g x * ∫ v, v ∂(ρ.condKernel x) := fun x =>
      integral_const_mul (g x) (fun v => v)
    have h := (tr (fun z => g z.1 * z.2) (by fun_prop)).2 hg
    have e := tri (fun z => g z.1 * z.2) (by fun_prop)
    rw [← dis] at h
    refine ⟨?_, ?_⟩
    · have := int_compProd h
      simpa only [q] using this
    · rw [← dis, Measure.integral_compProd h] at e
      simpa only [q, Prod.fst_swap, Prod.snd_swap] using e

/-- Lebesgue decomposition with a symmetric null set: outside `N` the orders of the insider have
the density `r` with respect to the noise orders. -/
lemma decomposition (H F : Measure ℝ) [IsProbabilityMeasure H] [IsProbabilityMeasure F]
    (hF : F.map (fun y => -y) = F) :
    ∃ N : Set ℝ, MeasurableSet N ∧ (∀ x, -x ∈ N ↔ x ∈ N) ∧ F N = 0 ∧
      ∃ r : ℝ → ℝ, Measurable r ∧ (∀ x, 0 ≤ r x) ∧
        H.restrict Nᶜ = F.withDensity (fun x => ENNReal.ofReal (r x)) := by
  obtain ⟨N₀, m0, h1, h2⟩ := H.mutuallySingular_singularPart F
  have ms : MeasurableSet (Neg.neg ⁻¹' N₀ᶜ : Set ℝ) := measurable_neg m0.compl
  have nF : F (Neg.neg ⁻¹' N₀ᶜ) = 0 := by
    have := h2; rw [← hF, Measure.map_apply measurable_neg m0.compl] at this; exact this
  refine ⟨N₀ᶜ ∪ Neg.neg ⁻¹' N₀ᶜ, m0.compl.union ms, ?_, measure_union_null h2 nF,
    fun x => (H.rnDeriv F x).toReal, (H.measurable_rnDeriv F).ennreal_toReal,
    fun x => ENNReal.toReal_nonneg, ?_⟩
  · intro x; simp [or_comm]
  · have e : F.withDensity (fun x => ENNReal.ofReal (H.rnDeriv F x).toReal)
        = F.withDensity (H.rnDeriv F) := by
      refine withDensity_congr_ae ?_
      filter_upwards [H.rnDeriv_lt_top F] with x hx using ENNReal.ofReal_toReal hx.ne
    rw [e]
    set N : Set ℝ := N₀ᶜ ∪ Neg.neg ⁻¹' N₀ᶜ
    have FN : F N = 0 := measure_union_null h2 nF
    conv_lhs => rw [H.haveLebesgueDecomposition_add F]
    rw [Measure.restrict_add]
    have a : (H.singularPart F).restrict Nᶜ = 0 := by
      rw [Measure.restrict_eq_zero]
      refine measure_mono_null ?_ h1
      intro x hx; by_contra h; exact hx (Or.inl h)
    have b : (F.withDensity (H.rnDeriv F)).restrict Nᶜ = F.withDensity (H.rnDeriv F) := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      refine (withDensity_absolutelyContinuous F _).ae_le ?_
      exact measure_eq_zero_iff_ae_notMem.1 FN
    rw [a, b, zero_add]

/-- transfer of integrals from the insider's orders outside `N` to the noise orders -/
lemma transfer {H F : Measure ℝ} {N : Set ℝ} {r : ℝ → ℝ} (mr : Measurable r) (r0 : ∀ x, 0 ≤ r x)
    (h : H.restrict Nᶜ = F.withDensity (fun x => ENNReal.ofReal (r x))) (g : ℝ → ℝ) :
    (Integrable (fun x => r x * g x) F ↔ IntegrableOn g Nᶜ H) ∧
      ∫ x in Nᶜ, g x ∂H = ∫ x, r x * g x ∂F := by
  have lt : ∀ᵐ x ∂F, ENNReal.ofReal (r x) < ∞ := .of_forall fun x => ENNReal.ofReal_lt_top
  constructor
  · unfold IntegrableOn
    rw [h, integrable_withDensity_iff_integrable_smul' mr.ennreal_ofReal lt]
    simp [ENNReal.toReal_ofReal (r0 _)]
  · rw [h, integral_withDensity_eq_integral_toReal_smul mr.ennreal_ofReal lt]
    simp [ENNReal.toReal_ofReal (r0 _)]
end PRG

namespace PRG
variable {G F : Measure ℝ} {k : Kernel ℝ ℝ} {m : ℕ}

lemma cons_meas (m : ℕ) : Measurable (fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m+1) → ℝ)) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

lemma cons_mp (F : Measure ℝ) [IsProbabilityMeasure F] (m : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m+1) → ℝ))
      (F.prod (noise F m)) (noise F (m+1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => F) 0).symm
  convert h using 1
  funext p; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma perm_mp (F : Measure ℝ) [IsProbabilityMeasure F] (n : ℕ) (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun z : Fin n → ℝ => z ∘ e) (noise F n) (noise F n) := by
  have me : Measurable (fun z : Fin n → ℝ => z ∘ e) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  refine ⟨me, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply me (MeasurableSet.univ_pi hs)]
  have : (fun z : Fin n → ℝ => z ∘ e) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => s (e.symm i) := by
    ext z; simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h i => by simpa using h (e i)⟩
  rw [this, Measure.pi_pi]
  exact Equiv.prod_comp e.symm fun i => F (s i)

/-- the insider's order and the noise orders -/
lemma q_mp [IsProbabilityMeasure G] [IsProbabilityMeasure F] [IsMarkovKernel k] :
    MeasurePreserving (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => (ω.1.2, ω.2)) (joint G F k m)
      (((G ⊗ₘ k).map Prod.snd).prod (noise F m)) :=
  (⟨measurable_snd, rfl⟩ : MeasurePreserving Prod.snd (G ⊗ₘ k) ((G ⊗ₘ k).map Prod.snd)).prod
    (MeasurePreserving.id (noise F m))

set_option maxHeartbeats 1600000 in
/-- Bayes' rule for the auction, read as an identity between densities. -/
lemma price_ae [IsProbabilityMeasure G] [IsProbabilityMeasure F] [IsMarkovKernel k]
    (hV : Integrable (fun z : ℝ × ℝ => z.1) (G ⊗ₘ k)) {P : (Fin (m+1) → ℝ) → ℝ}
    (A : AuctionPrice G F k m P) {N : Set ℝ} (mN : MeasurableSet N) (FN : F N = 0)
    {r u : ℝ → ℝ} (mr : Measurable r) (r0 : ∀ x, 0 ≤ r x) (mu : Measurable u)
    (dec : ((G ⊗ₘ k).map Prod.snd).restrict Nᶜ = F.withDensity (fun x => ENNReal.ofReal (r x)))
    (iu : Integrable u ((G ⊗ₘ k).map Prod.snd)) (iru : Integrable (fun x => r x * u x) F)
    (reg : ∀ g : ℝ → ℝ, Measurable g → Integrable (fun z => g z.2 * z.1) (G ⊗ₘ k) →
        ∫ x, g x * u x ∂((G ⊗ₘ k).map Prod.snd) = ∫ z, g z.2 * z.1 ∂(G ⊗ₘ k)) :
    ∀ᵐ q ∂(F.prod (noise F m)), P (Fin.cons q.1 q.2) * (r q.1 + ∑ j, r (q.2 j))
      = r q.1 * u q.1 + ∑ j, r (q.2 j) * u (q.2 j) := by
  set H := (G ⊗ₘ k).map Prod.snd with hH
  have pH : IsProbabilityMeasure H := ⟨by rw [hH, Measure.map_apply measurable_snd .univ]; simp⟩
  let c : ℝ × (Fin m → ℝ) → (Fin (m+1) → ℝ) := fun p => Fin.cons p.1 p.2
  have mc : Measurable c := cons_meas m
  have qm := q_mp (G := G) (F := F) (k := k) (m := m)
  -- transfer on the product
  have base : (H.prod (noise F m)).restrict (Prod.fst ⁻¹' Nᶜ)
      = (F.prod (noise F m)).withDensity (fun p => ENNReal.ofReal (r p.1)) := by
    have : (Prod.fst ⁻¹' Nᶜ : Set (ℝ × (Fin m → ℝ))) = Nᶜ ×ˢ Set.univ := by ext; simp
    rw [this, ← Measure.prod_restrict, Measure.restrict_univ, dec,
      prod_withDensity_left mr.ennreal_ofReal]
  have mr1 : Measurable (fun p : ℝ × (Fin m → ℝ) => ENNReal.ofReal (r p.1)) := by fun_prop
  have lt : ∀ᵐ p ∂(F.prod (noise F m)), ENNReal.ofReal (r p.1) < ∞ :=
    .of_forall fun x => ENNReal.ofReal_lt_top
  have trI : ∀ g : ℝ × (Fin m → ℝ) → ℝ, Integrable g (H.prod (noise F m)) →
      Integrable (fun p => r p.1 * g p) (F.prod (noise F m)) := by
    intro g hg
    have h := hg.integrableOn (s := Prod.fst ⁻¹' Nᶜ)
    unfold IntegrableOn at h
    rw [base, integrable_withDensity_iff_integrable_smul' mr1 lt] at h
    simpa [ENNReal.toReal_ofReal (r0 _)] using h
  have trE : ∀ g : ℝ × (Fin m → ℝ) → ℝ, ∫ p in Prod.fst ⁻¹' Nᶜ, g p ∂(H.prod (noise F m))
      = ∫ p, r p.1 * g p ∂(F.prod (noise F m)) := by
    intro g
    rw [base, integral_withDensity_eq_integral_toReal_smul mr1 lt]
    simp [ENNReal.toReal_ofReal (r0 _)]
  -- noise orders are not in N
  have outN : ∀ᵐ p ∂(H.prod (noise F m)), ∀ j, p.2 j ∉ N := by
    have a : ∀ᵐ y ∂(noise F m), ∀ j, y j ∉ N := ae_all_iff.2 fun j =>
      (measurePreserving_eval (fun _ : Fin m => F) j).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 FN)
    exact Measure.quasiMeasurePreserving_snd.ae a
  have iPH : Integrable (fun p => P (c p)) (H.prod (noise F m)) :=
    (qm.integrable_comp (A.meas.comp mc).aestronglyMeasurable).1 A.int
  -- the value seen through the insider's order
  have T2 : ∀ g : ℝ × (Fin m → ℝ) → ℝ, Measurable g → (∃ C, ∀ p, |g p| ≤ C) →
      ∫ ω, g (ω.1.2, ω.2) * ω.1.1 ∂(joint G F k m) = ∫ p, g p * u p.1 ∂(H.prod (noise F m)) := by
    rintro g mg ⟨C, hC⟩
    have i1 : Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => g (ω.1.2, ω.2) * ω.1.1) (joint G F k m) :=
      (hV.comp_fst _).bdd_mul (c := C) (Measurable.aestronglyMeasurable (by fun_prop))
        (.of_forall fun x => by simpa using hC _)
    have i2 : Integrable (fun p => g p * u p.1) (H.prod (noise F m)) :=
      (iu.comp_fst _).bdd_mul (c := C) mg.aestronglyMeasurable (.of_forall fun x => by simpa using hC _)
    rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have mgy : Measurable fun x => g (x, y) := by fun_prop
    exact (reg (fun x => g (x, y)) mgy (hV.bdd_mul (c := C)
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _))).symm
  -- Bayes' rule on the noise orders
  have A1 : ∀ φ : (Fin (m+1) → ℝ) → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) → Anon φ →
      ∫ p, r p.1 * (φ (c p) * P (c p)) ∂(F.prod (noise F m))
        = ∫ p, r p.1 * (φ (c p) * u p.1) ∂(F.prod (noise F m)) := by
    classical
    rintro φ mφ ⟨C, hC⟩ aφ
    let B : Set (Fin (m+1) → ℝ) := {z | ∀ i, z i ∉ N}
    have mB : MeasurableSet B := by
      have : B = ⋂ i, (fun z : Fin (m+1) → ℝ => z i) ⁻¹' Nᶜ := by ext; simp [B]
      rw [this]; exact MeasurableSet.iInter fun i => measurable_pi_apply i mN.compl
    let φ' : (Fin (m+1) → ℝ) → ℝ := B.indicator φ
    have mφ' : Measurable φ' := mφ.indicator mB
    have bφ' : ∀ z, |φ' z| ≤ C := fun z => by
      by_cases h : z ∈ B
      · simpa [φ', h] using hC z
      · simpa [φ', h] using (abs_nonneg _).trans (hC z)
    have aφ' : Anon φ' := by
      intro e z
      have : z ∘ e ∈ B ↔ z ∈ B :=
        ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩
      by_cases h : z ∈ B
      · simp only [φ', Set.indicator_of_mem h, Set.indicator_of_mem (this.2 h), aφ e z]
      · simp only [φ', Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (this.1 h'))]
    have b := A.bayes φ' mφ' ⟨C, bφ'⟩ aφ'
    have b1 : ∫ ω, φ' (orders ω) * P (orders ω) ∂(joint G F k m)
        = ∫ p, φ' (c p) * P (c p) ∂(H.prod (noise F m)) := by
      rw [← qm.map_eq, integral_map (f := fun p => φ' (c p) * P (c p)) qm.measurable.aemeasurable
        ((mφ'.comp mc).mul (A.meas.comp mc)).aestronglyMeasurable]
      rfl
    have b2 := T2 (fun p => φ' (c p)) (mφ'.comp mc) ⟨C, fun p => bφ' _⟩
    have cut : ∀ g : ℝ × (Fin m → ℝ) → ℝ, ∫ p, φ' (c p) * g p ∂(H.prod (noise F m))
        = ∫ p in Prod.fst ⁻¹' Nᶜ, φ (c p) * g p ∂(H.prod (noise F m)) := by
      intro g
      rw [← integral_indicator (measurable_fst mN.compl)]
      refine integral_congr_ae ?_
      filter_upwards [outN] with p hp
      by_cases h : p.1 ∈ N
      · have : c p ∉ B := fun h' => (h' 0) (by simpa [c] using h)
        simp [φ', this, h]
      · have : c p ∈ B := by
          intro i; refine Fin.cases ?_ (fun j => ?_) i
          · simpa [c] using h
          · simpa [c] using hp j
        simp [φ', this, h]
    rw [← trE, ← trE, ← cut fun p => P (c p), ← cut fun p => u p.1, ← b1, ← b2]
    exact b
  -- on all orders at once
  have cm := cons_mp F m
  have iP0 : Integrable (fun z : Fin (m+1) → ℝ => P z * r (z 0)) (noise F (m+1)) := by
    refine (cm.integrable_comp (A.meas.mul (mr.comp (measurable_pi_apply 0))).aestronglyMeasurable).1 ?_
    refine (trI _ iPH).congr (.of_forall fun p => ?_)
    simp [c, mul_comm]
  have iP : ∀ i, Integrable (fun z : Fin (m+1) → ℝ => P z * r (z i)) (noise F (m+1)) := by
    intro i
    have := ((perm_mp F (m+1) (Equiv.swap 0 i)).integrable_comp iP0.1).2 iP0
    refine this.congr (.of_forall fun z => ?_)
    change P (z ∘ _) * r ((z ∘ _) 0) = _
    rw [A.anon]; simp
  have iU : ∀ i, Integrable (fun z : Fin (m+1) → ℝ => r (z i) * u (z i)) (noise F (m+1)) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin (m+1) => F) iru
  let f : (Fin (m+1) → ℝ) → ℝ := fun z => ∑ i, (P z * r (z i) - r (z i) * u (z i))
  have mP := A.meas
  have mf : Measurable f := by fun_prop
  have fi : Integrable f (noise F (m+1)) := integrable_finsetSum _ fun i _ => (iP i).sub (iU i)
  have af : Anon f := by
    intro e z; simp only [f, A.anon e z, Function.comp]
    exact Equiv.sum_comp e fun i => P z * r (z i) - r (z i) * u (z i)
  let φ : (Fin (m+1) → ℝ) → ℝ := fun z => if 0 ≤ f z then 1 else -1
  have mφ : Measurable φ := Measurable.ite (measurableSet_le measurable_const mf) measurable_const measurable_const
  have aφ : Anon φ := fun e z => by simp only [φ, af e z]
  have bφ : ∀ z, |φ z| ≤ 1 := fun z => by simp only [φ]; split_ifs <;> simp
  have each : ∀ i, ∫ z, φ z * (P z * r (z i) - r (z i) * u (z i)) ∂(noise F (m+1)) = 0 := by
    intro i
    have z0 : ∫ z, φ z * (P z * r (z 0) - r (z 0) * u (z 0)) ∂(noise F (m+1)) = 0 := by
      have h := A1 φ mφ ⟨1, bφ⟩ aφ
      have ms : Measurable fun z : Fin (m+1) → ℝ => φ z * (P z * r (z 0) - r (z 0) * u (z 0)) := by
        fun_prop
      rw [← cm.map_eq, integral_map cm.measurable.aemeasurable ms.aestronglyMeasurable]
      have j1 : Integrable (fun p => r p.1 * (φ (c p) * P (c p))) (F.prod (noise F m)) :=
        trI _ (iPH.bdd_mul (c := 1) (mφ.comp mc).aestronglyMeasurable
          (.of_forall fun x => by simpa using bφ _))
      have j2 : Integrable (fun p => r p.1 * (φ (c p) * u p.1)) (F.prod (noise F m)) :=
        trI _ ((iu.comp_fst _).bdd_mul (c := 1) (mφ.comp mc).aestronglyMeasurable
          (.of_forall fun x => by simpa using bφ _))
      rw [← sub_eq_zero, ← integral_sub j1 j2] at h
      rw [← h]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [c, Fin.cons_zero]; ring
    have pm := perm_mp F (m+1) (Equiv.swap 0 i)
    have ms : Measurable fun z : Fin (m+1) → ℝ => φ z * (P z * r (z i) - r (z i) * u (z i)) := by
      fun_prop
    rw [← pm.map_eq, integral_map pm.measurable.aemeasurable ms.aestronglyMeasurable, ← z0]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [A.anon (Equiv.swap 0 i) z, aφ (Equiv.swap 0 i) z]
  have tot : ∫ z, |f z| ∂(noise F (m+1)) = 0 := by
    have e : ∀ z, |f z| = ∑ i, φ z * (P z * r (z i) - r (z i) * u (z i)) := by
      intro z; rw [← Finset.mul_sum]; change |f z| = φ z * f z
      simp only [φ]; split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.1 h)]; ring
    simp_rw [e]
    have ii : ∀ i, Integrable (fun z => φ z * (P z * r (z i) - r (z i) * u (z i))) (noise F (m+1)) :=
      fun i => ((iP i).sub (iU i)).bdd_mul (c := 1) mφ.aestronglyMeasurable
        (.of_forall fun x => by simpa using bφ _)
    rw [integral_finsetSum _ fun i _ => ii i]
    exact Finset.sum_eq_zero fun i _ => each i
  have z := (integral_eq_zero_iff_of_nonneg (fun z => abs_nonneg (f z)) fi.abs).1 tot
  filter_upwards [cm.quasiMeasurePreserving.ae z] with q hq
  have hq : f (Fin.cons q.1 q.2) = 0 := by simpa using hq
  simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ] at hq
  linarith
end PRG

namespace PRG

lemma noise_neg (F : Measure ℝ) [IsProbabilityMeasure F] (hF : F.map (fun y => -y) = F) (m : ℕ) :
    MeasurePreserving (fun (y : Fin m → ℝ) j => -y j) (noise F m) (noise F m) :=
  measurePreserving_pi (fun _ => F) (fun _ => F) (f := fun _ y => -y)
    fun _ => ⟨measurable_neg, hF⟩

/-- Sign change of all noise orders, then Jensen's inequality for `1/(r x + R)`. -/
lemma jensen_ae (F : Measure ℝ) [IsProbabilityMeasure F] (hF : F.map (fun y => -y) = F) (m : ℕ)
    (r w : ℝ → ℝ) (mr : Measurable r) (mw : Measurable w) (r0 : ∀ x, 0 ≤ r x)
    (ir : Integrable r F) (r1 : ∫ x, r x ∂F ≤ 1) (iw : Integrable w F)
    (even : ∀ᵐ x ∂F, r (-x) = r x) (odd : ∀ᵐ x ∂F, w (-x) = - w x)
    (xw : ∀ᵐ x ∂F, 0 ≤ x * w x) (P : (Fin (m+1) → ℝ) → ℝ)
    (hP : ∀ᵐ q ∂(F.prod (noise F m)), P (Fin.cons q.1 q.2) * (r q.1 + ∑ j, r (q.2 j))
      = w q.1 + ∑ j, w (q.2 j)) :
    ∀ᵐ x ∂F, 0 < r x → x * w x ≤ (r x + m) * (x * expP F m P x) := by
  have mp := noise_neg F hF m
  have coord : ∀ {p : ℝ → Prop}, (∀ᵐ x ∂F, p x) → ∀ᵐ y ∂(noise F m), ∀ j, p (y j) := fun h =>
    ae_all_iff.2 fun j => (measurePreserving_eval (fun _ : Fin m => F) j).quasiMeasurePreserving.ae h
  let R : (Fin m → ℝ) → ℝ := fun y => ∑ j, r (y j)
  let W : (Fin m → ℝ) → ℝ := fun y => ∑ j, w (y j)
  have mR : Measurable R := by fun_prop
  have mW : Measurable W := by fun_prop
  have R0 : ∀ y, 0 ≤ R y := fun y => Finset.sum_nonneg fun j _ => r0 _
  have iR : Integrable R (noise F m) := integrable_finsetSum _ fun j _ => integrable_comp_eval ir
  have iW : Integrable W (noise F m) := integrable_finsetSum _ fun j _ => integrable_comp_eval iw
  have ER : ∫ y, R y ∂(noise F m) ≤ m := by
    have : ∫ y, R y ∂(noise F m) = m * ∫ x, r x ∂F := by
      simp only [R]
      rw [integral_finsetSum _ fun j _ => integrable_comp_eval ir]
      have : ∀ j : Fin m, ∫ y, r (y j) ∂(noise F m) = ∫ x, r x ∂F := fun j =>
        integral_comp_eval (μ := fun _ : Fin m => F) mr.aestronglyMeasurable
      simp [this]
    rw [this]; exact mul_le_of_le_one_right (Nat.cast_nonneg m) r1
  filter_upwards [Measure.ae_ae_of_ae_prod hP, xw] with x hx hxw hr
  set a := r x with ha
  have pos : ∀ y, 0 < a + R y := fun y => add_pos_of_pos_of_nonneg hr (R0 y)
  have b1 : ∀ y, |1 / (a + R y)| ≤ 1 / a := fun y => by
    rw [abs_of_pos (one_div_pos.2 (pos y))]
    exact one_div_le_one_div_of_le hr (by linarith [R0 y])
  have mE : Measurable fun y => 1 / (a + R y) := by fun_prop
  have iE : Integrable (fun y => 1 / (a + R y)) (noise F m) :=
    Integrable.of_bound mE.aestronglyMeasurable (1/a) (.of_forall fun y => by simpa using b1 y)
  have iO : Integrable (fun y => 1 / (a + R y) * W y) (noise F m) :=
    iW.bdd_mul (c := 1/a) mE.aestronglyMeasurable (.of_forall fun y => by simpa using b1 y)
  have e : expP F m P x = w x * ∫ y, 1 / (a + R y) ∂(noise F m) := by
    have O : ∫ y, 1 / (a + R y) * W y ∂(noise F m) = 0 := by
      have : ∫ y, 1 / (a + R y) * W y ∂(noise F m) = - ∫ y, 1 / (a + R y) * W y ∂(noise F m) := by
        conv_lhs => rw [← mp.map_eq]
        rw [integral_map (f := fun y => 1 / (a + R y) * W y) mp.measurable.aemeasurable
          (mE.mul mW).aestronglyMeasurable, ← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [coord even, coord odd] with y h1 h2
        simp only [R, W, h1, h2, Finset.sum_neg_distrib]; ring
      linarith
    unfold expP
    have : ∀ᵐ y ∂(noise F m), P (Fin.cons x y) = w x * (1 / (a + R y)) + 1 / (a + R y) * W y := by
      filter_upwards [hx] with y hy
      have := (pos y).ne'
      field_simp
      exact hy
    rw [integral_congr_ae this, integral_add (iE.const_mul _) iO, O, add_zero, integral_const_mul]
  set I := ∫ y, 1 / (a + R y) ∂(noise F m) with hI
  set d := a + (m:ℝ) with hd
  have dp : 0 < d := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have J : 1 / d ≤ I := by
    have t : ∫ y, (2 / d - a / d^2 - R y / d^2) ∂(noise F m) ≤ I := by
      refine integral_mono ((integrable_const _).sub (iR.div_const _)) iE fun y => ?_
      have h := pos y
      have : 1 / (a + R y) - (2 / d - a / d^2 - R y / d^2) = (d - (a + R y))^2 / ((a + R y) * d^2) := by
        field_simp; ring
      have : 0 ≤ (d - (a + R y))^2 / ((a + R y) * d^2) := by positivity
      dsimp only; linarith
    rw [integral_sub (integrable_const _) (iR.div_const _), integral_div] at t
    simp only [integral_const, probReal_univ, one_smul] at t
    have h : (∫ y, R y ∂(noise F m)) / d^2 ≤ m / d^2 := by gcongr
    have : 2 / d - a / d^2 - m / d^2 = 1 / d := by field_simp; rw [hd]; ring
    linarith
  have h1 : 1 ≤ d * I := by
    have := mul_le_mul_of_nonneg_left J dp.le
    rwa [mul_one_div_cancel dp.ne'] at this
  rw [e]
  nlinarith

/-- parity of a density from the parity of the functional it represents -/
lemma parity (F : Measure ℝ) [IsProbabilityMeasure F] (hF : F.map (fun y => -y) = F) (ε : ℝ)
    (h : ℝ → ℝ) (ih : Integrable h F)
    (H : ∀ s, MeasurableSet s → ∫ x in Neg.neg ⁻¹' s, h x ∂F = ε * ∫ x in s, h x ∂F) :
    ∀ᵐ x ∂F, h (-x) = ε * h x := by
  have mp : MeasurePreserving (fun y : ℝ => -y) F F := ⟨measurable_neg, hF⟩
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (mp.integrable_comp_of_integrable ih)
    (ih.const_mul ε) fun s hs _ => ?_
  rw [integral_const_mul, ← H s hs]
  have ms : MeasurableSet (Neg.neg ⁻¹' s : Set ℝ) := measurable_neg hs
  have := mp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding h (Neg.neg ⁻¹' s)
  rw [← this]
  congr 2
  ext x; simp
end PRG

namespace PRG
variable {G F : Measure ℝ} {k : Kernel ℝ ℝ} {m : ℕ}

/-- Step 2. Outside a null set `N` of the noise law the insider's orders have a density `r`, the
value given the order is `u`, and `r x (x u(x) - x p(x)) ≤ m x p(x)` wherever `r x > 0`. -/
lemma step2 (E : Env G F) (S : Strat G k) {P : (Fin (m+1) → ℝ) → ℝ} (A : AuctionPrice G F k m P)
    (hB : Best G k (expP F m P)) :
    ∃ N : Set ℝ, MeasurableSet N ∧ F N = 0 ∧ ∃ r u : ℝ → ℝ, Measurable r ∧ (∀ x, 0 ≤ r x) ∧
      Measurable u ∧
      ((G ⊗ₘ k).map Prod.snd).restrict Nᶜ = F.withDensity (fun x => ENNReal.ofReal (r x)) ∧
      (∀ g : ℝ → ℝ, Measurable g → Integrable (fun z => g z.2 * z.1) (G ⊗ₘ k) →
        Integrable (fun x => g x * u x) ((G ⊗ₘ k).map Prod.snd) ∧
        ∫ x, g x * u x ∂((G ⊗ₘ k).map Prod.snd) = ∫ z, g z.2 * z.1 ∂(G ⊗ₘ k)) ∧
      ∀ᵐ x ∂F, 0 < r x → x * (r x * u x) ≤ (r x + m) * (x * expP F m P x) := by
  have := E.probG; have := E.probF; have := S.markov
  set Λ := G ⊗ₘ k with hΛ
  set H := Λ.map Prod.snd with hH
  have pH : IsProbabilityMeasure H := ⟨by rw [hH, Measure.map_apply measurable_snd .univ]; simp⟩
  have hV : Integrable (fun z : ℝ × ℝ => z.1) Λ := V_int E S
  obtain ⟨u, mu, iu, reg⟩ := regression Λ hV
  obtain ⟨N, mN, sN, FN, r, mr, r0, dec⟩ := decomposition H F E.symF
  refine ⟨N, mN, FN, r, u, mr, r0, mu, dec, reg, ?_⟩
  have T := fun g => transfer mr r0 dec g
  have iw : Integrable (fun x => r x * u x) F := (T u).1.2 iu.integrableOn
  have ir : Integrable r F := by
    have := (T fun _ => 1).1.2 (integrable_const _); simpa using this
  have r1 : ∫ x, r x ∂F ≤ 1 := by
    have h := (T fun _ => 1).2
    simp only [mul_one] at h
    rw [← h]; simp only [integral_const, smul_eq_mul, mul_one]
    simp only [measureReal_restrict_apply_univ]; exact measureReal_le_one
  have mn : Measurable (fun z : ℝ × ℝ => (-z.1, -z.2)) := by fun_prop
  have flip : ∀ f : ℝ × ℝ → ℝ, Measurable f → ∫ z, f z ∂Λ = ∫ z, f (-z.1, -z.2) ∂Λ := by
    intro f mf
    conv_lhs => rw [hΛ, ← sym_joint E S]
    rw [integral_map mn.aemeasurable mf.aestronglyMeasurable]
  have even : ∀ᵐ x ∂F, r (-x) = r x := by
    refine (parity F E.symF 1 r ir ?_).mono fun x hx => by simpa using hx
    intro s hs
    have q : ∀ s, MeasurableSet s → ∫ x in s, r x ∂F = ∫ z, (Nᶜ ∩ s).indicator (fun _ => (1:ℝ)) z.2 ∂Λ := by
      intro s hs
      have h := (T (s.indicator fun _ => 1)).2
      rw [← integral_indicator mN.compl] at h
      rw [← integral_indicator hs]
      have e : ∀ x, s.indicator (fun x => r x) x = r x * s.indicator (fun _ => 1) x := by
        intro x; by_cases hx : x ∈ s <;> simp [hx]
      simp_rw [e]; rw [← h, hH, integral_map measurable_snd.aemeasurable
        ((measurable_const.indicator hs).indicator mN.compl).aestronglyMeasurable]
      simp_rw [Set.indicator_indicator]
    rw [q _ (measurable_neg hs), q _ hs, one_mul,
      flip (fun z => (Nᶜ ∩ s).indicator (fun _ => (1:ℝ)) z.2)
        ((measurable_const.indicator (mN.compl.inter hs)).comp measurable_snd)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hh : z.2 ∈ Nᶜ ∩ (Neg.neg ⁻¹' s : Set ℝ) ↔ -z.2 ∈ Nᶜ ∩ s := by simp [sN]
    by_cases h : z.2 ∈ Nᶜ ∩ (Neg.neg ⁻¹' s : Set ℝ)
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hh.1 h)]
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hh.2 h'))]
  have odd : ∀ᵐ x ∂F, r (-x) * u (-x) = - (r x * u x) := by
    refine (parity F E.symF (-1) (fun x => r x * u x) iw ?_).mono fun x hx => by linarith
    intro s hs
    have q : ∀ s, MeasurableSet s → ∫ x in s, r x * u x ∂F
        = ∫ z, (Nᶜ ∩ s).indicator (fun _ => (1:ℝ)) z.2 * z.1 ∂Λ := by
      intro s hs
      have mi : Measurable ((Nᶜ ∩ s).indicator (fun _ => (1:ℝ))) :=
        measurable_const.indicator (mN.compl.inter hs)
      rw [← (reg _ mi (hV.bdd_mul (c := 1) (mi.comp measurable_snd).aestronglyMeasurable
        (.of_forall fun z => by by_cases hx : z.2 ∈ Nᶜ ∩ s <;> simp [Set.indicator, hx]))).2]
      have h := (T (s.indicator u)).2
      rw [← integral_indicator mN.compl] at h
      rw [← integral_indicator hs]
      have e : ∀ x, s.indicator (fun x => r x * u x) x = r x * s.indicator u x := by
        intro x; by_cases hx : x ∈ s <;> simp [hx]
      simp_rw [e]; rw [← h]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases h1 : x ∈ N <;> by_cases h2 : x ∈ s <;> simp [h1, h2]
    have mi : Measurable ((Nᶜ ∩ s).indicator (fun _ => (1:ℝ))) :=
        measurable_const.indicator (mN.compl.inter hs)
    rw [q _ (measurable_neg hs), q _ hs, flip (fun z => (Nᶜ ∩ s).indicator (fun _ => (1:ℝ)) z.2 * z.1)
      ((mi.comp measurable_snd).mul measurable_fst), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hh : z.2 ∈ Nᶜ ∩ (Neg.neg ⁻¹' s : Set ℝ) ↔ -z.2 ∈ Nᶜ ∩ s := by simp [sN]
    by_cases h : z.2 ∈ Nᶜ ∩ (Neg.neg ⁻¹' s : Set ℝ)
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hh.1 h)]; ring
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hh.2 h'))]; ring
  have xu : ∀ᵐ x ∂H, 0 ≤ x * u x := by
    let s : Set ℝ := {x | x * u x < 0}
    have ms : MeasurableSet s := measurableSet_lt (measurable_id.mul mu) measurable_const
    let g : ℝ → ℝ := s.indicator fun x => x
    have mg : Measurable g := measurable_id.indicator ms
    have ig : Integrable (fun z : ℝ × ℝ => g z.2 * z.1) Λ := by
      refine S.intVX.mono ((mg.comp measurable_snd).mul measurable_fst).aestronglyMeasurable
        (.of_forall fun z => ?_)
      by_cases h : z.2 ∈ s
      · simp [g, h, mul_comm]
      · simp only [g, Set.indicator_of_notMem h, zero_mul, norm_zero]; positivity
    obtain ⟨i, e⟩ := reg g mg ig
    have pos : 0 ≤ ∫ z, g z.2 * z.1 ∂Λ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [sign E S _ hB] with z hz
      by_cases h : z.2 ∈ s <;> simp [g, h, hz]
    have np : ∀ x, 0 ≤ -(g x * u x) := fun x => by
      by_cases h : x ∈ s
      · have : x * u x < 0 := h
        simp only [g, Set.indicator_of_mem h]; linarith
      · simp [g, h]
    have z : ∫ x, -(g x * u x) ∂H = 0 := by
      have := integral_nonneg (μ := H) np
      rw [integral_neg] at this ⊢; linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg np i.neg).1 z] with x hx
    by_contra h
    have hs : x ∈ s := not_le.1 h
    have : x * u x < 0 := hs
    simp only [g, Set.indicator_of_mem hs, Pi.zero_apply] at hx
    linarith
  have xw : ∀ᵐ x ∂F, 0 ≤ x * (r x * u x) := by
    have h := ae_restrict_of_ae (s := Nᶜ) xu
    rw [dec, ae_withDensity_iff mr.ennreal_ofReal] at h
    filter_upwards [h] with x hx
    rcases (r0 x).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := hx (by simpa using h0)
      calc 0 ≤ r x * (x * u x) := mul_nonneg h0.le this
        _ = _ := by ring
  have hP := price_ae hV A mN FN mr r0 mu dec iu iw fun g mg hg => (reg g mg hg).2
  exact jensen_ae F E.symF m r (fun x => r x * u x) mr (mr.mul mu) r0 ir r1 iw even odd xw P hP
end PRG

namespace PRG
variable {G F : Measure ℝ} {k : Kernel ℝ ℝ} {m : ℕ}

/-- Dealer market: Bayes' rule for all test functions `1_T(x) x`, and what follows from it. -/
lemma dealer_all (E : Env G F) (S : Strat G k) (hm : 0 < m) {P : ℝ → ℝ} (D : DealerPrice G F k m P) :
    Integrable (fun z : ℝ × ℝ => z.2 * P z.2) (G ⊗ₘ k) ∧ Integrable (fun y => y * P y) F ∧
    ∀ T : Set ℝ, MeasurableSet T →
      ∫ z in Prod.snd ⁻¹' T, z.2 * (z.1 - P z.2) ∂(G ⊗ₘ k) = m * ∫ y in T, y * P y ∂F := by
  have := E.probG; have := E.probF; have := S.markov
  obtain ⟨iP, b⟩ := dealer_red E S D
  set H := (G ⊗ₘ k).map Prod.snd
  have m0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have iVX : Integrable (fun z : ℝ × ℝ => z.2 * z.1) (G ⊗ₘ k) := by
    simpa only [mul_comm] using S.intVX
  have ex : ∀ T : Set ℝ, MeasurableSet T →
      Integrable (fun x => T.indicator (fun x => x) x * P x) (H + (m : ℝ≥0∞) • F) ∧
      ∫ x, T.indicator (fun x => x) x * P x ∂(H + (m : ℝ≥0∞) • F)
        = ∫ z, T.indicator (fun x => x) z.2 * z.1 ∂(G ⊗ₘ k) := by
    intro T mT
    have mi : Measurable (T.indicator fun x : ℝ => x) := measurable_id.indicator mT
    refine extend _ (G ⊗ₘ k) Prod.snd measurable_snd (fun z => z.1) (V_int E S) P D.meas iP
      (fun _ => True) b _ mi (fun _ => trivial) ?_
    refine iVX.mono ((mi.comp measurable_snd).mul measurable_fst).aestronglyMeasurable
      (.of_forall fun z => ?_)
    by_cases h : z.2 ∈ T
    · simp [h]
    · simp only [Set.indicator_of_notMem h, zero_mul, norm_zero]; positivity
  have i0 := (ex Set.univ .univ).1
  simp only [Set.indicator_univ] at i0
  have iH : Integrable (fun x => x * P x) H := i0.left_of_add_measure
  have iF : Integrable (fun x => x * P x) F := by
    have h := i0.right_of_add_measure
    exact (integrable_smul_measure m0 (by simp)).1 h
  have iZ : Integrable (fun z : ℝ × ℝ => z.2 * P z.2) (G ⊗ₘ k) :=
    (integrable_map_measure (measurable_id.mul D.meas).aestronglyMeasurable
      measurable_snd.aemeasurable).1 iH
  refine ⟨iZ, iF, fun T mT => ?_⟩
  have h := (ex T mT).2
  have e1 : ∀ x, T.indicator (fun x => x) x * P x = T.indicator (fun x => x * P x) x := fun x => by
    by_cases h : x ∈ T <;> simp [h]
  simp_rw [e1] at h
  rw [integral_add_measure (iH.indicator mT) ((iF.smul_measure (by simp)).indicator mT),
    integral_smul_measure, integral_indicator mT, integral_indicator mT] at h
  have mT' : MeasurableSet (Prod.snd ⁻¹' T : Set (ℝ × ℝ)) := measurable_snd mT
  have e2 : ∫ z, T.indicator (fun x => x) z.2 * z.1 ∂(G ⊗ₘ k)
      = ∫ z in Prod.snd ⁻¹' T, z.2 * z.1 ∂(G ⊗ₘ k) := by
    rw [← integral_indicator mT']
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h : z.2 ∈ T <;> simp [Set.indicator, h]
  have e3 : ∫ x in T, x * P x ∂H = ∫ z in Prod.snd ⁻¹' T, z.2 * P z.2 ∂(G ⊗ₘ k) :=
    setIntegral_map mT (measurable_id.mul D.meas).aestronglyMeasurable measurable_snd.aemeasurable
  have e4 : ∫ z in Prod.snd ⁻¹' T, z.2 * (z.1 - P z.2) ∂(G ⊗ₘ k)
      = ∫ z in Prod.snd ⁻¹' T, z.2 * z.1 ∂(G ⊗ₘ k) - ∫ z in Prod.snd ⁻¹' T, z.2 * P z.2 ∂(G ⊗ₘ k) := by
    rw [← integral_sub iVX.integrableOn iZ.integrableOn]
    simp_rw [mul_sub]
  rw [e4, ← e2, ← h, ← e3]; simp

/-- Dealer market: no noise order has a negative expected cost. -/
lemma dealer_nonneg (E : Env G F) (S : Strat G k) (hm : 0 < m) {P : ℝ → ℝ}
    (D : DealerPrice G F k m P) (hB : Best G k P) : ∀ᵐ y ∂F, 0 ≤ y * P y := by
  have := E.probG; have := E.probF; have := S.markov
  obtain ⟨iZ, iF, h⟩ := dealer_all E S hm D
  let s : Set ℝ := {x | x * P x < 0}
  have ms : MeasurableSet s := measurableSet_lt (measurable_id.mul D.meas) measurable_const
  have a : 0 ≤ ∫ z in Prod.snd ⁻¹' s, z.2 * (z.1 - P z.2) ∂(G ⊗ₘ k) := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    refine (ae_restrict_iff' (measurable_snd ms)).2 ?_
    filter_upwards [sign E S P hB] with z hz hs
    have : z.2 * P z.2 < 0 := hs
    simp only [Pi.zero_apply]; linarith [mul_sub z.2 z.1 (P z.2)]
  rw [h s ms] at a
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have a' : 0 ≤ ∫ y in s, y * P y ∂F := nonneg_of_mul_nonneg_right a mp
  have np : ∀ x, 0 ≤ s.indicator (fun y => -(y * P y)) x := fun x =>
    Set.indicator_nonneg (fun y (hy : y * P y < 0) => by linarith) x
  have z : ∫ x, s.indicator (fun y => -(y * P y)) x ∂F = 0 := by
    have := integral_nonneg (μ := F) np
    rw [integral_indicator ms, integral_neg] at this ⊢; linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg np (iF.neg.indicator ms)).1 z] with x hx
  by_contra hc
  have hs : x ∈ s := not_le.1 hc
  have : x * P x < 0 := hs
  rw [Set.indicator_of_mem hs] at hx
  simp only [Pi.zero_apply] at hx; linarith

lemma orders_meas (m : ℕ) : Measurable (orders : (ℝ × ℝ) × (Fin m → ℝ) → (Fin (m+1) → ℝ)) := by
  unfold orders
  refine measurable_pi_iff.2 fun i => Fin.cases ?_ (fun j => ?_) i
  · exact measurable_snd.comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- Auction: Bayes' rule for all test functions with a finite `E|ψ V|`. -/
lemma auction_ext (E : Env G F) (S : Strat G k) {P : (Fin (m+1) → ℝ) → ℝ} (A : AuctionPrice G F k m P)
    (ψ : (Fin (m+1) → ℝ) → ℝ) (mψ : Measurable ψ) (aψ : Anon ψ)
    (hi : Integrable (fun ω => ψ (orders ω) * ω.1.1) (joint G F k m)) :
    Integrable (fun ω => ψ (orders ω) * P (orders ω)) (joint G F k m) ∧
      ∫ ω, ψ (orders ω) * P (orders ω) ∂(joint G F k m) = ∫ ω, ψ (orders ω) * ω.1.1 ∂(joint G F k m) := by
  have := E.probG; have := E.probF; have := S.markov
  have mo := orders_meas m
  have hP : Integrable P ((joint G F k m).map orders) :=
    (integrable_map_measure A.meas.aestronglyMeasurable mo.aemeasurable).2 A.int
  obtain ⟨a, b⟩ := extend ((joint G F k m).map orders) (joint G F k m) orders mo (fun ω => ω.1.1)
    ((V_int E S).comp_fst _) P A.meas hP Anon
    (fun φ mφ hφ aφ => by
      rw [integral_map (f := fun x => φ x * P x) mo.aemeasurable (mφ.mul A.meas).aestronglyMeasurable]
      exact A.bayes φ mφ hφ aφ)
    ψ mψ (fun f e z => by simp only [aψ e z, A.anon e z]) hi
  rw [integral_map (f := fun x => ψ x * P x) mo.aemeasurable (mψ.mul A.meas).aestronglyMeasurable] at b
  exact ⟨(integrable_map_measure (mψ.mul A.meas).aestronglyMeasurable mo.aemeasurable).1 a, b⟩

lemma XV_int (E : Env G F) (S : Strat G k) :
    Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => ω.1.2 * ω.1.1) (joint G F k m) := by
  have := E.probG; have := E.probF; have := S.markov
  have h : Integrable (fun z : ℝ × ℝ => z.2 * z.1) (G ⊗ₘ k) := by simpa only [mul_comm] using S.intVX
  exact h.comp_fst _

lemma YV_int (E : Env G F) (S : Strat G k) (j : Fin m) :
    Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => ω.2 j * ω.1.1) (joint G F k m) := by
  have := E.probG; have := E.probF; have := S.markov
  have h := (V_int E S).mul_prod (integrable_comp_eval (μ := fun _ : Fin m => F) (i := j) E.intY)
  simpa only [mul_comm] using h

/-- Auction: all expected payments are finite. This is derived, not assumed. -/
lemma auction_int (E : Env G F) (S : Strat G k) {P : (Fin (m+1) → ℝ) → ℝ} (A : AuctionPrice G F k m P) :
    ∀ i, Integrable (fun ω => orders ω i * P (orders ω)) (joint G F k m) := by
  have := E.probG; have := E.probF; have := S.markov
  have mo := orders_meas m
  have hi : Integrable (fun ω => (∑ i, |orders ω i|) * ω.1.1) (joint G F k m) := by
    have : (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => (∑ i, |orders ω i|) * ω.1.1)
        = fun ω => |ω.1.2| * ω.1.1 + ∑ j, |ω.2 j| * ω.1.1 := by
      funext ω; simp only [orders, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_mul, Finset.sum_mul]
    rw [this]
    have h1 : Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => |ω.1.2| * ω.1.1) (joint G F k m) :=
      (XV_int E S).mono (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω => by simp)
    have h2 : ∀ j, Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => |ω.2 j| * ω.1.1) (joint G F k m) :=
      fun j => (YV_int E S j).mono (Measurable.aestronglyMeasurable (by fun_prop))
        (.of_forall fun ω => by simp)
    exact h1.add (integrable_finsetSum _ fun j _ => h2 j)
  have h := (auction_ext E S A (fun z => ∑ i, |z i|) (by fun_prop)
    (fun e z => Equiv.sum_comp e fun i => |z i|) hi).1
  intro i
  refine h.mono (((measurable_pi_apply i).comp mo).mul (A.meas.comp mo)).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, 
    abs_of_nonneg (a := ∑ i, |orders ω i|) (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  exact Finset.single_le_sum (f := fun i => |orders ω i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

/-- the insider's expected payment through the expected price -/
lemma expP_fub (E : Env G F) (S : Strat G k) {P : (Fin (m+1) → ℝ) → ℝ} (A : AuctionPrice G F k m P)
    (T : Set ℝ) (mT : MeasurableSet T) :
    Integrable (fun z : ℝ × ℝ => T.indicator (fun x => x) z.2 * expP F m P z.2) (G ⊗ₘ k) ∧
    ∫ ω, T.indicator (fun x => x) ω.1.2 * P (orders ω) ∂(joint G F k m)
      = ∫ z, T.indicator (fun x => x) z.2 * expP F m P z.2 ∂(G ⊗ₘ k) := by
  have := E.probG; have := E.probF; have := S.markov
  have mo := orders_meas m
  have mi : Measurable (T.indicator fun x : ℝ => x) := measurable_id.indicator mT
  have i0 : Integrable (fun ω : (ℝ × ℝ) × (Fin m → ℝ) => T.indicator (fun x => x) ω.1.2 * P (orders ω))
      (joint G F k m) := by
    refine (auction_int E S A 0).mono ((mi.comp (measurable_snd.comp measurable_fst)).mul
      (A.meas.comp mo)).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases h : ω.1.2 ∈ T <;> simp [h, orders]
  have q : ∀ z : ℝ × ℝ, ∫ y, T.indicator (fun x => x) z.2 * P (orders (z, y)) ∂(noise F m)
      = T.indicator (fun x => x) z.2 * expP F m P z.2 := fun z => integral_const_mul _ _
  refine ⟨?_, ?_⟩
  · have := i0.integral_prod_left; simpa only [q] using this
  · rw [integral_prod _ i0]; simp only [q]

lemma expP_meas [IsProbabilityMeasure F] {P : (Fin (m+1) → ℝ) → ℝ} (mP : Measurable P) :
    Measurable (expP F m P) := by
  have mc : Measurable (fun p : ℝ × (Fin m → ℝ) => (Fin.cons p.1 p.2 : Fin (m+1) → ℝ)) := by
    refine measurable_pi_iff.2 fun i => Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  exact (StronglyMeasurable.integral_prod_right (ν := noise F m)
    (f := fun x y => P (Fin.cons x y)) (mP.comp mc).stronglyMeasurable).measurable

/-- Auction: the noise traders pay what the insider earns. -/
lemma auction_cost (E : Env G F) (S : Strat G k) (hm : 0 < m) {P : (Fin (m+1) → ℝ) → ℝ}
    (A : AuctionPrice G F k m P) :
    Integrable (fun z : ℝ × ℝ => z.2 * (z.1 - expP F m P z.2)) (G ⊗ₘ k) ∧
    m * costA G F k m P = ∫ z, z.2 * (z.1 - expP F m P z.2) ∂(G ⊗ₘ k) := by
  have := E.probG; have := E.probF; have := S.markov
  have mne : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨iE, eE⟩ := expP_fub E S A Set.univ .univ
  simp only [Set.indicator_univ] at iE eE
  have iVX : Integrable (fun z : ℝ × ℝ => z.2 * z.1) (G ⊗ₘ k) := by simpa only [mul_comm] using S.intVX
  have ai := auction_int E S A
  have aX : Integrable (fun ω => ω.1.2 * P (orders ω)) (joint G F k m) := by simpa [orders] using ai 0
  have aY : ∀ j, Integrable (fun ω => ω.2 j * P (orders ω)) (joint G F k m) := fun j => by
    simpa [orders] using ai j.succ
  have sumE : ∀ ω : (ℝ × ℝ) × (Fin m → ℝ), ∀ c : ℝ, (∑ i, orders ω i) * c = ω.1.2 * c + ∑ j, ω.2 j * c := by
    intro ω c
    simp only [orders, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_mul, Finset.sum_mul]
  have hi : Integrable (fun ω => (∑ i, orders ω i) * ω.1.1) (joint G F k m) := by
    simp_rw [sumE]
    exact (XV_int E S).add (integrable_finsetSum _ fun j _ => YV_int E S j)
  have b := (auction_ext E S A (fun z => ∑ i, z i) (by fun_prop) (fun e z => Equiv.sum_comp e z) hi).2
  simp_rw [sumE] at b
  rw [integral_add aX (integrable_finsetSum _ fun j _ => aY j),
    integral_add (XV_int E S) (integrable_finsetSum _ fun j _ => YV_int E S j),
    integral_finsetSum _ fun j _ => YV_int E S j] at b
  have z0 : ∀ j, ∫ ω, ω.2 j * ω.1.1 ∂(joint G F k m) = 0 := by
    intro j
    have := integral_prod_mul (μ := G ⊗ₘ k) (ν := noise F m) (fun z : ℝ × ℝ => z.1) (fun y => y j)
    simp_rw [mul_comm (_ : ℝ) (Prod.fst (Prod.fst _))]
    rw [this, V_mean E S, zero_mul]
  have xv : ∫ ω, ω.1.2 * ω.1.1 ∂(joint G F k m) = ∫ z, z.2 * z.1 ∂(G ⊗ₘ k) := by
    have := integral_fun_fst (μ := G ⊗ₘ k) (ν := noise F m) (fun z : ℝ × ℝ => z.2 * z.1)
    simpa using this
  simp only [z0, Finset.sum_const_zero, add_zero, eE, xv] at b
  refine ⟨(iVX.sub iE).congr (.of_forall fun z => by simp only [Pi.sub_apply]; ring), ?_⟩
  unfold costA
  rw [mul_div_cancel₀ _ mne]
  simp_rw [mul_sub]
  rw [integral_sub iVX iE]; linarith
end PRG

namespace PRG

/-- Step 3. `J` is the set of orders that cost the insider less in the auction. If the profit made
in `J` is not higher in the auction, then the whole profit is not higher. -/
lemma compare {G : Measure ℝ} [IsProbabilityMeasure G] {kA kD : Kernel ℝ ℝ} [IsMarkovKernel kA]
    [IsMarkovKernel kD] (pA pD : ℝ → ℝ) (mA : Measurable pA) (mD : Measurable pD)
    (bA : Best G kA pA) (bD : Best G kD pD)
    (iA : Integrable (fun z : ℝ × ℝ => z.2 * (z.1 - pA z.2)) (G ⊗ₘ kA))
    (iD : Integrable (fun z : ℝ × ℝ => z.2 * (z.1 - pD z.2)) (G ⊗ₘ kD))
    (hJ : ∫ z in Prod.snd ⁻¹' {x | x * pA x < x * pD x}, z.2 * (z.1 - pA z.2) ∂(G ⊗ₘ kA)
      ≤ ∫ z in Prod.snd ⁻¹' {x | x * pA x < x * pD x}, z.2 * (z.1 - pD z.2) ∂(G ⊗ₘ kD)) :
    ∫ z, z.2 * (z.1 - pA z.2) ∂(G ⊗ₘ kA) ≤ ∫ z, z.2 * (z.1 - pD z.2) ∂(G ⊗ₘ kD) := by
  set J : Set ℝ := {x | x * pA x < x * pD x} with hJd
  have mJ : MeasurableSet J := measurableSet_lt (measurable_id.mul mA) (measurable_id.mul mD)
  have mJ' : MeasurableSet (Prod.snd ⁻¹' J : Set (ℝ × ℝ)) := measurable_snd mJ
  have cut : ∀ (k : Kernel ℝ ℝ) [IsMarkovKernel k] (p : ℝ → ℝ),
      Integrable (fun z : ℝ × ℝ => z.2 * (z.1 - p z.2)) (G ⊗ₘ k) →
      Integrable (fun z : ℝ × ℝ => Jᶜ.indicator (fun x => x * (z.1 - p x)) z.2) (G ⊗ₘ k) ∧
      ∫ z in (Prod.snd ⁻¹' J : Set (ℝ × ℝ))ᶜ, z.2 * (z.1 - p z.2) ∂(G ⊗ₘ k)
        = ∫ v, ∫ x, Jᶜ.indicator (fun x => x * (v - p x)) x ∂(k v) ∂G := by
    intro k _ p i
    have e : (fun z : ℝ × ℝ => Jᶜ.indicator (fun x => x * (z.1 - p x)) z.2)
        = (Prod.snd ⁻¹' J : Set (ℝ × ℝ))ᶜ.indicator (fun z => z.2 * (z.1 - p z.2)) := by
      funext z; by_cases h : z.2 ∈ J <;> simp [Set.indicator, h]
    have i' : Integrable (fun z : ℝ × ℝ => Jᶜ.indicator (fun x => x * (z.1 - p x)) z.2) (G ⊗ₘ k) := by
      rw [e]; exact i.indicator mJ'.compl
    refine ⟨i', ?_⟩
    rw [← integral_indicator mJ'.compl, ← e]
    exact Measure.integral_compProd i'
  obtain ⟨jA, eA⟩ := cut kA pA iA
  obtain ⟨jD, eD⟩ := cut kD pD iD
  rw [← integral_add_compl mJ' iA, ← integral_add_compl mJ' iD, eA, eD]
  refine add_le_add hJ ?_
  have sl : ∀ (k : Kernel ℝ ℝ) [IsMarkovKernel k] (f : ℝ × ℝ → ℝ), Integrable f (G ⊗ₘ k) →
      (∀ᵐ v ∂G, Integrable (fun x => f (v, x)) (k v)) ∧
        Integrable (fun v => ∫ x, f (v, x) ∂(k v)) G := by
    intro k _ f h
    refine ⟨((Measure.integrable_compProd_iff h.1).1 h).1, ?_⟩
    have := Integrable.integral_compProd (κ := Kernel.const Unit G) (η := Kernel.prodMkLeft Unit k)
      (a := ()) h
    simpa using this
  obtain ⟨sA, tA⟩ := sl kA _ jA
  obtain ⟨sD, tD⟩ := sl kD _ jD
  refine integral_mono_ae tA tD ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd bA, Measure.ae_ae_of_ae_compProd bD, sA, sD]
    with v hA hD iA iD
  obtain ⟨d, hd⟩ := hD.exists
  set U := d * (v - pD d) with hU
  have U0 : 0 ≤ U := by have := hd 0; simpa using this
  have Ueq : ∀ᵐ x ∂(kD v), x * (v - pD x) = U := by
    filter_upwards [hD] with x hx using le_antisymm (hd x) (hx d)
  by_cases hj : ∃ j ∈ J, j * (v - pD j) = U
  · -- (c): then the type uses only `J` in the auction
    obtain ⟨j, Jj, ej⟩ := hj
    have l : ∫ x, Jᶜ.indicator (fun x => x * (v - pA x)) x ∂(kA v) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hA] with x hx
      by_cases h : x ∈ J
      · simp [h]
      exfalso
      have h1 := hx j
      have h2 := hd x
      have h4 : x * pD x ≤ x * pA x := not_lt.1 h
      have h5 : j * pA j < j * pD j := Jj
      linarith [mul_sub x v (pA x), mul_sub x v (pD x), mul_sub j v (pA j), mul_sub j v (pD j)]
    rw [l]
    refine integral_nonneg_of_ae ?_
    filter_upwards [Ueq] with x hx
    by_cases h : x ∈ J
    · simp [h]
    · simp [h, hx, U0]
  · push Not at hj
    have r : ∫ x, Jᶜ.indicator (fun x => x * (v - pD x)) x ∂(kD v) = U := by
      have : ∀ᵐ x ∂(kD v), Jᶜ.indicator (fun x => x * (v - pD x)) x = U := by
        filter_upwards [Ueq] with x hx
        have : x ∉ J := fun h => hj x h hx
        simp [this, hx]
      rw [integral_congr_ae this]; simp
    rw [r]
    calc _ ≤ ∫ _, U ∂(kA v) := by
          refine integral_mono iA (integrable_const _) fun x => ?_
          by_cases h : x ∈ J
          · simp [h, U0]
          have h4 : x * pD x ≤ x * pA x := not_lt.1 h
          have h2 := hd x
          simp only [Set.indicator, Set.mem_compl_iff, h, not_false_eq_true, ite_true]
          linarith [mul_sub x v (pA x), mul_sub x v (pD x)]
      _ = U := by simp
end PRG

namespace PRG
variable {G F : Measure ℝ} {k : Kernel ℝ ℝ} {m : ℕ}

/-- Step 3(a) for the auction: on a set `J` where the insider's cost is at most `c`, the insider's
profit is at most what the noise orders in `J` would cost at `c`. -/
lemma auction_J (E : Env G F) (S : Strat G k) (hm : 0 < m) {P : (Fin (m+1) → ℝ) → ℝ}
    (A : AuctionPrice G F k m P) (hB : Best G k (expP F m P)) (J : Set ℝ) (mJ : MeasurableSet J)
    (c : ℝ → ℝ) (ic : Integrable c F) (c0 : ∀ᵐ x ∂F, 0 ≤ c x)
    (hc : ∀ x ∈ J, x * expP F m P x ≤ c x) :
    ∫ z in Prod.snd ⁻¹' J, z.2 * (z.1 - expP F m P z.2) ∂(G ⊗ₘ k) ≤ m * ∫ y in J, c y ∂F := by
  have := E.probG; have := E.probF; have := S.markov
  obtain ⟨N, mN, FN, r, u, mr, r0, mu, dec, reg, st⟩ := step2 E S A hB
  set p := expP F m P with hp
  have mp : Measurable p := expP_meas A.meas
  have mo := orders_meas m
  obtain ⟨iA, -⟩ := auction_cost E S hm A
  have iVX : Integrable (fun z : ℝ × ℝ => z.2 * z.1) (G ⊗ₘ k) := by simpa only [mul_comm] using S.intVX
  have mJ' : MeasurableSet (Prod.snd ⁻¹' J : Set (ℝ × ℝ)) := measurable_snd mJ
  have mN' : MeasurableSet (Prod.snd ⁻¹' N : Set (ℝ × ℝ)) := measurable_snd mN
  -- orders in N reveal the insider
  have partN : ∫ z in Prod.snd ⁻¹' (J ∩ N), z.2 * (z.1 - p z.2) ∂(G ⊗ₘ k) = 0 := by
    have mT := mJ.inter mN
    set T := J ∩ N
    let g : ℝ → ℝ := T.indicator fun x => x
    have mg : Measurable g := measurable_id.indicator mT
    obtain ⟨iE, eE⟩ := expP_fub E S A T mT
    have ig : Integrable (fun z : ℝ × ℝ => g z.2 * z.1) (G ⊗ₘ k) := by
      refine iVX.mono ((mg.comp measurable_snd).mul measurable_fst).aestronglyMeasurable
        (.of_forall fun z => ?_)
      by_cases h : z.2 ∈ T
      · simp [g, h]
      · simp only [g, Set.indicator_of_notMem h, zero_mul, norm_zero]; positivity
    have out : ∀ᵐ ω ∂(joint G F k m), ∑ i, g (orders ω i) = g ω.1.2 := by
      have a : ∀ᵐ y ∂(noise F m), ∀ j, y j ∉ N := ae_all_iff.2 fun j =>
        (measurePreserving_eval (fun _ : Fin m => F) j).quasiMeasurePreserving.ae
          (measure_eq_zero_iff_ae_notMem.1 FN)
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := G ⊗ₘ k) (ν := noise F m)).ae a] with ω hω
      have : ∀ j, g (ω.2 j) = 0 := fun j => Set.indicator_of_notMem (fun h : ω.2 j ∈ T => hω j h.2) _
      simp [orders, Fin.sum_univ_succ, this]
    have hi : Integrable (fun ω => (∑ i, g (orders ω i)) * ω.1.1) (joint G F k m) :=
      (ig.comp_fst (noise F m)).congr (by filter_upwards [out] with ω h; rw [h])
    have b : ∫ ω, (∑ i, g (orders ω i)) * P (orders ω) ∂(joint G F k m)
        = ∫ ω, (∑ i, g (orders ω i)) * ω.1.1 ∂(joint G F k m) :=
      (auction_ext E S A (fun z => ∑ i, g (z i)) (by fun_prop)
        (fun e z => Equiv.sum_comp e fun i => g (z i)) hi).2
    have b1 : ∫ ω, (∑ i, g (orders ω i)) * P (orders ω) ∂(joint G F k m)
        = ∫ ω, g ω.1.2 * P (orders ω) ∂(joint G F k m) :=
      integral_congr_ae (by filter_upwards [out] with ω h; rw [h])
    have b2 : ∫ ω, (∑ i, g (orders ω i)) * ω.1.1 ∂(joint G F k m)
        = ∫ ω, g ω.1.2 * ω.1.1 ∂(joint G F k m) :=
      integral_congr_ae (by filter_upwards [out] with ω h; rw [h])
    rw [b1, b2, eE] at b
    have q : ∫ ω, g ω.1.2 * ω.1.1 ∂(joint G F k m) = ∫ z, g z.2 * z.1 ∂(G ⊗ₘ k) := by
      have := integral_fun_fst (μ := G ⊗ₘ k) (ν := noise F m) (fun z : ℝ × ℝ => g z.2 * z.1)
      simpa using this
    rw [q] at b
    rw [← integral_indicator (measurable_snd mT)]
    have e : ∀ z : ℝ × ℝ, (Prod.snd ⁻¹' T).indicator (fun z : ℝ × ℝ => z.2 * (z.1 - p z.2)) z
        = g z.2 * z.1 - T.indicator (fun x => x) z.2 * expP F m P z.2 := by
      intro z; by_cases h : z.2 ∈ T
      · simp [Set.indicator, g, h, hp, mul_sub]
      · simp [Set.indicator, g, h]
    simp_rw [e]
    rw [integral_sub ig iE, b, sub_self]
  -- the other orders have a density
  have partC : ∫ z in Prod.snd ⁻¹' (J ∩ Nᶜ), z.2 * (z.1 - p z.2) ∂(G ⊗ₘ k) ≤ m * ∫ y in J, c y ∂F := by
    have mT := mJ.inter mN.compl
    set T := J ∩ Nᶜ with hT
    let g : ℝ → ℝ := T.indicator fun x => x
    have mg : Measurable g := measurable_id.indicator mT
    obtain ⟨iE, -⟩ := expP_fub E S A T mT
    have ig : Integrable (fun z : ℝ × ℝ => g z.2 * z.1) (G ⊗ₘ k) := by
      refine iVX.mono ((mg.comp measurable_snd).mul measurable_fst).aestronglyMeasurable
        (.of_forall fun z => ?_)
      by_cases h : z.2 ∈ T
      · simp [g, h]
      · simp only [g, Set.indicator_of_notMem h, zero_mul, norm_zero]; positivity
    obtain ⟨iu, eu⟩ := reg g mg ig
    have ip : Integrable (fun x => g x * p x) ((G ⊗ₘ k).map Prod.snd) :=
      (integrable_map_measure (mg.mul mp).aestronglyMeasurable measurable_snd.aemeasurable).2 iE
    have ep : ∫ x, g x * p x ∂((G ⊗ₘ k).map Prod.snd) = ∫ z, g z.2 * p z.2 ∂(G ⊗ₘ k) :=
      integral_map measurable_snd.aemeasurable (mg.mul mp).aestronglyMeasurable
    have e1 : ∫ z in Prod.snd ⁻¹' T, z.2 * (z.1 - p z.2) ∂(G ⊗ₘ k)
        = ∫ x, (g x * u x - g x * p x) ∂((G ⊗ₘ k).map Prod.snd) := by
      rw [integral_sub iu ip, eu, ep, ← integral_sub ig iE, ← integral_indicator (measurable_snd mT)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      by_cases h : z.2 ∈ T
      · simp [Set.indicator, g, h, hp, mul_sub]
      · simp [Set.indicator, g, h]
    have e2 : ∫ x, (g x * u x - g x * p x) ∂((G ⊗ₘ k).map Prod.snd)
        = ∫ x in Nᶜ, (g x * u x - g x * p x) ∂((G ⊗ₘ k).map Prod.snd) := by
      rw [← integral_indicator mN.compl]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases h : x ∈ N
      · have : x ∉ T := fun h' => h'.2 h
        simp [h, g, this]
      · simp [h]
    have t := transfer mr r0 dec fun x => g x * u x - g x * p x
    rw [e1, e2, t.2, ← integral_const_mul, ← integral_indicator mJ]
    refine integral_mono_ae (t.1.2 (iu.sub ip).integrableOn) ((ic.const_mul _).indicator mJ) ?_
    filter_upwards [st, c0] with x h1 h2
    have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    by_cases hJ : x ∈ J
    · rw [Set.indicator_of_mem hJ]
      by_cases hN : x ∈ N
      · have : x ∉ T := fun h' => h'.2 hN
        simp only [g, Set.indicator_of_notMem this]; simpa using mul_nonneg m0 h2
      · have : x ∈ T := ⟨hJ, hN⟩
        simp only [g, Set.indicator_of_mem this]
        rcases (r0 x).eq_or_lt with h | h
        · rw [← h]; simpa using mul_nonneg m0 h2
        · have a := h1 h
          have b := mul_le_mul_of_nonneg_left (hc x hJ) m0
          linarith
    · have : x ∉ T := fun h' => hJ h'.1
      simp [g, this, hJ]
  have sp := integral_inter_add_sdiff (μ := G ⊗ₘ k) (s := Prod.snd ⁻¹' J) mN' iA.integrableOn
  rw [← sp]
  have : (Prod.snd ⁻¹' J : Set (ℝ × ℝ)) \ Prod.snd ⁻¹' N = Prod.snd ⁻¹' (J ∩ Nᶜ) := rfl
  rw [this]
  have : (Prod.snd ⁻¹' J : Set (ℝ × ℝ)) ∩ Prod.snd ⁻¹' N = Prod.snd ⁻¹' (J ∩ N) := rfl
  rw [this, partN, zero_add]
  exact partC

/-- **Main theorem.** `G` and `F` are arbitrary symmetric laws with finite mean. For every symmetric
equilibrium of the transparent auction and every symmetric equilibrium of the dealer market, the
average expected payment of a noise trader is not higher in the auction. Both payments are finite
(their integrands are integrable), so no integral is `0` by convention. -/
theorem main (E : Env G F) (hm : 0 < m) {kA kD : Kernel ℝ ℝ} (SA : Strat G kA) (SD : Strat G kD)
    {PA : (Fin (m+1) → ℝ) → ℝ} {PD : ℝ → ℝ}
    (A : AuctionPrice G F kA m PA) (D : DealerPrice G F kD m PD)
    (defined : ∀ x : ℝ, Integrable (fun y => PA (Fin.cons x y)) (noise F m))
    (bA : Best G kA (expP F m PA)) (bD : Best G kD PD) :
    (∀ j, Integrable (fun ω => ω.2 j * PA (orders ω)) (joint G F kA m)) ∧
    (∀ j, Integrable (fun ω => ω.2 j * PD (ω.2 j)) (joint G F kD m)) ∧
    costA G F kA m PA ≤ costD G F kD m PD := by
  have := E.probG; have := E.probF; have := SA.markov; have := SD.markov
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨iZ, iF, dl⟩ := dealer_all E SD hm D
  obtain ⟨iA, eA⟩ := auction_cost E SA hm A
  have iVX : Integrable (fun z : ℝ × ℝ => z.2 * z.1) (G ⊗ₘ kD) := by
    simpa only [mul_comm] using SD.intVX
  have iD : Integrable (fun z : ℝ × ℝ => z.2 * (z.1 - PD z.2)) (G ⊗ₘ kD) :=
    (iVX.sub iZ).congr (.of_forall fun z => by simp only [Pi.sub_apply]; ring)
  have iY : ∀ j, Integrable (fun ω => ω.2 j * PD (ω.2 j)) (joint G F kD m) := fun j =>
    (integrable_comp_eval (μ := fun _ : Fin m => F) (i := j) iF).comp_snd _
  refine ⟨fun j => by simpa [orders] using auction_int E SA A j.succ, iY, ?_⟩
  have eD : m * costD G F kD m PD = ∫ z, z.2 * (z.1 - PD z.2) ∂(G ⊗ₘ kD) := by
    have h := dl Set.univ .univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at h
    rw [h]; unfold costD
    rw [mul_div_cancel₀ _ mp.ne', integral_finsetSum _ fun j _ => iY j]
    have : ∀ j, ∫ ω, ω.2 j * PD (ω.2 j) ∂(joint G F kD m) = ∫ y, y * PD y ∂F := by
      intro j
      have h1 := integral_fun_snd (μ := G ⊗ₘ kD) (ν := noise F m) (fun y => y j * PD (y j))
      rw [h1]; simp only [probReal_univ, one_smul]
      exact integral_comp_eval (μ := fun _ : Fin m => F) (f := fun y => y * PD y)
        (measurable_id.mul D.meas).aestronglyMeasurable
    simp [this]
  have pr := compare (expP F m PA) PD (expP_meas A.meas) D.meas bA bD iA iD (by
    have mJ : MeasurableSet {x : ℝ | x * expP F m PA x < x * PD x} :=
      measurableSet_lt (measurable_id.mul (expP_meas A.meas)) (measurable_id.mul D.meas)
    rw [dl _ mJ]
    exact auction_J E SA hm A bA _ mJ (fun y => y * PD y) iF (dealer_nonneg E SD hm D bD)
      fun x hx => le_of_lt hx)
  rw [← eA, ← eD] at pr
  exact le_of_mul_le_mul_left pr mp
end PRG

namespace PRG.Example
variable {G : Measure ℝ}

/-- value `v`, insider's order `v`, one noise order `y` -/
def J (p : ℝ × ℝ) : (ℝ × ℝ) × (Fin 1 → ℝ) := ((p.1, p.1), fun _ => p.2)
lemma mJ : Measurable J := by unfold J; fun_prop

lemma joint_eq [IsProbabilityMeasure G] : joint G G Kernel.id 1 = (G.prod G).map J := by
  have h1 : G ⊗ₘ Kernel.id = G.map (fun v => (v, v)) := by
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs, ← lintegral_indicator_one
      (by exact (show Measurable fun v : ℝ => (v, v) by fun_prop) hs)]
    refine lintegral_congr fun v => ?_
    rw [Kernel.id_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    rfl
  have h2 : MeasurePreserving (fun (y : ℝ) (_ : Fin 1) => y) G (noise G 1) :=
    (measurePreserving_funUnique G (Fin 1)).symm
  have h3 : MeasurePreserving (fun v : ℝ => (v, v)) G (G ⊗ₘ Kernel.id) := ⟨by fun_prop, h1.symm⟩
  exact (h3.prod h2).map_eq.symm

theorem env [IsProbabilityMeasure G] (sG : G.map (fun v => -v) = G)
    (i1 : Integrable (fun v : ℝ => v) G) : Env G G := ⟨inferInstance, inferInstance, sG, sG, i1, i1⟩

/-- For every symmetric law with a second moment (normal laws are included): value and noise order
have the same law, one noise trader, the insider's order is the value itself. Then both markets have
an equilibrium with linear prices. -/
theorem nonempty [IsProbabilityMeasure G] (sG : G.map (fun v => -v) = G)
    (i1 : Integrable (fun v : ℝ => v) G) (i2 : Integrable (fun v : ℝ => v * v) G) :
    Strat G Kernel.id ∧ DealerPrice G G Kernel.id 1 (fun x => x / 2) ∧
    AuctionPrice G G Kernel.id 1 (fun z => (∑ i, z i) / 2) ∧
    (∀ x : ℝ, Integrable (fun y : Fin 1 → ℝ => (∑ i, (Fin.cons x y : Fin 2 → ℝ) i) / 2) (noise G 1)) ∧
    Best G Kernel.id (fun x => x / 2) ∧ Best G Kernel.id (expP G 1 fun z => (∑ i, z i) / 2) := by
  have mean : ∫ v, v ∂G = 0 := by
    have e : ∫ y, y ∂(G.map fun v => -v) = ∫ x, -x ∂G :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := G) (fun y => y)
    rw [sG, integral_neg] at e; linarith
  have fst : Integrable (fun p : ℝ × ℝ => p.1) (G.prod G) := i1.comp_fst _
  have snd : Integrable (fun p : ℝ × ℝ => p.2) (G.prod G) := i1.comp_snd _
  have tI : ∀ f : (ℝ × ℝ) × (Fin 1 → ℝ) → ℝ, Measurable f → Integrable (fun p => f (J p)) (G.prod G) →
      Integrable f (joint G G Kernel.id 1) := fun f mf h => by
    rw [joint_eq]; exact (integrable_map_measure mf.aestronglyMeasurable mJ.aemeasurable).2 h
  have tE : ∀ f : (ℝ × ℝ) × (Fin 1 → ℝ) → ℝ, Measurable f →
      ∫ ω, f ω ∂(joint G G Kernel.id 1) = ∫ p, f (J p) ∂(G.prod G) := fun f mf => by
    rw [joint_eq]; exact integral_map mJ.aemeasurable mf.aestronglyMeasurable
  have diag : ∀ᵐ z ∂(G ⊗ₘ Kernel.id), z.2 = z.1 := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun measurable_snd measurable_fst) ?_
    refine .of_forall fun v => ?_
    rw [Kernel.id_apply]; exact (ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 rfl
  have best : Best G Kernel.id (fun x => x / 2) := by
    unfold Best
    filter_upwards [diag] with z hz x'
    rw [hz]; nlinarith [sq_nonneg (x' - z.1)]
  have expI : ∀ x : ℝ, Integrable (fun y : Fin 1 → ℝ => (∑ i, (Fin.cons x y : Fin 2 → ℝ) i) / 2)
      (noise G 1) := by
    intro x
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.univ_unique, Finset.sum_singleton]
    exact ((integrable_const x).add (integrable_comp_eval (μ := fun _ : Fin 1 => G) i1)).div_const 2
  refine ⟨⟨inferInstance, ?_, ?_⟩, ⟨by fun_prop, ?_, ?_, ?_⟩, ⟨by fun_prop, ?_, ?_, ?_⟩, expI, best, ?_⟩
  · refine .of_forall fun v => ?_
    rw [Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' measurable_neg]
  · have h : G ⊗ₘ Kernel.id = G.map (fun v => (v, v)) := by
      have := (Measure.map_fst_prod (μ := G ⊗ₘ Kernel.id) (ν := noise G 1))
      simp only [measure_univ, one_smul] at this
      rw [← this, show (G ⊗ₘ Kernel.id).prod (noise G 1) = (G.prod G).map J from joint_eq,
        Measure.map_map measurable_fst mJ,
        show (Prod.fst ∘ J) = (fun v : ℝ => (v, v)) ∘ Prod.fst from rfl,
        ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod]
      simp
    rw [h]
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) (by fun_prop)).2 i2
  · exact tI _ (by fun_prop) (fst.div_const 2)
  · exact fun j => tI _ (by fun_prop) (snd.div_const 2)
  · rintro φ mφ ⟨C, hC⟩
    rw [tE _ (by fun_prop), tE _ (by fun_prop)]
    simp only [J, Finset.univ_unique, Finset.sum_singleton]
    have a1 : Integrable (fun p : ℝ × ℝ => φ p.1 * p.1) (G.prod G) :=
      fst.bdd_mul (c := C) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _)
    have a2 : Integrable (fun p : ℝ × ℝ => φ p.2 * p.2) (G.prod G) :=
      snd.bdd_mul (c := C) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _)
    have a3 : Integrable (fun p : ℝ × ℝ => p.1 * φ p.2) (G.prod G) :=
      fst.mul_bdd (c := C) (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => by simpa using hC _)
    have s : ∫ p : ℝ × ℝ, φ p.2 * p.2 ∂(G.prod G) = ∫ p : ℝ × ℝ, φ p.1 * p.1 ∂(G.prod G) := by
      simpa using integral_prod_swap (μ := G) (ν := G) (fun p : ℝ × ℝ => φ p.1 * p.1)
    have z : ∫ p : ℝ × ℝ, p.1 * φ p.2 ∂(G.prod G) = 0 := by
      rw [integral_prod_mul (fun v : ℝ => v) φ, mean, zero_mul]
    have l : ∀ p : ℝ × ℝ, φ p.1 * (p.1 / 2) + φ p.2 * (p.2 / 2)
        = (φ p.1 * p.1) / 2 + (φ p.2 * p.2) / 2 := fun p => by ring
    have r : ∀ p : ℝ × ℝ, p.1 * (φ p.1 + φ p.2) = φ p.1 * p.1 + p.1 * φ p.2 := fun p => by ring
    simp_rw [l, r]
    rw [integral_add (a1.div_const 2) (a2.div_const 2), integral_add a1 a3, integral_div, integral_div,
      s, z]; ring
  · intro e z; simp only [Function.comp]; rw [Equiv.sum_comp e z]
  · refine tI _ (by unfold orders; simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; fun_prop) ?_
    simp only [J, orders, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.univ_unique,
      Finset.sum_singleton]
    exact (fst.add snd).div_const 2
  · rintro φ mφ ⟨C, hC⟩ aφ
    have mo : Measurable (orders : (ℝ × ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ)) := by
      unfold orders; refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact measurable_snd.comp measurable_fst
      · exact (measurable_pi_apply 0).comp measurable_snd
    rw [tE _ (by fun_prop), tE _ (by fun_prop)]
    let g : ℝ × ℝ → ℝ := fun p => φ (orders (J p))
    have mg : Measurable g := mφ.comp (mo.comp mJ)
    have sw : ∀ p, g p.swap = g p := by
      intro p
      have : orders (J p.swap) = orders (J p) ∘ (Equiv.swap (0 : Fin 2) 1) := by
        funext i; fin_cases i <;> simp [orders, J]
      simp only [g]; rw [this]; exact aφ _ _
    have a1 : Integrable (fun p : ℝ × ℝ => g p * p.1) (G.prod G) :=
      fst.bdd_mul (c := C) mg.aestronglyMeasurable (.of_forall fun x => by simpa using hC _)
    have a2 : Integrable (fun p : ℝ × ℝ => g p * p.2) (G.prod G) :=
      snd.bdd_mul (c := C) mg.aestronglyMeasurable (.of_forall fun x => by simpa using hC _)
    have s : ∫ p, g p * p.2 ∂(G.prod G) = ∫ p, g p * p.1 ∂(G.prod G) := by
      have := integral_prod_swap (μ := G) (ν := G) (fun p : ℝ × ℝ => g p * p.1)
      simpa only [sw, Prod.fst_swap] using this
    have l : ∀ p, φ (orders (J p)) * ((∑ i, orders (J p) i) / 2) = (g p * p.1) / 2 + (g p * p.2) / 2 := by
      intro p
      have : ∑ i, orders (J p) i = p.1 + p.2 := by simp [orders, J, Fin.sum_univ_succ]
      rw [this]; simp only [g]; ring
    simp_rw [l]
    rw [integral_add (a1.div_const 2) (a2.div_const 2), integral_div, integral_div, s]
    simp only [g, J]; ring
  · have : expP G 1 (fun z => (∑ i, z i) / 2) = fun x => x / 2 := by
      funext x; unfold expP
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.univ_unique, Finset.sum_singleton]
      have iy : Integrable (fun y : Fin 1 → ℝ => y default) (noise G 1) :=
        integrable_comp_eval (μ := fun _ : Fin 1 => G) i1
      rw [integral_div]
      have e : ∫ y : Fin 1 → ℝ, (x + y default) ∂(noise G 1) = x := by
        rw [integral_add (integrable_const x) iy]
        have : ∫ y : Fin 1 → ℝ, y default ∂(noise G 1) = 0 := by
          rw [← mean]; exact integral_comp_eval (μ := fun _ : Fin 1 => G) (f := fun v : ℝ => v) (by fun_prop)
        rw [this]; simp
      exact congrArg (· / 2) e
    rw [this]; exact best

/-- normal value and normal noise orders -/
theorem normal : Env (gaussianReal 0 1) (gaussianReal 0 1) ∧
    Integrable (fun v : ℝ => v * v) (gaussianReal 0 1) := by
  have s : (gaussianReal 0 1).map (fun v => -v) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg]; simp
  have h2 : MemLp (fun v : ℝ => v) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  exact ⟨env s (h2.integrable (by norm_num)), by simpa [pow_two] using h2.integrable_sq⟩

/-- the assumptions of `PRG.main` are met with a normal value and normal noise orders -/
theorem normal_met : Env (gaussianReal 0 1) (gaussianReal 0 1) ∧
    Strat (gaussianReal 0 1) Kernel.id ∧
    DealerPrice (gaussianReal 0 1) (gaussianReal 0 1) Kernel.id 1 (fun x => x / 2) ∧
    AuctionPrice (gaussianReal 0 1) (gaussianReal 0 1) Kernel.id 1 (fun z => (∑ i, z i) / 2) ∧
    (∀ x : ℝ, Integrable (fun y : Fin 1 → ℝ => (∑ i, (Fin.cons x y : Fin 2 → ℝ) i) / 2)
      (noise (gaussianReal 0 1) 1)) ∧
    Best (gaussianReal 0 1) Kernel.id (fun x => x / 2) ∧
    Best (gaussianReal 0 1) Kernel.id (expP (gaussianReal 0 1) 1 fun z => (∑ i, z i) / 2) :=
  ⟨normal.1, nonempty normal.1.symG normal.1.intV normal.2⟩

/-- `PRG.main` applied to it -/
example : costA (gaussianReal 0 1) (gaussianReal 0 1) Kernel.id 1 (fun z => (∑ i, z i) / 2)
    ≤ costD (gaussianReal 0 1) (gaussianReal 0 1) Kernel.id 1 (fun x => x / 2) := by
  obtain ⟨e, s, d, a, i, bD, bA⟩ := normal_met
  exact (main e one_pos s s a d i bA bD).2.2
end PRG.Example

#print axioms PRG.main
#print axioms PRG.Example.nonempty
#print axioms PRG.Example.normal_met
