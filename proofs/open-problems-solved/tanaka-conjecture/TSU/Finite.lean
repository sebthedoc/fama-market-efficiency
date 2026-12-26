import TSU.Gauss
import TSU.KLBound

/-!
# Layer (b3): the finite lemma (PROOF.md, sections 3 to 5.1)

`x 0, x 1, …` is a Gaussian Markov chain, `z 0, z 1, …` are arbitrary square integrable vectors.
The information between the two sequences is bounded below by an explicit expression in the
second moments of `x j - z j`.
-/

open MeasureTheory ProbabilityTheory Real Matrix InformationTheory
open scoped ENNReal

namespace TSU

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- density of `N(m,S)` as an extended nonnegative number -/
noncomputable def dens (S : Matrix (Fin n) (Fin n) ℝ) (m x : Vec n) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (logN S m x))

/-- its reciprocal -/
noncomputable def idens (S : Matrix (Fin n) (Fin n) ℝ) (m x : Vec n) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-logN S m x))

@[fun_prop]
theorem measurable_dens {α : Type*} [MeasurableSpace α] (S : Matrix (Fin n) (Fin n) ℝ)
    {f g : α → Vec n} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => dens S (f a) (g a) := by unfold dens; fun_prop

@[fun_prop]
theorem measurable_idens {α : Type*} [MeasurableSpace α] (S : Matrix (Fin n) (Fin n) ℝ)
    {f g : α → Vec n} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => idens S (f a) (g a) := by unfold idens; fun_prop

theorem dens_mul_idens (S : Matrix (Fin n) (Fin n) ℝ) (m x : Vec n) :
    dens S m x * idens S m x = 1 := by
  rw [dens, idens, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; simp

theorem lintegral_gaussian {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (m : Vec n)
    {h : Vec n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂(multivariateGaussian m S) = ∫⁻ x, dens S m x * h x := by
  have hd : Measurable (dens S m) := measurable_dens S measurable_const measurable_id
  rw [multivariateGaussian_eq_withDensity hS]
  exact lintegral_withDensity_eq_lintegral_mul volume hd hh

/-- The product of density ratios up to step `k`. -/
noncomputable def ratio (S₁ Φ R V : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x z : ℕ → Vec n) : ℝ≥0∞ :=
  idens S₁ 0 (x 0) *
    ∏ j ∈ Finset.range k, (dens R (z j) (x j) * idens V (act Φ (z j)) (x (j + 1)))

theorem measurable_ratio {α : Type*} [MeasurableSpace α] (S₁ Φ R V : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) {f g : α → ℕ → Vec n} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => ratio S₁ Φ R V k (f a) (g a) := by
  have hf' : ∀ j, Measurable fun a => f a j := fun j => (measurable_pi_apply j).comp hf
  have hg' : ∀ j, Measurable fun a => g a j := fun j => (measurable_pi_apply j).comp hg
  have h1 : Measurable fun a => idens S₁ 0 (f a 0) := measurable_idens _ measurable_const (hf' 0)
  have h2 : ∀ j ∈ Finset.range k, Measurable fun a =>
      dens R (g a j) (f a j) * idens V (act Φ (g a j)) (f a (j + 1)) := fun j _ => (measurable_dens _ (hg' j) (hf' j)).mul
    (measurable_idens _ ((measurable_act Φ).comp (hg' j)) (hf' (j + 1)))
  have h3 : ∀ (u : α → ℝ≥0∞) (v : ℕ → α → ℝ≥0∞), Measurable u →
      (∀ j ∈ Finset.range k, Measurable (v j)) →
      Measurable fun a => u a * ∏ j ∈ Finset.range k, v j a := fun u v hu hv =>
    hu.mul (Finset.measurable_fun_prod _ hv)
  exact h3 (fun a => idens S₁ 0 (f a 0))
    (fun j a => dens R (g a j) (f a j) * idens V (act Φ (g a j)) (f a (j + 1))) h1 h2

theorem ratio_congr (S₁ Φ R V : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (x z : ℕ → Vec n) :
    ratio S₁ Φ R V k (fun i => x (min i k)) z = ratio S₁ Φ R V k x z := by
  have h : ∀ j ∈ Finset.range k,
      dens R (z j) (x (min j k)) * idens V (act Φ (z j)) (x (min (j + 1) k))
        = dens R (z j) (x j) * idens V (act Φ (z j)) (x (j + 1)) := by
    intro j hj
    have := Finset.mem_range.1 hj
    rw [min_eq_left this.le, min_eq_left (Nat.succ_le_of_lt this)]
  rw [ratio, ratio, Finset.prod_congr rfl h, Nat.zero_min]

/-- A Gaussian Markov chain up to step `m`. -/
structure Chain (P : Measure Ω) (S₁ Φ Q : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (x w : ℕ → Ω → Vec n) : Prop where
  meas : ∀ j, Measurable (x j)
  measw : ∀ j, Measurable (w j)
  init : P.map (x 0) = multivariateGaussian 0 S₁
  step : ∀ j < m, ∀ᵐ ω ∂P, x (j + 1) ω = act Φ (x j ω) + w j ω
  law : ∀ j < m, P.map (w j) = multivariateGaussian 0 Q
  indep : ∀ j < m, IndepFun (fun ω i => x (min i j) ω) (w j) P

/-- 4.1: the reweighted chain has Lebesgue measure as `k`-th marginal (before the last factor). -/
theorem Chain.lintegral_ratio {S₁ Φ Q R : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    {x w : ℕ → Ω → Vec n} (h : Chain P S₁ Φ Q m x w) (hS : S₁.PosDef) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hV : (Φ * R * Φᵀ + Q).PosDef) (z : ℕ → Vec n) :
    ∀ k ≤ m, ∀ ψ : Vec n → ℝ≥0∞, Measurable ψ →
      ∫⁻ ω, ratio S₁ Φ R (Φ * R * Φᵀ + Q) k (fun j => x j ω) z * ψ (x k ω) ∂P = ∫⁻ y, ψ y := by
  intro k
  induction k with
  | zero =>
    intro _ ψ hψ
    have h1 : ∀ ω, ratio S₁ Φ R (Φ * R * Φᵀ + Q) 0 (fun j => x j ω) z * ψ (x 0 ω)
        = (fun y => idens S₁ 0 y * ψ y) (x 0 ω) := by intro ω; simp [ratio]
    simp_rw [h1]
    rw [← lintegral_map (f := fun y => idens S₁ 0 y * ψ y) (by fun_prop) (h.meas 0), h.init,
      lintegral_gaussian hS _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [← mul_assoc, dens_mul_idens, one_mul]
  | succ k ih =>
    intro hk ψ hψ
    set V := Φ * R * Φᵀ + Q with hVdef
    have hk' : k < m := hk
    set h' : Vec n → ℝ≥0∞ := fun y => idens V (act Φ (z k)) y * ψ y with hh'
    have mh' : Measurable h' := by fun_prop
    set past : Ω → ℕ → Vec n := fun ω i => x (min i k) ω with hpast
    have mpast : Measurable past := Measurable.of_eval fun i => h.meas _
    -- rewrite the integrand through the past and the new noise
    have h1 : ∀ᵐ ω ∂P, ratio S₁ Φ R V (k + 1) (fun j => x j ω) z * ψ (x (k + 1) ω)
        = (fun p : (ℕ → Vec n) × Vec n =>
            ratio S₁ Φ R V k p.1 z * dens R (z k) (p.1 k) * h' (act Φ (p.1 k) + p.2))
          (past ω, w k ω) := by
      filter_upwards [h.step k hk'] with ω hω
      simp only [hpast, ratio_congr S₁ Φ R V k (fun j => x j ω) z, min_self, ← hω, hh']
      rw [ratio, Finset.prod_range_succ, ratio]
      ring
    have mr : Measurable fun p : (ℕ → Vec n) × Vec n => ratio S₁ Φ R V k p.1 z :=
      measurable_ratio _ _ _ _ _ measurable_fst measurable_const
    have mk : Measurable fun p : (ℕ → Vec n) × Vec n => p.1 k :=
      (measurable_pi_apply k).comp measurable_fst
    have mF : Measurable (fun p : (ℕ → Vec n) × Vec n =>
        ratio S₁ Φ R V k p.1 z * dens R (z k) (p.1 k) * h' (act Φ (p.1 k) + p.2)) := by
      refine (mr.mul (measurable_dens _ measurable_const mk)).mul (mh'.comp ?_)
      exact ((measurable_act Φ).comp mk).add measurable_snd
    rw [lintegral_congr_ae h1, ← lintegral_map mF (mpast.prodMk (h.measw k)),
      (indepFun_iff_map_prod_eq_prod_map_map mpast.aemeasurable (h.measw k).aemeasurable).1
        (h.indep k hk'), h.law k hk', lintegral_prod _ mF.aemeasurable]
    set H : Vec n → ℝ≥0∞ := fun a => ∫⁻ y, h' (act Φ a + y) ∂(multivariateGaussian 0 Q) with hH
    have mH : Measurable H := by
      refine Measurable.lintegral_prod_right' (f := fun p : Vec n × Vec n => h' (act Φ p.1 + p.2)) ?_
      fun_prop
    have h2 : ∀ s : ℕ → Vec n, ∫⁻ y, ratio S₁ Φ R V k s z * dens R (z k) (s k)
        * h' (act Φ (s k) + y) ∂(multivariateGaussian 0 Q)
        = ratio S₁ Φ R V k s z * (dens R (z k) (s k) * H (s k)) := by
      intro s
      rw [lintegral_const_mul _ (by fun_prop), mul_assoc]
    simp_rw [h2]
    have mG : Measurable fun s : ℕ → Vec n =>
        ratio S₁ Φ R V k s z * (dens R (z k) (s k) * H (s k)) := by
      have mk' : Measurable fun s : ℕ → Vec n => s k := measurable_pi_apply k
      exact (measurable_ratio _ _ _ _ _ measurable_id measurable_const).mul
        ((measurable_dens _ measurable_const mk').mul (mH.comp mk'))
    rw [lintegral_map mG mpast]
    have h3 : ∀ ω, ratio S₁ Φ R V k (past ω) z * (dens R (z k) (past ω k) * H (past ω k))
        = ratio S₁ Φ R V k (fun j => x j ω) z * (fun a => dens R (z k) a * H a) (x k ω) := by
      intro ω
      simp only [hpast, ratio_congr S₁ Φ R V k (fun j => x j ω) z, min_self]
    simp_rw [h3]
    rw [ih hk'.le (fun a => dens R (z k) a * H a) (by fun_prop), ← lintegral_gaussian hR _ mH, hH]
    have h4 : ∫⁻ a, ∫⁻ y, h' (act Φ a + y) ∂(multivariateGaussian 0 Q)
        ∂(multivariateGaussian (z k) R) = ∫⁻ y, h' y ∂(multivariateGaussian (act Φ (z k)) V) := by
      have ms : Measurable fun p : Vec n × Vec n => act Φ p.1 + p.2 := by fun_prop
      rw [hVdef, ← gaussian_step hR.posSemidef hQ, lintegral_map mh' ms]
      exact (lintegral_prod _ (mh'.comp ms).aemeasurable).symm
    rw [h4, lintegral_gaussian hV _ mh']
    refine lintegral_congr fun y => ?_
    rw [hh', ← mul_assoc, dens_mul_idens, one_mul]

/-- Logarithm of the test function `g`. -/
noncomputable def logg (S₁ Φ R V U : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (x z : ℕ → Vec n) : ℝ :=
  -logN S₁ 0 (x 0) + (∑ j ∈ Finset.range m,
    (logN R (z j) (x j) - logN V (act Φ (z j)) (x (j + 1)))) + logN U (z m) (x m)

theorem measurable_logg {α : Type*} [MeasurableSpace α] (S₁ Φ R V U : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) {f g : α → ℕ → Vec n} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => logg S₁ Φ R V U k (f a) (g a) := by
  have hf' : ∀ j, Measurable fun a => f a j := fun j => (measurable_pi_apply j).comp hf
  have hg' : ∀ j, Measurable fun a => g a j := fun j => (measurable_pi_apply j).comp hg
  have h1 : Measurable fun a => -logN S₁ 0 (f a 0) := (measurable_logN _ measurable_const (hf' 0)).neg
  have h2 : ∀ j ∈ Finset.range k, Measurable fun a =>
      logN R (g a j) (f a j) - logN V (act Φ (g a j)) (f a (j + 1)) := fun j _ =>
    (measurable_logN _ (hg' j) (hf' j)).sub
      (measurable_logN _ ((measurable_act Φ).comp (hg' j)) (hf' (j + 1)))
  have h3 := Finset.measurable_fun_sum _ h2
  have h4 : Measurable fun a => logN U (g a k) (f a k) := measurable_logN _ (hg' k) (hf' k)
  unfold logg
  exact (h1.add h3).add h4

theorem ofReal_exp_logg (S₁ Φ R V U : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (x z : ℕ → Vec n) :
    ENNReal.ofReal (exp (logg S₁ Φ R V U m x z)) = ratio S₁ Φ R V m x z * dens U (z m) (x m) := by
  rw [logg, exp_add, exp_add, exp_sum, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  unfold ratio dens idens
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, exp_add, ENNReal.ofReal_mul (exp_pos _).le]

/-- 3 and 4: information is at least the mean of the logarithm of the test function. -/
theorem Chain.le_klDiv {S₁ Φ Q R U : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    {x w z : ℕ → Ω → Vec n} (h : Chain P S₁ Φ Q m x w) (hz : ∀ j, Measurable (z j))
    (hS : S₁.PosDef) (hQ : Q.PosSemidef) (hR : R.PosDef) (hU : U.PosDef)
    (hV : (Φ * R * Φᵀ + Q).PosDef)
    (hint : Integrable (fun ω => logg S₁ Φ R (Φ * R * Φᵀ + Q) U m (fun j => x j ω)
      (fun j => z j ω)) P) :
    ENNReal.ofReal (∫ ω, logg S₁ Φ R (Φ * R * Φᵀ + Q) U m (fun j => x j ω) (fun j => z j ω) ∂P)
      ≤ klDiv (P.map fun ω => ((fun j => x j ω), (fun j => z j ω)))
          ((P.map fun ω j => x j ω).prod (P.map fun ω j => z j ω)) := by
  have mx : Measurable fun ω j => x j ω := Measurable.of_eval h.meas
  have mz : Measurable fun ω j => z j ω := Measurable.of_eval hz
  have := isProb_map (μ := P) mx.aemeasurable
  have := isProb_map (μ := P) mz.aemeasurable
  have := isProb_map (μ := P) (mx.prodMk mz).aemeasurable
  have mf : Measurable fun p : (ℕ → Vec n) × (ℕ → Vec n) =>
      logg S₁ Φ R (Φ * R * Φᵀ + Q) U m p.1 p.2 :=
    measurable_logg _ _ _ _ _ _ measurable_fst measurable_snd
  have e := integral_map (μ := P) (mx.prodMk mz).aemeasurable mf.aestronglyMeasurable
  rw [← e]
  refine ofReal_integral_le_klDiv mf ?_ ?_
  · exact (integrable_map_measure mf.aestronglyMeasurable (mx.prodMk mz).aemeasurable).2 hint
  · have me : Measurable fun p : (ℕ → Vec n) × (ℕ → Vec n) =>
        ENNReal.ofReal (exp (logg S₁ Φ R (Φ * R * Φᵀ + Q) U m p.1 p.2)) := by fun_prop
    rw [lintegral_prod_symm _ me.aemeasurable]
    have h1 : ∀ c : ℕ → Vec n, ∫⁻ s, ENNReal.ofReal
        (exp (logg S₁ Φ R (Φ * R * Φᵀ + Q) U m s c)) ∂(P.map fun ω j => x j ω) = 1 := by
      intro c
      rw [lintegral_map (by fun_prop) mx]
      simp_rw [ofReal_exp_logg]
      rw [h.lintegral_ratio hS hQ hR hV c m le_rfl (fun y => dens U (c m) y) (by fun_prop)]
      have := lintegral_gaussian hU (c m) (h := fun _ => 1) measurable_const
      simpa using this.symm
    simp [h1]

end TSU
