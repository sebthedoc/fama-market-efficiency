import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

open Finset Matrix Filter Topology

namespace Reinsurance

/-- A reinsurance network, seen from its contracts `ι` between firms `V`: who insures, who is
insured, the coinsurance rate `γ`, shock `s`, deductible `d` and cap (`none` = no cap). -/
structure Network (V ι : Type) where
  insurer : ι → V
  insured : ι → V
  γ : ι → ℝ
  s : ι → ℝ
  d : ι → ℝ
  cap : ι → Option ℝ
  γ_nonneg : ∀ i, 0 ≤ γ i
  cap_nonneg : ∀ i, ∀ c ∈ cap i, 0 ≤ c

/-- The minimum with a cap; no cap changes nothing. -/
noncomputable def capAt : Option ℝ → ℝ → ℝ
  | none, y => y
  | some c, y => min y c

variable {V ι : Type} [Fintype ι]

namespace Network
variable (N : Network V ι)

open Classical in
/-- Adjacency matrix of the line graph: the insurer of `j` is the firm insured by `i`. -/
noncomputable def X (i j : ι) : ℝ := if N.insurer j = N.insured i then 1 else 0

/-- `X ℓ + s - d`. -/
noncomputable def load (l : ι → ℝ) (i : ι) : ℝ := ∑ j, N.X i j * l j + N.s i - N.d i

/-- `Φ(ℓ) = (γ (X ℓ + s - d) ∨ 0) ∧ c`. -/
noncomputable def Φ (l : ι → ℝ) (i : ι) : ℝ := capAt (N.cap i) (max (N.γ i * N.load l i) 0)

/-- `B(ℓ) i i = 1`: the deductible is met. -/
def B (l : ι → ℝ) (i : ι) : Prop := 0 ≤ N.load l i
/-- `C(ℓ) i i = 1`: the cap is reached. -/
def C (l : ι → ℝ) (i : ι) : Prop := ∃ c ∈ N.cap i, c ≤ N.γ i * N.load l i

open Classical in
/-- `Ψ γ B X Ψᵀ` at `ℓ`: rows and columns of the contracts that have not reached their cap. -/
noncomputable def Red (l : ι → ℝ) : Matrix {i // ¬ N.C l i} {i // ¬ N.C l i} ℝ :=
  fun i j => if N.B l i then N.γ i * N.X i j else 0

/-- Everywhere a local contraction: in every nonempty `(B, C)`-constant set of the domain `ℓ ≥ 0`
the spectral radius of `Ψ γ B X Ψᵀ` is less than 1. -/
def LocallyContracting : Prop :=
  ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → open Classical in
    spectralRadius ℂ ((N.Red l).map (fun x : ℝ => (x : ℂ))) < 1

/-- The standing assumptions of the model on layers. Contracts in different layers that reinsure
the same firm are never activated at the same time, and within a layer a firm reinsures at most
100%. -/
structure Layered (layer : ι → ℕ) : Prop where
  one_at_a_time : ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → ∀ i j, N.insured i = N.insured j →
    N.B l i → ¬ N.C l i → N.B l j → ¬ N.C l j → layer i = layer j
  full : ∀ (u : V) (k : ℕ), (open Classical in
    ∑ i with N.insured i = u ∧ layer i = k, N.γ i) ≤ 1

end Network

/-! ### Powers of a matrix with spectral radius below 1 -/

section Powers
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma pow_tendsto {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : spectralRadius ℂ A < 1) (i j : n) : Tendsto (fun k => (A ^ k) i j) atTop (𝓝 0) := by
  have g := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast hr1
  have ev := g.eventually (gt_mem_nhds hr)
  have b : ∀ᶠ k : ℕ in atTop, ‖A ^ k‖ ≤ (r : ℝ) ^ k := by
    filter_upwards [ev, eventually_gt_atTop 0] with k hk hk0
    have h1 : ‖A ^ k‖ ^ (1 / (k : ℝ)) < r := by
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ENNReal.coe_ne_top).1 hk
      simpa using this
    have h2 := pow_le_pow_left₀ (by positivity) h1.le k
    rwa [← Real.rpow_natCast (‖A ^ k‖ ^ (1 / (k : ℝ))) k, ← Real.rpow_mul (norm_nonneg _),
      one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h2
  have z : Tendsto (fun k => A ^ k) atTop (𝓝 0) :=
    squeeze_zero_norm' b (tendsto_pow_atTop_nhds_zero_of_lt_one r.2 hr1')
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp z

lemma radius_lt {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℂ)
    (h : ∀ z ∈ spectrum ℂ A, ‖z‖₊ < 1) : spectralRadius ℂ A < 1 := by
  exact_mod_cast spectrum.spectralRadius_lt_of_forall_lt A h
end Powers

lemma mem_spec {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, eq_comm]

namespace Network
variable (N : Network V ι)

lemma X_nonneg (i j : ι) : 0 ≤ N.X i j := by unfold X; split_ifs <;> norm_num

open Classical in
/-- The same matrix with zero rows and columns for the capped contracts. -/
noncomputable def Mat (l : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => if N.B l i ∧ ¬ N.C l i ∧ ¬ N.C l j then N.γ i * N.X i j else 0

lemma Mat_nonneg (l : ι → ℝ) (i j : ι) : 0 ≤ N.Mat l i j := by
  unfold Mat; split_ifs
  · exact mul_nonneg (N.γ_nonneg i) (N.X_nonneg i j)
  · exact le_rfl

open Classical in
lemma Mat_pow {l : ι → ℝ} (h : spectralRadius ℂ ((N.Red l).map (fun x : ℝ => (x : ℂ))) < 1)
    (i j : ι) : Tendsto (fun k => (N.Mat l ^ k) i j) atTop (𝓝 0) := by
  haveI : Nonempty ι := ⟨i⟩
  have key : spectralRadius ℂ ((N.Mat l).map (fun x : ℝ => (x : ℂ))) < 1 := by
    refine radius_lt _ fun z hz => ?_
    by_cases z0 : z = 0
    · simp [z0]
    obtain ⟨v, hv, e⟩ := (mem_spec _ _).1 hz
    have e' : ∀ i, ∑ j, ((N.Mat l i j : ℝ) : ℂ) * v j = z * v i := fun i => congrFun e i
    have v0 : ∀ i, N.C l i → v i = 0 := by
      intro i hi
      have := e' i
      simp only [Mat, hi, not_true, false_and, and_false, ite_false, Complex.ofReal_zero, zero_mul,
        sum_const_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left z0
    have : z ∈ spectrum ℂ ((N.Red l).map (fun x : ℝ => (x : ℂ))) := by
      refine (mem_spec _ _).2 ⟨fun i => v i, fun h0 => hv ?_, ?_⟩
      · funext i
        by_cases hi : N.C l i
        · exact v0 i hi
        · exact congrFun h0 ⟨i, hi⟩
      · funext i
        change ∑ j : {j // ¬ N.C l j}, ((N.Red l i j : ℝ) : ℂ) * v j = z * v i
        have sp := Fintype.sum_subtype_add_sum_subtype (fun j => N.C l j)
          (fun j => ((N.Mat l i j : ℝ) : ℂ) * v j)
        have z1 : ∑ j : {j // N.C l j}, ((N.Mat l i j : ℝ) : ℂ) * v j = 0 :=
          sum_eq_zero fun j _ => by rw [v0 _ j.2, mul_zero]
        rw [z1, zero_add] at sp
        rw [← e' i, ← sp]
        refine sum_congr rfl fun j _ => ?_
        congr 2
        simp only [Red, Mat, i.2, j.2, not_false_iff, and_true]
    rw [spectralRadius_eq_of_unital] at h
    have h2 : (‖z‖₊ : ENNReal) < 1 :=
      lt_of_le_of_lt (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ _) => (‖k‖₊ : ENNReal)) z this) h
    exact_mod_cast h2
  have t := pow_tendsto _ key i j
  have : ∀ k, (((N.Mat l).map (fun x : ℝ => (x : ℂ))) ^ k) i j = (((N.Mat l ^ k) i j : ℝ) : ℂ) := by
    intro k
    have := congrFun (congrFun (map_pow (Complex.ofRealHom.mapMatrix) (N.Mat l) k) i) j
    exact this.symm
  simp only [this] at t
  exact_mod_cast (Complex.continuous_re.tendsto _).comp t

/-! ### Monotonicity and continuity -/

lemma capAt_mono (c : Option ℝ) {x y : ℝ} (h : x ≤ y) : capAt c x ≤ capAt c y := by
  cases c with
  | none => exact h
  | some c => exact min_le_min h le_rfl

lemma load_mono {l q : ι → ℝ} (h : ∀ i, l i ≤ q i) (i : ι) : N.load l i ≤ N.load q i := by
  have : ∑ j, N.X i j * l j ≤ ∑ j, N.X i j * q j :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (N.X_nonneg i j)
  unfold load; linarith

lemma Φ_mono {l q : ι → ℝ} (h : ∀ i, l i ≤ q i) (i : ι) : N.Φ l i ≤ N.Φ q i :=
  capAt_mono _ (max_le_max (mul_le_mul_of_nonneg_left (N.load_mono h i) (N.γ_nonneg i)) le_rfl)

lemma Φ_nonneg (l : ι → ℝ) (i : ι) : 0 ≤ N.Φ l i := by
  unfold Φ
  have h := N.cap_nonneg i
  cases hc : N.cap i with
  | none => exact le_max_right _ _
  | some c => rw [hc] at h; exact le_min (le_max_right _ _) (h c rfl)

lemma Φ_cont (i : ι) : Continuous fun l => N.Φ l i := by
  have h : Continuous fun l : ι → ℝ => max (N.γ i * N.load l i) 0 := by
    unfold load; fun_prop
  unfold Φ
  cases N.cap i with
  | none => exact h
  | some c => exact h.min continuous_const

/-- The value of the cap (0 without a cap; used only when the cap is reached). -/
def capVal : Option ℝ → ℝ
  | none => 0
  | some c => c

lemma Φ_capped {l : ι → ℝ} {i : ι} (h : N.C l i) : N.Φ l i = capVal (N.cap i) := by
  obtain ⟨c, hc, hle⟩ := h
  have hc' : N.cap i = some c := hc
  unfold Φ; rw [hc']; exact min_eq_right (hle.trans (le_max_left _ _))

lemma Φ_active {l : ι → ℝ} {i : ι} (hB : N.B l i) (h : ¬ N.C l i) :
    N.Φ l i = N.γ i * N.load l i := by
  have h0 : 0 ≤ N.γ i * N.load l i := mul_nonneg (N.γ_nonneg i) hB
  unfold Φ; rw [max_eq_left h0]
  cases hc : N.cap i with
  | none => rfl
  | some c =>
    refine min_eq_left (le_of_lt (not_le.1 fun g => h ⟨c, ?_, g⟩))
    rw [hc]; rfl

lemma Φ_inactive {l : ι → ℝ} {i : ι} (hB : ¬ N.B l i) : N.Φ l i = 0 := by
  have h0 : N.γ i * N.load l i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (N.γ_nonneg i) (not_le.1 hB).le
  have h := N.cap_nonneg i
  unfold Φ; rw [max_eq_right h0]
  cases hc : N.cap i with
  | none => rfl
  | some c => rw [hc] at h; exact min_eq_left (h c rfl)

lemma B_mono {l q : ι → ℝ} (h : ∀ i, l i ≤ q i) {i : ι} (hi : N.B l i) : N.B q i :=
  le_trans hi (N.load_mono h i)

lemma C_mono {l q : ι → ℝ} (h : ∀ i, l i ≤ q i) {i : ι} (hi : N.C l i) : N.C q i := by
  obtain ⟨c, hc, g⟩ := hi
  exact ⟨c, hc, g.trans (mul_le_mul_of_nonneg_left (N.load_mono h i) (N.γ_nonneg i))⟩

/-! ### Existence -/

open Classical in
/-- Above every nonnegative `p ≤ Φ p` there is a fixed point. -/
lemma exists_above (hloc : N.LocallyContracting) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hpp : ∀ i, p i ≤ N.Φ p i) : ∃ q, N.Φ q = q ∧ ∀ i, p i ≤ q i := by
  let x : ℕ → ι → ℝ := fun k => N.Φ^[k] p
  have xs : ∀ k, x (k + 1) = N.Φ (x k) := fun k => Function.iterate_succ_apply' _ _ _
  have step : ∀ k i, x k i ≤ x (k + 1) i := by
    intro k
    induction k with
    | zero => exact hpp
    | succ k ih => intro i; rw [xs k, xs (k + 1)]; exact N.Φ_mono ih i
  have xmono : ∀ i, Monotone fun k => x k i := fun i => monotone_nat_of_le_succ fun k => step k i
  have x0 : ∀ k i, 0 ≤ x k i := fun k i => (hp i).trans (xmono i (Nat.zero_le k))
  let f : ℕ →o Finset ι × Finset ι :=
    { toFun := fun k => (univ.filter fun i => N.B (x k) i, univ.filter fun i => N.C (x k) i)
      monotone' := by
        intro a b hab
        have h : ∀ i, x a i ≤ x b i := fun i => xmono i hab
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact N.B_mono h hi
        · simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact N.C_mono h hi }
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition f
  have f1 : ∀ k i, i ∈ (f k).1 ↔ N.B (x k) i := fun k i => by
    change i ∈ univ.filter _ ↔ _; simp
  have f2 : ∀ k i, i ∈ (f k).2 ↔ N.C (x k) i := fun k i => by
    change i ∈ univ.filter _ ↔ _; simp
  have hB : ∀ m, n ≤ m → ∀ i, N.B (x m) i ↔ N.B (x n) i := fun m hm i => by
    rw [← f1, ← f1, hn m hm]
  have hC : ∀ m, n ≤ m → ∀ i, N.C (x m) i ↔ N.C (x n) i := fun m hm i => by
    rw [← f2, ← f2, hn m hm]
  have cv : ∀ k, n ≤ k → ∀ i, N.C (x n) i → x (k + 1) i = capVal (N.cap i) := fun k hk i hi => by
    rw [xs k]; exact N.Φ_capped ((hC k hk i).2 hi)
  have av : ∀ k, n ≤ k → ∀ i, N.B (x n) i → ¬ N.C (x n) i →
      x (k + 1) i = N.γ i * N.load (x k) i := fun k hk i hb hi => by
    rw [xs k]; exact N.Φ_active ((hB k hk i).2 hb) fun h => hi ((hC k hk i).1 h)
  have iv : ∀ k, n ≤ k → ∀ i, ¬ N.B (x n) i → x (k + 1) i = 0 := fun k hk i hb => by
    rw [xs k]; exact N.Φ_inactive fun h => hb ((hB k hk i).1 h)
  set M := N.Mat (x n) with hM
  have Mlim : ∀ i j, Tendsto (fun k => (M ^ k) i j) atTop (𝓝 0) := N.Mat_pow (hloc _ (x0 n))
  have rec1 : ∀ m, n + 1 ≤ m → x (m + 2) - x (m + 1) = M *ᵥ (x (m + 1) - x m) := by
    intro m hm
    have capd : ∀ j, N.C (x n) j → (x (m + 1) - x m) j = 0 := by
      intro j hj
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Pi.sub_apply, cv (m' + 1) (by omega) j hj, cv m' (by omega) j hj, sub_self]
    funext i
    change x (m + 1 + 1) i - x (m + 1) i = ∑ j, M i j * (x (m + 1) - x m) j
    by_cases ci : N.C (x n) i
    · rw [cv (m + 1) (by omega) i ci, cv m (by omega) i ci, sub_self,
        sum_eq_zero fun j _ => by simp [hM, Mat, ci]]
    by_cases bi : N.B (x n) i
    · rw [av (m + 1) (by omega) i bi ci, av m (by omega) i bi ci, ← mul_sub]
      have : N.load (x (m + 1)) i - N.load (x m) i = ∑ j, N.X i j * (x (m + 1) - x m) j := by
        unfold load; simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]; ring
      rw [this, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases cj : N.C (x n) j
      · rw [capd j cj]; ring
      · simp only [hM, Mat, bi, ci, cj, not_false_iff, and_true, ite_true]; ring
    · rw [iv (m + 1) (by omega) i bi, iv m (by omega) i bi, sub_self,
        sum_eq_zero fun j _ => by simp [hM, Mat, bi]]
  have vlim : ∀ (v : ι → ℝ) i, Tendsto (fun k => ((M ^ k) *ᵥ v) i) atTop (𝓝 0) := by
    intro v i
    have := tendsto_finsetSum univ fun j (_ : j ∈ univ) => (Mlim i j).mul_const (v j)
    simp only [zero_mul, sum_const_zero] at this
    exact this
  have hdet : (1 - M).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    have hk : ∀ k : ℕ, (M ^ k) *ᵥ v = v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, ← hv0, ih]
    apply hv; funext i
    have := vlim v i
    simp only [hk] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  let z0 := x (n + 2) - x (n + 1)
  obtain ⟨y, hy⟩ : ∃ y, y - M *ᵥ y = z0 := by
    refine ⟨(1 - M)⁻¹ *ᵥ z0, ?_⟩
    have : (1 - M) *ᵥ ((1 - M)⁻¹ *ᵥ z0) = z0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
        Matrix.one_mulVec]
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at this
  have diff : ∀ r, x (n + 1 + r + 1) - x (n + 1 + r) = (M ^ r) *ᵥ z0 := by
    intro r
    induction r with
    | zero => simp [z0]
    | succ r ih =>
      have := rec1 (n + 1 + r) (by omega)
      rw [ih, Matrix.mulVec_mulVec, ← pow_succ'] at this
      exact this
  have form : ∀ r, x (n + 1 + r) = x (n + 1) + y - (M ^ r) *ᵥ y := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have := diff r
      rw [← hy, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ, sub_eq_iff_eq_add, ih] at this
      rw [← add_assoc, this]; abel
  have lim : Tendsto (fun r => x (n + 1 + r)) atTop (𝓝 (x (n + 1) + y)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    simp only [form]
    have := (vlim y i).const_sub ((x (n + 1) + y) i)
    simpa using this
  refine ⟨x (n + 1) + y, ?_, fun i => ?_⟩
  · funext i
    have a := ((N.Φ_cont i).tendsto _).comp lim
    have b : Tendsto (fun r => x (n + 1 + r + 1) i) atTop (𝓝 ((x (n + 1) + y) i)) :=
      (tendsto_pi_nhds.1 lim i).comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique a (b.congr fun r => ?_)
    rw [xs]; rfl
  · exact ge_of_tendsto' (tendsto_pi_nhds.1 lim i) fun r => xmono i (Nat.zero_le _)

/-! ### Uniqueness -/

open Classical in
/-- Payments of one contract along a path on which the load rises at the rate `D ≥ 0`: the right
derivative is `g D` while the contract is active, and 0 otherwise. -/
lemma clamp_deriv (c : Option ℝ) {g D : ℝ} (hg : 0 ≤ g) (hD : 0 ≤ D) (L t : ℝ) :
    HasDerivWithinAt (fun s => capAt c (max (g * (L + s * D)) 0))
      (if 0 ≤ L + t * D ∧ ¬ ∃ a ∈ c, a ≤ g * (L + t * D) then g * D else 0) (Set.Ici t) t := by
  have lin : HasDerivWithinAt (fun s => g * (L + s * D)) (g * D) (Set.Ici t) t := by
    have := (((hasDerivAt_id t).mul_const D).const_add L).const_mul g
    simpa using this.hasDerivWithinAt
  have cont : Continuous fun s => L + s * D := by fun_prop
  by_cases h0 : 0 ≤ L + t * D
  · have pos : ∀ s ∈ Set.Ici t, max (g * (L + s * D)) 0 = g * (L + s * D) := by
      intro s hs
      have : t * D ≤ s * D := mul_le_mul_of_nonneg_right hs hD
      exact max_eq_left (mul_nonneg hg (by linarith))
    cases c with
    | none =>
      have : ¬ ∃ a ∈ (none : Option ℝ), a ≤ g * (L + t * D) := by simp
      rw [ite_eq_left ⟨h0, this⟩]
      exact lin.congr (fun s hs => pos s hs) (pos t Set.self_mem_Ici)
    | some c =>
      by_cases hc : c ≤ g * (L + t * D)
      · have : ∃ a ∈ some c, a ≤ g * (L + t * D) := ⟨c, rfl, hc⟩
        rw [ite_eq_right fun h => h.2 this]
        have e : ∀ s ∈ Set.Ici t, capAt (some c) (max (g * (L + s * D)) 0) = c := by
          intro s hs
          rw [pos s hs]
          have : t * D ≤ s * D := mul_le_mul_of_nonneg_right hs hD
          exact min_eq_right (hc.trans (mul_le_mul_of_nonneg_left (by linarith) hg))
        exact (hasDerivWithinAt_const t _ c).congr e (e t Set.self_mem_Ici)
      · have : ¬ ∃ a ∈ some c, a ≤ g * (L + t * D) := by
          rintro ⟨a, ha, h⟩; cases ha; exact hc h
        rw [ite_eq_left ⟨h0, this⟩]
        have ev : ∀ᶠ s in 𝓝[Set.Ici t] t, g * (L + s * D) < c :=
          nhdsWithin_le_nhds ((continuous_const.mul cont).continuousAt.eventually_lt
            continuousAt_const (not_le.1 hc))
        refine lin.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [ev, self_mem_nhdsWithin] with s h1 h2
          rw [pos s h2]; exact min_eq_left h1.le
        · rw [pos t Set.self_mem_Ici]; exact min_eq_left (not_le.1 hc).le
  · rw [ite_eq_right fun h => h0 h.1]
    have ev : ∀ᶠ s in 𝓝[Set.Ici t] t, L + s * D < 0 :=
      nhdsWithin_le_nhds (cont.continuousAt.eventually_lt continuousAt_const (not_le.1 h0))
    have e : ∀ s, L + s * D < 0 → max (g * (L + s * D)) 0 = 0 := fun s h =>
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hg h.le)
    refine (hasDerivWithinAt_const t _ (capAt c 0)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [ev] with s h; rw [e s h]
    · rw [e t (not_le.1 h0)]

/-- If a function rises by `K` on `[0, 1]` and its right derivative is at most `K`, then the right
derivative at 0 is `K`. -/
lemma deriv_eq_of_full {H H' : ℝ → ℝ} {K : ℝ} (hc : Continuous H)
    (hd : ∀ t, HasDerivWithinAt H (H' t) (Set.Ici t) t)
    (hK : ∀ t ∈ Set.Ico (0 : ℝ) 1, H' t ≤ K) (h1 : H 1 = H 0 + K) : H' 0 = K := by
  have up : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a ≤ b → H b ≤ H a + (b - a) * K := by
    intro a b ha hb hab
    have lin : ∀ x : ℝ, HasDerivAt (fun s => H a + (s - a) * K) K x := fun x => by
      simpa using (((hasDerivAt_id x).sub_const a).mul_const K).const_add (H a)
    exact image_le_of_deriv_right_le_deriv_boundary (f := H) (f' := H') (a := a) (b := b)
      (B := fun s => H a + (s - a) * K) (B' := fun _ => K) hc.continuousOn (fun x _ => hd x)
      (by simp) (fun x _ => (lin x).continuousAt.continuousWithinAt)
      (fun x _ => (lin x).hasDerivWithinAt)
      (fun x hx => hK x ⟨ha.trans hx.1, hx.2.trans_le hb⟩) ⟨hab, le_rfl⟩
  have eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = H 0 + t * K := by
    intro t ht
    have a := up 0 t le_rfl ht.2 ht.1
    have b := up t 1 ht.1 le_rfl ht.2
    rw [h1] at b; simp only [sub_zero] at a
    nlinarith
  have l2 : HasDerivWithinAt H K (Set.Ici 0) 0 := by
    have lin : HasDerivWithinAt (fun s => H 0 + s * K) K (Set.Ici (0 : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const K).const_add (H 0)).hasDerivWithinAt
    refine lin.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with s hs using eq s hs
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hd 0) l2

open Classical in
/-- A firm passes on at most 100% of an additional loss. -/
lemma column_le {layer : ι → ℕ} (hL : N.Layered layer) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (j : ι) :
    ∑ i, (if N.B l i ∧ ¬ N.C l i then N.γ i * N.X i j else 0) ≤ 1 := by
  by_cases h : ∃ k, (N.B l k ∧ ¬ N.C l k) ∧ N.insurer j = N.insured k
  · obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := h
    refine le_trans ?_ (hL.full (N.insurer j) (layer k))
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : (N.B l i ∧ ¬ N.C l i) ∧ N.insurer j = N.insured i
    · have := hL.one_at_a_time l hl i k (hi.2.symm.trans hk) hi.1.1 hi.1.2 hk1 hk2
      rw [ite_eq_left hi.1, ite_eq_left ⟨hi.2.symm, this⟩]; simp [X, hi.2]
    · have z : (if N.B l i ∧ ¬ N.C l i then N.γ i * N.X i j else 0) = 0 := by
        split_ifs with h1
        · have : ¬ N.insurer j = N.insured i := fun g => hi ⟨h1, g⟩
          simp [X, this]
        · rfl
      rw [z]; split_ifs
      · exact N.γ_nonneg i
      · exact le_rfl
  · rw [sum_eq_zero]
    · exact zero_le_one
    · intro i _
      split_ifs with h1
      · have : ¬ N.insurer j = N.insured i := fun g => h ⟨i, h1, g⟩
        simp [X, this]
      · rfl

open Classical in
/-- Two ordered fixed points are equal. -/
lemma eq_of_le {layer : ι → ℕ} (hL : N.Layered layer) (hloc : N.LocallyContracting)
    {l q : ι → ℝ} (hl : N.Φ l = l) (hq : N.Φ q = q) (hlq : ∀ i, l i ≤ q i) : l = q := by
  by_contra hne
  have l0 : ∀ i, 0 ≤ l i := fun i => by rw [← hl]; exact N.Φ_nonneg l i
  let h : ι → ℝ := fun i => q i - l i
  have h0 : ∀ i, 0 ≤ h i := fun i => sub_nonneg.2 (hlq i)
  let D : ι → ℝ := fun i => ∑ j, N.X i j * h j
  have D0 : ∀ i, 0 ≤ D i := fun i => sum_nonneg fun j _ => mul_nonneg (N.X_nonneg i j) (h0 j)
  let path : ℝ → ι → ℝ := fun t i => l i + t * h i
  have path0 : ∀ t, 0 ≤ t → ∀ i, 0 ≤ path t i := fun t ht i =>
    add_nonneg (l0 i) (mul_nonneg ht (h0 i))
  have pl : ∀ t i, N.load (path t) i = N.load l i + t * D i := by
    intro t i
    simp only [load, path, D, mul_add, sum_add_distrib, mul_sum]
    have : ∑ j, N.X i j * (t * h j) = ∑ j, t * (N.X i j * h j) :=
      sum_congr rfl fun j _ => by ring
    rw [this]; ring
  let act : ℝ → ι → Prop := fun t i => N.B (path t) i ∧ ¬ N.C (path t) i
  let g : ℝ → ι → ℝ := fun t i => if act t i then N.γ i * D i else 0
  have der : ∀ i t, HasDerivWithinAt (fun s => N.Φ (path s) i) (g t i) (Set.Ici t) t := by
    intro i t
    have := clamp_deriv (N.cap i) (N.γ_nonneg i) (D0 i) (N.load l i) t
    simp only [← pl] at this
    refine HasDerivWithinAt.congr_deriv (f := fun s => N.Φ (path s) i) this ?_
    by_cases ha : act t i
    · exact (ite_eq_left ha).trans (ite_eq_left ha).symm
    · exact (ite_eq_right ha).trans (ite_eq_right ha).symm
  have pc : ∀ i, Continuous fun s => N.Φ (path s) i := fun i =>
    (N.Φ_cont i).comp (continuous_pi fun j => by simp only [path]; fun_prop)
  have p0 : path 0 = l := by funext i; simp [path]
  have p1 : path 1 = q := by funext i; simp [path, h]
  have gcol : ∀ t, ∑ i, g t i = ∑ j, h j * ∑ i, if act t i then N.γ i * N.X i j else 0 := by
    intro t
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [g, D]
    split_ifs
    · rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    · simp
  have tot : ∑ i, g 0 i = ∑ j, h j := by
    refine deriv_eq_of_full (H := fun s => ∑ i, N.Φ (path s) i) (H' := fun t => ∑ i, g t i)
      (continuous_finsetSum _ fun i _ => pc i)
      (fun t => HasDerivWithinAt.fun_sum fun i _ => der i t) (fun t ht => ?_) ?_
    · rw [gcol]
      exact sum_le_sum fun j _ => mul_le_of_le_one_right (h0 j) (N.column_le hL (path0 t ht.1) j)
    · simp only [p0, p1, hl, hq, h, sum_sub_distrib]; ring
  have full : ∀ j, 0 < h j → ∑ i, (if act 0 i then N.γ i * N.X i j else 0) = 1 := by
    intro j hj
    have e : ∑ j, h j * (1 - ∑ i, if act 0 i then N.γ i * N.X i j else 0) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib]; rw [← gcol, tot, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h0 j)
      (sub_nonneg.2 (N.column_le hL (path0 0 le_rfl) j))).1 e j (mem_univ j)
    have := (mul_eq_zero.1 this).resolve_left hj.ne'
    linarith
  -- a contract that is active at `l` and insures a firm with a rising loss, pays more at `q`
  have rise : ∀ i j, act 0 i → 0 < h j → N.γ i * N.X i j ≠ 0 → 0 < h i := by
    intro i j ai hj hne
    rcases (h0 i).lt_or_eq with hi | hi
    · exact hi
    exfalso
    have Xp : 0 < N.X i j := lt_of_le_of_ne (N.X_nonneg i j) (Ne.symm (right_ne_zero_of_mul hne))
    have γp : 0 < N.γ i := lt_of_le_of_ne (N.γ_nonneg i) (Ne.symm (left_ne_zero_of_mul hne))
    have Dp : 0 < D i := lt_of_lt_of_le (mul_pos Xp hj)
      (single_le_sum (f := fun j => N.X i j * h j)
        (fun j _ => mul_nonneg (N.X_nonneg i j) (h0 j)) (mem_univ j))
    have const : ∀ s ∈ Set.Icc (0 : ℝ) 1, N.Φ (path s) i = l i := by
      intro s hs
      have a := N.Φ_mono (l := l) (q := path s)
        (fun j => by simp only [path]; linarith [mul_nonneg hs.1 (h0 j)]) i
      have b := N.Φ_mono (l := path s) (q := q)
        (fun j => by
          have := mul_le_of_le_one_left (h0 j) hs.2
          simp only [path, h] at *; linarith) i
      rw [hl] at a; rw [hq] at b
      have : q i = l i := by simp only [h] at hi; linarith
      linarith
    have z : HasDerivWithinAt (fun s => N.Φ (path s) i) 0 (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) _ (l i)).congr_of_eventuallyEq ?_
        (const 0 ⟨le_rfl, zero_le_one⟩)
      filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with s hs using const s hs
    have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (der i 0) z
    simp only [g, ite_eq_left ai] at this
    exact (mul_pos γp Dp).ne' this
  let J : Finset ι := univ.filter fun i => act 0 i ∧ 0 < h i
  have col : ∀ j ∈ J, ∑ i ∈ J, N.Mat l i j = 1 := by
    intro j hj
    obtain ⟨aj, hjp⟩ := (mem_filter.1 hj).2
    rw [← full j hjp]
    have e : ∀ i, N.Mat l i j = if act 0 i then N.γ i * N.X i j else 0 := by
      intro i
      have cj : ¬ N.C l j := by have := aj.2; rwa [p0] at this
      simp only [Mat, act, p0, cj, not_false_iff, and_true]
    simp only [e]
    refine sum_subset (subset_univ J) fun i _ hi => ?_
    by_contra hz
    have ai : act 0 i := by by_contra hn; exact hz (ite_eq_right hn)
    rw [ite_eq_left ai] at hz
    exact hi (mem_filter.2 ⟨mem_univ i, ai, rise i j ai hjp hz⟩)
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < h j := by
    by_contra hn
    push Not at hn
    exact hne (funext fun i => by have := hn i; simp only [h] at this; linarith [hlq i])
  obtain ⟨i0, hi0⟩ : ∃ i, i ∈ J := by
    by_contra hn
    push Not at hn
    have : ∑ i, (if act 0 i then N.γ i * N.X i j0 else 0) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      by_contra hz
      have ai : act 0 i := by by_contra hn; exact hz (ite_eq_right hn)
      rw [ite_eq_left ai] at hz
      exact hn i (mem_filter.2 ⟨mem_univ i, ai, rise i j0 ai hj0 hz⟩)
    rw [full j0 hj0] at this; exact one_ne_zero this
  have pn : ∀ k i j, 0 ≤ (N.Mat l ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun m _ => mul_nonneg (ih i m) (N.Mat_nonneg l m j)
  have low : ∀ k : ℕ, ∀ j ∈ J, 1 ≤ ∑ i ∈ J, (N.Mat l ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      simp only [pow_zero, Matrix.one_apply]; simp [hj]
    | succ k ih =>
      intro j hj
      calc (1 : ℝ) = ∑ m ∈ J, N.Mat l m j := (col j hj).symm
        _ ≤ ∑ m ∈ J, (∑ i ∈ J, (N.Mat l ^ k) i m) * N.Mat l m j :=
            sum_le_sum fun m hm => le_mul_of_one_le_left (N.Mat_nonneg l m j) (ih m hm)
        _ ≤ ∑ m, (∑ i ∈ J, (N.Mat l ^ k) i m) * N.Mat l m j :=
            sum_le_sum_of_subset_of_nonneg (subset_univ J) fun m _ _ =>
              mul_nonneg (sum_nonneg fun i _ => pn k i m) (N.Mat_nonneg l m j)
        _ = ∑ i ∈ J, (N.Mat l ^ (k + 1)) i j := by
            simp only [pow_succ, Matrix.mul_apply, sum_mul]; rw [sum_comm]
  have lim := tendsto_finsetSum J fun i (_ : i ∈ J) => N.Mat_pow (hloc l l0) i i0
  rw [sum_const_zero] at lim
  have := ge_of_tendsto' lim fun k => low k i0 hi0
  linarith

/-- **The conjecture of Klages-Mundt and Minca holds.** If a layered reinsurance network is
locally contracting on every nonempty `(B, C)`-constant set, then `Φ` has exactly one fixed
point. -/
theorem unique_fixed_point {layer : ι → ℕ} (hL : N.Layered layer) (hloc : N.LocallyContracting) :
    ∃! l : ι → ℝ, N.Φ l = l := by
  obtain ⟨q, hq, -⟩ := N.exists_above hloc (p := fun _ => 0) (fun _ => le_rfl)
    (fun i => N.Φ_nonneg _ i)
  refine ⟨q, hq, fun l (hl : N.Φ l = l) => ?_⟩
  obtain ⟨m, hm, hle⟩ := N.exists_above hloc (p := fun i => max (l i) (q i))
    (fun i => le_max_of_le_left (by rw [← hl]; exact N.Φ_nonneg l i))
    (fun i => max_le
      (by nth_rw 1 [← hl]; exact N.Φ_mono (fun j => le_max_left _ _) i)
      (by nth_rw 1 [← hq]; exact N.Φ_mono (fun j => le_max_right _ _) i))
  rw [N.eq_of_le hL hloc hl hm fun i => (le_max_left _ _).trans (hle i),
    N.eq_of_le hL hloc hq hm fun i => (le_max_right _ _).trans (hle i)]

/-! ### A global contraction metric, without the assumptions on layers -/

open Classical in
/-- `γ B (I - C) X`, given by the set `P` of the active contracts. -/
noncomputable def G (P : Finset ι) : Matrix ι ι ℝ := fun i j => if i ∈ P then N.γ i * N.X i j else 0

open Classical in
/-- The active contracts at `ℓ`: deductible met, cap not reached. -/
noncomputable def active (l : ι → ℝ) : Finset ι := univ.filter fun i => N.B l i ∧ ¬ N.C l i

lemma mem_active {l : ι → ℝ} {i : ι} : i ∈ N.active l ↔ N.B l i ∧ ¬ N.C l i := by
  unfold active; simp

lemma G_nonneg (P : Finset ι) (i j : ι) : 0 ≤ N.G P i j := by
  unfold G; split_ifs
  · exact mul_nonneg (N.γ_nonneg i) (N.X_nonneg i j)
  · exact le_rfl

open Classical in
lemma G_pow (hloc : N.LocallyContracting) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (i j : ι) :
    Tendsto (fun k => (N.G (N.active l) ^ k) i j) atTop (𝓝 0) := by
  set A := N.G (N.active l) with hA
  set M := N.Mat l with hM
  have AA : A * A = M * A := by
    ext i j
    simp only [Matrix.mul_apply]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : N.C l m
    · have : A m j = 0 := by simp [hA, G, mem_active, hm]
      rw [this, mul_zero, mul_zero]
    · congr 1
      simp only [hA, hM, G, Mat, mem_active, hm, not_false_iff, and_true]
  have P : ∀ k : ℕ, A ^ (k + 1) = M ^ k * A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Matrix.mul_assoc, AA, ← Matrix.mul_assoc, ← pow_succ]
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [P, Matrix.mul_apply]
  have := tendsto_finsetSum univ fun m (_ : m ∈ univ) =>
    (N.Mat_pow (hloc l hl) i m).mul_const (A m j)
  simpa using this

/-- For a nonnegative matrix whose powers vanish, `z ≥ Aᵀ z` forces `z ≥ 0`. -/
lemma nonneg_of_super [DecidableEq ι] {A : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ A i j)
    (hA : ∀ i j, Tendsto (fun k => (A ^ k) i j) atTop (𝓝 0)) {z : ι → ℝ}
    (hz : ∀ j, ∑ i, z i * A i j ≤ z j) (j : ι) : 0 ≤ z j := by
  have key : ∀ k : ℕ, ∀ j, ∑ i, z i * (A ^ k) i j ≤ z j := by
    intro k
    induction k with
    | zero => intro j; simp [Matrix.one_apply]
    | succ k ih =>
      intro j
      calc ∑ i, z i * (A ^ (k + 1)) i j = ∑ m, (∑ i, z i * (A ^ k) i m) * A m j := by
            simp only [pow_succ, Matrix.mul_apply, mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ m, z m * A m j := sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (ih m) (h0 m j)
        _ ≤ z j := hz j
  have lim := tendsto_finsetSum univ fun i (_ : i ∈ univ) => (hA i j).const_mul (z i)
  simp only [mul_zero, sum_const_zero] at lim
  exact le_of_tendsto' lim fun k => key k j

/-- The equation `h = 1 + Aᵀ h` can be solved when the powers of `A` vanish. -/
lemma exists_weight [DecidableEq ι] {A : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ A i j)
    (hA : ∀ i j, Tendsto (fun k => (A ^ k) i j) atTop (𝓝 0)) :
    ∃ h : ι → ℝ, ∀ j, h j = 1 + ∑ i, h i * A i j := by
  have hdet : (1 - A).det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at e
    have e' : ∀ j, v j = ∑ i, v i * A i j := fun j => congrFun e j
    apply hv; funext j
    have a := nonneg_of_super h0 hA (z := v) (fun j => (e' j).ge) j
    have b := nonneg_of_super h0 hA (z := fun i => -v i)
      (fun j => by simp only [neg_mul, sum_neg_distrib]; rw [← e' j]) j
    simp only [Pi.zero_apply]; linarith
  refine ⟨(fun _ => 1) ᵥ* (1 - A)⁻¹, fun j => ?_⟩
  have : ((fun _ => 1) ᵥ* (1 - A)⁻¹) ᵥ* (1 - A) = fun _ : ι => (1 : ℝ) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.vecMul_one]
  rw [Matrix.vecMul_sub, Matrix.vecMul_one] at this
  have := congrFun this j
  simp only [Pi.sub_apply] at this
  change _ = 1 + (((fun _ => 1) ᵥ* (1 - A)⁻¹) ᵥ* A) j
  linarith

open Classical in
/-- Weights that work in all regimes at once (policy iteration over the regimes). -/
lemma common_weight (hloc : N.LocallyContracting) :
    ∃ w : ι → ℝ, (∀ i, 1 ≤ w i) ∧ ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → ∀ j,
      1 + ∑ i, w i * N.G (N.active l) i j ≤ w j := by
  have ex : ∀ P : Finset ι, ∃ h : ι → ℝ, (∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ N.active l = P) →
      ∀ j, h j = 1 + ∑ i, h i * N.G P i j := by
    intro P
    by_cases hP : ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ N.active l = P
    · obtain ⟨l, hl, rfl⟩ := hP
      obtain ⟨h, hh⟩ := exists_weight (N.G_nonneg _) (N.G_pow hloc hl)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose h hh using ex
  let Q : Finset (Finset ι) := univ.filter fun P => ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ N.active l = P
  have Qne : Q.Nonempty :=
    ⟨N.active fun _ => 0, mem_filter.2 ⟨mem_univ _, fun _ => 0, fun _ => le_rfl, rfl⟩⟩
  obtain ⟨P, hP, hmax⟩ := Q.exists_max_image (fun P => ∑ j, h P j) Qne
  obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hP).2
  have e := hh _ ⟨l, hl, rfl⟩
  set w := h (N.active l) with hw
  refine ⟨w, fun i => ?_, fun l' hl' j0 => ?_⟩
  · have := nonneg_of_super (N.G_nonneg _) (N.G_pow hloc hl) (z := fun i => w i - 1) (fun j => by
      have p := sum_nonneg fun i (_ : i ∈ univ) => N.G_nonneg (N.active l) i j
      simp only [sub_mul, one_mul, sum_sub_distrib]
      have := e j
      linarith) i
    linarith
  · by_contra hlt
    have hlt := not_le.1 hlt
    -- use the regime of `l'` at the insurer of `j0` and that of `l` everywhere else
    let m : ι → ℝ := fun j => if N.insurer j = N.insurer j0 then l' j else l j
    have hm : ∀ i, 0 ≤ m i := fun i => by simp only [m]; split_ifs <;> [exact hl' i; exact hl i]
    have lo1 : ∀ i, N.insured i = N.insurer j0 → N.load m i = N.load l' i := by
      intro i hi
      have : ∑ j, N.X i j * m j = ∑ j, N.X i j * l' j := sum_congr rfl fun j _ => by
        by_cases hj : N.insurer j = N.insurer j0
        · simp [m, hj]
        · simp [X, hi, hj]
      unfold load; rw [this]
    have lo2 : ∀ i, N.insured i ≠ N.insurer j0 → N.load m i = N.load l i := by
      intro i hi
      have : ∑ j, N.X i j * m j = ∑ j, N.X i j * l j := sum_congr rfl fun j _ => by
        by_cases hj : N.insurer j = N.insurer j0
        · have : ¬ N.insurer j = N.insured i := fun g => hi (g.symm.trans hj)
          simp [X, this]
        · simp [m, hj]
      unfold load; rw [this]
    have co1 : ∀ i j, N.insurer j = N.insurer j0 →
        N.G (N.active m) i j = N.G (N.active l') i j0 := by
      intro i j hj
      have x : N.X i j = N.X i j0 := by unfold X; rw [hj]
      by_cases hi : N.insured i = N.insurer j0
      · simp only [G, mem_active, B, C, lo1 i hi, x]
      · have : ¬ N.insurer j0 = N.insured i := fun g => hi g.symm
        have x0 : N.X i j0 = 0 := by simp [X, this]
        simp [G, x, x0]
    have co2 : ∀ i j, N.insurer j ≠ N.insurer j0 →
        N.G (N.active m) i j = N.G (N.active l) i j := by
      intro i j hj
      by_cases hi : N.insured i = N.insurer j0
      · have : ¬ N.insurer j = N.insured i := fun g => hj (g.trans hi)
        have x0 : N.X i j = 0 := by simp [X, this]
        simp [G, x0]
      · simp only [G, mem_active, B, C, lo2 i hi]
    have same : ∀ j, N.insurer j = N.insurer j0 → w j = w j0 := by
      intro j hj
      rw [e j, e j0]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have x : N.X i j = N.X i j0 := by unfold X; rw [hj]
      simp only [G, x]
    have better : ∀ j, w j ≤ 1 + ∑ i, w i * N.G (N.active m) i j := by
      intro j
      by_cases hj : N.insurer j = N.insurer j0
      · simp only [co1 _ j hj]; rw [same j hj]; exact hlt.le
      · simp only [co2 _ j hj]; exact (e j).le
    have e' := hh _ ⟨m, hm, rfl⟩
    set w' := h (N.active m) with hw'
    have diff : ∀ j, 0 ≤ w' j - w j :=
      nonneg_of_super (N.G_nonneg _) (N.G_pow hloc hm) (z := fun i => w' i - w i) fun j => by
        simp only [sub_mul, sum_sub_distrib]
        have := better j; have := e' j; linarith
    have strict : w j0 < w' j0 := by
      have a : ∑ i, w i * N.G (N.active m) i j0 ≤ ∑ i, w' i * N.G (N.active m) i j0 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [diff i]) (N.G_nonneg _ i j0)
      have b := e' j0
      simp only [co1 _ j0 rfl] at a b
      linarith
    have := hmax _ (mem_filter.2 ⟨mem_univ (N.active m), m, hm, rfl⟩)
    have lt : ∑ j, w j < ∑ j, w' j :=
      sum_lt_sum (fun j _ => by linarith [diff j]) ⟨j0, mem_univ _, strict⟩
    exact absurd this (not_le.2 lt)

open Classical in
/-- **Local contraction in every regime gives one global contraction metric**, a weighted sum of
absolute differences. No assumption on layers or on the size of the rates is needed. -/
theorem global_contraction (hloc : N.LocallyContracting) :
    ∃ (w : ι → ℝ) (r : ℝ), (∀ i, 1 ≤ w i) ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ l q : ι → ℝ, (∀ i, 0 ≤ l i) → (∀ i, 0 ≤ q i) →
        ∑ i, w i * |N.Φ q i - N.Φ l i| ≤ r * ∑ i, w i * |q i - l i| := by
  obtain ⟨w, w1, hw⟩ := N.common_weight hloc
  have w0 : ∀ i, 0 ≤ w i := fun i => zero_le_one.trans (w1 i)
  let W : ℝ := 1 + ∑ i, w i
  have W1 : 1 ≤ W := by have := sum_nonneg fun i (_ : i ∈ univ) => w0 i; simp only [W]; linarith
  have wW : ∀ j, w j ≤ W := fun j => by
    have := single_le_sum (fun i _ => w0 i) (mem_univ j); simp only [W]; linarith
  have Wp : 0 < W := by linarith
  refine ⟨w, 1 - 1 / W, w1, sub_nonneg.2 ((div_le_one Wp).2 W1),
    sub_lt_self _ (by positivity), fun l q hl hq => ?_⟩
  -- order the two points firm by firm
  let le : ι → Prop := fun j => ∑ m with N.insurer m = N.insurer j, l m
    ≤ ∑ m with N.insurer m = N.insurer j, q m
  let lo : ι → ℝ := fun j => if le j then l j else q j
  let hi : ι → ℝ := fun j => if le j then q j else l j
  let D : ι → ℝ := fun i => ∑ j, N.X i j * (hi j - lo j)
  have firm : ∀ i (x : ι → ℝ), ∑ j, N.X i j * x j = ∑ m with N.insurer m = N.insured i, x m := by
    intro i x; rw [sum_filter]
    exact sum_congr rfl fun j _ => by unfold X; split_ifs <;> simp
  have cases : ∀ i, (∀ j, N.insurer j = N.insured i → lo j = l j ∧ hi j = q j) ∧
        ∑ j, N.X i j * l j ≤ ∑ j, N.X i j * q j ∨
      (∀ j, N.insurer j = N.insured i → lo j = q j ∧ hi j = l j) ∧
        ∑ j, N.X i j * q j ≤ ∑ j, N.X i j * l j := by
    intro i
    simp only [firm]
    by_cases h : ∑ m with N.insurer m = N.insured i, l m ≤ ∑ m with N.insurer m = N.insured i, q m
    · refine .inl ⟨fun j hj => ?_, h⟩
      have : le j := by simp only [le, hj]; exact h
      simp [lo, hi, this]
    · refine .inr ⟨fun j hj => ?_, (not_le.1 h).le⟩
      have : ¬ le j := by simp only [le, hj]; exact h
      simp [lo, hi, this]
  have cong : ∀ i (x y : ι → ℝ), (∀ j, N.insurer j = N.insured i → x j = y j) →
      ∑ j, N.X i j * x j = ∑ j, N.X i j * y j := by
    intro i x y h
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : N.insurer j = N.insured i
    · rw [h j hj]
    · simp [X, hj]
  have D0 : ∀ i, 0 ≤ D i := by
    intro i
    simp only [D, mul_sub, sum_sub_distrib]
    rcases cases i with ⟨h, g⟩ | ⟨h, g⟩
    · rw [cong i hi q fun j hj => (h j hj).2, cong i lo l fun j hj => (h j hj).1]; linarith
    · rw [cong i hi l fun j hj => (h j hj).2, cong i lo q fun j hj => (h j hj).1]; linarith
  have Dle : ∀ i, D i ≤ ∑ j, N.X i j * |q j - l j| := fun i =>
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
      simp only [hi, lo]; split_ifs
      · exact le_abs_self _
      · rw [abs_sub_comm]; exact le_abs_self _) (N.X_nonneg i j)
  have absΦ : ∀ i, |N.Φ q i - N.Φ l i| = N.Φ hi i - N.Φ lo i := by
    intro i
    have eq : ∀ x y : ι → ℝ, ∑ j, N.X i j * x j = ∑ j, N.X i j * y j → N.Φ x i = N.Φ y i := by
      intro x y h; unfold Φ load; rw [h]
    have mono : ∀ x y : ι → ℝ, ∑ j, N.X i j * x j ≤ ∑ j, N.X i j * y j → N.Φ x i ≤ N.Φ y i := by
      intro x y h
      exact capAt_mono _ (max_le_max (mul_le_mul_of_nonneg_left
        (by unfold load; linarith) (N.γ_nonneg i)) le_rfl)
    rcases cases i with ⟨h, g⟩ | ⟨h, g⟩
    · rw [eq hi q (cong i _ _ fun j hj => (h j hj).2), eq lo l (cong i _ _ fun j hj => (h j hj).1),
        abs_of_nonneg (sub_nonneg.2 (mono _ _ g))]
    · rw [eq hi l (cong i _ _ fun j hj => (h j hj).2), eq lo q (cong i _ _ fun j hj => (h j hj).1),
        abs_of_nonpos (sub_nonpos.2 (mono _ _ g)), neg_sub]
  let path : ℝ → ι → ℝ := fun t i => lo i + t * (hi i - lo i)
  have lo0 : ∀ i, 0 ≤ lo i := fun i => by simp only [lo]; split_ifs <;> [exact hl i; exact hq i]
  have hi0 : ∀ i, 0 ≤ hi i := fun i => by simp only [hi]; split_ifs <;> [exact hq i; exact hl i]
  have path0 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ i, 0 ≤ path t i := by
    intro t ht i
    have a := mul_nonneg (sub_nonneg.2 ht.2.le) (lo0 i)
    have b := mul_nonneg ht.1 (hi0 i)
    simp only [path]; linarith
  have pl : ∀ t i, N.load (path t) i = N.load lo i + t * D i := by
    intro t i
    simp only [load, path, D, mul_add, sum_add_distrib, mul_sum]
    have : ∑ j, N.X i j * (t * (hi j - lo j)) = ∑ j, t * (N.X i j * (hi j - lo j)) :=
      sum_congr rfl fun j _ => by ring
    rw [this]; ring
  let g : ℝ → ι → ℝ := fun t i => if N.B (path t) i ∧ ¬ N.C (path t) i then N.γ i * D i else 0
  have der : ∀ i t, HasDerivWithinAt (fun s => N.Φ (path s) i) (g t i) (Set.Ici t) t := by
    intro i t
    have := clamp_deriv (N.cap i) (N.γ_nonneg i) (D0 i) (N.load lo i) t
    simp only [← pl] at this
    refine HasDerivWithinAt.congr_deriv (f := fun s => N.Φ (path s) i) this ?_
    by_cases ha : N.B (path t) i ∧ ¬ N.C (path t) i
    · exact (ite_eq_left ha).trans (ite_eq_left ha).symm
    · exact (ite_eq_right ha).trans (ite_eq_right ha).symm
  have pc : ∀ i, Continuous fun s => N.Φ (path s) i := fun i =>
    (N.Φ_cont i).comp (continuous_pi fun j => by simp only [path]; fun_prop)
  set R := ∑ j, w j * |q j - l j| with hR
  have slope : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ i, w i * g t i ≤ (1 - 1 / W) * R := by
    intro t ht
    calc ∑ i, w i * g t i
        ≤ ∑ i, ∑ j, (w i * N.G (N.active (path t)) i j) * |q j - l j| := by
          refine sum_le_sum fun i _ => ?_
          by_cases ha : N.B (path t) i ∧ ¬ N.C (path t) i
          · have a := mul_le_mul_of_nonneg_left (Dle i) (mul_nonneg (w0 i) (N.γ_nonneg i))
            have b : ∑ j, (w i * N.G (N.active (path t)) i j) * |q j - l j|
                = w i * N.γ i * ∑ j, N.X i j * |q j - l j| := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_
              have : N.G (N.active (path t)) i j = N.γ i * N.X i j := by
                unfold G; exact ite_eq_left (N.mem_active.2 ha)
              rw [this]; ring
            have c : g t i = N.γ i * D i := ite_eq_left ha
            rw [b, c]; linarith
          · have c : g t i = 0 := ite_eq_right ha
            rw [c, mul_zero]
            exact sum_nonneg fun j _ =>
              mul_nonneg (mul_nonneg (w0 i) (N.G_nonneg _ i j)) (abs_nonneg _)
      _ = ∑ j, (∑ i, w i * N.G (N.active (path t)) i j) * |q j - l j| := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_mul]
      _ ≤ ∑ j, ((1 - 1 / W) * w j) * |q j - l j| := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have a := hw _ (path0 t ht) j
          have b : w j / W ≤ 1 := (div_le_one Wp).2 (wW j)
          have c : (1 - 1 / W) * w j = w j - w j / W := by ring
          rw [c]; linarith
      _ = (1 - 1 / W) * R := by
          rw [hR, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have lin : ∀ x : ℝ, HasDerivAt (fun s => (∑ i, w i * N.Φ (path 0) i) + s * ((1 - 1 / W) * R))
      ((1 - 1 / W) * R) x := fun x => by
    have := ((hasDerivAt_id x).mul_const ((1 - 1 / W) * R)).const_add (∑ i, w i * N.Φ (path 0) i)
    rw [one_mul] at this
    exact this
  have fin := image_le_of_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := fun s => ∑ i, w i * N.Φ (path s) i) (f' := fun t => ∑ i, w i * g t i)
    (B := fun s => (∑ i, w i * N.Φ (path 0) i) + s * ((1 - 1 / W) * R))
    (B' := fun _ => (1 - 1 / W) * R)
    (continuous_finsetSum _ fun i _ => continuous_const.mul (pc i)).continuousOn
    (fun t _ => HasDerivWithinAt.fun_sum fun i _ => (der i t).const_mul (w i))
    (by simp) (fun x _ => (lin x).continuousAt.continuousWithinAt)
    (fun x _ => (lin x).hasDerivWithinAt) slope (Set.right_mem_Icc.2 zero_le_one)
  have p0 : path 0 = lo := by funext i; simp [path]
  have p1 : path 1 = hi := by funext i; simp [path]
  simp only [p0, p1, one_mul] at fin
  calc ∑ i, w i * |N.Φ q i - N.Φ l i| = ∑ i, w i * N.Φ hi i - ∑ i, w i * N.Φ lo i := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [absΦ]; ring
    _ ≤ (1 - 1 / W) * R := by linarith

/-- **The conjecture of Klages-Mundt and Minca, without the assumptions on layers.** If `Φ` is a
local contraction on every nonempty `(B, C)`-constant set, it has exactly one fixed point, and the
iteration from every start `ℓ ≥ 0` reaches it at a geometric rate. -/
theorem unique_fixed_point_strong (hloc : N.LocallyContracting) :
    (∃! l : ι → ℝ, N.Φ l = l) ∧
    ∃ (w : ι → ℝ) (r : ℝ), (∀ i, 1 ≤ w i) ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ l : ι → ℝ, N.Φ l = l → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∀ k : ℕ,
        ∑ i, w i * |N.Φ^[k] x i - l i| ≤ r ^ k * ∑ i, w i * |x i - l i| := by
  obtain ⟨w, r, w1, r0, r1, hc⟩ := N.global_contraction hloc
  have pos : ∀ l : ι → ℝ, N.Φ l = l → ∀ i, 0 ≤ l i := fun l hl i => by
    rw [← hl]; exact N.Φ_nonneg l i
  obtain ⟨q, hq, -⟩ := N.exists_above hloc (p := fun _ => 0) (fun _ => le_rfl)
    (fun i => N.Φ_nonneg _ i)
  refine ⟨⟨q, hq, fun l (hl : N.Φ l = l) => ?_⟩, w, r, w1, r0, r1, fun l hl x hx k => ?_⟩
  · have h := hc q l (pos q hq) (pos l hl)
    rw [hl, hq] at h
    have t0 : ∀ i, 0 ≤ w i * |l i - q i| := fun i =>
      mul_nonneg (zero_le_one.trans (w1 i)) (abs_nonneg _)
    have s0 := sum_nonneg fun i (_ : i ∈ univ) => t0 i
    have z : ∑ i, w i * |l i - q i| = 0 := by nlinarith
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => t0 i).1 z i (mem_univ i)
    have := (mul_eq_zero.1 this).resolve_left (by linarith [w1 i])
    linarith [abs_eq_zero.1 this]
  · have xk : ∀ k : ℕ, ∀ i, 0 ≤ N.Φ^[k] x i := by
      intro k
      cases k with
      | zero => exact hx
      | succ k => intro i; rw [Function.iterate_succ_apply']; exact N.Φ_nonneg _ i
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hc l (N.Φ^[k] x) (pos l hl) (xk k)
      rw [hl] at h
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih r0)

end Network
end Reinsurance

#print axioms Reinsurance.Network.unique_fixed_point
#print axioms Reinsurance.Network.global_contraction
#print axioms Reinsurance.Network.unique_fixed_point_strong
