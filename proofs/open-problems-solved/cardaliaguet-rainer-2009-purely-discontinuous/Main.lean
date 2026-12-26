import Mathlib

/-! # Cardaliaguet–Rainer (2009), Question (a)

Counterexample to: "Does there always exist an optimal martingale measure which
is purely discontinuous?" (arXiv:0810.0220v1, Remark 4.3 and closing list, p. 39).

Game with `I = 5` states and payoffs depending continuously on time, where every
optimal martingale measure has a continuous non-constant martingale coordinate on
`[0, 1)` and therefore is not purely discontinuous.

Note on time dependence: the paper's introduction item (ii) (p. 1) has
`ℓ_i : [0, T] × U × V → ℝ`, and (0.1), (1.6), Example 4.4 use `t` in the payoff /
Hamiltonian, while (1.5) omits `[0, T] ×` in print. We use continuous
time-dependent payoffs `ℓ_i(t, u, v)`.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace CardaliaguetRainerA

/-! ## Euclidean spaces and simplex -/

abbrev Vec4 := Fin 4 → ℝ
abbrev Vec5 := Fin 5 → ℝ

def sqNorm5 (p : Vec5) : ℝ := ∑ i : Fin 5, (p i) ^ 2

def dot5 (p q : Vec5) : ℝ := ∑ i : Fin 5, p i * q i

def distSq5 (p q : Vec5) : ℝ := ∑ i : Fin 5, (p i - q i) ^ 2

def InSimplex (p : Vec5) : Prop :=
  (∀ i : Fin 5, 0 ≤ p i) ∧ ∑ i : Fin 5, p i = 1

def InSimplexInterior (p : Vec5) : Prop :=
  (∀ i : Fin 5, 0 < p i) ∧ ∑ i : Fin 5, p i = 1

def IsVertex (p : Vec5) : Prop :=
  ∃ i : Fin 5, ∀ j : Fin 5, p j = if j = i then 1 else 0

lemma sqNorm5_nonneg (p : Vec5) : 0 ≤ sqNorm5 p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma distSq5_nonneg (p q : Vec5) : 0 ≤ distSq5 p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma distSq5_eq_zero_iff (p q : Vec5) : distSq5 p q = 0 ↔ p = q := by
  unfold distSq5
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext i
    have hi := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    linarith
  · rintro rfl i _
    simp

lemma sqNorm5_le_one_of_inSimplex {p : Vec5} (hp : InSimplex p) : sqNorm5 p ≤ 1 := by
  unfold sqNorm5
  have hle : ∀ i : Fin 5, (p i) ^ 2 ≤ p i := by
    intro i
    have hi0 : 0 ≤ p i := hp.1 i
    have hi1 : p i ≤ 1 := by
      calc p i ≤ ∑ j : Fin 5, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
        _ = 1 := hp.2
    nlinarith
  calc ∑ i : Fin 5, (p i) ^ 2 ≤ ∑ i : Fin 5, p i := Finset.sum_le_sum fun i _ => hle i
    _ = 1 := hp.2

/-! ## The Hermite curve `g` and the target family `F_t` -/

def g (y r : ℝ) : Vec4 :=
  ![y, y ^ 2 - r, y ^ 3 - 3 * r * y, y ^ 4 - 6 * r * y ^ 2 + 3 * r ^ 2]

def FSet (t : ℝ) : Set Vec4 :=
  {x | ∃ y : ℝ, |y| ≤ 1 ∧ x = g y t} ∪
  {x | ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ x = g 1 r} ∪
  {x | ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ x = g (-1) r}

def FSpaceTime : Set (ℝ × Vec4) :=
  {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ FSet q.1}

lemma g_continuous : Continuous (fun q : ℝ × ℝ => g q.1 q.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> dsimp [g] <;> fun_prop

lemma FSet_mem_iff_exists_yr {t : ℝ} (ht0 : 0 ≤ t) {x : Vec4} :
    x ∈ FSet t ↔
      ∃ y r : ℝ, |y| ≤ 1 ∧ 0 ≤ r ∧ r ≤ t ∧ (r = t ∨ |y| = 1) ∧ x = g y r := by
  constructor
  · rintro ((⟨y, hy, rfl⟩ | ⟨r, hr0, hrt, rfl⟩) | ⟨r, hr0, hrt, rfl⟩)
    · exact ⟨y, t, hy, ht0, le_rfl, Or.inl rfl, rfl⟩
    · exact ⟨1, r, by norm_num, hr0, hrt, Or.inr (by norm_num), rfl⟩
    · exact ⟨-1, r, by norm_num, hr0, hrt, Or.inr (by norm_num), rfl⟩
  · rintro ⟨y, r, hy, hr0, hrt, hcase, rfl⟩
    rcases hcase with rfl | habs
    · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
    · rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
      · exact Or.inl (Or.inr ⟨r, hr0, hrt, rfl⟩)
      · exact Or.inr ⟨r, hr0, hrt, rfl⟩

/-! ## Concrete injective affine embedding `A : Vec4 → Vec5` -/

def A (x : Vec4) : Vec5 :=
  fun i => if h : i.val < 4 then (1 / 5 : ℝ) + (1 / 100 : ℝ) * x ⟨i.val, h⟩
           else (1 / 5 : ℝ) - (1 / 100 : ℝ) * (∑ j : Fin 4, x j)

def invA_coord (p : Vec5) (j : Fin 4) : ℝ :=
  100 * (p ⟨j.val, by omega⟩ - 1 / 5)

def yOfP (p : Vec5) : ℝ := invA_coord p 0

def rOfP (p : Vec5) : ℝ := (invA_coord p 0) ^ 2 - invA_coord p 1

def p0 : Vec5 := A (g 0 0)

lemma A_sum_one (x : Vec4) : ∑ i : Fin 5, A x i = 1 := by
  simp [Fin.sum_univ_five, Fin.sum_univ_four, A]
  ring

lemma invA_A (x : Vec4) (j : Fin 4) : invA_coord (A x) j = x j := by
  fin_cases j <;> simp [invA_coord, A]

lemma A_injective : Function.Injective A := by
  intro x y hxy
  funext j
  rw [← invA_A x j, ← invA_A y j, hxy]

lemma A_continuous : Continuous A := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> dsimp [A] <;> fun_prop

lemma yOfP_A_g (y r : ℝ) : yOfP (A (g y r)) = y := by
  simp [yOfP, invA_A, g]

lemma rOfP_A_g (y r : ℝ) : rOfP (A (g y r)) = r := by
  simp [rOfP, invA_A, g]

lemma g_abs_bounds {y r : ℝ} (hy : |y| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |g y r 0| ≤ 1 ∧ |g y r 1| ≤ 2 ∧ |g y r 2| ≤ 4 ∧ |g y r 3| ≤ 10 := by
  have hy_sq : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
  have hy_sq_nn : 0 ≤ y ^ 2 := sq_nonneg y
  have hy_bounds := abs_le.mp hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [g] using hy
  · simp only [g, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_le]; constructor <;> nlinarith
  · change |y ^ 3 - 3 * r * y| ≤ 4
    have h1 : |y ^ 3| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg y) hy
    have h2 : |3 * r * y| ≤ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hr0]
      nlinarith
    calc |y ^ 3 - 3 * r * y| ≤ |y ^ 3| + |3 * r * y| := abs_sub _ _
      _ ≤ 1 + 3 := add_le_add h1 h2
      _ = 4 := by norm_num
  · change |y ^ 4 - 6 * r * y ^ 2 + 3 * r ^ 2| ≤ 10
    have hy4 : y ^ 4 ≤ 1 := by nlinarith [sq_nonneg (y ^ 2)]
    rw [abs_le]; constructor <;> nlinarith

lemma A_g_in_simplex_interior {y r : ℝ} (hy : |y| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    InSimplexInterior (A (g y r)) := by
  obtain ⟨h0, h1, h2, h3⟩ := g_abs_bounds hy hr0 hr1
  have b0 := abs_le.mp h0
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  have b3 := abs_le.mp h3
  refine ⟨?_, A_sum_one _⟩
  intro i
  fin_cases i <;> simp [A, Fin.sum_univ_four] <;> linarith

lemma A_g_in_simplex {y r : ℝ} (hy : |y| ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    InSimplex (A (g y r)) := by
  obtain ⟨hpos, hsum⟩ := A_g_in_simplex_interior hy hr0 hr1
  exact ⟨fun i => le_of_lt (hpos i), hsum⟩

lemma p0_in_simplex_interior : InSimplexInterior p0 :=
  A_g_in_simplex_interior (by norm_num) (by norm_num) (by norm_num)

/-! ## Compact control sets `U`, `V`, map `f`, payoffs `ℓ_i`, Hamiltonian `H` -/

/-- Disjoint union `[-1, 1] ⊔ ({-1, 1} × [0, 1])` embedded as a compact subset of `ℝ × ℝ`. -/
def U : Set (ℝ × ℝ) :=
  (Set.Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}) ∪
  (({(-1 : ℝ), (1 : ℝ)} : Set ℝ) ×ˢ Set.Icc (1 : ℝ) 2)

/-- Closed unit ball in `ℝ⁵` (for the Euclidean norm), containing the simplex `Δ(5)`. -/
def V : Set Vec5 := {v | sqNorm5 v ≤ 1}

def f (t : ℝ) (u : ℝ × ℝ) : Vec5 :=
  if u.2 = 0 then A (g u.1 t) else A (g u.1 (min (u.2 - 1) t))

def payoff (i : Fin 5) (t : ℝ) (u : ℝ × ℝ) (v : Vec5) : ℝ :=
  2 * v i - sqNorm5 v - 2 * f t u i + sqNorm5 (f t u)

def H (t : ℝ) (p : Vec5) : ℝ :=
  sInf ((fun u => distSq5 p (f t u)) '' U)

lemma U_nonempty : U.Nonempty :=
  ⟨(0, 0), Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩⟩

lemma U_isCompact : IsCompact U := by
  refine IsCompact.union ?_ ?_
  · exact isCompact_Icc.prod isCompact_singleton
  · exact (Set.toFinite ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)).isCompact.prod isCompact_Icc

lemma f_continuousOn : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Set.univ ×ˢ U) := by
  intro ⟨t, y, s⟩ ⟨_, hu⟩
  rcases hu with ⟨hy, hs⟩ | ⟨hy, hs⟩
  · simp only [Set.mem_singleton_iff] at hs
    subst hs
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => A (g q.2.1 q.1)) :=
      A_continuous.comp (g_continuous.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst))
    refine hcont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f])
    have hopen : IsOpen {q : ℝ × (ℝ × ℝ) | q.2.2 < 1 / 2} :=
      isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
    have hmem : {q : ℝ × (ℝ × ℝ) | q.2.2 < 1 / 2} ∈ 𝓝 (t, (y, (0 : ℝ))) :=
      hopen.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with q hq hqU
    rcases hqU.2 with ⟨_, hqs⟩ | ⟨_, hqs⟩
    · simp only [Set.mem_singleton_iff] at hqs
      simp [f, hqs]
    · linarith [hqs.1, show q.2.2 < 1 / 2 from hq]
  · have hs0 : s ≠ 0 := by linarith [hs.1]
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => A (g q.2.1 (min (q.2.2 - 1) q.1))) :=
      A_continuous.comp (g_continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (((continuous_snd.comp continuous_snd).sub continuous_const).min continuous_fst)))
    refine hcont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f, hs0])
    have hopen : IsOpen {q : ℝ × (ℝ × ℝ) | 1 / 2 < q.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
    have hmem : {q : ℝ × (ℝ × ℝ) | 1 / 2 < q.2.2} ∈ 𝓝 (t, (y, s)) :=
      hopen.mem_nhds (show (1 / 2 : ℝ) < s by linarith [hs.1])
    filter_upwards [nhdsWithin_le_nhds hmem] with q hq
    have hq0 : q.2.2 ≠ 0 := by linarith [show 1 / 2 < q.2.2 from hq]
    simp [f, hq0]

lemma f_continuousOn_U (t : ℝ) : ContinuousOn (f t) U := by
  have hcomp : ContinuousOn (fun u : ℝ × ℝ => (t, u)) U :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact f_continuousOn.comp hcomp (fun u hu => ⟨trivial, hu⟩)

lemma distSq5_continuous (p : Vec5) : Continuous (fun q : Vec5 => distSq5 p q) := by
  unfold distSq5
  fun_prop

lemma H_nonneg (t : ℝ) (p : Vec5) : 0 ≤ H t p := by
  unfold H
  apply Real.sInf_nonneg
  rintro _ ⟨u, _, rfl⟩
  exact distSq5_nonneg p (f t u)

lemma H_le_distSq5 (t : ℝ) (p : Vec5) {u : ℝ × ℝ} (hu : u ∈ U) :
    H t p ≤ distSq5 p (f t u) := by
  unfold H
  refine csInf_le ?_ ⟨u, hu, rfl⟩
  exact ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ distSq5_nonneg p (f t v)⟩

lemma H_exists_minimizer (t : ℝ) (p : Vec5) :
    ∃ u ∈ U, H t p = distSq5 p (f t u) := by
  have hcont : ContinuousOn (fun u => distSq5 p (f t u)) U :=
    (distSq5_continuous p).comp_continuousOn (f_continuousOn_U t)
  obtain ⟨u, hu, hmin⟩ := U_isCompact.exists_isMinOn U_nonempty hcont
  refine ⟨u, hu, ?_⟩
  apply le_antisymm
  · exact H_le_distSq5 t p hu
  · unfold H
    exact le_csInf (U_nonempty.image _) fun _ ⟨v, hv, hfv⟩ => hfv ▸ hmin hv

lemma f_image_U {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : f t '' U = A '' FSet t := by
  ext p
  constructor
  · rintro ⟨⟨y, s⟩, hu, rfl⟩
    rcases hu with ⟨hy, hs⟩ | ⟨hy, hs⟩
    · simp only [Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨g y t, Or.inl (Or.inl ⟨y, abs_le.mpr hy, rfl⟩), ?_⟩
      simp [f]
    · have hs0 : s ≠ 0 := by linarith [hs.1]
      have hmin0 : 0 ≤ min (s - 1) t := le_min (by linarith [hs.1]) ht0
      have hmint : min (s - 1) t ≤ t := min_le_right _ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · refine ⟨g (-1) (min (s - 1) t), Or.inr ⟨min (s - 1) t, hmin0, hmint, rfl⟩, ?_⟩
        simp [f, hs0]
      · refine ⟨g 1 (min (s - 1) t), Or.inl (Or.inr ⟨min (s - 1) t, hmin0, hmint, rfl⟩), ?_⟩
        simp [f, hs0]
  · rintro ⟨x, hx, rfl⟩
    rcases hx with (⟨y, hy, rfl⟩ | ⟨r, hr0, hrt, rfl⟩) | ⟨r, hr0, hrt, rfl⟩
    · refine ⟨(y, 0), Or.inl ⟨abs_le.mp hy, rfl⟩, ?_⟩
      simp [f]
    · refine ⟨(1, r + 1), Or.inr ⟨Or.inr rfl, ⟨by linarith, by linarith⟩⟩, ?_⟩
      have hne : r + 1 ≠ 0 := by linarith
      simp [f, hne, min_eq_left hrt]
    · refine ⟨(-1, r + 1), Or.inr ⟨Or.inl rfl, ⟨by linarith, by linarith⟩⟩, ?_⟩
      have hne : r + 1 ≠ 0 := by linarith
      simp [f, hne, min_eq_left hrt]

lemma H_eq_zero_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : Vec5) :
    H t p = 0 ↔ p ∈ A '' FSet t := by
  rw [← f_image_U ht0 ht1]
  constructor
  · intro h0
    obtain ⟨u, hu, heq⟩ := H_exists_minimizer t p
    have hd : distSq5 p (f t u) = 0 := heq.symm.trans h0
    exact ⟨u, hu, ((distSq5_eq_zero_iff p (f t u)).mp hd).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact le_antisymm (by simpa [distSq5] using H_le_distSq5 t (f t u) hu) (H_nonneg t (f t u))

/-! ## The class of admissible martingale laws and optimality -/

structure PaperMartingaleLawA (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  filtration : ℝ → MeasurableSpace Ω
  filtration_mono : ∀ s t, s ≤ t → filtration s ≤ filtration t
  filtration_le : ∀ t, filtration t ≤ ‹MeasurableSpace Ω›
  belief : Ω → ℝ → Vec5
  adapted : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 5, Measurable[filtration t] (fun ω => belief ω t i)
  cadlag : ∀ ω, ∀ i : Fin 5, IsCadlag (fun t : ℝ => belief ω t i)
  in_simplex : ∀ ω t, t ∈ Set.Icc (0 : ℝ) 1 → InSimplex (belief ω t)
  prior_before_zero : ∀ ω t, t < 0 → belief ω t = p0
  terminal_vertex : ∀ ω, IsVertex (belief ω 1)
  belief_integrable : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 5, Integrable (fun ω => belief ω t i) μ
  martingale : ∀ s t, s ≤ t → t ≤ 1 → ∀ i : Fin 5, ∀ S,
    MeasurableSet[filtration s] S →
      (∫ ω in S, belief ω t i ∂μ) = ∫ ω in S, belief ω s i ∂μ
  path_integrable : ∀ ω, IntervalIntegrable (fun t => H t (belief ω t)) volume 0 1
  expected_path_cost_integrable : Integrable
    (fun ω => ∫ t in (0 : ℝ)..1, H t (belief ω t)) μ

def lawCost {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω) : ℝ :=
  ∫ ω, (∫ t in (0 : ℝ)..1, H t (P.belief ω t)) ∂P.μ

def IsOptimal {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω) : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : PaperMartingaleLawA Ω'), lawCost P ≤ lawCost Q

/-- Purely discontinuous on `[0, 1)`: every coordinate `p_i` is strongly orthogonal
to every bounded martingale `N` on `[0, 1)` (for the same filtration) with a.s. continuous
paths and `N_0 = 0` a.s., i.e., `p_i * N` is a martingale on `[0, 1)`.
Equivalently, the continuous martingale part of each `p_i` vanishes on `[0, 1)`. -/
def IsPurelyDiscontinuous {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω) : Prop :=
  ∀ (N : Ω → ℝ → ℝ),
    (∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) 1, |N ω t| ≤ C) →
    (∀ t ∈ Set.Ico (0 : ℝ) 1, Measurable[P.filtration t] (fun ω => N ω t)) →
    (∀ᵐ ω ∂P.μ, ContinuousOn (N ω) (Set.Ico (0 : ℝ) 1)) →
    (∀ᵐ ω ∂P.μ, N ω 0 = 0) →
    (∀ s t, 0 ≤ s → s ≤ t → t < 1 → ∀ S,
      MeasurableSet[P.filtration s] S →
        (∫ ω in S, N ω t ∂P.μ) = ∫ ω in S, N ω s ∂P.μ) →
    ∀ i : Fin 5, ∀ s t, 0 ≤ s → s ≤ t → t < 1 → ∀ S,
      MeasurableSet[P.filtration s] S →
        (∫ ω in S, P.belief ω t i * N ω t ∂P.μ) =
          ∫ ω in S, P.belief ω s i * N ω s ∂P.μ

/-! ## Part (1): Polynomial identities for the Hermite curve -/

def coordInc (ys yt rs rt : ℝ) (i : Fin 4) : ℝ :=
  g yt rt i - g ys rs i

theorem poly_identity_two (ys yt rs rt : ℝ) :
    (yt - ys) ^ 2 - (rt - rs) =
      coordInc ys yt rs rt 1 - 2 * ys * coordInc ys yt rs rt 0 := by
  simp [coordInc, g]
  ring

theorem poly_identity_four (ys yt rs rt : ℝ) :
    (yt - ys) ^ 4 - 6 * (rt - rs) * (yt - ys) ^ 2 + 3 * (rt - rs) ^ 2 =
      coordInc ys yt rs rt 3 - 4 * ys * coordInc ys yt rs rt 2 +
        (6 * ys ^ 2 + 6 * rs) * coordInc ys yt rs rt 1 -
        (4 * ys ^ 3 + 12 * ys * rs) * coordInc ys yt rs rt 0 := by
  simp [coordInc, g]
  ring

/-! ## Part (2): Fourth-moment bound `E[(y_t - y_s)^4] ≤ 6 (t - s)^2` -/

lemma setIntegral_mul_eq_zero_of_martingale {Ω : Type} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {c Δ : Ω → ℝ} {C : ℝ}
    (hc_meas : Measurable[m] c)
    (hc_bdd : ∀ ω, |c ω| ≤ C)
    (hΔ_int : Integrable Δ μ)
    (hΔ_mart : ∀ T, MeasurableSet[m] T → ∫ ω in T, Δ ω ∂μ = 0)
    {S : Set Ω} (hS : MeasurableSet[m] S) :
    ∫ ω in S, c ω * Δ ω ∂μ = 0 := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have : SigmaFinite (μ.trim hm) := inferInstance
  let f : Ω → ℝ := S.indicator c
  have hf_meas : StronglyMeasurable[m] f :=
    (hc_meas.stronglyMeasurable).indicator hS
  have hf_bdd : ∀ ω, ‖f ω‖ ≤ max C 0 := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [f, Set.indicator_of_mem hω, Real.norm_eq_abs]
      exact (hc_bdd ω).trans (le_max_left _ _)
    · simp [f, Set.indicator_of_notMem hω]
  have hfΔ_int : Integrable (fun ω => f ω * Δ ω) μ :=
    hΔ_int.bdd_mul (hf_meas.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω => hf_bdd ω)
  have hcond_zero : μ[Δ | m] =ᵐ[μ] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hΔ_int
      (fun _ _ _ => integrable_zero _ _ _) (fun T hT _ => ?_)
      stronglyMeasurable_zero.aestronglyMeasurable
    simp [hΔ_mart T hT]
  calc ∫ ω in S, c ω * Δ ω ∂μ
      = ∫ ω, f ω * Δ ω ∂μ := by
          rw [← integral_indicator (hm S hS)]
          congr 1; funext ω; by_cases hω : ω ∈ S <;> simp [f, hω]
    _ = ∫ ω, μ[fun ω => f ω * Δ ω | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, f ω * μ[Δ | m] ω ∂μ := by
          refine integral_congr_ae ?_
          exact condExp_mul_of_stronglyMeasurable_left hf_meas hfΔ_int hΔ_int
    _ = ∫ ω, f ω * (0 : ℝ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hcond_zero] with ω hω
          simp [hω]
    _ = 0 := by simp

lemma coord_martingale_of_law {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (j : Fin 4) {S : Set Ω} (hS : MeasurableSet[P.filtration s] S) :
    ∫ ω in S, (invA_coord (P.belief ω t) j - invA_coord (P.belief ω s) j) ∂P.μ = 0 := by
  have : IsProbabilityMeasure P.μ := P.probability
  let k : Fin 5 := ⟨j.val, by omega⟩
  have hIt : Integrable (fun ω => P.belief ω t k) P.μ := P.belief_integrable t ⟨hs0.trans hst, ht1⟩ k
  have hIs : Integrable (fun ω => P.belief ω s k) P.μ := P.belief_integrable s ⟨hs0, hst.trans ht1⟩ k
  have hmart := P.martingale s t hst ht1 k S hS
  have heq : (fun ω => invA_coord (P.belief ω t) j - invA_coord (P.belief ω s) j) =
      (fun ω => (100 : ℝ) * (P.belief ω t k - P.belief ω s k)) := by
    funext ω; simp [invA_coord, k]; ring
  rw [heq, integral_const_mul, integral_sub hIt.integrableOn hIs.integrableOn, hmart, sub_self,
    mul_zero]

lemma invA_coord_bdd_of_law {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (j : Fin 4) (ω : Ω) :
    |invA_coord (P.belief ω u) j| ≤ 100 := by
  have hsimp := P.in_simplex ω u hu
  let k : Fin 5 := ⟨j.val, by omega⟩
  have hk0 : 0 ≤ P.belief ω u k := hsimp.1 k
  have hk1 : P.belief ω u k ≤ 1 := by
    calc P.belief ω u k ≤ ∑ i : Fin 5, P.belief ω u i :=
          Finset.single_le_sum (fun i _ => hsimp.1 i) (Finset.mem_univ k)
      _ = 1 := hsimp.2
  simp only [invA_coord]
  rw [abs_le]
  constructor <;> linarith

lemma invA_coord_adapted_of_law {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (j : Fin 4) :
    Measurable[P.filtration u] (fun ω => invA_coord (P.belief ω u) j) := by
  unfold invA_coord
  exact ((P.adapted u hu ⟨j.val, by omega⟩).sub measurable_const).const_mul 100

lemma invA_coord_integrable_of_law {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (j : Fin 4) :
    Integrable (fun ω => invA_coord (P.belief ω u) j) P.μ := by
  have : IsProbabilityMeasure P.μ := P.probability
  refine Integrable.of_bound ?_ 100 (ae_of_all _ fun ω => ?_)
  · exact ((invA_coord_adapted_of_law P hu j).mono (P.filtration_le u) le_rfl).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using invA_coord_bdd_of_law P hu j ω

/-- Fourth-moment bound for the `y`-coordinate of a martingale on the curve `F_t`. -/
theorem fourth_moment_bound {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t < 1)
    (hs_mem : ∀ᵐ ω ∂P.μ, P.belief ω s ∈ A '' FSet s)
    (ht_mem : ∀ᵐ ω ∂P.μ, P.belief ω t ∈ A '' FSet t) :
    ∫ ω, (yOfP (P.belief ω t) - yOfP (P.belief ω s)) ^ 4 ∂P.μ ≤ 6 * (t - s) ^ 2 := by
  have : IsProbabilityMeasure P.μ := P.probability
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, le_of_lt (hst.trans ht1)⟩
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans (le_of_lt hst), le_of_lt ht1⟩
  let y : ℝ → Ω → ℝ := fun u ω => yOfP (P.belief ω u)
  let r : ℝ → Ω → ℝ := fun u ω => rOfP (P.belief ω u)
  let x : Fin 4 → ℝ → Ω → ℝ := fun j u ω => invA_coord (P.belief ω u) j
  let D : Ω → ℝ := fun ω => y t ω - y s ω
  let d : Ω → ℝ := fun ω => r t ω - r s ω
  let Δ : Fin 4 → Ω → ℝ := fun j ω => x j t ω - x j s ω
  let h : ℝ := t - s
  have hh_pos : 0 < h := sub_pos.mpr hst
  -- Recover g(y, r) from membership in A '' FSet
  have hrec : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ω, P.belief ω u ∈ A '' FSet u →
      |y u ω| ≤ 1 ∧ 0 ≤ r u ω ∧ r u ω ≤ u ∧ (r u ω = u ∨ |y u ω| = 1) ∧
      ∀ j : Fin 4, x j u ω = g (y u ω) (r u ω) j := by
    rintro u hu ω ⟨z, hz, hAz⟩
    obtain ⟨yy, rr, hyy, hrr0, hrru, hcase, rfl⟩ := (FSet_mem_iff_exists_yr hu.1).mp hz
    have hy_eq : y u ω = yy := by simp [y, ← hAz, yOfP_A_g]
    have hr_eq : r u ω = rr := by simp [r, ← hAz, rOfP_A_g]
    refine ⟨hy_eq ▸ hyy, hr_eq ▸ hrr0, hr_eq ▸ hrru, by rwa [hy_eq, hr_eq], ?_⟩
    intro j
    simp [x, ← hAz, invA_A, hy_eq, hr_eq]
  have hs_prop : ∀ᵐ ω ∂P.μ, |y s ω| ≤ 1 ∧ 0 ≤ r s ω ∧ r s ω ≤ s ∧
      (r s ω = s ∨ |y s ω| = 1) ∧ ∀ j : Fin 4, x j s ω = g (y s ω) (r s ω) j := by
    filter_upwards [hs_mem] with ω hω
    exact hrec s hsI ω hω
  have ht_prop : ∀ᵐ ω ∂P.μ, |y t ω| ≤ 1 ∧ 0 ≤ r t ω ∧ r t ω ≤ t ∧
      (r t ω = t ∨ |y t ω| = 1) ∧ ∀ j : Fin 4, x j t ω = g (y t ω) (r t ω) j := by
    filter_upwards [ht_mem] with ω hω
    exact hrec t htI ω hω
  -- Measurability and boundedness of y s, r s, and integrability of Δ j
  have hy_meas : Measurable[P.filtration s] (y s) := invA_coord_adapted_of_law P hsI 0
  have hr_meas : Measurable[P.filtration s] (r s) :=
    (hy_meas.pow_const 2).sub (invA_coord_adapted_of_law P hsI 1)
  have hy_bdd : ∀ ω, |y s ω| ≤ 100 := invA_coord_bdd_of_law P hsI 0
  have hr_bdd : ∀ ω, |r s ω| ≤ 10100 := by
    intro ω
    have h0 := invA_coord_bdd_of_law P hsI 0 ω
    have h1 := invA_coord_bdd_of_law P hsI 1 ω
    have hsq : (invA_coord (P.belief ω s) 0) ^ 2 ≤ 10000 := by
      have := abs_le.mp h0
      nlinarith
    have hsq_nn : 0 ≤ (invA_coord (P.belief ω s) 0) ^ 2 := sq_nonneg _
    have hb1 := abs_le.mp h1
    change |(invA_coord (P.belief ω s) 0) ^ 2 - invA_coord (P.belief ω s) 1| ≤ 10100
    rw [abs_le]; constructor <;> linarith
  have hΔ_int : ∀ j : Fin 4, Integrable (Δ j) P.μ := fun j =>
    (invA_coord_integrable_of_law P htI j).sub (invA_coord_integrable_of_law P hsI j)
  have hΔ_mart : ∀ j : Fin 4, ∀ T, MeasurableSet[P.filtration s] T → ∫ ω in T, Δ j ω ∂P.μ = 0 :=
    fun j T hT => coord_martingale_of_law P hs0 (le_of_lt hst) (le_of_lt ht1) j hT
  have hD_bdd : ∀ ω, |D ω| ≤ 200 := fun ω =>
    (abs_sub _ _).trans (by
      have h1 : |y t ω| ≤ 100 := invA_coord_bdd_of_law P htI 0 ω
      have h2 : |y s ω| ≤ 100 := hy_bdd ω
      linarith)
  have hD_meas : Measurable D :=
    ((invA_coord_adapted_of_law P htI 0).mono (P.filtration_le t) le_rfl).sub
      (hy_meas.mono (P.filtration_le s) le_rfl)
  have hD2_int : Integrable (fun ω => (D ω) ^ 2) P.μ :=
    Integrable.of_bound (hD_meas.pow_const 2).aestronglyMeasurable (200 ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := abs_le.mp (hD_bdd ω); nlinarith)
  have hD4_int : Integrable (fun ω => (D ω) ^ 4) P.μ :=
    Integrable.of_bound (hD_meas.pow_const 4).aestronglyMeasurable (200 ^ 4)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : |D ω| ^ 4 ≤ 200 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 4
        rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (D ω) ^ 4)] at h1)
  have hr_t_bdd : ∀ ω, |r t ω| ≤ 10100 := by
    intro ω
    have h0 := invA_coord_bdd_of_law P htI 0 ω
    have h1 := invA_coord_bdd_of_law P htI 1 ω
    have hsq : (invA_coord (P.belief ω t) 0) ^ 2 ≤ 10000 := by
      have := abs_le.mp h0; nlinarith
    have hsq_nn : 0 ≤ (invA_coord (P.belief ω t) 0) ^ 2 := sq_nonneg _
    have hb1 := abs_le.mp h1
    change |(invA_coord (P.belief ω t) 0) ^ 2 - invA_coord (P.belief ω t) 1| ≤ 10100
    rw [abs_le]; constructor <;> linarith
  have hd_bdd : ∀ ω, |d ω| ≤ 20200 := fun ω =>
    (abs_sub _ _).trans (by linarith [hr_t_bdd ω, hr_bdd ω])
  have hr_t_meas : Measurable (r t) :=
    (((invA_coord_adapted_of_law P htI 0).pow_const 2).sub
      (invA_coord_adapted_of_law P htI 1)).mono (P.filtration_le t) le_rfl
  have hd_meas : Measurable d := hr_t_meas.sub (hr_meas.mono (P.filtration_le s) le_rfl)
  have hd_int : Integrable d P.μ :=
    Integrable.of_bound hd_meas.aestronglyMeasurable 20200
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hd_bdd ω)
  -- Helper: integrable bounded m-measurable * Δ j
  have hmul_int : ∀ (c : Ω → ℝ) (C : ℝ), Measurable[P.filtration s] c → (∀ ω, |c ω| ≤ C) →
      ∀ j : Fin 4, Integrable (fun ω => c ω * Δ j ω) P.μ := by
    intro c C hc hcb j
    exact (hΔ_int j).bdd_mul (hc.mono (P.filtration_le s) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hcb ω)
  -- Live set and frozen set
  let S_live : Set Ω := {ω | r s ω = s}
  let S_pos : Set Ω := {ω | y s ω = 1} \ S_live
  let S_neg : Set Ω := {ω | y s ω = -1} \ S_live
  have hS_live : MeasurableSet[P.filtration s] S_live := hr_meas (measurableSet_singleton s)
  have hS_pos : MeasurableSet[P.filtration s] S_pos :=
    (hy_meas (measurableSet_singleton 1)).diff hS_live
  have hS_neg : MeasurableSet[P.filtration s] S_neg :=
    (hy_meas (measurableSet_singleton (-1))).diff hS_live
  -- Bound on S_live
  have hlive_D2 : ∫ ω in S_live, (D ω) ^ 2 ∂P.μ = ∫ ω in S_live, d ω ∂P.μ := by
    have hdiff : ∫ ω in S_live, ((D ω) ^ 2 - d ω) ∂P.μ = 0 := by
      have hae : (fun ω => (D ω) ^ 2 - d ω) =ᵐ[P.μ.restrict S_live]
          (fun ω => Δ 1 ω - 2 * y s ω * Δ 0 ω) := by
        filter_upwards [ae_restrict_of_ae hs_prop, ae_restrict_of_ae ht_prop] with ω hωs hωt
        have h1 : Δ 1 ω = coordInc (y s ω) (y t ω) (r s ω) (r t ω) 1 := by
          simp [Δ, hωt.2.2.2.2 1, hωs.2.2.2.2 1, coordInc]
        have h0 : Δ 0 ω = coordInc (y s ω) (y t ω) (r s ω) (r t ω) 0 := by
          simp [Δ, hωt.2.2.2.2 0, hωs.2.2.2.2 0, coordInc]
        rw [h1, h0, ← poly_identity_two]
      rw [integral_congr_ae hae]
      have hI1 : Integrable (fun ω => Δ 1 ω) (P.μ.restrict S_live) := (hΔ_int 1).integrableOn
      have hI0 : Integrable (fun ω => (2 * y s ω) * Δ 0 ω) (P.μ.restrict S_live) :=
        (hmul_int (fun ω => 2 * y s ω) 200 (hy_meas.const_mul 2)
          (fun ω => by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hy_bdd ω]) 0).integrableOn
      rw [integral_sub hI1 hI0, hΔ_mart 1 S_live hS_live,
        setIntegral_mul_eq_zero_of_martingale (m := P.filtration s) (C := 200) (P.filtration_le s)
          (hy_meas.const_mul 2)
          (fun ω => by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hy_bdd ω])
          (hΔ_int 0) (hΔ_mart 0) hS_live,
        sub_self]
    rw [integral_sub hD2_int.integrableOn hd_int.integrableOn] at hdiff
    linarith
  have hlive_D4_eq : ∫ ω in S_live, (D ω) ^ 4 ∂P.μ =
      ∫ ω in S_live, (6 * d ω * (D ω) ^ 2 - 3 * (d ω) ^ 2) ∂P.μ := by
    have hdiff : ∫ ω in S_live, ((D ω) ^ 4 - 6 * d ω * (D ω) ^ 2 + 3 * (d ω) ^ 2) ∂P.μ = 0 := by
      have hae : (fun ω => (D ω) ^ 4 - 6 * d ω * (D ω) ^ 2 + 3 * (d ω) ^ 2) =ᵐ[P.μ.restrict S_live]
          (fun ω => Δ 3 ω - 4 * y s ω * Δ 2 ω +
            (6 * (y s ω) ^ 2 + 6 * r s ω) * Δ 1 ω -
            (4 * (y s ω) ^ 3 + 12 * y s ω * r s ω) * Δ 0 ω) := by
        filter_upwards [ae_restrict_of_ae hs_prop, ae_restrict_of_ae ht_prop] with ω hωs hωt
        have h3 : Δ 3 ω = coordInc (y s ω) (y t ω) (r s ω) (r t ω) 3 := by
          simp [Δ, hωt.2.2.2.2 3, hωs.2.2.2.2 3, coordInc]
        have h2 : Δ 2 ω = coordInc (y s ω) (y t ω) (r s ω) (r t ω) 2 := by
          simp [Δ, hωt.2.2.2.2 2, hωs.2.2.2.2 2, coordInc]
        have h1 : Δ 1 ω = coordInc (y s ω) (y t ω) (r s ω) (r t ω) 1 := by
          simp [Δ, hωt.2.2.2.2 1, hωs.2.2.2.2 1, coordInc]
        have h0 : Δ 0 ω = coordInc (y s ω) (y t ω) (r s ω) (r t ω) 0 := by
          simp [Δ, hωt.2.2.2.2 0, hωs.2.2.2.2 0, coordInc]
        rw [h3, h2, h1, h0, ← poly_identity_four]
      rw [integral_congr_ae hae]
      let c2 : Ω → ℝ := fun ω => 4 * y s ω
      let c1 : Ω → ℝ := fun ω => 6 * (y s ω) ^ 2 + 6 * r s ω
      let c0 : Ω → ℝ := fun ω => 4 * (y s ω) ^ 3 + 12 * (y s ω * r s ω)
      have hc2_m : Measurable[P.filtration s] c2 := hy_meas.const_mul 4
      have hc1_m : Measurable[P.filtration s] c1 :=
        ((hy_meas.pow_const 2).const_mul 6).add (hr_meas.const_mul 6)
      have hc0_m : Measurable[P.filtration s] c0 :=
        ((hy_meas.pow_const 3).const_mul 4).add ((hy_meas.mul hr_meas).const_mul 12)
      have hc2_b : ∀ ω, |c2 ω| ≤ 400 := fun ω => by
        dsimp [c2]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; linarith [hy_bdd ω]
      have hc1_b : ∀ ω, |c1 ω| ≤ 130000 := fun ω => by
        dsimp [c1]
        have hysq : (y s ω) ^ 2 ≤ 10000 := by have := abs_le.mp (hy_bdd ω); nlinarith
        have hrb := abs_le.mp (hr_bdd ω)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y s ω)]
      have hc0_b : ∀ ω, |c0 ω| ≤ 20000000 := fun ω => by
        dsimp [c0]
        have h1 : |(y s ω) ^ 3| ≤ 100 ^ 3 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy_bdd ω) 3
        have h2 : |y s ω * r s ω| ≤ 100 * 10100 := by
          rw [abs_mul]; exact mul_le_mul (hy_bdd ω) (hr_bdd ω) (abs_nonneg _) (by norm_num)
        calc |4 * (y s ω) ^ 3 + 12 * (y s ω * r s ω)|
            ≤ |4 * (y s ω) ^ 3| + |12 * (y s ω * r s ω)| := abs_add_le _ _
          _ = 4 * |(y s ω) ^ 3| + 12 * |y s ω * r s ω| := by simp [abs_mul]
          _ ≤ 4 * 100 ^ 3 + 12 * (100 * 10100) := by linarith
          _ ≤ 20000000 := by norm_num
      have hI3 : Integrable (Δ 3) (P.μ.restrict S_live) := (hΔ_int 3).integrableOn
      have hI2 : Integrable (fun ω => c2 ω * Δ 2 ω) (P.μ.restrict S_live) :=
        (hmul_int c2 400 hc2_m hc2_b 2).integrableOn
      have hI1 : Integrable (fun ω => c1 ω * Δ 1 ω) (P.μ.restrict S_live) :=
        (hmul_int c1 130000 hc1_m hc1_b 1).integrableOn
      have hI0 : Integrable (fun ω => c0 ω * Δ 0 ω) (P.μ.restrict S_live) :=
        (hmul_int c0 20000000 hc0_m hc0_b 0).integrableOn
      have heq_fn : (fun ω => Δ 3 ω - 4 * y s ω * Δ 2 ω +
          (6 * (y s ω) ^ 2 + 6 * r s ω) * Δ 1 ω -
          (4 * (y s ω) ^ 3 + 12 * y s ω * r s ω) * Δ 0 ω) =
          (fun ω => ((Δ 3 ω - c2 ω * Δ 2 ω) + c1 ω * Δ 1 ω) - c0 ω * Δ 0 ω) := by
        funext ω; dsimp [c2, c1, c0]; ring
      rw [heq_fn]
      have hsub1 : Integrable (fun ω => Δ 3 ω - c2 ω * Δ 2 ω) (P.μ.restrict S_live) := hI3.sub hI2
      have hadd1 : Integrable (fun ω => (Δ 3 ω - c2 ω * Δ 2 ω) + c1 ω * Δ 1 ω) (P.μ.restrict S_live) :=
        hsub1.add hI1
      rw [integral_sub hadd1 hI0, integral_add hsub1 hI1, integral_sub hI3 hI2,
        hΔ_mart 3 S_live hS_live,
        setIntegral_mul_eq_zero_of_martingale (m := P.filtration s) (P.filtration_le s) hc2_m hc2_b (hΔ_int 2) (hΔ_mart 2) hS_live,
        setIntegral_mul_eq_zero_of_martingale (m := P.filtration s) (P.filtration_le s) hc1_m hc1_b (hΔ_int 1) (hΔ_mart 1) hS_live,
        setIntegral_mul_eq_zero_of_martingale (m := P.filtration s) (P.filtration_le s) hc0_m hc0_b (hΔ_int 0) (hΔ_mart 0) hS_live]
      ring
    have hI_rhs : Integrable (fun ω => 6 * d ω * (D ω) ^ 2 - 3 * (d ω) ^ 2) P.μ := by
      refine Integrable.of_bound ?_ (6 * 20200 * 200 ^ 2 + 3 * 20200 ^ 2) (ae_of_all _ fun ω => ?_)
      · exact (((hd_meas.const_mul 6).mul (hD_meas.pow_const 2)).sub
          ((hd_meas.pow_const 2).const_mul 3)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have h1 : |6 * d ω * (D ω) ^ 2| ≤ 6 * 20200 * 200 ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
            abs_of_nonneg (sq_nonneg (D ω))]
          have hDsq : (D ω) ^ 2 ≤ 200 ^ 2 := by have := abs_le.mp (hD_bdd ω); nlinarith
          nlinarith [hd_bdd ω, abs_nonneg (d ω), sq_nonneg (D ω)]
        have h2 : |3 * (d ω) ^ 2| ≤ 3 * 20200 ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (sq_nonneg (d ω))]
          have hdsq : (d ω) ^ 2 ≤ 20200 ^ 2 := by have := abs_le.mp (hd_bdd ω); nlinarith
          linarith
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hrew : (fun ω => (D ω) ^ 4 - 6 * d ω * (D ω) ^ 2 + 3 * (d ω) ^ 2) =
        (fun ω => (D ω) ^ 4 - (6 * d ω * (D ω) ^ 2 - 3 * (d ω) ^ 2)) := by funext ω; ring
    rw [hrew, integral_sub hD4_int.integrableOn hI_rhs.integrableOn] at hdiff
    linarith
  have hd_le_h_live : ∀ᵐ ω ∂(P.μ.restrict S_live), d ω ≤ h := by
    filter_upwards [ae_restrict_of_ae ht_prop, ae_restrict_mem (P.filtration_le s S_live hS_live)]
      with ω hωt hωl
    dsimp [d, h]
    have hrs : r s ω = s := hωl
    linarith [hωt.2.2.1]
  have hlive_bound : ∫ ω in S_live, (D ω) ^ 4 ∂P.μ ≤ 6 * h ^ 2 * P.μ.real S_live := by
    have hI_rhs : Integrable (fun ω => 6 * d ω * (D ω) ^ 2 - 3 * (d ω) ^ 2) (P.μ.restrict S_live) := by
      refine Integrable.of_bound ?_ (6 * 20200 * 200 ^ 2 + 3 * 20200 ^ 2) (ae_of_all _ fun ω => ?_)
      · exact (((hd_meas.const_mul 6).mul (hD_meas.pow_const 2)).sub
          ((hd_meas.pow_const 2).const_mul 3)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have h1 : |6 * d ω * (D ω) ^ 2| ≤ 6 * 20200 * 200 ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
            abs_of_nonneg (sq_nonneg (D ω))]
          have hDsq : (D ω) ^ 2 ≤ 200 ^ 2 := by have := abs_le.mp (hD_bdd ω); nlinarith
          nlinarith [hd_bdd ω, abs_nonneg (d ω), sq_nonneg (D ω)]
        have h2 : |3 * (d ω) ^ 2| ≤ 3 * 20200 ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (sq_nonneg (d ω))]
          have hdsq : (d ω) ^ 2 ≤ 20200 ^ 2 := by have := abs_le.mp (hd_bdd ω); nlinarith
          linarith
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hle1 : ∫ ω in S_live, (6 * d ω * (D ω) ^ 2 - 3 * (d ω) ^ 2) ∂P.μ ≤
        ∫ ω in S_live, (6 * h * (D ω) ^ 2) ∂P.μ := by
      refine integral_mono_ae hI_rhs (hD2_int.const_mul (6 * h)).integrableOn ?_
      filter_upwards [hd_le_h_live] with ω hω
      nlinarith [sq_nonneg (D ω), sq_nonneg (d ω)]
    have hle2 : ∫ ω in S_live, d ω ∂P.μ ≤ h * P.μ.real S_live := by
      calc ∫ ω in S_live, d ω ∂P.μ
          ≤ ∫ _ in S_live, h ∂P.μ :=
            integral_mono_ae hd_int.integrableOn (integrable_const h) hd_le_h_live
        _ = h * P.μ.real S_live := by simp [Measure.real, mul_comm]
    calc ∫ ω in S_live, (D ω) ^ 4 ∂P.μ
        = ∫ ω in S_live, (6 * d ω * (D ω) ^ 2 - 3 * (d ω) ^ 2) ∂P.μ := hlive_D4_eq
      _ ≤ ∫ ω in S_live, (6 * h * (D ω) ^ 2) ∂P.μ := hle1
      _ = 6 * h * ∫ ω in S_live, (D ω) ^ 2 ∂P.μ := integral_const_mul _ _
      _ = 6 * h * ∫ ω in S_live, d ω ∂P.μ := by rw [hlive_D2]
      _ ≤ 6 * h * (h * P.μ.real S_live) := by
          exact mul_le_mul_of_nonneg_left hle2 (by linarith)
      _ = 6 * h ^ 2 * P.μ.real S_live := by ring
  -- Bound on S_pos: D = 0 a.e.
  have hpos_zero : ∫ ω in S_pos, (D ω) ^ 4 ∂P.μ = 0 := by
    have hnn : ∀ᵐ ω ∂(P.μ.restrict S_pos), 0 ≤ -D ω := by
      filter_upwards [ae_restrict_of_ae ht_prop, ae_restrict_mem (P.filtration_le s S_pos hS_pos)]
        with ω hωt hωp
      have hys1 : y s ω = 1 := hωp.1
      have hyt1 : y t ω ≤ 1 := (abs_le.mp hωt.1).2
      dsimp [D]; linarith
    have hint0 : ∫ ω in S_pos, (-D ω) ∂P.μ = 0 := by
      rw [integral_neg]
      change -(∫ ω in S_pos, Δ 0 ω ∂P.μ) = 0
      rw [hΔ_mart 0 S_pos hS_pos, neg_zero]
    have hae0 : ∀ᵐ ω ∂(P.μ.restrict S_pos), -D ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn (hΔ_int 0).neg.integrableOn).mp hint0
    have haeD : ∀ᵐ ω ∂(P.μ.restrict S_pos), (D ω) ^ 4 = 0 := by
      filter_upwards [hae0] with ω hω
      have : D ω = 0 := by linarith
      simp [this]
    rw [integral_congr_ae haeD, integral_zero]
  -- Bound on S_neg: D = 0 a.e.
  have hneg_zero : ∫ ω in S_neg, (D ω) ^ 4 ∂P.μ = 0 := by
    have hnn : ∀ᵐ ω ∂(P.μ.restrict S_neg), 0 ≤ D ω := by
      filter_upwards [ae_restrict_of_ae ht_prop, ae_restrict_mem (P.filtration_le s S_neg hS_neg)]
        with ω hωt hωn
      have hys1 : y s ω = -1 := hωn.1
      have hyt1 : -1 ≤ y t ω := (abs_le.mp hωt.1).1
      dsimp [D]; linarith
    have hint0 : ∫ ω in S_neg, D ω ∂P.μ = 0 := hΔ_mart 0 S_neg hS_neg
    have hae0 : ∀ᵐ ω ∂(P.μ.restrict S_neg), D ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn (hΔ_int 0).integrableOn).mp hint0
    have haeD : ∀ᵐ ω ∂(P.μ.restrict S_neg), (D ω) ^ 4 = 0 := by
      filter_upwards [hae0] with ω hω
      simp [hω]
    rw [integral_congr_ae haeD, integral_zero]
  -- Combine live, pos, neg (they cover univ a.e.)
  have hunion : ∀ᵐ ω ∂P.μ, ω ∈ S_live ∪ S_pos ∪ S_neg := by
    filter_upwards [hs_prop] with ω hω
    by_cases hl : ω ∈ S_live
    · exact Or.inl (Or.inl hl)
    · have habs : |y s ω| = 1 := hω.2.2.2.1.resolve_left hl
      rcases eq_or_eq_neg_of_abs_eq habs with h1 | hm1
      · exact Or.inl (Or.inr ⟨h1, hl⟩)
      · exact Or.inr ⟨hm1, hl⟩
  have hdisj1 : Disjoint S_live S_pos := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  have hdisj2 : Disjoint (S_live ∪ S_pos) S_neg := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    rcases h1 with hl | hp
    · exact h2.2 hl
    · have : (1 : ℝ) = -1 := hp.1.symm.trans h2.1
      norm_num at this
  have htot : ∫ ω, (D ω) ^ 4 ∂P.μ = ∫ ω in (S_live ∪ S_pos ∪ S_neg), (D ω) ^ 4 ∂P.μ := by
    rw [← setIntegral_univ]
    refine setIntegral_congr_set ?_
    filter_upwards [hunion] with ω hω
    simp [hω]
  have hμ_le : P.μ.real S_live ≤ 1 := by
    have : P.μ S_live ≤ P.μ Set.univ := measure_mono (Set.subset_univ _)
    have h1 : P.μ Set.univ = 1 := measure_univ
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa [h1] using this)
  calc ∫ ω, (D ω) ^ 4 ∂P.μ
      = ∫ ω in (S_live ∪ S_pos ∪ S_neg), (D ω) ^ 4 ∂P.μ := htot
    _ = ∫ ω in (S_live ∪ S_pos), (D ω) ^ 4 ∂P.μ + ∫ ω in S_neg, (D ω) ^ 4 ∂P.μ :=
        setIntegral_union hdisj2 (P.filtration_le s S_neg hS_neg)
          hD4_int.integrableOn hD4_int.integrableOn
    _ = ∫ ω in S_live, (D ω) ^ 4 ∂P.μ + ∫ ω in S_pos, (D ω) ^ 4 ∂P.μ +
        ∫ ω in S_neg, (D ω) ^ 4 ∂P.μ := by
        rw [setIntegral_union hdisj1 (P.filtration_le s S_pos hS_pos)
          hD4_int.integrableOn hD4_int.integrableOn]
    _ = ∫ ω in S_live, (D ω) ^ 4 ∂P.μ := by rw [hpos_zero, hneg_zero, add_zero, add_zero]
    _ ≤ 6 * h ^ 2 * P.μ.real S_live := hlive_bound
    _ ≤ 6 * h ^ 2 * 1 := by nlinarith
    _ = 6 * h ^ 2 := by ring

/-! ## Part (3): Almost surely `y` has no jump (is continuous) on `(0, 1)` -/

/-- A cadlag function whose dyadic increments on `[0, b]` are eventually `< ε`
has left-limit jump at most `ε` at every `t ∈ (0, b]`. -/
lemma cadlag_jump_le_of_dyadic_small {f : ℝ → ℝ} (hf : IsCadlag f)
    {b ε : ℝ} (hb : 0 < b) (_hε : 0 < ε)
    (hsmall : ∃ N : ℕ, ∀ n ≥ N, ∀ k < 2 ^ n,
      |f ((k + 1 : ℕ) * b / (2 ^ n : ℕ)) - f (k * b / (2 ^ n : ℕ))| < ε)
    {t : ℝ} (ht0 : 0 < t) (htb : t ≤ b) :
    ∀ L : ℝ, Tendsto f (𝓝[<] t) (𝓝 L) → |f t - L| ≤ ε := by
  intro L hL
  by_contra hgt
  push Not at hgt
  obtain ⟨N, hN⟩ := hsmall
  let δ : ℝ := (|f t - L| - ε) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- Left limit neighborhood
  have hleft_ev : {x | |f x - L| < δ} ∈ 𝓝[<] t := by
    have := (Metric.tendsto_nhds.mp hL) δ hδ
    exact by simpa [Filter.Eventually, Real.dist_eq] using this
  obtain ⟨η₁, hη₁, hη₁_prop⟩ := Metric.mem_nhdsWithin_iff.mp hleft_ev
  -- Right-continuity neighborhood (including x = t)
  have hright_ev : {x | |f x - f t| < δ} ∈ 𝓝[≥] t := by
    have hrc : ContinuousWithinAt f (Set.Ici t) t :=
      (continuousWithinAt_Ioi_iff_Ici).mp (hf.1 t)
    have := (Metric.tendsto_nhds.mp hrc.tendsto) δ hδ
    exact by simpa [Filter.Eventually, Real.dist_eq] using this
  obtain ⟨η₂, hη₂, hη₂_prop⟩ := Metric.mem_nhdsWithin_iff.mp hright_ev
  -- Choose n ≥ N with b / 2^n < min η₁ η₂
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  have hpow_large : ∃ n : ℕ, n ≥ N ∧ b / (2 ^ n : ℝ) < η := by
    obtain ⟨m, hm⟩ := exists_nat_gt (b / η)
    refine ⟨max N m, le_max_left _ _, ?_⟩
    have h2 : (max N m : ℝ) < (2 : ℝ) ^ (max N m) := by
      exact_mod_cast Nat.lt_two_pow_self
    have hm_le : b / η < (max N m : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_right N m)
    have hb_lt : b / η < (2 : ℝ) ^ (max N m) := lt_trans hm_le h2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (max N m) := by positivity
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hη] at hb_lt
    linarith
  obtain ⟨n, hnN, hstep⟩ := hpow_large
  -- Index k = ⌈t * 2^n / b⌉ - 1 satisfies k * b / 2^n < t ≤ (k+1) * b / 2^n
  let s : ℝ := b / (2 ^ n : ℝ)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let k : ℕ := ⌈t / s⌉₊ - 1
  have ht_div_pos : 0 < t / s := div_pos ht0 hs_pos
  have hceil_pos : 0 < ⌈t / s⌉₊ := Nat.ceil_pos.mpr ht_div_pos
  have hceil_le : ⌈t / s⌉₊ ≤ 2 ^ n := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hs_pos]
    dsimp [s]
    have : ((2 ^ n : ℕ) : ℝ) * (b / (2 ^ n : ℝ)) = b := by
      push_cast; exact mul_div_cancel₀ b (ne_of_gt h2n_pos)
    linarith
  have hk_lt : k < 2 ^ n := by omega
  have hk_succ : k + 1 = ⌈t / s⌉₊ := by omega
  have hk_left : (k : ℝ) * s < t := by
    have hlt : (k : ℝ) < t / s := by
      have := Nat.lt_ceil.mp (show k < ⌈t / s⌉₊ by omega)
      exact this
    rwa [lt_div_iff₀ hs_pos] at hlt
  have hk_right : t ≤ ((k + 1 : ℕ) : ℝ) * s := by
    have hle : t / s ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [hk_succ]
      exact Nat.le_ceil _
    rwa [div_le_iff₀ hs_pos] at hle
  -- Check left and right approximation
  have hleft_eq : (k : ℝ) * b / ((2 ^ n : ℕ) : ℝ) = (k : ℝ) * s := by
    dsimp [s]; push_cast; ring
  have hright_eq : ((k + 1 : ℕ) : ℝ) * b / ((2 ^ n : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * s := by
    dsimp [s]; push_cast; ring
  have hleft_approx : |f ((k : ℝ) * s) - L| < δ := by
    refine hη₁_prop ⟨?_, hk_left⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    have hstep' : s < η₁ := lt_of_lt_of_le hstep (min_le_left _ _)
    have hks : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
    linarith
  have hright_approx : |f (((k + 1 : ℕ) : ℝ) * s) - f t| < δ := by
    refine hη₂_prop ⟨?_, hk_right⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    have hstep' : s < η₂ := lt_of_lt_of_le hstep (min_le_right _ _)
    have hks : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
    linarith
  have hinc_lt : |f (((k + 1 : ℕ) : ℝ) * s) - f ((k : ℝ) * s)| < ε := by
    rw [← hleft_eq, ← hright_eq]
    exact hN n hnN k hk_lt
  have htri : |f t - L| ≤
      |f (((k + 1 : ℕ) : ℝ) * s) - f t| +
      |f (((k + 1 : ℕ) : ℝ) * s) - f ((k : ℝ) * s)| +
      |f ((k : ℝ) * s) - L| := by
    have heq : f t - L =
        -(f (((k + 1 : ℕ) : ℝ) * s) - f t) +
        (f (((k + 1 : ℕ) : ℝ) * s) - f ((k : ℝ) * s)) +
        (f ((k : ℝ) * s) - L) := by ring
    rw [heq]
    calc |-(f (((k + 1 : ℕ) : ℝ) * s) - f t) +
          (f (((k + 1 : ℕ) : ℝ) * s) - f ((k : ℝ) * s)) +
          (f ((k : ℝ) * s) - L)|
        ≤ |-(f (((k + 1 : ℕ) : ℝ) * s) - f t) +
            (f (((k + 1 : ℕ) : ℝ) * s) - f ((k : ℝ) * s))| +
          |f ((k : ℝ) * s) - L| := abs_add_le _ _
      _ ≤ |-(f (((k + 1 : ℕ) : ℝ) * s) - f t)| +
          |f (((k + 1 : ℕ) : ℝ) * s) - f ((k : ℝ) * s)| +
          |f ((k : ℝ) * s) - L| := add_le_add_left (abs_add_le _ _) _
      _ = |f (((k + 1 : ℕ) : ℝ) * s) - f t| +
          |f (((k + 1 : ℕ) : ℝ) * s) - f ((k : ℝ) * s)| +
          |f ((k : ℝ) * s) - L| := by rw [abs_neg]
  dsimp [δ] at hleft_approx hright_approx
  linarith

/-- Almost surely, `y` is continuous on `(0, 1)` when `p(t) ∈ A F_t` a.s. for all `t ∈ [0, 1)`. -/
theorem y_continuousOn_Ioo_ae {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω)
    (hmem : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ᵐ ω ∂P.μ, P.belief ω t ∈ A '' FSet t) :
    ∀ᵐ ω ∂P.μ, ContinuousOn (fun t => yOfP (P.belief ω t)) (Set.Ioo (0 : ℝ) 1) := by
  have : IsProbabilityMeasure P.μ := P.probability
  let y : Ω → ℝ → ℝ := fun ω t => yOfP (P.belief ω t)
  have hy_cadlag : ∀ ω, IsCadlag (y ω) := by
    intro ω
    have hc : IsCadlag (fun t => P.belief ω t 0) := P.cadlag ω 0
    refine ⟨?_, ?_⟩
    · intro x
      change ContinuousWithinAt (fun t => 100 * (P.belief ω t 0 - 1 / 5)) (Set.Ioi x) x
      exact ((hc.1 x).sub continuousWithinAt_const).const_mul 100
    · intro x
      obtain ⟨L, hL⟩ := hc.2 x
      refine ⟨100 * (L - 1 / 5), ?_⟩
      change Tendsto (fun t => 100 * (P.belief ω t 0 - 1 / 5)) (𝓝[<] x) (𝓝 (100 * (L - 1 / 5)))
      exact (hL.sub tendsto_const_nhds).const_mul 100
  -- For fixed b ∈ (0, 1) and ε > 0, dyadic increments are eventually < ε a.s.
  have hdyadic : ∀ (b ε : ℝ), 0 < b → b < 1 → 0 < ε →
      ∀ᵐ ω ∂P.μ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < 2 ^ n,
        |y ω ((k + 1 : ℕ) * b / (2 ^ n : ℕ)) - y ω (k * b / (2 ^ n : ℕ))| < ε := by
    intro b ε hb0 hb1 hε
    let bad : ℕ → Set Ω := fun n =>
      ⋃ k ∈ Finset.range (2 ^ n),
        {ω | ε ≤ |y ω ((k + 1 : ℕ) * b / (2 ^ n : ℕ)) - y ω (k * b / (2 ^ n : ℕ))|}
    have hbad_meas_le : ∀ n : ℕ,
        P.μ (bad n) ≤ ENNReal.ofReal (6 * b ^ 2 / ε ^ 4 * (1 / 2 : ℝ) ^ n) := by
      intro n
      have hsub : P.μ (bad n) ≤ ∑ k ∈ Finset.range (2 ^ n),
          P.μ {ω | ε ≤ |y ω ((k + 1 : ℕ) * b / (2 ^ n : ℕ)) - y ω (k * b / (2 ^ n : ℕ))|} :=
        measure_biUnion_finset_le _ _
      have hterm : ∀ k ∈ Finset.range (2 ^ n),
          P.μ {ω | ε ≤ |y ω ((k + 1 : ℕ) * b / (2 ^ n : ℕ)) - y ω (k * b / (2 ^ n : ℕ))|} ≤
            ENNReal.ofReal (6 * (b / (2 ^ n : ℝ)) ^ 2 / ε ^ 4) := by
        intro k hk
        have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
        let tk : ℝ := (k : ℝ) * b / ((2 ^ n : ℕ) : ℝ)
        let tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * b / ((2 ^ n : ℕ) : ℝ)
        have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
        have htk0 : 0 ≤ tk := by dsimp [tk]; positivity
        have ht_lt : tk < tk1 := by
          dsimp [tk, tk1]
          refine div_lt_div_of_pos_right ?_ h2n_pos
          have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
          nlinarith
        have htk1_le : tk1 ≤ b := by
          dsimp [tk1]
          rw [div_le_iff₀ h2n_pos]
          have : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hk_lt
          nlinarith
        have htk1_lt : tk1 < 1 := lt_of_le_of_lt htk1_le hb1
        have hdiff_eq : tk1 - tk = b / (2 ^ n : ℝ) := by
          dsimp [tk, tk1]; push_cast; ring
        have hfm : ∫ ω, (y ω tk1 - y ω tk) ^ 4 ∂P.μ ≤ 6 * (b / (2 ^ n : ℝ)) ^ 2 := by
          rw [← hdiff_eq]
          exact fourth_moment_bound P htk0 ht_lt htk1_lt
            (hmem tk ⟨htk0, ht_lt.trans htk1_lt⟩)
            (hmem tk1 ⟨htk0.trans (le_of_lt ht_lt), htk1_lt⟩)
        have htkI : tk ∈ Set.Icc (0 : ℝ) 1 := ⟨htk0, le_of_lt (ht_lt.trans htk1_lt)⟩
        have htk1I : tk1 ∈ Set.Icc (0 : ℝ) 1 := ⟨htk0.trans (le_of_lt ht_lt), le_of_lt htk1_lt⟩
        have hD_meas : Measurable (fun ω => y ω tk1 - y ω tk) :=
          ((invA_coord_adapted_of_law P htk1I 0).mono (P.filtration_le tk1) le_rfl).sub
            ((invA_coord_adapted_of_law P htkI 0).mono (P.filtration_le tk) le_rfl)
        have hD4_int : Integrable (fun ω => (y ω tk1 - y ω tk) ^ 4) P.μ := by
          refine Integrable.of_bound (hD_meas.pow_const 4).aestronglyMeasurable (200 ^ 4)
            (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hb1' := invA_coord_bdd_of_law P htk1I 0 ω
          have hb0' := invA_coord_bdd_of_law P htkI 0 ω
          have hsub_b : |y ω tk1 - y ω tk| ≤ 200 :=
            (abs_sub _ _).trans (by
              have : |y ω tk1| ≤ 100 := hb1'
              have : |y ω tk| ≤ 100 := hb0'
              linarith)
          have h1 : |y ω tk1 - y ω tk| ^ 4 ≤ 200 ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) hsub_b 4
          rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (y ω tk1 - y ω tk) ^ 4)] at h1
        have hset_sub : {ω | ε ≤ |y ω tk1 - y ω tk|} ⊆
            {ω | ε ^ 4 ≤ (y ω tk1 - y ω tk) ^ 4} := by
          intro ω hω
          have h1 : ε ^ 4 ≤ |y ω tk1 - y ω tk| ^ 4 := pow_le_pow_left₀ (le_of_lt hε) hω 4
          rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (y ω tk1 - y ω tk) ^ 4)] at h1
        have hmarkov : ε ^ 4 * P.μ.real {ω | ε ^ 4 ≤ (y ω tk1 - y ω tk) ^ 4} ≤
            ∫ ω, (y ω tk1 - y ω tk) ^ 4 ∂P.μ :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity) hD4_int (ε ^ 4)
        have hreal_le : P.μ.real {ω | ε ^ 4 ≤ (y ω tk1 - y ω tk) ^ 4} ≤
            6 * (b / (2 ^ n : ℝ)) ^ 2 / ε ^ 4 := by
          rw [le_div_iff₀ (by positivity : 0 < ε ^ 4)]
          linarith
        calc P.μ {ω | ε ≤ |y ω tk1 - y ω tk|}
            ≤ P.μ {ω | ε ^ 4 ≤ (y ω tk1 - y ω tk) ^ 4} := measure_mono hset_sub
          _ = ENNReal.ofReal (P.μ.real {ω | ε ^ 4 ≤ (y ω tk1 - y ω tk) ^ 4}) :=
              (ENNReal.ofReal_toReal (measure_ne_top P.μ _)).symm
          _ ≤ ENNReal.ofReal (6 * (b / (2 ^ n : ℝ)) ^ 2 / ε ^ 4) :=
              ENNReal.ofReal_le_ofReal hreal_le
      calc P.μ (bad n)
          ≤ ∑ k ∈ Finset.range (2 ^ n),
              P.μ {ω | ε ≤ |y ω ((k + 1 : ℕ) * b / (2 ^ n : ℕ)) - y ω (k * b / (2 ^ n : ℕ))|} := hsub
        _ ≤ ∑ _k ∈ Finset.range (2 ^ n),
              ENNReal.ofReal (6 * (b / (2 ^ n : ℝ)) ^ 2 / ε ^ 4) := Finset.sum_le_sum hterm
        _ = (2 ^ n : ENNReal) * ENNReal.ofReal (6 * (b / (2 ^ n : ℝ)) ^ 2 / ε ^ 4) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((2 ^ n : ℝ) * (6 * (b / (2 ^ n : ℝ)) ^ 2 / ε ^ 4)) := by
              rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ n),
                ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal (6 * b ^ 2 / ε ^ 4 * (1 / 2 : ℝ) ^ n) := by
              congr 1
              have h2n_ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
              rw [div_pow, one_div, inv_pow]
              field_simp [h2n_ne]
    have htsum_ne_top : ∑' n, P.μ (bad n) ≠ ⊤ := by
      have hsumm : Summable (fun n : ℕ => 6 * b ^ 2 / ε ^ 4 * (1 / 2 : ℝ) ^ n) :=
        summable_geometric_two.mul_left (6 * b ^ 2 / ε ^ 4)
      have hle : ∑' n, P.μ (bad n) ≤
          ∑' n, ENNReal.ofReal (6 * b ^ 2 / ε ^ 4 * (1 / 2 : ℝ) ^ n) :=
        tsum_le_tsum hbad_meas_le
      have hfin : ∑' n, ENNReal.ofReal (6 * b ^ 2 / ε ^ 4 * (1 / 2 : ℝ) ^ n) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin hle
    have hbc : P.μ (limsup bad atTop) = 0 :=
      measure_limsup_atTop_eq_zero htsum_ne_top
    have hae_not : ∀ᵐ ω ∂P.μ, ω ∉ limsup bad atTop := by
      rw [ae_iff]
      simpa using hbc
    filter_upwards [hae_not] with ω hω
    rw [mem_limsup_iff_frequently_mem] at hω
    rw [Filter.not_frequently, Filter.eventually_atTop] at hω
    obtain ⟨N, hN⟩ := hω
    refine ⟨N, fun n hn k hk => ?_⟩
    have hnot : ω ∉ bad n := hN n hn
    simp only [bad, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact hnot k hk
  -- Intersect over b_j = 1 - 1/(j+2) and ε_m = 1/(m+1)
  have hall : ∀ᵐ ω ∂P.μ, ∀ j m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < 2 ^ n,
      |y ω ((k + 1 : ℕ) * (1 - 1 / (j + 2 : ℝ)) / (2 ^ n : ℕ)) -
        y ω (k * (1 - 1 / (j + 2 : ℝ)) / (2 ^ n : ℕ))| < 1 / (m + 1 : ℝ) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro m
    refine hdyadic (1 - 1 / (j + 2 : ℝ)) (1 / (m + 1 : ℝ)) ?_ ?_ (by positivity)
    · have : (1 : ℝ) / (j + 2 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    · have : (0 : ℝ) < 1 / (j + 2 : ℝ) := by positivity
      linarith
  filter_upwards [hall] with ω hω
  intro t ⟨ht0, ht1⟩
  -- Pick j so that t ≤ 1 - 1/(j+2)
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (1 - t))
  have ht_le_b : t ≤ 1 - 1 / (j + 2 : ℝ) := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hpos : (0 : ℝ) < (j + 2 : ℝ) := by positivity
    have hlt : 1 / (1 - t) < (j + 2 : ℝ) := by linarith
    have : 1 / (j + 2 : ℝ) < 1 - t := by
      rw [div_lt_iff₀ hpos]
      rw [div_lt_iff₀ h1t] at hlt
      linarith
    linarith
  have hb_pos : 0 < 1 - 1 / (j + 2 : ℝ) := lt_of_lt_of_le ht0 ht_le_b
  obtain ⟨L, hL⟩ := (hy_cadlag ω).2 t
  have hLeq : y ω t = L := by
    have habs_zero : |y ω t - L| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      by_contra hpos
      push Not at hpos
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / |y ω t - L|)
      have hm_lt : 1 / (m + 1 : ℝ) < |y ω t - L| := by
        have hmp : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        have hlt : 1 / |y ω t - L| < (m + 1 : ℝ) := by linarith
        rw [div_lt_iff₀ hmp]
        rw [div_lt_iff₀ hpos] at hlt
        linarith
      have hle := cadlag_jump_le_of_dyadic_small (hy_cadlag ω) hb_pos (by positivity)
        (hω j m) ht0 ht_le_b L hL
      linarith
    linarith [abs_eq_zero.mp habs_zero]
  have hleft_cont : ContinuousWithinAt (y ω) (Set.Iic t) t := by
    have hcw : ContinuousWithinAt (y ω) (Set.Iio t) t := by
      change Tendsto (y ω) (𝓝[<] t) (𝓝 (y ω t))
      rwa [hLeq]
    exact (continuousWithinAt_Iio_iff_Iic).mp hcw
  have hright_cont : ContinuousWithinAt (y ω) (Set.Ici t) t :=
    (continuousWithinAt_Ioi_iff_Ici).mp ((hy_cadlag ω).1 t)
  have hcont : ContinuousAt (y ω) t := by
    rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
    exact hleft_cont.union hright_cont
  exact hcont.continuousWithinAt

/-! ## Part (4): Cost 0 implies `p(t) ∈ A F_t` for all `t ∈ [0, 1)` a.s., and `y_0 = 0` a.s. -/

def AFSpaceTime : Set (ℝ × Vec5) :=
  {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ A '' FSet q.1}

lemma AFSpaceTime_eq_image :
    AFSpaceTime = (fun q : ℝ × (ℝ × ℝ) => (q.1, f q.1 q.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ U) := by
  ext ⟨t, p⟩
  constructor
  · rintro ⟨ht, hp⟩
    rw [← f_image_U ht.1 ht.2] at hp
    obtain ⟨u, hu, heq⟩ := hp
    exact ⟨(t, u), ⟨ht, hu⟩, by simp [heq]⟩
  · rintro ⟨⟨t', u⟩, ⟨ht', hu⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨ht', ?_⟩
    rw [← f_image_U ht'.1 ht'.2]
    exact ⟨u, hu, rfl⟩

lemma AFSpaceTime_isCompact : IsCompact AFSpaceTime := by
  rw [AFSpaceTime_eq_image]
  have hcont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (q.1, f q.1 q.2)) (Set.Icc (0 : ℝ) 1 ×ˢ U) :=
    continuous_fst.continuousOn.prodMk (f_continuousOn.mono (Set.prod_mono_left (Set.subset_univ _)))
  exact (isCompact_Icc.prod U_isCompact).image_of_continuousOn hcont

lemma AFSpaceTime_isClosed : IsClosed AFSpaceTime :=
  AFSpaceTime_isCompact.isClosed

lemma every_law_has_nonneg_cost {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω) :
    0 ≤ lawCost P := by
  unfold lawCost
  refine integral_nonneg fun ω => ?_
  exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => H_nonneg t (P.belief ω t)

lemma cost_zero_implies_curve_ae {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) (hcost : lawCost P = 0) :
    ∀ᵐ ω ∂P.μ, ∀ t ∈ Set.Ico (0 : ℝ) 1, P.belief ω t ∈ A '' FSet t := by
  have hnn : ∀ ω, 0 ≤ ∫ t in (0 : ℝ)..1, H t (P.belief ω t) := fun ω =>
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => H_nonneg t (P.belief ω t)
  have hpath0 : ∀ᵐ ω ∂P.μ, (∫ t in (0 : ℝ)..1, H t (P.belief ω t)) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) P.expected_path_cost_integrable).mp hcost
  filter_upwards [hpath0] with ω hω
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hω
  have hIoc_int : Integrable (fun t => H t (P.belief ω t)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp (P.path_integrable ω)
  have hae_H : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), H t (P.belief ω t) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => H_nonneg t (P.belief ω t)) hIoc_int).mp hω
  -- For each t ∈ [0, 1), pick a sequence s_n ∈ (t, min 1 (t + 1/(n+1))) with H s_n (p s_n) = 0
  have hpick : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ,
      ∃ s : ℝ, t < s ∧ s < min 1 (t + 1 / (n + 1 : ℝ)) ∧ P.belief ω s ∈ A '' FSet s := by
    intro t ⟨ht0, ht1⟩ n
    have hhi : t < min 1 (t + 1 / (n + 1 : ℝ)) := lt_min ht1 (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    let I : Set ℝ := Set.Ioo t (min 1 (t + 1 / (n + 1 : ℝ)))
    have hI_sub : I ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs =>
      ⟨lt_of_le_of_lt ht0 hs.1, le_of_lt (lt_of_lt_of_le hs.2 (min_le_left _ _))⟩
    have hI_pos : 0 < volume I := by
      simp [I, Real.volume_Ioo]
      exact ⟨ht1, by positivity⟩
    have hnull : volume ({s | H s (P.belief ω s) ≠ 0} ∩ I) = 0 := by
      have h0 : (volume.restrict (Set.Ioc (0 : ℝ) 1)) {s | H s (P.belief ω s) ≠ 0} = 0 :=
        ae_iff.mp hae_H
      rw [Measure.restrict_apply' measurableSet_Ioc] at h0
      exact measure_mono_null (Set.inter_subset_inter_right _ hI_sub) h0
    have hne : (I \ {s | H s (P.belief ω s) ≠ 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : I ⊆ {s | H s (P.belief ω s) ≠ 0} ∩ I := fun s hs => by
        refine ⟨?_, hs⟩
        by_contra hnot
        have : s ∈ I \ {s | H s (P.belief ω s) ≠ 0} := ⟨hs, hnot⟩
        simp [hempty] at this
      have hle : volume I ≤ volume ({s | H s (P.belief ω s) ≠ 0} ∩ I) := measure_mono hsub
      rw [hnull] at hle
      exact ne_of_gt hI_pos (le_antisymm hle zero_le)
    obtain ⟨s, hsI, hsH⟩ := hne
    have hH0 : H s (P.belief ω s) = 0 := by simpa using hsH
    have hs_mem := hI_sub hsI
    exact ⟨s, hsI.1, hsI.2, (H_eq_zero_iff (le_of_lt hs_mem.1) hs_mem.2 (P.belief ω s)).mp hH0⟩
  intro t ht
  choose seq hseq_gt hseq_lt hseq_mem using fun n : ℕ => hpick t ht n
  have hseq_tendsto : Tendsto seq atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hseq_gt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => t + 1 / (n + 1 : ℝ)) atTop (𝓝 t) by
        simpa [add_zero] using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n => le_of_lt (hseq_gt n))
      (fun n => le_of_lt (lt_of_lt_of_le (hseq_lt n) (min_le_right _ _)))
  have hpt_tendsto : Tendsto (fun n => (seq n, P.belief ω (seq n))) atTop (𝓝 (t, P.belief ω t)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact tendsto_nhds_of_tendsto_nhdsWithin hseq_tendsto
    · refine tendsto_pi_nhds.mpr fun i => ?_
      exact (P.cadlag ω i).1 t |>.tendsto.comp hseq_tendsto
  have hmem_seq : ∀ n : ℕ, (seq n, P.belief ω (seq n)) ∈ AFSpaceTime := fun n =>
    ⟨⟨le_of_lt (lt_of_le_of_lt ht.1 (hseq_gt n)),
      le_of_lt (lt_of_lt_of_le (hseq_lt n) (min_le_left _ _))⟩, hseq_mem n⟩
  exact (AFSpaceTime_isClosed.mem_of_tendsto hpt_tendsto (Eventually.of_forall hmem_seq)).2

lemma y_zero_ae_of_curve {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω)
    (h0_mem : ∀ᵐ ω ∂P.μ, P.belief ω 0 ∈ A '' FSet 0) :
    ∀ᵐ ω ∂P.μ, yOfP (P.belief ω 0) = 0 := by
  have : IsProbabilityMeasure P.μ := P.probability
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hr0_eq : ∀ᵐ ω ∂P.μ, invA_coord (P.belief ω 0) 1 = (yOfP (P.belief ω 0)) ^ 2 := by
    filter_upwards [h0_mem] with ω ⟨z, hz, hAz⟩
    obtain ⟨yy, rr, _, hrr0, hrr_le, _, rfl⟩ := (FSet_mem_iff_exists_yr le_rfl).mp hz
    have hrr : rr = 0 := le_antisymm hrr_le hrr0
    subst hrr
    simp [invA_coord, yOfP, ← hAz, A, g]
  have hint_zero : ∫ ω, invA_coord (P.belief ω 0) 1 ∂P.μ = 0 := by
    have hmart := P.martingale (-1) 0 (by norm_num) (by norm_num) ⟨1, by omega⟩
      Set.univ MeasurableSet.univ
    have hprior : ∀ ω, P.belief ω (-1) ⟨1, by omega⟩ = 1 / 5 := fun ω => by
      have := P.prior_before_zero ω (-1) (by norm_num)
      rw [this]; simp [p0, A, g]
    have hp0_mean : ∫ ω, P.belief ω 0 ⟨1, by omega⟩ ∂P.μ = 1 / 5 := by
      have h := hmart
      simp only [setIntegral_univ] at h
      rw [h, integral_congr_ae (ae_of_all _ hprior)]
      simp
    have hIt : Integrable (fun ω => P.belief ω 0 ⟨1, by omega⟩) P.μ :=
      P.belief_integrable 0 h0I ⟨1, by omega⟩
    change ∫ ω, 100 * (P.belief ω 0 ⟨1, by omega⟩ - 1 / 5) ∂P.μ = 0
    rw [integral_const_mul, integral_sub hIt (integrable_const _), hp0_mean]
    simp
  have hy2_int : Integrable (fun ω => (yOfP (P.belief ω 0)) ^ 2) P.μ :=
    (invA_coord_integrable_of_law P h0I 1).congr hr0_eq
  have hy2_zero : ∫ ω, (yOfP (P.belief ω 0)) ^ 2 ∂P.μ = 0 := by
    rw [← integral_congr_ae hr0_eq, hint_zero]
  have hae : ∀ᵐ ω ∂P.μ, (yOfP (P.belief ω 0)) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hy2_int).mp hy2_zero
  filter_upwards [hae] with ω hω
  exact sq_eq_zero_iff.mp hω

lemma y_continuousOn_Ico_ae {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω)
    (hmem : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ᵐ ω ∂P.μ, P.belief ω t ∈ A '' FSet t) :
    ∀ᵐ ω ∂P.μ, ContinuousOn (fun t => yOfP (P.belief ω t)) (Set.Ico (0 : ℝ) 1) := by
  filter_upwards [y_continuousOn_Ioo_ae P hmem] with ω hω
  intro t ⟨ht0, ht1⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · have hrc : ContinuousWithinAt (fun s => yOfP (P.belief ω s)) (Set.Ioi 0) 0 := by
      change ContinuousWithinAt (fun s => 100 * (P.belief ω s 0 - 1 / 5)) (Set.Ioi 0) 0
      exact (((P.cadlag ω 0).1 0).sub continuousWithinAt_const).const_mul 100
    exact (continuousWithinAt_Ioi_iff_Ici.mp hrc).mono (fun _ hs => hs.1)
  · have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht0', ht1⟩
    exact (hω t ⟨ht0', ht1⟩).continuousAt hnhds |>.continuousWithinAt

/-! ## Part (5): No cost-0 martingale law is purely discontinuous -/

theorem no_cost_zero_purely_discontinuous {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) (hcost : lawCost P = 0) :
    ¬ IsPurelyDiscontinuous P := by
  intro hpd
  have : IsProbabilityMeasure P.μ := P.probability
  have hcurve := cost_zero_implies_curve_ae P hcost
  have hmem_pt : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ᵐ ω ∂P.μ, P.belief ω t ∈ A '' FSet t := by
    intro t ht
    filter_upwards [hcurve] with ω hω
    exact hω t ht
  let N : Ω → ℝ → ℝ := fun ω t => yOfP (P.belief ω t)
  have hN_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) 1, |N ω t| ≤ C :=
    ⟨100, by norm_num, fun ω t ht => invA_coord_bdd_of_law P ⟨ht.1, le_of_lt ht.2⟩ 0 ω⟩
  have hN_adapted : ∀ t ∈ Set.Ico (0 : ℝ) 1, Measurable[P.filtration t] (fun ω => N ω t) :=
    fun t ht => invA_coord_adapted_of_law P ⟨ht.1, le_of_lt ht.2⟩ 0
  have hN_cont : ∀ᵐ ω ∂P.μ, ContinuousOn (N ω) (Set.Ico (0 : ℝ) 1) :=
    y_continuousOn_Ico_ae P hmem_pt
  have hN_zero : ∀ᵐ ω ∂P.μ, N ω 0 = 0 :=
    y_zero_ae_of_curve P (hmem_pt 0 ⟨le_rfl, by norm_num⟩)
  have hN_mart : ∀ s t, 0 ≤ s → s ≤ t → t < 1 → ∀ S,
      MeasurableSet[P.filtration s] S →
        (∫ ω in S, N ω t ∂P.μ) = ∫ ω in S, N ω s ∂P.μ := by
    intro s t hs0 hst ht1 S hS
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, le_of_lt (lt_of_le_of_lt hst ht1)⟩
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hst, le_of_lt ht1⟩
    have h0 := coord_martingale_of_law P hs0 hst (le_of_lt ht1) 0 hS
    rw [integral_sub (invA_coord_integrable_of_law P htI 0).integrableOn
      (invA_coord_integrable_of_law P hsI 0).integrableOn] at h0
    change ∫ ω in S, invA_coord (P.belief ω t) 0 ∂P.μ =
      ∫ ω in S, invA_coord (P.belief ω s) 0 ∂P.μ
    linarith
  -- Orthogonality of p_0 and N on [0, 1/2]
  have horth := hpd N hN_bdd hN_adapted hN_cont hN_zero hN_mart
    ⟨0, by omega⟩ 0 (1 / 2) le_rfl (by norm_num) (by norm_num) Set.univ MeasurableSet.univ
  simp only [setIntegral_univ] at horth
  have hrhs_zero : ∫ ω, P.belief ω 0 ⟨0, by omega⟩ * N ω 0 ∂P.μ = 0 := by
    have hae : (fun ω => P.belief ω 0 ⟨0, by omega⟩ * N ω 0) =ᵐ[P.μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hN_zero] with ω hω
      simp [hω]
    rw [integral_congr_ae hae, integral_zero]
  rw [hrhs_zero] at horth
  -- Deduce E[N(1/2)^2] = 0
  have hhI : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hNh_int : Integrable (fun ω => N ω (1 / 2)) P.μ :=
    invA_coord_integrable_of_law P hhI 0
  have hNh_mean : ∫ ω, N ω (1 / 2) ∂P.μ = 0 := by
    have hm := hN_mart 0 (1 / 2) le_rfl (by norm_num) (by norm_num) Set.univ MeasurableSet.univ
    simp only [setIntegral_univ] at hm
    rw [hm, integral_congr_ae hN_zero, integral_zero]
  have hNh2_int : Integrable (fun ω => (N ω (1 / 2)) ^ 2) P.μ := by
    have hmeas : Measurable (fun ω => N ω (1 / 2)) :=
      (invA_coord_adapted_of_law P hhI 0).mono (P.filtration_le (1 / 2)) le_rfl
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (100 ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbdd := abs_le.mp (invA_coord_bdd_of_law P hhI 0 ω)
    change (invA_coord (P.belief ω (1 / 2)) 0) ^ 2 ≤ 100 ^ 2
    nlinarith
  have hrew : (fun ω => P.belief ω (1 / 2) ⟨0, by omega⟩ * N ω (1 / 2)) =
      (fun ω => (1 / 5 : ℝ) * N ω (1 / 2) + (1 / 100 : ℝ) * (N ω (1 / 2)) ^ 2) := by
    funext ω
    change P.belief ω (1 / 2) 0 * (100 * (P.belief ω (1 / 2) 0 - 1 / 5)) =
      1 / 5 * (100 * (P.belief ω (1 / 2) 0 - 1 / 5)) +
      1 / 100 * (100 * (P.belief ω (1 / 2) 0 - 1 / 5)) ^ 2
    ring
  rw [hrew, integral_add (hNh_int.const_mul _) (hNh2_int.const_mul _),
    integral_const_mul, integral_const_mul, hNh_mean] at horth
  have hNh2_zero : ∫ ω, (N ω (1 / 2)) ^ 2 ∂P.μ = 0 := by linarith
  have hNh_ae_zero : ∀ᵐ ω ∂P.μ, N ω (1 / 2) = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hNh2_int).mp
      hNh2_zero
    filter_upwards [hae] with ω hω
    exact sq_eq_zero_iff.mp hω
  -- At t = 1/2, N = 0 implies point is live, so x_1 = -1/2 a.s.
  have hx1_ae : ∀ᵐ ω ∂P.μ, invA_coord (P.belief ω (1 / 2)) 1 = -(1 / 2 : ℝ) := by
    filter_upwards [hmem_pt (1 / 2) ⟨by norm_num, by norm_num⟩, hNh_ae_zero] with ω ⟨z, hz, hAz⟩ hN0
    obtain ⟨yy, rr, _, _, _, hcase, rfl⟩ := (FSet_mem_iff_exists_yr (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hz
    have hyy0 : yy = 0 := by
      have : yOfP (P.belief ω (1 / 2)) = yy := by rw [← hAz, yOfP_A_g]
      exact this.symm.trans hN0
    have hrr : rr = 1 / 2 := by
      rcases hcase with rfl | habs
      · rfl
      · rw [hyy0] at habs; norm_num at habs
    subst hyy0; subst hrr
    rw [← hAz]
    simp [invA_coord, A, g]
  have hx1_mean_neg : ∫ ω, invA_coord (P.belief ω (1 / 2)) 1 ∂P.μ = -(1 / 2 : ℝ) := by
    rw [integral_congr_ae hx1_ae]
    simp
  -- Contradiction with martingale property of coordinate 1 from s = -1 to t = 1/2
  have hx1_mean_zero : ∫ ω, invA_coord (P.belief ω (1 / 2)) 1 ∂P.μ = 0 := by
    have hmart := P.martingale (-1) (1 / 2) (by norm_num) (by norm_num) ⟨1, by omega⟩
      Set.univ MeasurableSet.univ
    have hprior : ∀ ω, P.belief ω (-1) ⟨1, by omega⟩ = 1 / 5 := fun ω => by
      have := P.prior_before_zero ω (-1) (by norm_num)
      rw [this]; simp [p0, A, g]
    have hp1_mean : ∫ ω, P.belief ω (1 / 2) ⟨1, by omega⟩ ∂P.μ = 1 / 5 := by
      have h := hmart
      simp only [setIntegral_univ] at h
      rw [h, integral_congr_ae (ae_of_all _ hprior)]
      simp
    change ∫ ω, 100 * (P.belief ω (1 / 2) ⟨1, by omega⟩ - 1 / 5) ∂P.μ = 0
    rw [integral_const_mul,
      integral_sub (P.belief_integrable (1 / 2) hhI ⟨1, by omega⟩) (integrable_const _),
      hp1_mean]
    simp
  linarith

/-! ## Part (6): The game: compactness, continuity, Isaacs' condition, and `H` as min-max -/

lemma simplex_subset_V {p : Vec5} (hp : InSimplex p) : p ∈ V :=
  sqNorm5_le_one_of_inSimplex hp

lemma V_isCompact : IsCompact V := by
  have hsub : V ⊆ Set.univ.pi fun _ : Fin 5 => Set.Icc (-1 : ℝ) 1 := by
    intro v hv i _
    have hsq : (v i) ^ 2 ≤ 1 := by
      calc (v i) ^ 2 ≤ ∑ j : Fin 5, (v j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        _ ≤ 1 := hv
    exact ⟨by nlinarith, by nlinarith⟩
  have hclosed : IsClosed V :=
    isClosed_le (by unfold sqNorm5; fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma payoff_continuousOn (i : Fin 5) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) × Vec5 => payoff i q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ U ×ˢ Set.univ) := by
  have hf_comp : ContinuousOn (fun q : ℝ × (ℝ × ℝ) × Vec5 => f q.1 q.2.1)
      (Set.univ ×ˢ U ×ˢ Set.univ) :=
    f_continuousOn.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun q hq => ⟨trivial, hq.2.1⟩)
  have hf_i : ContinuousOn (fun q : ℝ × (ℝ × ℝ) × Vec5 => f q.1 q.2.1 i)
      (Set.univ ×ˢ U ×ˢ Set.univ) :=
    (continuous_apply i).comp_continuousOn hf_comp
  have hf_sq : ContinuousOn (fun q : ℝ × (ℝ × ℝ) × Vec5 => sqNorm5 (f q.1 q.2.1))
      (Set.univ ×ˢ U ×ˢ Set.univ) :=
    (show Continuous sqNorm5 by unfold sqNorm5; fun_prop).comp_continuousOn hf_comp
  have hv_i : ContinuousOn (fun q : ℝ × (ℝ × ℝ) × Vec5 => q.2.2 i)
      (Set.univ ×ˢ U ×ˢ Set.univ) :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousOn
  have hv_sq : ContinuousOn (fun q : ℝ × (ℝ × ℝ) × Vec5 => sqNorm5 q.2.2)
      (Set.univ ×ˢ U ×ˢ Set.univ) :=
    ((show Continuous sqNorm5 by unfold sqNorm5; fun_prop).comp
      (continuous_snd.comp continuous_snd)).continuousOn
  unfold payoff
  exact (((hv_i.const_mul 2).sub hv_sq).sub (hf_i.const_mul 2)).add hf_sq

def weightedPayoffA (p : Vec5) (t : ℝ) (u : ℝ × ℝ) (v : Vec5) : ℝ :=
  ∑ i : Fin 5, p i * payoff i t u v

lemma weightedPayoffA_separates {p : Vec5} (hsum : ∑ i : Fin 5, p i = 1)
    (t : ℝ) (u : ℝ × ℝ) (v : Vec5) :
    weightedPayoffA p t u v =
      (2 * dot5 p v - sqNorm5 v) + (distSq5 p (f t u) - sqNorm5 p) := by
  unfold weightedPayoffA payoff dot5 sqNorm5 distSq5
  have h1 : ∑ i : Fin 5, p i * (2 * v i - ∑ j, v j ^ 2 - 2 * f t u i + ∑ j, f t u j ^ 2) =
      2 * ∑ i, p i * v i - (∑ i, p i) * (∑ j, v j ^ 2) -
      2 * ∑ i, p i * f t u i + (∑ i, p i) * (∑ j, f t u j ^ 2) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_comm
  rw [h1, hsum, one_mul, one_mul]
  have h2 : ∑ i : Fin 5, (p i - f t u i) ^ 2 =
      ∑ i, p i ^ 2 - 2 * ∑ i, p i * f t u i + ∑ i, f t u i ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  ring

lemma v_term_le_sqNorm5 (p v : Vec5) : 2 * dot5 p v - sqNorm5 v ≤ sqNorm5 p := by
  have hdiff : sqNorm5 p - (2 * dot5 p v - sqNorm5 v) = distSq5 p v := by
    unfold sqNorm5 dot5 distSq5
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  linarith [distSq5_nonneg p v]

lemma v_term_at_self (p : Vec5) : 2 * dot5 p p - sqNorm5 p = sqNorm5 p := by
  unfold sqNorm5 dot5
  have : ∑ i : Fin 5, p i * p i = ∑ i : Fin 5, p i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

lemma saddle_implies_min_max {α β : Type*} {U' : Set α} {V' : Set β}
    {φ : α → β → ℝ} {u₀ : α} {v₀ : β} {val : ℝ}
    (hu₀ : u₀ ∈ U') (hv₀ : v₀ ∈ V')
    (hmin : ∀ u ∈ U', val ≤ φ u v₀)
    (hmax : ∀ v ∈ V', φ u₀ v ≤ val)
    (hbdd_above : ∀ u ∈ U', BddAbove (φ u '' V'))
    (hbdd_below : ∀ v ∈ V', BddBelow ((fun u => φ u v) '' U')) :
    IsLeast ((fun u => sSup (φ u '' V')) '' U') val ∧
      IsGreatest ((fun v => sInf ((fun u => φ u v) '' U')) '' V') val := by
  have hval_eq : φ u₀ v₀ = val := le_antisymm (hmax v₀ hv₀) (hmin u₀ hu₀)
  constructor
  · refine ⟨⟨u₀, hu₀, ?_⟩, ?_⟩
    · apply le_antisymm
      · exact csSup_le ⟨φ u₀ v₀, v₀, hv₀, rfl⟩ fun _ ⟨v, hv, hfv⟩ => hfv ▸ hmax v hv
      · exact hval_eq ▸ le_csSup (hbdd_above u₀ hu₀) ⟨v₀, hv₀, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact le_trans (hmin u hu) (le_csSup (hbdd_above u hu) ⟨v₀, hv₀, rfl⟩)
  · refine ⟨⟨v₀, hv₀, ?_⟩, ?_⟩
    · apply le_antisymm
      · exact hval_eq ▸ csInf_le (hbdd_below v₀ hv₀) ⟨u₀, hu₀, rfl⟩
      · exact le_csInf ⟨φ u₀ v₀, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, hfu⟩ => hfu ▸ hmin u hu
    · rintro _ ⟨v, hv, rfl⟩
      exact le_trans (csInf_le (hbdd_below v hv) ⟨u₀, hu₀, rfl⟩) (hmax v hv)

/-- Isaacs' condition holds and `H(t, p) = min_u max_v = max_v min_u`. -/
theorem game_isaacs_equality (t : ℝ) {p : Vec5} (hp : InSimplex p) :
    IsLeast ((fun u => sSup (weightedPayoffA p t u '' V)) '' U) (H t p) ∧
    IsGreatest ((fun v => sInf ((fun u => weightedPayoffA p t u v) '' U)) '' V) (H t p) := by
  obtain ⟨u₀, hu₀, hH_eq⟩ := H_exists_minimizer t p
  have hpV : p ∈ V := simplex_subset_V hp
  refine saddle_implies_min_max hu₀ hpV ?_ ?_ ?_ ?_
  · intro u hu
    rw [weightedPayoffA_separates hp.2, v_term_at_self]
    linarith [H_le_distSq5 t p hu]
  · intro v _
    rw [weightedPayoffA_separates hp.2, hH_eq]
    linarith [v_term_le_sqNorm5 p v]
  · intro u _
    have hcont : Continuous (fun v : Vec5 => weightedPayoffA p t u v) := by
      unfold weightedPayoffA payoff sqNorm5
      fun_prop
    exact (V_isCompact.image hcont).bddAbove
  · intro v _
    have hcont : ContinuousOn (fun u : ℝ × ℝ => weightedPayoffA p t u v) U := by
      have heq : (fun u : ℝ × ℝ => weightedPayoffA p t u v) =
          (fun u => (2 * dot5 p v - sqNorm5 v) + (distSq5 p (f t u) - sqNorm5 p)) := by
        funext u; exact weightedPayoffA_separates hp.2 t u v
      rw [heq]
      exact continuousOn_const.add
        (((distSq5_continuous p).comp_continuousOn (f_continuousOn_U t)).sub continuousOn_const)
    exact (U_isCompact.image_of_continuousOn hcont).bddBelow

/-! ## Part (7): Main theorem (with infimum 0 as hypothesis until Walk.lean is merged)

Existence of an optimal martingale measure is cited from Cardaliaguet & Rainer (2009),
equality (0.4), where the minimum over `M(t_0, p_0)` is attained (or directly by
stopped Brownian motion `g(B_{t ∧ τ}, t ∧ τ)` with jump to the vertices at `t = 1`).
-/

theorem no_optimal_purely_discontinuous_of_inf_zero
    (hinf : ∀ ε : ℝ, 0 < ε →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : PaperMartingaleLawA Ω), lawCost Q < ε)
    {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω)
    (hopt : IsOptimal P) :
    ¬ IsPurelyDiscontinuous P := by
  have hcost : lawCost P = 0 := by
    apply le_antisymm _ (every_law_has_nonneg_cost P)
    by_contra hpos
    push Not at hpos
    obtain ⟨Ω', m', Q, hQ⟩ := hinf (lawCost P) hpos
    exact not_lt_of_ge (@hopt Ω' m' Q) hQ
  exact no_cost_zero_purely_discontinuous P hcost

/-! ## Step law and Hermite moment identities -/

def stepH (m : ℕ) : ℝ := 1 / (3 * (m : ℝ) ^ 2)

def stepW (c : Fin 3) : ℝ :=
  if c = 0 then 1 / 6 else if c = 1 then 2 / 3 else 1 / 6

def stepD (m : ℕ) (c : Fin 3) : ℝ :=
  if c = 0 then -1 / (m : ℝ) else if c = 1 then 0 else 1 / (m : ℝ)

def stepZ (c : Fin 3) : ℤ :=
  if c = 0 then -1 else if c = 1 then 0 else 1

lemma stepW_nonneg (c : Fin 3) : 0 ≤ stepW c := by
  fin_cases c <;> norm_num [stepW]

lemma stepW_sum : ∑ c : Fin 3, stepW c = 1 := by
  norm_num [Fin.sum_univ_three, stepW]

lemma stepD_eq_stepZ_div (m : ℕ) (c : Fin 3) :
    stepD m c = (stepZ c : ℝ) / (m : ℝ) := by
  fin_cases c <;> simp [stepD, stepZ]

lemma step_moment_1 (m : ℕ) : ∑ c : Fin 3, stepW c * stepD m c = 0 := by
  simp [Fin.sum_univ_three, stepW, stepD]; ring

lemma step_moment_2 (m : ℕ) (hm : 1 ≤ m) :
    ∑ c : Fin 3, stepW c * (stepD m c) ^ 2 = stepH m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Fin.sum_univ_three, stepW, stepD, stepH]
  field_simp [hm0]; ring

lemma step_moment_3 (m : ℕ) :
    ∑ c : Fin 3, stepW c * (stepD m c) ^ 3 = 0 := by
  simp [Fin.sum_univ_three, stepW, stepD]; ring

lemma step_moment_4 (m : ℕ) (hm : 1 ≤ m) :
    ∑ c : Fin 3, stepW c * (stepD m c) ^ 4 = 3 * (stepH m) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Fin.sum_univ_three, stepW, stepD, stepH]
  field_simp [hm0]; ring

/-- All four Hermite coordinates are one-step martingales under `stepW`. -/
theorem hermite_step_martingale (m : ℕ) (hm : 1 ≤ m) (y r : ℝ) (j : Fin 4) :
    ∑ c : Fin 3, stepW c * g (y + stepD m c) (r + stepH m) j = g y r j := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  fin_cases j <;>
    simp [Fin.sum_univ_three, stepW, stepD, stepH, g] <;>
    field_simp [hm0] <;> ring

/-- All four Hermite coordinates after the affine embedding `A` are one-step martingales. -/
theorem A_hermite_step_martingale (m : ℕ) (hm : 1 ≤ m) (y r : ℝ) (i : Fin 5) :
    ∑ c : Fin 3, stepW c * A (g (y + stepD m c) (r + stepH m)) i = A (g y r) i := by
  fin_cases i
  · have h0 := hermite_step_martingale m hm y r 0
    simp [A, Fin.sum_univ_three, stepW] at h0 ⊢
    linarith
  · have h1 := hermite_step_martingale m hm y r 1
    simp [A, Fin.sum_univ_three, stepW] at h1 ⊢
    linarith
  · have h2 := hermite_step_martingale m hm y r 2
    simp [A, Fin.sum_univ_three, stepW] at h2 ⊢
    linarith
  · have h3 := hermite_step_martingale m hm y r 3
    simp [A, Fin.sum_univ_three, stepW] at h3 ⊢
    linarith
  · have h0 := hermite_step_martingale m hm y r 0
    have h1 := hermite_step_martingale m hm y r 1
    have h2 := hermite_step_martingale m hm y r 2
    have h3 := hermite_step_martingale m hm y r 3
    simp [A, Fin.sum_univ_three, Fin.sum_univ_four, stepW] at h0 h1 h2 h3 ⊢
    linarith

/-! ## Stopped random walk on `Ω_m = Fin (3 * m²) → Fin 3` -/

def numSteps (m : ℕ) : ℕ := 3 * m ^ 2

abbrev WalkPaths (m : ℕ) : Type := Fin (numSteps m) → Fin 3

/-- Integer-valued stopped walk state `Z_k`, satisfying `|Z_k| ≤ m`. -/
def walkZ (m : ℕ) (ω : WalkPaths m) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    if h : k < numSteps m then
      if |walkZ m ω k| = (m : ℤ) then walkZ m ω k
      else walkZ m ω k + stepZ (ω ⟨k, h⟩)
    else walkZ m ω k

/-- Clock state `R_k`, advancing by `stepH m` only while live. -/
def walkR (m : ℕ) (ω : WalkPaths m) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if _ : k < numSteps m then
      if |walkZ m ω k| = (m : ℤ) then walkR m ω k
      else walkR m ω k + stepH m
    else walkR m ω k

/-- Real-valued stopped walk state `Y_k = Z_k / m`. -/
def walkY (m : ℕ) (ω : WalkPaths m) (k : ℕ) : ℝ :=
  (walkZ m ω k : ℝ) / (m : ℝ)

lemma walkZ_abs_le (m : ℕ) (ω : WalkPaths m) (k : ℕ) :
    |walkZ m ω k| ≤ (m : ℤ) := by
  induction k with
  | zero => simp [walkZ]
  | succ k ih =>
    unfold walkZ
    split_ifs with h hstop
    · exact ih
    · have hlt : |walkZ m ω k| < (m : ℤ) := lt_of_le_of_ne ih hstop
      have hstep : |stepZ (ω ⟨k, h⟩)| ≤ 1 := by
        generalize ω ⟨k, h⟩ = c
        fin_cases c <;> decide
      have hle : |walkZ m ω k + stepZ (ω ⟨k, h⟩)| ≤ |walkZ m ω k| + |stepZ (ω ⟨k, h⟩)| :=
        abs_add_le _ _
      omega
    · exact ih

lemma walkY_abs_le_one (m : ℕ) (hm : 1 ≤ m) (ω : WalkPaths m) (k : ℕ) :
    |walkY m ω k| ≤ 1 := by
  unfold walkY
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [abs_div, abs_of_pos hm_pos, div_le_one hm_pos]
  exact_mod_cast walkZ_abs_le m ω k

lemma walkR_bounds (m : ℕ) (hm : 1 ≤ m) (ω : WalkPaths m) (k : ℕ) :
    0 ≤ walkR m ω k ∧ walkR m ω k ≤ (k : ℝ) * stepH m := by
  have hh_nn : 0 ≤ stepH m := by unfold stepH; positivity
  induction k with
  | zero => simp [walkR]
  | succ k ih =>
    unfold walkR
    split_ifs with h hstop
    · exact ⟨ih.1, by push_cast; linarith [ih.2]⟩
    · exact ⟨by linarith [ih.1], by push_cast; linarith [ih.2]⟩
    · exact ⟨ih.1, by push_cast; linarith [ih.2]⟩

lemma walkR_le_one (m : ℕ) (hm : 1 ≤ m) (ω : WalkPaths m) {k : ℕ} (hk : k ≤ numSteps m) :
    walkR m ω k ≤ 1 := by
  have h1 := (walkR_bounds m hm ω k).2
  have hk' : (k : ℝ) ≤ (numSteps m : ℝ) := by exact_mod_cast hk
  have hh_nn : 0 ≤ stepH m := by unfold stepH; positivity
  have hprod : (numSteps m : ℝ) * stepH m = 1 := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold numSteps stepH
    push_cast
    field_simp [hm0]
  exact h1.trans (le_trans (mul_le_mul_of_nonneg_right hk' hh_nn) hprod.le)

lemma walk_live_or_frozen (m : ℕ) (ω : WalkPaths m) {k : ℕ} (hk : k ≤ numSteps m) :
    walkR m ω k = (k : ℝ) * stepH m ∨ |walkZ m ω k| = (m : ℤ) := by
  induction k with
  | zero => left; simp [walkR]
  | succ k ih =>
    have hk_lt : k < numSteps m := by omega
    rcases ih (by omega) with hlive | hfrozen
    · by_cases hstop : |walkZ m ω k| = (m : ℤ)
      · right; simp [walkZ, hk_lt, hstop]
      · left; simp [walkR, hk_lt, hstop, hlive]; push_cast; ring
    · right; simp [walkZ, hk_lt, hfrozen]

lemma walk_belief_in_simplex (m : ℕ) (hm : 1 ≤ m) (ω : WalkPaths m) {k : ℕ} (hk : k ≤ numSteps m) :
    InSimplex (A (g (walkY m ω k) (walkR m ω k))) :=
  A_g_in_simplex (walkY_abs_le_one m hm ω k)
    (walkR_bounds m hm ω k).1 (walkR_le_one m hm ω hk)

lemma walkZ_depends_only_on_prefix (m : ℕ) {ω₁ ω₂ : WalkPaths m} {k : ℕ}
    (hpref : ∀ j : Fin (numSteps m), j.val < k → ω₁ j = ω₂ j) :
    walkZ m ω₁ k = walkZ m ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih fun j hj => hpref j (by omega)
    by_cases h : k < numSteps m
    · have hk_eq : ω₁ ⟨k, h⟩ = ω₂ ⟨k, h⟩ := hpref ⟨k, h⟩ (Nat.lt_succ_self k)
      simp [walkZ, h, hprev, hk_eq]
    · simp [walkZ, h, hprev]

lemma walkR_depends_only_on_prefix (m : ℕ) {ω₁ ω₂ : WalkPaths m} {k : ℕ}
    (hpref : ∀ j : Fin (numSteps m), j.val < k → ω₁ j = ω₂ j) :
    walkR m ω₁ k = walkR m ω₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hZ := walkZ_depends_only_on_prefix m (k := k) fun j hj => hpref j (by omega)
    have hR := ih fun j hj => hpref j (by omega)
    unfold walkR
    simp only [hZ, hR]

/-! ## Product weights and discrete martingale property -/

def walkW (m : ℕ) (ω : WalkPaths m) : ℝ :=
  ∏ j : Fin (numSteps m), stepW (ω j)

lemma walkW_nonneg (m : ℕ) (ω : WalkPaths m) : 0 ≤ walkW m ω :=
  Finset.prod_nonneg fun j _ => stepW_nonneg (ω j)

lemma walkW_sum_one (m : ℕ) : ∑ ω : WalkPaths m, walkW m ω = 1 := by
  unfold walkW
  rw [← Fintype.prod_sum (fun (_ : Fin (numSteps m)) c => stepW c)]
  simp [stepW_sum]

/-- Factor out coordinate `k` from a weighted sum over `WalkPaths m`. -/
lemma sum_walkW_split (m : ℕ) (k : Fin (numSteps m)) (F : WalkPaths m → ℝ) :
    ∑ ω : WalkPaths m, walkW m ω * F ω =
      ∑ ω : WalkPaths m, walkW m ω *
        (∑ c : Fin 3, stepW c * F (Function.update ω k c)) := by
  let e := Equiv.piSplitAt k (fun _ : Fin (numSteps m) => Fin 3)
  let restW : ({j : Fin (numSteps m) // j ≠ k} → Fin 3) → ℝ :=
    fun r => ∏ j : {j : Fin (numSteps m) // j ≠ k}, stepW (r j)
  have hwalkW_eq : ∀ ω : WalkPaths m, walkW m ω = stepW (ω k) * restW (fun j => ω j.1) := by
    intro ω
    unfold walkW restW
    rw [← Finset.mul_prod_erase Finset.univ (fun j => stepW (ω j)) (Finset.mem_univ k)]
    congr 1
    refine (Finset.prod_bij (fun (j : {j : Fin (numSteps m) // j ≠ k}) _ => j.1)
      (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have hupdate_symm : ∀ (c : Fin 3) (r : {j : Fin (numSteps m) // j ≠ k} → Fin 3) (c' : Fin 3),
      Function.update (e.symm (c, r)) k c' = e.symm (c', r) := by
    intro c r c'
    funext j
    by_cases hj : j = k
    · subst hj; simp [e]
    · simp [e, Function.update_of_ne hj, hj]
  have hLHS : ∑ ω : WalkPaths m, walkW m ω * F ω =
      ∑ r, restW r * ∑ c : Fin 3, stepW c * F (e.symm (c, r)) := by
    rw [← Fintype.sum_equiv e.symm (fun p => walkW m (e.symm p) * F (e.symm p))
      (fun ω => walkW m ω * F ω) (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have he := hwalkW_eq (e.symm (c, r))
    have hk_val : e.symm (c, r) k = c := by simp [e]
    have hr_val : (fun j : {j : Fin (numSteps m) // j ≠ k} => e.symm (c, r) j.1) = r := by
      funext j; simp [e, j.2]
    rw [he, hk_val, hr_val]; ring
  have hRHS : ∑ ω : WalkPaths m, walkW m ω *
      (∑ c : Fin 3, stepW c * F (Function.update ω k c)) =
      ∑ r, restW r * ∑ c : Fin 3, stepW c * F (e.symm (c, r)) := by
    rw [← Fintype.sum_equiv e.symm
      (fun p => walkW m (e.symm p) * ∑ c : Fin 3, stepW c * F (Function.update (e.symm p) k c))
      (fun ω => walkW m ω * ∑ c : Fin 3, stepW c * F (Function.update ω k c))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner : ∀ c₀ : Fin 3,
        walkW m (e.symm (c₀, r)) * ∑ c : Fin 3, stepW c * F (Function.update (e.symm (c₀, r)) k c) =
        stepW c₀ * (restW r * ∑ c : Fin 3, stepW c * F (e.symm (c, r))) := by
      intro c₀
      have he := hwalkW_eq (e.symm (c₀, r))
      have hk_val : e.symm (c₀, r) k = c₀ := by simp [e]
      have hr_val : (fun j : {j : Fin (numSteps m) // j ≠ k} => e.symm (c₀, r) j.1) = r := by
        funext j; simp [e, j.2]
      rw [he, hk_val, hr_val]
      simp_rw [hupdate_symm c₀ r]
      ring
    simp_rw [hinner, ← Finset.sum_mul, stepW_sum, one_mul]
  rw [hLHS, hRHS]

/-- One-step martingale property of `A (g (walkY m ω k) (walkR m ω k))` on any prefix set. -/
theorem walk_one_step_martingale (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : k < numSteps m)
    (i : Fin 5) (S : Set (WalkPaths m))
    (hS : ∀ ω₁ ω₂ : WalkPaths m, (∀ j : Fin (numSteps m), j.val < k → ω₁ j = ω₂ j) →
      (ω₁ ∈ S ↔ ω₂ ∈ S)) :
    ∑ ω : WalkPaths m, S.indicator (fun ω => walkW m ω * A (g (walkY m ω (k + 1)) (walkR m ω (k + 1))) i) ω =
    ∑ ω : WalkPaths m, S.indicator (fun ω => walkW m ω * A (g (walkY m ω k) (walkR m ω k)) i) ω := by
  let F : WalkPaths m → ℝ :=
    fun ω => S.indicator (fun ω => A (g (walkY m ω (k + 1)) (walkR m ω (k + 1))) i) ω
  have hLHS : ∑ ω : WalkPaths m,
      S.indicator (fun ω => walkW m ω * A (g (walkY m ω (k + 1)) (walkR m ω (k + 1))) i) ω =
      ∑ ω : WalkPaths m, walkW m ω * F ω := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ S <;> simp [F, Set.indicator, hω]
  rw [hLHS, sum_walkW_split m ⟨k, hk⟩ F]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hupd_pref : ∀ (c : Fin 3) (j : Fin (numSteps m)), j.val < k →
      Function.update ω ⟨k, hk⟩ c j = ω j := by
    intro c j hj
    exact Function.update_of_ne (fun heq => by have := congr_arg Fin.val heq; simp at this; omega) _ _
  by_cases hω : ω ∈ S
  · have hmem : ∀ c : Fin 3, Function.update ω ⟨k, hk⟩ c ∈ S := fun c =>
      (hS _ ω (hupd_pref c)).mpr hω
    simp only [F, Set.indicator_of_mem hω]
    have hinner : ∑ c : Fin 3, stepW c *
        S.indicator (fun ω => A (g (walkY m ω (k + 1)) (walkR m ω (k + 1))) i) (Function.update ω ⟨k, hk⟩ c) =
        A (g (walkY m ω k) (walkR m ω k)) i := by
      simp_rw [Set.indicator_of_mem (hmem _)]
      have hZk : ∀ c : Fin 3, walkZ m (Function.update ω ⟨k, hk⟩ c) k = walkZ m ω k := fun c =>
        walkZ_depends_only_on_prefix m (hupd_pref c)
      have hRk : ∀ c : Fin 3, walkR m (Function.update ω ⟨k, hk⟩ c) k = walkR m ω k := fun c =>
        walkR_depends_only_on_prefix m (hupd_pref c)
      by_cases hstop : |walkZ m ω k| = (m : ℤ)
      · have hstep : ∀ c : Fin 3,
            walkY m (Function.update ω ⟨k, hk⟩ c) (k + 1) = walkY m ω k ∧
            walkR m (Function.update ω ⟨k, hk⟩ c) (k + 1) = walkR m ω k := by
          intro c
          constructor
          · simp [walkY, walkZ, hk, hZk c, hstop]
          · simp [walkR, hk, hZk c, hRk c, hstop]
        simp_rw [fun c => (hstep c).1, fun c => (hstep c).2, ← Finset.sum_mul, stepW_sum, one_mul]
      · have hstep : ∀ c : Fin 3,
            walkY m (Function.update ω ⟨k, hk⟩ c) (k + 1) = walkY m ω k + stepD m c ∧
            walkR m (Function.update ω ⟨k, hk⟩ c) (k + 1) = walkR m ω k + stepH m := by
          intro c
          constructor
          · simp [walkY, walkZ, hk, hZk c, hstop, stepD_eq_stepZ_div, add_div]
          · simp [walkR, hk, hZk c, hRk c, hstop]
        simp_rw [fun c => (hstep c).1, fun c => (hstep c).2]
        exact A_hermite_step_martingale m hm (walkY m ω k) (walkR m ω k) i
    rw [hinner]
  · have hnot : ∀ c : Fin 3, Function.update ω ⟨k, hk⟩ c ∉ S := fun c hc =>
      hω ((hS _ ω (hupd_pref c)).mp hc)
    simp [F, hω, hnot]

/-- Multi-step martingale property from `k₁` to `k₂` on any `k₁`-prefix set. -/
theorem walk_multi_step_martingale (m : ℕ) (hm : 1 ≤ m) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ numSteps m)
    (i : Fin 5) (S : Set (WalkPaths m))
    (hS : ∀ ω₁ ω₂ : WalkPaths m, (∀ j : Fin (numSteps m), j.val < k₁ → ω₁ j = ω₂ j) →
      (ω₁ ∈ S ↔ ω₂ ∈ S)) :
    ∑ ω : WalkPaths m, S.indicator (fun ω => walkW m ω * A (g (walkY m ω k₂) (walkR m ω k₂)) i) ω =
    ∑ ω : WalkPaths m, S.indicator (fun ω => walkW m ω * A (g (walkY m ω k₁) (walkR m ω k₁)) i) ω := by
  induction k₂, h12 using Nat.le_induction with
  | base => rfl
  | succ k h1k ih =>
    have hstep := walk_one_step_martingale m hm (by omega : k < numSteps m) i S
      (fun ω₁ ω₂ hp => hS ω₁ ω₂ fun j hj => hp j (by omega))
    rw [hstep, ih (by omega)]

/-! ## Step time indexing and càdlàg paths -/

def stepIndex (m : ℕ) (t : ℝ) : ℕ :=
  Nat.floor ((numSteps m : ℝ) * t)

lemma stepIndex_lt_numSteps (m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    stepIndex m t < numSteps m := by
  unfold stepIndex
  have hn_pos : (0 : ℝ) < (numSteps m : ℝ) := by unfold numSteps; positivity
  exact Nat.floor_lt (by positivity) |>.mpr (by nlinarith)

lemma stepIndex_mono (m : ℕ) {s t : ℝ} (hst : s ≤ t) :
    stepIndex m s ≤ stepIndex m t := by
  unfold stepIndex
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))

lemma stepIndex_mul_stepH_le (m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) :
    (stepIndex m t : ℝ) * stepH m ≤ t := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfl : (stepIndex m t : ℝ) ≤ (numSteps m : ℝ) * t :=
    Nat.floor_le (by positivity)
  have hprod : (numSteps m : ℝ) * stepH m = 1 := by
    unfold numSteps stepH; push_cast; field_simp [hm0]
  have hh_nn : 0 ≤ stepH m := by unfold stepH; positivity
  calc (stepIndex m t : ℝ) * stepH m
      ≤ ((numSteps m : ℝ) * t) * stepH m := mul_le_mul_of_nonneg_right hfl hh_nn
    _ = ((numSteps m : ℝ) * stepH m) * t := by ring
    _ = t := by rw [hprod, one_mul]

lemma t_sub_stepIndex_mul_stepH_lt (m : ℕ) (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) :
    t - (stepIndex m t : ℝ) * stepH m < stepH m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt : (numSteps m : ℝ) * t < (stepIndex m t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hprod : (numSteps m : ℝ) * stepH m = 1 := by
    unfold numSteps stepH; push_cast; field_simp [hm0]
  have hh_pos : 0 < stepH m := by unfold stepH; positivity
  have := mul_lt_mul_of_pos_right hlt hh_pos
  have hleft : (numSteps m : ℝ) * t * stepH m = t := by
    calc (numSteps m : ℝ) * t * stepH m = ((numSteps m : ℝ) * stepH m) * t := by ring
      _ = t := by rw [hprod, one_mul]
  linarith

/-! ## Complete sample space `Ω_walk m = WalkPaths m × Fin 5` with terminal vertex jump -/

abbrev WalkSpace (m : ℕ) : Type := WalkPaths m × Fin 5

def vertex (i : Fin 5) : Vec5 := fun j => if j = i then 1 else 0

def walkTotalW (m : ℕ) (q : WalkSpace m) : ℝ :=
  walkW m q.1 * A (g (walkY m q.1 (numSteps m)) (walkR m q.1 (numSteps m))) q.2

def walkBelief (m : ℕ) (q : WalkSpace m) (t : ℝ) : Vec5 :=
  if t < 0 then p0
  else if t < 1 then A (g (walkY m q.1 (stepIndex m t)) (walkR m q.1 (stepIndex m t)))
  else vertex q.2

lemma walkTotalW_nonneg (m : ℕ) (hm : 1 ≤ m) (q : WalkSpace m) :
    0 ≤ walkTotalW m q :=
  mul_nonneg (walkW_nonneg m q.1) ((walk_belief_in_simplex m hm q.1 le_rfl).1 q.2)

lemma walkTotalW_sum_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ q : WalkSpace m, walkTotalW m q = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [walkTotalW, ← Finset.mul_sum, (walk_belief_in_simplex m hm _ le_rfl).2, mul_one]
  exact walkW_sum_one m

def walkμ (m : ℕ) : Measure (WalkSpace m) :=
  ∑ q : WalkSpace m, ENNReal.ofReal (walkTotalW m q) • Measure.dirac q

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (t : Finset β) (μ : β → Measure α) (s : Set α) :
    (∑ i ∈ t, μ i) s = ∑ i ∈ t, μ i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]

lemma walkμ_apply (m : ℕ) (s : Set (WalkSpace m)) :
    walkμ m s = ∑ q : WalkSpace m, s.indicator (fun q => ENNReal.ofReal (walkTotalW m q)) q := by
  rw [walkμ, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  by_cases hq : q ∈ s <;> simp [Set.indicator, hq]

lemma walkμ_isProb (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (walkμ m) := by
  refine ⟨?_⟩
  rw [walkμ_apply]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => walkTotalW_nonneg m hm q),
      walkTotalW_sum_one m hm, ENNReal.ofReal_one]

lemma integral_walkμ (m : ℕ) (hm : 1 ≤ m) (F : WalkSpace m → ℝ) :
    ∫ q, F q ∂(walkμ m) = ∑ q : WalkSpace m, walkTotalW m q * F q := by
  have : IsProbabilityMeasure (walkμ m) := walkμ_isProb m hm
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Measure.real, walkμ_apply]
  simp [Set.indicator_singleton, ENNReal.toReal_ofReal (walkTotalW_nonneg m hm q)]

lemma setIntegral_walkμ (m : ℕ) (hm : 1 ≤ m) (S : Set (WalkSpace m)) (F : WalkSpace m → ℝ) :
    ∫ q in S, F q ∂(walkμ m) = ∑ q : WalkSpace m, S.indicator (fun q => walkTotalW m q * F q) q := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := S)), integral_walkμ m hm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ S <;> simp [Set.indicator, hq]

/-! ## Natural filtration of `walkBelief` -/

def walkFiltration (m : ℕ) (s : ℝ) : MeasurableSpace (WalkSpace m) :=
  ⨆ (u : ℝ) (_ : u ≤ s), ⨆ i : Fin 5, MeasurableSpace.comap (fun q => walkBelief m q u i) inferInstance

lemma walkFiltration_mono (m : ℕ) : ∀ s t, s ≤ t → walkFiltration m s ≤ walkFiltration m t :=
  fun _ _ hst => iSup₂_le fun u hu => le_iSup₂_of_le u (le_trans hu hst) le_rfl

lemma walkFiltration_adapted (m : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 5, Measurable[walkFiltration m t] (fun q => walkBelief m q t i) := by
  intro t _ i
  have hle : MeasurableSpace.comap (fun q => walkBelief m q t i) inferInstance ≤ walkFiltration m t :=
    le_iSup₂_of_le t le_rfl
      (le_iSup (fun j : Fin 5 => MeasurableSpace.comap (fun q => walkBelief m q t j) inferInstance) i)
  exact (comap_measurable _).mono hle le_rfl

/-- Prefix map capturing coordinates `j < k` of `q.1`. -/
def prefixMap (m k : ℕ) (q : WalkSpace m) : Fin (numSteps m) → Option (Fin 3) :=
  fun j => if j.val < k then some (q.1 j) else none

lemma walkFiltration_le_prefix (m : ℕ) {s : ℝ} (hs1 : s < 1) :
    walkFiltration m s ≤ MeasurableSpace.comap (prefixMap m (stepIndex m s)) ⊤ := by
  refine iSup₂_le fun u hu => iSup_le fun i => ?_
  have hu1 : u < 1 := lt_of_le_of_lt hu hs1
  by_cases hu0 : u < 0
  · have heq : (fun q : WalkSpace m => walkBelief m q u i) = fun _ => p0 i := by
      funext q; simp [walkBelief, hu0]
    rw [heq]
    rintro A ⟨T, _, rfl⟩
    by_cases hp : p0 i ∈ T <;> simp [Set.preimage, hp]
  · have hku : stepIndex m u ≤ stepIndex m s := stepIndex_mono m hu
    let φ : (Fin (numSteps m) → Option (Fin 3)) → ℝ := fun o =>
      let ω : WalkPaths m := fun j => (o j).getD 0
      A (g (walkY m ω (stepIndex m u)) (walkR m ω (stepIndex m u))) i
    have hcomp : (fun q : WalkSpace m => walkBelief m q u i) = φ ∘ prefixMap m (stepIndex m s) := by
      funext q
      simp only [walkBelief, hu0, hu1, ite_false, ite_true, Function.comp_apply, φ]
      have hpref : ∀ j : Fin (numSteps m), j.val < stepIndex m u →
          ((prefixMap m (stepIndex m s) q j).getD 0) = q.1 j := by
        intro j hj
        have hjs : j.val < stepIndex m s := lt_of_lt_of_le hj hku
        simp [prefixMap, hjs]
      rw [show walkY m (fun j => (prefixMap m (stepIndex m s) q j).getD 0) (stepIndex m u) =
            walkY m q.1 (stepIndex m u) by
            unfold walkY; rw [walkZ_depends_only_on_prefix m hpref],
          walkR_depends_only_on_prefix m hpref]
    rw [hcomp]
    rintro B ⟨T, _, rfl⟩
    exact ⟨φ ⁻¹' T, trivial, rfl⟩

lemma walkFiltration_le_bot (m : ℕ) {s : ℝ} (hs0 : s < 0) :
    walkFiltration m s ≤ ⊥ := by
  refine iSup₂_le fun u hu => iSup_le fun i => ?_
  have heq : (fun q : WalkSpace m => walkBelief m q u i) = fun _ => p0 i := by
    funext q; simp [walkBelief, lt_of_le_of_lt hu hs0]
  rw [heq]
  rintro A ⟨T, _, rfl⟩
  by_cases hp : p0 i ∈ T <;> simp [Set.preimage, hp]

/-! ## Càdlàg property of `walkBelief` -/

lemma walkBelief_is_cadlag (m : ℕ) (hm : 1 ≤ m) (q : WalkSpace m) (i : Fin 5) :
    IsCadlag (fun t : ℝ => walkBelief m q t i) := by
  have hn_pos : (0 : ℝ) < (numSteps m : ℝ) := by unfold numSteps; positivity
  refine ⟨?_, ?_⟩
  · intro t
    by_cases ht0 : t < 0
    · have heq : (fun u => walkBelief m q u i) =ᶠ[nhdsWithin t (Set.Ioi t)] fun _ => p0 i := by
        filter_upwards [Icc_mem_nhdsGT (by linarith : t < t / 2)] with u hu
        simp [walkBelief, lt_of_le_of_lt hu.2 (by linarith : t / 2 < 0)]
      exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [walkBelief, ht0])
    · by_cases ht1 : t < 1
      · let k : ℕ := stepIndex m t
        have hlt_next : (numSteps m : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        let y : ℝ := min 1 (((k : ℝ) + 1) / (numSteps m : ℝ))
        have hty : t < y := lt_min ht1 (by rw [lt_div_iff₀ hn_pos]; linarith)
        have heq : (fun u => walkBelief m q u i) =ᶠ[nhdsWithin t (Set.Ioi t)]
            fun _ => A (g (walkY m q.1 k) (walkR m q.1 k)) i := by
          filter_upwards [Ico_mem_nhdsGT hty] with u hu
          have hu0 : ¬ u < 0 := not_lt_of_ge (le_trans (le_of_not_gt ht0) hu.1)
          have hu1 : u < 1 := lt_of_lt_of_le hu.2 (min_le_left _ _)
          have hku_le : k ≤ stepIndex m u := stepIndex_mono m hu.1
          have hku_ge : stepIndex m u ≤ k := by
            unfold stepIndex
            have hmul : (numSteps m : ℝ) * u < (k : ℝ) + 1 := by
              have hle : u < ((k : ℝ) + 1) / (numSteps m : ℝ) := lt_of_lt_of_le hu.2 (min_le_right _ _)
              rw [lt_div_iff₀ hn_pos] at hle; linarith
            exact Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _)
              (le_of_not_gt hu0))).mpr (by exact_mod_cast hmul))
          have hkeq : stepIndex m u = k := le_antisymm hku_ge hku_le
          simp [walkBelief, hu0, hu1, hkeq]
        exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [walkBelief, ht0, ht1, k])
      · have heq : (fun u => walkBelief m q u i) =ᶠ[nhdsWithin t (Set.Ioi t)]
            fun _ => vertex q.2 i := by
          filter_upwards [Icc_mem_nhdsGT (by linarith : t < t + 1)] with u hu
          have hu1 : ¬ u < 1 := not_lt_of_ge (le_trans (le_of_not_gt ht1) hu.1)
          have hu0 : ¬ u < 0 := not_lt_of_ge (le_trans (by norm_num) (le_of_not_gt hu1))
          simp [walkBelief, hu0, hu1]
        have ht0' : ¬ t < 0 := ht0
        exact continuousWithinAt_const.congr_of_eventuallyEq heq (by simp [walkBelief, ht0', ht1])
  · intro t
    by_cases ht0 : t ≤ 0
    · have heq : (fun u => walkBelief m q u i) =ᶠ[nhdsWithin t (Set.Iio t)] fun _ => p0 i := by
        filter_upwards [Ico_mem_nhdsLT (by linarith : t - 1 < t)] with u hu
        simp [walkBelief, lt_of_lt_of_le hu.2 ht0]
      exact ⟨p0 i, (Filter.tendsto_congr' heq).2 tendsto_const_nhds⟩
    · have ht0' : 0 < t := lt_of_not_ge ht0
      by_cases ht1 : t ≤ 1
      · let y : ℝ := (numSteps m : ℝ) * t
        have hy_pos : 0 < y := mul_pos hn_pos ht0'
        by_cases hint : ∃ k : ℕ, (k : ℝ) = y
        · rcases hint with ⟨k, hk⟩
          have hk_pos : 1 ≤ k := by
            by_contra h0
            push_neg at h0
            have : k = 0 := by omega
            subst this; simp at hk; linarith
          let lo : ℝ := max 0 (((k - 1 : ℕ) : ℝ) / (numSteps m : ℝ))
          have hlo_lt : lo < t := max_lt ht0' (by
            rw [div_lt_iff₀ hn_pos]
            have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
            linarith)
          have heq : (fun u => walkBelief m q u i) =ᶠ[nhdsWithin t (Set.Iio t)]
              fun _ => A (g (walkY m q.1 (k - 1)) (walkR m q.1 (k - 1))) i := by
            filter_upwards [Ico_mem_nhdsLT hlo_lt] with u hu
            have hu0 : ¬ u < 0 := not_lt_of_ge (le_trans (le_max_left _ _) hu.1)
            have hu1 : u < 1 := lt_of_lt_of_le hu.2 ht1
            have hfl_ge : k - 1 ≤ stepIndex m u := by
              unfold stepIndex
              refine Nat.le_floor ?_
              have : ((k - 1 : ℕ) : ℝ) / (numSteps m : ℝ) ≤ u := le_trans (le_max_right _ _) hu.1
              rw [div_le_iff₀ hn_pos] at this; linarith
            have hfl_lt : stepIndex m u < k := by
              unfold stepIndex
              refine (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (le_of_not_gt hu0))).mpr ?_
              rw [hk]
              exact mul_lt_mul_of_pos_left hu.2 hn_pos
            have hkeq : stepIndex m u = k - 1 := by omega
            simp [walkBelief, hu0, hu1, hkeq]
          exact ⟨A (g (walkY m q.1 (k - 1)) (walkR m q.1 (k - 1))) i,
            (Filter.tendsto_congr' heq).2 tendsto_const_nhds⟩
        · let k : ℕ := stepIndex m t
          have hlt_y : (k : ℝ) < y := lt_of_le_of_ne (Nat.floor_le (le_of_lt hy_pos)) fun h => hint ⟨k, h⟩
          have hlt_succ : y < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          let lo : ℝ := max 0 ((k : ℝ) / (numSteps m : ℝ))
          have hlo_lt : lo < t := max_lt ht0' (by rw [div_lt_iff₀ hn_pos]; linarith)
          have heq : (fun u => walkBelief m q u i) =ᶠ[nhdsWithin t (Set.Iio t)]
              fun _ => A (g (walkY m q.1 k) (walkR m q.1 k)) i := by
            filter_upwards [Ico_mem_nhdsLT hlo_lt] with u hu
            have hu0 : ¬ u < 0 := not_lt_of_ge (le_trans (le_max_left _ _) hu.1)
            have hu1 : u < 1 := lt_of_lt_of_le hu.2 ht1
            have hfl_ge : k ≤ stepIndex m u := by
              unfold stepIndex
              refine Nat.le_floor ?_
              have : (k : ℝ) / (numSteps m : ℝ) ≤ u := le_trans (le_max_right _ _) hu.1
              rw [div_le_iff₀ hn_pos] at this; linarith
            have hfl_le : stepIndex m u ≤ k := stepIndex_mono m (le_of_lt hu.2)
            have hkeq : stepIndex m u = k := le_antisymm hfl_le hfl_ge
            simp [walkBelief, hu0, hu1, hkeq]
          exact ⟨A (g (walkY m q.1 k) (walkR m q.1 k)) i,
            (Filter.tendsto_congr' heq).2 tendsto_const_nhds⟩
      · have heq : (fun u => walkBelief m q u i) =ᶠ[nhdsWithin t (Set.Iio t)]
            fun _ => vertex q.2 i := by
          filter_upwards [Ico_mem_nhdsLT (by linarith : (t + 1) / 2 < t)] with u hu
          have hu1 : ¬ u < 1 := not_lt_of_ge (le_trans (by linarith : (1 : ℝ) ≤ (t + 1) / 2) hu.1)
          have hu0 : ¬ u < 0 := not_lt_of_ge (le_trans (by norm_num) (le_of_not_gt hu1))
          simp [walkBelief, hu0, hu1]
        exact ⟨vertex q.2 i, (Filter.tendsto_congr' heq).2 tendsto_const_nhds⟩

/-! ## Martingale property of `walkLaw m` -/

lemma walk_martingale (m : ℕ) (hm : 1 ≤ m) :
    ∀ s t, s ≤ t → t ≤ 1 → ∀ i : Fin 5, ∀ S,
      MeasurableSet[walkFiltration m s] S →
        (∫ q in S, walkBelief m q t i ∂(walkμ m)) =
          ∫ q in S, walkBelief m q s i ∂(walkμ m) := by
  intro s t hst _ i S hS
  by_cases hs0 : s < 0
  · have hbot := walkFiltration_le_bot m hs0 S hS
    rcases MeasurableSpace.measurableSet_bot_iff.mp hbot with rfl | rfl
    · simp
    · rw [Measure.restrict_univ, integral_walkμ m hm, integral_walkμ m hm]
      have hps : ∀ q : WalkSpace m, walkBelief m q s i = p0 i := fun q => by simp [walkBelief, hs0]
      simp_rw [hps, ← Finset.sum_mul, walkTotalW_sum_one m hm, one_mul]
      by_cases ht0 : t < 0
      · have hpt : ∀ q : WalkSpace m, walkBelief m q t i = p0 i := fun q => by simp [walkBelief, ht0]
        simp_rw [hpt, ← Finset.sum_mul, walkTotalW_sum_one m hm, one_mul]
      · by_cases ht1 : t < 1
        · rw [Fintype.sum_prod_type]
          simp_rw [walkTotalW, walkBelief, ht0, ht1, ite_false, ite_true,
            mul_assoc, ← Finset.mul_sum]
          have hsum_v : ∀ ω : WalkPaths m,
              ∑ v : Fin 5, A (g (walkY m ω (numSteps m)) (walkR m ω (numSteps m))) v *
                A (g (walkY m ω (stepIndex m t)) (walkR m ω (stepIndex m t))) i =
                A (g (walkY m ω (stepIndex m t)) (walkR m ω (stepIndex m t))) i := by
            intro ω
            rw [← Finset.sum_mul, (walk_belief_in_simplex m hm ω le_rfl).2, one_mul]
          simp_rw [hsum_v]
          have hmulti := walk_multi_step_martingale m hm (Nat.zero_le (stepIndex m t))
            (stepIndex_lt_numSteps m hm (le_of_not_gt ht0) ht1).le i Set.univ
            (fun _ _ _ => Iff.rfl)
          simp only [Set.indicator_univ, walkY, walkR, walkZ, Int.cast_zero, zero_div] at hmulti
          rw [← Finset.sum_mul, walkW_sum_one m, one_mul] at hmulti
          simpa [walkY, p0] using hmulti
        · rw [Fintype.sum_prod_type]
          simp_rw [walkTotalW, walkBelief, ht0, ht1, ite_false, vertex]
          have hsum_v : ∀ ω : WalkPaths m,
              ∑ v : Fin 5, walkW m ω * A (g (walkY m ω (numSteps m)) (walkR m ω (numSteps m))) v *
                (if i = v then (1 : ℝ) else 0) =
                walkW m ω * A (g (walkY m ω (numSteps m)) (walkR m ω (numSteps m))) i := by
            intro ω; simp
          simp_rw [hsum_v]
          have hmulti := walk_multi_step_martingale m hm (Nat.zero_le (numSteps m)) le_rfl i
            Set.univ (fun _ _ _ => Iff.rfl)
          simp only [Set.indicator_univ, walkY, walkR, walkZ, Int.cast_zero, zero_div] at hmulti
          rw [← Finset.sum_mul, walkW_sum_one m, one_mul] at hmulti
          simpa [walkY, p0] using hmulti
  · by_cases hs1 : s < 1
    · rcases walkFiltration_le_prefix m hs1 S hS with ⟨T, _, rfl⟩
      let S₀ : Set (WalkPaths m) := {ω | prefixMap m (stepIndex m s) (ω, 0) ∈ T}
      have hS_eq : ∀ (ω : WalkPaths m) (v : Fin 5), (ω, v) ∈ prefixMap m (stepIndex m s) ⁻¹' T ↔ ω ∈ S₀ := by
        intro ω v; rfl
      have hS₀_pref : ∀ ω₁ ω₂ : WalkPaths m,
          (∀ j : Fin (numSteps m), j.val < stepIndex m s → ω₁ j = ω₂ j) →
          (ω₁ ∈ S₀ ↔ ω₂ ∈ S₀) := by
        intro ω₁ ω₂ hp
        have hpeq : prefixMap m (stepIndex m s) (ω₁, 0) = prefixMap m (stepIndex m s) (ω₂, 0) := by
          funext j; by_cases hj : j.val < stepIndex m s <;> simp [prefixMap, hj, hp j]
        simp [S₀, hpeq]
      rw [setIntegral_walkμ m hm, setIntegral_walkμ m hm,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hs0' : ¬ s < 0 := hs0
      have ht0' : ¬ t < 0 := not_lt_of_ge (le_trans (le_of_not_gt hs0) hst)
      have hRHS : ∑ ω : WalkPaths m, ∑ v : Fin 5,
          (prefixMap m (stepIndex m s) ⁻¹' T).indicator
            (fun q => walkTotalW m q * walkBelief m q s i) (ω, v) =
          ∑ ω : WalkPaths m, S₀.indicator
            (fun ω => walkW m ω * A (g (walkY m ω (stepIndex m s)) (walkR m ω (stepIndex m s))) i) ω := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hω : ω ∈ S₀
        · simp_rw [Set.indicator_of_mem ((hS_eq ω _).mpr hω), Set.indicator_of_mem hω,
            walkTotalW, walkBelief, hs0', hs1, ite_false, ite_true, mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, (walk_belief_in_simplex m hm ω le_rfl).2, one_mul]
        · simp_rw [Set.indicator_of_notMem (mt (hS_eq ω _).mp hω), Set.indicator_of_notMem hω]
          simp
      rw [hRHS]
      by_cases ht1 : t < 1
      · have hLHS : ∑ ω : WalkPaths m, ∑ v : Fin 5,
            (prefixMap m (stepIndex m s) ⁻¹' T).indicator
              (fun q => walkTotalW m q * walkBelief m q t i) (ω, v) =
            ∑ ω : WalkPaths m, S₀.indicator
              (fun ω => walkW m ω * A (g (walkY m ω (stepIndex m t)) (walkR m ω (stepIndex m t))) i) ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hω : ω ∈ S₀
          · simp_rw [Set.indicator_of_mem ((hS_eq ω _).mpr hω), Set.indicator_of_mem hω,
              walkTotalW, walkBelief, ht0', ht1, ite_false, ite_true, mul_assoc, ← Finset.mul_sum]
            rw [← Finset.sum_mul, (walk_belief_in_simplex m hm ω le_rfl).2, one_mul]
          · simp_rw [Set.indicator_of_notMem (mt (hS_eq ω _).mp hω), Set.indicator_of_notMem hω]
            simp
        rw [hLHS]
        exact walk_multi_step_martingale m hm (stepIndex_mono m hst)
          (stepIndex_lt_numSteps m hm (le_of_not_gt ht0') ht1).le i S₀ hS₀_pref
      · have hLHS : ∑ ω : WalkPaths m, ∑ v : Fin 5,
            (prefixMap m (stepIndex m s) ⁻¹' T).indicator
              (fun q => walkTotalW m q * walkBelief m q t i) (ω, v) =
            ∑ ω : WalkPaths m, S₀.indicator
              (fun ω => walkW m ω * A (g (walkY m ω (numSteps m)) (walkR m ω (numSteps m))) i) ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hω : ω ∈ S₀
          · simp_rw [Set.indicator_of_mem ((hS_eq ω _).mpr hω), Set.indicator_of_mem hω,
              walkTotalW, walkBelief, ht0', ht1, ite_false, vertex]
            simp
          · simp_rw [Set.indicator_of_notMem (mt (hS_eq ω _).mp hω), Set.indicator_of_notMem hω]
            simp
        rw [hLHS]
        exact walk_multi_step_martingale m hm
          (stepIndex_lt_numSteps m hm (le_of_not_gt hs0') hs1).le le_rfl i S₀ hS₀_pref
    · have ht1 : ¬ t < 1 := not_lt_of_ge (le_trans (le_of_not_gt hs1) hst)
      have hs0' : ¬ s < 0 := hs0
      have ht0' : ¬ t < 0 := not_lt_of_ge (le_trans (le_of_not_gt hs0) hst)
      have heq : (fun q => walkBelief m q t i) = fun q => walkBelief m q s i := by
        funext q; simp [walkBelief, hs0', hs1, ht0', ht1]
      rw [heq]

/-! ## Pointwise cost bound `H t (walkBelief m q t) ≤ (stepH m)^2 = 1 / (9 m⁴)` -/

lemma g_dist_sq_le {y r t : ℝ} (hy : |y| ≤ 1) (hr0 : 0 ≤ r) (hrt : r ≤ t) (ht1 : t ≤ 1) :
    ∑ j : Fin 4, (g y r j - g y t j) ^ 2 ≤ 154 * (t - r) ^ 2 := by
  have hyb := abs_le.mp hy
  have hysq : y ^ 2 ≤ 1 := by nlinarith
  have hd_nn : 0 ≤ t - r := by linarith
  have htr_le : t + r ≤ 2 := by linarith
  have h0 : (g y r 0 - g y t 0) ^ 2 = 0 := by simp [g]
  have h1 : (g y r 1 - g y t 1) ^ 2 = (t - r) ^ 2 := by simp [g]
  have h2 : (g y r 2 - g y t 2) ^ 2 ≤ 9 * (t - r) ^ 2 := by
    have : g y r 2 - g y t 2 = 3 * y * (t - r) := by simp [g]; ring
    rw [this]; nlinarith [sq_nonneg (t - r)]
  have h3 : (g y r 3 - g y t 3) ^ 2 ≤ 144 * (t - r) ^ 2 := by
    have : g y r 3 - g y t 3 = (6 * y ^ 2 - 3 * (t + r)) * (t - r) := by simp [g]; ring
    rw [this]
    have hc : |6 * y ^ 2 - 3 * (t + r)| ≤ 12 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
    have hcsq : (6 * y ^ 2 - 3 * (t + r)) ^ 2 ≤ 144 := by
      have := abs_le.mp hc; nlinarith
    nlinarith [sq_nonneg (t - r)]
  rw [Fin.sum_univ_four]
  linarith

lemma distSq5_A_le (x x' : Vec4) :
    distSq5 (A x) (A x') ≤ (5 / 10000 : ℝ) * ∑ j : Fin 4, (x j - x' j) ^ 2 := by
  have hcs : (∑ j : Fin 4, (x j - x' j)) ^ 2 ≤ 4 * ∑ j : Fin 4, (x j - x' j) ^ 2 := by
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (x 0 - x' 0 - (x 1 - x' 1)),
               sq_nonneg (x 0 - x' 0 - (x 2 - x' 2)),
               sq_nonneg (x 0 - x' 0 - (x 3 - x' 3)),
               sq_nonneg (x 1 - x' 1 - (x 2 - x' 2)),
               sq_nonneg (x 1 - x' 1 - (x 3 - x' 3)),
               sq_nonneg (x 2 - x' 2 - (x 3 - x' 3))]
  unfold distSq5
  have heq : ∑ i : Fin 5, (A x i - A x' i) ^ 2 =
      (1 / 10000 : ℝ) * ((∑ j : Fin 4, (x j - x' j) ^ 2) + (∑ j : Fin 4, (x j - x' j)) ^ 2) := by
    simp [Fin.sum_univ_five, Fin.sum_univ_four, A]
    ring
  rw [heq]
  linarith

theorem walkBelief_cost_pointwise (m : ℕ) (hm : 1 ≤ m) (q : WalkSpace m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    H t (walkBelief m q t) ≤ (stepH m) ^ 2 := by
  let k : ℕ := stepIndex m t
  have hk_lt : k < numSteps m := stepIndex_lt_numSteps m hm ht0 ht1
  have hnot0 : ¬ t < 0 := not_lt_of_ge ht0
  simp only [walkBelief, hnot0, ht1, ite_false, ite_true]
  have hy_abs : |walkY m q.1 k| ≤ 1 := walkY_abs_le_one m hm q.1 k
  have hr_nn : 0 ≤ walkR m q.1 k := (walkR_bounds m hm q.1 k).1
  have hkt_le : (k : ℝ) * stepH m ≤ t := stepIndex_mul_stepH_le m hm ht0
  have hdt_lt : t - (k : ℝ) * stepH m < stepH m := t_sub_stepIndex_mul_stepH_lt m hm ht0
  rcases walk_live_or_frozen m q.1 hk_lt.le with hlive | hfrozen
  · have hrt_le : walkR m q.1 k ≤ t := hlive ▸ hkt_le
    have hmem : (walkY m q.1 k, (0 : ℝ)) ∈ U := Or.inl ⟨abs_le.mp hy_abs, rfl⟩
    have hf_eq : f t (walkY m q.1 k, 0) = A (g (walkY m q.1 k) t) := by simp [f]
    have hle1 := H_le_distSq5 t (A (g (walkY m q.1 k) (walkR m q.1 k))) hmem
    rw [hf_eq] at hle1
    have hle2 := distSq5_A_le (g (walkY m q.1 k) (walkR m q.1 k)) (g (walkY m q.1 k) t)
    have hle3 := g_dist_sq_le hy_abs hr_nn hrt_le (le_of_lt ht1)
    have hdt_sq : (t - walkR m q.1 k) ^ 2 ≤ (stepH m) ^ 2 := by
      have : 0 ≤ t - walkR m q.1 k := by linarith
      have : t - walkR m q.1 k ≤ stepH m := by linarith [hlive]
      nlinarith
    calc H t (A (g (walkY m q.1 k) (walkR m q.1 k)))
        ≤ distSq5 (A (g (walkY m q.1 k) (walkR m q.1 k))) (A (g (walkY m q.1 k) t)) := hle1
      _ ≤ (5 / 10000 : ℝ) * ∑ j : Fin 4, (g (walkY m q.1 k) (walkR m q.1 k) j - g (walkY m q.1 k) t j) ^ 2 := hle2
      _ ≤ (5 / 10000 : ℝ) * (154 * (t - walkR m q.1 k) ^ 2) := by linarith
      _ ≤ (5 / 10000 : ℝ) * (154 * (stepH m) ^ 2) := by nlinarith
      _ ≤ (stepH m) ^ 2 := by nlinarith [sq_nonneg (stepH m)]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_abs_eq : |walkY m q.1 k| = 1 := by
      unfold walkY
      rw [abs_div, abs_of_pos hm_pos, show (|walkZ m q.1 k| : ℝ) = (m : ℝ) by exact_mod_cast hfrozen,
        div_self (ne_of_gt hm_pos)]
    have hrt_le : walkR m q.1 k ≤ t := (walkR_bounds m hm q.1 k).2.trans hkt_le
    have hmem : A (g (walkY m q.1 k) (walkR m q.1 k)) ∈ A '' FSet t := by
      refine ⟨g (walkY m q.1 k) (walkR m q.1 k), ?_, rfl⟩
      rcases eq_or_eq_neg_of_abs_eq hy_abs_eq with hy1 | hym1
      · exact Or.inl (Or.inr ⟨walkR m q.1 k, hr_nn, hrt_le, by rw [hy1]⟩)
      · exact Or.inr ⟨walkR m q.1 k, hr_nn, hrt_le, by rw [hym1]⟩
    rw [(H_eq_zero_iff ht0 (le_of_lt ht1) _).mpr hmem]
    exact sq_nonneg _

/-! ## Measurability and integrability of `t ↦ H t (walkBelief m q t)` -/

lemma H_continuous_in_t (p : Vec5) : Continuous (fun t : ℝ => H t p) := by
  have hf_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => distSq5 p (f q.1 q.2)) (Set.univ ×ˢ U) := by
    intro ⟨t, y, s⟩ ⟨_, hu⟩
    have hfc : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2) (Set.univ ×ˢ U) (t, (y, s)) := by
      rcases hu with ⟨hy, hs⟩ | ⟨hy, hs⟩
      · simp only [Set.mem_singleton_iff] at hs; subst hs
        have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => A (g q.2.1 q.1)) := by
          refine continuous_pi fun i => ?_
          fin_cases i <;> simp [A, g, Fin.sum_univ_four] <;> fun_prop
        refine hcont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f])
        have hopen : IsOpen {q : ℝ × (ℝ × ℝ) | q.2.2 < 1 / 2} :=
          isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
          self_mem_nhdsWithin] with q hq hqU
        rcases hqU.2 with ⟨_, hqs⟩ | ⟨_, hqs⟩
        · simp only [Set.mem_singleton_iff] at hqs; simp [f, hqs]
        · linarith [hqs.1, show q.2.2 < 1 / 2 from hq]
      · have hs0 : s ≠ 0 := by linarith [hs.1]
        have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => A (g q.2.1 (min (q.2.2 - 1) q.1))) := by
          refine continuous_pi fun i => ?_
          fin_cases i <;> simp [A, g, Fin.sum_univ_four] <;> fun_prop
        refine hcont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f, hs0])
        have hopen : IsOpen {q : ℝ × (ℝ × ℝ) | 1 / 2 < q.2.2} :=
          isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by linarith [hs.1] : (1 / 2 : ℝ) < s))] with q hq
        simp [f, show q.2.2 ≠ 0 by linarith [show 1 / 2 < q.2.2 from hq]]
    have hdc : Continuous (fun q : Vec5 => distSq5 p q) := by unfold distSq5; fun_prop
    exact hdc.continuousAt.comp_continuousWithinAt hfc
  have hU_ne : U.Nonempty := ⟨(0, 0), Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hU_comp : IsCompact U :=
    (isCompact_Icc.prod isCompact_singleton).union
      ((Set.toFinite ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)).isCompact.prod isCompact_Icc)
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Use uniform continuity of (t, u) ↦ distSq5 p (f t u) on [t-1, t+1] × U
  have hK_comp : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ U) := isCompact_Icc.prod hU_comp
  have hunif : UniformContinuousOn (fun q : ℝ × (ℝ × ℝ) => distSq5 p (f q.1 q.2))
      (Set.Icc (t - 1) (t + 1) ×ˢ U) :=
    hK_comp.uniformContinuousOn_of_continuous (hf_cont.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at hunif
  rcases hunif ε hε with ⟨δ, hδ, hδ_spec⟩
  refine ⟨min 1 δ, lt_min (by norm_num) hδ, fun s hs => ?_⟩
  have hs_Icc : s ∈ Set.Icc (t - 1) (t + 1) := by
    have : |s - t| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hs) (min_le_left _ _)
    rw [abs_lt] at this; constructor <;> linarith
  have ht_Icc : t ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hdiff_le : ∀ u ∈ U, |distSq5 p (f s u) - distSq5 p (f t u)| < ε := fun u hu => by
    have hd : dist (s, u) (t, u) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hs (min_le_right _ _)
    exact by simpa [Real.dist_eq] using hδ_spec (s, u) ⟨hs_Icc, hu⟩ (t, u) ⟨ht_Icc, hu⟩ hd
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : H t p - ε ≤ H s p := by
      unfold H
      refine le_csInf (hU_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hle := H_le_distSq5 t p hu
      have := (abs_lt.mp (hdiff_le u hu)).1
      unfold H at hle; linarith
    -- Attainment via compactness of U
    obtain ⟨u, hu, hmin_s⟩ := hU_comp.exists_isMinOn hU_ne
      (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨trivial, hu⟩))
    have hHs : H s p = distSq5 p (f s u) := le_antisymm (H_le_distSq5 s p hu)
      (le_csInf (hU_ne.image _) fun _ ⟨v, hv, hfv⟩ => hfv ▸ hmin_s hv)
    have hHt := H_le_distSq5 t p hu
    have := (abs_lt.mp (hdiff_le u hu)).1
    linarith
  · obtain ⟨u, hu, hmin_t⟩ := hU_comp.exists_isMinOn hU_ne
      (hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨trivial, hu⟩))
    have hHt : H t p = distSq5 p (f t u) := le_antisymm (H_le_distSq5 t p hu)
      (le_csInf (hU_ne.image _) fun _ ⟨v, hv, hfv⟩ => hfv ▸ hmin_t hv)
    have hHs := H_le_distSq5 s p hu
    have := (abs_lt.mp (hdiff_le u hu)).2
    linarith

lemma walk_path_intervalIntegrable (m : ℕ) (hm : 1 ≤ m) (q : WalkSpace m) :
    IntervalIntegrable (fun t => H t (walkBelief m q t)) volume 0 1 := by
  have hh_pos : 0 < stepH m := by unfold stepH; positivity
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : (numSteps m : ℝ) * stepH m = 1 := by
    unfold numSteps stepH; push_cast; field_simp [hm0]
  have hseg : ∀ k : ℕ, k ≤ numSteps m →
      IntervalIntegrable (fun t => H t (walkBelief m q t)) volume 0 ((k : ℝ) * stepH m) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      let p_k : Vec5 := A (g (walkY m q.1 k) (walkR m q.1 k))
      have hcont : IntervalIntegrable (fun t => H t p_k) volume
          ((k : ℝ) * stepH m) (((k + 1 : ℕ) : ℝ) * stepH m) :=
        (H_continuous_in_t p_k).intervalIntegrable _ _
      refine hcont.congr_ae ?_
      have hne_end : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) * stepH m := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne_end, ae_restrict_mem measurableSet_uIoc] with t htne ht
      have hle_ab : (k : ℝ) * stepH m ≤ ((k + 1 : ℕ) : ℝ) * stepH m := by push_cast; linarith
      rw [Set.uIoc_of_le hle_ab] at ht
      have ht0 : 0 ≤ t := le_trans (by positivity) (le_of_lt ht.1)
      have ht_lt_end : t < ((k + 1 : ℕ) : ℝ) * stepH m := lt_of_le_of_ne ht.2 htne
      have ht1 : t < 1 := lt_of_lt_of_le ht_lt_end (by
        calc ((k + 1 : ℕ) : ℝ) * stepH m ≤ (numSteps m : ℝ) * stepH m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt hh_pos)
          _ = 1 := hprod)
      have hfl_ge : k ≤ stepIndex m t := by
        unfold stepIndex
        refine Nat.le_floor ?_
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt ht.1) (show (0 : ℝ) ≤ (numSteps m : ℝ) by positivity)
        have h2 : (numSteps m : ℝ) * ((k : ℝ) * stepH m) = (k : ℝ) := by
          calc (numSteps m : ℝ) * ((k : ℝ) * stepH m) = (k : ℝ) * ((numSteps m : ℝ) * stepH m) := by ring
            _ = (k : ℝ) := by rw [hprod, mul_one]
        linarith
      have hfl_lt : stepIndex m t < k + 1 := by
        unfold stepIndex
        refine (Nat.floor_lt (by positivity)).mpr ?_
        have h1 := mul_lt_mul_of_pos_left ht_lt_end (show (0 : ℝ) < (numSteps m : ℝ) by unfold numSteps; positivity)
        have h2 : (numSteps m : ℝ) * (((k + 1 : ℕ) : ℝ) * stepH m) = ((k + 1 : ℕ) : ℝ) := by
          calc (numSteps m : ℝ) * (((k + 1 : ℕ) : ℝ) * stepH m) =
                ((k + 1 : ℕ) : ℝ) * ((numSteps m : ℝ) * stepH m) := by ring
            _ = ((k + 1 : ℕ) : ℝ) := by rw [hprod, mul_one]
        linarith
      have hkeq : stepIndex m t = k := by omega
      simp [walkBelief, not_lt_of_ge ht0, ht1, hkeq, p_k]
  have hfull := hseg (numSteps m) le_rfl
  rwa [hprod] at hfull

/-! ## The admissible martingale law `walkLaw m` and the main theorem -/

def walkLaw (m : ℕ) (hm : 1 ≤ m) : PaperMartingaleLawA (WalkSpace m) where
  μ := walkμ m
  probability := walkμ_isProb m hm
  filtration := walkFiltration m
  filtration_mono := walkFiltration_mono m
  filtration_le := fun _ _ _ => MeasurableSet.of_discrete
  belief := walkBelief m
  adapted := walkFiltration_adapted m
  cadlag := walkBelief_is_cadlag m hm
  in_simplex := fun q t ht => by
    by_cases ht1 : t < 1
    · simp only [walkBelief, not_lt_of_ge ht.1, ht1, ite_false, ite_true]
      exact walk_belief_in_simplex m hm q.1 (stepIndex_lt_numSteps m hm ht.1 ht1).le
    · simp only [walkBelief, not_lt_of_ge ht.1, ht1, ite_false]
      refine ⟨fun j => ?_, by simp [vertex]⟩
      by_cases hj : j = q.2 <;> simp [vertex, hj]
  prior_before_zero := fun q t ht => by simp [walkBelief, ht]
  terminal_vertex := fun q => ⟨q.2, fun j => by simp [walkBelief, vertex, show ¬ (1 : ℝ) < 0 by norm_num]⟩
  belief_integrable := fun _ _ _ => by
    have : IsProbabilityMeasure (walkμ m) := walkμ_isProb m hm
    exact Integrable.of_finite
  martingale := walk_martingale m hm
  path_integrable := walk_path_intervalIntegrable m hm
  expected_path_cost_integrable := by
    have : IsProbabilityMeasure (walkμ m) := walkμ_isProb m hm
    exact Integrable.of_finite

theorem walkLaw_cost_le (m : ℕ) (hm : 1 ≤ m) :
    lawCost (walkLaw m hm) ≤ 1 / (m : ℝ) ^ 4 := by
  have : IsProbabilityMeasure (walkμ m) := walkμ_isProb m hm
  unfold lawCost
  have hbound : ∀ q : WalkSpace m,
      (∫ t in (0 : ℝ)..1, H t (walkBelief m q t)) ≤ (stepH m) ^ 2 := by
    intro q
    calc ∫ t in (0 : ℝ)..1, H t (walkBelief m q t)
        ≤ ∫ _ in (0 : ℝ)..1, (stepH m) ^ 2 := by
          refine intervalIntegral.integral_mono_ae_restrict (by norm_num)
            (walk_path_intervalIntegrable m hm q) intervalIntegrable_const ?_
          have h1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Icc] with t ht1 ht
          exact walkBelief_cost_pointwise m hm q ht.1 (lt_of_le_of_ne ht.2 ht1)
      _ = (stepH m) ^ 2 := by simp
  have hle_h2 : ∫ q, (∫ t in (0 : ℝ)..1, H t (walkBelief m q t)) ∂(walkμ m) ≤ (stepH m) ^ 2 := by
    calc ∫ q, (∫ t in (0 : ℝ)..1, H t (walkBelief m q t)) ∂(walkμ m)
        ≤ ∫ _ , (stepH m) ^ 2 ∂(walkμ m) :=
          integral_mono Integrable.of_finite (integrable_const _) hbound
      _ = (stepH m) ^ 2 := by simp
  have hh2_le : (stepH m) ^ 2 ≤ 1 / (m : ℝ) ^ 4 := by
    unfold stepH
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, one_pow]
    have : (m : ℝ) ^ 4 ≤ (3 * (m : ℝ) ^ 2) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) ^ 2)]
    exact one_div_le_one_div_of_le (by positivity) this
  exact hle_h2.trans hh2_le

theorem every_law_nonneg_cost {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω) :
    0 ≤ lawCost P := by
  unfold lawCost
  refine integral_nonneg_of_ae (ae_of_all _ fun ω => ?_)
  exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => H_nonneg t (P.belief ω t)

/-- Main theorem for "The value is 0": for every `ε > 0`, there exists an admissible
martingale law `walkLaw m hm` with cost `< ε` (in fact `≤ 1 / m⁴`), and every
admissible law has cost `≥ 0`. -/
theorem value_is_zero :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω), 0 ≤ lawCost P) ∧
    (∀ m : ℕ, (hm : 1 ≤ m) → lawCost (walkLaw m hm) ≤ 1 / (m : ℝ) ^ 4) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (hm : 1 ≤ m), lawCost (walkLaw m hm) < ε) := by
  refine ⟨fun P => every_law_nonneg_cost P, walkLaw_cost_le, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let m' : ℕ := max 1 m
  have hm'1 : 1 ≤ m' := le_max_left 1 m
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'1
  have hm'_gt : 1 / ε < (m' : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_right 1 m)
  have hm4_gt : 1 / ε < (m' : ℝ) ^ 4 := by
    have : (m' : ℝ) ≤ (m' : ℝ) ^ 4 := le_self_pow₀ hm'_ge1 (by norm_num)
    linarith
  refine ⟨m', hm'1, lt_of_le_of_lt (walkLaw_cost_le m' hm'1) ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_right hm4_gt hε
  field_simp [ne_of_gt hε] at this
  linarith


/-! ## Combined main theorem: Cardaliaguet–Rainer (2009), Question (a) -/

theorem no_optimal_purely_discontinuous {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLawA Ω) (hopt : IsOptimal P) :
    ¬ IsPurelyDiscontinuous P :=
  no_optimal_purely_discontinuous_of_inf_zero
    (fun ε hε => by
      obtain ⟨m, hm, hcost⟩ := value_is_zero.2.2 ε hε
      exact ⟨WalkSpace m, inferInstance, walkLaw m hm, hcost⟩)
    P hopt

theorem cardaliaguet_rainer_question_a :
    IsCompact U ∧
    IsCompact V ∧
    (∀ p : Vec5, InSimplex p → p ∈ V) ∧
    (∀ i : Fin 5,
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) × Vec5 => payoff i q.1 q.2.1 q.2.2)
        (Set.univ ×ˢ U ×ˢ Set.univ)) ∧
    (∀ t : ℝ, ∀ p : Vec5, InSimplex p →
      IsLeast ((fun u => sSup (weightedPayoffA p t u '' V)) '' U) (H t p) ∧
      IsGreatest ((fun v => sInf ((fun u => weightedPayoffA p t u v) '' U)) '' V) (H t p)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω), 0 ≤ lawCost P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (hm : 1 ≤ m), lawCost (walkLaw m hm) < ε) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLawA Ω),
      IsOptimal P → ¬ IsPurelyDiscontinuous P) :=
  ⟨U_isCompact,
   V_isCompact,
   fun _ hp => simplex_subset_V hp,
   payoff_continuousOn,
   fun t _ hp => game_isaacs_equality t hp,
   fun P => every_law_has_nonneg_cost P,
   value_is_zero.2.2,
   fun P hopt => no_optimal_purely_discontinuous P hopt⟩

#print axioms cardaliaguet_rainer_question_a

end CardaliaguetRainerA
