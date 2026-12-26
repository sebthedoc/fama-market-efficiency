/-
  Approximating the receiver-optimal cheap talk equilibrium:
  additive constant 1/7620 and multiplicative factor 1 - 1/7620 NP-hardness.

  Addresses the open problem in:
    Yakov Babichenko, Inbal Talgam-Cohen, Haifeng Xu, and Konstantin Zabarnyi,
    "Algorithmic Cheap Talk", arXiv:2311.09011v2 (EC 2024), Section 5 (p. 28):
      "The hardness of approximating the maximal receiver's utility (or conversely
       a polynomial approximation algorithm) remains an open problem."

  Formalized in this file (no sorry, no custom axioms):
    1. Finite normal-form cheap talk game and equilibrium (Definition 2.2),
       with arbitrary finite signal type Σ.
    2. Graph-to-game reduction G ↦ gameOfGraph G (utilities in [0, 1]).
    3. Theorem 1 (Completeness & Soundness):
         - Any independent set I of G yields an equilibrium with E[uR] = 1/2 + |I| / (2n).
         - Any equilibrium (π, s) has E[uR] ≤ 1/2 + α(G) / (2n).
         - Exact maximum equilibrium receiver utility equals 1/2 + α(G) / (2n).
    4. Proposition 2 (3CNF to conflict graph):
         - Exact equality α(conflictGraph φ) = maxSat φ (both directions).
    5. Corollaries 3 & 4 (gap from Lemma A.1 / Berman-Karpinski-Scott 2004 Theorem 2):
         - For m = 1016 * M clauses (M ≥ 1), cases maxSat φ ≥ (1016 - 1/20)*M and
           maxSat φ ≤ (1015 + 1/20)*M give thresholds 1/2 + 6773/40640 and 1/2 + 6767/40640,
           with gap 3/20320 > 1/7620.
         - `additive_approx_separates` and `multiplicative_approx_separates` prove that any
           equilibrium within additive 1/7620 (or multiplicative 1 - 1/7620) of every other
           equilibrium strictly separates the two cases at 1/2 + 6767/40640.

  Cited (not formalized here):
    Lemma A.1 of arXiv:2311.09011v2 (adapted from Berman-Karpinski-Scott 2004, Thm. 2),
    stating that distinguishing the two cases above for 4-regular 3SAT is NP-hard,
    and the polynomial-time computability of the explicit table construction.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace BabichenkoCheapTalkReceiver

/-! ## 1. Finite cheap talk games and equilibria (Definition 2.2) -/

/-- A finite normal-form cheap talk game ⟨A, Ω, μ, uS, uR⟩. -/
structure CheapTalkGame (Ω A : Type*) [Fintype Ω] [Fintype A] where
  /-- Prior probability distribution over states Ω. -/
  μ : Ω → ℝ
  μ_nonneg : ∀ ω, 0 ≤ μ ω
  μ_sum : ∑ ω : Ω, μ ω = 1
  /-- Sender utility uS(ω, a). -/
  uS : Ω → A → ℝ
  /-- Receiver utility uR(ω, a). -/
  uR : Ω → A → ℝ

/-- A strategy profile (π, s) using a finite signal space Σ.
    π ω σ is the probability of sending signal σ given state ω.
    s σ a is the probability of playing action a given signal σ. -/
structure StrategyProfile {Ω A : Type*} [Fintype Ω] [Fintype A]
    (G : CheapTalkGame Ω A) (Sig : Type*) [Fintype Sig] where
  π : Ω → Sig → ℝ
  π_nonneg : ∀ ω σ, 0 ≤ π ω σ
  π_sum : ∀ ω, ∑ σ : Sig, π ω σ = 1
  s : Sig → A → ℝ
  s_nonneg : ∀ σ a, 0 ≤ s σ a
  s_sum : ∀ σ, ∑ a : A, s σ a = 1

section Definitions
variable {Ω A Sig : Type*} [Fintype Ω] [Fintype A] [Fintype Sig]
variable {G : CheapTalkGame Ω A}

/-- Marginal probability of signal σ under prior μ and policy π. -/
def sigProb (p : StrategyProfile G Sig) (σ : Sig) : ℝ :=
  ∑ ω : Ω, G.μ ω * p.π ω σ

lemma sigProb_nonneg (p : StrategyProfile G Sig) (σ : Sig) : 0 ≤ sigProb p σ :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (G.μ_nonneg ω) (p.π_nonneg ω σ)

lemma sum_sigProb (p : StrategyProfile G Sig) : ∑ σ : Sig, sigProb p σ = 1 := by
  unfold sigProb
  rw [Finset.sum_comm]
  calc
    ∑ ω : Ω, ∑ σ : Sig, G.μ ω * p.π ω σ
      = ∑ ω : Ω, G.μ ω * ∑ σ : Sig, p.π ω σ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum]
    _ = ∑ ω : Ω, G.μ ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [p.π_sum ω, mul_one]
    _ = 1 := G.μ_sum

/-- Support of π: signals occurring with strictly positive marginal probability. -/
def inSupp (p : StrategyProfile G Sig) (σ : Sig) : Prop :=
  0 < sigProb p σ

/-- Bayesian posterior probability p_σ(ω). -/
noncomputable def posterior (p : StrategyProfile G Sig) (σ : Sig) (ω : Ω) : ℝ :=
  (G.μ ω * p.π ω σ) / sigProb p σ

lemma posterior_nonneg (p : StrategyProfile G Sig) (σ : Sig) (ω : Ω) :
    0 ≤ posterior p σ ω :=
  div_nonneg (mul_nonneg (G.μ_nonneg ω) (p.π_nonneg ω σ)) (sigProb_nonneg p σ)

lemma posterior_sum (p : StrategyProfile G Sig) {σ : Sig} (hσ : inSupp p σ) :
    ∑ ω : Ω, posterior p σ ω = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hσ)

lemma sigProb_mul_posterior (p : StrategyProfile G Sig) (σ : Sig) (ω : Ω) :
    sigProb p σ * posterior p σ ω = G.μ ω * p.π ω σ := by
  unfold posterior
  by_cases h : sigProb p σ = 0
  · have hω : G.μ ω * p.π ω σ = 0 := by
      have hle : G.μ ω * p.π ω σ ≤ ∑ ω' : Ω, G.μ ω' * p.π ω' σ :=
        Finset.single_le_sum (fun ω' _ => mul_nonneg (G.μ_nonneg ω') (p.π_nonneg ω' σ))
          (Finset.mem_univ ω)
      have hge : 0 ≤ G.μ ω * p.π ω σ := mul_nonneg (G.μ_nonneg ω) (p.π_nonneg ω σ)
      exact le_antisymm (hle.trans_eq h) hge
    simp [h, hω]
  · exact mul_div_cancel₀ _ h

/-- Law of total probability: ∑_σ π(σ) p_σ(ω) = μ(ω). -/
lemma sum_sigProb_mul_posterior (p : StrategyProfile G Sig) (ω : Ω) :
    ∑ σ : Sig, sigProb p σ * posterior p σ ω = G.μ ω := by
  calc
    ∑ σ : Sig, sigProb p σ * posterior p σ ω
      = ∑ σ : Sig, G.μ ω * p.π ω σ := by
          refine Finset.sum_congr rfl fun σ _ => sigProb_mul_posterior p σ ω
    _ = G.μ ω * ∑ σ : Sig, p.π ω σ := by rw [← Finset.mul_sum]
    _ = G.μ ω := by rw [p.π_sum ω, mul_one]

/-- Receiver's expected utility from action a given posterior p_σ. -/
noncomputable def receiverVal (p : StrategyProfile G Sig) (σ : Sig) (a : A) : ℝ :=
  ∑ ω : Ω, posterior p σ ω * G.uR ω a

/-- Sender's expected utility from signal σ given state ω. -/
def senderVal (p : StrategyProfile G Sig) (ω : Ω) (σ : Sig) : ℝ :=
  ∑ a : A, p.s σ a * G.uS ω a

/-- Cheap talk equilibrium (Definition 2.2). -/
def IsCheapTalkEquilibrium (p : StrategyProfile G Sig) : Prop :=
  (∀ ω σ, 0 < p.π ω σ →
    inSupp p σ ∧ ∀ σ', inSupp p σ' → senderVal p ω σ ≥ senderVal p ω σ') ∧
  (∀ σ, inSupp p σ → ∀ a, 0 < p.s σ a →
    ∀ a', receiverVal p σ a ≥ receiverVal p σ a')

/-- Expected receiver utility of a strategy profile. -/
def expectedReceiverUtility (p : StrategyProfile G Sig) : ℝ :=
  ∑ ω : Ω, G.μ ω * ∑ σ : Sig, p.π ω σ * ∑ a : A, p.s σ a * G.uR ω a

/-- Express expected receiver utility as an expectation over signals and posteriors. -/
lemma expectedReceiverUtility_eq_sum_sig (p : StrategyProfile G Sig) :
    expectedReceiverUtility p =
      ∑ σ : Sig, sigProb p σ * ∑ a : A, p.s σ a * receiverVal p σ a := by
  unfold expectedReceiverUtility
  calc
    ∑ ω : Ω, G.μ ω * ∑ σ : Sig, p.π ω σ * ∑ a : A, p.s σ a * G.uR ω a
      = ∑ ω : Ω, ∑ σ : Sig, (G.μ ω * p.π ω σ) * ∑ a : A, p.s σ a * G.uR ω a := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by ring
    _ = ∑ σ : Sig, ∑ ω : Ω, (G.μ ω * p.π ω σ) * ∑ a : A, p.s σ a * G.uR ω a :=
          Finset.sum_comm
    _ = ∑ σ : Sig, ∑ ω : Ω, (sigProb p σ * posterior p σ ω) *
          ∑ a : A, p.s σ a * G.uR ω a := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ω _ => ?_
          rw [sigProb_mul_posterior]
    _ = ∑ σ : Sig, sigProb p σ * ∑ ω : Ω, posterior p σ ω *
          ∑ a : A, p.s σ a * G.uR ω a := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ σ : Sig, sigProb p σ * ∑ a : A, p.s σ a * receiverVal p σ a := by
          refine Finset.sum_congr rfl fun σ _ => congrArg (sigProb p σ * ·) ?_
          unfold receiverVal
          calc
            ∑ ω : Ω, posterior p σ ω * ∑ a : A, p.s σ a * G.uR ω a
              = ∑ ω : Ω, ∑ a : A, posterior p σ ω * (p.s σ a * G.uR ω a) := by
                  refine Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
            _ = ∑ a : A, ∑ ω : Ω, posterior p σ ω * (p.s σ a * G.uR ω a) :=
                  Finset.sum_comm
            _ = ∑ a : A, p.s σ a * ∑ ω : Ω, posterior p σ ω * G.uR ω a := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ω _ => by ring

end Definitions

/-! ## 2. Graph-to-game reduction G ↦ gameOfGraph G -/

/-- State space Ω = Fin n × Bool (v is (v, false), v̄ is (v, true)). -/
abbrev State (n : ℕ) := Fin n × Bool

/-- Action space A = (Fin n × Bool) ⊕ Fin n:
    inl (v, b) is a_{(v,b)}, inr v is a_{pair, v}. -/
abbrev Action (n : ℕ) := (Fin n × Bool) ⊕ Fin n

/-- Receiver utility uR ∈ {0, 1/2, 1}. -/
noncomputable def uRGraph (n : ℕ) (ω : State n) (a : Action n) : ℝ :=
  match a with
  | Sum.inl p => if ω = p then 1 else 0
  | Sum.inr v => if ω.1 = v then (1 : ℝ) / 2 else 0

/-- Sender utility uS ∈ {0, 1/2, 3/4, 1}. -/
noncomputable def uSGraph {n : ℕ} (G : SimpleGraph (Fin n))
    (ω : State n) (a : Action n) : ℝ :=
  open Classical in
  match a with
  | Sum.inl p =>
      if ω = p then (1 : ℝ) / 2
      else if ω.2 = p.2 ∧ G.Adj ω.1 p.1 then (3 : ℝ) / 4
      else 0
  | Sum.inr v => if ω.1 = v then 1 else 0

lemma uRGraph_mem_unit (n : ℕ) (ω : State n) (a : Action n) :
    0 ≤ uRGraph n ω a ∧ uRGraph n ω a ≤ 1 := by
  cases a with
  | inl p =>
    simp only [uRGraph]
    split_ifs <;> norm_num
  | inr v =>
    simp only [uRGraph]
    split_ifs <;> norm_num

lemma uSGraph_mem_unit {n : ℕ} (G : SimpleGraph (Fin n)) (ω : State n) (a : Action n) :
    0 ≤ uSGraph G ω a ∧ uSGraph G ω a ≤ 1 := by
  cases a with
  | inl p =>
    simp only [uSGraph]
    split_ifs <;> norm_num
  | inr v =>
    simp only [uSGraph]
    split_ifs <;> norm_num

/-- The uniform-prior cheap talk game G(G) associated to a simple graph G on Fin n. -/
noncomputable def gameOfGraph {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    CheapTalkGame (State n) (Action n) where
  μ _ := 1 / (2 * (n : ℝ))
  μ_nonneg _ := by positivity
  μ_sum := by
    have hcard : Fintype.card (State n) = 2 * n := by
      simp [State, Fintype.card_prod, mul_comm]
    have hpos : (2 * (n : ℝ)) ≠ 0 := by positivity
    simp [Finset.sum_const, Finset.card_univ, hcard]
    field_simp [hpos]
  uS := uSGraph G
  uR := uRGraph n

/-- Independent set predicate for a Finset of vertices. -/
def IsIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Independence number α(G). -/
noncomputable def indepNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (Finset (Fin n))).filter (IsIndepSet G)).sup Finset.card

lemma card_le_indepNumber {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}
    (hI : IsIndepSet G I) : I.card ≤ indepNumber G := by
  classical
  unfold indepNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

lemma exists_max_indepSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ I : Finset (Fin n), IsIndepSet G I ∧ I.card = indepNumber G := by
  classical
  have hne : ((Finset.univ : Finset (Finset (Fin n))).filter (IsIndepSet G)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro u hu; simp at hu
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨I, (Finset.mem_filter.mp hImem).2, hImax.symm⟩

/-! ## 3. Completeness: Independent set → equilibrium with E[uR] = 1/2 + |I|/(2n) -/

/-- The deterministic strategy profile built from a subset I ⊆ Fin n, using Sig = Action n. -/
noncomputable def profileOfIndep {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) : StrategyProfile (gameOfGraph hn G) (Action n) where
  π ω σ := open Classical in
    if σ = (if ω.1 ∈ I then Sum.inl ω else Sum.inr ω.1) then 1 else 0
  π_nonneg ω σ := by
    classical
    split_ifs <;> norm_num
  π_sum ω := by
    classical
    simp
  s σ a := if a = σ then 1 else 0
  s_nonneg σ a := by
    split_ifs <;> norm_num
  s_sum σ := by
    simp

private lemma senderVal_profileOfIndep {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (ω : State n) (σ : Action n) :
    senderVal (profileOfIndep hn G I) ω σ = uSGraph G ω σ := by
  unfold senderVal gameOfGraph profileOfIndep
  simp

private lemma receiverVal_uRGraph_inl {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {Sig : Type*} [Fintype Sig] (p : StrategyProfile (gameOfGraph hn G) Sig)
    (σ : Sig) (q : State n) :
    receiverVal p σ (Sum.inl q) = posterior p σ q := by
  unfold receiverVal gameOfGraph uRGraph
  simp

private lemma receiverVal_uRGraph_inr {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {Sig : Type*} [Fintype Sig] (p : StrategyProfile (gameOfGraph hn G) Sig)
    (σ : Sig) (v : Fin n) :
    receiverVal p σ (Sum.inr v) =
      (1 / 2 : ℝ) * (posterior p σ (v, false) + posterior p σ (v, true)) := by
  unfold receiverVal gameOfGraph uRGraph
  rw [Fintype.sum_prod_type]
  simp
  ring

private lemma sigProb_profileOfIndep_inl {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (q : State n) :
    sigProb (profileOfIndep hn G I) (Sum.inl q) =
      if q.1 ∈ I then 1 / (2 * (n : ℝ)) else 0 := by
  classical
  unfold sigProb gameOfGraph profileOfIndep
  by_cases hq : q.1 ∈ I
  · simp only [hq, ↓reduceIte]
    have hsum :
        (∑ ω : State n, (1 / (2 * (n : ℝ))) *
          (if Sum.inl q = (if ω.1 ∈ I then Sum.inl ω else Sum.inr ω.1) then (1 : ℝ) else 0)) =
        1 / (2 * (n : ℝ)) := by
      have : ∀ ω : State n,
          (Sum.inl q = (if ω.1 ∈ I then Sum.inl ω else Sum.inr ω.1)) ↔ ω = q := by
        intro ω
        by_cases hω : ω.1 ∈ I
        · simp [hω, eq_comm]
        · simp [hω]
          rintro rfl
          exact hω hq
      simp_rw [this]
      simp
    exact hsum
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hω : ω.1 ∈ I
    · have hne : q ≠ ω := fun h => hq (h ▸ hω)
      simp [hω, hne]
    · simp [hω]

private lemma sigProb_profileOfIndep_inr {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (v : Fin n) :
    sigProb (profileOfIndep hn G I) (Sum.inr v) =
      if v ∈ I then 0 else 1 / (n : ℝ) := by
  classical
  unfold sigProb gameOfGraph profileOfIndep
  by_cases hv : v ∈ I
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hω : ω.1 ∈ I
    · simp [hω]
    · have hne : v ≠ ω.1 := fun h => hω (h ▸ hv)
      simp [hω, hne]
  · simp only [hv, ↓reduceIte]
    have : ∀ ω : State n,
        (Sum.inr v = (if ω.1 ∈ I then Sum.inl ω else Sum.inr ω.1)) ↔ ω.1 = v := by
      intro ω
      by_cases hω : ω.1 ∈ I
      · simp [hω]
        intro h; exact hv (h ▸ hω)
      · simp [hω, eq_comm]
    simp_rw [this]
    rw [Fintype.sum_prod_type]
    simp
    have hpos : (n : ℝ) ≠ 0 := by positivity
    field_simp [hpos]

/-- Theorem 1(1) (Completeness): Every independent set I induces a cheap talk equilibrium
    with expected receiver utility 1/2 + |I| / (2n). -/
theorem completeness {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (I : Finset (Fin n)) (hI : IsIndepSet G I) :
    IsCheapTalkEquilibrium (profileOfIndep hn G I) ∧
    expectedReceiverUtility (profileOfIndep hn G I) =
      (1 : ℝ) / 2 + (I.card : ℝ) / (2 * (n : ℝ)) := by
  classical
  set p := profileOfIndep hn G I
  have hpos2n : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hposn : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  constructor
  · constructor
    · -- Sender best response
      intro ω σ hπ
      have hσ_eq : σ = (if ω.1 ∈ I then Sum.inl ω else Sum.inr ω.1) := by
        by_contra hne
        simp [p, profileOfIndep, hne] at hπ
      constructor
      · -- σ ∈ supp(π)
        rw [hσ_eq]
        unfold inSupp
        by_cases hω : ω.1 ∈ I
        · simp [p, sigProb_profileOfIndep_inl, hω]; exact hn
        · simp [p, sigProb_profileOfIndep_inr, hω]; exact hn
      · -- σ maximizes senderVal over supp(π)
        intro σ' hσ'
        rw [senderVal_profileOfIndep, senderVal_profileOfIndep, hσ_eq]
        by_cases hω : ω.1 ∈ I
        · -- ω.1 ∈ I: sender gets 1/2
          simp only [hω, ↓reduceIte, uSGraph]
          cases σ' with
          | inl q =>
            have hq : q.1 ∈ I := by
              by_contra hnq
              have : sigProb p (Sum.inl q) = 0 := by
                simp [p, sigProb_profileOfIndep_inl, hnq]
              exact (ne_of_gt hσ') this
            dsimp only
            split_ifs with h1 h2
            · norm_num
            · exact (hI ω.1 hω q.1 hq h2.2).elim
            · norm_num
          | inr v =>
            have hv : v ∉ I := by
              intro hvin
              have : sigProb p (Sum.inr v) = 0 := by
                simp [p, sigProb_profileOfIndep_inr, hvin]
              exact (ne_of_gt hσ') this
            have hne : ω.1 ≠ v := fun h => hv (h ▸ hω)
            simp [hne]
        · -- ω.1 ∉ I: sender gets 1 (global maximum)
          simp only [hω, ↓reduceIte]
          have h1 : uSGraph G ω (Sum.inr ω.1) = 1 := by simp [uSGraph]
          rw [h1]
          exact (uSGraph_mem_unit G ω σ').2
    · -- Receiver best response
      intro σ hσ a ha a'
      have ha_eq : a = σ := by
        by_contra hne
        simp [p, profileOfIndep, hne] at ha
      subst a
      cases σ with
      | inl q =>
        have hq : q.1 ∈ I := by
          by_contra hnq
          have : sigProb p (Sum.inl q) = 0 := by
            simp [p, sigProb_profileOfIndep_inl, hnq]
          exact (ne_of_gt hσ) this
        have hpost : ∀ ω : State n, posterior p (Sum.inl q) ω = if ω = q then 1 else 0 := by
          intro ω
          unfold posterior
          change (1 / (2 * (n : ℝ))) * p.π ω (Sum.inl q) / sigProb p (Sum.inl q) = _
          rw [sigProb_profileOfIndep_inl]
          simp only [hq, ↓reduceIte]
          by_cases hω : ω = q
          · subst hω
            simp [p, profileOfIndep, hq]
            exact Nat.ne_of_gt hn
          · have hπ0 : p.π ω (Sum.inl q) = 0 := by
              simp only [p, profileOfIndep]
              by_cases hωI : ω.1 ∈ I
              · simp [hωI, Ne.symm hω]
              · simp [hωI]
            simp [hπ0, hω]
        cases a' with
        | inl r =>
          rw [receiverVal_uRGraph_inl, receiverVal_uRGraph_inl, hpost q, hpost r]
          by_cases hr : r = q <;> simp [hr]
        | inr v =>
          rw [receiverVal_uRGraph_inl, receiverVal_uRGraph_inr, hpost q,
              hpost (v, false), hpost (v, true)]
          simp only [↓reduceIte]
          split_ifs <;> norm_num
      | inr v =>
        have hv : v ∉ I := by
          intro hvin
          have : sigProb p (Sum.inr v) = 0 := by
            simp [p, sigProb_profileOfIndep_inr, hvin]
          exact (ne_of_gt hσ) this
        have hpost : ∀ ω : State n,
            posterior p (Sum.inr v) ω = if ω.1 = v then (1 : ℝ) / 2 else 0 := by
          intro ω
          unfold posterior
          change (1 / (2 * (n : ℝ))) * p.π ω (Sum.inr v) / sigProb p (Sum.inr v) = _
          rw [sigProb_profileOfIndep_inr]
          simp only [hv, ↓reduceIte]
          by_cases hω : ω.1 = v
          · have hωI : ω.1 ∉ I := hω.symm ▸ hv
            have hπ1 : p.π ω (Sum.inr v) = 1 := by
              simp [p, profileOfIndep, hω, hv]
            simp only [hπ1, mul_one, hω, ↓reduceIte]
            have hpos : (n : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
          · have hπ0 : p.π ω (Sum.inr v) = 0 := by
              simp only [p, profileOfIndep]
              by_cases hωI : ω.1 ∈ I
              · simp [hωI]
              · simp [hωI, Ne.symm hω]
            simp [hπ0, hω]
        have hval : receiverVal p (Sum.inr v) (Sum.inr v) = 1 / 2 := by
          rw [receiverVal_uRGraph_inr, hpost (v, false), hpost (v, true)]
          norm_num
        rw [hval]
        cases a' with
        | inl r =>
          rw [receiverVal_uRGraph_inl, hpost r]
          split_ifs <;> norm_num
        | inr w =>
          rw [receiverVal_uRGraph_inr, hpost (w, false), hpost (w, true)]
          split_ifs <;> norm_num
  · -- Expected receiver utility calculation
    unfold expectedReceiverUtility gameOfGraph
    have hinner : ∀ ω : State n,
        (∑ σ : Action n, p.π ω σ * ∑ a : Action n, p.s σ a * uRGraph n ω a) =
        if ω.1 ∈ I then (1 : ℝ) else 1 / 2 := by
      intro ω
      simp only [p, profileOfIndep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ite_mul, one_mul, zero_mul]
      by_cases hω : ω.1 ∈ I <;> simp [hω, uRGraph]
    simp_rw [hinner]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hsum :
        (∑ x : Fin n, ((if x ∈ I then (1 : ℝ) else 1 / 2) +
                       (if x ∈ I then (1 : ℝ) else 1 / 2))) =
        (n : ℝ) + (I.card : ℝ) := by
      calc
        ∑ x : Fin n, ((if x ∈ I then (1 : ℝ) else 1 / 2) +
                      (if x ∈ I then (1 : ℝ) else 1 / 2))
          = ∑ x : Fin n, ((1 : ℝ) + if x ∈ I then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ I
              · simp [hx]
              · simp [hx]; norm_num
        _ = (∑ _x : Fin n, (1 : ℝ)) + ∑ x : Fin n, (if x ∈ I then (1 : ℝ) else 0) :=
              Finset.sum_add_distrib
        _ = (n : ℝ) + (I.card : ℝ) := by
              simp
    rw [hsum]
    have hpos : (n : ℝ) ≠ 0 := by positivity
    field_simp [hpos]

/-! ## 4. Soundness: Every equilibrium has E[uR] ≤ 1/2 + α(G)/(2n) -/

/-- Lemma 1 (Unique best response): if p_σ(q) > 1/2 then s(a_q | σ) = 1. -/
private lemma unique_br_of_posterior_gt_half {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {Sig : Type*} [Fintype Sig] {p : StrategyProfile (gameOfGraph hn G) Sig}
    (heq : IsCheapTalkEquilibrium p) {σ : Sig} (hσ : inSupp p σ)
    {q : State n} (hq : posterior p σ q > (1 : ℝ) / 2) :
    p.s σ (Sum.inl q) = 1 := by
  have hzero : ∀ a : Action n, a ≠ Sum.inl q → p.s σ a = 0 := by
    intro a hne
    by_contra hnz
    have hpos : 0 < p.s σ a := lt_of_le_of_ne (p.s_nonneg σ a) (Ne.symm hnz)
    have hge : receiverVal p σ a ≥ receiverVal p σ (Sum.inl q) := heq.2 σ hσ a hpos (Sum.inl q)
    rw [receiverVal_uRGraph_inl] at hge
    have hlt : receiverVal p σ a < posterior p σ q := by
      cases a with
      | inl r =>
        rw [receiverVal_uRGraph_inl]
        have hrq : r ≠ q := fun h => hne (by rw [h])
        have hpair : posterior p σ r + posterior p σ q ≤ ∑ ω : State n, posterior p σ ω := by
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (s := ({r, q} : Finset (State n))) (t := Finset.univ)
            (Finset.subset_univ _) (fun ω _ _ => posterior_nonneg p σ ω)
          simpa [Finset.sum_pair hrq] using this
        rw [posterior_sum p hσ] at hpair
        linarith
      | inr v =>
        rw [receiverVal_uRGraph_inr]
        have hpair : posterior p σ (v, false) + posterior p σ (v, true) ≤
            ∑ ω : State n, posterior p σ ω := by
          have hne_pair : (v, false) ≠ (v, true) := by simp
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (s := ({(v, false), (v, true)} : Finset (State n))) (t := Finset.univ)
            (Finset.subset_univ _) (fun ω _ _ => posterior_nonneg p σ ω)
          simpa [Finset.sum_pair hne_pair] using this
        rw [posterior_sum p hσ] at hpair
        linarith
    linarith
  have hsum := p.s_sum σ
  rw [Finset.sum_eq_single (Sum.inl q) (fun a _ hne => hzero a hne) (by simp)] at hsum
  exact hsum

/-- Sender's expected utility equals uS(ω, a_q) when s(a_q | σ) = 1. -/
private lemma senderVal_of_s_eq_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {Sig : Type*} [Fintype Sig] {p : StrategyProfile (gameOfGraph hn G) Sig}
    {σ : Sig} {a₀ : Action n} (hs : p.s σ a₀ = 1) (ω : State n) :
    senderVal p ω σ = uSGraph G ω a₀ := by
  have hzero : ∀ a : Action n, a ≠ a₀ → p.s σ a = 0 := by
    intro a hne
    by_contra hnz
    have hpos : 0 < p.s σ a := lt_of_le_of_ne (p.s_nonneg σ a) (Ne.symm hnz)
    have hpair : p.s σ a + p.s σ a₀ ≤ ∑ a' : Action n, p.s σ a' := by
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (s := ({a, a₀} : Finset (Action n))) (t := Finset.univ)
        (Finset.subset_univ _) (fun a' _ _ => p.s_nonneg σ a')
      simpa [Finset.sum_pair hne] using this
    rw [p.s_sum σ, hs] at hpair
    linarith
  unfold senderVal gameOfGraph
  rw [Finset.sum_eq_single a₀ (fun a _ hne => by simp [hzero a hne]) (by simp)]
  simp [hs]

/-- Theorem 1(2) (Soundness): Every cheap talk equilibrium of G(G) (for any finite signal
    space Sig) achieves expected receiver utility at most 1/2 + α(G) / (2n). -/
theorem soundness {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    {Sig : Type*} [Fintype Sig] {p : StrategyProfile (gameOfGraph hn G) Sig}
    (heq : IsCheapTalkEquilibrium p) :
    expectedReceiverUtility p ≤ (1 : ℝ) / 2 + (indepNumber G : ℝ) / (2 * (n : ℝ)) := by
  classical
  -- Define I_b = { v | ∃ σ ∈ supp(π), posterior p σ (v, b) > 1/2 }
  let I : Bool → Finset (Fin n) := fun b =>
    Finset.univ.filter fun v => ∃ σ : Sig, inSupp p σ ∧ posterior p σ (v, b) > (1 : ℝ) / 2
  -- Lemma 2: Each I_b is an independent set of G
  have hIndep : ∀ b : Bool, IsIndepSet G (I b) := by
    intro b u hu v hv hadj
    obtain ⟨σu, hσu, hpu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨σv, hσv, hpv⟩ := (Finset.mem_filter.mp hv).2
    have hsu : p.s σu (Sum.inl (u, b)) = 1 :=
      unique_br_of_posterior_gt_half hn G heq hσu hpu
    have hsv : p.s σv (Sum.inl (v, b)) = 1 :=
      unique_br_of_posterior_gt_half hn G heq hσv hpv
    have hπv : 0 < p.π (v, b) σv := by
      have hpos_prod : 0 < (gameOfGraph hn G).μ (v, b) * p.π (v, b) σv := by
        rw [← sigProb_mul_posterior]
        exact mul_pos hσv (lt_trans (by norm_num) hpv)
      exact pos_of_mul_pos_right hpos_prod ((gameOfGraph hn G).μ_nonneg (v, b))
    have hbr := (heq.1 (v, b) σv hπv).2 σu hσu
    rw [senderVal_of_s_eq_one hn G hsv (v, b),
        senderVal_of_s_eq_one hn G hsu (v, b)] at hbr
    have hne : v ≠ u := G.ne_of_adj hadj.symm
    have hleft : uSGraph G (v, b) (Sum.inl (v, b)) = (1 : ℝ) / 2 := by
      simp [uSGraph]
    have hright : uSGraph G (v, b) (Sum.inl (u, b)) = (3 : ℝ) / 4 := by
      simp [uSGraph, hne, hadj.symm]
    linarith
  have hcard_le : ∀ b : Bool, (I b).card ≤ indepNumber G :=
    fun b => card_le_indepNumber (hIndep b)
  -- Helper: upper bound on each signal's expected receiver payoff
  have hsig_le : ∀ σ : Sig, inSupp p σ →
      (∑ a : Action n, p.s σ a * receiverVal p σ a) ≤
        (1 : ℝ) / 2 + (1 / 2 : ℝ) * (∑ v ∈ I false, posterior p σ (v, false)) +
                      (1 / 2 : ℝ) * (∑ v ∈ I true, posterior p σ (v, true)) := by
    intro σ hσ
    have hsum_nonneg :
        0 ≤ (1 / 2 : ℝ) * (∑ v ∈ I false, posterior p σ (v, false)) +
            (1 / 2 : ℝ) * (∑ v ∈ I true, posterior p σ (v, true)) := by
      have h0 : 0 ≤ ∑ v ∈ I false, posterior p σ (v, false) :=
        Finset.sum_nonneg fun v _ => posterior_nonneg p σ (v, false)
      have h1 : 0 ≤ ∑ v ∈ I true, posterior p σ (v, true) :=
        Finset.sum_nonneg fun v _ => posterior_nonneg p σ (v, true)
      linarith
    by_cases hbig : ∃ q : State n, posterior p σ q > (1 : ℝ) / 2
    · obtain ⟨q, hq⟩ := hbig
      have hsq : p.s σ (Sum.inl q) = 1 :=
        unique_br_of_posterior_gt_half hn G heq hσ hq
      have hzero : ∀ a : Action n, a ≠ Sum.inl q → p.s σ a = 0 := by
        intro a hne
        by_contra hnz
        have hpos : 0 < p.s σ a := lt_of_le_of_ne (p.s_nonneg σ a) (Ne.symm hnz)
        have hpair : p.s σ a + p.s σ (Sum.inl q) ≤ ∑ a' : Action n, p.s σ a' := by
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (s := ({a, Sum.inl q} : Finset (Action n))) (t := Finset.univ)
            (Finset.subset_univ _) (fun a' _ _ => p.s_nonneg σ a')
          simpa [Finset.sum_pair hne] using this
        rw [p.s_sum σ, hsq] at hpair
        linarith
      have hval : (∑ a : Action n, p.s σ a * receiverVal p σ a) = posterior p σ q := by
        rw [Finset.sum_eq_single (Sum.inl q) (fun a _ hne => by simp [hzero a hne]) (by simp)]
        rw [hsq, one_mul, receiverVal_uRGraph_inl]
      rw [hval]
      have hle1 : posterior p σ q ≤ 1 := by
        have := Finset.single_le_sum (fun ω _ => posterior_nonneg p σ ω) (Finset.mem_univ q)
        rwa [posterior_sum p hσ] at this
      have hmem : q.1 ∈ I q.2 := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, hσ, hq⟩⟩
      cases hqb : q.2
      · have hle_sum : posterior p σ q ≤ ∑ v ∈ I false, posterior p σ (v, false) := by
          have hmem' : q.1 ∈ I false := hqb ▸ hmem
          have heq_q : (q.1, false) = q := Prod.ext rfl hqb.symm
          rw [← heq_q]
          exact Finset.single_le_sum (fun v _ => posterior_nonneg p σ (v, false)) hmem'
        have h1_nn : 0 ≤ ∑ v ∈ I true, posterior p σ (v, true) :=
          Finset.sum_nonneg fun v _ => posterior_nonneg p σ (v, true)
        linarith
      · have hle_sum : posterior p σ q ≤ ∑ v ∈ I true, posterior p σ (v, true) := by
          have hmem' : q.1 ∈ I true := hqb ▸ hmem
          have heq_q : (q.1, true) = q := Prod.ext rfl hqb.symm
          rw [← heq_q]
          exact Finset.single_le_sum (fun v _ => posterior_nonneg p σ (v, true)) hmem'
        have h0_nn : 0 ≤ ∑ v ∈ I false, posterior p σ (v, false) :=
          Finset.sum_nonneg fun v _ => posterior_nonneg p σ (v, false)
        linarith
    · push Not at hbig
      have hall : ∀ a : Action n, receiverVal p σ a ≤ (1 : ℝ) / 2 := by
        intro a
        cases a with
        | inl q =>
          rw [receiverVal_uRGraph_inl]
          exact hbig q
        | inr v =>
          rw [receiverVal_uRGraph_inr]
          have hpair : posterior p σ (v, false) + posterior p σ (v, true) ≤
              ∑ ω : State n, posterior p σ ω := by
            have hne_pair : (v, false) ≠ (v, true) := by simp
            have := Finset.sum_le_sum_of_subset_of_nonneg
              (s := ({(v, false), (v, true)} : Finset (State n))) (t := Finset.univ)
              (Finset.subset_univ _) (fun ω _ _ => posterior_nonneg p σ ω)
            simpa [Finset.sum_pair hne_pair] using this
          rw [posterior_sum p hσ] at hpair
          linarith
      have hw : (∑ a : Action n, p.s σ a * receiverVal p σ a) ≤ (1 : ℝ) / 2 := by
        calc
          ∑ a : Action n, p.s σ a * receiverVal p σ a
            ≤ ∑ a : Action n, p.s σ a * ((1 : ℝ) / 2) :=
                Finset.sum_le_sum fun a _ =>
                  mul_le_mul_of_nonneg_left (hall a) (p.s_nonneg σ a)
          _ = (∑ a : Action n, p.s σ a) * ((1 : ℝ) / 2) := by rw [← Finset.sum_mul]
          _ = (1 : ℝ) / 2 := by rw [p.s_sum σ, one_mul]
      linarith
  -- Sum over all signals using the law of total probability
  rw [expectedReceiverUtility_eq_sum_sig]
  calc
    ∑ σ : Sig, sigProb p σ * ∑ a : Action n, p.s σ a * receiverVal p σ a
      ≤ ∑ σ : Sig, sigProb p σ *
          ((1 : ℝ) / 2 + (1 / 2 : ℝ) * (∑ v ∈ I false, posterior p σ (v, false)) +
                        (1 / 2 : ℝ) * (∑ v ∈ I true, posterior p σ (v, true))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          by_cases hσ : inSupp p σ
          · exact mul_le_mul_of_nonneg_left (hsig_le σ hσ) (sigProb_nonneg p σ)
          · have hz : sigProb p σ = 0 :=
              le_antisymm (not_lt.mp hσ) (sigProb_nonneg p σ)
            simp [hz]
    _ = (1 : ℝ) / 2 * (∑ σ : Sig, sigProb p σ) +
        (1 / 2 : ℝ) * (∑ v ∈ I false, ∑ σ : Sig, sigProb p σ * posterior p σ (v, false)) +
        (1 / 2 : ℝ) * (∑ v ∈ I true, ∑ σ : Sig, sigProb p σ * posterior p σ (v, true)) := by
          have h1 : ∀ σ : Sig,
              sigProb p σ *
                ((1 : ℝ) / 2 + (1 / 2 : ℝ) * (∑ v ∈ I false, posterior p σ (v, false)) +
                                (1 / 2 : ℝ) * (∑ v ∈ I true, posterior p σ (v, true))) =
              (1 : ℝ) / 2 * sigProb p σ +
              (1 / 2 : ℝ) * (∑ v ∈ I false, sigProb p σ * posterior p σ (v, false)) +
              (1 / 2 : ℝ) * (∑ v ∈ I true, sigProb p σ * posterior p σ (v, true)) := by
            intro σ
            have ha : sigProb p σ * ((1 / 2 : ℝ) * ∑ v ∈ I false, posterior p σ (v, false)) =
                (1 / 2 : ℝ) * ∑ v ∈ I false, sigProb p σ * posterior p σ (v, false) := by
              rw [mul_left_comm, Finset.mul_sum]
            have hb : sigProb p σ * ((1 / 2 : ℝ) * ∑ v ∈ I true, posterior p σ (v, true)) =
                (1 / 2 : ℝ) * ∑ v ∈ I true, sigProb p σ * posterior p σ (v, true) := by
              rw [mul_left_comm, Finset.mul_sum]
            rw [mul_add, mul_add, ha, hb, mul_comm (sigProb p σ) ((1 : ℝ) / 2)]
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          · congr 1
            refine congrArg ((1 / 2 : ℝ) * ·) ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
          · refine congrArg ((1 / 2 : ℝ) * ·) ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
    _ = (1 : ℝ) / 2 + (1 / 2 : ℝ) * ((I false).card * (1 / (2 * (n : ℝ)))) +
                      (1 / 2 : ℝ) * ((I true).card * (1 / (2 * (n : ℝ)))) := by
          rw [sum_sigProb]
          simp_rw [sum_sigProb_mul_posterior]
          simp [gameOfGraph, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 : ℝ) / 2 + (1 / 2 : ℝ) * ((indepNumber G : ℝ) * (1 / (2 * (n : ℝ)))) +
                      (1 / 2 : ℝ) * ((indepNumber G : ℝ) * (1 / (2 * (n : ℝ)))) := by
          have h0 : ((I false).card : ℝ) ≤ (indepNumber G : ℝ) := by exact_mod_cast hcard_le false
          have h1 : ((I true).card : ℝ) ≤ (indepNumber G : ℝ) := by exact_mod_cast hcard_le true
          have hpos : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
          nlinarith
    _ = (1 : ℝ) / 2 + (indepNumber G : ℝ) / (2 * (n : ℝ)) := by
          ring

/-! ## 5. Clause-literal conflict graph for 3CNF formulas (Proposition 2) -/

/-- A literal: variable index paired with polarity (true = positive, false = negated). -/
abbrev Literal (V : Type*) := V × Bool

/-- Two literals are complementary if they refer to the same variable with opposite polarity. -/
def isComplementary {V : Type*} (l₁ l₂ : Literal V) : Prop :=
  l₁.1 = l₂.1 ∧ l₁.2 ≠ l₂.2

/-- A 3CNF formula with m clauses, each containing 3 literals. -/
abbrev Formula3CNF (m : ℕ) (V : Type*) := Fin m → Fin 3 → Literal V

/-- Truth value of a literal under an assignment τ : V → Bool. -/
def evalLit {V : Type*} (τ : V → Bool) (l : Literal V) : Bool :=
  if l.2 then τ l.1 else !(τ l.1)

/-- Whether clause j is satisfied by assignment τ. -/
def clauseSat {m : ℕ} {V : Type*} (φ : Formula3CNF m V) (τ : V → Bool) (j : Fin m) : Prop :=
  ∃ r : Fin 3, evalLit τ (φ j r) = true

/-- Number of clauses satisfied by assignment τ. -/
noncomputable def satCount {m : ℕ} {V : Type*} (φ : Formula3CNF m V) (τ : V → Bool) : ℕ :=
  open Classical in
  (Finset.univ.filter (clauseSat φ τ)).card

/-- Max-3SAT(φ): maximum number of clauses simultaneously satisfiable. -/
noncomputable def maxSat {m : ℕ} {V : Type*} [Fintype V] (φ : Formula3CNF m V) : ℕ :=
  open Classical in
  (Finset.univ : Finset (V → Bool)).sup (satCount φ)

/-- The clause-literal conflict graph G(φ) on Fin m × Fin 3 (3m vertices). -/
def conflictGraph {m : ℕ} {V : Type*} (φ : Formula3CNF m V) : SimpleGraph (Fin m × Fin 3) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ isComplementary (φ u.1 u.2) (φ v.1 v.2))
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with hc | ⟨hv, hb⟩
    · exact Or.inl hc.symm
    · exact Or.inr ⟨hv.symm, hb.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Helper: reindex independence number along an equivalence of vertex types. -/
private lemma indepNumber_conflictGraph_eq_maxSat {m : ℕ} {V : Type*} [Fintype V]
    (φ : Formula3CNF m V) :
    (∀ I : Finset (Fin m × Fin 3),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (conflictGraph φ).Adj u v) → I.card ≤ maxSat φ) ∧
    (∃ I : Finset (Fin m × Fin 3),
      (∀ u ∈ I, ∀ v ∈ I, ¬ (conflictGraph φ).Adj u v) ∧ I.card = maxSat φ) := by
  classical
  constructor
  · -- Soundness: independent set of size k ⇒ assignment satisfying k clauses
    intro I hI
    let τ : V → Bool := fun x =>
      if ∃ u ∈ I, (φ u.1 u.2).1 = x ∧ (φ u.1 u.2).2 = true then true else false
    have hsat : ∀ u ∈ I, clauseSat φ τ u.1 := by
      intro u hu
      refine ⟨u.2, ?_⟩
      unfold evalLit
      cases hp : (φ u.1 u.2).2
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
        simp only [τ, ite_eq_right_iff, Bool.true_eq_false, imp_false]
        rintro ⟨v, hv, hvar, hpol⟩
        have hcomp : isComplementary (φ u.1 u.2) (φ v.1 v.2) :=
          ⟨hvar.symm, by rw [hp, hpol]; decide⟩
        have hne : u ≠ v := fun heq => by subst heq; exact hcomp.2 rfl
        exact hI u hu v hv ⟨hne, Or.inr hcomp⟩
      · simp only [↓reduceIte, τ]
        have hex : ∃ v ∈ I, (φ v.1 v.2).1 = (φ u.1 u.2).1 ∧ (φ v.1 v.2).2 = true :=
          ⟨u, hu, rfl, hp⟩
        simp [hex]
    have hinj : Set.InjOn Prod.fst (I : Set (Fin m × Fin 3)) := by
      intro u hu v hv hfst
      by_contra hne
      exact hI u hu v hv ⟨hne, Or.inl hfst⟩
    have hcard : I.card ≤ satCount φ τ := by
      unfold satCount
      calc
        I.card = (I.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (clauseSat φ τ)).card := by
            refine Finset.card_le_card fun j hj => ?_
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsat u hu⟩
    exact hcard.trans (Finset.le_sup (f := satCount φ) (Finset.mem_univ τ))
  · -- Completeness: optimal assignment satisfying k clauses ⇒ independent set of size k
    have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
    obtain ⟨τ, _, hτmax⟩ := Finset.exists_mem_eq_sup _ hne (satCount φ)
    let S := Finset.univ.filter (clauseSat φ τ)
    have hpick : ∀ j : Fin m, j ∈ S → ∃ r : Fin 3, evalLit τ (φ j r) = true :=
      fun j hj => (Finset.mem_filter.mp hj).2
    let f : Fin m → Fin m × Fin 3 := fun j =>
      if h : j ∈ S then (j, Classical.choose (hpick j h)) else (j, ⟨0, by decide⟩)
    let I := S.image f
    refine ⟨I, ?_, ?_⟩
    · intro u hu v hv hadj
      obtain ⟨ju, hju, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨jv, hjv, rfl⟩ := Finset.mem_image.mp hv
      have hfu : (f ju).1 = ju := by simp [f, hju]
      have hfv : (f jv).1 = jv := by simp [f, hjv]
      rcases hadj.2 with hc | ⟨hvar, hpol⟩
      · have hjj : ju = jv := by rwa [hfu, hfv] at hc
        exact hadj.1 (by rw [hjj])
      · have htu : evalLit τ (φ (f ju).1 (f ju).2) = true := by
          simp only [f, hju, ↓reduceDIte]
          exact Classical.choose_spec (hpick ju hju)
        have htv : evalLit τ (φ (f jv).1 (f jv).2) = true := by
          simp only [f, hjv, ↓reduceDIte]
          exact Classical.choose_spec (hpick jv hjv)
        unfold evalLit at htu htv
        rw [← hvar] at htv
        cases hb1 : (φ (f ju).1 (f ju).2).2 <;> cases hb2 : (φ (f jv).1 (f jv).2).2
        · exact hpol (by rw [hb1, hb2])
        · rw [hb1] at htu; rw [hb2] at htv
          simp at htu htv
          exact absurd htv (by rw [htu]; decide)
        · rw [hb1] at htu; rw [hb2] at htv
          simp at htu htv
          exact absurd htu (by rw [htv]; decide)
        · exact hpol (by rw [hb1, hb2])
    · have hinj : Set.InjOn f (S : Set (Fin m)) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        have h1 : (f j₁).1 = j₁ := by dsimp [f]; split_ifs <;> rfl
        have h2 : (f j₂).1 = j₂ := by dsimp [f]; split_ifs <;> rfl
        rw [← h1, ← h2, hEq]
      calc
        I.card = S.card := Finset.card_image_of_injOn hinj
        _ = satCount φ τ := rfl
        _ = maxSat φ := hτmax.symm

/-! ## 6. Strict separation for additive 1/7620 and multiplicative 1 - 1/7620 (Corollaries 3 & 4) -/

/-- Exact thresholds from Lemma A.1 with ε = 1/20 and m = 1016 * M clauses. -/
theorem gap_from_max3sat {M : ℕ} (hM : 0 < M) {V : Type*} [Fintype V]
    (φ : Formula3CNF (1016 * M) V) :
    let e : Fin (1016 * M) × Fin 3 ≃ Fin (3 * (1016 * M)) :=
      finProdFinEquiv.trans (finCongr (by ring))
    let G : SimpleGraph (Fin (3 * (1016 * M))) :=
      { Adj := fun u v => (conflictGraph φ).Adj (e.symm u) (e.symm v)
        symm := ⟨fun _ _ h => (conflictGraph φ).symm.symm _ _ h⟩
        loopless := ⟨fun _ h => (conflictGraph φ).loopless.irrefl _ h⟩ }
    let hn : 0 < 3 * (1016 * M) := by omega
    ((maxSat φ : ℝ) ≥ (1016 - (1 : ℝ) / 20) * (M : ℝ) →
      ∃ p : StrategyProfile (gameOfGraph hn G) (Action (3 * (1016 * M))),
        IsCheapTalkEquilibrium p ∧
        expectedReceiverUtility p ≥ (1 : ℝ) / 2 + 6773 / 40640) ∧
    ((maxSat φ : ℝ) ≤ (1015 + (1 : ℝ) / 20) * (M : ℝ) →
      ∀ {Sig : Type*} [Fintype Sig] (p : StrategyProfile (gameOfGraph hn G) Sig),
        IsCheapTalkEquilibrium p →
        expectedReceiverUtility p ≤ (1 : ℝ) / 2 + 6767 / 40640) := by
  intro e G hn
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hred := indepNumber_conflictGraph_eq_maxSat φ
  constructor
  · -- Case (A1): maxSat φ ≥ (1016 - 1/20) * M ⇒ ∃ equilibrium with E[uR] ≥ 1/2 + 6773/40640
    intro hA1
    obtain ⟨I₀, hI₀, hcard₀⟩ := hred.2
    let I : Finset (Fin (3 * (1016 * M))) := I₀.image e
    have hI : IsIndepSet G I := by
      intro u hu v hv hadj
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
      have : (conflictGraph φ).Adj u₀ v₀ := by
        simpa [G] using hadj
      exact hI₀ u₀ hu₀ v₀ hv₀ this
    have hcard : I.card = maxSat φ := by
      rw [Finset.card_image_of_injective I₀ e.injective, hcard₀]
    obtain ⟨heq, hval⟩ := completeness hn G I hI
    refine ⟨profileOfIndep hn G I, heq, ?_⟩
    rw [hval, hcard]
    have hdenom : (2 * ((3 * (1016 * M) : ℕ) : ℝ)) = 6096 * (M : ℝ) := by
      push_cast; ring
    rw [hdenom]
    have hdiv : (6773 / 40640 : ℝ) ≤ (maxSat φ : ℝ) / (6096 * (M : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  · -- Case (A2): maxSat φ ≤ (1015 + 1/20) * M ⇒ ∀ equilibrium, E[uR] ≤ 1/2 + 6767/40640
    intro hA2 Sig _ p heq
    have hsnd := soundness hn G heq
    have hindep_le : indepNumber G ≤ maxSat φ := by
      obtain ⟨I, hI, hcard⟩ := exists_max_indepSet G
      let I₀ : Finset (Fin (1016 * M) × Fin 3) := I.image e.symm
      have hI₀ : ∀ u ∈ I₀, ∀ v ∈ I₀, ¬ (conflictGraph φ).Adj u v := by
        intro u hu v hv hadj
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        exact hI u' hu' v' hv' hadj
      have hcard₀ : I₀.card = I.card := Finset.card_image_of_injective I e.symm.injective
      rw [← hcard, ← hcard₀]
      exact hred.1 I₀ hI₀
    have hdenom : (2 * ((3 * (1016 * M) : ℕ) : ℝ)) = 6096 * (M : ℝ) := by
      push_cast; ring
    rw [hdenom] at hsnd
    have hdiv : (indepNumber G : ℝ) / (6096 * (M : ℝ)) ≤ (6767 / 40640 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hcast : (indepNumber G : ℝ) ≤ (maxSat φ : ℝ) := by exact_mod_cast hindep_le
      nlinarith
    linarith

/-- Corollary 3 (additive constant) and Corollary 4 (multiplicative factor):
    the two thresholds differ by 3/20320 > 1/7620, and multiplicatively
    1/2 + 6767/40640 < (1 - 1/7620) * (1/2 + 6773/40640). -/
theorem additive_and_multiplicative_gap :
    ((1 : ℝ) / 2 + 6773 / 40640) - ((1 : ℝ) / 2 + 6767 / 40640) = 3 / 20320 ∧
    (1 : ℝ) / 7620 < 3 / 20320 ∧
    ((1 : ℝ) / 2 + 6767 / 40640) < (1 - (1 : ℝ) / 7620) * ((1 : ℝ) / 2 + 6773 / 40640) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Strict separation for any additive (1/7620)-optimal equilibrium (any finite signal type):
    under the Lemma A.1 promise with ε = 1/20, U(p) > 1/2 + 6767/40640 iff case (A1) holds. -/
theorem additive_approx_separates {M : ℕ} (hM : 0 < M) {V : Type*} [Fintype V]
    (φ : Formula3CNF (1016 * M) V)
    (hprom : (maxSat φ : ℝ) ≥ (1016 - (1 : ℝ) / 20) * (M : ℝ) ∨
             (maxSat φ : ℝ) ≤ (1015 + (1 : ℝ) / 20) * (M : ℝ)) :
    let e : Fin (1016 * M) × Fin 3 ≃ Fin (3 * (1016 * M)) :=
      finProdFinEquiv.trans (finCongr (by ring))
    let G : SimpleGraph (Fin (3 * (1016 * M))) :=
      { Adj := fun u v => (conflictGraph φ).Adj (e.symm u) (e.symm v)
        symm := ⟨fun _ _ h => (conflictGraph φ).symm.symm _ _ h⟩
        loopless := ⟨fun _ h => (conflictGraph φ).loopless.irrefl _ h⟩ }
    let hn : 0 < 3 * (1016 * M) := by omega
    ∀ {Sig : Type*} [Fintype Sig] (p : StrategyProfile (gameOfGraph hn G) Sig),
      IsCheapTalkEquilibrium p →
      (∀ q : StrategyProfile (gameOfGraph hn G) (Action (3 * (1016 * M))),
        IsCheapTalkEquilibrium q →
        expectedReceiverUtility p ≥ expectedReceiverUtility q - (1 : ℝ) / 7620) →
      (expectedReceiverUtility p > (1 : ℝ) / 2 + 6767 / 40640 ↔
        (maxSat φ : ℝ) ≥ (1016 - (1 : ℝ) / 20) * (M : ℝ)) := by
  intro e G hn Sig _ p heq happrox
  have hgap := gap_from_max3sat hM φ
  constructor
  · intro hgt
    rcases hprom with h1 | h2
    · exact h1
    · have hle := hgap.2 h2 p heq
      linarith
  · intro h1
    obtain ⟨q, hqeq, hqval⟩ := hgap.1 h1
    have hp := happrox q hqeq
    linarith

/-- Strict separation for any multiplicative (1 - 1/7620)-optimal equilibrium (any finite signal type):
    under the Lemma A.1 promise with ε = 1/20, U(p) > 1/2 + 6767/40640 iff case (A1) holds. -/
theorem multiplicative_approx_separates {M : ℕ} (hM : 0 < M) {V : Type*} [Fintype V]
    (φ : Formula3CNF (1016 * M) V)
    (hprom : (maxSat φ : ℝ) ≥ (1016 - (1 : ℝ) / 20) * (M : ℝ) ∨
             (maxSat φ : ℝ) ≤ (1015 + (1 : ℝ) / 20) * (M : ℝ)) :
    let e : Fin (1016 * M) × Fin 3 ≃ Fin (3 * (1016 * M)) :=
      finProdFinEquiv.trans (finCongr (by ring))
    let G : SimpleGraph (Fin (3 * (1016 * M))) :=
      { Adj := fun u v => (conflictGraph φ).Adj (e.symm u) (e.symm v)
        symm := ⟨fun _ _ h => (conflictGraph φ).symm.symm _ _ h⟩
        loopless := ⟨fun _ h => (conflictGraph φ).loopless.irrefl _ h⟩ }
    let hn : 0 < 3 * (1016 * M) := by omega
    ∀ {Sig : Type*} [Fintype Sig] (p : StrategyProfile (gameOfGraph hn G) Sig),
      IsCheapTalkEquilibrium p →
      (∀ q : StrategyProfile (gameOfGraph hn G) (Action (3 * (1016 * M))),
        IsCheapTalkEquilibrium q →
        expectedReceiverUtility p ≥ (1 - (1 : ℝ) / 7620) * expectedReceiverUtility q) →
      (expectedReceiverUtility p > (1 : ℝ) / 2 + 6767 / 40640 ↔
        (maxSat φ : ℝ) ≥ (1016 - (1 : ℝ) / 20) * (M : ℝ)) := by
  intro e G hn Sig _ p heq happrox
  have hgap := gap_from_max3sat hM φ
  constructor
  · intro hgt
    rcases hprom with h1 | h2
    · exact h1
    · have hle := hgap.2 h2 p heq
      linarith
  · intro h1
    obtain ⟨q, hqeq, hqval⟩ := hgap.1 h1
    have hp := happrox q hqeq
    have hmul : (1 : ℝ) / 2 + 6767 / 40640 <
        (1 - (1 : ℝ) / 7620) * ((1 : ℝ) / 2 + 6773 / 40640) :=
      additive_and_multiplicative_gap.2.2
    nlinarith

#print axioms completeness
#print axioms soundness
#print axioms gap_from_max3sat
#print axioms additive_and_multiplicative_gap
#print axioms additive_approx_separates
#print axioms multiplicative_approx_separates

end BabichenkoCheapTalkReceiver
