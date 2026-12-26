import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

open Finset MeasureTheory

set_option linter.unusedSectionVars false

namespace PartialCommitment

variable {Ω A M : Type} [Fintype Ω] [Fintype A] [Fintype M]

/-- `s x` is a probability distribution on `Y` for every `x`. -/
def IsStrategy {X Y : Type} [Fintype Y] (s : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ s x y) ∧ ∀ x, ∑ y, s x y = 1

/-- Expected payoff from a messaging strategy `σ`, an action strategy `ρ`, prior `μ`, utility `u`. -/
def EU (μ : Ω → ℝ) (u : A → Ω → ℝ) (σ : Ω → M → ℝ) (ρ : M → A → ℝ) : ℝ :=
  ∑ ω, ∑ m, ∑ a, μ ω * σ ω m * ρ m a * u a ω

/-- `σ'` has the same distribution of messages as `σ`: `σ' ∈ D(σ)`. -/
def SameCurve (μ : Ω → ℝ) (σ σ' : Ω → M → ℝ) : Prop :=
  ∀ m, ∑ ω, μ ω * σ' ω m = ∑ ω, μ ω * σ ω m

/-- Receiver best responds (R-BR). -/
def ReceiverBR (μ : Ω → ℝ) (uR : A → Ω → ℝ) (σ : Ω → M → ℝ) (ρ : M → A → ℝ) : Prop :=
  ∀ ρ', IsStrategy ρ' → EU μ uR σ ρ' ≤ EU μ uR σ ρ

/-- Cheap-talk equilibrium: both best respond. -/
def CheapTalkEq (μ : Ω → ℝ) (uS uR : A → Ω → ℝ) (σ : Ω → M → ℝ) (ρ : M → A → ℝ) : Prop :=
  IsStrategy σ ∧ IsStrategy ρ ∧ (∀ σ', IsStrategy σ' → EU μ uS σ' ρ ≤ EU μ uS σ ρ) ∧
    ReceiverBR μ uR σ ρ

/-- Curve equilibrium: Sender cannot gain by a strategy with the same distribution of messages. -/
def CurveEq (μ : Ω → ℝ) (uS uR : A → Ω → ℝ) (σ : Ω → M → ℝ) (ρ : M → A → ℝ) : Prop :=
  IsStrategy σ ∧ IsStrategy ρ ∧
    (∀ σ', IsStrategy σ' → SameCurve μ σ σ' → EU μ uS σ' ρ ≤ EU μ uS σ ρ) ∧
    ReceiverBR μ uR σ ρ

/-- Every state sends one message for sure. -/
def Partitional (σ : Ω → M → ℝ) : Prop := ∀ ω, ∃ m, σ ω m = 1

variable (M) in
/-- Cheap-talk payoff: the best payoff of Sender in a cheap-talk equilibrium. -/
noncomputable def cheapTalkPayoff (μ : Ω → ℝ) (uS uR : A → Ω → ℝ) : ℝ :=
  sSup {x | ∃ (σ : Ω → M → ℝ) (ρ : M → A → ℝ), CheapTalkEq μ uS uR σ ρ ∧ x = EU μ uS σ ρ}

variable (M) in
/-- Curve payoff: the best payoff of Sender in a curve equilibrium. -/
noncomputable def curvePayoff (μ : Ω → ℝ) (uS uR : A → Ω → ℝ) : ℝ :=
  sSup {x | ∃ (σ : Ω → M → ℝ) (ρ : M → A → ℝ), CurveEq μ uS uR σ ρ ∧ x = EU μ uS σ ρ}

variable (M) in
/-- Curve partitional payoff: the best payoff of Sender in a partitional curve equilibrium. -/
noncomputable def curvePartitionalPayoff (μ : Ω → ℝ) (uS uR : A → Ω → ℝ) : ℝ :=
  sSup {x | ∃ (σ : Ω → M → ℝ) (ρ : M → A → ℝ),
    CurveEq μ uS uR σ ρ ∧ Partitional σ ∧ x = EU μ uS σ ρ}

/-- Partitional-unique-response: after learning that the state lies in a non-empty set,
no two actions are equally good for Receiver. -/
def PUR (μ : Ω → ℝ) (uR : A → Ω → ℝ) : Prop :=
  ∀ S : Finset Ω, S.Nonempty → ∀ a a', a ≠ a' → ∑ ω ∈ S, μ ω * uR a ω ≠ ∑ ω ∈ S, μ ω * uR a' ω

/-! ### Potentials: if no circulation gains, there are prices -/

lemma exists_potential {J : Type} [Fintype J] [DecidableEq J] (S : Finset J) :
    ∀ w : J → J → ℝ,
    (∀ c : J → J → ℝ, (∀ i j, 0 ≤ c i j) → (∀ i j, c i j ≠ 0 → i ∈ S ∧ j ∈ S) →
      (∀ i, ∑ j, c i j = ∑ j, c j i) → ∑ i, ∑ j, c i j * w i j ≤ 0) →
    ∃ p : J → ℝ, ∀ i ∈ S, ∀ j ∈ S, p i + w i j ≤ p j := by
  induction S using Finset.induction_on with
  | empty => intro w _; exact ⟨fun _ => 0, by simp⟩
  | insert v S hv ih =>
    intro w hw
    classical
    have hvv : w v v ≤ 0 := by
      have := hw (fun i j => if i = v then (if j = v then 1 else 0) else 0)
        (by intro i j; split_ifs <;> norm_num)
        (by
          intro i j h
          by_cases hi : i = v <;> by_cases hj : j = v <;> simp_all)
        (by intro i; by_cases hi : i = v <;> simp [hi])
      simpa using this
    obtain ⟨p, hp⟩ := ih (fun i j => max (w i j) (w i v + w v j)) (by
      intro c hc0 hcS hcb
      let c1 : J → J → ℝ := fun i j => if w i j < w i v + w v j then 0 else c i j
      let c2 : J → J → ℝ := fun i j => if w i j < w i v + w v j then c i j else 0
      have hsum : ∀ i j, c1 i j + c2 i j = c i j := by
        intro i j; simp only [c1, c2]; split_ifs <;> simp
      have h1 : ∀ i j, 0 ≤ c1 i j := by
        intro i j; simp only [c1]; split_ifs; exacts [le_rfl, hc0 i j]
      have h2 : ∀ i j, 0 ≤ c2 i j := by
        intro i j; simp only [c2]; split_ifs; exacts [hc0 i j, le_rfl]
      have h1S : ∀ i j, c1 i j ≠ 0 → i ∈ S ∧ j ∈ S := by
        intro i j h; apply hcS; intro h0; apply h; simp only [c1]; split_ifs <;> simp [h0]
      have h2S : ∀ i j, c2 i j ≠ 0 → i ∈ S ∧ j ∈ S := by
        intro i j h; apply hcS; intro h0; apply h; simp only [c2]; split_ifs <;> simp [h0]
      let R : J → ℝ := fun i => ∑ j, c2 i j
      let K : J → ℝ := fun j => ∑ i, c2 i j
      have hR : ∀ i, 0 ≤ R i := fun i => Finset.sum_nonneg fun j _ => h2 i j
      have hK : ∀ i, 0 ≤ K i := fun i => Finset.sum_nonneg fun j _ => h2 j i
      have hRS : ∀ i, R i ≠ 0 → i ∈ S := by
        intro i h
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact (h2S i j hj).1
      have hKS : ∀ i, K i ≠ 0 → i ∈ S := by
        intro i h
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact (h2S j i hj).2
      have hRK : ∑ i, R i = ∑ j, K j := Finset.sum_comm
      have key := hw (fun i j => c1 i j + (if j = v then R i else 0) + (if i = v then K j else 0))
        (by
          intro i j
          have a1 := h1 i j; have a2 := hR i; have a3 := hK j
          split_ifs <;> linarith)
        (by
          intro i j h
          by_cases e1 : c1 i j = 0
          · by_cases e2 : (if j = v then R i else 0) = 0
            · have e3 : (if i = v then K j else 0) ≠ 0 := by
                intro e3; apply h; simp only [e1, e2, e3, add_zero]
              have hi : i = v := by by_contra hi; simp [hi] at e3
              have : K j ≠ 0 := by simpa [hi] using e3
              exact ⟨by simp [hi], Finset.mem_insert_of_mem (hKS j this)⟩
            · have hj : j = v := by by_contra hj; simp [hj] at e2
              have : R i ≠ 0 := by simpa [hj] using e2
              exact ⟨Finset.mem_insert_of_mem (hRS i this), by simp [hj]⟩
          · exact ⟨Finset.mem_insert_of_mem (h1S i j e1).1,
              Finset.mem_insert_of_mem (h1S i j e1).2⟩)
        (by
          intro i
          have hb := hcb i
          have e1 : ∑ j, c i j = ∑ j, c1 i j + R i := by
            simp only [R, ← Finset.sum_add_distrib, hsum]
          have e2 : ∑ j, c j i = ∑ j, c1 j i + K i := by
            simp only [K, ← Finset.sum_add_distrib, hsum]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          by_cases hi : i = v
          · subst hi; simp only [ite_true]; linarith
          · simp only [hi, ite_false, Finset.sum_const_zero]; linarith)
      have e : ∑ i, ∑ j, (c1 i j + (if j = v then R i else 0) + (if i = v then K j else 0)) * w i j
          = ∑ i, ∑ j, c i j * max (w i j) (w i v + w v j) := by
        have a1 : ∑ i, ∑ j, (c1 i j + (if j = v then R i else 0) + (if i = v then K j else 0)) * w i j
            = ∑ i, ∑ j, c1 i j * w i j + ∑ i, R i * w i v + ∑ j, K j * w v j := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          congr 1
          rw [Finset.sum_comm]
          simp
        have a2 : ∑ i, R i * w i v = ∑ i, ∑ j, c2 i j * w i v := by
          simp only [R, Finset.sum_mul]
        have a3 : ∑ j, K j * w v j = ∑ i, ∑ j, c2 i j * w v j := by
          simp only [K, Finset.sum_mul]; exact Finset.sum_comm
        rw [a1, a2, a3]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [c1, c2]
        split_ifs with h
        · rw [max_eq_right h.le]; ring
        · rw [max_eq_left (not_lt.mp h)]; ring
      rw [e] at key
      exact key)
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => 0, by simpa using hvv⟩
    · refine ⟨Function.update p v (S.sup' hS fun i => p i + w i v), ?_⟩
      have hne : ∀ i ∈ S, i ≠ v := fun i hi h => hv (h ▸ hi)
      intro i hi j hj
      rw [Finset.mem_insert] at hi hj
      rcases hi with rfl | hi <;> rcases hj with rfl | hj
      · linarith
      · rw [Function.update_self, Function.update_of_ne (hne j hj)]
        have : S.sup' hS (fun k => p k + w k i) ≤ p j - w i j := by
          apply Finset.sup'_le
          intro k hk
          have := hp k hk j hj
          have := le_max_right (w k j) (w k i + w i j)
          linarith
        linarith
      · rw [Function.update_self, Function.update_of_ne (hne i hi)]
        exact Finset.le_sup' (fun k => p k + w k j) hi
      · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne j hj)]
        have := hp i hi j hj
        have := le_max_left (w i j) (w i v + w v j)
        linarith

/-! ### Payoffs written by state and by message -/

/-- Payoff in state `ω` after message `m`. -/
def V (u : A → Ω → ℝ) (ρ : M → A → ℝ) (m : M) (ω : Ω) : ℝ := ∑ a, ρ m a * u a ω

/-- Weight of message `m` times the expected payoff of action `a` after it. -/
def G (μ : Ω → ℝ) (u : A → Ω → ℝ) (σ : Ω → M → ℝ) (m : M) (a : A) : ℝ :=
  ∑ ω, μ ω * σ ω m * u a ω

lemma EU_state (μ : Ω → ℝ) (u : A → Ω → ℝ) (σ : Ω → M → ℝ) (ρ : M → A → ℝ) :
    EU μ u σ ρ = ∑ ω, ∑ m, μ ω * σ ω m * V u ρ m ω := by
  unfold EU V
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma EU_msg (μ : Ω → ℝ) (u : A → Ω → ℝ) (σ : Ω → M → ℝ) (ρ : M → A → ℝ) :
    EU μ u σ ρ = ∑ m, ∑ a, ρ m a * G μ u σ m a := by
  unfold EU G
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

section core
variable [DecidableEq Ω] [DecidableEq A] [DecidableEq M]

/-- State `ω` sends the message `f ω` for sure. -/
def pt (f : Ω → M) : Ω → M → ℝ := fun ω m => if m = f ω then 1 else 0

lemma pt_strategy (f : Ω → M) : IsStrategy (pt f) :=
  ⟨fun ω m => by unfold pt; split_ifs <;> norm_num, fun ω => by simp [pt]⟩

lemma strategy_eq_ite {X Y : Type} [Fintype Y] [DecidableEq Y] {s : X → Y → ℝ}
    (hs : IsStrategy s) {x : X} {y0 : Y} (h : s x y0 = 1) (y : Y) :
    s x y = if y = y0 then 1 else 0 := by
  split_ifs with hy
  · rw [hy, h]
  · have h1 := hs.2 x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0), h] at h1
    have h2 : ∑ z ∈ univ.erase y0, s x z = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hs.1 x z).1 h2 y
      (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)

lemma partitional_eq_pt {σ : Ω → M → ℝ} (hs : IsStrategy σ) (hp : Partitional σ) :
    ∃ f : Ω → M, σ = pt f := by
  choose f hf using hp
  exact ⟨f, by funext ω m; exact strategy_eq_ite hs (hf ω) m⟩

lemma EU_pt (μ : Ω → ℝ) (u : A → Ω → ℝ) (f : Ω → M) (ρ : M → A → ℝ) :
    EU μ u (pt f) ρ = ∑ ω, μ ω * V u ρ (f ω) ω := by
  rw [EU_state]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [pt]

lemma G_pt (μ : Ω → ℝ) (u : A → Ω → ℝ) (f : Ω → M) (m : M) (a : A) :
    G μ u (pt f) m a = ∑ ω ∈ univ.filter (fun ω => f ω = m), μ ω * u a ω := by
  unfold G pt
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : f ω = m
  · simp [h]
  · simp [h, Ne.symm h]

/-- After every message the action strategy does at least as well as any action. -/
lemma obedient {μ : Ω → ℝ} {uR : A → Ω → ℝ} {σ : Ω → M → ℝ} {ρ : M → A → ℝ}
    (hρ : IsStrategy ρ) (h : ReceiverBR μ uR σ ρ) (m : M) (b : A) :
    G μ uR σ m b ≤ ∑ a, ρ m a * G μ uR σ m a := by
  have h1 := h (fun m' a => if m' = m then (if a = b then 1 else 0) else ρ m' a)
    ⟨fun m' a => by
        by_cases h : m' = m
        · simp only [h, ite_true]; split_ifs <;> norm_num
        · simp only [h, ite_false]; exact hρ.1 m' a,
      fun m' => by
        by_cases h : m' = m
        · simp [h]
        · simp only [h, ite_false]; exact hρ.2 m'⟩
  rw [EU_msg, EU_msg, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
    ← Finset.add_sum_erase _ (fun m => ∑ a, ρ m a * G μ uR σ m a) (Finset.mem_univ m)] at h1
  have h2 : ∑ x ∈ univ.erase m, ∑ a, (if x = m then (if a = b then (1:ℝ) else 0) else ρ x a) *
      G μ uR σ x a = ∑ x ∈ univ.erase m, ∑ a, ρ x a * G μ uR σ x a := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [Finset.ne_of_mem_erase hx]
  rw [h2] at h1
  have h3 : ∑ a, (if m = m then (if a = b then (1:ℝ) else 0) else ρ m a) * G μ uR σ m a
      = G μ uR σ m b := by simp
  rw [h3] at h1
  linarith

lemma receiverBR_of {μ : Ω → ℝ} {uR : A → Ω → ℝ} {σ : Ω → M → ℝ} {ρ : M → A → ℝ}
    (h : ∀ m b, G μ uR σ m b ≤ ∑ a, ρ m a * G μ uR σ m a) : ReceiverBR μ uR σ ρ := by
  intro ρ' hρ'
  rw [EU_msg, EU_msg]
  refine Finset.sum_le_sum fun m _ => ?_
  calc ∑ a, ρ' m a * G μ uR σ m a
      ≤ ∑ a, ρ' m a * ∑ a', ρ m a' * G μ uR σ m a' :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h m a) (hρ'.1 m a)
    _ = ∑ a', ρ m a' * G μ uR σ m a' := by rw [← Finset.sum_mul, hρ'.2 m, one_mul]

/-- If one action is strictly best after `m`, Receiver takes it for sure. -/
lemma pure_of_strict {μ : Ω → ℝ} {uR : A → Ω → ℝ} {σ : Ω → M → ℝ} {ρ : M → A → ℝ}
    (hρ : IsStrategy ρ) (h : ReceiverBR μ uR σ ρ) (m : M) (b : A)
    (hb : ∀ a, a ≠ b → G μ uR σ m a < G μ uR σ m b) (a : A) :
    ρ m a = if a = b then 1 else 0 := by
  have hz : ∀ a, a ≠ b → ρ m a = 0 := by
    have h1 := obedient hρ h m b
    have h2 : ∑ a, ρ m a * (G μ uR σ m b - G μ uR σ m a) ≤ 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hρ.2 m]; linarith
    have hn : ∀ a ∈ (univ : Finset A), 0 ≤ ρ m a * (G μ uR σ m b - G μ uR σ m a) := by
      intro a _
      by_cases e : a = b
      · simp [e]
      · exact mul_nonneg (hρ.1 m a) (by linarith [hb a e])
    intro a e
    have := (Finset.sum_eq_zero_iff_of_nonneg hn).1
      (le_antisymm h2 (Finset.sum_nonneg hn)) a (Finset.mem_univ a)
    rcases mul_eq_zero.1 this with h3 | h3
    · exact h3
    · linarith [hb a e]
  split_ifs with e
  · have h1 := hρ.2 m
    rw [Finset.sum_eq_single b (fun a _ hab => hz a hab) (by simp)] at h1
    rw [e, h1]
  · exact hz a e

/-- Finitely many positive numbers stay non-negative under a small change. -/
lemma small_step {I : Type} [Finite I] (a b : I → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, 0 ≤ a i + ε * b i := by
  have h : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ i, 0 < a i + ε * b i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Filter.Tendsto (fun ε : ℝ => a i + ε * b i) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (a i + 0 * b i)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact hc.eventually (lt_mem_nhds (by simpa using ha i))
  have h1 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε ∈ Set.Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT one_pos
  obtain ⟨ε, h2, h3⟩ := (h.and h1).exists
  exact ⟨ε, h3.1, h3.2, fun i => (h2 i).le⟩

/-- Under PUR, after each used message of a partition one action is strictly best. -/
lemma exists_best [Nonempty A] {μ : Ω → ℝ} {uR : A → Ω → ℝ} (hP : PUR μ uR) (f : Ω → M) (ω : Ω) :
    ∃ b, ∀ a, a ≠ b → G μ uR (pt f) (f ω) a < G μ uR (pt f) (f ω) b := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun a => G μ uR (pt f) (f ω) a)
  refine ⟨b, fun a hab => lt_of_le_of_ne (hb a) ?_⟩
  rw [G_pt, G_pt]
  exact hP _ ⟨ω, by simp⟩ a b hab

/-- **Core step.** A partitional curve equilibrium either gives its payoff in cheap talk too,
or some curve equilibrium pays Sender strictly more. No assumption on Sender's preferences. -/
theorem core [Nonempty A] [Nonempty Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (uS : A → Ω → ℝ)
    {uR : A → Ω → ℝ} (hP : PUR μ uR) {f : Ω → M} {ρ : M → A → ℝ}
    (hE : CurveEq μ uS uR (pt f) ρ) :
    (∃ ρ' : M → A → ℝ, CheapTalkEq μ uS uR (pt f) ρ' ∧ EU μ uS (pt f) ρ' = EU μ uS (pt f) ρ) ∨
    (∃ (σ' : Ω → M → ℝ) (ρ' : M → A → ℝ), CurveEq μ uS uR σ' ρ' ∧
      EU μ uS (pt f) ρ < EU μ uS σ' ρ') := by
  obtain ⟨_, hρ, hS, hR⟩ := hE
  -- the gain of state `x` from the message of state `y`
  let w : Ω → Ω → ℝ := fun x y => V uS ρ (f y) x - V uS ρ (f x) x
  obtain ⟨p, hp⟩ := exists_potential (univ : Finset Ω) w (by
    intro c hc0 _ hcb
    obtain ⟨ε, hε, _, hε2⟩ := small_step μ (fun x => - ∑ y, c x y) hμ
    let σ' : Ω → M → ℝ := fun x m =>
      pt f x m + ε / μ x * ∑ y, c x y * (pt f y m - pt f x m)
    have hmul : ∀ x m, μ x * σ' x m = μ x * pt f x m + ε * ∑ y, c x y * (pt f y m - pt f x m) := by
      intro x m; have := (hμ x).ne'; simp only [σ']; field_simp
    have hσ' : IsStrategy σ' := by
      constructor
      · intro x m
        have h1 : 0 ≤ μ x * σ' x m := by
          rw [hmul]
          have h2 : -(∑ y, c x y) * pt f x m ≤ ∑ y, c x y * (pt f y m - pt f x m) := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun y _ => ?_
            have := mul_nonneg (hc0 x y) ((pt_strategy f).1 y m)
            linarith
          have h3 := mul_le_mul_of_nonneg_left h2 hε.le
          have h4 := mul_nonneg (hε2 x) ((pt_strategy f).1 x m)
          nlinarith
        exact nonneg_of_mul_nonneg_right h1 (hμ x)
      · intro x
        simp only [σ', Finset.sum_add_distrib, (pt_strategy f).2 x, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, (pt_strategy f).2]
        simp
    have hcurve : SameCurve μ (pt f) σ' := by
      intro m
      simp only [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have : ∑ x, ∑ y, c x y * (pt f y m - pt f x m) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hcb]
        simp
      rw [this]; ring
    have h1 := hS σ' hσ' hcurve
    rw [EU_state, EU_state] at h1
    simp only [hmul, add_mul, Finset.sum_add_distrib] at h1
    have h2 : ∑ x, ∑ m, ε * (∑ y, c x y * (pt f y m - pt f x m)) * V uS ρ m x
        = ε * ∑ x, ∑ y, c x y * w x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ∀ m, ε * (c x y * (pt f y m - pt f x m)) * V uS ρ m x =
          ε * c x y * (pt f y m * V uS ρ m x) - ε * c x y * (pt f x m * V uS ρ m x) :=
        fun m => by ring
      simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [pt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, w]
      ring
    rw [h2] at h1
    have h3 : ε * ∑ x, ∑ y, c x y * w x y ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h3 hε)
  replace hp : ∀ x y, p x + w x y ≤ p y := fun x y => hp x (mem_univ x) y (mem_univ y)
  -- unused messages are read as a used one
  let rep : M → Ω := fun m => if h : ∃ x, f x = m then h.choose else Classical.arbitrary Ω
  have hrep : ∀ x, f (rep (f x)) = f x := by
    intro x
    have h : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [rep, dite_eq_left h]; exact h.choose_spec
  let ρ' : M → A → ℝ := fun m => ρ (f (rep m))
  have hρ' : IsStrategy ρ' := ⟨fun m a => hρ.1 _ a, fun m => hρ.2 _⟩
  have hρon : ∀ x, ρ' (f x) = ρ (f x) := fun x => by simp only [ρ', hrep]
  have hVon : ∀ (u : A → Ω → ℝ) x y, V u ρ' (f x) y = V u ρ (f x) y := fun u x y => by
    simp only [V, hρon]
  have hEU : ∀ u : A → Ω → ℝ, EU μ u (pt f) ρ' = EU μ u (pt f) ρ := fun u => by
    rw [EU_pt, EU_pt]; simp only [hVon]
  by_cases hw : ∀ x y, w x y ≤ 0
  · left
    refine ⟨ρ', ⟨pt_strategy f, hρ', ?_, ?_⟩, hEU uS⟩
    · intro σ' hσ'
      rw [EU_pt, EU_state]
      refine Finset.sum_le_sum fun x _ => ?_
      calc ∑ m, μ x * σ' x m * V uS ρ' m x ≤ ∑ m, μ x * σ' x m * V uS ρ' (f x) x := by
            refine Finset.sum_le_sum fun m _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ x).le (hσ'.1 x m))
            have := hw x (rep m)
            rw [hVon]
            simp only [w] at this
            change V uS ρ (f (rep m)) x ≤ _
            linarith
        _ = μ x * V uS ρ' (f x) x := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hσ'.2 x, mul_one]
    · intro τ hτ
      rw [hEU]; exact hR τ hτ
  · right
    push Not at hw
    obtain ⟨x1, y1, hxy1⟩ := hw
    -- scale the prices down until a gaining move is just paid for
    obtain ⟨⟨x0, y0⟩, he0, hmax⟩ := Finset.exists_max_image
      (univ.filter fun e : Ω × Ω => 0 < w e.1 e.2) (fun e => w e.1 e.2 / (p e.2 - p e.1))
      ⟨(x1, y1), by simpa using hxy1⟩
    have hw0 : 0 < w x0 y0 := by simpa using he0
    have hd0 : 0 < p y0 - p x0 := by linarith [hp x0 y0]
    let t : ℝ := w x0 y0 / (p y0 - p x0)
    have ht0 : 0 < t := div_pos hw0 hd0
    have ht1 : t ≤ 1 := (div_le_one hd0).2 (by linarith [hp x0 y0])
    let q : Ω → ℝ := fun x => t * p x
    have hq : ∀ x y, q x + w x y ≤ q y := by
      intro x y
      have h1 := hp x y
      suffices w x y ≤ t * (p y - p x) by simp only [q]; linarith
      by_cases h2 : 0 < w x y
      · have hd : 0 < p y - p x := by linarith
        have := hmax (x, y) (by simpa using h2)
        exact (div_le_iff₀ hd).1 this
      · by_cases h3 : 0 ≤ p y - p x
        · exact (not_lt.1 h2).trans (mul_nonneg ht0.le h3)
        · nlinarith
    have hqt : q x0 + w x0 y0 = q y0 := by
      have : t * (p y0 - p x0) = w x0 y0 := div_mul_cancel₀ _ hd0.ne'
      simp only [q]; linarith
    have hqb : ∀ x y, f x = f y → q x = q y := by
      intro x y h
      have h1 := hq x y; have h2 := hq y x
      simp only [w, h, sub_self] at h1 h2
      linarith
    have hqr : ∀ x, q (rep (f x)) = q x := fun x => hqb _ _ (hrep x)
    -- the strictly best action after each used message
    choose act hact using exists_best (M := M) hP f
    -- how far state `x0` can be moved
    have hstep := small_step (I := {e : Ω × A // e.2 ≠ act e.1})
      (fun e => G μ uR (pt f) (f e.1.1) (act e.1.1) - G μ uR (pt f) (f e.1.1) e.1.2)
      (fun e => μ x0 * (pt f y0 (f e.1.1) - pt f x0 (f e.1.1)) *
        (uR (act e.1.1) x0 - uR e.1.2 x0))
      (fun e => sub_pos.2 (hact _ _ e.2))
    obtain ⟨ε, hε, hε1, hε2⟩ := hstep
    let σ' : Ω → M → ℝ := fun x m => if x = x0 then (1 - ε) * pt f x0 m + ε * pt f y0 m else pt f x m
    have hσ' : IsStrategy σ' := by
      constructor
      · intro x m
        have a1 := (pt_strategy f).1 x0 m
        have a2 := (pt_strategy f).1 y0 m
        have a3 := (pt_strategy f).1 x m
        simp only [σ']; split_ifs
        · exact add_nonneg (mul_nonneg (by linarith) a1) (mul_nonneg hε.le a2)
        · exact a3
      · intro x
        by_cases h : x = x0
        · simp only [σ', h, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum, (pt_strategy f).2]
          ring
        · simp only [σ', h, ite_false, (pt_strategy f).2]
    have hσd : ∀ x m, σ' x m = pt f x m + (if x = x0 then ε * (pt f y0 m - pt f x0 m) else 0) := by
      intro x m
      by_cases h : x = x0
      · simp only [σ', h, ite_true]; ring
      · simp only [σ', h, ite_false, add_zero]
    refine ⟨σ', ρ', ⟨hσ', hρ', ?_, ?_⟩, ?_⟩
    · -- Sender: prices `q` show that `σ'` is best on its curve
      intro σ'' hσ'' hc
      let R : Ω → ℝ := fun x => V uS ρ (f x) x - q x
      have hle : ∀ m x, V uS ρ' m x - q (rep m) ≤ R x := by
        intro m x
        have := hq x (rep m)
        simp only [w] at this
        change V uS ρ (f (rep m)) x - _ ≤ V uS ρ (f x) x - q x
        linarith
      have hsplit : ∀ s : Ω → M → ℝ, EU μ uS s ρ' =
          ∑ x, ∑ m, μ x * s x m * (V uS ρ' m x - q (rep m)) +
            ∑ m, (∑ x, μ x * s x m) * q (rep m) := by
        intro s
        rw [EU_state]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm (s := (univ : Finset M))]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => by ring
      rw [hsplit σ'', hsplit σ']
      have hm : ∀ m, ∑ x, μ x * σ'' x m = ∑ x, μ x * σ' x m := hc
      simp only [hm]
      refine add_le_add_left (Finset.sum_le_sum fun x _ => ?_) _
      have h1 : ∑ m, μ x * σ'' x m * (V uS ρ' m x - q (rep m)) ≤ μ x * R x := by
        calc _ ≤ ∑ m, μ x * σ'' x m * R x := Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left (hle m x) (mul_nonneg (hμ x).le (hσ''.1 x m))
          _ = μ x * R x := by rw [← Finset.sum_mul, ← Finset.mul_sum, hσ''.2 x, mul_one]
      have h2 : ∑ m, μ x * σ' x m * (V uS ρ' m x - q (rep m)) = μ x * R x := by
        have : ∀ m, μ x * σ' x m * (V uS ρ' m x - q (rep m)) = μ x * σ' x m * R x := by
          intro m
          by_cases h0 : σ' x m = 0
          · simp [h0]
          · congr 1
            by_cases hm1 : m = f x
            · subst hm1; rw [hVon, hqr]
            · have hx : x = x0 := by
                by_contra hx; apply h0; simp [σ', hx, pt, hm1]
              subst hx
              have hm2 : m = f y0 := by
                by_contra hm2; apply h0; simp [σ', pt, hm1, hm2]
              subst hm2
              rw [hVon, hqr]
              simp only [w] at hqt
              simp only [R]; linarith
        simp only [this]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hσ'.2 x, mul_one]
      linarith
    · -- Receiver: strict best responses survive a small change
      have hG : ∀ m a, G μ uR σ' m a = G μ uR (pt f) m a +
          ε * (μ x0 * (pt f y0 m - pt f x0 m) * uR a x0) := by
        intro m a
        unfold G
        simp only [hσd, mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single x0 (fun x _ hx => by simp [hx]) (by simp)]
        simp only [ite_true]; ring
      apply receiverBR_of
      intro m b
      by_cases hm : ∃ x, f x = m
      · obtain ⟨x, rfl⟩ := hm
        have hpure := pure_of_strict hρ hR (f x) (act x) (hact x)
        have : ∑ a, ρ' (f x) a * G μ uR σ' (f x) a = G μ uR σ' (f x) (act x) := by
          rw [hρon]; simp [hpure]
        rw [this]
        by_cases hb : b = act x
        · rw [hb]
        · have := hε2 ⟨(x, b), hb⟩
          simp only at this
          rw [hG, hG]; linarith
      · push Not at hm
        have hz : ∀ a, G μ uR σ' m a = 0 := by
          intro a
          rw [hG]
          have h1 : ∀ x, pt f x m = 0 := fun x => by simp [pt, Ne.symm (hm x)]
          simp [G, h1]
        simp [hz]
    · -- the move gains
      rw [← hEU uS, EU_state, EU_state]
      simp only [hσd, mul_add, add_mul, Finset.sum_add_distrib]
      have : ∑ x, ∑ m, μ x * (if x = x0 then ε * (pt f y0 m - pt f x0 m) else 0) * V uS ρ' m x
          = ε * (μ x0 * w x0 y0) := by
        rw [Finset.sum_eq_single x0 (fun x _ hx => by simp [hx]) (by simp)]
        have h1 : ∀ m, μ x0 * (if x0 = x0 then ε * (pt f y0 m - pt f x0 m) else 0) * V uS ρ' m x0
            = ε * μ x0 * (pt f y0 m * V uS ρ' m x0) - ε * μ x0 * (pt f x0 m * V uS ρ' m x0) := by
          intro m; simp only [ite_true]; ring
        refine (Finset.sum_congr rfl fun m _ => h1 m).trans ?_
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp only [pt, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          hVon, w]
        ring
      rw [this]
      linarith [mul_pos hε (mul_pos (hμ x0) hw0)]

/-! ### The payoffs are bounded, and the best partitional one is reached -/

lemma EU_le (μ : Ω → ℝ) (hμ : ∀ ω, 0 < μ ω) (u : A → Ω → ℝ) :
    ∃ B : ℝ, ∀ (σ : Ω → M → ℝ) (ρ : M → A → ℝ), IsStrategy σ → IsStrategy ρ → EU μ u σ ρ ≤ B := by
  refine ⟨∑ ω, μ ω * ∑ a, |u a ω|, fun σ ρ hσ hρ => ?_⟩
  rw [EU_state]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hV : ∀ m, V u ρ m ω ≤ ∑ a, |u a ω| := by
    intro m
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 : ρ m a ≤ 1 := by
      rw [← hρ.2 m]; exact Finset.single_le_sum (fun a _ => hρ.1 m a) (mem_univ a)
    calc ρ m a * u a ω ≤ ρ m a * |u a ω| := mul_le_mul_of_nonneg_left (le_abs_self _) (hρ.1 m a)
      _ ≤ 1 * |u a ω| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := one_mul _
  calc _ ≤ ∑ m, μ ω * σ ω m * ∑ a, |u a ω| := Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left (hV m) (mul_nonneg (hμ ω).le (hσ.1 ω m))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hσ.2 ω, mul_one]

lemma partitional_attained [Nonempty A] [Nonempty M] {μ : Ω → ℝ}
    (uS : A → Ω → ℝ) {uR : A → Ω → ℝ} (hP : PUR μ uR) :
    ∃ (f : Ω → M) (ρ : M → A → ℝ), CurveEq μ uS uR (pt f) ρ ∧
      curvePartitionalPayoff M μ uS uR = EU μ uS (pt f) ρ := by
  classical
  set P : Set ℝ := {x | ∃ (σ : Ω → M → ℝ) (ρ : M → A → ℝ),
    CurveEq μ uS uR σ ρ ∧ Partitional σ ∧ x = EU μ uS σ ρ} with hPdef
  have hfin : P.Finite := by
    choose act hact using fun f : Ω → M => exists_best hP f
    refine (Set.finite_range fun f : Ω → M => ∑ ω, μ ω * uS (act f ω) ω).subset ?_
    rintro x ⟨σ, ρ, hE, hp, rfl⟩
    obtain ⟨f, rfl⟩ := partitional_eq_pt hE.1 hp
    refine ⟨f, ?_⟩
    change ∑ ω, μ ω * uS (act f ω) ω = _
    rw [EU_pt]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have := pure_of_strict hE.2.1 hE.2.2.2 (f ω) (act f ω) (hact f ω)
    simp [V, this]
  have hne : P.Nonempty := by
    let m0 : M := Classical.arbitrary M
    obtain ⟨b, hb⟩ := Finite.exists_max (fun a => G μ uR (pt fun _ : Ω => m0) m0 a)
    let ρ : M → A → ℝ := fun _ a => if a = b then 1 else 0
    refine ⟨_, pt (fun _ => m0), ρ, ⟨pt_strategy _, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, rfl⟩
    · intro m a; simp only [ρ]; split_ifs <;> norm_num
    · intro m; simp [ρ]
    · intro σ' hσ' _
      apply le_of_eq
      have : ∀ s : Ω → M → ℝ, IsStrategy s → EU μ uS s ρ = ∑ ω, μ ω * uS b ω := by
        intro s hs
        rw [EU_state]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have : ∀ m, V uS ρ m ω = uS b ω := fun m => by simp [V, ρ]
        simp only [this]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hs.2 ω, mul_one]
      rw [this _ hσ', this _ (pt_strategy _)]
    · apply receiverBR_of
      intro m a
      have : ∑ a, ρ m a * G μ uR (pt fun _ : Ω => m0) m a = G μ uR (pt fun _ : Ω => m0) m b := by
        simp [ρ]
      rw [this]
      by_cases h : m = m0
      · rw [h]; exact hb a
      · simp [G, pt, h]
    · intro ω; exact ⟨m0, by simp [pt]⟩
  obtain ⟨σ, ρ, hE, hp, hx⟩ := hne.csSup_mem hfin
  obtain ⟨f, rfl⟩ := partitional_eq_pt hE.1 hp
  exact ⟨f, ρ, hE, hx⟩

/-- For every Receiver with PUR and every Sender. -/
theorem curve_of_PUR [Nonempty A] [Nonempty Ω] [Nonempty M] {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω)
    (uS : A → Ω → ℝ) {uR : A → Ω → ℝ} (hP : PUR μ uR)
    (h : cheapTalkPayoff M μ uS uR < curvePayoff M μ uS uR) :
    curvePartitionalPayoff M μ uS uR < curvePayoff M μ uS uR := by
  obtain ⟨B, hB⟩ := EU_le (M := M) μ hμ uS
  obtain ⟨f, ρ, hE, hx⟩ := partitional_attained (M := M) uS hP
  rw [hx]
  have hbC : BddAbove {x | ∃ (σ : Ω → M → ℝ) (ρ : M → A → ℝ),
      CurveEq μ uS uR σ ρ ∧ x = EU μ uS σ ρ} := by
    refine ⟨B, ?_⟩; rintro x ⟨σ, ρ, hE, rfl⟩; exact hB σ ρ hE.1 hE.2.1
  have hbT : BddAbove {x | ∃ (σ : Ω → M → ℝ) (ρ : M → A → ℝ),
      CheapTalkEq μ uS uR σ ρ ∧ x = EU μ uS σ ρ} := by
    refine ⟨B, ?_⟩; rintro x ⟨σ, ρ, hE, rfl⟩; exact hB σ ρ hE.1 hE.2.1
  rcases core hμ uS hP hE with ⟨ρ', hT, he⟩ | ⟨σ', ρ', hC, hl⟩
  · have : EU μ uS (pt f) ρ ≤ cheapTalkPayoff M μ uS uR := le_csSup hbT ⟨_, _, hT, he.symm⟩
    linarith
  · exact hl.trans_le (le_csSup hbC ⟨_, _, hC, rfl⟩)

/-! ### Almost every Receiver has PUR -/

lemma ae_PUR {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) : ∀ᵐ uR : A → Ω → ℝ, PUR μ uR := by
  unfold PUR
  rw [ae_all_iff]; intro S
  by_cases hS : S.Nonempty
  swap
  · exact Filter.Eventually.of_forall fun _ h => absurd h hS
  rw [Filter.eventually_imp_distrib_left]; intro _
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro a'
  rw [Filter.eventually_imp_distrib_left]; intro haa
  let L : (A → Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ ω ∈ S, μ ω * u a ω - ∑ ω ∈ S, μ ω * u a' ω
      map_add' := by
        intro u v; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun ω _ => by ring }
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro h
    have h1 : (fun b _ => if b = a then (1:ℝ) else 0) ∈ LinearMap.ker L := by rw [h]; trivial
    have h2 : ∑ ω ∈ S, μ ω = 0 := by
      have : L (fun b _ => if b = a then (1:ℝ) else 0) = 0 := h1
      simpa [L, Ne.symm haa] using this
    exact (Finset.sum_pos (fun ω _ => hμ ω) hS).ne' h2
  have h0 := Measure.addHaar_submodule (volume : Measure (A → Ω → ℝ)) (LinearMap.ker L) hL
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro u hu
  simp only [Set.mem_ofPred_eq, not_not] at hu
  change L u = 0
  change ∑ ω ∈ S, μ ω * u a ω - ∑ ω ∈ S, μ ω * u a' ω = 0
  rw [hu, sub_self]

end core

/-- **The question of Kamenica and Lin, answered yes for every Sender.**
States `Ω`, actions `A` and messages `M` are finite and non-empty, the prior `μ` is interior.
For almost every Receiver's utility in the cube `[0,1]^(A×Ω)`, and for every Sender's utility
`uS` (no supermodularity): if Sender values committing to a curve (curve payoff above
cheap-talk payoff), then a curve-committed Sender values randomization (curve payoff above
curve partitional payoff). -/
theorem commitment_to_curve_values_randomization
    [Nonempty Ω] [Nonempty A] [Nonempty M] (μ : Ω → ℝ) (hμ : ∀ ω, 0 < μ ω) (_ : ∑ ω, μ ω = 1) :
    ∀ᵐ uR : A → Ω → ℝ ∂(volume.restrict (Set.Icc 0 1)), ∀ uS : A → Ω → ℝ,
      cheapTalkPayoff M μ uS uR < curvePayoff M μ uS uR →
      curvePartitionalPayoff M μ uS uR < curvePayoff M μ uS uR := by
  classical
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_PUR (A := A) hμ] with uR hP uS h
  exact curve_of_PUR hμ uS hP h

end PartialCommitment

#print axioms PartialCommitment.commitment_to_curve_values_randomization
