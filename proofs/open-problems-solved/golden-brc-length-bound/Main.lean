import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace SupermodularCycle

/-- Strict supermodularity of a two-player game with action sets `Fin N1`, `Fin N2` (in the paper
`{1,…,N1}`, `{1,…,N2}`): for each player, the gain from one step up in the own action grows
strictly when the other goes one step up. (For a function of two actions this is the same
inequality for both players.) -/
def Supermodular {N1 N2 : ℕ} (π : Fin N1 → Fin N2 → ℝ) : Prop :=
  ∀ (a a' : Fin N1) (b b' : Fin N2), (a' : ℕ) = a + 1 → (b' : ℕ) = b + 1 →
    π a' b - π a b < π a' b' - π a b'

/-- Player 1 moves from `s` to `s'` and strictly improves; the action of player 2 is fixed. -/
def Moves1 {N1 N2 : ℕ} (π1 : Fin N1 → Fin N2 → ℝ) (s s' : Fin N1 × Fin N2) : Prop :=
  π1 s'.1 s.2 > π1 s.1 s.2 ∧ s'.2 = s.2

/-- Player 2 moves from `s` to `s'` and strictly improves; the action of player 1 is fixed. -/
def Moves2 {N1 N2 : ℕ} (π2 : Fin N1 → Fin N2 → ℝ) (s s' : Fin N1 × Fin N2) : Prop :=
  π2 s.1 s'.2 > π2 s.1 s.2 ∧ s'.1 = s.1

/-- Better response cycle of length `m` (Definition 2.2 of the paper): `s 0, …, s m = s 0`,
one player moves at every even step, the other one at every odd step. -/
def IsBRC {N1 N2 : ℕ} (π1 π2 : Fin N1 → Fin N2 → ℝ) (m : ℕ) (s : ℕ → Fin N1 × Fin N2) : Prop :=
  4 ≤ m ∧ s m = s 0 ∧
  ((∀ n < m, (n % 2 = 0 → Moves1 π1 (s n) (s (n+1))) ∧ (n % 2 = 1 → Moves2 π2 (s n) (s (n+1)))) ∨
   (∀ n < m, (n % 2 = 0 → Moves2 π2 (s n) (s (n+1))) ∧ (n % 2 = 1 → Moves1 π1 (s n) (s (n+1)))))

/-- The conjecture of Remark 4.3: a cycle in which each player makes `T` moves (length `2T`) needs
`min(N1,N2) ≥ T`. -/
def Conjecture : Prop :=
  ∀ (N1 N2 T : ℕ) (π1 π2 : Fin N1 → Fin N2 → ℝ) (s : ℕ → Fin N1 × Fin N2),
    2 ≤ N1 → 2 ≤ N2 → Supermodular π1 → Supermodular π2 → IsBRC π1 π2 (2*T) s → T ≤ min N1 N2

/-! ### The games. Player 1 has three actions, player 2 has `2r+1`. -/

/-- Payoff of player 1. -/
def A (r a c : ℕ) : ℤ :=
  if a = 0 then 0 else if a = 1 then 2*c - (2*r-3)
  else 2*c - (2*r-3) + (if c = 2*r then 1 else (c:ℤ) - 2*(2*r+1))

/-- Payoff of player 2 against action 0. -/
def H (r c : ℕ) : ℤ :=
  if c = 2*r then -3 else if c + 1 = 2*r then 0
  else if c + 2 ≤ r then (2*(r:ℤ)+1) * (2*((c:ℤ)+1)) else (2*(r:ℤ)+1) * (2*((c:ℤ)-r+2)-1)

/-- Payoff of player 2. -/
def B (r a c : ℕ) : ℤ :=
  H r c + (if a = 0 then 0 else
    (if c = 2*r then (2*(r:ℤ)+1)*(2*(r:ℤ)+1) + 1
      else if c + 1 = 2*r then (2*(r:ℤ)+1)*(2*(r:ℤ)+1) else (c:ℤ))
    + (if a = 1 then 0 else (c:ℤ)))

/-- Actions of player 1 in the order in which they are taken. -/
def X (r j : ℕ) : ℕ := if j = 2*r then 2 else if 2*r < j then 0 else j % 2

/-- Actions of player 2 in the order in which they are taken. -/
def Y (r j : ℕ) : ℕ :=
  if j = 2*r then 2*r-1 else if 2*r < j then r-1 else if j + 1 = 2*r then 2*r
  else if j % 2 = 0 then r-1+j/2 else j/2

lemma X_lt (r j : ℕ) : X r j < 3 := by unfold X; split_ifs <;> omega
lemma Y_lt (r j : ℕ) (hr : 1 ≤ r) : Y r j < 2*r+1 := by unfold Y; split_ifs <;> omega

lemma A_super (r a c : ℕ) (ha : a + 1 < 3) (hc : c + 1 < 2*r+1) :
    A r (a+1) c - A r a c < A r (a+1) (c+1) - A r a (c+1) := by
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl <;> simp [A] <;> split_ifs <;> push_cast <;> omega

lemma B_super (r a c : ℕ) (ha : a + 1 < 3) (hc : c + 1 < 2*r+1) :
    B r (a+1) c - B r a c < B r (a+1) (c+1) - B r a (c+1) := by
  have h : a = 0 ∨ a = 1 := by omega
  have hN : (2*(r:ℤ)+1) ≤ (2*r+1)*(2*r+1) := by nlinarith
  have hc' : (c:ℤ) + 1 < 2*r+1 := by exact_mod_cast hc
  generalize hM : (2*(r:ℤ)+1)*(2*r+1) = M at hN
  rcases h with rfl | rfl <;> simp only [B, hM] <;> simp <;> split_ifs <;> push_cast <;> omega

lemma move1 (r j : ℕ) (hr : 1 ≤ r) (hj : j < 2*r+1) :
    A r (X r j) (Y r j) < A r (X r (j+1)) (Y r j) := by
  by_cases h1 : j = 2*r
  · subst h1; simp [X, Y, A]; split_ifs <;> omega
  by_cases h2 : j + 1 = 2*r
  · have : j % 2 = 1 := by omega
    have h3 : ¬ 2*r < j := by omega
    simp [X, Y, A, h1, h2, h3, this]
  · have h3 : ¬ 2*r < j := by omega
    have h4 : ¬ 2*r < j+1 := by omega
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have h5 : (j+1) % 2 = 1 := by omega
      simp only [X, Y, A, h1, h2, h3, h4, h, h5]; simp; omega
    · have h5 : (j+1) % 2 = 0 := by omega
      simp only [X, Y, A, h1, h2, h3, h4, h, h5]; simp; omega

lemma move2 (r j : ℕ) (hr : 1 ≤ r) (hj : j < 2*r+1) :
    B r (X r (j+1)) (Y r j) < B r (X r (j+1)) (Y r (j+1)) := by
  have hr' : (1:ℤ) ≤ r := by exact_mod_cast hr
  by_cases h1 : j = 2*r
  · subst h1
    have e1 : ¬ (r - 1 = 2*r) := by omega
    have e2 : ¬ (2*r - 1 = 2*r) := by omega
    have e4 : ¬ (r - 1 + 2 ≤ r) := by omega
    have e5 : 2*r - 1 + 1 = 2*r := by omega
    have e6 : ((r-1 : ℕ):ℤ) = r - 1 := by omega
    by_cases e3 : r - 1 + 1 = 2*r
    · omega
    · simp only [X, Y, B, H]
      simp [e1, e2, e3, e4, e5, e6]
  by_cases h2 : j + 1 = 2*r
  · -- from p = 2r to q = 2r-1 against action 2
    have e2 : ¬ (2*r - 1 = 2*r) := by omega
    have e5 : 2*r - 1 + 1 = 2*r := by omega
    have e6 : ((2*r-1 : ℕ):ℤ) = 2*r - 1 := by omega
    have h3 : ¬ 2*r < j := by omega
    simp only [X, Y, B, H]
    simp [h1, h2, h3, e2, e5, e6]; ring_nf; omega
  have h3 : ¬ 2*r < j := by omega
  have h4 : ¬ 2*r < j+1 := by omega
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h5 : (j+1) % 2 = 1 := by omega
    obtain ⟨i, rfl⟩ : ∃ i, j = 2*i := ⟨j/2, by omega⟩
    have d1 : 2*i/2 = i := by omega
    have d2 : (2*i+1)/2 = i := by omega
    have e1 : ¬ (r - 1 + i = 2*r) := by omega
    have e2 : ¬ (r - 1 + i + 1 = 2*r) := by omega
    have e3 : ¬ (r - 1 + i + 2 ≤ r) := by omega
    have e6 : ((r-1+i : ℕ):ℤ) = r - 1 + i := by omega
    have ir : (i:ℤ) + 1 ≤ r := by omega
    by_cases l : 2*i + 1 + 1 = 2*r
    · -- from the last U to p, against action 1
      have ei : (i:ℤ) = r - 1 := by omega
      simp only [X, Y, B, H, h1, h2, h3, h4, h, h5, d1, d2, l]
      simp only [e1, e2, e3, e6, ite_true, ite_false]
      simp
      rw [ei]; nlinarith
    · have f1 : ¬ (i = 2*r) := by omega
      have f2 : ¬ (i + 1 = 2*r) := by omega
      have f3 : i + 2 ≤ r := by omega
      simp only [X, Y, B, H, h1, h2, h3, h4, h, h5, d1, d2, l]
      simp only [e1, e2, e3, e6, ite_true, ite_false]
      simp [f1, f2, f3]
      nlinarith
  · have h5 : (j+1) % 2 = 0 := by omega
    obtain ⟨i, rfl⟩ : ∃ i, j = 2*i+1 := ⟨j/2, by omega⟩
    have d2 : (2*i+1)/2 = i := by omega
    have d1 : (2*i+1+1)/2 = i+1 := by omega
    have l : ¬ (2*i+1+1+1 = 2*r) := by omega
    have e1 : ¬ (r - 1 + (i+1) = 2*r) := by omega
    have e2 : ¬ (r - 1 + (i+1) + 1 = 2*r) := by omega
    have e3 : ¬ (r - 1 + (i+1) + 2 ≤ r) := by omega
    have e6 : ((r-1+(i+1) : ℕ):ℤ) = r + i := by omega
    have f1 : ¬ (i = 2*r) := by omega
    have f2 : ¬ (i + 1 = 2*r) := by omega
    have f3 : i + 2 ≤ r := by omega
    simp only [X, Y, B, H, h1, h2, h3, h4, h, h5, d1, d2, l]
    simp only [e1, e2, e3, e6, ite_true, ite_false]
    simp [f1, f2, f3]
    nlinarith

lemma Y_inj (r i j : ℕ) (hr : 1 ≤ r) (hi : i < 2*r+1) (hj : j < 2*r+1) (h : Y r i = Y r j) :
    i = j := by
  unfold Y at h; split_ifs at h <;> omega

/-- For every `r ≥ 1` there is a strictly supermodular game of size `3 × (2r+1)` with a better
response cycle of length `2(2r+1)`; its `2(2r+1)` profiles are all different. -/
theorem long_cycles (r : ℕ) (hr : 1 ≤ r) :
    ∃ (π1 π2 : Fin 3 → Fin (2*r+1) → ℝ) (s : ℕ → Fin 3 × Fin (2*r+1)),
      Supermodular π1 ∧ Supermodular π2 ∧ IsBRC π1 π2 (2*(2*r+1)) s ∧
      (∀ i < 2*(2*r+1), ∀ j < 2*(2*r+1), s i = s j → i = j) := by
  refine ⟨fun a b => (A r a b : ℝ), fun a b => (B r a b : ℝ),
    fun n => (⟨X r ((n+1)/2), X_lt _ _⟩, ⟨Y r (n/2), Y_lt _ _ hr⟩), ?_, ?_, ⟨by omega, ?_, Or.inl ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ ⟨b, hb⟩ ⟨b', hb'⟩ h1 h2
    simp only at h1 h2; subst h1; subst h2
    have := A_super r a b ha' hb'
    simp only; exact_mod_cast this
  · rintro ⟨a, ha⟩ ⟨a', ha'⟩ ⟨b, hb⟩ ⟨b', hb'⟩ h1 h2
    simp only at h1 h2; subst h1; subst h2
    have := B_super r a b ha' hb'
    simp only; exact_mod_cast this
  · have e1 : (2*(2*r+1)+1)/2 = 2*r+1 := by omega
    have e2 : 2*(2*r+1)/2 = 2*r+1 := by omega
    simp only [e1, e2, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · simp [X]; omega
    · have a1 : ¬ (0 = 2*r) := by omega
      have a2 : ¬ (0 + 1 = 2*r) := by omega
      simp only [Y, a1, a2]; simp
  · intro n hn
    constructor
    · intro h
      obtain ⟨j, rfl⟩ : ∃ j, n = 2*j := ⟨n/2, by omega⟩
      have e1 : (2*j+1)/2 = j := by omega
      have e2 : (2*j+1+1)/2 = j+1 := by omega
      have e3 : 2*j/2 = j := by omega
      have := move1 r j hr (by omega)
      simp only [Moves1, e1, e2, e3, and_true, gt_iff_lt]
      exact_mod_cast this
    · intro h
      obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+1 := ⟨n/2, by omega⟩
      have e1 : (2*j+1)/2 = j := by omega
      have e2 : (2*j+1+1)/2 = j+1 := by omega
      have e3 : (2*j+1+1+1)/2 = j+1 := by omega
      have := move2 r j hr (by omega)
      simp only [Moves2, e1, e2, e3, and_true, gt_iff_lt]
      exact_mod_cast this
  · intro i hi j hj h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    have h2 := Y_inj r _ _ hr (by omega) (by omega) h.2
    have h1 := h.1
    by_contra ne
    have : ((i+1)/2 = i/2 ∧ (j+1)/2 = i/2+1) ∨ ((i+1)/2 = i/2+1 ∧ (j+1)/2 = i/2) := by omega
    have k : i/2 < 2*r+1 := by omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h1 <;> unfold X at h1 <;>
      split_ifs at h1 <;> omega

/-- The conjecture is false, and no function of the smaller number of actions bounds `T`:
three actions for one player are enough for cycles of any length. -/
theorem conjecture_false : ¬ Conjecture ∧
    ∀ K : ℕ, ∃ (T N2 : ℕ) (π1 π2 : Fin 3 → Fin N2 → ℝ) (s : ℕ → Fin 3 × Fin N2),
      K ≤ T ∧ 3 ≤ N2 ∧ Supermodular π1 ∧ Supermodular π2 ∧ IsBRC π1 π2 (2*T) s ∧
      (∀ i < 2*T, ∀ j < 2*T, s i = s j → i = j) := by
  constructor
  · intro h
    obtain ⟨π1, π2, s, a, b, c, _⟩ := long_cycles 2 (by norm_num)
    have := h 3 5 5 π1 π2 s (by norm_num) (by norm_num) a b c
    norm_num at this
  · intro K
    obtain ⟨π1, π2, s, a, b, c, d⟩ := long_cycles (K+1) (by omega)
    exact ⟨2*(K+1)+1, _, π1, π2, s, by omega, by omega, a, b, c, d⟩

end SupermodularCycle

#print axioms SupermodularCycle.conjecture_false
