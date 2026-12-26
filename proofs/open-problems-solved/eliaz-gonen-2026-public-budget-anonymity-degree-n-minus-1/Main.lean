import Mathlib

/-!
Eliaz and Gonen, arXiv 2612.35962v1, Section 9, open problem (3): "With public budgets, no truthful,
individually rational and Pareto-optimal auction satisfies an anonymity condition. Does degree n − 1
admit one?"  Answered here for two bidders (the setting of the cited impossibility) and any number of
goods: yes.  Anonymity is nonarbitrary hoarding (Gonen and Lerner 2013, Definition 9).

Degree n − 1 = 1 for n = 2: with no known agent, no report is profitable and safe, i.e. no misreport is
never worse than the truth and somewhere better.
-/

open Finset

namespace PB

variable {m : ℕ}

/-- A valuation with free disposal: monotone, the empty bundle is worth zero. -/
structure Val (m : ℕ) where
  f : Finset (Fin m) → ℝ
  zero : f ∅ = 0
  mono : Monotone f

lemma Val.nonneg (v : Val m) (S : Finset (Fin m)) : 0 ≤ v.f S := by
  have := v.mono (empty_subset S)
  rwa [v.zero] at this

/-- A deterministic mechanism for two bidders: bundle and price for each. -/
structure Mech (m : ℕ) where
  x : (Fin 2 → Val m) → Fin 2 → Finset (Fin m)
  p : (Fin 2 → Val m) → Fin 2 → ℝ

/-- Utility of bidder `i` with true valuation `t` when the reports are `r`. -/
def util (M : Mech m) (i : Fin 2) (t : Val m) (r : Fin 2 → Val m) : ℝ :=
  t.f (M.x r i) - M.p r i

def Feasible (M : Mech m) : Prop := ∀ r, Disjoint (M.x r 0) (M.x r 1)

/-- Individual rationality, nonnegative prices, budgets respected. -/
def IR (B : Fin 2 → ℝ) (M : Mech m) : Prop :=
  ∀ r i, 0 ≤ M.p r i ∧ M.p r i ≤ B i ∧ M.p r i ≤ (r i).f (M.x r i)

/-- Pareto optimality for the two bidders and the auctioneer (Gonen–Lerner): no feasible allocation with
nonnegative prices within budgets is weakly better for all three and strictly better for one. -/
def PO (B : Fin 2 → ℝ) (M : Mech m) : Prop :=
  ∀ r (a : Fin 2 → Finset (Fin m)) (q : Fin 2 → ℝ), Disjoint (a 0) (a 1) →
    (∀ i, 0 ≤ q i ∧ q i ≤ B i) →
    (∀ i, util M i (r i) r ≤ (r i).f (a i) - q i) →
    M.p r 0 + M.p r 1 ≤ q 0 + q 1 →
    (∀ i, util M i (r i) r = (r i).f (a i) - q i) ∧ M.p r 0 + M.p r 1 = q 0 + q 1

/-- Nonarbitrary hoarding (Gonen–Lerner 2013, Definition 9). -/
def NAH (B : Fin 2 → ℝ) (M : Mech m) : Prop :=
  ∀ r (i j : Fin 2), i ≠ j → M.x r i = univ →
    min (B j) ((r j).f univ) ≤ min (B i) ((r i).f univ)

/-- No misreport is profitable and safe without any known agent (RAT-degree at least 1). -/
def NoSafe (M : Mech m) : Prop :=
  ∀ (i j : Fin 2), i ≠ j → ∀ (v b : Val m),
    (∀ r r' : Fin 2 → Val m, r i = v → r' i = b → r j = r' j → util M i v r ≤ util M i v r') →
    (∀ r r' : Fin 2 → Val m, r i = v → r' i = b → r j = r' j → util M i v r' = util M i v r)

/-- Some misreport is profitable: the mechanism is not truthful (RAT-degree less than 2). -/
def NotTruthful (M : Mech m) : Prop :=
  ∃ (i : Fin 2) (v : Val m) (r r' : Fin 2 → Val m), r i = v ∧ (∀ j, j ≠ i → r j = r' j) ∧
    util M i v r < util M i v r'

/-! ### The mechanism -/

variable (B : Fin 2 → ℝ)

/-- Value capped at the public budget. -/
def cap (i : Fin 2) (v : Val m) (S : Finset (Fin m)) : ℝ := min (v.f S) (B i)

lemma cap_mono (i : Fin 2) (v : Val m) : Monotone (cap B i v) :=
  fun _ _ h => min_le_min (v.mono h) le_rfl

lemma cap_le (i : Fin 2) (v : Val m) (S) : cap B i v S ≤ v.f S := min_le_left _ _
lemma cap_leB (i : Fin 2) (v : Val m) (S) : cap B i v S ≤ B i := min_le_right _ _

lemma cap_nonneg (hB : ∀ i, 0 < B i) (i : Fin 2) (v : Val m) (S) : 0 ≤ cap B i v S :=
  le_min (v.nonneg S) (hB i).le

lemma cap_empty (hB : ∀ i, 0 < B i) (i : Fin 2) (v : Val m) : cap B i v ∅ = 0 := by
  simp [cap, v.zero, (hB i).le]

/-- An injective code of valuations into `(0,1)`. -/
lemma exists_code : ∃ ψ : (Finset (Fin m) → ℝ) → Set.Ioo (0:ℝ) 1, Function.Injective ψ := by
  have h1 : Cardinal.mk (Finset (Fin m) → ℝ) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.mk_real, Cardinal.lift_continuum, Cardinal.mk_fintype, Cardinal.lift_natCast]
    exact Cardinal.power_nat_eq Cardinal.aleph0_le_continuum
      (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
  have h2 : Cardinal.mk (Set.Ioo (0:ℝ) 1) = Cardinal.continuum := Cardinal.mk_Ioo_real one_pos
  obtain ⟨e⟩ := Cardinal.eq.mp (h1.trans h2.symm)
  exact ⟨e, e.injective⟩

noncomputable def psi : (Finset (Fin m) → ℝ) → Set.Ioo (0:ℝ) 1 := Classical.choose exists_code
lemma psi_inj : Function.Injective (psi (m := m)) := Classical.choose_spec exists_code

/-- Half the scale below which the code of `v` (a report of bidder `i`) lies. -/
noncomputable def bound (i : Fin 2) (v : Val m) : ℝ :=
  min (cap B i v univ) (min (B 0) (B 1)) / 2

lemma bound_pos (hB : ∀ i, 0 < B i) (i : Fin 2) (v : Val m) (h : 0 < cap B i v univ) :
    0 < bound B i v := by
  unfold bound
  have := lt_min h (lt_min (hB 0) (hB 1))
  linarith

lemma exists_scale (a : ℝ) (ha : 0 < a) : ∃ n : ℕ, (1/2:ℝ)^n ≤ a := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/2:ℝ) < 1)
  exact ⟨n, hn.le⟩

open Classical in
noncomputable def code (i : Fin 2) (v : Val m) : ℝ :=
  if h : 0 < bound B i v then
    (1/2:ℝ)^(Nat.find (exists_scale _ h)) * ((1 + (psi v.f : ℝ)) / 2)
  else 0

lemma code_spec (i : Fin 2) (v : Val m) (h : 0 < bound B i v) :
    0 < code B i v ∧ code B i v < bound B i v := by
  classical
  have h0 := (psi v.f).2.1
  have h1 := (psi v.f).2.2
  unfold code
  rw [dif_pos h]
  have hn := Nat.find_spec (exists_scale _ h)
  have hpos : (0:ℝ) < (1/2)^(Nat.find (exists_scale _ h)) := by positivity
  refine ⟨mul_pos hpos (by linarith), lt_of_lt_of_le ?_ hn⟩
  have : (1 + (psi v.f : ℝ)) / 2 < 1 := by linarith
  nlinarith

lemma dyadic (n k : ℕ) (s t : ℝ) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1)
    (h : (1/2:ℝ)^n * ((1+s)/2) = (1/2)^k * ((1+t)/2)) : s = t := by
  have key : ∀ (n k : ℕ) (s t : ℝ), 0 < s → t < 1 → n < k →
      (1/2:ℝ)^n * ((1+s)/2) = (1/2)^k * ((1+t)/2) → False := by
    intro n k s t hs ht1 hnk h
    have h1 : (1/2:ℝ)^k ≤ (1/2)^(n+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hnk
    rw [pow_succ] at h1
    have hn : (0:ℝ) < (1/2)^n := by positivity
    have hk : (0:ℝ) < (1/2)^k := by positivity
    nlinarith [mul_pos hn hs, mul_lt_mul_of_pos_left ht1 hk]
  rcases lt_trichotomy n k with hnk | hnk | hnk
  · exact (key n k s t hs ht1 hnk h).elim
  · subst hnk
    have hn : (1/2:ℝ)^n ≠ 0 := by positivity
    have := mul_left_cancel₀ hn h
    linarith
  · exact (key k n t s ht hs1 hnk h.symm).elim

lemma code_inj (i : Fin 2) (v w : Val m) (hv : 0 < bound B i v) (hw : 0 < bound B i w)
    (h : code B i v = code B i w) : v.f = w.f := by
  unfold code at h
  rw [dif_pos hv, dif_pos hw] at h
  have := dyadic _ _ _ _ (psi v.f).2.1 (psi v.f).2.2 (psi w.f).2.1 (psi w.f).2.2 h
  exact psi_inj (Subtype.ext this)

/-- The report that wants only the set of all goods, at value `t`. -/
def single (t : ℝ) (S : Finset (Fin m)) : ℝ := if S = univ then t else 0

/-- Allocation key: welfare of capped values, then welfare of reported values. -/
def key (r : Fin 2 → Val m) (S : Finset (Fin m)) : ℝ ×ₗ ℝ :=
  toLex (cap B 0 (r 0) S + cap B 1 (r 1) Sᶜ, (r 0).f S + (r 1).f Sᶜ)

lemma exists_best (r : Fin 2 → Val m) : ∃ S, ∀ T, key B r T ≤ key B r S := by
  obtain ⟨S, _, h⟩ := Finset.exists_max_image (univ : Finset (Finset (Fin m))) (key B r)
    ⟨∅, mem_univ _⟩
  exact ⟨S, fun T => h T (mem_univ _)⟩

noncomputable def best (r : Fin 2 → Val m) : Finset (Fin m) := Classical.choose (exists_best B r)

noncomputable def alloc (r : Fin 2 → Val m) (i : Fin 2) : Finset (Fin m) :=
  if i = 0 then best B r else (best B r)ᶜ

/-- The other bidder's report is the code of bidder `i`'s report. -/
def Coded (r : Fin 2 → Val m) (i j : Fin 2) : Prop :=
  0 < cap B i (r i) univ ∧ (r j).f = single (code B i (r i))

def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

lemma eq_other {i j : Fin 2} (h : i ≠ j) : other i = j := by
  unfold other; fin_cases i <;> fin_cases j <;> simp_all

lemma ne_other (i : Fin 2) : i ≠ other i := by
  unfold other; fin_cases i <;> simp

open Classical in
/-- Capped VCG price, except that a bidder whose code the other reports pays the capped value. -/
noncomputable def price (r : Fin 2 → Val m) (i : Fin 2) : ℝ :=
  if Coded B r i (other i) then cap B i (r i) (alloc B r i)
  else cap B (other i) (r (other i)) univ - cap B (other i) (r (other i)) (alloc B r (other i))

noncomputable def mech : Mech m := ⟨alloc B, price B⟩

lemma alloc_compl (r : Fin 2 → Val m) {i j : Fin 2} (h : i ≠ j) :
    alloc B r j = (alloc B r i)ᶜ := by
  unfold alloc; fin_cases i <;> fin_cases j <;> simp_all

/-- The chosen allocation beats every split, seen from either bidder. -/
lemma optimal (r : Fin 2 → Val m) {i j : Fin 2} (h : i ≠ j) (S : Finset (Fin m)) :
    cap B i (r i) S + cap B j (r j) Sᶜ < cap B i (r i) (alloc B r i) + cap B j (r j) (alloc B r j) ∨
    (cap B i (r i) S + cap B j (r j) Sᶜ = cap B i (r i) (alloc B r i) + cap B j (r j) (alloc B r j) ∧
      (r i).f S + (r j).f Sᶜ ≤ (r i).f (alloc B r i) + (r j).f (alloc B r j)) := by
  have hb := Classical.choose_spec (exists_best B r)
  have hc : Classical.choose (exists_best B r) = best B r := rfl
  rw [hc] at hb
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at * <;> try exact (h rfl).elim
  · have := hb S
    unfold key at this
    rw [Prod.Lex.toLex_le_toLex] at this
    simpa [alloc] using this
  · have := hb Sᶜ
    unfold key at this
    rw [Prod.Lex.toLex_le_toLex] at this
    simpa [alloc, compl_compl, add_comm] using this

/-- Any pair of disjoint bundles is beaten, too. -/
lemma optimal' (r : Fin 2 → Val m) {i j : Fin 2} (h : i ≠ j) (S T : Finset (Fin m))
    (hd : Disjoint S T) :
    cap B i (r i) S + cap B j (r j) T < cap B i (r i) (alloc B r i) + cap B j (r j) (alloc B r j) ∨
    (cap B i (r i) S + cap B j (r j) T ≤ cap B i (r i) (alloc B r i) + cap B j (r j) (alloc B r j) ∧
      (cap B i (r i) (alloc B r i) + cap B j (r j) (alloc B r j) ≤ cap B i (r i) S + cap B j (r j) T →
      (r i).f S + (r j).f T ≤ (r i).f (alloc B r i) + (r j).f (alloc B r j))) := by
  have hsub : T ⊆ Sᶜ := by
    intro a ha
    rw [mem_compl]
    exact fun haS => (Finset.disjoint_left.mp hd) haS ha
  have h1 := cap_mono B j (r j) hsub
  have h2 := (r j).mono hsub
  rcases optimal B r h S with hlt | ⟨heq, hle⟩
  · left; linarith
  · rcases eq_or_lt_of_le h1 with he | hl
    · right
      exact ⟨by linarith, fun _ => by linarith⟩
    · left; linarith

lemma single_mono (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) : Monotone (single (m := m) t) := by
  intro S T h
  unfold single
  by_cases hS : S = univ
  · have hT : T = univ := eq_univ_of_forall fun a => h (hS ▸ mem_univ a)
    simp [hS, hT]
  · rw [if_neg hS]; split_ifs <;> linarith

lemma empty_ne_univ' (hm : 0 < m) : (∅ : Finset (Fin m)) ≠ univ := by
  intro h
  have : (⟨0, hm⟩ : Fin m) ∈ (∅ : Finset (Fin m)) := h ▸ mem_univ _
  simp at this

def singleVal (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) : Val m :=
  ⟨single t, by simp [single, empty_ne_univ' hm], single_mono hm t ht⟩

/-! ### Properties -/

lemma feasible : Feasible (mech (m := m) B) := by
  intro r
  show Disjoint (alloc B r 0) (alloc B r 1)
  rw [alloc_compl B r (i := 0) (j := 1) (by decide)]
  exact disjoint_compl_right

lemma price_bounds (hB : ∀ i, 0 < B i) (r : Fin 2 → Val m) (i : Fin 2) :
    0 ≤ price B r i ∧ price B r i ≤ cap B i (r i) (alloc B r i) := by
  unfold price
  split_ifs
  · exact ⟨cap_nonneg B hB _ _ _, le_rfl⟩
  · have h := ne_other i
    refine ⟨sub_nonneg.mpr (cap_mono B _ _ (subset_univ _)), ?_⟩
    have := optimal' B r h ∅ univ (disjoint_empty_left _)
    rw [cap_empty B hB] at this
    rcases this with h1 | ⟨h1, _⟩ <;> linarith

lemma ir (hB : ∀ i, 0 < B i) : IR B (mech (m := m) B) := by
  intro r i
  have h := price_bounds B hB r i
  exact ⟨h.1, h.2.trans (cap_leB B _ _ _), h.2.trans (cap_le B _ _ _)⟩

lemma nah (hB : ∀ i, 0 < B i) : NAH B (mech (m := m) B) := by
  intro r i j h hx
  change alloc B r i = univ at hx
  have hj : alloc B r j = ∅ := by rw [alloc_compl B r h, hx]; simp
  have := optimal' B r h ∅ univ (disjoint_empty_left _)
  rw [cap_empty B hB, hx, hj, cap_empty B hB] at this
  have h' : cap B j (r j) univ ≤ cap B i (r i) univ := by
    rcases this with h1 | ⟨h1, _⟩ <;> linarith
  unfold cap at h'
  rw [min_comm (B j), min_comm (B i)]
  exact h'

lemma code_small (hB : ∀ i, 0 < B i) (i : Fin 2) (v : Val m) (h : 0 < cap B i v univ) :
    0 < code B i v ∧ code B i v < cap B i v univ / 2 ∧ ∀ k, code B i v < B k / 2 := by
  have hs := code_spec B i v (bound_pos B hB i v h)
  unfold bound at hs
  refine ⟨hs.1, lt_of_lt_of_le hs.2 ?_, fun k => lt_of_lt_of_le hs.2 ?_⟩
  · exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  · apply div_le_div_of_nonneg_right _ zero_le_two
    refine le_trans (min_le_right _ _) ?_
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- There is no weakly better feasible outcome with a strict gain. -/
lemma po (hm : 0 < m) (hB : ∀ i, 0 < B i) : PO B (mech (m := m) B) := by
  intro r a q hd hq hu hrev
  set x := alloc B r with hx
  set p := price B r with hp
  change p 0 + p 1 ≤ q 0 + q 1 at hrev
  have hu' : ∀ i, q i - p i ≤ (r i).f (a i) - (r i).f (x i) := by
    intro i
    have : (r i).f (x i) - p i ≤ (r i).f (a i) - q i := hu i
    linarith
  -- it is enough that raw welfare does not rise
  have key : (r 0).f (a 0) + (r 1).f (a 1) ≤ (r 0).f (x 0) + (r 1).f (x 1) := by
    by_contra hraw
    rw [not_le] at hraw
    have main : ∀ i j : Fin 2, i ≠ j → Disjoint (a i) (a j) →
        (r i).f (x i) + (r j).f (x j) < (r i).f (a i) + (r j).f (a j) →
        p i + p j ≤ q i + q j →
        cap B j (r j) (a j) < cap B j (r j) (x j) → False := by
      intro i j hij hdij hr hrv hcj
      have hrj : (r j).f (a j) < (r j).f (x j) := by
        by_contra hh
        exact absurd (min_le_min (not_lt.mp hh) (le_refl (B j))) (not_le.mpr hcj)
      set D := (r j).f (x j) - (r j).f (a j) with hD
      have hlip : cap B j (r j) (x j) - cap B j (r j) (a j) ≤ D := by
        unfold cap
        rcases le_total ((r j).f (a j)) (B j) with h | h
        · rw [min_eq_left h]
          have := min_le_left ((r j).f (x j)) (B j)
          linarith
        · rw [min_eq_right h]
          have := min_le_right ((r j).f (x j)) (B j)
          linarith
      have hcap : cap B i (r i) (a i) + cap B j (r j) (a j)
          < cap B i (r i) (x i) + cap B j (r j) (x j) := by
        rcases optimal' B r hij (a i) (a j) hdij with h | ⟨h1, h2⟩
        · exact h
        · rcases eq_or_lt_of_le h1 with he | hl
          · exact absurd (h2 (le_of_eq he.symm)) (not_le.mpr hr)
          · exact hl
      have hdi : D < (r i).f (a i) - (r i).f (x i) := by linarith
      have hgap : cap B i (r i) (a i) - cap B i (r i) (x i) < D := by linarith
      have hbind : B i < (r i).f (a i) := by
        by_contra hh
        rw [not_lt] at hh
        have h1 : cap B i (r i) (a i) = (r i).f (a i) := min_eq_left hh
        have h2 := cap_le B i (r i) (x i)
        linarith
      have hcai : cap B i (r i) (a i) = B i := min_eq_right hbind.le
      have hqj := (hq j).1
      have huj := hu' j
      have hpj : D ≤ p j := by linarith
      have hpj' : p j = price B r j := rfl
      unfold price at hpj'
      rw [eq_other hij.symm] at hpj'
      split_ifs at hpj' with hc
      · have hs := code_small B hB j (r j) hc.1
        have hai : (r i).f (a i) ≤ code B j (r j) := by
          rw [hc.2]
          unfold single
          split_ifs
          · exact le_rfl
          · exact hs.1.le
        have := hs.2.2 i
        have := hB i
        linarith
      · have h1 := cap_leB B i (r i) univ
        rw [← hx] at hpj'
        linarith
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hc : cap B 0 (r 0) (a 0) + cap B 1 (r 1) (a 1)
        < cap B 0 (r 0) (x 0) + cap B 1 (r 1) (x 1) := by
      rcases optimal' B r h01 (a 0) (a 1) hd with h | ⟨h1, h2⟩
      · exact h
      · rcases eq_or_lt_of_le h1 with he | hl
        · exact absurd (h2 (le_of_eq he.symm)) (not_le.mpr hraw)
        · exact hl
    rcases lt_or_ge (cap B 1 (r 1) (a 1)) (cap B 1 (r 1) (x 1)) with h | h
    · exact main 0 1 h01 hd hraw hrev h
    · exact main 1 0 h01.symm hd.symm (by linarith) (by linarith) (by linarith)
  have h0 := hu' 0
  have h1 := hu' 1
  refine ⟨?_, ?_⟩
  · intro i
    show (r i).f (x i) - p i = (r i).f (a i) - q i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  · show p 0 + p 1 = q 0 + q 1
    linarith

/-- What happens when the opponent wants all goods only, at a small value `t`. -/
lemma full_bundle (hB : ∀ i, 0 < B i) (r : Fin 2 → Val m) {i j : Fin 2} (hij : i ≠ j) (t : ℝ)
    (hw : (r j).f = single t) (ht : 0 < t) (htB : ∀ k, t < B k) (hbig : t < cap B i (r i) univ) :
    cap B i (r i) (alloc B r i) = cap B i (r i) univ ∧
    (r i).f (alloc B r i) = (r i).f univ ∧
    cap B j (r j) (alloc B r j) = 0 ∧ cap B j (r j) univ = t := by
  have hwu : cap B j (r j) univ = t := by
    unfold cap; rw [hw]; simp [single, (htB j).le]
  have hopt := optimal' B r hij univ ∅ (disjoint_empty_right _)
  rw [cap_empty B hB, (r j).zero] at hopt
  have hne : alloc B r j ≠ univ := by
    intro h
    have hi : alloc B r i = ∅ := by
      rw [alloc_compl B r hij.symm, h]; simp
    rw [hi, h, cap_empty B hB, hwu] at hopt
    rcases hopt with h1 | ⟨h1, _⟩ <;> linarith
  have hz : (r j).f (alloc B r j) = 0 := by
    rw [hw]; simp [single, hne]
  have hcz : cap B j (r j) (alloc B r j) = 0 := by
    unfold cap; rw [hz]; exact min_eq_left (hB j).le
  have h1 := cap_mono B i (r i) (subset_univ (alloc B r i))
  have h2 := (r i).mono (subset_univ (alloc B r i))
  rw [hcz, hz] at hopt
  rcases hopt with h | ⟨h3, h4⟩
  · exact absurd h (by linarith)
  · have he : cap B i (r i) (alloc B r i) = cap B i (r i) univ := by linarith
    have := h4 (by linarith)
    exact ⟨he, by linarith, hcz, hwu⟩

/-- Truthful utility against a single-minded opponent on all goods, when not coded. -/
lemma truth_util (hB : ∀ i, 0 < B i) (r : Fin 2 → Val m) {i j : Fin 2} (hij : i ≠ j) (t : ℝ)
    (hw : (r j).f = single t) (ht : 0 < t) (htB : ∀ k, t < B k) (hnc : ¬ Coded B r i j) :
    (t < cap B i (r i) univ → util (mech B) i (r i) r = (r i).f univ - t) ∧
    (cap B i (r i) univ ≤ t → util (mech B) i (r i) r = 0 ∧ (r i).f univ ≤ t) := by
  have hpr : price B r i = cap B j (r j) univ - cap B j (r j) (alloc B r j) := by
    unfold price; rw [eq_other hij, if_neg hnc]
  have hwu : cap B j (r j) univ = t := by
    unfold cap; rw [hw]; simp [single, (htB j).le]
  constructor
  · intro hbig
    have h := full_bundle B hB r hij t hw ht htB hbig
    show (r i).f (alloc B r i) - price B r i = _
    rw [hpr, h.2.1, h.2.2.1, h.2.2.2, sub_zero]
  · intro hsmall
    have hvu : (r i).f univ ≤ t := by
      have h : min ((r i).f univ) (B i) ≤ t := hsmall
      rcases min_le_iff.mp h with h | h
      · exact h
      · exact absurd h (not_le.mpr (htB i))
    refine ⟨?_, hvu⟩
    show (r i).f (alloc B r i) - price B r i = 0
    rw [hpr, hwu]
    have hcomp : alloc B r j = (alloc B r i)ᶜ := alloc_compl B r hij
    by_cases he : alloc B r i = ∅
    · rw [hcomp, he, compl_empty, hwu, (r i).zero]; ring
    · have hne : alloc B r j ≠ univ := by
        rw [hcomp]
        intro h
        apply he
        have := congrArg compl h
        simpa using this
      have hz : cap B j (r j) (alloc B r j) = 0 := by
        unfold cap; rw [hw]; simp [single, hne, (hB j).le]
      have hz' : (r j).f (alloc B r j) = 0 := by rw [hw]; simp [single, hne]
      have hopt := optimal' B r hij ∅ univ (disjoint_empty_left _)
      rw [cap_empty B hB, (r i).zero, hwu, hz, hz'] at hopt
      have hu : (r j).f univ = t := by rw [hw]; simp [single]
      rw [hu] at hopt
      have h1 := cap_le B i (r i) (alloc B r i)
      have h2 := (r i).mono (subset_univ (alloc B r i))
      have h3 : t ≤ cap B i (r i) (alloc B r i) := by
        rcases hopt with h | ⟨h, _⟩ <;> linarith
      rw [hz]; linarith

/-- Every other report is strictly worse than the truth against some opponent. -/
lemma punish (hm : 0 < m) (hB : ∀ i, 0 < B i) {i j : Fin 2} (hij : i ≠ j) (v b : Val m)
    (hne : b.f ≠ v.f) :
    ∃ r r' : Fin 2 → Val m, r i = v ∧ r' i = b ∧ r j = r' j ∧
      util (mech B) i v r' < util (mech B) i v r := by
  have mk : ∀ (u w : Val m), ∃ r : Fin 2 → Val m, r i = u ∧ r j = w := by
    intro u w
    refine ⟨fun k => if k = i then u else w, by simp, by simp [hij.symm]⟩
  rcases eq_or_lt_of_le (cap_nonneg B hB i b univ) with hb0 | hbpos
  · -- b is the zero report
    have hbu : b.f univ = 0 := by
      have h : min (b.f univ) (B i) = 0 := hb0.symm
      rcases le_total (b.f univ) (B i) with h' | h'
      · rwa [min_eq_left h'] at h
      · rw [min_eq_right h'] at h; exact absurd h (hB i).ne'
    have hbz : ∀ S, b.f S = 0 := fun S =>
      le_antisymm (hbu ▸ b.mono (subset_univ S)) (b.nonneg S)
    have hvpos : 0 < v.f univ := by
      rcases eq_or_lt_of_le (v.nonneg univ) with h | h
      · exfalso
        apply hne
        funext S
        rw [hbz S]
        exact le_antisymm (v.nonneg S) (h ▸ v.mono (subset_univ S))
      · exact h
    set c := min (v.f univ) (min (B 0) (B 1)) with hc
    have hcpos : 0 < c := lt_min hvpos (lt_min (hB 0) (hB 1))
    obtain ⟨t, ht0, htc, htn⟩ : ∃ t, 0 < t ∧ t < c ∧ t ≠ code B i v := by
      by_cases h : code B i v = c/2
      · exact ⟨c/3, by linarith, by linarith, by rw [h]; intro hh; linarith⟩
      · exact ⟨c/2, by linarith, by linarith, fun hh => h hh.symm⟩
    have htv : t < v.f univ := lt_of_lt_of_le htc (min_le_left _ _)
    have htB : ∀ k, t < B k := by
      intro k
      have h1 : t < min (B 0) (B 1) := lt_of_lt_of_le htc (min_le_right _ _)
      fin_cases k
      · exact lt_of_lt_of_le h1 (min_le_left _ _)
      · exact lt_of_lt_of_le h1 (min_le_right _ _)
    obtain ⟨r, hri, hrj⟩ := mk v (singleVal hm t ht0.le)
    obtain ⟨r', hr'i, hr'j⟩ := mk b (singleVal hm t ht0.le)
    have hw : (r j).f = single t := by rw [hrj]; rfl
    have hw' : (r' j).f = single t := by rw [hr'j]; rfl
    have hnc : ¬ Coded B r i j := by
      rintro ⟨_, h⟩
      rw [hw, hri] at h
      have := congrFun h univ
      simp [single] at this
      exact htn this
    have hnc' : ¬ Coded B r' i j := by
      rintro ⟨h, _⟩
      rw [hr'i, ← hb0] at h
      exact lt_irrefl _ h
    refine ⟨r, r', hri, hr'i, by rw [hrj, hr'j], ?_⟩
    have h1 := (truth_util B hB r hij t hw ht0 htB hnc).1
    rw [hri] at h1
    have hcv : t < cap B i v univ := lt_min htv (htB i)
    have h2 := ((truth_util B hB r' hij t hw' ht0 htB hnc').2 (by rw [hr'i, ← hb0]; exact ht0.le)).1
    rw [hr'i] at h2
    have h3 : util (mech B) i v r' = util (mech B) i b r' := by
      have hz : (r' i).f (alloc B r' i) = 0 := by rw [hr'i]; exact hbz _
      show v.f (alloc B r' i) - price B r' i = b.f (alloc B r' i) - price B r' i
      have hxe : alloc B r' i = ∅ := by
        by_contra he
        have hne' : alloc B r' j ≠ univ := by
          rw [alloc_compl B r' hij]
          intro h
          apply he
          have := congrArg compl h
          simpa using this
        have hopt := optimal' B r' hij ∅ univ (disjoint_empty_left _)
        rw [cap_empty B hB] at hopt
        have e1 : cap B i (r' i) (alloc B r' i) = 0 := by
          unfold cap; rw [hz]; exact min_eq_left (hB i).le
        have e2 : cap B j (r' j) (alloc B r' j) = 0 := by
          unfold cap; rw [hw']; simp [single, hne', (hB j).le]
        have e3 : cap B j (r' j) univ = t := by
          unfold cap; rw [hw']; simp [single, (htB j).le]
        rw [e1, e2, e3] at hopt
        rcases hopt with h | ⟨h, _⟩ <;> linarith
      rw [hxe, v.zero, b.zero]
    rw [h3, h2, h1 hcv]
    linarith
  · have hbound := bound_pos B hB i b hbpos
    have hs := code_small B hB i b hbpos
    set t := code B i b with ht
    have htB : ∀ k, t < B k := fun k => by
      have := hs.2.2 k
      have := hB k
      linarith
    obtain ⟨r, hri, hrj⟩ := mk v (singleVal hm t hs.1.le)
    obtain ⟨r', hr'i, hr'j⟩ := mk b (singleVal hm t hs.1.le)
    have hw : (r j).f = single t := by rw [hrj]; rfl
    have hw' : (r' j).f = single t := by rw [hr'j]; rfl
    have hnc : ¬ Coded B r i j := by
      rintro ⟨hv, h⟩
      rw [hw, hri] at h
      rw [hri] at hv
      have := congrFun h univ
      simp [single] at this
      exact hne (code_inj B i b v hbound (bound_pos B hB i v hv) this)
    have hc' : Coded B r' i j := ⟨hr'i ▸ hbpos, by rw [hw', hr'i]⟩
    refine ⟨r, r', hri, hr'i, by rw [hrj, hr'j], ?_⟩
    have htb : t < cap B i (r' i) univ := by
      rw [hr'i]; linarith [hs.2.1, hs.1]
    have hfb := full_bundle B hB r' hij t hw' hs.1 htB htb
    have hdev : util (mech B) i v r' ≤ v.f univ - cap B i b univ := by
      show v.f (alloc B r' i) - price B r' i ≤ _
      have hpr : price B r' i = cap B i b univ := by
        unfold price
        rw [eq_other hij, if_pos hc', hfb.1, hr'i]
      rw [hpr]
      exact sub_le_sub_right (v.mono (subset_univ _)) _
    have htr := truth_util B hB r hij t hw hs.1 htB hnc
    rw [hri] at htr
    rcases lt_or_ge t (cap B i v univ) with h | h
    · rw [htr.1 h]
      linarith [hs.2.1, hs.1]
    · obtain ⟨h1, h2⟩ := htr.2 h
      rw [h1]
      linarith [hs.2.1, hs.1]

lemma noSafe (hm : 0 < m) (hB : ∀ i, 0 < B i) : NoSafe (mech (m := m) B) := by
  intro i j hij v b hsafe r r' hri hr'i hj
  by_cases hbv : b.f = v.f
  · have : b = v := by
      cases b; cases v; simp at hbv; subst hbv; rfl
    subst this
    have : r = r' := by
      funext k
      by_cases hk : k = i
      · rw [hk, hri, hr'i]
      · have : k = j := by
          rw [← eq_other hij]
          unfold other
          fin_cases i <;> fin_cases k <;> simp_all
        rw [this, hj]
    rw [this]
  · obtain ⟨s, s', h1, h2, h3, h4⟩ := punish B hm hB hij v b hbv
    exact absurd (hsafe s s' h1 h2 h3) (not_le.mpr h4)

lemma notTruthful (hm : 0 < m) (hB : ∀ i, 0 < B i) : NotTruthful (mech (m := m) B) := by
  set c := min (B 0) (B 1) with hc
  have hcpos : 0 < c := lt_min (hB 0) (hB 1)
  have hcB : ∀ k : Fin 2, c ≤ B k := by
    intro k; fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  -- all non-empty bundles worth `a`
  have mkv : ∀ a : ℝ, 0 ≤ a → ∃ u : Val m, u.f univ = a ∧ ∀ S, S ≠ ∅ → u.f S = a := by
    intro a ha
    refine ⟨⟨fun S => if S = ∅ then 0 else a, by simp, ?_⟩, ?_, ?_⟩
    · intro S T h
      by_cases hS : S = ∅
      · simp only [hS, if_true]; split_ifs <;> linarith
      · have hT : T ≠ ∅ := fun hT => hS (subset_empty.mp (hT ▸ h))
        simp [hS, hT]
    · simp [(empty_ne_univ' hm).symm]
    · intro S hS; simp [hS]
  obtain ⟨v, hv, hvS⟩ := mkv (c/2) (by linarith)
  obtain ⟨b, hb, _⟩ := mkv (c/3) (by linarith)
  have hcv : cap B 0 v univ = c/2 := by
    unfold cap; rw [hv]; exact min_eq_left (by linarith [hcB 0])
  have hcb : cap B 0 b univ = c/3 := by
    unfold cap; rw [hb]; exact min_eq_left (by linarith [hcB 0])
  have hs := code_small B hB 0 v (by rw [hcv]; linarith)
  set t := code B 0 v with ht
  have ht4 : t < c/4 := by have := hs.2.1; rw [hcv] at this; linarith
  have htB : ∀ k, t < B k := fun k => by linarith [hcB k]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  set w := singleVal hm t hs.1.le with hwdef
  set r : Fin 2 → Val m := fun k => if k = 0 then v else w with hr
  set r' : Fin 2 → Val m := fun k => if k = 0 then b else w with hr'
  have hr0 : r 0 = v := by simp [hr]
  have hr'0 : r' 0 = b := by simp [hr']
  have hw1 : (r 1).f = single t := by simp [hr, hwdef, singleVal]
  have hw1' : (r' 1).f = single t := by simp [hr', hwdef, singleVal]
  refine ⟨0, v, r, r', hr0, ?_, ?_⟩
  · intro j hj
    simp [hr, hr', hj]
  have htr : t < cap B 0 (r 0) univ := by rw [hr0, hcv]; linarith
  have htr' : t < cap B 0 (r' 0) univ := by rw [hr'0, hcb]; linarith
  have f1 := full_bundle B hB r h01 t hw1 hs.1 htB htr
  have f2 := full_bundle B hB r' h01 t hw1' hs.1 htB htr'
  have hcoded : Coded B r 0 1 := ⟨by rw [hr0, hcv]; linarith, by rw [hw1, hr0]⟩
  have hncoded : ¬ Coded B r' 0 1 := by
    rintro ⟨_, h⟩
    rw [hw1', hr'0] at h
    have h' := congrFun h univ
    simp [single] at h'
    have hbpos : 0 < cap B 0 b univ := by rw [hcb]; linarith
    have := code_inj B 0 v b (bound_pos B hB 0 v (by rw [hcv]; linarith))
      (bound_pos B hB 0 b hbpos) h'
    have := congrFun this univ
    rw [hv, hb] at this
    linarith
  have u1 : util (mech B) 0 v r = 0 := by
    show v.f (alloc B r 0) - price B r 0 = 0
    have hp : price B r 0 = cap B 0 v univ := by
      unfold price
      rw [eq_other h01, if_pos hcoded, f1.1, hr0]
    have hx : v.f (alloc B r 0) = c/2 := by
      have := f1.2.1; rw [hr0] at this; rw [this, hv]
    rw [hp, hx, hcv]; ring
  have u2 : util (mech B) 0 v r' = c/2 - t := by
    show v.f (alloc B r' 0) - price B r' 0 = c/2 - t
    have hp : price B r' 0 = t := by
      unfold price
      rw [eq_other h01, if_neg hncoded, f2.2.2.1, f2.2.2.2, sub_zero]
    have hxne : alloc B r' 0 ≠ ∅ := by
      intro h
      have := f2.2.1
      rw [h, hr'0, b.zero, hb] at this
      linarith
    have hx : v.f (alloc B r' 0) = c/2 := by
      exact hvS _ hxne
    rw [hp, hx]
  rw [u1, u2]; linarith

/-- Two bidders, any number `m ≥ 1` of goods, any positive public budgets. -/
theorem degree_n_minus_one_with_public_budgets (hm : 0 < m) (B : Fin 2 → ℝ) (hB : ∀ i, 0 < B i) :
    ∃ M : Mech m, Feasible M ∧ IR B M ∧ PO B M ∧ NAH B M ∧ NoSafe M ∧ NotTruthful M :=
  ⟨mech B, feasible B, ir B hB, po B hm hB, nah B hB, noSafe B hm hB, notTruthful B hm hB⟩

end PB

#print axioms PB.degree_n_minus_one_with_public_budgets
