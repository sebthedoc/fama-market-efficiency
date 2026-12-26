import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
One-way payment channel with rejection (Bastankhah, Chatterjee, Maddah-Ali, Schmid,
Svoboda and Yeo, arXiv 2209.11936, Conjecture 1).

Payments `x 0, x 1, ...` arrive one by one. Rejecting `x` costs `R * x + f2`. A recharge that
puts `F` into the channel costs `F + f1`. A payment is accepted only if the balance covers it.
-/

namespace Channel

/-- What is done when one payment arrives: the funds put in by each recharge (one entry for
each recharge, the empty list if there is none), and whether the payment is then accepted. -/
structure Act where
  adds : List ℝ
  acc : Bool

/-- Balance after the first `n` payments; the channel starts empty. -/
noncomputable def bal (x : ℕ → ℝ) (a : ℕ → Act) : ℕ → ℝ
  | 0 => 0
  | n + 1 => bal x a n + (a n).adds.sum - (if (a n).acc then x n else 0)

/-- Total cost after the first `n` payments. -/
noncomputable def cost (f1 R f2 : ℝ) (x : ℕ → ℝ) (a : ℕ → Act) : ℕ → ℝ
  | 0 => 0
  | n + 1 => cost f1 R f2 x a n + ((a n).adds.map (fun F => F + f1)).sum
      + (if (a n).acc then 0 else R * x n + f2)

/-- The first `n` actions are allowed: no negative funds, and an accepted payment is covered. -/
def Feasible (x : ℕ → ℝ) (a : ℕ → Act) (n : ℕ) : Prop :=
  ∀ i < n, (∀ F ∈ (a i).adds, 0 ≤ F) ∧ ((a i).acc = true → x i ≤ bal x a i + (a i).adds.sum)

/-- Cost of the offline optimum on the first `n` payments. -/
noncomputable def opt (f1 R f2 : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf {C | ∃ a, Feasible x a n ∧ C = cost f1 R f2 x a n}

/-- A deterministic online algorithm: an action for each list of payments seen so far
(the payment to be decided is the last one). -/
abbrev Alg := List ℝ → Act

/-- The actions of an algorithm on a stream. -/
def play (A : Alg) (x : ℕ → ℝ) (i : ℕ) : Act := A ((List.range (i + 1)).map x)

/-- `A` is `c`-competitive: on every stream of positive payments, after every payment. -/
def Competitive (f1 R f2 c : ℝ) (A : Alg) : Prop :=
  ∀ x : ℕ → ℝ, (∀ i, 0 < x i) → ∀ n,
    Feasible x (play A x) n ∧ cost f1 R f2 x (play A x) n ≤ c * opt f1 R f2 x n

lemma sum_map_add (f : ℝ) (l : List ℝ) :
    (l.map (fun F => F + f)).sum = l.sum + f * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

lemma sum_nonneg' (l : List ℝ) (h : ∀ F ∈ l, 0 ≤ F) : 0 ≤ l.sum := List.sum_nonneg h

lemma feasible_mono {x a m n} (h : Feasible x a n) (hmn : m ≤ n) : Feasible x a m :=
  fun i hi => h i (lt_of_lt_of_le hi hmn)

lemma cost_nonneg {f1 R f2 : ℝ} (h1 : 0 ≤ f1) (hR : 0 ≤ R) (h2 : 0 ≤ f2) {x : ℕ → ℝ}
    (hx : ∀ i, 0 < x i) {a : ℕ → Act} : ∀ n, Feasible x a n → 0 ≤ cost f1 R f2 x a n := by
  intro n
  induction n with
  | zero => intro _; simp [cost]
  | succ n ih =>
    intro h
    have h0 := ih (feasible_mono h n.le_succ)
    have h3 := sum_nonneg' _ (h n n.lt_succ_self).1
    have h4 : 0 ≤ f1 * ((a n).adds.length : ℝ) := by positivity
    have h5 : 0 ≤ (if (a n).acc then 0 else R * x n + f2) := by
      split_ifs
      · exact le_rfl
      · have := mul_nonneg hR (hx n).le; linarith
    simp only [cost, sum_map_add]; linarith

lemma opt_le {f1 R f2 : ℝ} (h1 : 0 ≤ f1) (hR : 0 ≤ R) (h2 : 0 ≤ f2) {x : ℕ → ℝ}
    (hx : ∀ i, 0 < x i) {a : ℕ → Act} {n : ℕ} (h : Feasible x a n) :
    opt f1 R f2 x n ≤ cost f1 R f2 x a n := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro C ⟨b, hb, rfl⟩
    exact cost_nonneg h1 hR h2 hx n hb
  · exact ⟨a, h, rfl⟩

lemma opt_nonneg {f1 R f2 : ℝ} (h1 : 0 ≤ f1) (hR : 0 ≤ R) (h2 : 0 ≤ f2) {x : ℕ → ℝ}
    (hx : ∀ i, 0 < x i) (n : ℕ) : 0 ≤ opt f1 R f2 x n := by
  apply Real.sInf_nonneg
  rintro C ⟨b, hb, rfl⟩
  exact cost_nonneg h1 hR h2 hx n hb

/-! ### Two offline plans on a constant stream -/

lemma opt_le_reject {f1 R f2 e : ℝ} (h1 : 0 ≤ f1) (hR : 0 ≤ R) (h2 : 0 ≤ f2) (he : 0 < e) (n : ℕ) :
    opt f1 R f2 (fun _ => e) n ≤ n * (R * e + f2) := by
  have hf : Feasible (fun _ => e) (fun _ => ⟨[], false⟩) n := by
    intro i _; simp
  refine (opt_le h1 hR h2 (fun _ => he) hf).trans (le_of_eq ?_)
  clear hf
  induction n with
  | zero => simp [cost]
  | succ n ih => simp only [cost, ih]; push_cast; simp; ring

lemma opt_le_accept {f1 R f2 e : ℝ} (h1 : 0 ≤ f1) (hR : 0 ≤ R) (h2 : 0 ≤ f2) (he : 0 < e) (n : ℕ) :
    opt f1 R f2 (fun _ => e) n ≤ f1 + n * e := by
  let a : ℕ → Act := fun i => ⟨if i = 0 then [n * e] else [], true⟩
  have hb : ∀ k, bal (fun _ => e) a (k + 1) = n * e - (k + 1) * e := by
    intro k
    induction k with
    | zero => simp [bal, a]
    | succ k ih => rw [bal, ih]; simp [a]; ring
  have hc : ∀ k, cost f1 R f2 (fun _ => e) a (k + 1) = n * e + f1 := by
    intro k
    induction k with
    | zero => simp [cost, a]
    | succ k ih => rw [cost, ih]; simp [a]
  have hf : Feasible (fun _ => e) a n := by
    intro i hi
    constructor
    · intro F hF
      by_cases h0 : i = 0
      · simp [a, h0] at hF; rw [hF]; positivity
      · simp [a, h0] at hF
    · intro _
      rcases i with _ | k
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hi
        simp [bal, a]; nlinarith
      · rw [hb]
        have : ((k : ℝ) + 1 + 1) ≤ n := by exact_mod_cast hi
        simp [a]; nlinarith
  refine (opt_le h1 hR h2 (fun _ => he) hf).trans ?_
  rcases n with _ | k
  · simp [cost]; exact h1
  · rw [hc]; linarith

/-! ### The adversary: one constant stream of tiny payments -/

/-- The arithmetic at the first recharge: `q` is the rejection cost paid so far, `p` the sum of the
payments so far, `F` the funds put in. -/
lemma first_recharge {f c g G e r q p F : ℝ} (hf : 0 < f) (he : 0 < e) (hr0 : 0 < r)
    (hc2 : 5 / 2 ≤ c) (hc3 : c ≤ 3) (hGpos : 0 < G) (hGf : G ≤ f) (hrG : 12 * r ≤ G)
    (her : 12 * e ≤ r) (hG : G = g - (c - 2) * f) (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hne : 12 * f * p ≤ G * q) (k1 : F ≤ c * (f + p + e) - q - f)
    (k2 : F ≤ c * (q + r) - q - f) :
    c * (f + p) - c * g - q + (c - 1) * F - f ≤ c * (-(G / 2)) := by
  have hc1 : 0 ≤ c - 1 := by linarith
  have hc0 : 0 ≤ c := by linarith
  rcases le_total q f with hq | hq
  · have hp : 12 * p ≤ G := by
      have : f * (12 * p) ≤ f * G := by
        linarith [mul_le_mul_of_nonneg_left hq hGpos.le]
      exact le_of_mul_le_mul_left this hf
    have t := mul_le_mul_of_nonneg_left k2 hc1
    have t2 : (c - 2) * q ≤ (c - 2) * f := mul_le_mul_of_nonneg_left hq (by linarith)
    have t3 : (c - 1) * r ≤ 2 * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
    have t4 : (c - 2) * q - g + p + (c - 1) * r ≤ -(G / 2) := by linarith
    have t5 := mul_le_mul_of_nonneg_left t4 hc0
    calc _ ≤ c * (f + p) - c * g - q + (c - 1) * (c * (q + r) - q - f) - f := by linarith
      _ = c * ((c - 2) * q - g + p + (c - 1) * r) := by ring
      _ ≤ _ := t5
  · have t := mul_le_mul_of_nonneg_left k1 hc1
    have hp : 12 * p ≤ G + (q - f) := by
      have : f * (12 * p) ≤ f * (G + (q - f)) := by
        have := mul_le_mul_of_nonneg_right hGf (by linarith : 0 ≤ q - f)
        nlinarith
      exact le_of_mul_le_mul_left this hf
    have t3 : c * p ≤ 3 * p := mul_le_mul_of_nonneg_right hc3 hp0
    have t4 : (c - 1) * e ≤ 2 * e := mul_le_mul_of_nonneg_right (by linarith) he.le
    have t5 : c * f + c * p - q - f - g + (c - 1) * e ≤ -(G / 2) := by linarith
    have t6 := mul_le_mul_of_nonneg_left t5 hc0
    calc _ ≤ c * (f + p) - c * g - q + (c - 1) * (c * (f + p + e) - q - f) - f := by linarith
      _ = c * (c * f + c * p - q - f - g + (c - 1) * e) := by ring
      _ ≤ _ := t6

/-- The core. `f` is the fixed cost of a recharge, `r` the cost of one rejection, `e` the size of
every payment, `g = f / (c - 1)`, `G = g - (c - 2) f > 0`. No feasible plan stays within `c`
times both offline plans for ever. -/
lemma core {f R f2 c g G e r : ℝ} (hf : 0 < f) (he : 0 < e) (hr : R * e + f2 = r) (hr0 : 0 < r)
    (hc2 : 5 / 2 ≤ c) (hc3 : c ≤ 3) (hg : g * (c - 1) = f) (hG : G = g - (c - 2) * f)
    (hGpos : 0 < G) (hGf : G ≤ f) (hrG : 12 * r ≤ G) (heG : 12 * f * e ≤ G * r) (a : ℕ → Act)
    (hfe : ∀ n, Feasible (fun _ => e) a n)
    (H1 : ∀ n : ℕ, cost f R f2 (fun _ => e) a n ≤ c * (f + n * e))
    (H2 : ∀ n : ℕ, cost f R f2 (fun _ => e) a n ≤ c * (n * r)) : False := by
  set B := bal (fun _ => e) a with hB
  set J := cost f R f2 (fun _ => e) a with hJ
  have her : 12 * e ≤ r := by
    have : f * (12 * e) ≤ f * r := by nlinarith
    exact le_of_mul_le_mul_left this hf
  have hF0 : ∀ n, 0 ≤ (a n).adds.sum := fun n =>
    sum_nonneg' _ (hfe (n + 1) n n.lt_succ_self).1
  have hBs : ∀ n, B (n + 1) = B n + (a n).adds.sum - (if (a n).acc then e else 0) := fun n => rfl
  have hJs : ∀ n, J (n + 1) = J n + ((a n).adds.sum + f * (a n).adds.length)
      + (if (a n).acc then 0 else r) := by
    intro n; rw [hJ, cost, sum_map_add, hr]
  have hB0 : ∀ n, 0 ≤ B n := by
    intro n
    induction n with
    | zero => simp [hB, bal]
    | succ n ih =>
      rw [hBs]
      have h := (hfe (n + 1) n n.lt_succ_self).2
      have := hF0 n
      by_cases hacc : (a n).acc = true
      · have := h hacc; simp only [hacc, ite_true]; linarith
      · simp only [hacc]; simp; linarith
  -- before the first recharge everything is rejected
  have pre : ∀ n, (∀ i < n, (a i).adds = []) → B n = 0 ∧ J n = n * r := by
    intro n
    induction n with
    | zero => intro _; simp [hB, hJ, bal, cost]
    | succ n ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (fun i hi => h i (hi.trans n.lt_succ_self))
      have h3 := h n n.lt_succ_self
      have h4 : (a n).acc = false := by
        by_contra hcon
        have := (hfe (n + 1) n n.lt_succ_self).2 (by simpa using hcon)
        rw [← hB, h1, h3] at this
        simp at this; linarith
      rw [hBs, hJs, h1, h2, h3, h4]
      constructor
      · simp
      · push_cast; simp; ring
  -- there is a first recharge
  have hex : ∃ n, (a n).adds ≠ [] := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := exists_nat_gt (3 * f / (r - 3 * e))
    have hd : 0 < r - 3 * e := by linarith
    rw [div_lt_iff₀ hd] at hn
    have h1 := H1 n
    rw [(pre n (fun i _ => hcon i)).2] at h1
    have h2 : 0 ≤ (n : ℝ) * e := by positivity
    nlinarith
  -- the potential
  let s : ℕ → ℝ := fun n => c * (f + n * e + B n) - c * g - J n
  have hsdef : ∀ n, s n = c * (f + n * e + B n) - c * g - J n := fun n => rfl
  have hlen : ∀ n, (a n).adds ≠ [] → (1 : ℝ) ≤ (a n).adds.length := by
    intro n h
    exact_mod_cast List.length_pos_iff.mpr h
  have hstep : ∀ n, s (n + 1) ≤ s n + (c - 1) * (a n).adds.sum - f * (a n).adds.length := by
    intro n
    rw [hsdef, hsdef, hBs, hJs]
    push_cast
    by_cases hacc : (a n).acc = true
    · simp only [hacc, ite_true]; linarith
    · simp only [hacc]; simp; nlinarith
  have hstart : ∃ n, s n ≤ -G := by
    classical
    let n := Nat.find hex
    have hn : (a n).adds ≠ [] := Nat.find_spec hex
    have hmin : ∀ i < n, (a i).adds = [] := fun i hi => by
      have := Nat.find_min hex hi; simpa using this
    obtain ⟨b0, j0⟩ := pre n hmin
    refine ⟨n + 1, (hstep n).trans ?_⟩
    have hl := hlen n hn
    have hlf : f ≤ f * ((a n).adds.length : ℝ) := by nlinarith
    have k1 := H1 (n + 1)
    have k2 := H2 (n + 1)
    have hrej : 0 ≤ (if (a n).acc then (0 : ℝ) else r) := by split_ifs <;> linarith
    rw [hJs, j0] at k1 k2
    push_cast at k1 k2
    rw [add_mul, one_mul] at k1 k2
    rw [hsdef, b0, j0]
    generalize (a n).adds.sum = F at *
    generalize f * ((a n).adds.length : ℝ) = M at *
    generalize (if (a n).acc then (0 : ℝ) else r) = z at *
    have hq0 : 0 ≤ (n : ℝ) * r := by positivity
    have hne : 12 * f * ((n : ℝ) * e) ≤ G * (n * r) := by
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hp0 : 0 ≤ (n : ℝ) * e := by positivity
    generalize (n : ℝ) * r = q at *
    have k1' : F ≤ c * (f + n * e + e) - q - f := by linarith
    have k2' : F ≤ c * (q + r) - q - f := by linarith
    generalize (n : ℝ) * e = p at *
    have key := first_recharge hf he hr0 hc2 hc3 hGpos hGf hrG her hG hq0 hp0 hne k1' k2'
    linarith [mul_le_mul_of_nonneg_right hc2 hGpos.le]
  -- every recharge and every rejection lowers the potential by a fixed amount
  let k : ℝ := min G (r - 3 * e)
  have hk : 0 < k := lt_min hGpos (by linarith)
  have hdrop : ∀ n, s n ≤ -G →
      (s (n + 1) ≤ s n - k) ∨ (s (n + 1) = s n ∧ B (n + 1) = B n - e) := by
    intro n hs
    by_cases hadd : (a n).adds = []
    · by_cases hacc : (a n).acc = true
      · right
        rw [hsdef, hsdef, hBs, hJs, hadd]
        push_cast
        simp only [hacc, ite_true, List.sum_nil, List.length_nil, Nat.cast_zero]; constructor <;> ring
      · left
        have hk2 : k ≤ r - 3 * e := min_le_right _ _
        rw [hsdef, hsdef, hBs, hJs, hadd]
        push_cast
        simp only [hacc]; simp; nlinarith
    · left
      have hk1 : k ≤ G := min_le_left _ _
      have hl := hlen n hadd
      have hlf : f ≤ f * ((a n).adds.length : ℝ) := by nlinarith
      have k1 := H1 (n + 1)
      have hrej : 0 ≤ (if (a n).acc then (0 : ℝ) else r) := by split_ifs <;> linarith
      rw [hJs] at k1
      push_cast at k1
      have h1 := hstep n
      have hb := hB0 n
      have hs' := hsdef n
      generalize s (n + 1) = s' at *
      generalize s n = s0 at *
      generalize (a n).adds.sum = F at *
      generalize f * ((a n).adds.length : ℝ) = M at *
      generalize (if (a n).acc then (0 : ℝ) else r) = z at *
      have hF : F ≤ s0 + c * g - c * B n + c * e - f := by linarith
      have t := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ c - 1)
      have t1 : 0 ≤ (c - 1) * (c * B n) := by
        apply mul_nonneg (by linarith); exact mul_nonneg (by linarith) hb
      have t2 : (c - 1) * (c * g) = c * f := by rw [← hg]; ring
      have hcc : (c - 1) * c ≤ 6 := by nlinarith
      have t3 : (c - 1) * c * e ≤ 6 * e := mul_le_mul_of_nonneg_right hcc he.le
      have t4 : (c - 1) * s0 ≤ (c - 1) * (-G) := mul_le_mul_of_nonneg_left hs (by linarith)
      nlinarith
  obtain ⟨n0, hn0⟩ := hstart
  have hmon : ∀ m, s (n0 + m) ≤ -G := by
    intro m
    induction m with
    | zero => exact hn0
    | succ m ih =>
      rcases hdrop _ ih with h | h
      · have : s (n0 + (m + 1)) = s (n0 + m + 1) := rfl
        linarith
      · have : s (n0 + (m + 1)) = s (n0 + m + 1) := rfl
        linarith [h.1]
  have hbdd : ∀ n, -(c * g) ≤ s n := by
    intro n
    rw [hsdef]
    have := H1 n
    have h2 : 0 ≤ c * B n := mul_nonneg (by linarith) (hB0 n)
    nlinarith
  -- so from some point on every payment is accepted without a recharge: impossible
  let S : Set ℝ := Set.range (fun m => s (n0 + m))
  have hSne : S.Nonempty := Set.range_nonempty _
  have hSb : BddBelow S := ⟨-(c * g), by rintro _ ⟨m, rfl⟩; exact hbdd _⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hk)
  have hall : ∀ j, s (n0 + m + j) = s (n0 + m) ∧ B (n0 + m + j) = B (n0 + m) - j * e := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : s (n0 + m + j) ≤ -G := by rw [ih.1]; exact hmon m
      have hlow : sInf S ≤ s (n0 + m + j + 1) := csInf_le hSb ⟨m + j + 1, by simp [add_assoc]⟩
      have hm' : s (n0 + m) < sInf S + k := hm
      rcases hdrop _ hle with h | h
      · exfalso; rw [ih.1] at h; linarith
      · refine ⟨h.1.trans ih.1, ?_⟩
        have : B (n0 + m + (j + 1)) = B (n0 + m + j + 1) := rfl
        rw [this, h.2, ih.2]; push_cast; ring
  obtain ⟨j, hj⟩ := exists_nat_gt (B (n0 + m) / e)
  rw [div_lt_iff₀ he] at hj
  have := hB0 (n0 + m + j)
  rw [(hall j).2] at this
  linarith

/-- **The conjectured lower bound.** Let `c < 2 + (√5 - 1)/2`. For every `f1 > 0` and `R ≥ 0`,
as soon as `f2 > 0` is small enough, no deterministic online algorithm is `c`-competitive. -/
theorem no_better_ratio {c : ℝ} (hc : c < 2 + (√5 - 1) / 2) {f1 R : ℝ} (h1 : 0 < f1)
    (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ f2, 0 < f2 → f2 < δ → ¬ ∃ A : Alg, Competitive f1 R f2 c A := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h50 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have h5a : 2 < √5 := by nlinarith
  have h5b : √5 < 5 / 2 := by nlinarith
  set d := max c (5 / 2) with hd
  have hd1 : 5 / 2 ≤ d := le_max_right _ _
  have hd2 : d < 2 + (√5 - 1) / 2 := max_lt hc (by linarith)
  have hd3 : d ≤ 3 := by linarith
  have hprod : (d - 1) * (d - 2) < 1 := by nlinarith
  have hdp : 0 < d - 1 := by linarith
  let g := f1 / (d - 1)
  have hg : g * (d - 1) = f1 := div_mul_cancel₀ _ hdp.ne'
  let G := g - (d - 2) * f1
  have hGpos : 0 < G := by
    have : 0 < G * (d - 1) := by
      have : G * (d - 1) = f1 * (1 - (d - 1) * (d - 2)) := by
        simp only [G]; rw [sub_mul, hg]; ring
      rw [this]; exact mul_pos h1 (by linarith)
    exact (mul_pos_iff_of_pos_right hdp).mp this
  have hgpos : 0 < g := div_pos h1 hdp
  have hGf : G ≤ f1 := by
    have : g ≤ f1 := by nlinarith
    have : 0 ≤ (d - 2) * f1 := mul_nonneg (by linarith) h1.le
    simp only [G]; linarith
  refine ⟨G / 24, by positivity, ?_⟩
  rintro f2 hf2 hsmall ⟨A, hA⟩
  let e := min (G * f2 / (12 * f1)) (G / (24 * (R + 1)))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : 12 * f1 * e ≤ G * f2 := by
    have := min_le_left (G * f2 / (12 * f1)) (G / (24 * (R + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have he2 : 24 * (R * e) ≤ G := by
    have := min_le_right (G * f2 / (12 * f1)) (G / (24 * (R + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    have h' : e * (24 * (R + 1)) ≤ G := this
    nlinarith
  have hRe : 0 ≤ R * e := mul_nonneg hR he.le
  have hopt := opt_nonneg h1.le hR hf2.le (x := fun _ => e) (fun _ => he)
  have hcd : c ≤ d := le_max_left _ _
  refine core (f := f1) (R := R) (f2 := f2) (c := d) (g := g) (G := G) (e := e)
    (r := R * e + f2) h1 he rfl (by linarith) hd1 hd3 hg rfl hGpos hGf (by linarith)
    (by nlinarith) (play A (fun _ => e)) (fun n => (hA _ (fun _ => he) n).1) ?_ ?_
  · intro n
    have := (hA _ (fun _ => he) n).2
    have h3 := opt_le_accept h1.le hR hf2.le he n
    have h4 := mul_le_mul_of_nonneg_right hcd (hopt n)
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ d)
    linarith
  · intro n
    have := (hA _ (fun _ => he) n).2
    have h3 := opt_le_reject h1.le hR hf2.le he n
    have h4 := mul_le_mul_of_nonneg_right hcd (hopt n)
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ d)
    linarith

/-- **Conjecture 1 as printed**, with the fees as part of the setting: for no
`c < 2 + (√5 - 1)/2` is there, for all positive fees, a `c`-competitive deterministic
algorithm, even if the algorithm may depend on the fees. -/
theorem conjecture_one {c : ℝ} (hc : c < 2 + (√5 - 1) / 2) :
    ¬ ∀ f1 R f2 : ℝ, 0 < f1 → 0 < R → 0 < f2 → ∃ A : Alg, Competitive f1 R f2 c A := by
  intro h
  obtain ⟨δ, hδ, H⟩ := no_better_ratio hc (f1 := 1) (R := 1) one_pos zero_le_one
  exact H (δ / 2) (by linarith) (by linarith) (h 1 1 (δ / 2) one_pos one_pos (by linarith))

/-! ### For some fees a smaller ratio is reached -/

/-- Funds after the payments of `l`, latest payment first, under the rule "when the funds do not
cover all payments so far, recharge up to their sum plus `f`". -/
noncomputable def fundsAfter (f : ℝ) : List ℝ → ℝ
  | [] => 0
  | y :: l => if (y :: l).sum ≤ fundsAfter f l then fundsAfter f l else (y :: l).sum + f

/-- The rule itself (it never rejects). -/
noncomputable def topUp (f : ℝ) : Alg := fun h =>
  match h.reverse with
  | [] => ⟨[], true⟩
  | y :: l => ⟨if (y :: l).sum ≤ fundsAfter f l then []
      else [(y :: l).sum + f - fundsAfter f l], true⟩

/-- With `R ≥ 1` and `f2 ≥ f1`, the ratio 2 is reached. So Conjecture 1 speaks of the worst case
over the fees; it does not hold for each choice of the fees. -/
theorem ratio_two {f1 R f2 : ℝ} (h1 : 0 < f1) (hR : 1 ≤ R) (h2 : f1 ≤ f2) :
    Competitive f1 R f2 2 (topUp f1) := by
  intro x hx
  let h : ℕ → List ℝ := fun n => ((List.range n).map x).reverse
  have hh : ∀ n, h (n + 1) = x n :: h n := by
    intro n; simp [h, List.range_succ]
  have hplay : ∀ n, play (topUp f1) x n =
      ⟨if (x n :: h n).sum ≤ fundsAfter f1 (h n) then []
        else [(x n :: h n).sum + f1 - fundsAfter f1 (h n)], true⟩ := by
    intro n
    have : ((List.range (n + 1)).map x).reverse = x n :: h n := hh n
    simp only [play, topUp, this]
  have hsum : ∀ n, (h (n + 1)).sum = x n + (h n).sum := by intro n; rw [hh, List.sum_cons]
  have hs0 : ∀ n, 0 ≤ (h n).sum := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih => rw [hsum]; linarith [hx n]
  have hfun : ∀ n, fundsAfter f1 (h (n + 1)) =
      if (x n :: h n).sum ≤ fundsAfter f1 (h n) then fundsAfter f1 (h n)
        else (x n :: h n).sum + f1 := by intro n; rw [hh]; rfl
  -- state of the rule
  have inv : ∀ n, bal x (play (topUp f1) x) n = fundsAfter f1 (h n) - (h n).sum ∧
      (h n).sum ≤ fundsAfter f1 (h n) ∧ fundsAfter f1 (h n) ≤ (h n).sum + f1 ∧
      cost f1 R f2 x (play (topUp f1) x) n ≤ 2 * fundsAfter f1 (h n) ∧
      Feasible x (play (topUp f1) x) n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [bal, h, fundsAfter], by simp [h, fundsAfter],
        by simp [h, fundsAfter]; exact h1.le, by simp [cost, h, fundsAfter], ?_⟩
      intro i hi; omega
    | succ n ih =>
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      have hp := hplay n
      have hxn := hx n
      have hf' := hfun n
      have hs' := hsum n
      by_cases hc : (x n :: h n).sum ≤ fundsAfter f1 (h n)
      · rw [if_pos hc] at hp hf'
        rw [List.sum_cons] at hc
        refine ⟨?_, by rw [hf', hs']; exact hc, by rw [hf', hs']; linarith, ?_, ?_⟩
        · rw [bal, hp, i1, hf', hs']; simp; ring
        · rw [cost, hp, hf']; simp; exact i4
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
          · exact i5 i h'
          · rw [hp, i1]; simp; linarith
      · rw [if_neg hc] at hp hf'
        rw [List.sum_cons] at hc hp hf'
        push Not at hc
        refine ⟨?_, by rw [hf', hs']; linarith, by rw [hf', hs'], ?_, ?_⟩
        · rw [bal, hp, i1, hf', hs']; simp; ring
        · rw [cost, hp, hf']; simp; linarith
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
          · exact i5 i h'
          · rw [hp, i1]; simp; constructor <;> linarith
  -- every offline plan pays at least the payments plus `f1`
  have low : ∀ a : ℕ → Act, ∀ n, Feasible x a n →
      0 ≤ bal x a n ∧ (h n).sum + bal x a n ≤ cost f1 R f2 x a n ∧
      (1 ≤ n → f1 + (h n).sum + bal x a n ≤ cost f1 R f2 x a n) := by
    intro a n
    induction n with
    | zero => intro _; simp [bal, cost, h]
    | succ n ih =>
      intro hfe
      obtain ⟨j1, j2, j3⟩ := ih (feasible_mono hfe n.le_succ)
      obtain ⟨p1, p2⟩ := hfe n n.lt_succ_self
      have hF := sum_nonneg' _ p1
      have hxn := hx n
      have hlen : 0 ≤ f1 * ((a n).adds.length : ℝ) := by positivity
      have hs' := hsum n
      have hRx : x n ≤ R * x n := by nlinarith
      simp only [bal, cost, sum_map_add]
      rw [hs']
      by_cases hacc : (a n).acc = true
      · have p := p2 hacc
        simp only [hacc, ite_true]
        refine ⟨by linarith, by linarith, fun _ => ?_⟩
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          have hne : (a 0).adds ≠ [] := by
            intro hnil; rw [hnil] at p; simp [bal] at p; linarith
          have : (1 : ℝ) ≤ (a 0).adds.length := by
            exact_mod_cast List.length_pos_iff.mpr hne
          nlinarith
        · linarith [j3 h0]
      · simp only [hacc]
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  intro n
  obtain ⟨_, _, i3, i4, i5⟩ := inv n
  refine ⟨i5, ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have := opt_nonneg h1.le (by linarith) (by linarith) hx 0 (f1 := f1) (R := R) (f2 := f2)
    simp only [cost]; linarith
  · have hopt : f1 + (h n).sum ≤ opt f1 R f2 x n := by
      apply le_csInf
      · exact ⟨_, _, i5, rfl⟩
      · rintro C ⟨a, ha, rfl⟩
        obtain ⟨l1, _, l3⟩ := low a n ha
        linarith [l3 h0]
    linarith

end Channel

#print axioms Channel.no_better_ratio
#print axioms Channel.conjecture_one
#print axioms Channel.ratio_two
