import Mathlib
open Finset Filter Topology
namespace MSR

/-! ## The market scoring rule game without discounting (Ostrovsky 2012, Sections 2.2 and A.2.1, β = 1),
with finitely many predictions -/

/-- `n` traders, states `Ω` with prior `P`, trader `i` observes `sig i ω`, security `X`, first price `y0`,
finite set `Y` of allowed predictions, scoring rule `s y x`. -/
structure Game (n : ℕ) (Ω S : Type) where
  P : Ω → ℝ
  sig : Fin n → Ω → S
  X : Ω → ℝ
  y0 : ℝ
  Y : Finset ℝ
  s : ℝ → ℝ → ℝ

/-- A history is the list of predictions made so far, the newest first. -/
abbrev Hist := List ℝ
/-- the standing price -/
def price (y0 : ℝ) (h : Hist) : ℝ := h.headD y0
/-- traders move in turn -/
def mover (n : ℕ) [NeZero n] (t : ℕ) : Fin n := Fin.ofNat n t

section play
variable {n : ℕ} [NeZero n]
/-- Expectation of `f` (history) after `t` moves, when trader `j` predicts `y` after `h` with probability `p j h y`. -/
def Ex (Y : Finset ℝ) (p : Fin n → Hist → ℝ → ℝ) : ℕ → (Hist → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => Ex Y p t fun h => ∑ y ∈ Y, p (mover n t) h y * f (y :: h)
/-- what trader `i` has been paid along a history when the security is worth `x` -/
def gain (n : ℕ) [NeZero n] (y0 : ℝ) (s : ℝ → ℝ → ℝ) (i : Fin n) (x : ℝ) : Hist → ℝ
  | [] => 0
  | y :: h => gain n y0 s i x h + if mover n h.length = i then s y x - s (price y0 h) x else 0
end play

section game
variable {n : ℕ} [NeZero n] {Ω S : Type} [Fintype Ω] (G : Game n Ω S)

/-- a behaviour strategy: after every signal and history a probability on `Y` -/
def Game.IsStrategy (τ : S → Hist → ℝ → ℝ) : Prop :=
  ∀ a h, (∀ y ∈ G.Y, 0 ≤ τ a h y) ∧ ∑ y ∈ G.Y, τ a h y = 1
/-- expected payment of trader `i` over the first `t` moves -/
def Game.U (σ : Fin n → S → Hist → ℝ → ℝ) (i : Fin n) (t : ℕ) : ℝ :=
  ∑ ω, G.P ω * Ex G.Y (fun j => σ j (G.sig j ω)) t (gain n G.y0 G.s i (G.X ω))
/-- Nash equilibrium for β = 1, (6) and (7) of the paper: the limit of the expected partial sums exists for every
trader, and no strategy for which the limit exists gives more. -/
def Game.IsNash (σ : Fin n → S → Hist → ℝ → ℝ) : Prop :=
  (∀ i, G.IsStrategy (σ i)) ∧ ∀ i, ∃ L, Tendsto (G.U σ i) atTop (𝓝 L) ∧
    ∀ τ, G.IsStrategy τ → ∀ L', Tendsto (G.U (Function.update σ i τ) i) atTop (𝓝 L') → L' ≤ L
end game

/-! ## Expectations -/
section exp
variable {n : ℕ} [NeZero n] {Y : Finset ℝ} {p p' : Fin n → Hist → ℝ → ℝ}

def Valid (Y : Finset ℝ) (t : ℕ) (h : Hist) : Prop := h.length = t ∧ ∀ y ∈ h, y ∈ Y
lemma Valid.cons {t : ℕ} {h : Hist} (H : Valid Y t h) {y : ℝ} (hy : y ∈ Y) : Valid Y (t+1) (y :: h) :=
  ⟨by simp [H.1], by simpa using ⟨hy, H.2⟩⟩

lemma Ex_congr {t : ℕ} {f g : Hist → ℝ} (hp : ∀ s < t, ∀ h, Valid Y s h → ∀ y ∈ Y, p (mover n s) h y = p' (mover n s) h y)
    (h : ∀ h, Valid Y t h → f h = g h) : Ex Y p t f = Ex Y p' t g := by
  induction t generalizing f g with
  | zero => exact h [] ⟨rfl, by simp⟩
  | succ t ih =>
    refine ih (fun s hs => hp s (by omega)) fun k hk => sum_congr rfl fun y hy => ?_
    rw [hp t (by omega) k hk y hy, h _ (hk.cons hy)]
lemma Ex_congr' {t : ℕ} {f g : Hist → ℝ} (h : ∀ h, Valid Y t h → f h = g h) : Ex Y p t f = Ex Y p t g :=
  Ex_congr (fun _ _ _ _ _ _ => rfl) h
lemma Ex_add (t : ℕ) (f g : Hist → ℝ) : Ex Y p t (fun h => f h + g h) = Ex Y p t f + Ex Y p t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [Ex]; rw [← ih]; congr 1; ext h; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
lemma Ex_mul (t : ℕ) (c : ℝ) (f : Hist → ℝ) : Ex Y p t (fun h => c * f h) = c * Ex Y p t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => simp only [Ex]; rw [← ih]; congr 1; ext h; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- the moves are probabilities -/
def Prob (Y : Finset ℝ) (p : Fin n → Hist → ℝ → ℝ) : Prop :=
  ∀ j h, (∀ y ∈ Y, 0 ≤ p j h y) ∧ ∑ y ∈ Y, p j h y = 1
lemma Ex_mono (hp : Prob Y p) {t : ℕ} {f g : Hist → ℝ} (h : ∀ h, Valid Y t h → f h ≤ g h) : Ex Y p t f ≤ Ex Y p t g := by
  induction t generalizing f g with
  | zero => exact h [] ⟨rfl, by simp⟩
  | succ t ih =>
    exact ih fun k hk => sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h _ (hk.cons hy)) ((hp _ _).1 y hy)
lemma Ex_tail (hp : Prob Y p) (t : ℕ) (f : Hist → ℝ) : Ex Y p (t+1) (fun h => f h.tail) = Ex Y p t f := by
  simp only [Ex, List.tail_cons]; congr 1; ext h; rw [← sum_mul, (hp _ _).2, one_mul]
lemma Ex_const (hp : Prob Y p) (t : ℕ) (c : ℝ) : Ex Y p t (fun _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih => exact (Ex_tail hp t fun _ => c).trans ih
end exp

/-! ## One deviation: play `base`, at move `T` predict `g`, then hold the price -/
section dev
variable {n : ℕ} [NeZero n] {Ω S : Type} [Fintype Ω] (G : Game n Ω S)

noncomputable def Game.hold (h : Hist) : ℝ := by
  classical exact if price G.y0 h ∈ G.Y then price G.y0 h else G.y0
noncomputable def pt (g y : ℝ) : ℝ := by classical exact if y = g then 1 else 0
noncomputable def Game.dev (base : S → Hist → ℝ → ℝ) (T : ℕ) (g : S → Hist → ℝ) : S → Hist → ℝ → ℝ :=
  fun a h y => if h.length < T then base a h y else if h.length = T then pt (g a h) y else pt (G.hold h) y

variable {G}
lemma sum_pt {Y : Finset ℝ} {g : ℝ} (hg : g ∈ Y) (f : ℝ → ℝ) : ∑ y ∈ Y, pt g y * f y = f g := by
  classical
  unfold pt; simp [ite_mul, hg]
lemma pt_strat {Y : Finset ℝ} {g : ℝ} (hg : g ∈ Y) : (∀ y ∈ Y, 0 ≤ pt g y) ∧ ∑ y ∈ Y, pt g y = 1 := by
  refine ⟨fun y _ => by unfold pt; split_ifs <;> norm_num, ?_⟩
  simpa using sum_pt hg fun _ => 1
lemma hold_mem (h0 : G.y0 ∈ G.Y) (h : Hist) : G.hold h ∈ G.Y := by
  unfold Game.hold; split_ifs with H <;> assumption
lemma price_mem {Y : Finset ℝ} {y0 : ℝ} (h0 : y0 ∈ Y) {t : ℕ} {h : Hist} (H : Valid Y t h) : price y0 h ∈ Y := by
  cases h with
  | nil => exact h0
  | cons y h => exact H.2 y (by simp)
lemma hold_eq (h0 : G.y0 ∈ G.Y) {t : ℕ} {h : Hist} (H : Valid G.Y t h) : G.hold h = price G.y0 h := by
  unfold Game.hold; rw [if_pos (price_mem h0 H)]
lemma dev_strat (h0 : G.y0 ∈ G.Y) {base : S → Hist → ℝ → ℝ} (hb : G.IsStrategy base) (T : ℕ) {g : S → Hist → ℝ}
    (hg : ∀ a h, G.hold h = g a h ∨ g a h ∈ G.Y) : G.IsStrategy (G.dev base T g) := by
  intro a h; unfold Game.dev
  split_ifs
  · exact hb a h
  · exact pt_strat ((hg a h).elim (fun e => e ▸ hold_mem h0 h) id)
  · exact pt_strat (hold_mem h0 h)

/-- whoever holds from move `T` on is paid nothing after it -/
lemma gain_hold (h0 : G.y0 ∈ G.Y) {p : Fin n → Hist → ℝ → ℝ} (hp : Prob G.Y p) {i : Fin n} {T : ℕ}
    (hh : ∀ h, T ≤ h.length → p i h = pt (G.hold h)) (x : ℝ) {t : ℕ} (ht : T ≤ t) :
    Ex G.Y p t (gain n G.y0 G.s i x) = Ex G.Y p T (gain n G.y0 G.s i x) := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [← ih]; simp only [Ex]
    refine Ex_congr' fun h hv => ?_
    simp only [gain, hv.1]
    by_cases hm : mover n t = i
    · simp only [hm, if_true]
      rw [hh h (by rw [hv.1]; exact ht), sum_pt (hold_mem h0 h), hold_eq h0 hv]; ring
    · simp only [hm, if_false, add_zero]; rw [← sum_mul, (hp _ _).2, one_mul]

lemma dev_value (h0 : G.y0 ∈ G.Y) {σ : Fin n → S → Hist → ℝ → ℝ} (hσ : ∀ i, G.IsStrategy (σ i)) {i : Fin n}
    {base : S → Hist → ℝ → ℝ} (hb : G.IsStrategy base) {T : ℕ} (hT : mover n T = i) {g : S → Hist → ℝ}
    (hg : ∀ a h, G.hold h = g a h ∨ g a h ∈ G.Y) {t : ℕ} (ht : T + 1 ≤ t) :
    G.U (Function.update σ i (G.dev base T g)) i t =
    ∑ ω, G.P ω * Ex G.Y (fun j => Function.update σ i base j (G.sig j ω)) T (fun h =>
      gain n G.y0 G.s i (G.X ω) h + (G.s (g (G.sig i ω) h) (G.X ω) - G.s (price G.y0 h) (G.X ω))) := by
  have hd := dev_strat h0 hb T hg
  have hall : ∀ j, G.IsStrategy (Function.update σ i (G.dev base T g) j) := fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hd
    · simpa [hj] using hσ j
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  rw [gain_hold (T := T+1) h0 (fun j h => hall j _ h) (fun h hh => ?_) _ ht]
  · simp only [Ex]
    refine Ex_congr (fun s hs h hv y _ => ?_) fun h hv => ?_
    · by_cases hj : mover n s = i
      · simp [hj, Game.dev, hv.1, hs]
      · simp [hj]
    · have hgm : g (G.sig i ω) h ∈ G.Y := (hg _ h).elim (fun e => e ▸ hold_mem h0 h) id
      have e : ∀ y, Function.update σ i (G.dev base T g) (mover n T) (G.sig (mover n T) ω) h y = pt (g (G.sig i ω) h) y := fun y => by
        rw [hT]; simp [Game.dev, hv.1]
      simp_rw [e]; rw [sum_pt hgm]; simp [gain, hv.1, hT]
  · ext y; simp [Game.dev, show ¬ h.length < T by omega, show ¬ h.length = T by omega]
end dev

/-! ## The market: three traders, X = a₁a₂a₃, quadratic rule, first price 1/4 -/
abbrev St := Fin 3 → Bool
/-- signals fair and independent; the value is 1 if all three signals are 1, else 0 -/
noncomputable def G3 (Y : Finset ℝ) : Game 3 St Bool where
  P := fun _ => 1/8
  sig := fun i ω => ω i
  X := fun ω => if ∀ i, ω i = true then 1 else 0
  y0 := 1/4
  Y := Y
  s := fun y x => -(x-y)^2

/-- the state in which the value is 1 -/
def top : St := fun _ => true
noncomputable abbrev g3 (i : Fin 3) (x : ℝ) : Hist → ℝ := gain 3 (1/4) (fun y x => -(x-y)^2) i x
noncomputable abbrev pr (h : Hist) : ℝ := price (1/4) h

/-- the payments together telescope -/
lemma gain_sum (x : ℝ) (h : Hist) : ∑ i, g3 i x h = (x-1/4)^2 - (x - pr h)^2 := by
  induction h with
  | nil => simp [gain, price]
  | cons y h ih =>
    simp only [gain, sum_add_distrib] at ih ⊢
    rw [ih]; simp only [sum_ite_eq, mem_univ, if_true]; simp only [price, List.headD_cons]; ring

section proof
variable {Y : Finset ℝ} {σ : Fin 3 → Bool → Hist → ℝ → ℝ}
/-- expectation in state ω -/
noncomputable def E (Y : Finset ℝ) (σ : Fin 3 → Bool → Hist → ℝ → ℝ) (ω : St) (t : ℕ) (f : Hist → ℝ) : ℝ :=
  Ex Y (fun j => σ j (ω j)) t f
noncomputable def Xv (ω : St) : ℝ := if ∀ i, ω i = true then 1 else 0
lemma X_top : Xv top = 1 := by simp [Xv, top]
lemma X_of_ne {ω : St} (h : ω ≠ top) : Xv ω = 0 := by
  unfold Xv; rw [if_neg]; intro H; exact h (funext H)
lemma X_of_false {ω : St} {i : Fin 3} (h : ω i = false) : Xv ω = 0 :=
  X_of_ne fun e => by rw [e] at h; simp [top] at h

/-- late in the game: every trader has nearly the limit, for good -/
def Late (Y : Finset ℝ) (σ : Fin 3 → Bool → Hist → ℝ → ℝ) (L : Fin 3 → ℝ) (e : ℝ) (t : ℕ) : Prop :=
  ∀ i, |(G3 Y).U σ i t - L i| ≤ e
/-- `L` are the limits and no deviation gives more -/
def Opt (Y : Finset ℝ) (σ : Fin 3 → Bool → Hist → ℝ → ℝ) (L : Fin 3 → ℝ) : Prop :=
  ∀ i τ, (G3 Y).IsStrategy τ → ∀ L', Tendsto ((G3 Y).U (Function.update σ i τ) i) atTop (𝓝 L') → L' ≤ L i

variable (h4 : (1/4:ℝ) ∈ Y) (hσ : ∀ i, (G3 Y).IsStrategy (σ i)) {L : Fin 3 → ℝ} (hO : Opt Y σ L)
include h4 hσ hO

/-- value of a deviation -/
lemma opt_dev {i : Fin 3} {base : Bool → Hist → ℝ → ℝ} (hb : (G3 Y).IsStrategy base) {T : ℕ} (hT : mover 3 T = i)
    {g : Bool → Hist → ℝ} (hg : ∀ a h, (G3 Y).hold h = g a h ∨ g a h ∈ Y) :
    ∑ ω, E Y (Function.update σ i base) ω T (fun h => g3 i (Xv ω) h + ((Xv ω - pr h)^2 - (Xv ω - g (ω i) h)^2)) ≤ 8 * L i := by
  have h := hO i _ (dev_strat (G := G3 Y) h4 hb T hg) _ (tendsto_atTop_of_eventually_const (i₀ := T+1)
    fun t ht => dev_value (G := G3 Y) h4 hσ hb hT hg ht)
  have e : ∀ ω : St, E Y (Function.update σ i base) ω T (fun h => g3 i (Xv ω) h + ((Xv ω - pr h)^2 - (Xv ω - g (ω i) h)^2))
    = 8 * ((G3 Y).P ω * Ex (G3 Y).Y (fun j => Function.update σ i base j ((G3 Y).sig j ω)) T (fun h =>
      gain 3 (G3 Y).y0 (G3 Y).s i ((G3 Y).X ω) h + ((G3 Y).s (g ((G3 Y).sig i ω) h) ((G3 Y).X ω) - (G3 Y).s (price (G3 Y).y0 h) ((G3 Y).X ω)))) := fun ω => by
    show Ex _ _ _ _ = 8 * (1/8 * _)
    rw [← mul_assoc]; norm_num
    refine congrArg (Ex _ _ T) (funext fun h => ?_)
    show _ = gain 3 (1/4) (fun y x => -(x-y)^2) i (Xv ω) h + (-(Xv ω - g (ω i) h)^2 - -(Xv ω - price (1/4) h)^2)
    ring
  rw [sum_congr rfl fun ω _ => e ω, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

omit h4 hO in
lemma pP (ω : St) : Prob Y (fun j => σ j (ω j)) := fun j h => hσ j (ω j) h
omit h4 hσ hO in
lemma U_eq (i : Fin 3) (t : ℕ) : 8 * (G3 Y).U σ i t = ∑ ω, E Y σ ω t (g3 i (Xv ω)) := by
  unfold Game.U; rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_
  show 8 * (1/8 * _) = _
  rw [← mul_assoc]; norm_num; rfl

/-- a late extra prediction gains at most 8e (Step 1) -/
lemma late_gain {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {g : Bool → Hist → ℝ} (hg : ∀ a h, (G3 Y).hold h = g a h ∨ g a h ∈ Y) :
    ∑ ω, E Y σ ω T (fun h => (Xv ω - pr h)^2 - (Xv ω - g (ω (mover 3 T)) h)^2) ≤ 8*e := by
  have h := opt_dev h4 hσ hO (T := T) (i := mover 3 T) (hσ (mover 3 T)) rfl hg
  rw [Function.update_eq_self] at h
  have e1 : ∀ ω, E Y σ ω T (fun h => g3 (mover 3 T) (Xv ω) h + ((Xv ω - pr h)^2 - (Xv ω - g (ω (mover 3 T)) h)^2)) =
    E Y σ ω T (g3 (mover 3 T) (Xv ω)) + E Y σ ω T (fun h => (Xv ω - pr h)^2 - (Xv ω - g (ω (mover 3 T)) h)^2) := fun ω => Ex_add _ _ _
  simp_rw [e1, sum_add_distrib] at h
  rw [← U_eq] at h
  have := (abs_le.mp (hl (mover 3 T))).1; linarith

/-- (a): whoever knows that the value is 0 sees late prices near 0 -/
lemma late_zero (h0 : (0:ℝ) ∈ Y) {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {ω : St} (hω : ω (mover 3 T) = false) :
    E Y σ ω T (fun h => pr h ^2) ≤ 8*e := by
  have h := late_gain h4 hσ hO hl (g := fun a h => if a then (G3 Y).hold h else 0)
    (fun a h => by cases a <;> simp [h0])
  refine le_trans ?_ h
  have nn : ∀ ω' : St, 0 ≤ E Y σ ω' T (fun h => (Xv ω' - pr h)^2 - (Xv ω' - (if ω' (mover 3 T) then (G3 Y).hold h else 0))^2) := fun ω' => by
    refine (Ex_const (pP hσ ω') T 0).symm.le.trans (Ex_mono (pP hσ ω') fun h hv => ?_)
    cases hb : ω' (mover 3 T)
    · rw [X_of_false hb]; simp only [Bool.false_eq_true, if_false]; nlinarith [sq_nonneg (pr h)]
    · have : (G3 Y).hold h = pr h := hold_eq (G := G3 Y) h4 hv
      simp [this]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun ω' _ => nn ω') (mem_univ ω))
  refine congrArg (Ex _ _ T) (funext fun h => ?_); rw [hω, X_of_false hω]; simp

/-- (b) for a prediction `γ` made only on `A`: gain in state 111 against loss elsewhere -/
lemma late_one {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) (A : Hist → Prop) [DecidablePred A] {γ : ℝ} (hγ : γ ∈ Y) {c : ℝ}
    (hc : ∀ ω, ω ≠ top → ω (mover 3 T) = true → -c ≤ E Y σ ω T (fun h => if A h then pr h^2 - γ^2 else 0)) (hc0 : 0 ≤ c) :
    E Y σ top T (fun h => if A h then (1 - pr h)^2 - (1-γ)^2 else 0) ≤ 7*c + 8*e := by
  have h := late_gain h4 hσ hO hl (g := fun a h => if a = true ∧ A h then γ else (G3 Y).hold h)
    (fun a h => by by_cases H : a = true ∧ A h <;> simp [H, hγ])
  rw [← add_sum_erase univ _ (mem_univ top)] at h
  have e1 : E Y σ top T (fun h => (Xv top - pr h)^2 - (Xv top - (if top (mover 3 T) = true ∧ A h then γ else (G3 Y).hold h))^2)
      = E Y σ top T (fun h => if A h then (1 - pr h)^2 - (1-γ)^2 else 0) := by
    refine Ex_congr' fun h hv => ?_
    have : (G3 Y).hold h = pr h := hold_eq (G := G3 Y) h4 hv
    rw [X_top, this]; by_cases H : A h <;> simp [H, top]
  have e2 : -(7*c) ≤ ∑ ω ∈ univ.erase top, E Y σ ω T (fun h => (Xv ω - pr h)^2 - (Xv ω - (if ω (mover 3 T) = true ∧ A h then γ else (G3 Y).hold h))^2) := by
    have : ∑ ω ∈ univ.erase top, (-c) = -(7*c) := by
      rw [sum_const, card_erase_of_mem (mem_univ _)]; simp
    rw [← this]
    refine sum_le_sum fun ω hω => ?_
    have hne := ne_of_mem_erase hω
    cases hb : ω (mover 3 T)
    · have : E Y σ ω T (fun h => (Xv ω - pr h)^2 - (Xv ω - (if false = true ∧ A h then γ else (G3 Y).hold h))^2) = 0 := by
        rw [← Ex_const (pP hσ ω) T 0]
        refine Ex_congr' fun h hv => ?_
        have : (G3 Y).hold h = pr h := hold_eq (G := G3 Y) h4 hv
        simp [this]
      rw [this]; linarith
    · refine (hc ω hne hb).trans (le_of_eq (Ex_congr' fun h hv => ?_))
      have : (G3 Y).hold h = pr h := hold_eq (G := G3 Y) h4 hv
      rw [X_of_ne hne, this]; by_cases H : A h <;> simp [H]
  rw [e1] at h; linarith


/-! ### Step 2: late prices in state 111 -/
omit h4 hσ hO in
lemma E_mul (ω : St) (t : ℕ) (c : ℝ) (f : Hist → ℝ) : E Y σ ω t (fun h => c * f h) = c * E Y σ ω t f := Ex_mul _ _ _
omit h4 hσ hO in
lemma E_add (ω : St) (t : ℕ) (f g : Hist → ℝ) : E Y σ ω t (fun h => f h + g h) = E Y σ ω t f + E Y σ ω t g := Ex_add _ _ _
omit h4 hO in
lemma E_mono (ω : St) {t : ℕ} {f g : Hist → ℝ} (h : ∀ h, f h ≤ g h) : E Y σ ω t f ≤ E Y σ ω t g :=
  Ex_mono (pP hσ ω) fun k _ => h k
omit h4 hO in
lemma E_const (ω : St) (t : ℕ) (c : ℝ) : E Y σ ω t (fun _ => c) = c := Ex_const (pP hσ ω) t c
omit h4 hO in
lemma E_tail (ω : St) (t : ℕ) (f : Hist → ℝ) : E Y σ ω (t+1) (fun h => f h.tail) = E Y σ ω t f := Ex_tail (pP hσ ω) t f

/-- the standing price is below 1/400 -/
noncomputable def low (h : Hist) : ℝ := by classical exact if pr h < 1/400 then 1 else 0
noncomputable def high (h : Hist) : ℝ := by classical exact if pr h < 1/400 then 0 else 1

lemma low_top (hd : (1/200:ℝ) ∈ Y) {e : ℝ} (he : 8*e ≤ 1/1000000) {T : ℕ} (hl : Late Y σ L e T) :
    E Y σ top T low ≤ 9/250 := by
  classical
  have h := late_one h4 hσ hO hl (fun h => pr h < 1/400) hd (c := 1/40000) (fun ω _ _ => by
    rw [← E_const hσ ω T (-(1/40000))]
    refine E_mono hσ ω fun h => ?_
    split_ifs
    · nlinarith [sq_nonneg (pr h)]
    · norm_num) (by norm_num)
  have h2 : E Y σ top T (fun h => 797/160000 * low h) ≤ E Y σ top T (fun h => if pr h < 1/400 then (1 - pr h)^2 - (1-1/200)^2 else 0) := by
    refine E_mono hσ top fun h => ?_
    unfold low; split_ifs with H
    · nlinarith
    · norm_num
  rw [E_mul] at h2; linarith

lemma high_zero (h0 : (0:ℝ) ∈ Y) {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {ω : St} (hω : ω (mover 3 T) = false) :
    E Y σ ω T high ≤ 1280000*e := by
  have h := late_zero h4 hσ hO h0 hl hω
  have h2 : E Y σ ω T (fun h => 1/160000 * high h) ≤ E Y σ ω T (fun h => pr h ^2) := by
    refine E_mono hσ ω fun h => ?_
    unfold high; split_ifs with H
    · nlinarith [sq_nonneg (pr h)]
    · have := not_lt.mp H; nlinarith
  rw [E_mul] at h2; linarith

omit h4 hσ hO in
lemma movers (T : ℕ) (j : Fin 3) : mover 3 T = j ∨ mover 3 (T+1) = j ∨ mover 3 (T+2) = j := by
  simp only [mover, Fin.ext_iff, Fin.val_ofNat]; omega

lemma near_one (h0 : (0:ℝ) ∈ Y) (hd : (1/200:ℝ) ∈ Y) (h1 : (1:ℝ) ∈ Y) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1/10000000000) {T : ℕ}
    (l0 : Late Y σ L e T) (l1 : Late Y σ L e (T+1)) (l2 : Late Y σ L e (T+2)) :
    79/100 ≤ E Y σ top (T+2) (fun h => pr h ^2) := by
  classical
  let A : Hist → Prop := fun h => ¬ pr h < 1/400 ∧ ¬ pr h.tail < 1/400 ∧ ¬ pr h.tail.tail < 1/400
  have h := late_one h4 hσ hO l2 A h1 (c := 1280000*e) (fun ω hne _ => by
    obtain ⟨j, hj⟩ : ∃ j, ω j = false := by
      by_contra H; push Not at H; exact hne (funext fun j => by simpa [top] using H j)
    have key : ∀ F : Hist → ℝ, (∀ h, A h → F h = 1) → (∀ h, 0 ≤ F h) → E Y σ ω (T+2) F ≤ 1280000*e →
        -(1280000*e) ≤ E Y σ ω (T+2) (fun h => if A h then pr h^2 - 1^2 else 0) := fun F f1 f0 hF => by
      have : E Y σ ω (T+2) (fun h => (-1) * F h) ≤ E Y σ ω (T+2) (fun h => if A h then pr h^2 - 1^2 else 0) := by
        refine E_mono hσ ω fun h => ?_
        split_ifs with H
        · rw [f1 h H]; nlinarith [sq_nonneg (pr h)]
        · linarith [f0 h]
      rw [E_mul] at this; linarith
    have hn : ∀ h, 0 ≤ high h := fun h => by unfold high; split_ifs <;> norm_num
    rcases movers T j with m | m | m
    · refine key (fun h => high h.tail.tail) (fun h H => by unfold high; rw [if_neg H.2.2]) (fun h => hn _) ?_
      rw [E_tail hσ ω (T+1) (fun h => high h.tail), E_tail hσ ω T high]
      exact high_zero h4 hσ hO h0 l0 (by rw [m]; exact hj)
    · refine key (fun h => high h.tail) (fun h H => by unfold high; rw [if_neg H.2.1]) (fun h => hn _) ?_
      rw [E_tail hσ ω (T+1) high]
      exact high_zero h4 hσ hO h0 l1 (by rw [m]; exact hj)
    · exact key high (fun h H => by unfold high; rw [if_neg H.1]) hn (high_zero h4 hσ hO h0 l2 (by rw [m]; exact hj)))
    (by positivity)
  have he8 : 8*e ≤ 1/1000000 := by linarith
  have b0 := low_top h4 hσ hO hd he8 l0
  have b1 := low_top h4 hσ hO hd he8 l1
  have b2 := low_top h4 hσ hO hd he8 l2
  rw [← E_tail hσ top T low, ← E_tail hσ top (T+1) (fun h => low h.tail)] at b0
  rw [← E_tail hσ top (T+1) low] at b1
  have m : E Y σ top (T+2) (fun h => 9/10 + ((-10) * (if A h then (1 - pr h)^2 - (1-1)^2 else 0) +
      (-(9/10)) * (low h + (low h.tail + low h.tail.tail)))) ≤ E Y σ top (T+2) (fun h => pr h ^2) := by
    refine E_mono hσ top fun h => ?_
    have ln : ∀ h, 0 ≤ low h := fun h => by unfold low; split_ifs <;> norm_num
    have n0 := ln h; have n1 := ln h.tail; have n2 := ln h.tail.tail
    split_ifs with H
    · nlinarith [sq_nonneg (11*(1 - pr h) - 1), sq_nonneg (pr h)]
    · have : 1 ≤ low h + (low h.tail + low h.tail.tail) := by
        by_cases H0 : pr h < 1/400
        · have : low h = 1 := by unfold low; rw [if_pos H0]
          linarith
        by_cases H1 : pr h.tail < 1/400
        · have : low h.tail = 1 := by unfold low; rw [if_pos H1]
          linarith
        by_cases H2 : pr h.tail.tail < 1/400
        · have : low h.tail.tail = 1 := by unfold low; rw [if_pos H2]
          linarith
        exact absurd ⟨H0, H1, H2⟩ H
      nlinarith [sq_nonneg (pr h)]
  rw [E_add, E_add, E_const hσ, E_mul, E_mul, E_add, E_add] at m
  linarith

/-! ### Step 3: imitation -/
omit h4 hσ hO in
lemma split (i : Fin 3) (F : St → ℝ) : ∑ ω, F ω = ∑ ω with ω i = true, F ω + ∑ ω with ω i = true, F (Function.update ω i false) := by
  rw [← sum_filter_add_sum_filter_not univ (fun ω : St => ω i = true)]
  congr 1
  refine sum_nbij' (fun ω => Function.update ω i true) (fun ω => Function.update ω i false) ?_ ?_ ?_ ?_ ?_ <;>
    intro ω hω <;> simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true] at hω ⊢ <;> simp [← hω]

/-- a trader with signal 1 is paid, late in the game, at least nearly nothing -/
lemma w_low {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {i : Fin 3} (hT : mover 3 T = i) :
    -(8*e) ≤ ∑ ω with ω i = true, E Y σ ω T (g3 i (Xv ω)) := by
  classical
  let base : Bool → Hist → ℝ → ℝ := fun a h y => if a = true then pt ((G3 Y).hold h) y else σ i a h y
  have hb : (G3 Y).IsStrategy base := fun a h => by
    cases a
    · simpa [base] using hσ i false h
    · simpa [base] using pt_strat (hold_mem (G := G3 Y) h4 h)
  have h := opt_dev h4 hσ hO hb hT (g := fun _ h => (G3 Y).hold h) (fun _ _ => Or.inl rfl)
  have hall : ∀ j, (G3 Y).IsStrategy (Function.update σ i base j) := fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hb
    · simpa [hj] using hσ j
  have e1 : ∀ ω : St, E Y (Function.update σ i base) ω T (fun h => g3 i (Xv ω) h + ((Xv ω - pr h)^2 - (Xv ω - (G3 Y).hold h)^2))
      = if ω i = true then 0 else E Y σ ω T (g3 i (Xv ω)) := fun ω => by
    have a1 : E Y (Function.update σ i base) ω T (fun h => g3 i (Xv ω) h + ((Xv ω - pr h)^2 - (Xv ω - (G3 Y).hold h)^2))
        = E Y (Function.update σ i base) ω T (g3 i (Xv ω)) := Ex_congr' fun h hv => by
      have : (G3 Y).hold h = pr h := hold_eq (G := G3 Y) h4 hv
      rw [this]; ring
    rw [a1]
    split_ifs with hω
    · refine (gain_hold (G := G3 Y) (i := i) (T := 0) h4 (fun j h => hall j (ω j) h) (fun h _ => ?_) (Xv ω) (Nat.zero_le T)).trans rfl
      ext y; simp [hω, base]
    · unfold E; congr 1; ext j h y
      by_cases hj : j = i
      · subst hj; simp [hω, base]
      · simp [hj]
  simp_rw [e1] at h
  have h2 := U_eq (Y := Y) (σ := σ) i T
  have h3 := (abs_le.mp (hl i)).1
  rw [sum_ite, sum_const_zero, zero_add] at h
  rw [← sum_filter_add_sum_filter_not univ (fun ω : St => ω i = true)] at h2
  linarith

/-- imitation of signal 1 by a trader with signal 0, who corrects the price at move T -/
lemma imitate (h0 : (0:ℝ) ∈ Y) {e : ℝ} {T : ℕ} (hl : Late Y σ L e T) {i : Fin 3} (hT : mover 3 T = i) :
    E Y σ top T (fun h => pr h^2) + (E Y σ top T (g3 i 0) - E Y σ top T (g3 i 1)) - 16*e ≤ 8 * L i := by
  classical
  have h := opt_dev h4 hσ hO (base := fun _ => σ i true) (fun _ h => hσ i true h) hT
    (g := fun a h => if a = true then (G3 Y).hold h else 0) (fun a h => by cases a <;> simp [h0])
  rw [split i] at h
  have w := w_low h4 hσ hO hl hT
  have q : ∀ ω : St, ω i = true → (fun j => Function.update σ i (fun _ => σ i true) j (ω j)) = fun j => σ j (ω j) := fun ω hω => by
    ext j h y; by_cases hj : j = i
    · subst hj; simp [hω]
    · simp [hj]
  have q' : ∀ ω : St, ω i = true → (fun j => Function.update σ i (fun _ => σ i true) j (Function.update ω i false j)) = fun j => σ j (ω j) := fun ω hω => by
    ext j h y; by_cases hj : j = i
    · subst hj; simp [hω]
    · simp [hj]
  have t1 : ∀ ω ∈ univ.filter (fun ω : St => ω i = true), E Y (Function.update σ i fun _ => σ i true) ω T (fun h => g3 i (Xv ω) h +
      ((Xv ω - pr h)^2 - (Xv ω - (if ω i = true then (G3 Y).hold h else 0))^2)) = E Y σ ω T (g3 i (Xv ω)) := fun ω hω => by
    have hω := (mem_filter.mp hω).2
    unfold E; rw [q ω hω]
    refine Ex_congr' fun h hv => ?_
    have : (G3 Y).hold h = pr h := hold_eq (G := G3 Y) h4 hv
    rw [if_pos hω, this]; ring
  have t2 : ∀ ω ∈ univ.filter (fun ω : St => ω i = true), E Y (Function.update σ i fun _ => σ i true) (Function.update ω i false) T
      (fun h => g3 i (Xv (Function.update ω i false)) h + ((Xv (Function.update ω i false) - pr h)^2 -
      (Xv (Function.update ω i false) - (if Function.update ω i false i = true then (G3 Y).hold h else 0))^2))
      = E Y σ ω T (g3 i 0) + E Y σ ω T (fun h => pr h^2) := fun ω hω => by
    have hω := (mem_filter.mp hω).2
    rw [← E_add]; unfold E; rw [q' ω hω, X_of_false (i := i) (by simp)]
    refine congrArg (Ex _ _ T) (funext fun h => ?_); simp
  rw [sum_congr rfl t1, sum_congr rfl t2] at h
  have t3 : ∑ ω with ω i = true, E Y σ ω T (g3 i (Xv ω)) + (E Y σ top T (fun h => pr h^2) + (E Y σ top T (g3 i 0) - E Y σ top T (g3 i 1)))
      ≤ ∑ ω with ω i = true, (E Y σ ω T (g3 i 0) + E Y σ ω T (fun h => pr h^2)) := by
    have mt : top ∈ univ.filter (fun ω : St => ω i = true) := by simp [top]
    rw [← add_sum_erase _ _ mt, ← add_sum_erase _ (fun ω => E Y σ ω T (g3 i 0) + E Y σ ω T (fun h => pr h^2)) mt, X_top]
    have : ∑ ω ∈ (univ.filter (fun ω : St => ω i = true)).erase top, E Y σ ω T (g3 i (Xv ω)) ≤
        ∑ ω ∈ (univ.filter (fun ω : St => ω i = true)).erase top, (E Y σ ω T (g3 i 0) + E Y σ ω T (fun h => pr h^2)) := by
      refine sum_le_sum fun ω hω => ?_
      rw [X_of_ne (ne_of_mem_erase hω)]
      have := E_mono hσ ω (t := T) (f := fun _ => 0) (g := fun h => pr h^2) (fun h => sq_nonneg _)
      rw [E_const hσ] at this; linarith
    linarith
  linarith

/-! ### Step 4: the sum -/
omit h4 hO in
lemma no_move {t : ℕ} {i : Fin 3} (h : mover 3 t ≠ i) (ω : St) (x : ℝ) : E Y σ ω (t+1) (g3 i x) = E Y σ ω t (g3 i x) := by
  rw [← E_tail hσ ω t]
  refine Ex_congr' fun k hk => ?_
  cases k with
  | nil => exact absurd hk.1 (by simp)
  | cons y k =>
    have : k.length = t := by simpa using hk.1
    simp only [gain, this, if_neg h, add_zero, List.tail_cons]

omit h4 hO in
lemma pay_total (t : ℕ) : ∑ i, 8 * (G3 Y).U σ i t ≤ 1 := by
  simp_rw [U_eq]; rw [sum_comm]
  have e1 : ∀ ω : St, ∑ i, E Y σ ω t (g3 i (Xv ω)) ≤ (Xv ω - 1/4)^2 := fun ω => by
    rw [Fin.sum_univ_three, ← E_add, ← E_add, ← E_const hσ ω t ((Xv ω - 1/4)^2)]
    refine E_mono hσ ω fun h => ?_
    have := gain_sum (Xv ω) h
    rw [Fin.sum_univ_three] at this; rw [this]; linarith [sq_nonneg (Xv ω - pr h)]
  refine (sum_le_sum fun ω _ => e1 ω).trans ?_
  rw [← add_sum_erase univ _ (mem_univ top), X_top,
    sum_congr rfl fun ω hω => by rw [X_of_ne (ne_of_mem_erase hω)], sum_const, card_erase_of_mem (mem_univ _)]
  simp; norm_num

lemma contradiction (h0 : (0:ℝ) ∈ Y) (hd : (1/200:ℝ) ∈ Y) (h1 : (1:ℝ) ∈ Y)
    (hL : ∀ i, Tendsto ((G3 Y).U σ i) atTop (𝓝 (L i))) : False := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ t ≥ N, Late Y σ L (1/10000000000) t := by
    have : ∀ i, ∀ᶠ t in atTop, |(G3 Y).U σ i t - L i| ≤ 1/10000000000 := fun i =>
      ((Metric.tendsto_nhds.mp (hL i)) (1/10000000000) (by norm_num)).mono fun t ht => by rw [Real.dist_eq] at ht; exact ht.le
    exact eventually_atTop.mp (eventually_all.mpr this)
  set t := 3*(N+1) with ht
  have near : ∀ s ≥ N, 79/100 ≤ E Y σ top (s+2) (fun h => pr h ^2) := fun s hs =>
    near_one h4 hσ hO h0 hd h1 (by norm_num) le_rfl (hN s hs) (hN _ (by omega)) (hN _ (by omega))
  have m0 : mover 3 t = 0 := by simp only [mover, Fin.ext_iff, Fin.val_ofNat]; simp; omega
  have m1 : mover 3 (t+1) = 1 := by simp only [mover, Fin.ext_iff, Fin.val_ofNat]; simp; omega
  have m2 : mover 3 (t+2) = 2 := by simp only [mover, Fin.ext_iff, Fin.val_ofNat]; simp; omega
  have i0 := imitate h4 hσ hO h0 (hN t (by omega)) m0
  have i1 := imitate h4 hσ hO h0 (hN (t+1) (by omega)) m1
  have i2 := imitate h4 hσ hO h0 (hN (t+2) (by omega)) m2
  have n1 := near (t-1) (by omega)
  have n2 := near t (by omega)
  rw [show t - 1 + 2 = t + 1 by omega] at n1
  rw [no_move hσ (by rw [m0]; decide), no_move hσ (by rw [m0]; decide)] at i1
  rw [no_move hσ (t := t+1) (by rw [m1]; decide), no_move hσ (t := t+1) (by rw [m1]; decide),
    no_move hσ (by rw [m0]; decide), no_move hσ (by rw [m0]; decide)] at i2
  have tot := pay_total hσ (Y := Y) t
  rw [Fin.sum_univ_three] at tot
  have l := hN t (by omega)
  have l0 := (abs_le.mp (l 0)).1; have l1 := (abs_le.mp (l 1)).1; have l2 := (abs_le.mp (l 2)).1
  have key : (-1/2 : ℝ) ≤ E Y σ top t (fun h => pr h^2) + ((E Y σ top t (g3 0 0) + E Y σ top t (g3 1 0) + E Y σ top t (g3 2 0))
      + (-1) * (E Y σ top t (g3 0 1) + E Y σ top t (g3 1 1) + E Y σ top t (g3 2 1))) := by
    rw [← E_add, ← E_add, ← E_add, ← E_add, ← E_mul, ← E_add, ← E_add, ← E_const hσ top t (-1/2)]
    refine E_mono hσ top fun h => ?_
    have a := gain_sum 0 h; have b := gain_sum 1 h
    rw [Fin.sum_univ_three] at a b
    rw [a, b]; nlinarith [sq_nonneg (pr h - 1)]
  linarith
end proof

/-- **A market scoring rule game without discounting that has no Nash equilibrium.** Three traders with fair,
independent signals, X = a₁a₂a₃, the quadratic rule, first price 1/4. Whatever finite set of predictions is allowed,
as long as 0, 1/200, 1/4 and 1 are among them, no profile of behaviour strategies is a Nash equilibrium. -/
theorem no_equilibrium (Y : Finset ℝ) (h0 : (0:ℝ) ∈ Y) (hd : (1/200:ℝ) ∈ Y) (h4 : (1/4:ℝ) ∈ Y) (h1 : (1:ℝ) ∈ Y) :
    ¬ ∃ σ, (G3 Y).IsNash σ := by
  rintro ⟨σ, hσ, hN⟩
  choose L hL hO using hN
  exact contradiction h4 hσ (L := L) hO h0 hd h1 hL
end MSR
#print axioms MSR.no_equilibrium
