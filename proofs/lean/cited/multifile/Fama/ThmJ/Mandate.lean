import Fama.ThmJ.Base
import Fama.ThmJ.Phi
import Fama.ThmJ.Staircase
import Fama.ThmJ.Equilibrium

/-!
# Theorem E6 (slope mandate attains `v*(f)`), `N = 1`, `a > 0`
Namespace `Fama.ThmJ.Mandate`.
-/
namespace Fama.ThmJ.Mandate
open Fama.ThmJ Set
noncomputable section

/-- Insider payoff facing fixed slope `lam`: `(β − β²/(2T))·S/(2(a+lam β)) − kT`. -/
def mpay (a k S lam β T : ℝ) : ℝ := (β - β ^ 2 / (2 * T)) * (S / (2 * (a + lam * β))) - k * T

/-- AM-GM in T. -/
theorem mpay_eq (a k S lam β T : ℝ) (ha : 0 < a) (hk : 0 < k) (hS : 0 < S) (hl : 0 < lam)
    (hβ : 0 < β) (hT : 0 < T) :
    mpay a k S lam β T =
      (S * β / (2 * (a + lam * β)) - β * Real.sqrt (S * k) / Real.sqrt (a + lam * β))
      - (Real.sqrt k * T - Real.sqrt S * β / (2 * Real.sqrt (a + lam * β))) ^ 2 / T := by
  have hd : 0 < a + lam * β := by positivity
  have hs : 0 < Real.sqrt (a + lam * β) := Real.sqrt_pos.2 hd
  have hs2 : Real.sqrt (a + lam * β) ^ 2 = a + lam * β := Real.sq_sqrt hd.le
  have hn2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have hr2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hm : Real.sqrt (S * k) = Real.sqrt S * Real.sqrt k := Real.sqrt_mul hS.le k
  unfold mpay
  rw [hm]
  set s := Real.sqrt (a + lam * β)
  set n := Real.sqrt S
  set r := Real.sqrt k
  rw [← hs2, ← hn2, ← hr2]
  field_simp
  ring



/-- Reduced payoff after optimising `T`. -/
def Rfun (a k S lam β : ℝ) : ℝ :=
  S * β / (2 * (a + lam * β)) - β * Real.sqrt (S * k) / Real.sqrt (a + lam * β)

/-- `G` in the variable `s = √(a + lam β)`. -/
def Gs (a m S s : ℝ) : ℝ := S / 2 - m * s - a * S / (2 * s ^ 2) + a * m / s

theorem Rfun_eq_Gs (a k S lam β : ℝ) (ha : 0 < a) (hl : 0 < lam) (hβ : 0 < β) :
    Rfun a k S lam β = Gs a (Real.sqrt (S * k)) S (Real.sqrt (a + lam * β)) / lam := by
  have hd : 0 < a + lam * β := by positivity
  have hs : 0 < Real.sqrt (a + lam * β) := Real.sqrt_pos.2 hd
  have hs2 : Real.sqrt (a + lam * β) ^ 2 = a + lam * β := Real.sq_sqrt hd.le
  unfold Rfun Gs
  set s := Real.sqrt (a + lam * β)
  set m := Real.sqrt (S * k)
  have hβe : β = (s ^ 2 - a) / lam := by rw [hs2]; field_simp; ring
  rw [← hs2]
  rw [hβe]
  field_simp
  ring

/-- core strict monotonicity of `G` for `s > s̄` under the first-order condition `C`. -/
theorem Gs_lt (a m S s sb : ℝ) (ha : 0 < a) (hm : 0 < m) (hS : 0 < S) (hsb : 0 < sb)
    (hlt : sb < s) (hC : a * S ≤ m * sb * (a + sb ^ 2)) : Gs a m S s < Gs a m S sb := by
  have hs : 0 < s := by linarith
  have hD : 0 < 2 * m * s ^ 2 * sb ^ 2 + 2 * a * m * s * sb - a * S * (s + sb) := by
    have h1 : a * S * (s + sb) ≤ m * sb * (a + sb ^ 2) * (s + sb) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    have h2 : 0 < m * sb * (sb * (s - sb) * (2 * s + sb) + a * (s - sb)) := by
      have : 0 < sb * (s - sb) * (2 * s + sb) + a * (s - sb) := by
        have := sub_pos.2 hlt
        positivity
      positivity
    nlinarith [h1, h2]
  have key : Gs a m S s - Gs a m S sb =
      -((s - sb) * (2 * m * s ^ 2 * sb ^ 2 + 2 * a * m * s * sb - a * S * (s + sb))
        / (2 * s ^ 2 * sb ^ 2)) := by
    unfold Gs
    field_simp
    ring
  have : 0 < (s - sb) * (2 * m * s ^ 2 * sb ^ 2 + 2 * a * m * s * sb - a * S * (s + sb))
        / (2 * s ^ 2 * sb ^ 2) := by
    have := sub_pos.2 hlt
    positivity
  linarith


/-- core: payoff bound over `{β ≥ β̄} × {T > 0}` under the first-order condition `C`. -/
theorem core_max (a k S lam βb β T : ℝ) (ha : 0 < a) (hk : 0 < k) (hS : 0 < S) (hl : 0 < lam)
    (hβb : 0 < βb) (hβ : βb ≤ β) (hT : 0 < T)
    (hC : a * S ≤ Real.sqrt (S * k) * Real.sqrt (a + lam * βb) * (a + Real.sqrt (a + lam * βb) ^ 2)) :
    mpay a k S lam β T ≤ Rfun a k S lam βb ∧
      (mpay a k S lam β T = Rfun a k S lam βb →
        β = βb ∧ Real.sqrt k * T = Real.sqrt S * βb / (2 * Real.sqrt (a + lam * βb))) := by
  have hβ0 : 0 < β := lt_of_lt_of_le hβb hβ
  have hm : 0 < Real.sqrt (S * k) := Real.sqrt_pos.2 (by positivity)
  have hsb : 0 < Real.sqrt (a + lam * βb) := Real.sqrt_pos.2 (by positivity)
  have h1 : mpay a k S lam β T = Rfun a k S lam β -
      (Real.sqrt k * T - Real.sqrt S * β / (2 * Real.sqrt (a + lam * β))) ^ 2 / T := by
    rw [mpay_eq a k S lam β T ha hk hS hl hβ0 hT]; rfl
  have hsq : 0 ≤ (Real.sqrt k * T - Real.sqrt S * β / (2 * Real.sqrt (a + lam * β))) ^ 2 / T := by
    positivity
  have hRle : Rfun a k S lam β ≤ Rfun a k S lam βb ∧ (β ≠ βb → Rfun a k S lam β < Rfun a k S lam βb) := by
    rcases hβ.lt_or_eq with hlt | heq
    · have hs : Real.sqrt (a + lam * βb) < Real.sqrt (a + lam * β) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      have hG := Gs_lt a _ S _ _ ha hm hS hsb hs hC
      rw [Rfun_eq_Gs a k S lam β ha hl hβ0, Rfun_eq_Gs a k S lam βb ha hl hβb]
      have := div_lt_div_of_pos_right hG hl
      exact ⟨this.le, fun _ => this⟩
    · subst heq; exact ⟨le_rfl, fun h => absurd rfl h⟩
  refine ⟨by linarith [h1, hRle.1], fun heq => ?_⟩
  have hββ : β = βb := by
    by_contra hne
    have := hRle.2 hne
    linarith [h1]
  subst hββ
  refine ⟨rfl, ?_⟩
  have h0 : (Real.sqrt k * T - Real.sqrt S * β / (2 * Real.sqrt (a + lam * β))) ^ 2 / T = 0 := by
    linarith [h1]
  have h2 := (div_eq_zero_iff.1 h0).resolve_right hT.ne'
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  linarith


/-! ## The floor point `v* = v*(f)` -/

theorem floor_facts {Sig a sz k f : ℝ} (h : Par Sig a sz k) (hf0 : 0 < f)
    (hfc : f < Phi Sig a sz k (vcrit Sig a k)) :
    2 * k < vstar Sig a sz k f ∧ vstar Sig a sz k f < vcrit Sig a k ∧
      Phi Sig a sz k (vstar Sig a sz k f) = f ∧ 2 * a * vstar Sig a sz k f < Sig := by
  have hk := h.hk
  obtain ⟨W', hW', hP, hv⟩ := exists_floor_point h (W := vcrit Sig a k) (F := f)
    ⟨(two_k_lt_vcrit h).le, le_rfl⟩ hf0 hfc.le
  rw [hv]
  have hlt : W' < vcrit Sig a k := lt_of_le_of_ne hW'.2 (fun e => by rw [e] at hP; linarith)
  have h2k : 2 * k < W' := lt_of_le_of_ne hW'.1 (fun e => by
    rw [← e, phi_at_2k hk] at hP; linarith)
  refine ⟨h2k, hlt, hP, ?_⟩
  have hc := vcrit_lt h
  have : 2 * a * W' < 2 * a * vcrit Sig a k := mul_lt_mul_of_pos_left hlt (by have := h.ha; positivity)
  have e : vcrit Sig a k = wcrit Sig a k ^ 2 := rfl
  rw [e] at this; linarith

/-- First-order condition `C` in closed form (equivalent to `v ≤ v_crit`, i.e. `T* ≤ T_k`). -/
theorem condC (a k Sig v sb : ℝ) (ha : 0 < a) (hk : 0 < k) (hv : 0 < v) (hav : a * v < Sig)
    (hsb : 0 < sb) (hsb2 : sb ^ 2 = (Sig - a * v) / v) (h3 : 2 * a ^ 2 * v ^ 3 ≤ k * Sig ^ 2) :
    a * (2 * (Sig - a * v)) ≤ Real.sqrt (2 * (Sig - a * v) * k) * sb * (a + sb ^ 2) := by
  have hS : 0 < 2 * (Sig - a * v) := by linarith
  have hr : Real.sqrt (2 * (Sig - a * v) * k) ^ 2 = 2 * (Sig - a * v) * k :=
    Real.sq_sqrt (by positivity)
  have hab : a + sb ^ 2 = Sig / v := by rw [hsb2]; field_simp; ring
  have hR0 : 0 ≤ Real.sqrt (2 * (Sig - a * v) * k) * sb * (a + sb ^ 2) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) hR0 (two_ne_zero)]
  have e : (Real.sqrt (2 * (Sig - a * v) * k) * sb * (a + sb ^ 2)) ^ 2 =
      2 * (Sig - a * v) * k * ((Sig - a * v) / v) * (Sig / v) ^ 2 := by
    rw [mul_pow, mul_pow, hr, hab, hsb2]
  rw [e]
  have key : 2 * (Sig - a * v) * k * ((Sig - a * v) / v) * (Sig / v) ^ 2 - (a * (2 * (Sig - a * v))) ^ 2
      = 2 * (Sig - a * v) ^ 2 * (k * Sig ^ 2 - 2 * a ^ 2 * v ^ 3) / v ^ 3 := by
    field_simp
  have : 0 ≤ 2 * (Sig - a * v) ^ 2 * (k * Sig ^ 2 - 2 * a ^ 2 * v ^ 3) / v ^ 3 := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by positivity) (by linarith)
  linarith

section Top
variable {Sig a sz k f : ℝ}

/-- `v*(f)` -/
def vs (Sig a sz k f : ℝ) : ℝ := vstar Sig a sz k f
/-- `β̄ = c(v*)/v*` -/
def betab (Sig a sz k f : ℝ) : ℝ := cfun Sig a sz (vs Sig a sz k f) / vs Sig a sz k f
/-- `λ̄ = c(v*)/σ_z²` -/
def lambar (Sig a sz k f : ℝ) : ℝ := cfun Sig a sz (vs Sig a sz k f) / sz ^ 2
/-- `T* = β̄ √(v*/2k)` -/
def Tstar (Sig a sz k f : ℝ) : ℝ := betab Sig a sz k f * Real.sqrt (vs Sig a sz k f / (2 * k))
/-- `S = Σ + λ̄² σ_z²` -/
def Sbar (Sig a sz k f : ℝ) : ℝ := Sig + lambar Sig a sz k f ^ 2 * sz ^ 2

/-- all the algebra of the mandate in one place. -/
theorem mand_alg (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k))
    (v : ℝ) (hvd : v = vs Sig a sz k f) :
    0 < betab Sig a sz k f ∧ 0 < lambar Sig a sz k f ∧
    betab Sig a sz k f * v = cfun Sig a sz v ∧
    lambar Sig a sz k f = betab Sig a sz k f * v / sz ^ 2 ∧
    Sbar Sig a sz k f = 2 * (Sig - a * v) ∧
    a + lambar Sig a sz k f * betab Sig a sz k f = (Sig - a * v) / v ∧
    Sbar Sig a sz k f / (2 * (a + lambar Sig a sz k f * betab Sig a sz k f)) = v := by
  obtain ⟨h2k, hlt, hP, hav⟩ := floor_facts h hf0 hfc
  have hvd' : v = vstar Sig a sz k f := hvd
  rw [← hvd'] at h2k hlt hP hav
  have ha := h.ha; have hsz := h.hsz; have hk := h.hk
  have hv0 : 0 < v := by linarith
  have hav' : a * v < Sig := by
    have : 2 * a * v < Sig := hav
    nlinarith
  have hw : 0 < Sig - 2 * a * v := by have : 2 * a * v < Sig := hav; linarith
  have hcpos : 0 < cfun Sig a sz v := by unfold cfun; positivity
  have hc2 : cfun Sig a sz v ^ 2 = sz ^ 2 * (Sig - 2 * a * v) := by
    unfold cfun; rw [mul_pow, Real.sq_sqrt hw.le]
  have hb : 0 < betab Sig a sz k f := by unfold betab; rw [← hvd]; exact div_pos hcpos hv0
  have hl : 0 < lambar Sig a sz k f := by unfold lambar; rw [← hvd]; exact div_pos hcpos (by positivity)
  have hbv : betab Sig a sz k f * v = cfun Sig a sz v := by
    unfold betab; rw [← hvd]; field_simp
  have hlv : lambar Sig a sz k f = betab Sig a sz k f * v / sz ^ 2 := by
    rw [hbv]; unfold lambar; rw [← hvd]
  have hS : Sbar Sig a sz k f = 2 * (Sig - a * v) := by
    unfold Sbar lambar; rw [← hvd]
    have : (cfun Sig a sz v / sz ^ 2) ^ 2 * sz ^ 2 = Sig - 2 * a * v := by
      rw [div_pow]; field_simp; rw [hc2]
    rw [this]; ring
  have hden : a + lambar Sig a sz k f * betab Sig a sz k f = (Sig - a * v) / v := by
    have : lambar Sig a sz k f * betab Sig a sz k f = (Sig - 2 * a * v) / v := by
      unfold lambar betab; rw [← hvd]
      field_simp
      nlinarith [hc2]
    rw [this]; field_simp; ring
  refine ⟨hb, hl, hbv, hlv, hS, hden, ?_⟩
  rw [hS, hden]
  have : Sig - a * v ≠ 0 := by linarith
  field_simp


theorem mpay_eq_R (a k S lam β T : ℝ) (ha : 0 < a) (hk : 0 < k) (hS : 0 < S) (hl : 0 < lam)
    (hβ : 0 < β) (hT : 0 < T) :
    mpay a k S lam β T = Rfun a k S lam β -
      (Real.sqrt k * T - Real.sqrt S * β / (2 * Real.sqrt (a + lam * β))) ^ 2 / T := by
  rw [mpay_eq a k S lam β T ha hk hS hl hβ hT]; rfl

theorem cfun_sq' {Sig a sz V : ℝ} (hw : 0 ≤ Sig - 2 * a * V) :
    cfun Sig a sz V ^ 2 = sz ^ 2 * (Sig - 2 * a * V) := by
  unfold cfun; rw [mul_pow, Real.sq_sqrt hw]

/-- `2 a² v³ ≤ k Σ²` for `v ≤ v_crit`. -/
theorem v_cube_le (h : Par Sig a sz k) {v : ℝ} (hv0 : 0 < v) (hv : v ≤ vcrit Sig a k) :
    2 * a ^ 2 * v ^ 3 ≤ k * Sig ^ 2 := by
  have ha := h.ha; have hk := h.hk
  have hw := wcrit_cube h
  have hr : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by linarith)
  have h1 : v ^ 3 ≤ vcrit Sig a k ^ 3 := pow_le_pow_left₀ hv0.le hv 3
  have h2 : vcrit Sig a k ^ 3 = (wcrit Sig a k ^ 3) ^ 2 := by unfold vcrit; ring
  rw [h2, hw, div_pow, mul_pow, hr] at h1
  have h3 : 2 * a ^ 2 * (Sig ^ 2 * (2 * k) / (2 * a) ^ 2) = k * Sig ^ 2 := by field_simp
  calc 2 * a ^ 2 * v ^ 3 ≤ 2 * a ^ 2 * (Sig ^ 2 * (2 * k) / (2 * a) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = k * Sig ^ 2 := h3

/-- **E6 (a)+(b), proved core.**  Facts about `v = v*(f)`, `β̄`, `λ̄`, `T*`:
consistency (Riccati unique positive root, Bayesian MM slope `λ̄ = β̄ v*/σ_z²`, `Var e = v*`),
trading profit `P(β̄,T*) = f`, and `(β̄,T*)` the unique global maximiser of `P` on
`{β ≥ β̄} × {T > 0}`. -/
theorem E6_ab (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k))
    (v : ℝ) (hvd : v = vs Sig a sz k f) :
    -- the floor point
    (2 * k < v ∧ v < vcrit Sig a k ∧ Phi Sig a sz k v = f) ∧
    -- Lemma 1 consistency
    ((betab Sig a sz k f * v) ^ 2 / sz ^ 2 = Sig - 2 * a * v) ∧
    (∀ V, 0 < V → (betab Sig a sz k f * V) ^ 2 / sz ^ 2 = Sig - 2 * a * V → V = v) ∧
    lambar Sig a sz k f = betab Sig a sz k f * v / sz ^ 2 ∧
    Sbar Sig a sz k f / (2 * (a + lambar Sig a sz k f * betab Sig a sz k f)) = v ∧
    -- (a) profit
    mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f) (Tstar Sig a sz k f) = f ∧
    -- (b) unique global maximiser
    (∀ β T, betab Sig a sz k f ≤ β → 0 < T →
      mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) β T ≤ f ∧
      (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) β T = f →
        β = betab Sig a sz k f ∧ T = Tstar Sig a sz k f)) := by
  obtain ⟨h2k, hlt, hP, hav⟩ := floor_facts h hf0 hfc
  have hvd' : v = vstar Sig a sz k f := hvd
  rw [← hvd'] at h2k hlt hP hav
  have ha := h.ha; have hsz := h.hsz; have hk := h.hk
  obtain ⟨hb, hl, hbv, hlv, hS, hden, hvar⟩ := mand_alg h hf0 hfc v hvd
  have hv0 : 0 < v := by linarith
  have hav' : a * v < Sig := by nlinarith
  have hw : 0 < Sig - 2 * a * v := by linarith
  have hc2 := cfun_sq' (Sig := Sig) (a := a) (sz := sz) (V := v) hw.le
  have hric : (betab Sig a sz k f * v) ^ 2 / sz ^ 2 = Sig - 2 * a * v := by
    rw [hbv, hc2]; field_simp
  have hbsq : betab Sig a sz k f ^ 2 = sz ^ 2 * (Sig - 2 * a * v) / v ^ 2 := by
    have : betab Sig a sz k f ^ 2 * v ^ 2 = sz ^ 2 * (Sig - 2 * a * v) := by
      rw [← mul_pow, hbv, hc2]
    field_simp; linarith
  have huniq : ∀ V, 0 < V → (betab Sig a sz k f * V) ^ 2 / sz ^ 2 = Sig - 2 * a * V → V = v := by
    intro V hV hE
    rw [mul_pow, hbsq] at hE
    have hE' : (Sig - 2 * a * v) * V ^ 2 = (Sig - 2 * a * V) * v ^ 2 := by
      field_simp at hE; nlinarith [hE]
    have hfac : (V - v) * ((Sig - 2 * a * v) * (V + v) + 2 * a * v ^ 2) = 0 := by nlinarith [hE']
    have hpos : 0 < (Sig - 2 * a * v) * (V + v) + 2 * a * v ^ 2 := by positivity
    have := (mul_eq_zero.1 hfac).resolve_right hpos.ne'
    linarith
  -- optimal capacity facts
  have hu0 : 0 < Real.sqrt (v / (2 * k)) := Real.sqrt_pos.2 (by positivity)
  have hTpos : 0 < Tstar Sig a sz k f := by unfold Tstar; rw [← hvd]; positivity
  have hT2 : Tstar Sig a sz k f ^ 2 = betab Sig a sz k f ^ 2 * (v / (2 * k)) := by
    unfold Tstar; rw [← hvd, mul_pow, Real.sq_sqrt (by positivity)]
  -- profit value
  have hprof : mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f) = f := by
    unfold mpay
    rw [hvar]
    obtain ⟨e1, e2⟩ := E2_profit_stair Sig a sz k v 1 hk h2k one_pos
    simp only [one_mul, div_one] at e1 e2
    have hbe : betab Sig a sz k f = cfun Sig a sz v / v := by unfold betab; rw [← hvd]
    have hTe : Tstar Sig a sz k f = cfun Sig a sz v / v * Real.sqrt (v / (2 * k)) := by
      unfold Tstar; rw [hbe, ← hvd]
    rw [hbe, hTe]
    rw [e1, e2, hP]
  -- first-order condition C
  have hsbpos : 0 < Real.sqrt (a + lambar Sig a sz k f * betab Sig a sz k f) :=
    Real.sqrt_pos.2 (by rw [hden]; positivity)
  have hsb2 : Real.sqrt (a + lambar Sig a sz k f * betab Sig a sz k f) ^ 2 = (Sig - a * v) / v := by
    rw [Real.sq_sqrt (by rw [hden]; positivity), hden]
  have hC : a * Sbar Sig a sz k f ≤ Real.sqrt (Sbar Sig a sz k f * k) *
      Real.sqrt (a + lambar Sig a sz k f * betab Sig a sz k f) *
      (a + Real.sqrt (a + lambar Sig a sz k f * betab Sig a sz k f) ^ 2) := by
    rw [hS]
    exact condC a k Sig v _ ha hk hv0 hav' hsbpos hsb2 (v_cube_le h hv0 hlt.le)
  have hSpos : 0 < Sbar Sig a sz k f := by rw [hS]; linarith
  -- identification of T*
  have hTid : Real.sqrt k * Tstar Sig a sz k f =
      Real.sqrt (Sbar Sig a sz k f) * betab Sig a sz k f /
        (2 * Real.sqrt (a + lambar Sig a sz k f * betab Sig a sz k f)) := by
    have hl0 : 0 ≤ Real.sqrt k * Tstar Sig a sz k f := by positivity
    have hr0 : 0 ≤ Real.sqrt (Sbar Sig a sz k f) * betab Sig a sz k f /
        (2 * Real.sqrt (a + lambar Sig a sz k f * betab Sig a sz k f)) := by positivity
    rw [← pow_left_inj₀ hl0 hr0 two_ne_zero]
    rw [mul_pow, Real.sq_sqrt hk.le, hT2, div_pow, mul_pow, Real.sq_sqrt hSpos.le, mul_pow, hsb2, hS]
    have : Sig - a * v ≠ 0 := by linarith
    field_simp
    have hSv : Sig - v * a ≠ 0 := by have : a * v = v * a := mul_comm _ _; linarith
    exact (div_self hSv).symm
  refine ⟨⟨h2k, hlt, hP⟩, hric, huniq, hlv, hvar, hprof, ?_⟩
  intro β T hβ hT
  have hcore := core_max a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f) β T
    ha hk hSpos hl hb hβ hT hC
  have hRval : Rfun a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f) = f := by
    have := mpay_eq_R a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f) ha hk hSpos hl hb hTpos
    rw [hTid, sub_self, zero_pow two_ne_zero, zero_div, sub_zero] at this
    rw [← this, hprof]
  rw [hRval] at hcore
  refine ⟨hcore.1, fun heq => ?_⟩
  obtain ⟨h1, h2⟩ := hcore.2 heq
  refine ⟨h1, ?_⟩
  rw [← hTid] at h2
  have hk0 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  exact mul_left_cancel₀ hk0 h2


/-! ## Participation payment, knife-edge, no-subsidy variant, minimality in the class -/

/-- Licensee's net payoff when compliant: trading profit `P`, entry cost `f`, payment `s`,
compliance cost `c0`.  Outside option `0` (revoked licence / no entry). -/
def netpay (P f s c0 : ℝ) : ℝ := P - f + s - c0

/-- **E6 (a), net payoff.** With `P(β̄,T*) = f`: net `= s`; `s ≥ ε > 0` gives strict participation, robust to
every compliance cost `c0 < ε`; a non-compliant deviation yields `0 < s`. -/
theorem E6_net (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k))
    (v : ℝ) (hvd : v = vs Sig a sz k f) {s ε c0 : ℝ} (hε : 0 < ε) (hs : ε ≤ s) (hc0 : c0 < ε) :
    netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f)) f s 0 = s ∧ 0 < s ∧
    0 < netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f)) f s c0 := by
  have hprof := (E6_ab h hf0 hfc v hvd).2.2.2.2.2.1
  unfold netpay
  rw [hprof]
  refine ⟨by ring, by linarith, by linarith⟩

/-- **E6 (c), knife-edge.** Without the payment (`s = 0`) the net payoff is exactly the outside
option `0` (a tie), and any compliance cost `c0 > 0` makes participation strictly worse. -/
theorem E6_knife (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k))
    (v : ℝ) (hvd : v = vs Sig a sz k f) {c0 : ℝ} (hc0 : 0 < c0) :
    netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f)) f 0 0 = 0 ∧
    netpay (mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) (betab Sig a sz k f)
      (Tstar Sig a sz k f)) f 0 c0 < 0 := by
  have hprof := (E6_ab h hf0 hfc v hvd).2.2.2.2.2.1
  unfold netpay
  rw [hprof]
  refine ⟨by ring, by linarith⟩

/-- `v*` is strictly increasing in `F` on `(0, F_c)`. -/
theorem vs_strictMono (h : Par Sig a sz k) {F1 F2 : ℝ} (h1 : 0 < F1) (h12 : F1 < F2)
    (h2 : F2 < Phi Sig a sz k (vcrit Sig a k)) :
    vs Sig a sz k F1 < vs Sig a sz k F2 := by
  obtain ⟨a1, b1, c1, _⟩ := floor_facts h h1 (lt_trans h12 h2)
  obtain ⟨a2, b2, c2, _⟩ := floor_facts h (lt_trans h1 h12) h2
  unfold vs
  by_contra hcon
  push Not at hcon
  have := (Phi_strictMonoOn h).monotoneOn ⟨a2.le, b2.le⟩ ⟨a1.le, b1.le⟩ hcon
  linarith

/-- **Minimality in the class.**  Any `V ≥ 2k` whose envelope value covers `N f` (`N ≥ 1`) has
`V ≥ v*(f)`; so the mandate value `v*(f)` (attained by `E6_ab`) is the minimum. -/
theorem vs_le_of_cost (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k))
    {N V : ℝ} (hN : 1 ≤ N) (hV : 2 * k ≤ V) (hcov : N * f ≤ Phi Sig a sz k V) :
    vs Sig a sz k f ≤ V := by
  obtain ⟨a1, b1, c1, d1⟩ := floor_facts h hf0 hfc
  have hfP : f ≤ Phi Sig a sz k V := by nlinarith
  by_contra hlt
  push Not at hlt
  -- V < v* < v_crit, so Φ V < Φ v* = f
  have hlt' : V < vstar Sig a sz k f := hlt
  have := Phi_strictMonoOn h ⟨hV, by linarith⟩ ⟨a1.le, b1.le⟩ hlt'
  linarith

/-- **E6 (c), no-subsidy variant.** Mandating `β̄(f+ε)` (i.e. running `E6_ab` at `f+ε < F_c`) gives
`V = v*(f+ε) > v*(f)`, rent `P − f = ε`; and `v*(f+ε) → v*(f)` as `ε ↓ 0`. -/
theorem E6_nosubsidy (h : Par Sig a sz k) (hf0 : 0 < f) {ε : ℝ} (hε : 0 < ε)
    (hfc : f + ε < Phi Sig a sz k (vcrit Sig a k)) (v' : ℝ) (hvd : v' = vs Sig a sz k (f + ε)) :
    Sbar Sig a sz k (f + ε) / (2 * (a + lambar Sig a sz k (f + ε) * betab Sig a sz k (f + ε))) = v' ∧
    mpay a k (Sbar Sig a sz k (f + ε)) (lambar Sig a sz k (f + ε)) (betab Sig a sz k (f + ε))
      (Tstar Sig a sz k (f + ε)) - f = ε ∧
    vs Sig a sz k f < v' := by
  have hpos : 0 < f + ε := by linarith
  obtain ⟨_, _, _, _, hvar, hprof, _⟩ := E6_ab h hpos hfc v' hvd
  refine ⟨hvar, by rw [hprof]; ring, ?_⟩
  rw [hvd]; exact vs_strictMono h hf0 (by linarith) hfc

theorem vs_tendsto (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 → vs Sig a sz k (f + ε) < vs Sig a sz k f + δ := by
  obtain ⟨a1, b1, c1, d1⟩ := floor_facts h hf0 hfc
  set W := min (vs Sig a sz k f + δ / 2) ((vs Sig a sz k f + vcrit Sig a k) / 2) with hW
  have hW1 : vs Sig a sz k f < W := lt_min (by linarith) (by unfold vs; linarith)
  have hW2 : W < vcrit Sig a k := lt_of_le_of_lt (min_le_right _ _) (by unfold vs; linarith)
  have hWm : W ∈ Icc (2 * k) (vcrit Sig a k) := ⟨by unfold vs at hW1; linarith, hW2.le⟩
  have hΦ : f < Phi Sig a sz k W := by
    rw [← c1]
    exact Phi_strictMonoOn h ⟨a1.le, b1.le⟩ hWm hW1
  refine ⟨Phi Sig a sz k W - f, by linarith, fun ε hε hε1 => ?_⟩
  have hpos : 0 < f + ε := by linarith
  obtain ⟨W', hW', hP, hv⟩ := exists_floor_point h hWm hpos (by linarith : f + ε ≤ Phi Sig a sz k W)
  unfold vs at *
  rw [hv]
  have : W ≤ vstar Sig a sz k f + δ / 2 := min_le_left _ _
  linarith [hW'.2]

end Top
end
end Fama.ThmJ.Mandate
