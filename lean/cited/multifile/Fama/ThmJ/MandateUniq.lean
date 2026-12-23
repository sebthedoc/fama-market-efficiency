import Fama.ThmJ.Base
import Fama.ThmJ.Phi
import Fama.ThmJ.Staircase
import Fama.ThmJ.Equilibrium
import Fama.ThmJ.Mandate

/-!
# Theorem E6, uniqueness of the mandated equilibrium (all MM slopes)
Namespace `Fama.ThmJ.MandateUniq`.  `N = 1`, `a > 0`, `0 < f < F_c`.

For an *arbitrary* MM slope `lam` the insider best response over `{β ≥ β̄} × {T > 0}` is
`IsBR`; the Bayesian consistency map is `lam σ_z² = β · verr` with `verr = S/(2(a+lam β))`.
We prove: the only consistent fixed point is `(λ̄, β̄, T*)`, i.e. `V = v*(f)`.
-/
namespace Fama.ThmJ.MandateUniq
open Fama.ThmJ Fama.ThmJ.Mandate Filter Topology
noncomputable section

/-- error variance of `e` under slope `lam` and insider slope `β`. -/
def verr (a S lam β : ℝ) : ℝ := S / (2 * (a + lam * β))

/-- best-response correspondence: `(β,T)` maximises `mpay` over `{β' ≥ βb} × {T' > 0}`. -/
def IsBR (a k S lam βb β T : ℝ) : Prop :=
  βb ≤ β ∧ 0 < T ∧ ∀ β' T', βb ≤ β' → 0 < T' → mpay a k S lam β' T' ≤ mpay a k S lam β T

/-- consistent profile: stationarity `a + lam β > 0`, Bayesian slope `lam σ_z² = β V`
(`V = verr`, `S = Σ + lam² σ_z²`), and `(β,T)` a best response to `lam`. -/
def FixedPt (Sig a sz k βb lam β T : ℝ) : Prop :=
  0 < a + lam * β ∧ lam * sz ^ 2 = β * verr a (Sig + lam ^ 2 * sz ^ 2) lam β ∧
    IsBR a k (Sig + lam ^ 2 * sz ^ 2) lam βb β T

/-- `2 a² v_crit³ = k Σ²`. -/
theorem vcrit_cube2 (h : Par Sig a sz k) : 2 * a ^ 2 * vcrit Sig a k ^ 3 = k * Sig ^ 2 := by
  have ha := h.ha; have hk := h.hk
  have hw := wcrit_cube h
  have hr : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by linarith)
  have h2 : vcrit Sig a k ^ 3 = (wcrit Sig a k ^ 3) ^ 2 := by unfold vcrit; ring
  rw [h2, hw, div_pow, mul_pow, hr]
  field_simp

/-- reduced payoff attained by the optimal capacity. -/
theorem exists_Topt (a k S lam β : ℝ) (ha : 0 < a) (hk : 0 < k) (hS : 0 < S) (hl : 0 < lam)
    (hβ : 0 < β) :
    ∃ T, 0 < T ∧ mpay a k S lam β T = Rfun a k S lam β := by
  have hd : 0 < a + lam * β := by positivity
  have hs : 0 < Real.sqrt (a + lam * β) := Real.sqrt_pos.2 hd
  have hkk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hSS : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  refine ⟨Real.sqrt S * β / (2 * Real.sqrt (a + lam * β)) / Real.sqrt k, by positivity, ?_⟩
  rw [mpay_eq_R a k S lam β _ ha hk hS hl hβ (by positivity)]
  have : Real.sqrt k * (Real.sqrt S * β / (2 * Real.sqrt (a + lam * β)) / Real.sqrt k)
      = Real.sqrt S * β / (2 * Real.sqrt (a + lam * β)) := by field_simp
  rw [this]; simp

/-- if `(β,T)` is a best response then `T` is the optimal capacity and `R(β') ≤ R(β)` for `β' ≥ βb`. -/
theorem br_reduced (a k S lam βb β T : ℝ) (ha : 0 < a) (hk : 0 < k) (hS : 0 < S) (hl : 0 < lam)
    (hβb : 0 < βb) (hbr : IsBR a k S lam βb β T) :
    mpay a k S lam β T = Rfun a k S lam β ∧ ∀ β', βb ≤ β' → Rfun a k S lam β' ≤ Rfun a k S lam β := by
  obtain ⟨hβ, hT, hmax⟩ := hbr
  have hβ0 : 0 < β := lt_of_lt_of_le hβb hβ
  have hle : mpay a k S lam β T ≤ Rfun a k S lam β := by
    rw [mpay_eq_R a k S lam β T ha hk hS hl hβ0 hT]
    have : 0 ≤ (Real.sqrt k * T - Real.sqrt S * β / (2 * Real.sqrt (a + lam * β))) ^ 2 / T := by
      positivity
    linarith
  obtain ⟨T0, hT0, hm0⟩ := exists_Topt a k S lam β ha hk hS hl hβ0
  have h1 := hmax β T0 hβ hT0
  rw [hm0] at h1
  have heq : mpay a k S lam β T = Rfun a k S lam β := le_antisymm hle h1
  refine ⟨heq, fun β' hβ' => ?_⟩
  have hβ'0 : 0 < β' := lt_of_lt_of_le hβb hβ'
  obtain ⟨T1, hT1, hm1⟩ := exists_Topt a k S lam β' ha hk hS hl hβ'0
  have := hmax β' T1 hβ' hT1
  rw [hm1, heq] at this
  exact this

/-- difference identity for `G`. -/
theorem Gs_diff (a m S s s0 : ℝ) (hs : 0 < s) (hs0 : 0 < s0) :
    Gs a m S s - Gs a m S s0 =
      -((s - s0) * (2 * m * s ^ 2 * s0 ^ 2 + 2 * a * m * s * s0 - a * S * (s + s0))
        / (2 * s ^ 2 * s0 ^ 2)) := by
  unfold Gs
  field_simp
  ring

/-- interior maximum of `G` on `s ≥ sb`, `s0 > sb`: first-order condition `a S = m s0 (a + s0²)`. -/
theorem G_foc (a m S sb s0 : ℝ) (hsb : 0 < sb) (hlt : sb < s0)
    (hmax : ∀ s, sb ≤ s → Gs a m S s ≤ Gs a m S s0) :
    a * S = m * s0 * (a + s0 ^ 2) := by
  have hs0 : 0 < s0 := by linarith
  set D : ℝ → ℝ := fun s => 2 * m * s ^ 2 * s0 ^ 2 + 2 * a * m * s * s0 - a * S * (s + s0) with hD
  have hcont : Continuous D := by simp only [hD]; fun_prop
  set d := D s0 with hd
  have hdd : d = 2 * s0 * (m * s0 ^ 3 + a * m * s0 - a * S) := by simp only [hd, hD]; ring
  have contra : ∀ s, sb ≤ s → 0 < s → (s - s0) * D s < 0 → False := by
    intro s hsbs hsp hX
    have h1 := hmax s hsbs
    have h2 := Gs_diff a m S s s0 hsp hs0
    have h3 : (s - s0) * D s / (2 * s ^ 2 * s0 ^ 2) < 0 :=
      div_neg_of_neg_of_pos hX (by positivity)
    have h4 : Gs a m S s - Gs a m S s0 = -((s - s0) * D s / (2 * s ^ 2 * s0 ^ 2)) := by
      rw [h2]
    linarith
  rcases lt_trichotomy d 0 with hneg | hzero | hpos
  · exfalso
    have ev : ∀ᶠ s in 𝓝 s0, D s < 0 := hcont.continuousAt.eventually_lt continuousAt_const hneg
    have ev2 : ∀ᶠ s in 𝓝[>] s0, D s < 0 ∧ s0 < s :=
      (ev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨s, hs1, hs2⟩ := ev2.exists
    exact contra s (by linarith) (by linarith) (mul_neg_of_pos_of_neg (by linarith) hs1)
  · have : m * s0 ^ 3 + a * m * s0 - a * S = 0 := by
      rw [hdd] at hzero
      exact (mul_eq_zero.1 hzero).resolve_left (by positivity)
    nlinarith [this]
  · exfalso
    have ev : ∀ᶠ s in 𝓝 s0, 0 < D s := continuousAt_const.eventually_lt hcont.continuousAt hpos
    have ev1 : ∀ᶠ s in 𝓝 s0, sb < s := eventually_gt_nhds hlt
    have ev2 : ∀ᶠ s in 𝓝[<] s0, (0 < D s ∧ sb < s) ∧ s < s0 :=
      ((ev.and ev1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨s, ⟨hs1, hs3⟩, hs2⟩ := ev2.exists
    exact contra s hs3.le (by linarith) (mul_neg_of_neg_of_pos (by linarith) hs1)

/-- Riccati from consistency. -/
theorem riccati_of_consistency {Sig a sz β lam : ℝ} (hsz : 0 < sz) (hd : 0 < a + lam * β)
    (hcons : lam * sz ^ 2 = β * verr a (Sig + lam ^ 2 * sz ^ 2) lam β) :
    (β * verr a (Sig + lam ^ 2 * sz ^ 2) lam β) ^ 2 / sz ^ 2 = Sig - 2 * a * verr a (Sig + lam ^ 2 * sz ^ 2) lam β := by
  set V := verr a (Sig + lam ^ 2 * sz ^ 2) lam β with hV
  have hVe : V * (2 * (a + lam * β)) = Sig + lam ^ 2 * sz ^ 2 := by
    rw [hV]; unfold verr; field_simp
  have hl : lam = β * V / sz ^ 2 := by rw [eq_div_iff (by positivity)]; exact hcons
  have e1 : lam * β * V = (β * V) ^ 2 / sz ^ 2 := by rw [hl]; field_simp
  have e2 : lam ^ 2 * sz ^ 2 = (β * V) ^ 2 / sz ^ 2 := by rw [hl]; field_simp
  nlinarith [hVe, e1, e2]

/-- **E6 uniqueness.** For every `lam`, `β`, `T`: if `(lam, β, T)` is consistent and `(β,T)` is a best
response over `{β ≥ β̄} × {T > 0}`, then `lam = λ̄`, `β = β̄`, `T = T*` (so `V = v*(f)`). -/
theorem E6_unique (h : Par Sig a sz k) (hf0 : 0 < f) (hfc : f < Phi Sig a sz k (vcrit Sig a k))
    {lam β T : ℝ} (hfp : FixedPt Sig a sz k (betab Sig a sz k f) lam β T) :
    lam = lambar Sig a sz k f ∧ β = betab Sig a sz k f ∧ T = Tstar Sig a sz k f := by
  obtain ⟨hd, hcons, hbr⟩ := hfp
  have ha := h.ha; have hsz := h.hsz; have hk := h.hk
  obtain ⟨h2k, hlt, hP, hav⟩ := floor_facts h hf0 hfc
  have hvs0 : 0 < vs Sig a sz k f := by have : vs Sig a sz k f = vstar Sig a sz k f := rfl; linarith
  have hE := E6_ab h hf0 hfc (vs Sig a sz k f) rfl
  obtain ⟨-, -, huniq, hlam, -, hprof, hmaxf⟩ := hE
  obtain ⟨hb, hl0, hbv, -, -, -, -⟩ := mand_alg h hf0 hfc _ rfl
  have hlt' : vs Sig a sz k f < vcrit Sig a k := hlt
  set βb := betab Sig a sz k f with hβb
  set V := verr a (Sig + lam ^ 2 * sz ^ 2) lam β with hV
  have hβle : βb ≤ β := hbr.1
  have hβ0 : 0 < β := lt_of_lt_of_le hb hβle
  have hSig0 : 0 < Sig := by nlinarith [mul_pos ha hk, h.hSig]
  have hSpos : 0 < Sig + lam ^ 2 * sz ^ 2 := by positivity
  have hVpos : 0 < V := by rw [hV]; unfold verr; positivity
  have hlam0 : 0 < lam := by
    have h1 : lam * sz ^ 2 = β * V := hcons
    have h2 : 0 < β * V := by positivity
    by_contra hn
    push Not at hn
    nlinarith [sq_nonneg sz]
  have hric := riccati_of_consistency (Sig := Sig) hsz hd hcons
  rw [← hV] at hric
  rcases hβle.eq_or_lt with heq | hlt2
  · -- binding mandate
    have hβeq : β = βb := heq.symm
    rw [hβeq] at hric
    have hVv : V = vs Sig a sz k f := huniq V hVpos hric
    have hlamv : lam = lambar Sig a sz k f := by
      have h1 : lam * sz ^ 2 = β * V := hcons
      rw [hβeq, hVv] at h1
      rw [hlam]
      field_simp
      linarith
    rw [hlamv] at hbr
    have hTpos : 0 < Tstar Sig a sz k f := by
      unfold Tstar; exact mul_pos hb (Real.sqrt_pos.2 (by positivity))
    refine ⟨hlamv, hβeq, ?_⟩
    have h1 := hbr.2.2 βb (Tstar Sig a sz k f) le_rfl hTpos
    rw [hβeq] at h1
    have h2 := (hmaxf βb T le_rfl hbr.2.1).1
    have hp : mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) βb (Tstar Sig a sz k f) = f := hprof
    have h3 : mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) βb T = f := by
      have h1' : mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) βb (Tstar Sig a sz k f) ≤
          mpay a k (Sbar Sig a sz k f) (lambar Sig a sz k f) βb T := h1
      linarith
    exact ((hmaxf βb T le_rfl hbr.2.1).2 h3).2
  · -- interior slope: impossible
    exfalso
    set S := Sig + lam ^ 2 * sz ^ 2 with hS
    have hRed := br_reduced a k S lam βb β T ha hk hSpos hlam0 hb hbr
    obtain ⟨-, hRle⟩ := hRed
    have hsb : 0 < Real.sqrt (a + lam * βb) := Real.sqrt_pos.2 (by positivity)
    have hs0 : 0 < Real.sqrt (a + lam * β) := Real.sqrt_pos.2 hd
    have hsblt : Real.sqrt (a + lam * βb) < Real.sqrt (a + lam * β) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hm : 0 < Real.sqrt (S * k) := Real.sqrt_pos.2 (by positivity)
    have hGmax : ∀ s, Real.sqrt (a + lam * βb) ≤ s →
        Gs a (Real.sqrt (S * k)) S s ≤ Gs a (Real.sqrt (S * k)) S (Real.sqrt (a + lam * β)) := by
      intro s hs
      have hsp : 0 < s := lt_of_lt_of_le hsb hs
      have hsq : Real.sqrt (a + lam * βb) ^ 2 = a + lam * βb := Real.sq_sqrt (by positivity)
      set β' := (s ^ 2 - a) / lam with hβ'
      have hβ'b : βb ≤ β' := by
        rw [hβ', le_div_iff₀ hlam0]
        have : Real.sqrt (a + lam * βb) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hsb.le hs 2
        nlinarith
      have hβ'0 : 0 < β' := lt_of_lt_of_le hb hβ'b
      have hsq' : Real.sqrt (a + lam * β') = s := by
        have : a + lam * β' = s ^ 2 := by rw [hβ']; field_simp; ring
        rw [this]; exact Real.sqrt_sq hsp.le
      have h1 := hRle β' hβ'b
      rw [Rfun_eq_Gs a k S lam β' ha hlam0 hβ'0, Rfun_eq_Gs a k S lam β ha hlam0 hβ0, hsq'] at h1
      exact (div_le_div_iff_of_pos_right hlam0).1 h1
    have hfoc := G_foc a _ S _ _ hsb hsblt hGmax
    -- algebra with V, P
    set P := a + lam * β with hPdef
    set s0 := Real.sqrt P with hs0def
    have hs02 : s0 ^ 2 = P := Real.sq_sqrt hd.le
    have hm2 : Real.sqrt (S * k) ^ 2 = S * k := Real.sq_sqrt (by positivity)
    have hVd : V = S / (2 * P) := rfl
    have hVP : V * (2 * P) = S := by rw [hVd]; field_simp
    have hl : lam = β * V / sz ^ 2 := by rw [eq_div_iff (by positivity)]; exact hcons
    have e1 : lam * β * V = (β * V) ^ 2 / sz ^ 2 := by rw [hl]; field_simp
    have hVP2 : V * P = Sig - a * V := by
      have : V * P = a * V + lam * β * V := by rw [hPdef]; ring
      rw [this, e1, hric]; ring
    have hsq : (a * S) ^ 2 = S * k * P * (a + P) ^ 2 := by
      have h5 : (a * S) ^ 2 = (Real.sqrt (S * k) * s0 * (a + s0 ^ 2)) ^ 2 := by rw [hfoc]
      rw [h5, mul_pow, mul_pow, hm2, hs02]
    have hS2 : S = 2 * V * P := by linarith
    have hkey : 2 * a ^ 2 * V ^ 3 = k * Sig ^ 2 := by
      have hPpos : 0 < P := hd
      have h1 : (2 * V * P ^ 2) * (2 * a ^ 2 * V - k * (a + P) ^ 2) = 0 := by
        rw [hS2] at hsq; linear_combination hsq
      have h2 : 2 * a ^ 2 * V - k * (a + P) ^ 2 = 0 :=
        (mul_eq_zero.1 h1).resolve_left (by positivity)
      have h3 : V * (a + P) = Sig := by linear_combination hVP2
      have : 2 * a ^ 2 * V ^ 3 = k * (V * (a + P)) ^ 2 := by linear_combination V ^ 2 * h2
      rw [this, h3]
    have hvlt : vs Sig a sz k f < V := by
      by_contra hn
      push Not at hn
      have h1 : V ^ 3 ≤ vs Sig a sz k f ^ 3 := pow_le_pow_left₀ hVpos.le hn 3
      have h2 : vs Sig a sz k f ^ 3 < vcrit Sig a k ^ 3 := pow_lt_pow_left₀ hlt' hvs0.le (by norm_num)
      have h3 := vcrit_cube2 h
      have ha2 : 0 < 2 * a ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 ha2.le
      have h5 := mul_lt_mul_of_pos_left h2 ha2
      linarith
    -- β V = c(V) ≤ c(v*) = β̄ v*
    have hw : 0 ≤ Sig - 2 * a * V := by
      have : 0 ≤ (β * V) ^ 2 / sz ^ 2 := by positivity
      linarith
    have hc2 := cfun_sq' (Sig := Sig) (a := a) (sz := sz) (V := V) hw
    have hbVc : β * V = cfun Sig a sz V := by
      have h1 : (β * V) ^ 2 = cfun Sig a sz V ^ 2 := by
        rw [hc2]; have h6 := hric; rw [div_eq_iff (by positivity)] at h6; linarith
      exact (pow_left_inj₀ (by positivity) (by unfold cfun; positivity) two_ne_zero).1 h1
    have hcle : cfun Sig a sz V ≤ cfun Sig a sz (vs Sig a sz k f) := by
      unfold cfun
      have hh := mul_pos ha (sub_pos.2 hvlt)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hsz.le
    have h7 : βb * vs Sig a sz k f < βb * V := mul_lt_mul_of_pos_left hvlt hb
    have h8 : β * V < βb * V := by linarith [hbVc, hcle, hbv]
    have h9 : β < βb := lt_of_mul_lt_mul_right h8 hVpos.le
    linarith

end
end Fama.ThmJ.MandateUniq
