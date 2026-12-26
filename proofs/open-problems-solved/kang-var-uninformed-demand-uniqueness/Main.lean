import Mathlib
open MeasureTheory Set Filter Topology
noncomputable section
namespace KangVaR
/-! ## A posterior with a monotone signal of the supply -/
section Posterior
/-- weight of `y` when the prior is normal with variance `v`, and `G y` is seen with noise of
precision `τ` to be `d`; `j` is a further factor -/
def wt (v τ : ℝ) (G j : ℝ → ℝ) (d y : ℝ) : ℝ :=
  Real.exp (-y ^ 2 / (2 * v)) * Real.exp (-τ / 2 * (G y - d) ^ 2) * j y
def mean (v τ : ℝ) (G j : ℝ → ℝ) (d : ℝ) : ℝ := (∫ y, y * wt v τ G j d y) / ∫ y, wt v τ G j d y
def sec (v τ : ℝ) (G j : ℝ → ℝ) (d : ℝ) : ℝ := (∫ y, y ^ 2 * wt v τ G j d y) / ∫ y, wt v τ G j d y

variable {v τ B : ℝ} {G j : ℝ → ℝ}

lemma gauss_int {b : ℝ} (hb : 0 < b) (n : ℕ) : Integrable (fun y : ℝ => |y| ^ n * Real.exp (-b * y ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := n) (by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  refine h.norm.congr (ae_of_all _ fun y => ?_)
  simp [Real.rpow_natCast, abs_mul]

structure Ok (v τ B : ℝ) (G j : ℝ → ℝ) : Prop where
  hv : 0 < v
  hτ : 0 < τ
  hG : Monotone G
  hj : Measurable j
  hj0 : ∀ y, 0 < j y
  hjB : ∀ y, j y ≤ B

lemma wt_pos (h : Ok v τ B G j) (d y : ℝ) : 0 < wt v τ G j d y := by
  have := h.hj0 y; unfold wt; positivity

lemma wt_le (h : Ok v τ B G j) (d y : ℝ) : wt v τ G j d y ≤ B * Real.exp (-(1 / (2 * v)) * y ^ 2) := by
  have h1 : Real.exp (-τ / 2 * (G y - d) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [h.hτ, sq_nonneg (G y - d)])
  have h2 := h.hjB y
  have h3 := (h.hj0 y).le
  have e : Real.exp (-y ^ 2 / (2 * v)) = Real.exp (-(1 / (2 * v)) * y ^ 2) := by congr 1; ring
  unfold wt; rw [e]
  calc _ ≤ Real.exp (-(1 / (2 * v)) * y ^ 2) * 1 * B := by gcongr
    _ = _ := by ring

lemma wt_meas (h : Ok v τ B G j) (d : ℝ) : Measurable (wt v τ G j d) := by
  have := h.hG.measurable; have := h.hj
  unfold wt; fun_prop

lemma pow_dom (h : Ok v τ B G j) (n : ℕ) (d y : ℝ) :
    ‖y ^ n * wt v τ G j d y‖ ≤ B * (|y| ^ n * Real.exp (-(1 / (2 * v)) * y ^ 2)) := by
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (wt_pos h d y).le, Real.norm_eq_abs]
  calc _ ≤ |y| ^ n * (B * Real.exp (-(1 / (2 * v)) * y ^ 2)) := by gcongr; exact wt_le h d y
    _ = _ := by ring

lemma pow_dom_int (h : Ok v τ B G j) (n : ℕ) :
    Integrable (fun y : ℝ => B * (|y| ^ n * Real.exp (-(1 / (2 * v)) * y ^ 2))) :=
  (gauss_int (by have := h.hv; positivity) n).const_mul B

lemma pow_int (h : Ok v τ B G j) (n : ℕ) (d : ℝ) : Integrable (fun y => y ^ n * wt v τ G j d y) :=
  (pow_dom_int h n).mono' ((measurable_id.pow_const n).mul (wt_meas h d)).aestronglyMeasurable
    (ae_of_all _ fun y => pow_dom h n d y)

lemma pow_cont (h : Ok v τ B G j) (n : ℕ) : Continuous fun d => ∫ y, y ^ n * wt v τ G j d y :=
  continuous_of_dominated (fun d => (pow_int h n d).aestronglyMeasurable)
    (fun d => ae_of_all _ fun y => pow_dom h n d y) (pow_dom_int h n)
    (ae_of_all _ fun y => by unfold wt; fun_prop)

lemma int0 (h : Ok v τ B G j) (d : ℝ) : Integrable (wt v τ G j d) := by simpa using pow_int h 0 d
lemma int1 (h : Ok v τ B G j) (d : ℝ) : Integrable (fun y => y * wt v τ G j d y) := by
  simpa using pow_int h 1 d

lemma Z_pos (h : Ok v τ B G j) (d : ℝ) : 0 < ∫ y, wt v τ G j d y := by
  refine (integral_pos_iff_support_of_nonneg (fun y => (wt_pos h d y).le) (int0 h d)).2 ?_
  have : Function.support (wt v τ G j d) = univ := by ext y; simp [(wt_pos h d y).ne']
  rw [this]; simp

lemma mean_cont (h : Ok v τ B G j) : Continuous (mean v τ G j) := by
  have h0 := pow_cont h 0; have h1 := pow_cont h 1
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  exact h1.div h0 fun d => (Z_pos h d).ne'

lemma sec_cont (h : Ok v τ B G j) : Continuous (sec v τ G j) := by
  have h0 := pow_cont h 0
  simp only [pow_zero, one_mul] at h0
  exact (pow_cont h 2).div h0 fun d => (Z_pos h d).ne'

lemma var_nonneg (h : Ok v τ B G j) (d : ℝ) : 0 ≤ sec v τ G j d - mean v τ G j d ^ 2 := by
  set m := mean v τ G j d with hm
  set Z := ∫ y, wt v τ G j d y with hZ
  have hZp : 0 < Z := Z_pos h d
  have e1 : ∫ y, y * wt v τ G j d y = m * Z := by rw [hm, mean, div_mul_cancel₀ _ hZp.ne']
  have e2 : ∫ y, y ^ 2 * wt v τ G j d y = sec v τ G j d * Z := by
    rw [sec, div_mul_cancel₀ _ hZp.ne']
  have h0 : 0 ≤ ∫ y, (y - m) ^ 2 * wt v τ G j d y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (wt_pos h d y).le
  have e3 : ∫ y, (y - m) ^ 2 * wt v τ G j d y = (sec v τ G j d - m ^ 2) * Z := by
    have : ∀ y, (y - m) ^ 2 * wt v τ G j d y =
        (y ^ 2 * wt v τ G j d y - 2 * m * (y * wt v τ G j d y)) + m ^ 2 * wt v τ G j d y := by
      intro y; ring
    simp_rw [this]
    have i2 := pow_int h 2 d
    have i1 := (int1 h d).const_mul (2 * m)
    have s1 := integral_add (i2.sub i1) ((int0 h d).const_mul (m ^ 2))
    simp only [Pi.sub_apply] at s1
    rw [s1, integral_sub i2 i1, integral_const_mul, integral_const_mul, e1, e2, ← hZ]; ring
  rw [e3] at h0
  exact nonneg_of_mul_nonneg_left h0 hZp

/-- more supply absorbed by the informed is good news -/
lemma mean_mono (h : Ok v τ B G j) : Monotone (mean v τ G j) := by
  intro a b hab
  set m := mean v τ G j a with hm
  have hZa := Z_pos h a; have hZb := Z_pos h b
  let ψ : ℝ → ℝ := fun y => Real.exp (τ * (b - a) * G y)
  let K : ℝ := Real.exp (-τ / 2 * (b ^ 2 - a ^ 2))
  have hK : 0 < K := Real.exp_pos _
  have e : ∀ y, wt v τ G j b y = K * (ψ y * wt v τ G j a y) := by
    intro y
    have : Real.exp (-τ / 2 * (G y - b) ^ 2) = K * ψ y * Real.exp (-τ / 2 * (G y - a) ^ 2) := by
      simp only [K, ψ]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    unfold wt; rw [this]; ring
  have hψ : Monotone ψ := fun x y hxy => Real.exp_le_exp.2 (by
    have := h.hG hxy
    have h2 : 0 ≤ τ * (b - a) := mul_nonneg h.hτ.le (by linarith)
    gcongr)
  have e1 : ∫ y, y * wt v τ G j a y = m * ∫ y, wt v τ G j a y := by
    rw [hm, mean, div_mul_cancel₀ _ hZa.ne']
  have z0 : ∫ y, (y - m) * wt v τ G j a y = 0 := by
    have : ∀ y, (y - m) * wt v τ G j a y = y * wt v τ G j a y - m * wt v τ G j a y := fun y => by ring
    simp_rw [this]
    rw [integral_sub (int1 h a) ((int0 h a).const_mul m), integral_const_mul, e1, sub_self]
  have ia : Integrable fun y => (y - m) * wt v τ G j a y := by
    refine ((int1 h a).sub ((int0 h a).const_mul m)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have ib : Integrable fun y => (y - m) * wt v τ G j b y := by
    refine ((int1 h b).sub ((int0 h b).const_mul m)).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have key : 0 ≤ ∫ y, (y - m) * wt v τ G j b y := by
    calc 0 = ∫ y, K * ψ m * ((y - m) * wt v τ G j a y) := by rw [integral_const_mul, z0, mul_zero]
      _ ≤ _ := by
        refine integral_mono (ia.const_mul _) ib fun y => ?_
        show K * ψ m * ((y - m) * wt v τ G j a y) ≤ (y - m) * wt v τ G j b y
        rw [e]
        have hp : 0 ≤ (y - m) * (ψ y - ψ m) := by
          rcases le_total m y with hy | hy
          · exact mul_nonneg (by linarith) (by linarith [hψ hy])
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hψ hy])
        have := mul_nonneg (mul_nonneg hK.le (wt_pos h a y).le) hp
        nlinarith
  have e2 : ∫ y, (y - m) * wt v τ G j b y = (∫ y, y * wt v τ G j b y) - m * ∫ y, wt v τ G j b y := by
    have : ∀ y, (y - m) * wt v τ G j b y = y * wt v τ G j b y - m * wt v τ G j b y := fun y => by ring
    simp_rw [this]
    rw [integral_sub (int1 h b) ((int0 h b).const_mul m), integral_const_mul]
  rw [e2] at key
  rw [mean, le_div_iff₀ hZb]; linarith

/-- `(E - P)/V` as a function of the supply `d` that the informed absorb -/
def ratio (v τ : ℝ) (G j : ℝ → ℝ) (V0 P d : ℝ) : ℝ :=
  (mean v τ G j d - P) / (V0 + (sec v τ G j d - mean v τ G j d ^ 2))

/-- the mean supply at which the informed absorb `d` in the mean -/
def supply (v τ : ℝ) (G j : ℝ → ℝ) (V0 P a d : ℝ) : ℝ := d + a * ratio v τ G j V0 P d

variable {V0 P a : ℝ}

lemma ratio_cont (h : Ok v τ B G j) (hV : 0 < V0) : Continuous (ratio v τ G j V0 P) := by
  have := mean_cont h; have := sec_cont h
  exact ((mean_cont h).sub continuous_const).div (by fun_prop)
    fun d => by have := var_nonneg h d; positivity

lemma supply_cont (h : Ok v τ B G j) (hV : 0 < V0) : Continuous (supply v τ G j V0 P a) :=
  continuous_id.add (continuous_const.mul (ratio_cont h hV))

lemma supply_low (h : Ok v τ B G j) (hV : 0 < V0) (ha : 0 ≤ a) (e m : ℝ) :
    ∃ d < e, supply v τ G j V0 P a d < m := by
  set K := a * (|mean v τ G j e - P| / V0) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min e (m - K) - 1, by have := min_le_left e (m - K); linarith, ?_⟩
  set d := min e (m - K) - 1 with hd
  have hde : d ≤ e := by have := min_le_left e (m - K); linarith
  have hr : ratio v τ G j V0 P d ≤ |mean v τ G j e - P| / V0 := by
    have hv := var_nonneg h d
    have h1 : mean v τ G j d - P ≤ |mean v τ G j e - P| :=
      (sub_le_sub_right (mean_mono h hde) P).trans (le_abs_self _)
    unfold ratio
    calc _ ≤ |mean v τ G j e - P| / (V0 + (sec v τ G j d - mean v τ G j d ^ 2)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have : a * ratio v τ G j V0 P d ≤ K := mul_le_mul_of_nonneg_left hr ha
  have := min_le_right e (m - K)
  unfold supply; linarith

lemma supply_high (h : Ok v τ B G j) (hV : 0 < V0) (ha : 0 ≤ a) (e m : ℝ) :
    ∃ d > e, m < supply v τ G j V0 P a d := by
  set K := a * (|mean v τ G j e - P| / V0) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max e (m + K) + 1, by have := le_max_left e (m + K); linarith, ?_⟩
  set d := max e (m + K) + 1 with hd
  have hde : e ≤ d := by have := le_max_left e (m + K); linarith
  have hr : -(|mean v τ G j e - P| / V0) ≤ ratio v τ G j V0 P d := by
    have hv := var_nonneg h d
    have h1 : -|mean v τ G j e - P| ≤ mean v τ G j d - P :=
      (neg_abs_le _).trans (sub_le_sub_right (mean_mono h hde) P)
    unfold ratio
    calc _ ≤ -(|mean v τ G j e - P| / (V0 + (sec v τ G j d - mean v τ G j d ^ 2))) := by
          apply neg_le_neg; gcongr; linarith
      _ = -|mean v τ G j e - P| / (V0 + (sec v τ G j d - mean v τ G j d ^ 2)) := by rw [neg_div]
      _ ≤ _ := by gcongr
  have : -K ≤ a * ratio v τ G j V0 P d := by
    have := mul_le_mul_of_nonneg_left hr ha; rw [hK]; linarith
  have := le_max_right e (m + K)
  unfold supply; linarith

/-- where the supply falls, three values of `d` belong to one mean supply -/
lemma three (h : Ok v τ B G j) (hV : 0 < V0) (ha : 0 ≤ a) {d1 d2 m : ℝ} (h12 : d1 < d2)
    (h1 : m < supply v τ G j V0 P a d1) (h2 : supply v τ G j V0 P a d2 < m) :
    ∃ x y z, x < y ∧ y < z ∧ supply v τ G j V0 P a x = m ∧ supply v τ G j V0 P a y = m ∧
      supply v τ G j V0 P a z = m := by
  have hc := supply_cont (P := P) (a := a) h hV
  obtain ⟨d0, h0, h0'⟩ := supply_low (P := P) h hV ha d1 m
  obtain ⟨d3, h3, h3'⟩ := supply_high (P := P) h hV ha d2 m
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo h0.le hc.continuousOn ⟨h0', h1⟩
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' h12.le hc.continuousOn ⟨h2, h1⟩
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo (le_of_lt h3) hc.continuousOn ⟨h2, h3'⟩
  exact ⟨x, y, z, hx.2.trans hy.1, hy.2.trans hz.1, ex, ey, ez⟩

/-- injective means strictly increasing -/
lemma inj_iff (h : Ok v τ B G j) (hV : 0 < V0) (ha : 0 ≤ a) :
    Function.Injective (supply v τ G j V0 P a) ↔ StrictMono (supply v τ G j V0 P a) := by
  refine ⟨fun hi => ?_, fun hs => hs.injective⟩
  intro d1 d2 h12
  by_contra hc
  have hlt : supply v τ G j V0 P a d2 < supply v τ G j V0 P a d1 :=
    lt_of_le_of_ne (not_lt.1 hc) fun e => h12.ne (hi e).symm
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  obtain ⟨x, y, z, hxy, -, ex, ey, -⟩ := three h hV ha h12 hm2 hm1
  exact hxy.ne (hi (ex.trans ey.symm))
end Posterior
/-! ## Kang's economy -/

/-- The informed side of the economy. `c = -Φ⁻¹(q) > 0` is the normal quantile of the value-at-risk
limit; `hq` is the standing assumption `ρ_I [Φ⁻¹(q)]² > 4 α`. -/
structure Economy where
  ρI : ℝ
  τd : ℝ
  τε : ℝ
  τm : ℝ
  α : ℝ
  c : ℝ
  wF : ℝ
  wV : ℝ
  wU : ℝ
  hρI : 0 < ρI
  hτd : 0 < τd
  hτε : 0 < τε
  hτm : 0 < τm
  hα : 0 < α
  hc : 0 < c
  hwF : 0 < wF
  hwV : 0 < wV
  hwU : 0 < wU
  hw : wF + wV + wU = 1
  hq : 4 * α < ρI * c ^ 2

namespace Economy
variable (p : Economy)
def T : ℝ := p.τε + p.τd
/-- slope of the unconstrained demand in `E[d|s] - P` -/
def k : ℝ := p.ρI * p.T
def ul : ℝ := (p.c / √p.T - √(p.c ^ 2 / p.T - 4 * p.α / (p.ρI * p.T))) / 2
def uh : ℝ := (p.c / √p.T + √(p.c ^ 2 / p.T - 4 * p.α / (p.ρI * p.T))) / 2
def βl : ℝ := p.α / (-p.ul + p.c / √p.T) ^ 2
def βh : ℝ := p.α / (-p.uh + p.c / √p.T) ^ 2
def gl : ℝ := p.k * p.ul
def gh : ℝ := p.k * p.uh
def um : ℝ := ((p.gh - p.gl) - (p.βh * p.uh - p.βl * p.ul)) / (p.βl - p.βh)

/-- demand of the investors with the value-at-risk limit, Lemma 2.1, as a function of `z = E[d|s] - P` -/
def xIV (z : ℝ) : ℝ :=
  if z < -p.uh then p.k * z
  else if z < -p.um then p.βh * (z + p.uh) - p.gh
  else if z < -p.ul then p.βl * (z + p.ul) - p.gl
  else if z < p.ul then p.k * z
  else if z < p.um then p.βl * (z - p.ul) + p.gl
  else if z < p.uh then p.βh * (z - p.uh) + p.gh
  else p.k * z

/-- slope of `xIV` -/
def sIV (z : ℝ) : ℝ :=
  if z < -p.uh then p.k
  else if z < -p.um then p.βh
  else if z < -p.ul then p.βl
  else if z < p.ul then p.k
  else if z < p.um then p.βl
  else if z < p.uh then p.βh
  else p.k

/-- demand of all informed investors, and its slope (which is `1/a_m^r` times a constant) -/
def D (z : ℝ) : ℝ := p.wF * (p.k * z) + p.wV * p.xIV z
def S (z : ℝ) : ℝ := p.wF * p.k + p.wV * p.sIV z

/-- prior variance of `y = E[d|s] = τε/(τε+τd) s` -/
def vy : ℝ := p.τε / (p.τd * p.T)

/-- Weight of `y = E[d|s]` for an uninformed investor who sees the price `P` and takes the uninformed
to hold `x` in total: prior times the likelihood of the supply `D(y - P) + wU x`. With `e = 0` these
are the weights `π_r` as printed in Proposition 2.3; with `e = 1` the density of the price given the
signal carries its Jacobian, the slope of the informed demand. -/
def weight (e : ℕ) (m P x y : ℝ) : ℝ :=
  Real.exp (-y ^ 2 / (2 * p.vy)) * Real.exp (-p.τm / 2 * (p.D (y - P) + p.wU * x - m) ^ 2) *
    p.S (y - P) ^ e
def EU (e : ℕ) (m P x : ℝ) : ℝ := (∫ y, y * p.weight e m P x y) / ∫ y, p.weight e m P x y
def VU (e : ℕ) (m P x : ℝ) : ℝ := 1 / p.T +
  ((∫ y, y ^ 2 * p.weight e m P x y) / (∫ y, p.weight e m P x y) - p.EU e m P x ^ 2)

/-- `x` solves Kang's equation `x = f(P, x)`, `f(P, x) = ρ_U (E_U - P) / V_U`; `m` is the mean supply. -/
def Solves (e : ℕ) (ρU m P x : ℝ) : Prop := x = ρU * (p.EU e m P x - P) / p.VU e m P x

lemma T_pos : 0 < p.T := add_pos p.hτε p.hτd
lemma k_pos : 0 < p.k := mul_pos p.hρI p.T_pos
lemma vy_pos : 0 < p.vy := div_pos p.hτε (mul_pos p.hτd p.T_pos)

lemma u_facts : 0 < p.ul ∧ p.ul < p.uh ∧ p.ul + p.uh = p.c / √p.T ∧ p.ul * p.uh * p.k = p.α := by
  have hT := p.T_pos; have hρ := p.hρI; have hα := p.hα; have hc := p.hc
  have hs : 0 < √p.T := Real.sqrt_pos.2 hT
  have hs2 : √p.T ^ 2 = p.T := Real.sq_sqrt hT.le
  set r := √(p.c ^ 2 / p.T - 4 * p.α / (p.ρI * p.T)) with hr
  have hd : 0 < p.c ^ 2 / p.T - 4 * p.α / (p.ρI * p.T) := by
    have : p.c ^ 2 / p.T - 4 * p.α / (p.ρI * p.T) = (p.ρI * p.c ^ 2 - 4 * p.α) / (p.ρI * p.T) := by
      field_simp
    rw [this]; exact div_pos (by linarith [p.hq]) (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 hd
  have hr2 : r ^ 2 = p.c ^ 2 / p.T - 4 * p.α / (p.ρI * p.T) := Real.sq_sqrt hd.le
  have ha : 0 < p.c / √p.T := by positivity
  have ha2 : (p.c / √p.T) ^ 2 = p.c ^ 2 / p.T := by rw [div_pow, hs2]
  have hlt : r < p.c / √p.T := by
    have : r ^ 2 < (p.c / √p.T) ^ 2 := by
      rw [hr2, ha2]; have : 0 < 4 * p.α / (p.ρI * p.T) := by positivity
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 ha.le this
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ul; rw [← hr]; linarith
  · unfold ul uh; rw [← hr]; linarith
  · unfold ul uh; ring
  · have : p.ul * p.uh = p.α / (p.ρI * p.T) := by
      unfold ul uh; rw [← hr]
      have : (p.c / √p.T - r) / 2 * ((p.c / √p.T + r) / 2) = ((p.c / √p.T) ^ 2 - r ^ 2) / 4 := by ring
      rw [this, ha2, hr2]; ring
    rw [this, k]; field_simp

lemma β_facts : p.βl = p.k * p.ul / p.uh ∧ p.βh = p.k * p.uh / p.ul := by
  obtain ⟨h1, h2, h3, h4⟩ := p.u_facts
  have h5 : 0 < p.uh := h1.trans h2
  constructor
  · unfold βl
    rw [show -p.ul + p.c / √p.T = p.uh by linarith, ← h4]; field_simp
  · unfold βh
    rw [show -p.uh + p.c / √p.T = p.ul by linarith, ← h4]; field_simp

lemma um_eq : p.um = (p.uh ^ 2 + p.ul ^ 2) / (p.uh + p.ul) := by
  obtain ⟨h1, h2, -, -⟩ := p.u_facts
  obtain ⟨hl, hh⟩ := p.β_facts
  have h5 : 0 < p.uh := h1.trans h2
  have hk := p.k_pos
  have hne : p.k * p.ul / p.uh - p.k * p.uh / p.ul ≠ 0 := by
    have : p.k * p.ul / p.uh - p.k * p.uh / p.ul = -(p.k * (p.uh - p.ul) * (p.uh + p.ul)) / (p.uh * p.ul) := by
      field_simp; ring
    rw [this]
    have : 0 < p.k * (p.uh - p.ul) * (p.uh + p.ul) := by
      have := sub_pos.2 h2; positivity
    exact div_ne_zero (neg_ne_zero.2 this.ne') (by positivity)
  unfold um gl gh
  rw [hl, hh, div_eq_div_iff hne (by positivity)]
  field_simp; ring

lemma um_facts : p.ul < p.um ∧ p.um < p.uh ∧
    p.βl * (p.um - p.ul) + p.gl = p.βh * (p.um - p.uh) + p.gh := by
  obtain ⟨h1, h2, -, -⟩ := p.u_facts
  obtain ⟨hl, hh⟩ := p.β_facts
  have h5 : 0 < p.uh := h1.trans h2
  refine ⟨?_, ?_, ?_⟩
  · rw [um_eq, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [um_eq, div_lt_iff₀ (by positivity)]; nlinarith
  · rw [um_eq, hl, hh, gl, gh]; field_simp; ring

lemma β_pos : 0 < p.βl ∧ 0 < p.βh := by
  obtain ⟨h1, h2, -, -⟩ := p.u_facts
  obtain ⟨hl, hh⟩ := p.β_facts
  have h5 : 0 < p.uh := h1.trans h2
  have := p.k_pos
  rw [hl, hh]; constructor <;> positivity

lemma glue {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) {c : ℝ} (h : f c ≤ g c) :
    Monotone fun z => if z < c then f z else g z := by
  intro a b hab
  show (if a < c then f a else g a) ≤ if b < c then f b else g b
  split_ifs with h1 h2 h2
  · exact hf hab
  · exact (hf h1.le).trans (h.trans (hg (not_lt.1 h2)))
  · exact absurd (hab.trans_lt h2) h1
  · exact hg hab

lemma line {a b c : ℝ} (ha : 0 ≤ a) : Monotone fun z : ℝ => a * (z - b) + c := fun x y h => by
  show a * (x - b) + c ≤ a * (y - b) + c
  gcongr

lemma xIV_mono : Monotone p.xIV := by
  obtain ⟨h1, h2, -, -⟩ := p.u_facts
  obtain ⟨m1, m2, m3⟩ := p.um_facts
  obtain ⟨b1, b2⟩ := p.β_pos
  have hk : Monotone fun z : ℝ => p.k * z := fun x y h => mul_le_mul_of_nonneg_left h p.k_pos.le
  have l1 : Monotone fun z : ℝ => p.βh * (z + p.uh) - p.gh := fun x y h => by
    show p.βh * (x + p.uh) - p.gh ≤ p.βh * (y + p.uh) - p.gh
    have := b2.le; gcongr
  have l2 : Monotone fun z : ℝ => p.βl * (z + p.ul) - p.gl := fun x y h => by
    show p.βl * (x + p.ul) - p.gl ≤ p.βl * (y + p.ul) - p.gl
    have := b1.le; gcongr
  unfold xIV
  refine glue hk (glue l1 (glue l2 (glue hk (glue (line b1.le) (glue (line b2.le) hk ?_) ?_) ?_) ?_) ?_) ?_
  · simp [gh]
  · simp only [m2, if_true]; exact m3.le
  · simp only [m1, if_true]; simp [gl]
  · simp only [show -p.ul < p.ul by linarith, if_true]; simp [gl]
  · simp only [show -p.um < -p.ul by linarith, if_true]; linarith
  · simp only [show -p.uh < -p.um by linarith, if_true]; simp [gh]

lemma D_mono : Monotone p.D := fun x y h => by
  have h1 := p.xIV_mono h
  have := p.hwF.le; have := p.hwV.le; have := p.k_pos.le
  unfold D; gcongr

lemma S_facts : Measurable p.S ∧ (∀ z, 0 < p.S z) ∧
    ∀ z, p.S z ≤ p.wF * p.k + p.wV * (p.k + p.βl + p.βh) := by
  obtain ⟨b1, b2⟩ := p.β_pos
  have hk := p.k_pos; have h1 := p.hwF; have h2 := p.hwV
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · unfold S sIV
    refine measurable_const.add (measurable_const.mul ?_)
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · have : 0 < p.sIV z := by unfold sIV; split_ifs <;> assumption
    unfold S; positivity
  · have : p.sIV z ≤ p.k + p.βl + p.βh := by unfold sIV; split_ifs <;> linarith
    unfold S; gcongr

lemma ok (e : ℕ) (P : ℝ) : Ok p.vy p.τm ((p.wF * p.k + p.wV * (p.k + p.βl + p.βh)) ^ e)
    (fun y => p.D (y - P)) (fun y => p.S (y - P) ^ e) := by
  obtain ⟨s1, s2, s3⟩ := p.S_facts
  exact ⟨p.vy_pos, p.hτm, fun x y h => p.D_mono (by linarith),
    (s1.comp (measurable_id.sub_const P)).pow_const e, fun y => pow_pos (s2 _) e,
    fun y => pow_le_pow_left₀ (s2 _).le (s3 _) e⟩

/-- the mean supply at which the informed hold `d` in the mean and the uninformed answer optimally -/
def supplyAt (e : ℕ) (ρU P d : ℝ) : ℝ :=
  supply p.vy p.τm (fun y => p.D (y - P)) (fun y => p.S (y - P) ^ e) (1 / p.T) P (p.wU * ρU) d

lemma solves_iff (e : ℕ) (ρU m P x : ℝ) :
    p.Solves e ρU m P x ↔ p.supplyAt e ρU P (m - p.wU * x) = m := by
  have hw : ∀ y, p.weight e m P x y =
      wt p.vy p.τm (fun y => p.D (y - P)) (fun y => p.S (y - P) ^ e) (m - p.wU * x) y := by
    intro y; unfold weight wt; congr 3; ring
  have hU := p.hwU
  unfold Solves supplyAt supply ratio VU EU mean sec
  simp only [hw]
  constructor
  · intro h
    have h' := congrArg (fun t => p.wU * t) h
    linear_combination -h'
  · intro h
    refine mul_left_cancel₀ hU.ne' ?_
    linear_combination -h

/-- **Uniqueness, a necessary and sufficient condition.** At the price `P`, Kang's equation has one and
only one solution for every mean supply if and only if `supplyAt` is strictly increasing. -/
theorem unique_iff (e : ℕ) {ρU : ℝ} (hρ : 0 < ρU) (P : ℝ) :
    (∀ m, ∃! x, p.Solves e ρU m P x) ↔ StrictMono (p.supplyAt e ρU P) := by
  have hV : 0 < 1 / p.T := by have := p.T_pos; positivity
  have ha : 0 ≤ p.wU * ρU := (mul_pos p.hwU hρ).le
  have hU := p.hwU
  have hok := p.ok e P
  have hii : Function.Injective (p.supplyAt e ρU P) ↔ StrictMono (p.supplyAt e ρU P) :=
    inj_iff hok hV ha
  rw [← hii]
  constructor
  · intro h d d' hd
    obtain ⟨x, -, hx⟩ := h (p.supplyAt e ρU P d)
    have a1 := hx ((p.supplyAt e ρU P d - d) / p.wU) ((p.solves_iff e ρU _ P _).2 (by
      rw [mul_div_cancel₀ _ hU.ne', sub_sub_cancel]))
    have a2 := hx ((p.supplyAt e ρU P d - d') / p.wU) ((p.solves_iff e ρU _ P _).2 (by
      rw [mul_div_cancel₀ _ hU.ne', sub_sub_cancel]; exact hd.symm))
    have := (div_left_inj' hU.ne').1 (a1.trans a2.symm)
    linarith
  · intro hi m
    have hc := supply_cont (P := P) (a := p.wU * ρU) hok hV
    obtain ⟨d0, -, h0⟩ := supply_low (P := P) hok hV ha 0 m
    obtain ⟨d1, -, h1⟩ := supply_high (P := P) hok hV ha 0 m
    obtain ⟨d, hd⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨d0, h0.le⟩ ⟨d1, h1.le⟩
    refine ⟨(m - d) / p.wU, (p.solves_iff e ρU _ P _).2 (by
      rw [mul_div_cancel₀ _ hU.ne', sub_sub_cancel]; exact hd), fun x hx => ?_⟩
    have := hi (((p.solves_iff e ρU _ P _).1 hx).trans hd.symm)
    rw [eq_div_iff hU.ne']; linarith

/-- **The condition is a threshold in the risk tolerance of the uninformed.** -/
theorem unique_of_le (e : ℕ) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') (P : ℝ)
    (h : ∀ m, ∃! x, p.Solves e ρ' m P x) : ∀ m, ∃! x, p.Solves e ρ m P x := by
  rw [p.unique_iff e (hρ.trans_le hle)] at h
  rw [p.unique_iff e hρ]
  intro d d' hd
  have h1 := h hd
  unfold supplyAt supply at *
  set r := ratio p.vy p.τm (fun y => p.D (y - P)) (fun y => p.S (y - P) ^ e) (1 / p.T) P d
  set r' := ratio p.vy p.τm (fun y => p.D (y - P)) (fun y => p.S (y - P) ^ e) (1 / p.T) P d'
  have hU := p.hwU
  rcases le_total r r' with hr | hr
  · have := mul_le_mul_of_nonneg_left hr (mul_pos hU hρ).le
    linarith
  · have : p.wU * ρ * (r - r') ≤ p.wU * ρ' * (r - r') := by
      have := sub_nonneg.2 hr; gcongr
    linarith
end Economy
/-! ## An economy with three solutions -/

def pdf (v : NNReal) : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 v

lemma pdf_mom (v : NNReal) (hv : v ≠ 0) : (∫ y, pdf v y) = 1 ∧ (∫ y, y * pdf v y) = 0 ∧
    (∫ y, y ^ 2 * pdf v y) = v := by
  have hm : ∀ f : ℝ → ℝ, ∫ y, f y ∂(ProbabilityTheory.gaussianReal 0 v) = ∫ y, f y * pdf v y := by
    intro f
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
    congr 1; ext y; simp [pdf, mul_comm]
  refine ⟨ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv, ?_, ?_⟩
  · rw [← hm fun y => y]; exact ProbabilityTheory.integral_id_gaussianReal
  · rw [← hm fun y => y ^ 2]
    have h := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v)
    rw [ProbabilityTheory.variance_of_integral_eq_zero measurable_id.aemeasurable
      ProbabilityTheory.integral_id_gaussianReal] at h
    simpa using h

/-- limits of mean and variance when the centred weights converge to a normal density -/
lemma limits {W : ℕ → ℝ → ℝ} (hW : ∀ n, Measurable (W n)) {c R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    {A b : ℝ} (hA : 0 < A) (hb : 0 < b) (v : NNReal) (hv : v ≠ 0)
    (hd : ∀ n η, ‖W n (c n + η) * R n‖ ≤ Real.exp (-b * η ^ 2))
    (hl : ∀ η, Tendsto (fun n => W n (c n + η) * R n) atTop (𝓝 (A * pdf v η))) :
    Tendsto (fun n => (∫ y, y * W n y) / (∫ y, W n y) - c n) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ y, y ^ 2 * W n y) / (∫ y, W n y) - ((∫ y, y * W n y) / ∫ y, W n y) ^ 2)
      atTop (𝓝 v) := by
  let N : ℕ → ℕ → ℝ := fun i n => ∫ η, η ^ i * (W n (c n + η) * R n)
  have hmeas : ∀ i n, Measurable fun η => η ^ i * (W n (c n + η) * R n) := fun i n => by
    have := hW n; fun_prop
  have hdom : ∀ i n η, ‖η ^ i * (W n (c n + η) * R n)‖ ≤ |η| ^ i * Real.exp (-b * η ^ 2) := by
    intro i n η
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    gcongr; exact hd n η
  have hint : ∀ i n, Integrable fun η => η ^ i * (W n (c n + η) * R n) := fun i n =>
    (gauss_int hb i).mono' (hmeas i n).aestronglyMeasurable (ae_of_all _ (hdom i n))
  have hN : ∀ i, Tendsto (N i) atTop (𝓝 (∫ η, η ^ i * (A * pdf v η))) := fun i =>
    tendsto_integral_of_dominated_convergence _ (fun n => (hmeas i n).aestronglyMeasurable)
      (gauss_int hb i) (fun n => ae_of_all _ (hdom i n)) (ae_of_all _ fun η => (hl η).const_mul _)
  obtain ⟨m0, m1, m2⟩ := pdf_mom v hv
  have l0 : Tendsto (N 0) atTop (𝓝 A) := by
    have := hN 0; simp only [pow_zero, one_mul] at this
    rwa [integral_const_mul, m0, mul_one] at this
  have l1 : Tendsto (N 1) atTop (𝓝 0) := by
    have := hN 1; simp only [pow_one] at this
    have e : ∀ η, η * (A * pdf v η) = A * (η * pdf v η) := fun η => by ring
    simp_rw [e] at this
    rwa [integral_const_mul, m1, mul_zero] at this
  have l2 : Tendsto (N 2) atTop (𝓝 (A * v)) := by
    have := hN 2
    have e : ∀ η, η ^ 2 * (A * pdf v η) = A * (η ^ 2 * pdf v η) := fun η => by ring
    simp_rw [e] at this
    rwa [integral_const_mul, m2] at this
  -- back to the weights
  have i0 : ∀ n, ∫ y, W n y = N 0 n / R n := by
    intro n
    have : N 0 n = (∫ η, W n (c n + η)) * R n := by simp only [N, pow_zero, one_mul]; rw [integral_mul_const]
    rw [this, integral_add_left_eq_self (fun y => W n y), mul_div_cancel_right₀ _ (hR n).ne']
  have i1 : ∀ n, ∫ y, y * W n y = (N 1 n + c n * N 0 n) / R n := by
    intro n
    rw [← integral_add_left_eq_self (fun y => y * W n y) (c n), eq_div_iff (hR n).ne',
      ← integral_mul_const, ← integral_const_mul, ← integral_add (hint 1 n) ((hint 0 n).const_mul _)]
    congr 1; ext η; ring
  have i2 : ∀ n, ∫ y, y ^ 2 * W n y = (N 2 n + (2 * c n * N 1 n + c n ^ 2 * N 0 n)) / R n := by
    intro n
    rw [← integral_add_left_eq_self (fun y => y ^ 2 * W n y) (c n), eq_div_iff (hR n).ne',
      ← integral_mul_const, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint 1 n).const_mul _) ((hint 0 n).const_mul _)]
    have s := integral_add (hint 2 n) (((hint 1 n).const_mul (2 * c n)).add ((hint 0 n).const_mul (c n ^ 2)))
    simp only [Pi.add_apply] at s
    refine Eq.trans ?_ s
    congr 1; ext η; ring
  have ev : ∀ᶠ n in atTop, N 0 n ≠ 0 := (l0.eventually_const_lt hA).mono fun n h => ne_of_gt h
  constructor
  · have t : Tendsto (fun n => N 1 n / N 0 n) atTop (𝓝 0) := by
      have := l1.div l0 hA.ne'
      rwa [zero_div] at this
    refine t.congr' ?_
    filter_upwards [ev] with n hn
    have := (hR n).ne'
    rw [i0, i1]; field_simp; ring
  · have t : Tendsto (fun n => N 2 n / N 0 n - (N 1 n / N 0 n) ^ 2) atTop (𝓝 v) := by
      have := (l2.div l0 hA.ne').sub ((l1.div l0 hA.ne').pow 2)
      rwa [mul_div_cancel_left₀ _ hA.ne', zero_div, zero_pow two_ne_zero, sub_zero] at this
    refine t.congr' ?_
    filter_upwards [ev] with n hn
    have := (hR n).ne'
    rw [i0, i1, i2]; field_simp; ring

/-- the economy of the example: `ρ_I = 1`, `τ_d = τ_ε = 1/2`, `τ_m = 1`, equal masses, `α = 2L²`,
`-Φ⁻¹(q) = 3L` -/
def ex (L : ℝ) (hL : 0 < L) : Economy where
  ρI := 1
  τd := 1/2
  τε := 1/2
  τm := 1
  α := 2 * L ^ 2
  c := 3 * L
  wF := 1/3
  wV := 1/3
  wU := 1/3
  hρI := by norm_num
  hτd := by norm_num
  hτε := by norm_num
  hτm := by norm_num
  hα := by positivity
  hc := by positivity
  hwF := by norm_num
  hwV := by norm_num
  hwU := by norm_num
  hw := by norm_num
  hq := by nlinarith [sq_pos_of_pos hL]

lemma ex_facts (L : ℝ) (hL : 0 < L) : (ex L hL).T = 1 ∧ (ex L hL).k = 1 ∧ (ex L hL).vy = 1 ∧
    (ex L hL).ul = L ∧ (ex L hL).uh = 2 * L ∧ (ex L hL).um = 5 * L / 3 ∧ (ex L hL).βl = 1/2 ∧
    (ex L hL).βh = 2 := by
  have hT : (ex L hL).T = 1 := by simp only [Economy.T, ex]; norm_num
  have hk : (ex L hL).k = 1 := by rw [Economy.k, hT]; simp only [ex]; norm_num
  have hr : √((ex L hL).c ^ 2 / (ex L hL).T - 4 * (ex L hL).α / ((ex L hL).ρI * (ex L hL).T)) = L := by
    rw [hT]
    simp only [ex]
    rw [show (3 * L) ^ 2 / 1 - 4 * (2 * L ^ 2) / (1 * 1) = L ^ 2 by ring, Real.sqrt_sq hL.le]
  have hl : (ex L hL).ul = L := by
    rw [Economy.ul, hr, hT, Real.sqrt_one]; simp only [ex]; ring
  have hh : (ex L hL).uh = 2 * L := by
    rw [Economy.uh, hr, hT, Real.sqrt_one]; simp only [ex]; ring
  obtain ⟨b1, b2⟩ := (ex L hL).β_facts
  refine ⟨hT, hk, ?_, hl, hh, ?_, ?_, ?_⟩
  · rw [Economy.vy, hT]; simp only [ex]; norm_num
  · rw [Economy.um_eq, hl, hh]; field_simp; ring
  · rw [b1, hk, hl, hh]; field_simp
  · rw [b2, hk, hl, hh]; field_simp

lemma ex_D (L : ℝ) (hL : 0 < L) : (∀ y, 0 ≤ y → (ex L hL).D (y + 2 * L) = 4 * L / 3 + 2 / 3 * y) ∧
    (∀ y, -(L / 3) ≤ y → y < 0 → (ex L hL).D (y + 2 * L) = 4 * L / 3 + y) := by
  obtain ⟨-, hk, -, hl, hh, hm, b1, b2⟩ := ex_facts L hL
  constructor
  · intro y hy
    unfold Economy.D Economy.xIV
    rw [hk, hl, hh, hm, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    simp only [ex]; ring
  · intro y hy1 hy2
    unfold Economy.D Economy.xIV Economy.gh
    rw [hk, hl, hh, hm, b2, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    simp only [ex]; ring

lemma ex_S (L : ℝ) (hL : 0 < L) : (∀ y, 0 ≤ y → (ex L hL).S (y + 2 * L) = 2 / 3) ∧
    (∀ y, -(L / 3) ≤ y → y < 0 → (ex L hL).S (y + 2 * L) = 1) ∧ ∀ z, (ex L hL).S z ≤ 1 := by
  obtain ⟨-, hk, -, hl, hh, hm, b1, b2⟩ := ex_facts L hL
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    unfold Economy.S Economy.sIV
    rw [hk, hl, hh, hm, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    simp only [ex]; norm_num
  · intro y hy1 hy2
    unfold Economy.S Economy.sIV
    rw [hk, hl, hh, hm, b2, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
    simp only [ex]; norm_num
  · intro z
    have h1 : (ex L hL).sIV z ≤ 2 := by
      unfold Economy.sIV
      rw [hk, b1, b2]
      split_ifs <;> norm_num
    unfold Economy.S
    rw [hk]
    have e1 : (ex L hL).wF = 1/3 := rfl
    have e2 : (ex L hL).wV = 1/3 := rfl
    rw [e1, e2]; linarith

/-- the size of the example along the sequence -/
def N (n : ℕ) : ℝ := (n : ℝ) + 4
lemma N_ge (n : ℕ) : 4 ≤ N n := by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; unfold N; linarith
lemma N_pos (n : ℕ) : 0 < N n ^ 2 := by have := N_ge n; positivity
lemma N_top : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

abbrev p (n : ℕ) : Economy := ex (N n ^ 2) (N_pos n)
abbrev Pr (n : ℕ) : ℝ := -(2 * N n ^ 2)

/-- the weights of the example around the kink -/
lemma w_eq (e n : ℕ) (d y : ℝ) :
    wt (p n).vy (p n).τm (fun y => (p n).D (y - Pr n)) (fun y => (p n).S (y - Pr n) ^ e) d y =
      Real.exp (-y ^ 2 / 2 - ((p n).D (y + 2 * N n ^ 2) - d) ^ 2 / 2) *
        (p n).S (y + 2 * N n ^ 2) ^ e := by
  obtain ⟨-, -, hv, -⟩ := ex_facts _ (N_pos n)
  have hτ : (p n).τm = 1 := rfl
  unfold wt
  rw [hv, hτ, ← Real.exp_add]
  simp only [Pr, sub_neg_eq_add]
  congr 2; ring

lemma S_pow_le (e n : ℕ) (z : ℝ) : 0 < (p n).S z ^ e ∧ (p n).S z ^ e ≤ 1 :=
  ⟨pow_pos ((p n).S_facts.2.1 z) e, pow_le_one₀ ((p n).S_facts.2.1 z).le ((ex_S _ (N_pos n)).2.2 z)⟩

lemma w_meas (e n : ℕ) (d : ℝ) : Measurable
    (wt (p n).vy (p n).τm (fun y => (p n).D (y - Pr n)) (fun y => (p n).S (y - Pr n) ^ e) d) :=
  wt_meas ((p n).ok e (Pr n)) d

lemma pdf_eq' (v : NNReal) (hv : 0 < (v:ℝ)) (y : ℝ) :
    Real.exp (-(1 / (2 * v)) * y ^ 2) = √(2 * Real.pi * v) * pdf v y := by
  have : √(2 * Real.pi * v) ≠ 0 := by positivity
  rw [pdf, ProbabilityTheory.gaussianPDFReal, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  congr 1; ring

/-- supply far below the kink: posterior variance tends to 1/2 -/
lemma low (e : ℕ) :
    Tendsto (fun n => mean (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 - N n) - -(N n / 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => sec (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 - N n) - mean (p n).vy (p n).τm
      (fun y => (p n).D (y - Pr n)) (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 - N n) ^ 2)
      atTop (𝓝 ((1/2 : NNReal) : ℝ)) := by
  have hvp : 0 < (((1/2 : NNReal)) : ℝ) := by norm_num
  refine limits (W := fun n => wt (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 - N n)) (fun n => w_meas e n _)
    (c := fun n => -(N n / 2)) (R := fun n => Real.exp (N n ^ 2 / 4)) (fun n => Real.exp_pos _)
    (A := √(2 * Real.pi * (1/2 : NNReal))) (b := 1/8) (by positivity) (by norm_num) (1/2)
    (by norm_num) ?_ ?_
  · intro n η
    have hN := N_ge n
    obtain ⟨s1, s2⟩ := S_pow_le e n (-(N n / 2) + η + 2 * N n ^ 2)
    rw [w_eq, Real.norm_of_nonneg (by positivity), mul_right_comm, ← Real.exp_add]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le s2).trans (Real.exp_le_exp.2 ?_)
    set y := -(N n / 2) + η with hy
    have hη : η = y + N n / 2 := by rw [hy]; ring
    rw [hη]
    rcases le_or_gt 0 y with h0 | h0
    · rw [(ex_D _ (N_pos n)).1 y h0]
      nlinarith [mul_nonneg h0 (by linarith : 0 ≤ N n), sq_nonneg y, sq_nonneg (N n)]
    · rcases le_or_gt (-(N n ^ 2 / 3)) y with h1 | h1
      · rw [(ex_D _ (N_pos n)).2 y h1 h0]
        nlinarith [sq_nonneg (y + N n / 2)]
      · have h2 : 4 * N n / 3 ≤ -y := by nlinarith
        have h3 : (4 * N n / 3) ^ 2 ≤ y ^ 2 := by
          rw [← neg_sq y]; exact pow_le_pow_left₀ (by positivity) h2 2
        nlinarith [sq_nonneg ((p n).D (y + 2 * N n ^ 2) - (4 * N n ^ 2 / 3 - N n)),
          sq_nonneg (y - N n / 2)]
  · intro η
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [N_top.eventually_ge_atTop (2 * |η| + 6)] with n hn
    have a1 := abs_nonneg η; have a2 := le_abs_self η; have a3 := neg_abs_le η
    have h0 : -(N n / 2) + η < 0 := by linarith
    have h1 : -(N n ^ 2 / 3) ≤ -(N n / 2) + η := by nlinarith
    rw [w_eq, (ex_D _ (N_pos n)).2 _ h1 h0, (ex_S _ (N_pos n)).2.1 _ h1 h0, one_pow, mul_one,
      ← Real.exp_add, ← pdf_eq' _ hvp]
    congr 1; push_cast; ring

/-- supply far above the kink: posterior variance tends to 9/13 -/
lemma high (e : ℕ) :
    Tendsto (fun n => mean (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 + N n) - 6 * N n / 13) atTop (𝓝 0) ∧
    Tendsto (fun n => sec (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 + N n) - mean (p n).vy (p n).τm
      (fun y => (p n).D (y - Pr n)) (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 + N n) ^ 2)
      atTop (𝓝 ((9/13 : NNReal) : ℝ)) := by
  have hvp : 0 < (((9/13 : NNReal)) : ℝ) := by norm_num
  refine limits (W := fun n => wt (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) (4 * N n ^ 2 / 3 + N n)) (fun n => w_meas e n _)
    (c := fun n => 6 * N n / 13) (R := fun n => Real.exp (9 * N n ^ 2 / 26)) (fun n => Real.exp_pos _)
    (A := (2/3) ^ e * √(2 * Real.pi * (9/13 : NNReal))) (b := 1/8) (by positivity) (by norm_num) (9/13)
    (by norm_num) ?_ ?_
  · intro n η
    have hN := N_ge n
    obtain ⟨s1, s2⟩ := S_pow_le e n (6 * N n / 13 + η + 2 * N n ^ 2)
    rw [w_eq, Real.norm_of_nonneg (by positivity), mul_right_comm, ← Real.exp_add]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le s2).trans (Real.exp_le_exp.2 ?_)
    set y := 6 * N n / 13 + η with hy
    have hη : η = y - 6 * N n / 13 := by rw [hy]; ring
    rw [hη]
    rcases le_or_gt 0 y with h0 | h0
    · rw [(ex_D _ (N_pos n)).1 y h0]
      nlinarith [sq_nonneg (y - 6 * N n / 13)]
    · rcases le_or_gt (-(N n ^ 2 / 3)) y with h1 | h1
      · rw [(ex_D _ (N_pos n)).2 y h1 h0]
        nlinarith [mul_nonneg (by linarith : 0 ≤ -y) (by linarith : 0 ≤ N n), sq_nonneg y,
          sq_nonneg (N n)]
      · have h2 : 4 * N n / 3 ≤ -y := by nlinarith
        have h3 : (4 * N n / 3) ^ 2 ≤ y ^ 2 := by
          rw [← neg_sq y]; exact pow_le_pow_left₀ (by positivity) h2 2
        nlinarith [sq_nonneg ((p n).D (y + 2 * N n ^ 2) - (4 * N n ^ 2 / 3 + N n)),
          sq_nonneg (y + 6 * N n / 13)]
  · intro η
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [N_top.eventually_ge_atTop (3 * |η| + 6)] with n hn
    have a1 := abs_nonneg η; have a2 := le_abs_self η; have a3 := neg_abs_le η
    have h0 : 0 ≤ 6 * N n / 13 + η := by linarith
    rw [w_eq, (ex_D _ (N_pos n)).1 _ h0, (ex_S _ (N_pos n)).1 _ h0, mul_right_comm,
      ← Real.exp_add, mul_assoc, ← pdf_eq' _ hvp, mul_comm]
    congr 2; push_cast; ring

/-- **Uniqueness fails.** There is an economy with Kang's assumptions, a price and a level `ρ₀` such
that for every risk tolerance `ρ_U ≥ ρ₀` of the uninformed there is a mean supply at which the
equation `x = f(P, x)` has three different solutions; with the weights as printed (`e = 0`) and with
the Jacobian of the price (`e = 1`). -/
theorem three_solutions (e : ℕ) : ∃ (p : Economy) (P ρ₀ : ℝ), 0 < ρ₀ ∧ ∀ ρU ≥ ρ₀, ∃ m x y z,
    x < y ∧ y < z ∧ p.Solves e ρU m P x ∧ p.Solves e ρU m P y ∧ p.Solves e ρU m P z := by
  let r1 : ℕ → ℝ := fun n => ratio (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) 1 (Pr n) (4 * N n ^ 2 / 3 - N n)
  let r2 : ℕ → ℝ := fun n => ratio (p n).vy (p n).τm (fun y => (p n).D (y - Pr n))
      (fun y => (p n).S (y - Pr n) ^ e) 1 (Pr n) (4 * N n ^ 2 / 3 + N n)
  obtain ⟨a1, a2⟩ := low e
  obtain ⟨b1, b2⟩ := high e
  have hi : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) := N_top.inv_tendsto_atTop
  have hNe : ∀ n, N n ≠ 0 := fun n => by have := N_ge n; positivity
  have t1 : Tendsto (fun n => r1 n * (N n)⁻¹ ^ 2) atTop (𝓝 (4/3)) := by
    have h := (((a1.mul (hi.pow 2)).sub (hi.div_const 2)).add_const 2).div (a2.const_add 1)
      (by norm_num)
    have e1 : ((0:ℝ) * 0 ^ 2 - 0 / 2 + 2) / (1 + ((1/2 : NNReal) : ℝ)) = 4/3 := by norm_num
    rw [e1] at h
    refine h.congr fun n => ?_
    have := hNe n
    simp only [r1, ratio, Pi.div_apply]
    rw [div_mul_eq_mul_div]
    congr 1; field_simp; ring
  have t2 : Tendsto (fun n => r2 n * (N n)⁻¹ ^ 2) atTop (𝓝 (13/11)) := by
    have h := (((b1.mul (hi.pow 2)).add (hi.mul_const (6/13))).add_const 2).div (b2.const_add 1)
      (by norm_num)
    have e1 : ((0:ℝ) * 0 ^ 2 + 0 * (6/13) + 2) / (1 + ((9/13 : NNReal) : ℝ)) = 13/11 := by norm_num
    rw [e1] at h
    refine h.congr fun n => ?_
    have := hNe n
    simp only [r2, ratio, Pi.div_apply]
    rw [div_mul_eq_mul_div]
    congr 1; field_simp; ring
  obtain ⟨n, hn⟩ := (t2.eventually_lt t1 (by norm_num)).exists
  have hr : r2 n < r1 n := lt_of_mul_lt_mul_right hn (by positivity)
  have hT : (p n).T = 1 := (ex_facts _ (N_pos n)).1
  have hN := N_ge n
  have hg : 0 < r1 n - r2 n := sub_pos.2 hr
  refine ⟨p n, Pr n, 6 * N n / (r1 n - r2 n) + 1, by positivity, fun ρU hρ => ?_⟩
  have hρ0 : 0 < ρU := lt_of_lt_of_le (by positivity) hρ
  have hU : (p n).wU = 1/3 := rfl
  have h2 : 6 * N n < ρU * (r1 n - r2 n) := by
    rw [← div_lt_iff₀ hg]; linarith
  have hs : (p n).supplyAt e ρU (Pr n) (4 * N n ^ 2 / 3 + N n) <
      (p n).supplyAt e ρU (Pr n) (4 * N n ^ 2 / 3 - N n) := by
    unfold Economy.supplyAt supply
    rw [hT, div_one, hU]
    show 4 * N n ^ 2 / 3 + N n + 1/3 * ρU * r2 n < 4 * N n ^ 2 / 3 - N n + 1/3 * ρU * r1 n
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_between hs
  have hV : 0 < 1 / (p n).T := by rw [hT]; norm_num
  obtain ⟨x, y, z, hxy, hyz, ex, ey, ez⟩ := three ((p n).ok e (Pr n)) hV
    (mul_pos (p n).hwU hρ0).le (by linarith : 4 * N n ^ 2 / 3 - N n < 4 * N n ^ 2 / 3 + N n) hm2 hm1
  have hw := (p n).hwU
  have back : ∀ d, (p n).supplyAt e ρU (Pr n) d = m → (p n).Solves e ρU m (Pr n) ((m - d) / (p n).wU) :=
    fun d hd => ((p n).solves_iff e ρU _ _ _).2 (by
      rw [mul_div_cancel₀ _ hw.ne', sub_sub_cancel]; exact hd)
  exact ⟨m, (m - z) / (p n).wU, (m - y) / (p n).wU, (m - x) / (p n).wU, by gcongr, by gcongr,
    back z ez, back y ey, back x ex⟩
end KangVaR
#print axioms KangVaR.Economy.unique_iff
#print axioms KangVaR.Economy.unique_of_le
#print axioms KangVaR.three_solutions
