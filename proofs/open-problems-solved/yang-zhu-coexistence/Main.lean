import Mathlib
open Real
namespace BackRunning

/-! ## The model of Yang and Zhu (2020), Sections 1-2: equations for a linear equilibrium

`S = Σ₀`, `U = σ_u²`, `V = σ_U²`, `E = σ_ε²` are variances, `I` the number of fundamental investors,
`J` the number of back-runners. -/
structure Market where
  S : ℝ
  U : ℝ
  V : ℝ
  E : ℝ
  I : ℕ
  J : ℕ
  hS : 0 < S
  hU : 0 < U
  hV : 0 < V
  hE : 0 ≤ E
  hI : 1 ≤ I
  hJ : 1 ≤ J

/-- the unknowns `β₁, β₂, β_x, δ, λ₁, λ₂` and `z = σ_z²` -/
@[ext] structure Coef where
  b1 : ℝ
  b2 : ℝ
  bx : ℝ
  d : ℝ
  l1 : ℝ
  l2 : ℝ
  z : ℝ

namespace Market
variable (M : Market) (c : Coef)

/-- β₁² Σ₀ + I σ_z² -/
noncomputable def X : ℝ := c.b1^2 * M.S + M.I * c.z
/-- β₁² ((I-1)/I) Σ₀ + (I-1) σ_z² + σ_u² -/
noncomputable def Y : ℝ := c.b1^2 * ((M.I - 1)/M.I) * M.S + (M.I - 1) * c.z + M.U
/-- β₂ - β_x β₁ + δ J β₁ -/
noncomputable def Q : ℝ := c.b2 - c.bx * c.b1 + c.d * M.J * c.b1
/-- the bracket that stands in (24)-(27) -/
noncomputable def K : ℝ := c.bx * (M.Y c / (M.X c + M.U)) + c.b2 * (c.b1 * (1/M.I) * M.S / (M.X c + M.U))

def Eq15 : Prop := c.l1 = c.b1 * M.S / (M.X c + M.U)
def Eq16 : Prop := c.l2 =
  (M.Q c * M.S - c.b1 * M.S * (M.Q c * c.b1 * M.S + (c.d * M.J - c.bx) * M.I * c.z) / (M.X c + M.U)) /
  (M.Q c^2 * M.S + (c.d * M.J - c.bx)^2 * M.I * c.z + c.d^2 * M.J * M.E + M.V
    - (M.Q c * c.b1 * M.S + (c.d * M.J - c.bx) * M.I * c.z)^2 / (M.X c + M.U))
/-- (18), second-order condition of period 2 -/
def Soc18 : Prop := 0 < c.l2
/-- (19); the last factor σ_ε⁻²/(X⁻¹ + σ_ε⁻² + σ_u⁻²) is written 1/(1 + σ_ε²(X⁻¹ + σ_u⁻²)), which also covers σ_ε = 0 -/
def Eq19 : Prop := c.d = 1/2 * (1/c.l2 * (c.b1 * M.S / M.X c) - (c.b2 * (c.b1 * M.S / M.X c) - c.bx) - (M.J - 1) * c.d)
  * (1 / (1 + M.E * (1/M.X c + 1/M.U)))
def Eq21 : Prop := c.b2 = 1/(2 * c.l2)
def Eq22 : Prop := c.bx = 1/2 * (1/c.l2 * (c.b1 * ((M.I - 1)/M.I) * M.S / M.Y c)
  + (M.I - 1) * ((-c.b2 * c.b1 * (M.S/M.I) + c.bx * (c.b1^2 * (M.S/M.I) + c.z)) / M.Y c) + M.J * c.d * (M.U / M.Y c))
def Eq24 : Prop := c.l1 - c.l2 * M.K c^2 = 0
def Eq25 : Prop := 1 - 2 * c.l2 * c.b2 * M.K c = 0
def Eq26 : Prop := c.b1 = (1 - 2 * c.l2 * c.b2 * M.K c) / (2 * (c.l1 - c.l2 * M.K c^2))
def Soc27 : Prop := 0 < c.l1 - c.l2 * M.K c^2

/-- linear mixed strategy equilibrium, p. 1495: σ_z > 0, (15), (16), (19), (21), (22), (24), (25) and (18) -/
structure IsMixed : Prop where
  hz : 0 < c.z
  e15 : M.Eq15 c
  e16 : M.Eq16 c
  e19 : M.Eq19 c
  e21 : Eq21 c
  e22 : M.Eq22 c
  e24 : M.Eq24 c
  e25 : M.Eq25 c
  s18 : Soc18 c
/-- linear pure strategy equilibrium, p. 1495: σ_z = 0, (15), (16), (19), (21), (22), (26) and (18), (27) -/
structure IsPure : Prop where
  hz : c.z = 0
  e15 : M.Eq15 c
  e16 : M.Eq16 c
  e19 : M.Eq19 c
  e21 : Eq21 c
  e22 : M.Eq22 c
  e26 : M.Eq26 c
  s18 : Soc18 c
  s27 : M.Soc27 c
end Market

/-! ## The function R and its monotonicity; `t = σ_ε²/σ_u²` -/
def m (t k : ℝ) : ℝ := 2*t + k + 2*k*t
def D (J t k : ℝ) : ℝ := 2 * m t k + J*k
def N (J t k : ℝ) : ℝ := m t k^2 + J*k*(k + t + k*t)
noncomputable def R (J t k : ℝ) : ℝ := (1-k)^2*(1+k)*D J t k^2*N J t k / (k*(J + D J t k)^2*m t k^2)

lemma log_deriv_neg {J t k : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (hk : 0 < k) (hk1 : k < 1) (h : J*(1-k) ≤ 2*m t k) :
    -2/(1-k) + 1/(1+k) - 1/k + 2*((2+4*t+J)/D J t k) - 2*((2+4*t+J)/(J+D J t k))
      + (2*m t k*(1+2*t) + J*(k+t+k*t) + J*k*(1+t))/N J t k - 2*((1+2*t)/m t k) < 0 := by
  have hm : 0 < m t k := by unfold m; positivity
  have hD : 0 < D J t k := by unfold D; positivity
  have hN : 0 < N J t k := by unfold N; positivity
  have h1 : 0 < 1 - k := by linarith
  have a1 : 2*((2+4*t+J)/D J t k) - 2*((2+4*t+J)/(J+D J t k)) ≤ 1/k - 2*t*(1-k)/(k*m t k) := by
    have e1 : 2*((2+4*t+J)/D J t k) - 2*((2+4*t+J)/(J+D J t k)) = 2*J*(2+4*t+J)/(D J t k*(J+D J t k)) := by
      field_simp; ring
    have e2 : 1/k - 2*t*(1-k)/(k*m t k) = (1+4*t)/m t k := by
      field_simp; unfold m; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) hm]
    obtain ⟨e, he, h0⟩ : ∃ e, 0 ≤ e ∧ J*(1-k) = 2*m t k - e := ⟨2*m t k - J*(1-k), by linarith, by ring⟩
    have hDe : D J t k = J + e := by unfold D; linarith
    have hJ' : (2+4*t+J)*k = J + e - 4*t := by rw [← hDe]; unfold D m; ring
    rw [hDe]
    refine le_of_mul_le_mul_right ?_ hk
    have : 2*J*(2+4*t+J)*m t k*k = 2*J*m t k*(J+e-4*t) := by rw [← hJ']; ring
    rw [this]
    have hmk : (1+4*t)*k = m t k - 2*t*(1-k) := by unfold m; ring
    have : (1+4*t)*((J+e)*(J+(J+e)))*k = (m t k - 2*t*(1-k))*((J+e)*(J+(J+e))) := by rw [← hmk]; ring
    rw [this]
    have key : (m t k - 2*t*(1-k))*((J+e)*(J+(J+e))) - 2*J*m t k*(J+e-4*t)
        = m t k*(e*(J+e)) + 2*t*(4*J*m t k - (1-k)*((J+e)*(2*J+e))) := by ring
    have k2 : 4*J*m t k = 2*J*(J*(1-k)) + 2*J*e := by rw [h0]; ring
    have k3 : m t k = (J*(1-k)+e)/2 := by linarith
    have mt : 2*t*(1+k) ≤ m t k := by unfold m; nlinarith
    have : 0 ≤ m t k*(e*(J+e)) + 2*t*(4*J*m t k - (1-k)*((J+e)*(2*J+e))) := by
      have s1 : 4*J*m t k - (1-k)*((J+e)*(2*J+e)) = e*(2*J - (1-k)*(3*J+e)) := by rw [k2]; ring
      rw [s1]
      have s2 : 2*t*(1+k)*(e*(J+e)) ≤ m t k*(e*(J+e)) := mul_le_mul_of_nonneg_right mt (by positivity)
      have s3 : 0 ≤ 2*t*e*((1+k)*(J+e) + 2*J - (1-k)*(3*J+e)) := by
        have : (1+k)*(J+e) + 2*J - (1-k)*(3*J+e) = 4*k*J + 2*k*e := by ring
        rw [this]; positivity
      nlinarith
    linarith
  have a2 : (2*m t k*(1+2*t) + J*(k+t+k*t) + J*k*(1+t))/N J t k - 2*((1+2*t)/m t k) ≤ 2*t*(m t k+2*k)/(m t k*(m t k+k^2)) := by
    have e1 : (2*m t k*(1+2*t) + J*(k+t+k*t) + J*k*(1+t))/N J t k - 2*((1+2*t)/m t k) = J*t*(m t k+2*k)/(m t k*N J t k) := by
      field_simp; unfold N m; ring
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : J*(m t k + k^2) ≤ 2*N J t k := by
      have : 2*N J t k - J*(m t k+k^2) = m t k*(2*m t k - J*(1-k)) := by unfold N m; ring
      nlinarith [mul_nonneg hm.le (sub_nonneg.mpr h)]
    have h3 := mul_le_mul_of_nonneg_left this (show 0 ≤ t*(m t k+2*k)*m t k by positivity)
    nlinarith
  have a3 : 2*t*(m t k+2*k)/(m t k*(m t k+k^2)) - 2*t*(1-k)/(k*m t k) < 2/(1-k) - 1/(1+k) := by
    have e1 : 2*t*(m t k+2*k)/(m t k*(m t k+k^2)) - 2*t*(1-k)/(k*m t k)
        = 2*t*(k*(m t k+2*k) - (1-k)*(m t k+k^2))/(k*m t k*(m t k+k^2)) := by field_simp
    have e2 : 2/(1-k) - 1/(1+k) = (1+3*k)/((1-k)*(1+k)) := by field_simp; ring
    rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)]
    have mt : 2*t*(1+k) = m t k - k := by unfold m; ring
    have mk : k ≤ m t k := by unfold m; nlinarith [mul_nonneg hk.le ht]
    generalize m t k = w at *
    have l1 : 2*t*(k*(w+2*k) - (1-k)*(w+k^2))*((1-k)*(1+k)) = (w-k)*((1-k)*(2*k*w+k^2+k^3-w)) := by rw [← mt]; ring
    rw [l1]
    have pos : 0 < (1+3*k)*(k*(w+k^2)) := by positivity
    have d : (1-k)*(2*k*w+k^2+k^3-w) < (1+3*k)*(k*(w+k^2)) := by
      have : (1+3*k)*(k*(w+k^2)) - (1-k)*(2*k*w+k^2+k^3-w) = (w-k)*(5*k^2-2*k+1) + k*(1-3*k+6*k^2+4*k^3) := by ring
      have q1 : 0 < 5*k^2-2*k+1 := by nlinarith [sq_nonneg (k-1/5)]
      have q2 : 0 < 1-3*k+6*k^2+4*k^3 := by nlinarith [sq_nonneg (4*k-1), pow_pos hk 3]
      nlinarith [mul_nonneg (sub_nonneg.mpr mk) q1.le, mul_pos hk q2]
    have wk : w - k < w := by linarith
    nlinarith [mul_le_mul_of_nonneg_left d.le (sub_nonneg.mpr mk), mul_lt_mul_of_pos_right wk pos]
  have e0 : -2/(1-k) = -(2/(1-k)) := by ring
  rw [e0]; linarith

lemma R_pos {J t k : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (hk : 0 < k) (hk1 : k < 1) : 0 < R J t k := by
  have hm : 0 < m t k := by unfold m; positivity
  have hD : 0 < D J t k := by unfold D; positivity
  have hN : 0 < N J t k := by unfold N; positivity
  have h1 : 0 < 1 - k := by linarith
  unfold R; positivity

noncomputable def ρ (J t k : ℝ) : ℝ := 2*log (1-k) + log (1+k) - log k + 2*log (D J t k) - 2*log (J+D J t k) + log (N J t k) - 2*log (m t k)

lemma ρ_eq {J t k : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (hk : 0 < k) (hk1 : k < 1) : log (R J t k) = ρ J t k := by
  have hm : 0 < m t k := by unfold m; positivity
  have hD : 0 < D J t k := by unfold D; positivity
  have hN : 0 < N J t k := by unfold N; positivity
  have h1 : 0 < 1 - k := by linarith
  have h2 : 0 < J + D J t k := by positivity
  unfold R ρ
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) hN.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_mul hk.ne' (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  push_cast; ring

lemma ρ_deriv {J t k : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (hk : 0 < k) (hk1 : k < 1) :
    HasDerivAt (ρ J t) (-2/(1-k) + 1/(1+k) - 1/k + 2*((2+4*t+J)/D J t k) - 2*((2+4*t+J)/(J+D J t k))
      + (2*m t k*(1+2*t) + J*(k+t+k*t) + J*k*(1+t))/N J t k - 2*((1+2*t)/m t k)) k := by
  have hm : 0 < m t k := by unfold m; positivity
  have hD : 0 < D J t k := by unfold D; positivity
  have hN : 0 < N J t k := by unfold N; positivity
  have h1 : 0 < 1 - k := by linarith
  have i := hasDerivAt_id k
  have dm : HasDerivAt (m t) (1+2*t) k := by
    exact HasDerivAt.congr_deriv (f := m t) ((i.const_add (2*t)).add ((i.const_mul 2).mul_const t)) (by ring)
  have dD : HasDerivAt (D J t) (2+4*t+J) k := by
    exact HasDerivAt.congr_deriv (f := D J t) ((dm.const_mul 2).add (i.const_mul J)) (by ring)
  have dN : HasDerivAt (N J t) (2*m t k*(1+2*t) + J*(k+t+k*t) + J*k*(1+t)) k := by
    exact HasDerivAt.congr_deriv (f := N J t) ((dm.pow 2).add ((i.const_mul J).mul ((i.add_const t).add (i.mul_const t))))
      (by simp; ring)
  have d1 := ((i.const_sub 1).log h1.ne').const_mul 2
  have d2 := (i.const_add 1).log (by simp; positivity)
  have d3 := i.log hk.ne'
  have d4 := (dD.log hD.ne').const_mul 2
  have d5 := ((dD.const_add J).log (by positivity)).const_mul 2
  have d6 := dN.log hN.ne'
  have d7 := (dm.log hm.ne').const_mul 2
  exact HasDerivAt.congr_deriv (f := ρ J t) ((((((d1.add d2).sub d3).add d4).sub d5).add d6).sub d7) (by simp; ring)

/-- R is strictly decreasing where the second-order condition allows. -/
lemma R_anti {J t a b : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (ha : 0 < a) (hab : a < b) (hb : b < 1) (h : J*(1-a) ≤ 2*m t a) :
    R J t b < R J t a := by
  have : StrictAntiOn (ρ J t) (Set.Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) (fun k hk => ?_) (fun k hk => ?_)
    · exact (ρ_deriv hJ ht (ha.trans_le hk.1) (hk.2.trans_lt hb)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hk
      have k0 := ha.trans hk.1; have k1 := hk.2.trans hb
      rw [(ρ_deriv hJ ht k0 k1).deriv]
      refine log_deriv_neg hJ ht k0 k1 ?_
      have : m t a ≤ m t k := by unfold m; nlinarith [hk.1, mul_le_mul_of_nonneg_right hk.1.le ht]
      nlinarith [mul_lt_mul_of_pos_left hk.1 hJ]
  have h2 := this (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  rw [← ρ_eq hJ ht ha (hab.trans hb), ← ρ_eq hJ ht (ha.trans hab) hb] at h2
  exact (log_lt_log_iff (R_pos hJ ht (ha.trans hab) hb) (R_pos hJ ht ha (hab.trans hb))).mp h2

/-! ## From the equations to one number `k` -/

lemma price2 {k U b L d J t η p Q : ℝ} (hk : 0 < k) (hU : 0 < U) (hb : b ≠ 0) (hL : 0 < L)
    (hM : Q = (1+J*p)/(2*L)) (hd : d = p/(b*L))
    (h16 : L = (Q*(k*U/b^2) - b*(k*U/b^2)*(Q*b*(k*U/b^2))/(k*U+U)) /
      (Q^2*(k*U/b^2) + d^2*J*(t*U) + η*U - (Q*b*(k*U/b^2))^2/(k*U+U))) :
    η*(b*L)^2/k = (1-J^2*p^2)/(4*(1+k)) - J*t*p^2/k := by
  have a1 : Q*(k*U/b^2) - b*(k*U/b^2)*(Q*b*(k*U/b^2))/(k*U+U) = Q*(k*U/b^2)/(1+k) := by field_simp; ring
  have a2 : Q^2*(k*U/b^2) + d^2*J*(t*U) + η*U - (Q*b*(k*U/b^2))^2/(k*U+U) = Q^2*(k*U/b^2)/(1+k) + d^2*J*(t*U) + η*U := by
    field_simp; ring
  rw [a1, a2] at h16
  have hden : Q^2*(k*U/b^2)/(1+k) + d^2*J*(t*U) + η*U ≠ 0 := by
    intro H; rw [H, div_zero] at h16; exact hL.ne' h16
  rw [eq_div_iff hden, hM, hd] at h16
  have h : L*(((1+J*p)/(2*L))^2*(k*U/b^2)/(1+k) + (p/(b*L))^2*J*(t*U) + η*U)*(L*b^2/(U*k))
      = (1+J*p)/(2*L)*(k*U/b^2)/(1+k)*(L*b^2/(U*k)) := by rw [h16]
  have l : L*(((1+J*p)/(2*L))^2*(k*U/b^2)/(1+k) + (p/(b*L))^2*J*(t*U) + η*U)*(L*b^2/(U*k))
      = (1+J*p)^2/(4*(1+k)) + J*t*p^2/k + η*(b*L)^2/k := by field_simp; ring
  have r : (1+J*p)/(2*L)*(k*U/b^2)/(1+k)*(L*b^2/(U*k)) = (1+J*p)/(2*(1+k)) := by field_simp
  rw [l, r] at h
  have e : (1-J^2*p^2)/(4*(1+k)) = (1+J*p)/(2*(1+k)) - (1+J*p)^2/(4*(1+k)) := by field_simp; ring
  rw [e]; linarith

lemma pure_core {k U b L bx d b2 l1 J t η : ℝ} (hk : 0 < k) (hU : 0 < U) (hb : b ≠ 0) (hL : 0 < L) (hJ : 0 < J) (ht : 0 ≤ t)
    (h15 : l1 = b*(k*U/b^2)/(k*U+U))
    (h16 : L = ((b2-bx*b+d*J*b)*(k*U/b^2) - b*(k*U/b^2)*((b2-bx*b+d*J*b)*b*(k*U/b^2))/(k*U+U)) /
      ((b2-bx*b+d*J*b)^2*(k*U/b^2) + d^2*J*(t*U) + η*U - ((b2-bx*b+d*J*b)*b*(k*U/b^2))^2/(k*U+U)))
    (h19 : d = 1/2*(1/L*(b*(k*U/b^2)/(k*U)) - (b2*(b*(k*U/b^2)/(k*U)) - bx) - (J-1)*d)*(1/(1+t*U*(1/(k*U)+1/U))))
    (h21 : b2 = 1/(2*L)) (h22 : bx = J*d/2)
    (h26 : b = (1 - 2*L*b2*(bx*(U/(k*U+U)) + b2*(b*(k*U/b^2)/(k*U+U)))) /
      (2*(l1 - L*(bx*(U/(k*U+U)) + b2*(b*(k*U/b^2)/(k*U+U)))^2)))
    (h27 : 0 < l1 - L*(bx*(U/(k*U+U)) + b2*(b*(k*U/b^2)/(k*U+U)))^2) :
    0 < b ∧ k < 1 ∧ J*(1-k) < 2*m t k ∧ η = R J t k ∧
      2*(b*L)*(1-k) = (J*(k/D J t k)+k)/(1+k)*(1-(J*(k/D J t k)+k)/(1+k))*(1+k) ∧ b*L*d = k/D J t k := by
  have hm : 0 < m t k := by unfold m; positivity
  have hD : 0 < D J t k := by unfold D; positivity
  have k1 : (0:ℝ) < 1+k := by positivity
  have e1 : b*(k*U/b^2)/(k*U) = 1/b := by field_simp
  have e2 : b*(k*U/b^2)/(k*U+U) = k/(b*(1+k)) := by field_simp; ring
  have e3 : U/(k*U+U) = 1/(1+k) := by field_simp; ring
  have e4 : 1+t*U*(1/(k*U)+1/U) = (k+t*(1+k))/k := by field_simp
  rw [e2] at h15
  rw [e1, e4] at h19
  rw [e2, e3] at h26 h27
  -- p = b L δ
  obtain ⟨p, hp⟩ : ∃ p, p = b*L*d := ⟨_, rfl⟩
  have hd : d = p/(b*L) := by rw [hp]; field_simp
  have pD : p*D J t k = k := by
    have hw : (0:ℝ) < k+t*(1+k) := by positivity
    rw [one_div_div, mul_div_assoc', eq_div_iff hw.ne', h21, h22] at h19
    have h : d*(k+t*(1+k))*(4*b*L) = (1/2*(1/L*(1/b) - (1/(2*L)*(1/b) - J*d/2) - (J-1)*d)*k)*(4*b*L) := by rw [h19]
    have h' : (1/2*(1/L*(1/b) - (1/(2*L)*(1/b) - J*d/2) - (J-1)*d)*k)*(4*b*L) = k + (b*L*d)*(2-J)*k := by field_simp; ring
    rw [h'] at h
    rw [hp]; unfold D m
    linear_combination h
  have hpv : p = k/D J t k := by rw [eq_div_iff hD.ne']; exact pD
  have p0 : 0 < p := by rw [hpv]; positivity
  have Jp : J*p < 1 := by
    rw [hpv, ← mul_div_assoc, div_lt_one hD]; unfold D; linarith
  -- q = 2 b L K
  obtain ⟨q, hq⟩ : ∃ q, q = (J*p+k)/(1+k) := ⟨_, rfl⟩
  have hK : bx*(1/(1+k)) + b2*(k/(b*(1+k))) = q/(2*b*L) := by
    rw [h21, h22, hd, hq]; field_simp
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q < 1 := by rw [hq, div_lt_one k1]; linarith
  rw [hK] at h26 h27
  have hl1 := h15
  rw [hl1] at h26 h27
  have f : 2*b*L*(1-k) = q*(1-q)*(1+k) := by
    rw [eq_div_iff (by positivity), h21] at h26
    field_simp at h26
    linear_combination (-1)*h26
  have s : q^2*(1+k) < 4*b*L*k := by
    have : k/(b*(1+k)) - L*(q/(2*b*L))^2 = (4*b*L*k - q^2*(1+k))/(4*b^2*L*(1+k)) := by field_simp; ring
    rw [this, div_pos_iff_of_pos_right (by positivity)] at h27; linarith
  have bL : 0 < b*L := by
    have : 0 < 4*b*L*k := lt_trans (by positivity) s
    by_contra H; nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp H)) hk.le]
  have hb0 : 0 < b := (pos_iff_pos_of_mul_pos bL).mpr hL
  have kk : k < 1 := by
    have : 0 < 2*b*L*(1-k) := by rw [f]; exact mul_pos (mul_pos q0 (by linarith)) k1
    have := (pos_iff_pos_of_mul_pos this).mp (by linarith); linarith
  have qk : q*(1+k) = J*p+k := by rw [hq]; field_simp
  have Jpk : J*p < k := by
    have h1 : q*(1-k) < 2*k*(1-q) := by
      have e : (2*k*(1-q) - q*(1-k))*(q*(1+k)) = (4*b*L*k - q^2*(1+k))*(1-k) := by linear_combination (-2*k)*f
      have : 0 < (2*k*(1-q) - q*(1-k))*(q*(1+k)) := by rw [e]; exact mul_pos (by linarith) (by linarith)
      have := (pos_iff_pos_of_mul_pos this).mpr (by positivity); linarith
    have h2 := mul_lt_mul_of_pos_right h1 k1
    have h3 : (2*k*(1-q))*(1+k) - q*(1-k)*(1+k) = (k-J*p)*(1+k) := by linear_combination (-(1+k))*qk
    have h4 : 0 < (k-J*p)*(1+k) := by linarith
    have := (pos_iff_pos_of_mul_pos h4).mpr k1; linarith
  have JD : J < D J t k := by
    rw [hpv, ← mul_div_assoc, div_lt_iff₀ hD] at Jpk
    exact lt_of_mul_lt_mul_right (by linarith) hk.le
  refine ⟨hb0, kk, by unfold D at JD; linarith, ?_, by rw [← hpv, ← hq]; linear_combination f, by rw [← hp, hpv]⟩
  -- the market maker's second price
  have g : η*(b*L)^2/k = (1-J^2*p^2)/(4*(1+k)) - J*t*p^2/k := by
    exact price2 hk hU hb hL (by rw [h21, h22, hd]; field_simp; ring) hd h16
  have gv : b*L = q*(1-q)*(1+k)/(2*(1-k)) := by rw [eq_div_iff (by linarith)]; linear_combination f
  have q1' : 1 - q = (1-J*p)/(1+k) := by rw [hq]; field_simp; ring
  have h1k : (0:ℝ) < 1-k := by linarith
  have qv : q = k*(J+D J t k)/(D J t k*(1+k)) := by rw [hq, hpv]; field_simp
  have q2 : 1-q = 2*m t k/(D J t k*(1+k)) := by rw [q1', hpv]; field_simp; unfold D; ring
  have g2 : (1-J^2*p^2)/(4*(1+k)) - J*t*p^2/k = N J t k/(D J t k^2*(1+k)) := by
    rw [hpv]; field_simp; unfold N D m; ring
  rw [g2, gv, q2, qv] at g
  unfold R
  have hN : 0 < N J t k := by unfold N; positivity
  have : 0 < J + D J t k := by positivity
  rw [eq_div_iff (by positivity)]
  field_simp at g
  linear_combination g

lemma price2_mixed {k x U b L d J t η Q W : ℝ} (hk : 0 < k) (hx : k < x) (hU : 0 < U) (hb : b ≠ 0) (hL : 0 < L) (hJ : 0 < J)
    (hQ : Q = (1+x)*b*(1+k)/(2*k)) (hW : W = (1+x)/2) (hd : d = (1+x)/J) (hLv : L = k/(b*(1+x)))
    (h16 : L = (Q*(k*U/b^2) - b*(k*U/b^2)*(Q*b*(k*U/b^2) + W*((x-k)*U))/(x*U+U)) /
      (Q^2*(k*U/b^2) + W^2*((x-k)*U) + d^2*J*(t*U) + η*U - (Q*b*(k*U/b^2) + W*((x-k)*U))^2/(x*U+U))) :
    η + t*(1+x)^2/J = (1+x)^2*(1/k-1)/4 := by
  have x0 : 0 < x := hk.trans hx
  have x1 : (0:ℝ) < 1+x := by positivity
  have c1 : Q*b*(k*U/b^2) + W*((x-k)*U) = (1+x)^2*U/2 := by rw [hQ, hW]; field_simp; ring
  have c2 : Q*(k*U/b^2) = (1+x)*(1+k)*U/(2*b) := by rw [hQ]; field_simp
  have c3 : Q^2*(k*U/b^2) = (1+x)^2*(1+k)^2*U/(4*k) := by rw [hQ]; field_simp; ring
  have c4 : b*(k*U/b^2)*((1+x)^2*U/2)/(x*U+U) = k*(1+x)*U/(2*b) := by field_simp; ring
  have c5 : ((1+x)^2*U/2)^2/(x*U+U) = (1+x)^3*U/4 := by field_simp; ring
  have c6 : d^2*J*(t*U) = (1+x)^2/J*t*U := by rw [hd]; field_simp
  rw [c1, c2, c3, c4, c5, c6, hW] at h16
  have n : (1+x)*(1+k)*U/(2*b) - k*(1+x)*U/(2*b) = (1+x)*U/(2*b) := by ring
  rw [n] at h16
  generalize hG : (1+x)^2*(1+k)^2*U/(4*k) + ((1+x)/2)^2*((x-k)*U) + (1+x)^2/J*t*U + η*U - (1+x)^3*U/4 = G at h16
  have hden : G ≠ 0 := by
    intro H; rw [H, div_zero] at h16; exact hL.ne' h16
  rw [eq_div_iff hden, hLv] at h16
  have hG2 : G = (1+x)^2*U/(2*k) := by
    have : k/(b*(1+x))*G*(b*(1+x)/k) = (1+x)*U/(2*b)*(b*(1+x)/k) := by rw [h16]
    have l : k/(b*(1+x))*G*(b*(1+x)/k) = G := by field_simp
    have r : (1+x)*U/(2*b)*(b*(1+x)/k) = (1+x)^2*U/(2*k) := by field_simp
    rw [← l, this, r]
  rw [hG2] at hG
  have e : (η + t*(1+x)^2/J - (1+x)^2*(1/k-1)/4)*U
      = ((1+x)^2*(1+k)^2*U/(4*k) + ((1+x)/2)^2*((x-k)*U) + (1+x)^2/J*t*U + η*U - (1+x)^3*U/4) - (1+x)^2*U/(2*k) := by
    field_simp; ring
  rw [hG, sub_self] at e
  rcases mul_eq_zero.mp e with h | h
  · linarith
  · exact absurd h hU.ne'

lemma mixed_core {k x U b L bx d b2 l1 J t η : ℝ} (hk : 0 < k) (hx : k < x) (hU : 0 < U) (hb : b ≠ 0) (hL : 0 < L) (hJ : 0 < J)
    (ht : 0 ≤ t)
    (h15 : l1 = b*(k*U/b^2)/(x*U+U))
    (h16 : L = ((b2-bx*b+d*J*b)*(k*U/b^2) - b*(k*U/b^2)*((b2-bx*b+d*J*b)*b*(k*U/b^2) + (d*J-bx)*((x-k)*U))/(x*U+U)) /
      ((b2-bx*b+d*J*b)^2*(k*U/b^2) + (d*J-bx)^2*((x-k)*U) + d^2*J*(t*U) + η*U
        - ((b2-bx*b+d*J*b)*b*(k*U/b^2) + (d*J-bx)*((x-k)*U))^2/(x*U+U)))
    (h19 : d = 1/2*(1/L*(b*(k*U/b^2)/(x*U)) - (b2*(b*(k*U/b^2)/(x*U)) - bx) - (J-1)*d)*(1/(1+t*U*(1/(x*U)+1/U))))
    (h21 : b2 = 1/(2*L)) (h22 : bx = J*d/2)
    (h24 : l1 - L*(bx*(U/(x*U+U)) + b2*(b*(k*U/b^2)/(x*U+U)))^2 = 0)
    (h25 : 1 - 2*L*b2*(bx*(U/(x*U+U)) + b2*(b*(k*U/b^2)/(x*U+U))) = 0) :
    0 < b ∧ x*(J+2+4*t) = J - 4*t ∧ J*(1-x) = 2*m t x ∧ b*L*(1+x) = k ∧ R J t x < η ∧ J*d = 1+x ∧ η + t*(1+x)^2/J = (1+x)^2*(1/k-1)/4 := by
  have x0 : 0 < x := hk.trans hx
  have x1 : (0:ℝ) < 1+x := by positivity
  have e1 : b*(k*U/b^2)/(x*U) = k/(b*x) := by field_simp
  have e2 : b*(k*U/b^2)/(x*U+U) = k/(b*(1+x)) := by field_simp; ring
  have e3 : U/(x*U+U) = 1/(1+x) := by field_simp; ring
  have e4 : 1+t*U*(1/(x*U)+1/U) = (x+t*(1+x))/x := by field_simp
  rw [e2] at h15
  rw [e1, e4] at h19
  rw [e2, e3] at h24 h25
  have hB : bx*(1/(1+x)) + b2*(k/(b*(1+x))) = 1 := by
    have : 2*L*b2 = 1 := by rw [h21]; field_simp
    rw [this] at h25; linarith
  rw [hB] at h24
  have bLx : b*L*(1+x) = k := by
    have : L = l1 := by linarith
    rw [this, h15]; field_simp
  have hb0 : 0 < b := by
    have : 0 < b*(L*(1+x)) := by rw [← mul_assoc, bLx]; exact hk
    exact (pos_iff_pos_of_mul_pos this).mpr (by positivity)
  have hLv : L = k/(b*(1+x)) := by rw [eq_div_iff (by positivity)]; linear_combination bLx
  have Jd : J*d = 1+x := by
    rw [h21, h22, hLv] at hB; field_simp at hB; linear_combination hB
  have hd : d = (1+x)/J := by rw [eq_div_iff hJ.ne']; linarith
  have hκ : x*(J+2+4*t) = J - 4*t := by
    have hw : (0:ℝ) < x+t*(1+x) := by positivity
    have bL0 : 2*L*b = 2*k/(1+x) := by rw [eq_div_iff x1.ne']; linear_combination 2*bLx
    have h5 : 1/L*(k/(b*x)) - 1/(2*L)*(k/(b*x)) = (1+x)/(2*x) := by
      have : 1/L*(k/(b*x)) - 1/(2*L)*(k/(b*x)) = k/((2*L*b)*x) := by field_simp; ring
      rw [this, bL0]; field_simp
    rw [one_div_div, mul_div_assoc', eq_div_iff hw.ne', h21, h22] at h19
    have h6 : d*(x+t*(1+x)) = 1/2*((1+x)/(2*x) + J*d/2 - (J-1)*d)*x := by rw [h19, ← h5]; ring
    have h7 : 1/2*((1+x)/(2*x) + J*d/2 - (J-1)*d)*x = (1+x)/4 + (2-J)*d*x/4 := by field_simp; ring
    rw [h7] at h6
    have : (x*(J+2+4*t) - (J - 4*t))*(1+x) = 0 := by rw [← Jd]; linear_combination (4*J)*h6 - J*Jd
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hκ2 : J*(1-x) = 2*m t x := by unfold m; linear_combination (-1)*hκ
  have g := price2_mixed hk hx hU hb hL hJ (by rw [h21, h22, hd, hLv]; field_simp; ring)
    (by rw [h22, hd]; field_simp; ring) hd hLv h16
  have hR : R J t x = (1+x)^2*(1/x-1)/4 - t*(1+x)^2/J := by
    have hm : 0 < m t x := by unfold m; positivity
    have DJ : D J t x = J := by unfold D; linarith
    have x1' : 1 - x = 2*m t x/J := by rw [eq_div_iff hJ.ne']; linarith
    have e : R J t x = (1-x)^2*(1+x)*N J t x/(4*x*m t x^2) := by unfold R; rw [DJ]; field_simp; ring
    rw [e, x1']
    have e2 : (1+x)^2*(1/x-1)/4 = (1+x)^2*(1-x)/(4*x) := by field_simp
    rw [e2, x1']
    have e3 : N J t x*2 = (1+x)*(J*(m t x - 2*t*x)) := by
      unfold N
      unfold m at hκ2 ⊢; linear_combination (-(2*t+x+2*x*t))*hκ2
    field_simp
    linear_combination 2*e3
  refine ⟨hb0, hκ, hκ2, bLx, ?_, Jd, g⟩
  have : 1/x < 1/k := one_div_lt_one_div_of_lt hk hx
  have h3 : (1+x)^2*(1/x-1)/4 < (1+x)^2*(1/k-1)/4 := by
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right this 1) (show 0 < (1+x)^2/4 by positivity)
    linarith
  rw [hR]; linarith

/-! ## Mixed and pure equilibria for one fundamental investor -/
section one
variable {M : Market} {c : Coef}

lemma pure_facts (h1 : M.I = 1) (h : M.IsPure c) :
    ∃ k, k = c.b1^2*M.S/M.U ∧ 0 < c.b1 ∧ 0 < k ∧ k < 1 ∧ M.J*(1-k) < 2*m (M.E/M.U) k ∧ M.V/M.U = R M.J (M.E/M.U) k ∧
      2*(c.b1*c.l2)*(1-k) = (M.J*(k/D M.J (M.E/M.U) k)+k)/(1+k)*(1-(M.J*(k/D M.J (M.E/M.U) k)+k)/(1+k))*(1+k) ∧
      c.b1*c.l2*c.d = k/D M.J (M.E/M.U) k := by
  obtain ⟨hz, e15, e16, e19, e21, e22, e26, s18, s27⟩ := h
  have hS := M.hS; have hU := M.hU
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have hL : 0 < c.l2 := s18
  simp only [Market.Eq15, Market.Eq16, Market.Eq19, Market.Eq21, Market.Eq22, Market.Eq26, Market.Soc27, Market.K, Market.Q, Market.X,
    Market.Y, h1, hz, Nat.cast_one, sub_self, zero_div, mul_zero, zero_mul, add_zero, zero_add, div_one, mul_one, one_mul] at e15 e16 e19 e21 e22 e26 s27
  have hbx : c.bx = M.J*c.d/2 := by rw [e22, div_self hU.ne']; ring
  have hb : c.b1 ≠ 0 := by
    intro H
    rw [e15, H] at s27; simp only [zero_mul, zero_div, zero_sub] at s27
    nlinarith [mul_nonneg hL.le (sq_nonneg (c.bx*(M.U/(0^2*M.S+M.U)) + c.b2*0))]
  have hk : 0 < c.b1^2*M.S/M.U := by positivity
  have r1 : c.b1^2*M.S = (c.b1^2*M.S/M.U)*M.U := by field_simp
  have r2 : M.S = (c.b1^2*M.S/M.U)*M.U/c.b1^2 := by field_simp
  have r3 : M.E = M.E/M.U*M.U := by field_simp
  have r4 : M.V = M.V/M.U*M.U := by field_simp
  have key := pure_core (k := c.b1^2*M.S/M.U) (U := M.U) (b := c.b1) (L := c.l2) (bx := c.bx) (d := c.d) (b2 := c.b2) (l1 := c.l1)
    (J := M.J) (t := M.E/M.U) (η := M.V/M.U) hk hU hb hL hJ (div_nonneg M.hE hU.le)
  rw [← r2, ← r1, ← r3, ← r4] at key
  obtain ⟨a, b, d, e⟩ := key e15 e16 e19 e21 hbx e26 s27
  exact ⟨_, rfl, a, hk, b, d, e⟩

lemma mixed_facts (h1 : M.I = 1) (h : M.IsMixed c) :
    ∃ x, x = (c.b1^2*M.S + c.z)/M.U ∧ 0 < x ∧ 0 < c.b1 ∧ x*(M.J+2+4*(M.E/M.U)) = M.J - 4*(M.E/M.U) ∧ M.J*(1-x) = 2*m (M.E/M.U) x ∧
      R M.J (M.E/M.U) x < M.V/M.U ∧ c.b1*c.l2*(1+x) = c.b1^2*M.S/M.U ∧ M.J*c.d = 1+x ∧
      M.V/M.U + M.E/M.U*(1+x)^2/M.J = (1+x)^2*(1/(c.b1^2*M.S/M.U)-1)/4 := by
  obtain ⟨hz, e15, e16, e19, e21, e22, e24, e25, s18⟩ := h
  have hS := M.hS; have hU := M.hU
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have hL : 0 < c.l2 := s18
  simp only [Market.Eq15, Market.Eq16, Market.Eq19, Market.Eq21, Market.Eq22, Market.Eq24, Market.Eq25, Market.K, Market.Q, Market.X,
    Market.Y, h1, Nat.cast_one, sub_self, zero_div, mul_zero, zero_mul, add_zero, zero_add, div_one, mul_one, one_mul] at e15 e16 e19 e21 e22 e24 e25
  have hbx : c.bx = M.J*c.d/2 := by rw [e22, div_self hU.ne']; ring
  have hb : c.b1 ≠ 0 := by
    intro H
    have l0 : c.l1 = 0 := by rw [e15, H]; simp
    rw [l0] at e24
    have : c.l2*(c.bx*(M.U/(c.b1^2*M.S+c.z+M.U)) + c.b2*(c.b1*M.S/(c.b1^2*M.S+c.z+M.U)))^2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hL.ne'
    rw [pow_eq_zero_iff two_ne_zero] at this
    rw [this] at e25; norm_num at e25
  have hk : 0 < c.b1^2*M.S/M.U := by positivity
  have hx : c.b1^2*M.S/M.U < (c.b1^2*M.S + c.z)/M.U := by gcongr; linarith
  have r1 : c.b1^2*M.S + c.z = ((c.b1^2*M.S + c.z)/M.U)*M.U := by field_simp
  have r2 : M.S = (c.b1^2*M.S/M.U)*M.U/c.b1^2 := by field_simp
  have r3 : M.E = M.E/M.U*M.U := by field_simp
  have r4 : M.V = M.V/M.U*M.U := by field_simp
  have r5 : c.z = ((c.b1^2*M.S + c.z)/M.U - c.b1^2*M.S/M.U)*M.U := by field_simp; ring
  have key := mixed_core (k := c.b1^2*M.S/M.U) (x := (c.b1^2*M.S + c.z)/M.U) (U := M.U) (b := c.b1) (L := c.l2) (bx := c.bx)
    (d := c.d) (b2 := c.b2) (l1 := c.l1) (J := M.J) (t := M.E/M.U) (η := M.V/M.U) hk hx hU hb hL hJ (div_nonneg M.hE hU.le)
  rw [← r5, ← r2, ← r1, ← r3, ← r4] at key
  obtain ⟨a, b, d, f, e, i, j⟩ := key e15 e16 e19 e21 hbx e24 e25
  exact ⟨_, rfl, hk.trans hx, a, b, d, e, f, i, j⟩

/-- **The question of Yang and Zhu (2020), p. 1506-1507.** With one fundamental investor, a linear pure strategy
equilibrium and a linear mixed strategy equilibrium never exist for the same parameters. -/
theorem no_coexistence (M : Market) (h1 : M.I = 1) : ¬ ((∃ c, M.IsPure c) ∧ ∃ c, M.IsMixed c) := by
  rintro ⟨⟨c, hc⟩, c', hc'⟩
  obtain ⟨k, -, -, k0, k1, hk, e, -, -⟩ := pure_facts h1 hc
  obtain ⟨x, -, x0, -, -, hx, e', -, -, -⟩ := mixed_facts h1 hc'
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have ht : 0 ≤ M.E/M.U := div_nonneg M.hE M.hU.le
  have : x < k := by
    by_contra H
    have H := not_lt.mp H
    have : m (M.E/M.U) k ≤ m (M.E/M.U) x := by unfold m; nlinarith [mul_le_mul_of_nonneg_right H ht]
    nlinarith [mul_le_mul_of_nonneg_left H hJ.le]
  have := R_anti hJ ht x0 this k1 hx.le
  linarith
end one

/-! ## Which equilibrium exists, and uniqueness -/
section converse
variable {M : Market}

/-- inequality (58) of the paper, as printed -/
def Cond58 (M : Market) : Prop :=
  2*(1+4*(M.E/M.U)) < (M.J - 4*(M.E/M.U))*(4*(M.E/M.U)/M.J + ((M.J+2+4*(M.E/M.U))/(M.J+1))^2*(M.V/M.U))
/-- the reverse strict inequality -/
def Cond58rev (M : Market) : Prop :=
  (M.J - 4*(M.E/M.U))*(4*(M.E/M.U)/M.J + ((M.J+2+4*(M.E/M.U))/(M.J+1))^2*(M.V/M.U)) < 2*(1+4*(M.E/M.U))

lemma R_at {J t x : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (x0 : 0 < x) (hκ : x*(J+2+4*t) = J - 4*t) :
    R J t x = (1+x)^2*(1/x-1)/4 - t*(1+x)^2/J := by
  have hκ2 : J*(1-x) = 2*m t x := by unfold m; linear_combination (-1)*hκ
  have hm : 0 < m t x := by unfold m; positivity
  have DJ : D J t x = J := by unfold D; linarith
  have x1' : 1 - x = 2*m t x/J := by rw [eq_div_iff hJ.ne']; linarith
  have e : R J t x = (1-x)^2*(1+x)*N J t x/(4*x*m t x^2) := by unfold R; rw [DJ]; field_simp; ring
  rw [e, x1']
  have e2 : (1+x)^2*(1/x-1)/4 = (1+x)^2*(1-x)/(4*x) := by field_simp
  rw [e2, x1']
  have e3 : N J t x*2 = (1+x)*(J*(m t x - 2*t*x)) := by
    unfold N; unfold m at hκ2 ⊢; linear_combination (-(2*t+x+2*x*t))*hκ2
  field_simp
  linear_combination 2*e3

/-- (58) compared with R at the threshold -/
lemma gap_eq {J t x η : ℝ} (hJ : 0 < J) (ht : 0 ≤ t) (x0 : 0 < x) (hκ : x*(J+2+4*t) = J - 4*t) :
    (J - 4*t)*(4*t/J + ((J+2+4*t)/(J+1))^2*η) - 2*(1+4*t) = (η - R J t x)*(4*(J-4*t)/(1+x)^2) := by
  rw [R_at hJ ht x0 hκ]
  have hs : 0 < J+2+4*t := by positivity
  have hx : x = (J-4*t)/(J+2+4*t) := by rw [eq_div_iff hs.ne']; exact hκ
  have x1 : 1+x = 2*(J+1)/(J+2+4*t) := by rw [hx]; field_simp; ring
  have x2 : (1/x - 1)*(J-4*t) = 2+8*t := by
    have : 1/x*(J-4*t) = J+2+4*t := by rw [← hκ]; field_simp
    linear_combination this
  have x3 : (J+2+4*t)/(J+1) = 2/(1+x) := by rw [x1]; field_simp
  have p1 : 0 < 1+x := by positivity
  rw [x3]
  have : (η - ((1+x)^2*(1/x-1)/4 - t*(1+x)^2/J))*(4*(J-4*t)/(1+x)^2) = η*(4*(J-4*t)/(1+x)^2) - (1/x-1)*(J-4*t) + 4*t/J*(J-4*t) := by
    field_simp; ring
  rw [this, x2]; field_simp; ring

lemma pure_unique (h1 : M.I = 1) {c c' : Coef} (h : M.IsPure c) (h' : M.IsPure c') : c = c' := by
  obtain ⟨k, hk, b0, k0, k1, hk2, e, f, g⟩ := pure_facts h1 h
  obtain ⟨k', hk', b0', k0', k1', hk2', e', f', g'⟩ := pure_facts h1 h'
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have ht : 0 ≤ M.E/M.U := div_nonneg M.hE M.hU.le
  have hS := M.hS; have hU := M.hU
  have kk : k = k' := by
    rcases lt_trichotomy k k' with H | H | H
    · have := R_anti hJ ht k0 H k1' hk2.le; linarith
    · exact H
    · have := R_anti hJ ht k0' H k1 hk2'.le; linarith
  subst kk
  have b : c.b1 = c'.b1 := by
    have : c.b1^2 = c'.b1^2 := by rw [hk] at hk'; field_simp at hk'; exact hk'
    exact (pow_left_inj₀ b0.le b0'.le two_ne_zero).mp this
  have l : c.l2 = c'.l2 := by
    rw [← f', ← b] at f
    have := mul_right_cancel₀ (show (1-k) ≠ 0 by linarith) f
    exact mul_left_cancel₀ b0.ne' (by linarith)
  have d : c.d = c'.d := by
    rw [← g', ← b, ← l] at g
    exact mul_left_cancel₀ (mul_pos b0 h.s18).ne' g
  have b2 : c.b2 = c'.b2 := by have a := h.e21; have a' := h'.e21; unfold Market.Eq21 at a a'; rw [a, a', l]
  have z : c.z = c'.z := by rw [h.hz, h'.hz]
  have bx : c.bx = c'.bx := by
    have a := h.e22; have a' := h'.e22
    simp only [Market.Eq22, Market.Y, h1, Nat.cast_one, sub_self, zero_div, mul_zero, zero_mul, add_zero, zero_add] at a a'
    rw [a, a', d]
  have l1 : c.l1 = c'.l1 := by
    have a := h.e15; have a' := h'.e15; unfold Market.Eq15 Market.X at a a'; rw [a, a', b, z]
  exact Coef.ext b b2 bx d l1 l z

lemma mixed_unique (h1 : M.I = 1) {c c' : Coef} (h : M.IsMixed c) (h' : M.IsMixed c') : c = c' := by
  obtain ⟨x, hx, x0, b0, hκ, -, -, f, i, j⟩ := mixed_facts h1 h
  obtain ⟨x', hx', -, b0', hκ', -, -, f', i', j'⟩ := mixed_facts h1 h'
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have ht : 0 ≤ M.E/M.U := div_nonneg M.hE M.hU.le
  have hS := M.hS; have hU := M.hU
  have xx : x = x' := mul_right_cancel₀ (show (M.J+2+4*(M.E/M.U) : ℝ) ≠ 0 by positivity) (hκ.trans hκ'.symm)
  subst xx
  have b : c.b1 = c'.b1 := by
    rw [j'] at j
    have q : 1/(c'.b1^2*M.S/M.U) = 1/(c.b1^2*M.S/M.U) := by
      have : (1+x)^2 ≠ 0 := by positivity
      have := mul_left_cancel₀ this (show (1+x)^2*(1/(c'.b1^2*M.S/M.U)-1) = (1+x)^2*(1/(c.b1^2*M.S/M.U)-1) by linarith)
      linarith
    have : c.b1^2 = c'.b1^2 := by field_simp at q; linarith
    exact (pow_left_inj₀ b0.le b0'.le two_ne_zero).mp this
  have l : c.l2 = c'.l2 := by
    rw [b, ← f'] at f
    exact mul_left_cancel₀ b0'.ne' (mul_right_cancel₀ (show (1+x) ≠ 0 by positivity) f)
  have d : c.d = c'.d := mul_left_cancel₀ hJ.ne' (i.trans i'.symm)
  have b2 : c.b2 = c'.b2 := by have a := h.e21; have a' := h'.e21; unfold Market.Eq21 at a a'; rw [a, a', l]
  have z : c.z = c'.z := by rw [hx, b] at hx'; field_simp at hx'; linarith
  have bx : c.bx = c'.bx := by
    have a := h.e22; have a' := h'.e22
    simp only [Market.Eq22, Market.Y, h1, Nat.cast_one, sub_self, zero_div, mul_zero, zero_mul, add_zero, zero_add] at a a'
    rw [a, a', d]
  have l1 : c.l1 = c'.l1 := by
    have a := h.e15; have a' := h'.e15; unfold Market.Eq15 Market.X at a a'; rw [a, a', b, z]
  exact Coef.ext b b2 bx d l1 l z

/-- (58) is necessary for a mixed equilibrium, and its reverse for a pure one -/
lemma mixed_nec (h1 : M.I = 1) {c : Coef} (h : M.IsMixed c) : Cond58 M := by
  obtain ⟨x, -, x0, -, hκ, hx, e, -, -, -⟩ := mixed_facts h1 h
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have ht : 0 ≤ M.E/M.U := div_nonneg M.hE M.hU.le
  have g := gap_eq (η := M.V/M.U) hJ ht x0 hκ
  have p : 0 < M.J - 4*(M.E/M.U) := by rw [← hκ]; positivity
  have : 0 < (M.V/M.U - R M.J (M.E/M.U) x)*(4*(M.J-4*(M.E/M.U))/(1+x)^2) := mul_pos (by linarith) (by positivity)
  unfold Cond58; linarith

lemma pure_nec (h1 : M.I = 1) {c : Coef} (h : M.IsPure c) : Cond58rev M := by
  obtain ⟨k, -, -, k0, k1, hk, e, -, -⟩ := pure_facts h1 h
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have ht : 0 ≤ M.E/M.U := div_nonneg M.hE M.hU.le
  have hV : 0 < M.V/M.U := div_pos M.hV M.hU
  unfold Cond58rev
  generalize M.E/M.U = t at *
  generalize M.V/M.U = η at *
  generalize (M.J:ℝ) = J at *
  rcases le_or_gt (J - 4*t) 0 with H | H
  · have : (J - 4*t)*(4*t/J + ((J+2+4*t)/(J+1))^2*η) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg H (by positivity)
    linarith
  · have hs : 0 < J+2+4*t := by positivity
    obtain ⟨x, hx⟩ : ∃ x, x = (J-4*t)/(J+2+4*t) := ⟨_, rfl⟩
    have hκ : x*(J+2+4*t) = J - 4*t := by rw [hx]; field_simp
    have x0 : 0 < x := by rw [hx]; positivity
    have hκ2 : J*(1-x) = 2*m t x := by unfold m; linear_combination (-1)*hκ
    have xk : x < k := by
      by_contra H
      have H := not_lt.mp H
      have : m t k ≤ m t x := by unfold m; nlinarith [mul_le_mul_of_nonneg_right H ht]
      nlinarith [mul_le_mul_of_nonneg_left H hJ.le]
    have r := R_anti hJ ht x0 xk k1 hκ2.le
    have g := gap_eq (η := η) hJ ht x0 hκ
    have : 0 < (R J t x - η)*(4*(J-4*t)/(1+x)^2) := mul_pos (by linarith) (by positivity)
    linarith
end converse

section existence
lemma to_frac {a A k w : ℝ} (hw : 0 < w) (h : a*w = A*k) : a = A*(k/w) := by
  rw [← mul_div_assoc, eq_div_iff hw.ne']; exact h

lemma pure_make {k U b J t η : ℝ} (hk : 0 < k) (kk : k < 1) (hU : 0 < U) (hb : 0 < b) (hJ : 0 < J) (ht : 0 ≤ t)
    (hh : J*(1-k) < 2*m t k) (hη : η = R J t k) :
    ∃ L bx d b2 l1 : ℝ, 0 < L ∧ l1 = b*(k*U/b^2)/(k*U+U) ∧
    L = ((b2-bx*b+d*J*b)*(k*U/b^2) - b*(k*U/b^2)*((b2-bx*b+d*J*b)*b*(k*U/b^2))/(k*U+U)) /
      ((b2-bx*b+d*J*b)^2*(k*U/b^2) + d^2*J*(t*U) + η*U - ((b2-bx*b+d*J*b)*b*(k*U/b^2))^2/(k*U+U)) ∧
    d = 1/2*(1/L*(b*(k*U/b^2)/(k*U)) - (b2*(b*(k*U/b^2)/(k*U)) - bx) - (J-1)*d)*(1/(1+t*U*(1/(k*U)+1/U))) ∧
    b2 = 1/(2*L) ∧ bx = J*d/2 ∧
    b = (1 - 2*L*b2*(bx*(U/(k*U+U)) + b2*(b*(k*U/b^2)/(k*U+U)))) /
      (2*(l1 - L*(bx*(U/(k*U+U)) + b2*(b*(k*U/b^2)/(k*U+U)))^2)) ∧
    0 < l1 - L*(bx*(U/(k*U+U)) + b2*(b*(k*U/b^2)/(k*U+U)))^2 := by
  have hm : 0 < m t k := by unfold m; positivity
  have hD : 0 < D J t k := by unfold D; positivity
  have hN : 0 < N J t k := by unfold N; positivity
  have k1 : (0:ℝ) < 1+k := by positivity
  have h1k : (0:ℝ) < 1-k := by linarith
  have JD : J < D J t k := by unfold D; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = k/D J t k := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have pD : p*D J t k = k := by rw [hp]; field_simp
  have Jpk : J*p < k := by rw [← pD, mul_comm]; exact mul_lt_mul_of_pos_left JD p0
  obtain ⟨q, hq⟩ : ∃ q, q = (J*p+k)/(1+k) := ⟨_, rfl⟩
  have qk : q*(1+k) = J*p+k := by rw [hq]; field_simp
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : 0 < 1-q := by
    have : q < 1 := by rw [hq, div_lt_one k1]; linarith
    linarith
  obtain ⟨g, hg⟩ : ∃ g, g = q*(1-q)*(1+k)/(2*(1-k)) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have f : 2*g*(1-k) = q*(1-q)*(1+k) := by rw [hg]; field_simp
  have s : q^2*(1+k) < 4*g*k := by
    have e : (4*g*k - q^2*(1+k))*(1-k) = (k-J*p)*(q*(1+k)) := by linear_combination (2*k)*f - (q*(1+k))*qk
    have : 0 < (4*g*k - q^2*(1+k))*(1-k) := by rw [e]; exact mul_pos (by linarith) (by positivity)
    have := (pos_iff_pos_of_mul_pos this).mpr h1k; linarith
  have G : η*g^2/k = N J t k/(D J t k^2*(1+k)) := by
    have qv : q = k*(J+D J t k)/(D J t k*(1+k)) := by rw [hq, hp]; field_simp
    have q2 : 1-q = 2*m t k/(D J t k*(1+k)) := by rw [qv]; field_simp; unfold D; ring
    have : 0 < J + D J t k := by positivity
    rw [hg, q2, qv, hη]; unfold R; field_simp
  have g2 : (1-J^2*p^2)/(4*(1+k)) - J*t*p^2/k = N J t k/(D J t k^2*(1+k)) := by
    rw [hp]; field_simp; unfold N D m; ring
  have h0 : 0 < η := by rw [hη]; exact R_pos hJ ht hk kk
  have e1 : b*(k*U/b^2)/(k*U) = 1/b := by field_simp
  have e2 : b*(k*U/b^2)/(k*U+U) = k/(b*(1+k)) := by field_simp; ring
  have e3 : U/(k*U+U) = 1/(1+k) := by field_simp; ring
  have e4 : 1+t*U*(1/(k*U)+1/U) = (k+t*(1+k))/k := by field_simp
  have hK : J*(p/g)/2*(1/(1+k)) + 1/(2*(g/b))*(k/(b*(1+k))) = q/(2*g) := by rw [hq]; field_simp
  refine ⟨g/b, J*(p/g)/2, p/g, 1/(2*(g/b)), k/(b*(1+k)), by positivity, e2.symm, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ : ∃ Q, Q = b*(1+J*p)/(2*g) := ⟨_, rfl⟩
    have : 1/(2*(g/b)) - J*(p/g)/2*b + p/g*J*b = Q := by rw [hQ]; field_simp; ring
    rw [this]
    have a1 : Q*(k*U/b^2) - b*(k*U/b^2)*(Q*b*(k*U/b^2))/(k*U+U) = Q*(k*U/b^2)/(1+k) := by field_simp; ring
    have a2 : Q^2*(k*U/b^2) + (p/g)^2*J*(t*U) + η*U - (Q*b*(k*U/b^2))^2/(k*U+U)
        = Q^2*(k*U/b^2)/(1+k) + (p/g)^2*J*(t*U) + η*U := by field_simp; ring
    rw [a1, a2, eq_div_iff (by positivity), hQ]
    have h : ((1+J*p)^2/(4*(1+k)) + J*t*p^2/k + η*g^2/k)*(U*k/(g*b)) = (1+J*p)/(2*(1+k))*(U*k/(g*b)) := by
      rw [G, ← g2]; congr 1; field_simp; ring
    have l : g/b*((b*(1+J*p)/(2*g))^2*(k*U/b^2)/(1+k) + (p/g)^2*J*(t*U) + η*U)
        = ((1+J*p)^2/(4*(1+k)) + J*t*p^2/k + η*g^2/k)*(U*k/(g*b)) := by field_simp; ring
    have r : b*(1+J*p)/(2*g)*(k*U/b^2)/(1+k) = (1+J*p)/(2*(1+k))*(U*k/(g*b)) := by field_simp
    rw [l, r, h]
  · have hw : (0:ℝ) < k+t*(1+k) := by positivity
    rw [e1, e4, one_div_div (k+t*(1+k)) k]; refine to_frac hw ?_
    unfold D m at pD
    field_simp
    linear_combination pD
  · rw [e2, e3, hK]
    have e : k/(b*(1+k)) - g/b*(q/(2*g))^2 = (4*g*k - q^2*(1+k))/(4*b*g*(1+k)) := by field_simp; ring
    have pos : 0 < 4*g*k - q^2*(1+k) := by linarith
    rw [e, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-4)*f
  · rw [e2, e3, hK]
    have e : k/(b*(1+k)) - g/b*(q/(2*g))^2 = (4*g*k - q^2*(1+k))/(4*b*g*(1+k)) := by field_simp; ring
    rw [e]; exact div_pos (by linarith) (by positivity)

lemma mixed_make {k x U b J t η : ℝ} (hk : 0 < k) (hx : k < x) (hU : 0 < U) (hb : 0 < b) (hJ : 0 < J) (ht : 0 ≤ t) (h0 : 0 < η)
    (hκ : x*(J+2+4*t) = J - 4*t) (g : η + t*(1+x)^2/J = (1+x)^2*(1/k-1)/4) :
    ∃ L bx d b2 l1 : ℝ, 0 < L ∧ l1 = b*(k*U/b^2)/(x*U+U) ∧
    L = ((b2-bx*b+d*J*b)*(k*U/b^2) - b*(k*U/b^2)*((b2-bx*b+d*J*b)*b*(k*U/b^2) + (d*J-bx)*((x-k)*U))/(x*U+U)) /
      ((b2-bx*b+d*J*b)^2*(k*U/b^2) + (d*J-bx)^2*((x-k)*U) + d^2*J*(t*U) + η*U
        - ((b2-bx*b+d*J*b)*b*(k*U/b^2) + (d*J-bx)*((x-k)*U))^2/(x*U+U)) ∧
    d = 1/2*(1/L*(b*(k*U/b^2)/(x*U)) - (b2*(b*(k*U/b^2)/(x*U)) - bx) - (J-1)*d)*(1/(1+t*U*(1/(x*U)+1/U))) ∧
    b2 = 1/(2*L) ∧ bx = J*d/2 ∧
    l1 - L*(bx*(U/(x*U+U)) + b2*(b*(k*U/b^2)/(x*U+U)))^2 = 0 ∧
    1 - 2*L*b2*(bx*(U/(x*U+U)) + b2*(b*(k*U/b^2)/(x*U+U))) = 0 := by
  have x0 : 0 < x := hk.trans hx
  have x1 : (0:ℝ) < 1+x := by positivity
  have e1 : b*(k*U/b^2)/(x*U) = k/(b*x) := by field_simp
  have e2 : b*(k*U/b^2)/(x*U+U) = k/(b*(1+x)) := by field_simp; ring
  have e3 : U/(x*U+U) = 1/(1+x) := by field_simp; ring
  have e4 : 1+t*U*(1/(x*U)+1/U) = (x+t*(1+x))/x := by field_simp
  have hB : J*((1+x)/J)/2*(1/(1+x)) + 1/(2*(k/(b*(1+x))))*(k/(b*(1+x))) = 1 := by field_simp; ring
  refine ⟨k/(b*(1+x)), J*((1+x)/J)/2, (1+x)/J, 1/(2*(k/(b*(1+x)))), k/(b*(1+x)), by positivity, e2.symm, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1+x)*b*(1+k)/(2*k) := ⟨_, rfl⟩
    have q1 : 1/(2*(k/(b*(1+x)))) - J*((1+x)/J)/2*b + (1+x)/J*J*b = Q := by rw [hQ]; field_simp; ring
    have q2 : (1+x)/J*J - J*((1+x)/J)/2 = (1+x)/2 := by field_simp; ring
    rw [q1, q2]
    have c1 : Q*b*(k*U/b^2) + (1+x)/2*((x-k)*U) = (1+x)^2*U/2 := by rw [hQ]; field_simp; ring
    have c2 : Q*(k*U/b^2) = (1+x)*(1+k)*U/(2*b) := by rw [hQ]; field_simp
    have c3 : Q^2*(k*U/b^2) = (1+x)^2*(1+k)^2*U/(4*k) := by rw [hQ]; field_simp; ring
    have c4 : b*(k*U/b^2)*((1+x)^2*U/2)/(x*U+U) = k*(1+x)*U/(2*b) := by field_simp; ring
    have c5 : ((1+x)^2*U/2)^2/(x*U+U) = (1+x)^3*U/4 := by field_simp; ring
    rw [c1, c2, c3, c4, c5]
    have hG : (1+x)^2*(1+k)^2*U/(4*k) + ((1+x)/2)^2*((x-k)*U) + ((1+x)/J)^2*J*(t*U) + η*U - (1+x)^3*U/4 = (1+x)^2*U/(2*k) := by
      have e : (η + t*(1+x)^2/J - (1+x)^2*(1/k-1)/4)*U
        = ((1+x)^2*(1+k)^2*U/(4*k) + ((1+x)/2)^2*((x-k)*U) + ((1+x)/J)^2*J*(t*U) + η*U - (1+x)^3*U/4) - (1+x)^2*U/(2*k) := by
        field_simp; ring
      rw [g, sub_self, zero_mul] at e; linarith
    rw [hG]; field_simp; ring
  · have hw : (0:ℝ) < x+t*(1+x) := by positivity
    rw [e1, e4, one_div_div (x+t*(1+x)) x]; refine to_frac hw ?_
    field_simp
    linear_combination hκ
  · rw [e2, e3, hB]; ring
  · rw [e2, e3, hB]; field_simp; ring
end existence

section classification
variable {M : Market}

lemma mixed_suff (h1 : M.I = 1) (h : Cond58 M) : ∃ c, M.IsMixed c := by
  have hS := M.hS; have hU := M.hU
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have ht : 0 ≤ M.E/M.U := div_nonneg M.hE M.hU.le
  have hV : 0 < M.V/M.U := div_pos M.hV M.hU
  unfold Cond58 at h
  obtain ⟨t, htt⟩ : ∃ t, t = M.E/M.U := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = M.V/M.U := ⟨_, rfl⟩
  have r3 : M.E = t*M.U := by rw [htt]; field_simp
  have r4 : M.V = η*M.U := by rw [hη]; field_simp
  rw [← htt] at h ht; rw [← hη] at h hV
  have hs : 0 < M.J+2+4*t := by positivity
  have H : 0 < M.J - 4*t := by
    by_contra H
    have : (M.J - 4*t)*(4*t/M.J + ((M.J+2+4*t)/(M.J+1))^2*η) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp H) (by positivity)
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (M.J-4*t)/(M.J+2+4*t) := ⟨_, rfl⟩
  have hκ : x*(M.J+2+4*t) = M.J - 4*t := by rw [hx]; field_simp
  have x0 : 0 < x := by rw [hx]; positivity
  have x1 : 0 < 1+x := by positivity
  have hR : R M.J t x < η := by
    have g := gap_eq (η := η) hJ ht x0 hκ
    have : 0 < (η - R M.J t x)*(4*(M.J-4*t)/(1+x)^2) := by rw [← g]; linarith
    have := (pos_iff_pos_of_mul_pos this).mpr (by positivity); linarith
  rw [R_at hJ ht x0 hκ] at hR
  obtain ⟨k, hk⟩ : ∃ k, k = 1/(1 + 4*(η + t*(1+x)^2/M.J)/(1+x)^2) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have ik : 1/k = 1 + 4*(η + t*(1+x)^2/M.J)/(1+x)^2 := by rw [hk, one_div_one_div]
  have g : η + t*(1+x)^2/M.J = (1+x)^2*(1/k-1)/4 := by rw [ik]; field_simp; ring
  have kx : k < x := by
    have h2 : (1+x)^2*(1/x-1)/4 < (1+x)^2*(1/k-1)/4 := by linarith
    have h3 : 0 < (1/k-1/x)*((1+x)^2/4) := by
      have : (1/k-1/x)*((1+x)^2/4) = (1+x)^2*(1/k-1)/4 - (1+x)^2*(1/x-1)/4 := by ring
      linarith
    have h4 := (pos_iff_pos_of_mul_pos h3).mpr (by positivity)
    exact (one_div_lt_one_div x0 k0).mp (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = √(k*M.U/M.S) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have b2 : b^2 = k*M.U/M.S := by rw [hb]; exact sq_sqrt (by positivity)
  have rS : k*M.U/b^2 = M.S := by rw [b2]; field_simp
  have rX : b^2*M.S = k*M.U := by rw [b2]; field_simp
  have key := mixed_make k0 kx hU b0 hJ ht hV hκ g
  rw [rS] at key
  obtain ⟨L, bx, d, b2', l1, hL, e15, e16, e19, e21, e22, e24, e25⟩ := key
  have xz : k*M.U + (x-k)*M.U = x*M.U := by ring
  refine ⟨⟨b, b2', bx, d, l1, L, (x-k)*M.U⟩, mul_pos (by linarith) hU, ?_, ?_, ?_, e21, ?_, ?_, ?_, hL⟩ <;>
  simp only [Market.Eq15, Market.Eq16, Market.Eq19, Market.Eq22, Market.Eq24, Market.Eq25, Market.K, Market.Q, Market.X,
    Market.Y, h1, r3, r4, Nat.cast_one, sub_self, zero_div, mul_zero, zero_mul, add_zero, zero_add, div_one, mul_one, one_mul, rX, xz]
  · exact e15
  · exact e16
  · exact e19
  · rw [div_self hU.ne', e22]; ring
  · exact e24
  · exact e25

lemma pure_suff (h1 : M.I = 1) (h : Cond58rev M) : ∃ c, M.IsPure c := by
  have hS := M.hS; have hU := M.hU
  have hJ : (0:ℝ) < M.J := by exact_mod_cast M.hJ
  have ht : 0 ≤ M.E/M.U := div_nonneg M.hE M.hU.le
  have hV : 0 < M.V/M.U := div_pos M.hV M.hU
  unfold Cond58rev at h
  obtain ⟨t, htt⟩ : ∃ t, t = M.E/M.U := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = M.V/M.U := ⟨_, rfl⟩
  have r3 : M.E = t*M.U := by rw [htt]; field_simp
  have r4 : M.V = η*M.U := by rw [hη]; field_simp
  rw [← htt] at h ht; rw [← hη] at h hV
  -- the polynomial of the paper, up to sign
  let F : ℝ → ℝ := fun k => η*k*(M.J+D M.J t k)^2*m t k^2 - (1-k)^2*(1+k)*D M.J t k^2*N M.J t k
  have cF : Continuous F := by unfold F N D m; fun_prop
  have F1 : 0 < F 1 := by
    have hm : 0 < m t 1 := by unfold m; positivity
    have hD : 0 < D M.J t 1 := by unfold D; positivity
    have : F 1 = η*(M.J+D M.J t 1)^2*m t 1^2 := by simp only [F]; ring
    rw [this]; positivity
  have FR : ∀ k, 0 < k → k < 1 → F k = (η - R M.J t k)*(k*(M.J + D M.J t k)^2*m t k^2) := fun k k0 k1 => by
    have hm : 0 < m t k := by unfold m; positivity
    have hD : 0 < D M.J t k := by unfold D; positivity
    have : 0 < M.J + D M.J t k := by positivity
    simp only [F]; unfold R; field_simp
  obtain ⟨a, a0, a1, Fa, ha⟩ : ∃ a, 0 ≤ a ∧ a < 1 ∧ F a < 0 ∧ M.J*(1-a) ≤ 2*m t a := by
    rcases le_or_gt (M.J - 4*t) 0 with H | H
    · have t0 : 0 < t := by linarith
      refine ⟨0, le_rfl, one_pos, ?_, by unfold m; linarith⟩
      have : F 0 = -(64*t^4) := by simp only [F]; unfold N D m; ring
      rw [this]; linarith [pow_pos t0 4]
    · have hs : 0 < M.J+2+4*t := by positivity
      obtain ⟨x, hx⟩ : ∃ x, x = (M.J-4*t)/(M.J+2+4*t) := ⟨_, rfl⟩
      have hκ : x*(M.J+2+4*t) = M.J - 4*t := by rw [hx]; field_simp
      have x0 : 0 < x := by rw [hx]; positivity
      have x1 : x < 1 := by rw [hx, div_lt_one hs]; linarith
      have hκ2 : M.J*(1-x) = 2*m t x := by unfold m; linear_combination (-1)*hκ
      refine ⟨x, x0.le, x1, ?_, hκ2.le⟩
      have g := gap_eq (η := η) hJ ht x0 hκ
      have h3 : 0 < (R M.J t x - η)*(4*(M.J-4*t)/(1+x)^2) := by linarith
      have h4 := (pos_iff_pos_of_mul_pos h3).mpr (by positivity)
      have hm : 0 < m t x := by unfold m; positivity
      have hD : 0 < D M.J t x := by unfold D; positivity
      rw [FR x x0 x1]; exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨k, ⟨ka, k1⟩, hk⟩ := intermediate_value_Ioo a1.le cF.continuousOn (show (0:ℝ) ∈ Set.Ioo (F a) (F 1) from ⟨Fa, F1⟩)
  have k0 : 0 < k := a0.trans_lt ka
  have hm : 0 < m t k := by unfold m; positivity
  have hD : 0 < D M.J t k := by unfold D; positivity
  have e : η = R M.J t k := by
    rw [FR k k0 k1] at hk
    have := (mul_eq_zero.mp hk).resolve_right (by positivity); linarith
  have hh : M.J*(1-k) < 2*m t k := by
    have : m t a ≤ m t k := by unfold m; nlinarith [mul_le_mul_of_nonneg_right ka.le ht]
    nlinarith [mul_lt_mul_of_pos_left ka hJ]
  obtain ⟨b, hb⟩ : ∃ b, b = √(k*M.U/M.S) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have b2 : b^2 = k*M.U/M.S := by rw [hb]; exact sq_sqrt (by positivity)
  have rS : k*M.U/b^2 = M.S := by rw [b2]; field_simp
  have rX : b^2*M.S = k*M.U := by rw [b2]; field_simp
  have key := pure_make k0 k1 hU b0 hJ ht hh e
  rw [rS] at key
  obtain ⟨L, bx, d, b2', l1, hL, e15, e16, e19, e21, e22, e26, e27⟩ := key
  refine ⟨⟨b, b2', bx, d, l1, L, 0⟩, rfl, ?_, ?_, ?_, e21, ?_, ?_, hL, ?_⟩ <;>
  simp only [Market.Eq15, Market.Eq16, Market.Eq19, Market.Eq22, Market.Eq26, Market.Soc27, Market.K, Market.Q, Market.X,
    Market.Y, h1, r3, r4, Nat.cast_one, sub_self, zero_div, mul_zero, zero_mul, add_zero, zero_add, div_one, mul_one, one_mul, rX]
  · exact e15
  · exact e16
  · exact e19
  · rw [div_self hU.ne', e22]; ring
  · exact e26
  · exact e27

/-- With one fundamental investor: a mixed equilibrium exists iff (58) (Proposition 3 of the paper),
a pure one iff the reverse strict inequality holds. In the case of equality there is neither. -/
theorem mixed_iff (M : Market) (h1 : M.I = 1) : (∃ c, M.IsMixed c) ↔ Cond58 M :=
  ⟨fun ⟨_, h⟩ => mixed_nec h1 h, mixed_suff h1⟩
theorem pure_iff (M : Market) (h1 : M.I = 1) : (∃ c, M.IsPure c) ↔ Cond58rev M :=
  ⟨fun ⟨_, h⟩ => pure_nec h1 h, pure_suff h1⟩

/-- With one fundamental investor there is exactly one linear equilibrium, pure or mixed, for all parameters outside
the surface where (58) holds with equality. -/
theorem exactly_one (M : Market) (h1 : M.I = 1)
    (hne : (M.J - 4*(M.E/M.U))*(4*(M.E/M.U)/M.J + ((M.J+2+4*(M.E/M.U))/(M.J+1))^2*(M.V/M.U)) ≠ 2*(1+4*(M.E/M.U))) :
    ∃! c, M.IsPure c ∨ M.IsMixed c := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc⟩ := pure_suff h1 h
    refine ⟨c, Or.inl hc, fun c' hc' => ?_⟩
    rcases hc' with hc' | hc'
    · exact pure_unique h1 hc' hc
    · exact absurd ⟨⟨c, hc⟩, c', hc'⟩ (no_coexistence M h1)
  · obtain ⟨c, hc⟩ := mixed_suff h1 h
    refine ⟨c, Or.inr hc, fun c' hc' => ?_⟩
    rcases hc' with hc' | hc'
    · exact absurd ⟨⟨c', hc'⟩, c, hc⟩ (no_coexistence M h1)
    · exact mixed_unique h1 hc' hc
end classification

end BackRunning
#print axioms BackRunning.no_coexistence
#print axioms BackRunning.mixed_iff
#print axioms BackRunning.pure_iff
#print axioms BackRunning.exactly_one
