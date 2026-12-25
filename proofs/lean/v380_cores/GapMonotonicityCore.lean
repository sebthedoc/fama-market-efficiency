import Mathlib

/-!
# Strict monotonicity of the trading-gap equation (`jmc:thm:mono`, Theorem 7.15)

Scalar core of the theorem. Notation: `a2 = α²`, `c = q α²`, `iota = ι(s)`,
`G = V₀ - s`, `gam g = α² g + ι`, `φ = g / γ`, `v(φ) = sqrt (k (1 - α² φ) / (2 ι))`,
`h(φ) = φ (1 - φ) / (1 - c φ²)`. The identity `ι = (1 - α²) (V₀ - s)` enters
as the hypothesis `iota = (1 - a2) * G`.

Not formalized here: the derivation of the gap equation from the batch
equilibrium (`jbs:prop:eq`) and smoothness of the root in the parameters.
-/

namespace FamaV380.Gap

noncomputable section

def h (c x : ℝ) : ℝ := x * (1 - x) / (1 - c * x ^ 2)

def dh (c x : ℝ) : ℝ := (1 - 2 * x + c * x ^ 2) / (1 - c * x ^ 2) ^ 2

lemma den_pos {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < 1 - c * x ^ 2 := by
  have : x ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hc0]

lemma hasDerivAt_h {c x : ℝ} (hd : 1 - c * x ^ 2 ≠ 0) :
    HasDerivAt (h c) (dh c x) x := by
  have hn : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).congr_deriv (by simp; ring)
  have hm : HasDerivAt (fun y : ℝ => 1 - c * y ^ 2) (-(2 * c * x)) x :=
    (((hasDerivAt_pow 2 x).const_mul c).const_sub 1).congr_deriv (by simp; ring)
  exact (hn.div hm hd).congr_deriv (by unfold dh; ring)

lemma h_nonneg {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ h c x :=
  div_nonneg (mul_nonneg hx0 (by linarith)) (den_pos hc0 hc1 hx0 hx1).le

lemma h_le_frac {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    h c x ≤ x / (1 + x) := by
  unfold h
  rw [div_le_div_iff₀ (den_pos hc0 hc1 hx0 hx1) (by linarith)]
  have : 0 ≤ x * (x ^ 2 * (1 - c)) :=
    mul_nonneg hx0 (mul_nonneg (sq_nonneg x) (by linarith))
  nlinarith

lemma h_le_half {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    h c x ≤ 1 / 2 := by
  refine (h_le_frac hc0 hc1 hx0 hx1).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The key estimate `h'(φ) (φ - v) + h(φ) ≤ 3/4`. -/
lemma key_bound {c x v : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hv0 : 0 ≤ v) (hvx : v ≤ x) :
    dh c x * (x - v) + h c x ≤ 3 / 4 := by
  have hd := den_pos hc0 hc1 hx0 hx1
  rcases le_or_gt (dh c x) 0 with hneg | hpos
  · have := mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hvx)
    linarith [h_le_half hc0 hc1 hx0 hx1]
  · have h1 : dh c x ≤ 1 / (1 + x) ^ 2 := by
      unfold dh
      rw [div_le_div_iff₀ (pow_pos hd 2) (by positivity), one_mul]
      have hnum : 0 ≤ 1 - 2 * x + c * x ^ 2 := by
        unfold dh at hpos
        have := (div_pos_iff_of_pos_right (pow_pos hd 2)).mp hpos
        linarith
      have hnum' : 1 - 2 * x + c * x ^ 2 ≤ (1 - x) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hc1.le (sq_nonneg x)]
      have hden' : 1 - x ^ 2 ≤ 1 - c * x ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hc1.le (sq_nonneg x)]
      have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith
      calc (1 - 2 * x + c * x ^ 2) * (1 + x) ^ 2
          ≤ (1 - x) ^ 2 * (1 + x) ^ 2 :=
            mul_le_mul_of_nonneg_right hnum' (sq_nonneg _)
        _ = (1 - x ^ 2) ^ 2 := by ring
        _ ≤ (1 - c * x ^ 2) ^ 2 := pow_le_pow_left₀ h0 hden' 2
    have h2 : dh c x * (x - v) ≤ x / (1 + x) ^ 2 := by
      calc dh c x * (x - v) ≤ dh c x * x :=
            mul_le_mul_of_nonneg_left (by linarith) hpos.le
        _ ≤ 1 / (1 + x) ^ 2 * x := mul_le_mul_of_nonneg_right h1 hx0
        _ = x / (1 + x) ^ 2 := by ring
    have h3 := h_le_frac hc0 hc1 hx0 hx1
    have h4 : x / (1 + x) ^ 2 + x / (1 + x) ≤ 3 / 4 := by
      have hp : (0:ℝ) < (1 + x) ^ 2 := by positivity
      have e : x / (1 + x) ^ 2 + x / (1 + x) = (2 * x + x ^ 2) / (1 + x) ^ 2 := by
        have : (1:ℝ) + x ≠ 0 := by positivity
        field_simp
        ring
      rw [e, div_le_iff₀ hp]
      nlinarith
    linarith

def vf (k a2 iota x : ℝ) : ℝ := Real.sqrt (k * (1 - a2 * x) / (2 * iota))

/-- `w = -v'(φ)`. -/
def wf (k a2 iota x : ℝ) : ℝ := k * a2 / (2 * iota) / (2 * vf k a2 iota x)

def Dphi (N c k a2 iota x : ℝ) : ℝ :=
  x - (1 - x) / N - 2 * vf k a2 iota x - 2 * c / N * h c x * (x - vf k a2 iota x)

def dDphi (N c k a2 iota x : ℝ) : ℝ :=
  (1 + 1 / N - 2 * c / N * (dh c x * (x - vf k a2 iota x) + h c x))
    + 2 * wf k a2 iota x * (1 - c * h c x / N)

lemma radicand_pos {k a2 iota x : ℝ} (hk : 0 < k) (hi : 0 < iota) (ha : a2 < 1)
    (ha0 : 0 ≤ a2) (hx1 : x ≤ 1) : 0 < k * (1 - a2 * x) / (2 * iota) := by
  have : a2 * x ≤ a2 := by nlinarith
  apply div_pos (mul_pos hk (by linarith)) (by linarith)

lemma hasDerivAt_vf {k a2 iota x : ℝ} (hk : 0 < k) (hi : 0 < iota) (ha : a2 < 1)
    (ha0 : 0 ≤ a2) (hx1 : x ≤ 1) :
    HasDerivAt (vf k a2 iota) (-(wf k a2 iota x)) x := by
  have hr : HasDerivAt (fun y : ℝ => k * (1 - a2 * y) / (2 * iota))
      (-(k * a2 / (2 * iota))) x :=
    (((((hasDerivAt_id x).const_mul a2).const_sub 1).const_mul k).div_const
      (2 * iota)).congr_deriv (by ring)
  exact (hr.sqrt (radicand_pos hk hi ha ha0 hx1).ne').congr_deriv
    (by unfold wf vf; ring)

lemma hasDerivAt_Dphi {N c k a2 iota x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hk : 0 < k) (hi : 0 < iota) (ha : a2 < 1) (ha0 : 0 ≤ a2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasDerivAt (Dphi N c k a2 iota) (dDphi N c k a2 iota x) x := by
  have hv := hasDerivAt_vf hk hi ha ha0 hx1
  have hh := hasDerivAt_h (den_pos hc0 hc1 hx0 hx1).ne'
  have hid := hasDerivAt_id x
  have := ((hid.sub ((hid.const_sub 1).div_const N)).sub (hv.const_mul 2)).sub
    ((hh.const_mul (2 * c / N)).mul (hid.sub hv))
  exact this.congr_deriv (by unfold dDphi; simp only [Pi.sub_apply, id]; ring)

/-- `dD_N/dφ ≥ 1 - 1/(2N)` on the profitable region `2 v ≤ φ ≤ 1`. -/
theorem one_sub_le_dDphi {N c k a2 iota x : ℝ} (hN : 1 ≤ N) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha0 : 0 ≤ a2) (hk : 0 < k) (hi : 0 < iota)
    (hx1 : x ≤ 1) (hprof : 2 * vf k a2 iota x ≤ x) :
    1 - 1 / (2 * N) ≤ dDphi N c k a2 iota x := by
  have hN0 : 0 < N := by linarith
  have hv0 : 0 ≤ vf k a2 iota x := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := by linarith
  have hkey := key_bound hc0 hc1 hx0 hx1 hv0 (by linarith : vf k a2 iota x ≤ x)
  have hw : 0 ≤ wf k a2 iota x :=
    div_nonneg (div_nonneg (mul_nonneg hk.le ha0) (by linarith)) (by linarith)
  have hh0 := h_nonneg hc0 hc1 hx0 hx1
  have hh2 := h_le_half hc0 hc1 hx0 hx1
  have hlast : 0 ≤ 2 * wf k a2 iota x * (1 - c * h c x / N) := by
    apply mul_nonneg (by linarith)
    rw [sub_nonneg, div_le_one hN0]
    have : c * h c x ≤ 1 * (1 / 2) := mul_le_mul hc1.le hh2 hh0 zero_le_one
    linarith
  have hbr : 2 * c / N * (dh c x * (x - vf k a2 iota x) + h c x) ≤ 3 / 2 / N := by
    have h1 : 2 * c / N * (dh c x * (x - vf k a2 iota x) + h c x) ≤ 2 * c / N * (3 / 4) :=
      mul_le_mul_of_nonneg_left hkey (div_nonneg (by linarith) hN0.le)
    have h2 : 2 * c / N * (3 / 4) ≤ 2 * 1 / N * (3 / 4) := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact div_le_div_of_nonneg_right (by linarith) hN0.le
    have e : 2 * 1 / N * (3 / 4) = 3 / 2 / N := by ring
    linarith
  have e : 1 - 1 / (2 * N) = 1 + 1 / N - 3 / 2 / N := by ring
  unfold dDphi
  linarith

/-! ## The same statement in the price-error variable `g` -/

def gam (a2 iota g : ℝ) : ℝ := a2 * g + iota

def phi (a2 iota g : ℝ) : ℝ := g / gam a2 iota g

def D (N c k a2 iota g : ℝ) : ℝ := Dphi N c k a2 iota (phi a2 iota g)

/-- The profitable interval: `g² ≥ 2 k γ` (that is `g ≥ g∘`) and `g ≤ G = V₀ - s`. -/
def Profitable (k a2 iota G : ℝ) : Set ℝ :=
  {g | 0 < g ∧ 2 * k * gam a2 iota g ≤ g ^ 2 ∧ g ≤ G}

section
variable {N c k a2 iota G g : ℝ}

lemma gam_pos (ha0 : 0 ≤ a2) (hi : 0 < iota) (hg : 0 < g) : 0 < gam a2 iota g := by
  unfold gam; nlinarith [mul_nonneg ha0 hg.le]

lemma phi_le_one (ha0 : 0 ≤ a2) (ha : a2 < 1) (hi : 0 < iota) (hG : iota = (1 - a2) * G)
    (hg : 0 < g) (hgG : g ≤ G) : phi a2 iota g ≤ 1 := by
  unfold phi
  rw [div_le_one (gam_pos ha0 hi hg)]
  unfold gam
  nlinarith [mul_le_mul_of_nonneg_left hgG (by linarith : (0:ℝ) ≤ 1 - a2)]

/-- The two expressions for `v²` agree: `k (1 - α² φ) / (2 ι) = k / (2 γ)`. -/
lemma vf_phi (ha0 : 0 ≤ a2) (hi : 0 < iota) (hg : 0 < g) :
    vf k a2 iota (phi a2 iota g) = Real.sqrt (k / (2 * gam a2 iota g)) := by
  have hγ := (gam_pos ha0 hi hg).ne'
  unfold vf phi
  congr 1
  have e : 1 - a2 * (g / gam a2 iota g) = iota / gam a2 iota g := by
    field_simp
    unfold gam; ring
  rw [e]
  field_simp

lemma two_vf_le_phi (ha0 : 0 ≤ a2) (hi : 0 < iota) (hg : 0 < g)
    (hp : 2 * k * gam a2 iota g ≤ g ^ 2) :
    2 * vf k a2 iota (phi a2 iota g) ≤ phi a2 iota g := by
  have hγ := gam_pos ha0 hi hg
  have hφ : 0 ≤ phi a2 iota g := div_nonneg hg.le hγ.le
  rw [vf_phi ha0 hi hg]
  have hle : k / (2 * gam a2 iota g) ≤ (phi a2 iota g / 2) ^ 2 := by
    unfold phi
    rw [div_pow, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 2 * gam a2 iota g)]
  have := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (by linarith)] at this
  linarith

lemma hasDerivAt_phi (ha0 : 0 ≤ a2) (hi : 0 < iota) (hg : 0 < g) :
    HasDerivAt (phi a2 iota) (iota / gam a2 iota g ^ 2) g := by
  have hm : HasDerivAt (gam a2 iota) a2 g :=
    (((hasDerivAt_id g).const_mul a2).add_const iota).congr_deriv (by ring)
  exact ((hasDerivAt_id g).div hm (gam_pos ha0 hi hg).ne').congr_deriv
    (by simp only [id, gam]; ring)

lemma hasDerivAt_D (hc0 : 0 ≤ c) (hc1 : c < 1) (ha0 : 0 ≤ a2) (ha : a2 < 1)
    (hk : 0 < k) (hi : 0 < iota) (hG : iota = (1 - a2) * G) (hg : 0 < g) (hgG : g ≤ G) :
    HasDerivAt (D N c k a2 iota)
      (dDphi N c k a2 iota (phi a2 iota g) * (iota / gam a2 iota g ^ 2)) g := by
  have hφ0 : 0 ≤ phi a2 iota g := div_nonneg hg.le (gam_pos ha0 hi hg).le
  exact (hasDerivAt_Dphi hc0 hc1 hk hi ha ha0 hφ0
    (phi_le_one ha0 ha hi hG hg hgG)).comp g (hasDerivAt_phi ha0 hi hg)

/-- Theorem 7.15, derivative form:
`∂D_N/∂g ≥ (1 - 1/(2N)) ι / γ² > 0` on the profitable interval. -/
theorem deriv_D_lower_bound (hN : 1 ≤ N) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha0 : 0 ≤ a2)
    (ha : a2 < 1) (hk : 0 < k) (hi : 0 < iota) (hG : iota = (1 - a2) * G)
    (hg : g ∈ Profitable k a2 iota G) :
    (1 - 1 / (2 * N)) * (iota / gam a2 iota g ^ 2) ≤ deriv (D N c k a2 iota) g ∧
      0 < deriv (D N c k a2 iota) g := by
  obtain ⟨hg0, hp, hgG⟩ := hg
  have hr : 0 < iota / gam a2 iota g ^ 2 := div_pos hi (pow_pos (gam_pos ha0 hi hg0) 2)
  have hb := one_sub_le_dDphi (N := N) hN hc0 hc1 ha0 hk hi
    (phi_le_one ha0 ha hi hG hg0 hgG) (two_vf_le_phi ha0 hi hg0 hp)
  have hle := mul_le_mul_of_nonneg_right hb hr.le
  have hpos : 0 < 1 - 1 / (2 * N) := by
    have : 1 / (2 * N) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  rw [(hasDerivAt_D hc0 hc1 ha0 ha hk hi hG hg0 hgG).deriv]
  exact ⟨hle, lt_of_lt_of_le (mul_pos hpos hr) hle⟩

lemma profitable_up (hk : 0 < k) (hi : 0 < iota) {x y : ℝ}
    (hx : 0 < x) (hp : 2 * k * gam a2 iota x ≤ x ^ 2) (hxy : x ≤ y) :
    2 * k * gam a2 iota y ≤ y ^ 2 := by
  unfold gam at *
  have h1 : 2 * k * a2 ≤ x := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos hk hi, mul_lt_mul_of_pos_right hlt hx]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : (0:ℝ) ≤ x + y - 2 * k * a2)]

lemma convex_profitable (hk : 0 < k) (hi : 0 < iota) :
    Convex ℝ (Profitable k a2 iota G) := by
  refine Set.OrdConnected.convex ⟨fun x hx y hy z hz => ?_⟩
  exact ⟨lt_of_lt_of_le hx.1 hz.1, profitable_up hk hi hx.1 hx.2.1 hz.1,
    hz.2.trans hy.2.2⟩

theorem strictMonoOn_D (hN : 1 ≤ N) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha0 : 0 ≤ a2)
    (ha : a2 < 1) (hk : 0 < k) (hi : 0 < iota) (hG : iota = (1 - a2) * G) :
    StrictMonoOn (D N c k a2 iota) (Profitable k a2 iota G) := by
  refine strictMonoOn_of_deriv_pos (convex_profitable hk hi) ?_ ?_
  · intro x hx
    exact (hasDerivAt_D hc0 hc1 ha0 ha hk hi hG hx.1 hx.2.2).continuousAt.continuousWithinAt
  · intro x hx
    exact (deriv_D_lower_bound hN hc0 hc1 ha0 ha hk hi hG (interior_subset hx)).2

/-- Theorem 7.15, existence and uniqueness: if `2 k < G = V₀ - s`, the gap
equation has exactly one root on the profitable interval, and it is interior. -/
theorem existsUnique_root (hN : 1 ≤ N) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha0 : 0 ≤ a2)
    (ha : a2 < 1) (hk : 0 < k) (hi : 0 < iota) (hG : iota = (1 - a2) * G)
    (hbig : 2 * k < G) :
    ∃! g, g ∈ Profitable k a2 iota G ∧ D N c k a2 iota g = 0 := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 < G := by linarith
  set g0 : ℝ := k * a2 + Real.sqrt ((k * a2) ^ 2 + 2 * k * iota) with hg0def
  have hrad : 0 ≤ (k * a2) ^ 2 + 2 * k * iota := by positivity
  have hsq : Real.sqrt ((k * a2) ^ 2 + 2 * k * iota) ^ 2 = (k * a2) ^ 2 + 2 * k * iota :=
    Real.sq_sqrt hrad
  have hg0 : 0 < g0 := by
    have : 0 < Real.sqrt ((k * a2) ^ 2 + 2 * k * iota) :=
      Real.sqrt_pos.mpr (by positivity)
    have := mul_nonneg hk.le ha0
    linarith
  have hg0eq : 2 * k * gam a2 iota g0 = g0 ^ 2 := by
    unfold gam
    rw [hg0def]
    linear_combination -hsq
  have hg0G : g0 ≤ G := by
    have h1 : Real.sqrt ((k * a2) ^ 2 + 2 * k * iota) ≤ G - k * a2 := by
      have h2 : 0 ≤ G - k * a2 := by nlinarith [mul_le_mul_of_nonneg_left ha.le hk.le]
      rw [Real.sqrt_le_left h2, hG]
      nlinarith [mul_pos hG0 (sub_pos.mpr hbig)]
    rw [hg0def]
    linarith
  clear_value g0
  clear hg0def hsq hrad
  have hgamG : gam a2 iota G = G := by unfold gam; rw [hG]; ring
  have hmem0 : g0 ∈ Profitable k a2 iota G := ⟨hg0, hg0eq.le, hg0G⟩
  have hmemG : G ∈ Profitable k a2 iota G := by
    refine ⟨hG0, ?_, le_rfl⟩
    rw [hgamG]; nlinarith
  have hIcc : Set.Icc g0 G ⊆ Profitable k a2 iota G :=
    (convex_profitable hk hi).ordConnected.out hmem0 hmemG
  have hcont : ContinuousOn (D N c k a2 iota) (Set.Icc g0 G) := fun x hx =>
    (hasDerivAt_D hc0 hc1 ha0 ha hk hi hG (hIcc hx).1
      (hIcc hx).2.2).continuousAt.continuousWithinAt
  have hneg : D N c k a2 iota g0 < 0 := by
    have hγ := gam_pos ha0 hi hg0
    have hφ0 : 0 < phi a2 iota g0 := div_pos hg0 hγ
    have hφ1 : phi a2 iota g0 < 1 := by
      unfold phi
      rw [div_lt_one hγ]
      have hlt : g0 < G := lt_of_le_of_ne hg0G (by
        intro heq
        rw [heq, hgamG] at hg0eq
        nlinarith [mul_pos hG0 (sub_pos.mpr hbig)])
      unfold gam
      nlinarith [mul_lt_mul_of_pos_left hlt (sub_pos.mpr ha)]
    have hv : 2 * vf k a2 iota (phi a2 iota g0) = phi a2 iota g0 := by
      rw [vf_phi ha0 hi hg0]
      have e : k / (2 * gam a2 iota g0) = (phi a2 iota g0 / 2) ^ 2 := by
        unfold phi
        field_simp
        linear_combination hg0eq
      rw [e, Real.sqrt_sq (by linarith)]
      ring
    unfold D Dphi
    have h1 : 0 < (1 - phi a2 iota g0) / N := div_pos (by linarith) hN0
    have h2 : 0 ≤ 2 * c / N * h c (phi a2 iota g0) *
        (phi a2 iota g0 - vf k a2 iota (phi a2 iota g0)) :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith) hN0.le)
        (h_nonneg hc0 hc1 hφ0.le hφ1.le)) (by linarith)
    linarith
  have hpos : 0 < D N c k a2 iota G := by
    have hφ : phi a2 iota G = 1 := by
      unfold phi; rw [hgamG]; exact div_self hG0.ne'
    have hv : vf k a2 iota (phi a2 iota G) < 1 / 2 := by
      rw [vf_phi ha0 hi hG0, hgamG, Real.sqrt_lt' (by norm_num)]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    rw [hφ] at hv
    unfold D Dphi
    rw [hφ]
    simp [h]
    linarith
  obtain ⟨g, hg, hroot⟩ := intermediate_value_Icc hg0G hcont
    (⟨hneg.le, hpos.le⟩ : (0:ℝ) ∈ Set.Icc _ _)
  refine ⟨g, ⟨hIcc hg, hroot⟩, fun y hy => ?_⟩
  exact (strictMonoOn_D hN hc0 hc1 ha0 ha hk hi hG).injOn hy.1 (hIcc hg)
    (hy.2.trans hroot.symm)

end

end

end FamaV380.Gap
