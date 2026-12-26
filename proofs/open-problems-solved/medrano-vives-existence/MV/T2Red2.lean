import MV.T2Red
import MV.T2G

/-!
T2.md, Step 1: the equilibria are the points `x` with `Pt`.
-/

namespace MVT2

/-- The points `x` that belong to an equilibrium: `c < 1`, `1 + c - 2x > 0`, and
`γ/(1-γ) = G(x)`, here written without division. -/
def Pt (N e γ x : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < 1+cc N e x-2*x ∧ cc N e x < 1 ∧
    γ*(1+cc N e x-2*x) = (1-γ)*(2*(1-x)*HH N e x)

lemma nOf_nonneg {τθ τu τε ρ μ : ℝ} (hε : 0 < τε) (hρ : 0 < ρ) (hμ : μ ≤ 1) :
    0 ≤ nOf τθ τu τε ρ μ := by
  unfold nOf
  have : 0 ≤ 1-μ := by linarith
  positivity

lemma Round.lam_sq {τ₀ τ₁ lam a A x τu τε ρ : ℝ} (h0 : 0 < τ₀) (hu : 0 < τu)
    (R : Round τ₀ τ₁ lam a A x τu τε ρ) : lam^2 = τu*(x*(1-x))/τ₀ := by
  obtain ⟨h1, h2, h3, h4, hx0, hx1, h5⟩ := R
  have hs : 0 < 1 - x := by linarith
  have hp : 0 < τ₀*x/((1-x)*τu) := by positivity
  have hA2 := Real.sq_sqrt hp.le
  have : lam^2 = τu^2*(√(τ₀*x/((1-x)*τu)))^2/τ₁^2 := by rw [h3, h2]; ring
  rw [this, hA2, h1]; field_simp

/-- `c` of the first round. -/
lemma share_one {τθ τ₁ lam a A x τu τε ρ μ : ℝ} (hθ : 0 < τθ) (hu : 0 < τu)
    (hε : 0 < τε) (hρ : 0 < ρ) (R : Round τθ τ₁ lam a A x τu τε ρ) :
    (1-μ)*lam*a = cc (nOf τθ τu τε ρ μ) (eOf τθ τε) x := by
  rw [round_share hθ hθ hu hε hρ R, div_self hθ.ne']; unfold cc; simp

/-- `c` of the second round. -/
lemma share_two {τθ τ₁ τ₂ lam a A x z τu τε ρ μ : ℝ} (hθ : 0 < τθ) (hu : 0 < τu)
    (hε : 0 < τε) (hρ : 0 < ρ) (hx1 : x < 1) (h1 : τ₁ = τθ/(1-x))
    (R : Round τ₁ τ₂ lam a A z τu τε ρ) :
    (1-μ)*lam*a = nOf τθ τu τε ρ μ*√((1-x)*(z*(1-z)))/(1+eOf τθ τε*(1-x)*z) := by
  have hs : 0 < 1 - x := by linarith
  have h2 : 0 < τ₁ := by rw [h1]; positivity
  have h3 : τθ/τ₁ = 1-x := by rw [h1]; field_simp
  rw [round_share hθ h2 hu hε hρ R, h3]

lemma ff_iff {N e x z c : ℝ} (hp : 0 < 1+e*(1-x)*z)
    (hc : c = N*√((1-x)*(z*(1-z)))/(1+e*(1-x)*z)) : ff N e x z = 0 ↔ c = 2*z-1 := by
  rw [hc, div_eq_iff hp.ne']; unfold ff
  constructor <;> intro h <;> linarith

/-- `H` from the data of the two rounds. -/
lemma H_of {N e τθ τ₁ τ₂ l₁ a₁ A₁ l₂ a₂ A₂ x z τu τε ρ : ℝ} (hθ : 0 < τθ) (hu : 0 < τu)
    (R₁ : Round τθ τ₁ l₁ a₁ A₁ x τu τε ρ) (R₂ : Round τ₁ τ₂ l₂ a₂ A₂ z τu τε ρ)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hz : z = zz N e x) :
    l₁/l₂*(1-z)^2 = HH N e x := by
  have hx0 := R₁.hx0
  have hx1 := R₁.hx1
  have hz0 := R₂.hx0
  have hz1 := R₂.hx1
  have hs : 0 < 1 - x := by linarith
  have hd : 0 < 1 - z := by linarith
  have h1 := R₁.hτ₁
  have t1 : 0 < τ₁ := by rw [h1]; positivity
  have s1 := R₁.lam_sq hθ hu
  have s2 := R₂.lam_sq t1 hu
  unfold HH
  rw [← hz, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  symm
  calc l₁/l₂*(1-z)^2*(l₁/l₂*(1-z)^2) = l₁^2/l₂^2*(1-z)^4 := by ring
    _ = _ := by rw [s1, s2, h1]; field_simp

section
variable {τθ τu τε ρ μ γ : ℝ}

theorem LinearEquilibrium.reduce (E : LinearEquilibrium 2 τθ τu τε ρ μ γ) :
    ∃ x, Pt (nOf τθ τu τε ρ μ) (eOf τθ τε) γ x ∧
      Round τθ (E.τ 1) (E.lam 1) (E.a 1) (E.A 1) x τu τε ρ ∧
      Round (E.τ 1) (E.τ 2) (E.lam 2) (E.a 2) (E.A 2)
        (zz (nOf τθ τu τε ρ μ) (eOf τθ τε) x) τu τε ρ := by
  have hθ := E.hτθ
  have hu := E.hτu
  have hε := E.hτε
  have hρ := E.hρ
  have hμ := E.hμ_pos
  have hγ := E.hγ_pos
  have hγ1 : 0 < 1-γ := by linarith [E.hγ_lt]
  have hN := nOf_nonneg (τθ := τθ) (τu := τu) hε hρ E.hμ_le
  have he : 0 < eOf τθ τε := by unfold eOf; positivity
  have r1 := E.hτ_rec 1 le_rfl (by norm_num)
  have r2 := E.hτ_rec 2 (by norm_num) le_rfl
  have a1 : E.a 1 = (ρ*(τε⁻¹ + (E.τ 0)⁻¹ - (E.τ 1)⁻¹))⁻¹ := E.ha_eq 1 le_rfl (by norm_num)
  have a2 : E.a 2 = (ρ*(τε⁻¹ + (E.τ 1)⁻¹ - (E.τ 2)⁻¹))⁻¹ := E.ha_eq 2 (by norm_num) le_rfl
  rw [E.hτ0] at a1
  have A1 := E.hA_eq 1 le_rfl (by norm_num)
  have A2 := E.hA_eq 2 (by norm_num) le_rfl
  have S1 := E.hSOC 1 le_rfl (by norm_num)
  have S2 := E.hSOC 2 (by norm_num) le_rfl
  have h1 := E.hh_rec 2 le_rfl le_rfl
  have al1 := E.hα_lt 1 le_rfl (by norm_num)
  have al2 := E.hα_T
  norm_num [E.hτ0] at r1 r2 S1 S2 h1 al1
  have hl2 : 0 < E.lam 2 := (pos_iff_pos_of_mul_pos S2).mpr hμ
  have t1 : 0 < E.τ 1 := by rw [r1]; positivity
  have R2 := round_of t1 hu hl2 r2 (E.hlameq 2 (by norm_num) le_rfl) a2
  set z := E.lam 2 * E.A 2 with hz
  have hd : 0 < 1 - z := by linarith [R2.hx1]
  have c2 : (1-μ)*E.lam 2*E.a 2 = 2*z-1 := by rw [hz, A2]; linarith
  have m2 : μ*E.lam 2*E.α 2 = 1-z := by linarith
  have pα : 0 < E.α 2 := by
    have : 0 < μ*E.lam 2*E.α 2 := by rw [m2]; exact hd
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  have ph : 0 < E.h 1 := by rw [h1]; positivity
  have hl1 : 0 < E.lam 1 := by
    by_contra h
    have h' : E.lam 1 ≤ 0 := not_lt.mp h
    have q1 : (1-γ)*μ*E.lam 1*E.h 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h') ph.le
    have q2 : E.lam 1*μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' hμ.le
    have q3 := mul_nonpos_of_nonpos_of_nonneg q2
      (by linarith : 0 ≤ γ - (1-γ)*μ*E.lam 1*E.h 1)
    linarith
  have R1 := round_of hθ hu hl1 r1 (E.hlameq 1 le_rfl (by norm_num)) a1
  set x := E.lam 1 * E.A 1 with hx
  have hs : 0 < 1 - x := by linarith [R1.hx1]
  have c1 := share_one (μ := μ) hθ hu hε hρ R1
  have c2' := share_two (μ := μ) hθ hu hε hρ R1.hx1 R1.hτ₁ R2
  have pz := R2.hx0
  have hzz : z = zz (nOf τθ τu τε ρ μ) (eOf τθ τε) x :=
    zz_unique hN he R1.hx1 R2.hx0 R2.hx1 ((ff_iff (by positivity) c2').mpr c2)
  have hH := H_of hθ hu R1 R2 hl1 hl2 hzz
  have hq : μ*E.lam 1*E.h 1 = HH (nOf τθ τu τε ρ μ) (eOf τθ τε) x := by
    rw [← hH, h1]
    have : E.α 2 = (1-z)/(μ*E.lam 2) := by field_simp; linarith
    rw [this]; field_simp
  have hHp := HH_pos hN he R1.hx0 R1.hx1
  refine ⟨x, ?_, R1, by rw [← hzz]; exact R2⟩
  set H := HH (nOf τθ τu τε ρ μ) (eOf τθ τε) x
  set c := cc (nOf τθ τu τε ρ μ) (eOf τθ τε) x
  have e1 : (1-γ)*μ*E.lam 1*E.h 1 = (1-γ)*H := by rw [← hq]; ring
  have e2 : 2*(1-γ)*μ*E.lam 1*E.h 1 = 2*(1-γ)*H := by rw [← hq]; ring
  rw [e1] at S1 al1
  rw [e2, c1] at al1
  have P : 0 < γ-(1-γ)*H := (pos_iff_pos_of_mul_pos S1).mp (by positivity)
  have m1 : μ*E.lam 1*E.α 1 = x - c := by rw [hx, A1, ← c1]; ring
  have k1 : 2*(x-c)*(γ-(1-γ)*H) = (1-c)*(γ-2*(1-γ)*H) := by
    rw [← m1, al1]; field_simp
  have k2 : γ*(1+c-2*x) = (1-γ)*(2*(1-x)*H) := by linear_combination -k1
  have k3 : 0 < 1+c-2*x := by
    have : 0 < γ*(1+c-2*x) := by rw [k2]; positivity
    exact (pos_iff_pos_of_mul_pos this).mp hγ
  have k4 : (γ-(1-γ)*H)*(1+c-2*x) = (1-γ)*H*(1-c) := by linear_combination k2
  have k5 : 0 < 1-c := by
    have : 0 < (1-γ)*H*(1-c) := by rw [← k4]; positivity
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  exact ⟨R1.hx0, R1.hx1, k3, by linarith, k2⟩

lemma Round.ext' {τ₀ τ₁ lam a A τ₁' lam' a' A' x : ℝ}
    (R : Round τ₀ τ₁ lam a A x τu τε ρ) (R' : Round τ₀ τ₁' lam' a' A' x τu τε ρ) :
    τ₁ = τ₁' ∧ lam = lam' ∧ a = a' ∧ A = A' := by
  have h1 : τ₁ = τ₁' := by rw [R.hτ₁, R'.hτ₁]
  have h2 : A = A' := by rw [R.hA, R'.hA]
  refine ⟨h1, ?_, ?_, h2⟩
  · rw [R.hlam, R'.hlam, h1, h2]
  · rw [R.ha, R'.ha, h1]

/-- If there is at most one point `x`, the equilibrium is unique. -/
theorem same_of_pt
    (hu : ∀ x y, Pt (nOf τθ τu τε ρ μ) (eOf τθ τε) γ x →
      Pt (nOf τθ τu τε ρ μ) (eOf τθ τε) γ y → x = y)
    (E F : LinearEquilibrium 2 τθ τu τε ρ μ γ) : E.Same F := by
  obtain ⟨x, px, R1, R2⟩ := E.reduce
  obtain ⟨y, py, S1, S2⟩ := F.reduce
  obtain rfl := hu x y px py
  obtain ⟨t1, l1, a1, A1⟩ := R1.ext' S1
  rw [← t1] at S2
  obtain ⟨t2, l2, a2, A2⟩ := R2.ext' S2
  have hμ := E.hμ_pos.ne'
  have al : ∀ t, 1 ≤ t → t ≤ 2 → E.a t = F.a t → E.A t = F.A t → E.α t = F.α t := by
    intro t h1 h2 ha hA
    have e1 := E.hA_eq t h1 h2
    have e2 := F.hA_eq t h1 h2
    rw [ha, hA, e2] at e1
    exact (mul_left_cancel₀ hμ (by linarith)).symm
  have α1 := al 1 le_rfl (by norm_num) a1 A1
  have α2 := al 2 (by norm_num) le_rfl a2 A2
  have h2 : E.h 2 = F.h 2 := by rw [E.hh_T, F.hh_T]
  have h1 : E.h 1 = F.h 1 := by
    have e1 := E.hh_rec 2 le_rfl le_rfl
    have e2 := F.hh_rec 2 le_rfl le_rfl
    norm_num at e1 e2
    rw [e1, e2, l2, A2, α2]
  constructor
  · intro t ht
    interval_cases t
    · rw [E.hτ0, F.hτ0]
    · exact t1
    · exact t2
  · intro t h1' ht
    interval_cases t
    · exact ⟨l1, a1, α1, A1, h1⟩
    · exact ⟨l2, a2, α2, A2, h2⟩

/-- From a point `x` to an equilibrium. -/
theorem equilibrium_of_pt (hθ : 0 < τθ) (hu : 0 < τu) (hε : 0 < τε) (hρ : 0 < ρ)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hγ1 : γ < 1) {x : ℝ}
    (hx : Pt (nOf τθ τu τε ρ μ) (eOf τθ τε) γ x) :
    Nonempty (LinearEquilibrium 2 τθ τu τε ρ μ γ) := by
  obtain ⟨hx0, hx1, hdom, hc1, hG⟩ := hx
  have hN := nOf_nonneg (τθ := τθ) (τu := τu) hε hρ hμ1
  have he : 0 < eOf τθ τε := by unfold eOf; positivity
  have hs : 0 < 1 - x := by linarith
  have hg : 0 < 1-γ := by linarith
  obtain ⟨hz0, hz1, hzf⟩ := zz_spec hN he hx1
  have hz0' : 0 < zz (nOf τθ τu τε ρ μ) (eOf τθ τε) x := by linarith
  obtain ⟨τ₁, l₁, a₁, A₁, R1, hl₁, t1, r1⟩ := round_mk (τε := τε) (ρ := ρ) hθ hu hx0 hx1
  obtain ⟨τ₂, l₂, a₂, A₂, R2, hl₂, t2, r2⟩ := round_mk (τε := τε) (ρ := ρ) t1 hu hz0' hz1
  have hH := H_of hθ hu R1 R2 hl₁ hl₂ rfl
  have c1 := share_one (μ := μ) hθ hu hε hρ R1
  have c2 := (ff_iff (by positivity) (share_two (μ := μ) hθ hu hε hρ hx1 R1.hτ₁ R2)).mp hzf
  have hHp := HH_pos hN he hx0 hx1
  set z := zz (nOf τθ τu τε ρ μ) (eOf τθ τε) x
  set H := HH (nOf τθ τu τε ρ μ) (eOf τθ τε) x
  set c := cc (nOf τθ τu τε ρ μ) (eOf τθ τε) x
  have hd : 0 < 1 - z := by linarith
  have m2 : 2*μ*((A₂-(1-μ)*a₂)/μ)*l₂ = 1-(1-μ)*l₂*a₂ := by
    have := R2.hlamA
    have e : 2*μ*((A₂-(1-μ)*a₂)/μ)*l₂ = 2*(l₂*A₂) - 2*((1-μ)*l₂*a₂) := by field_simp
    rw [e, this, c2]; ring
  have hα2 : (A₂-(1-μ)*a₂)/μ = (1-z)/(μ*l₂) := by
    rw [c2] at m2; field_simp at m2 ⊢; linarith
  have hq : μ*l₁*((1-l₂*A₂)*((A₂-(1-μ)*a₂)/μ)) = H := by
    rw [hα2, R2.hlamA, ← hH]; field_simp
  have k4 : (γ-(1-γ)*H)*(1+c-2*x) = (1-γ)*H*(1-c) := by linear_combination hG
  have P : 0 < γ-(1-γ)*H := by
    have h1c : 0 < 1-c := by linarith
    have : 0 < (γ-(1-γ)*H)*(1+c-2*x) := by rw [k4]; positivity
    exact (pos_iff_pos_of_mul_pos this).mpr hdom
  have k1 : 2*(x-c)*(γ-(1-γ)*H) = (1-c)*(γ-2*(1-γ)*H) := by linear_combination -hG
  have hα1 : (A₁-(1-μ)*a₁)/μ = (1-(1-μ)*l₁*a₁)/(2*μ*l₁)*
      ((γ-2*(1-γ)*H)/(γ-(1-γ)*H)) := by
    have e : μ*l₁*((A₁-(1-μ)*a₁)/μ) = x - c := by
      rw [← c1, ← R1.hlamA]; field_simp
    have e' : (A₁-(1-μ)*a₁)/μ = (x-c)/(μ*l₁) := by rw [← e]; field_simp
    rw [e', c1, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination μ*l₁*k1
  refine ⟨{
    hT := by norm_num
    hτθ := hθ, hτu := hu, hτε := hε, hρ := hρ, hμ_pos := hμ, hμ_le := hμ1
    hγ_pos := hγ, hγ_lt := hγ1
    τ := fun t => if t = 0 then τθ else if t = 1 then τ₁ else τ₂
    lam := fun t => if t = 1 then l₁ else l₂
    a := fun t => if t = 1 then a₁ else a₂
    α := fun t => if t = 1 then (A₁-(1-μ)*a₁)/μ else (A₂-(1-μ)*a₂)/μ
    A := fun t => if t = 1 then A₁ else A₂
    h := fun t => if t = 1 then (1-l₂*A₂)*((A₂-(1-μ)*a₂)/μ) else 0
    hτ0 := by simp
    hA_eq := ?_, hτ_rec := ?_, hlameq := ?_, ha_eq := ?_, hα_T := ?_, hα_lt := ?_
    hh_T := by simp
    hh_rec := ?_, hSOC := ?_ }⟩
  · intro t h1 h2
    interval_cases t <;> simp <;> field_simp <;> ring
  · intro t h1 h2
    interval_cases t
    · simpa using r1
    · simpa using r2
  · intro t h1 h2
    interval_cases t
    · simpa using R1.hlam
    · simpa using R2.hlam
  · intro t h1 h2
    interval_cases t
    · simpa using R1.ha
    · simpa using R2.ha
  · simpa using m2
  · intro t h1 h2
    interval_cases t
    norm_num
    have e1 : (1-γ)*μ*l₁*((1-l₂*A₂)*((A₂-(1-μ)*a₂)/μ)) = (1-γ)*H := by rw [← hq]; ring
    have e2 : 2*(1-γ)*μ*l₁*((1-l₂*A₂)*((A₂-(1-μ)*a₂)/μ)) = 2*(1-γ)*H := by rw [← hq]; ring
    rw [e1, e2]; exact hα1
  · intro t h1 h2
    interval_cases t
    norm_num
  · intro t h1 h2
    interval_cases t
    · norm_num
      have e1 : (1-γ)*μ*l₁*((1-l₂*A₂)*((A₂-(1-μ)*a₂)/μ)) = (1-γ)*H := by rw [← hq]; ring
      rw [e1]; positivity
    · norm_num; positivity

end

end MVT2
