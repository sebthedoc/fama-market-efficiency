import MV.T2

/-!
Three rounds: from a point `y` of the two-round problem that starts at the precision
`τ₁ = τθ/(1-x)`, and a first round `x` that fits it, to an equilibrium with three rounds.
-/

namespace MVT2

variable {τθ τu τε ρ μ γ : ℝ}

/-- One more round in front of a two-round equilibrium. `q` is `μ lam h` of the new round. -/
theorem lift_round (hθ : 0 < τθ) (hγ : 0 < γ) (hγ1 : γ < 1) {x q : ℝ}
    {τ₁ l₁ a₁ A₁ : ℝ} (R1 : Round τθ τ₁ l₁ a₁ A₁ x τu τε ρ) (hl₁ : 0 < l₁)
    (r1 : τ₁ = τθ + τu*A₁^2)
    (E : LinearEquilibrium 2 τ₁ τu τε ρ μ γ)
    (hq : q = μ*l₁*((1-E.lam 1*E.A 1)*(γ*E.α 1+(1-γ)*E.h 1*(1-E.lam 1*E.A 1))))
    (hq0 : 0 < q)
    (hc1 : cc (nOf τθ τu τε ρ μ) (eOf τθ τε) x < 1)
    (hdom : 0 < 1+cc (nOf τθ τu τε ρ μ) (eOf τθ τε) x-2*x)
    (hG : γ^2*(1+cc (nOf τθ τu τε ρ μ) (eOf τθ τε) x-2*x) = (1-γ^2)*(2*(1-x)*q)) :
    ∃ F : LinearEquilibrium 3 τθ τu τε ρ μ γ, F.lam 1*F.A 1 = x := by
  have hu := E.hτu
  have hε := E.hτε
  have hρ := E.hρ
  have hμ := E.hμ_pos
  have c1 := share_one (μ := μ) hθ hu hε hρ R1
  set c := cc (nOf τθ τu τε ρ μ) (eOf τθ τε) x
  have hg : 0 < 1-γ^2 := by nlinarith
  have k4 : (γ^2-(1-γ^2)*q)*(1+c-2*x) = (1-γ^2)*q*(1-c) := by linear_combination hG
  have P : 0 < γ^2-(1-γ^2)*q := by
    have h1c : 0 < 1-c := by linarith
    have : 0 < (γ^2-(1-γ^2)*q)*(1+c-2*x) := by rw [k4]; positivity
    exact (pos_iff_pos_of_mul_pos this).mpr hdom
  have k1 : 2*(x-c)*(γ^2-(1-γ^2)*q) = (1-c)*(γ^2-2*(1-γ^2)*q) := by linear_combination -hG
  have hα1 : (A₁-(1-μ)*a₁)/μ = (1-(1-μ)*l₁*a₁)/(2*μ*l₁)*
      ((γ^2-2*(1-γ^2)*q)/(γ^2-(1-γ^2)*q)) := by
    have e : μ*l₁*((A₁-(1-μ)*a₁)/μ) = x - c := by
      rw [← c1, ← R1.hlamA]; field_simp
    have e' : (A₁-(1-μ)*a₁)/μ = (x-c)/(μ*l₁) := by rw [← e]; field_simp
    rw [e', c1, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination μ*l₁*k1
  set h₁ := (1-E.lam 1*E.A 1)*(γ*E.α 1+(1-γ)*E.h 1*(1-E.lam 1*E.A 1)) with hh₁
  have e1 : (1-γ^2)*μ*l₁*h₁ = (1-γ^2)*q := by rw [hq]; ring
  have e2 : 2*(1-γ^2)*μ*l₁*h₁ = 2*(1-γ^2)*q := by rw [hq]; ring
  refine ⟨{
    hT := by norm_num
    hτθ := hθ, hτu := hu, hτε := hε, hρ := hρ, hμ_pos := hμ, hμ_le := E.hμ_le
    hγ_pos := hγ, hγ_lt := hγ1
    τ := fun t => if t = 0 then τθ else E.τ (t-1)
    lam := fun t => if t = 1 then l₁ else E.lam (t-1)
    a := fun t => if t = 1 then a₁ else E.a (t-1)
    α := fun t => if t = 1 then (A₁-(1-μ)*a₁)/μ else E.α (t-1)
    A := fun t => if t = 1 then A₁ else E.A (t-1)
    h := fun t => if t = 1 then h₁ else E.h (t-1)
    hτ0 := by simp
    hA_eq := ?_, hτ_rec := ?_, hlameq := ?_, ha_eq := ?_, hα_T := ?_, hα_lt := ?_
    hh_T := ?_
    hh_rec := ?_, hSOC := ?_ }, ?_⟩
  · intro t h1 h2
    interval_cases t
    · simp; field_simp; ring
    · simpa using E.hA_eq 1 le_rfl (by norm_num)
    · simpa using E.hA_eq 2 (by norm_num) le_rfl
  · intro t h1 h2
    interval_cases t
    · simpa [E.hτ0] using r1
    · simpa using E.hτ_rec 1 le_rfl (by norm_num)
    · simpa using E.hτ_rec 2 (by norm_num) le_rfl
  · intro t h1 h2
    interval_cases t
    · simpa [E.hτ0] using R1.hlam
    · simpa using E.hlameq 1 le_rfl (by norm_num)
    · simpa using E.hlameq 2 (by norm_num) le_rfl
  · intro t h1 h2
    interval_cases t
    · simpa [E.hτ0] using R1.ha
    · simpa using E.ha_eq 1 le_rfl (by norm_num)
    · simpa using E.ha_eq 2 (by norm_num) le_rfl
  · simpa using E.hα_T
  · intro t h1 h2
    interval_cases t
    · norm_num
      rw [e1, e2]; exact hα1
    · simpa using E.hα_lt 1 le_rfl (by norm_num)
  · simpa using E.hh_T
  · intro t h1 h2
    interval_cases t
    · norm_num [hh₁]
    · simpa using E.hh_rec 2 le_rfl le_rfl
  · intro t h1 h2
    interval_cases t
    · norm_num
      rw [e1]; positivity
    · simpa using E.hSOC 1 le_rfl (by norm_num)
    · simpa using E.hSOC 2 (by norm_num) le_rfl
  · simpa using R1.hlamA

/-- The condition on the first round, with `y` the point of the last two rounds. -/
theorem lift_pt (hθ : 0 < τθ) (hu : 0 < τu) (hε : 0 < τε) (hρ : 0 < ρ)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hγ : 0 < γ) (hγ1 : γ < 1) {N e x y : ℝ}
    (hN : nOf τθ τu τε ρ μ = N) (he : eOf τθ τε = e)
    (hx0 : 0 < x) (hx1 : x < 1) (hc1 : cc N e x < 1) (hdom : 0 < 1+cc N e x-2*x)
    (hy : Pt (N*√(1-x)) (e*(1-x)) γ y)
    (hG : γ*(√y*(1+cc N e x-2*x)) =
      (1-γ^2)*(√x*(1-x)*((1-cc (N*√(1-x)) (e*(1-x)) y)*√(1-y)))) :
    ∃ F : LinearEquilibrium 3 τθ τu τε ρ μ γ, F.lam 1*F.A 1 = x := by
  have hs : 0 < 1-x := by linarith
  have hg : 0 < 1-γ := by linarith
  obtain ⟨τ₁, l₁, a₁, A₁, R1, hl₁, t1, r1⟩ := round_mk (τε := τε) (ρ := ρ) hθ hu hx0 hx1
  have he0 : 0 < e := by rw [← he]; unfold eOf; positivity
  have hN0 : 0 ≤ N := by rw [← hN]; exact nOf_nonneg hε hρ hμ1
  have he2 : eOf τ₁ τε = e*(1-x) := by
    rw [← he, R1.hτ₁]; unfold eOf; field_simp
  have hN2 : nOf τ₁ τu τε ρ μ = N*√(1-x) := by
    rw [← hN, R1.hτ₁]; unfold nOf
    rw [show τu/(τθ/(1-x)) = τu/τθ*(1-x) by field_simp, Real.sqrt_mul (by positivity)]; ring
  rw [← he2, ← hN2] at hy hG
  obtain ⟨E⟩ := equilibrium_of_pt t1 hu hε hρ hμ hμ1 hγ hγ1 hy
  obtain ⟨y', py, S1, -⟩ := E.reduce
  have hN2' : 0 ≤ nOf τ₁ τu τε ρ μ := nOf_nonneg hε hρ hμ1
  have he2' : 0 < eOf τ₁ τε := by unfold eOf; positivity
  obtain rfl := pt_unique hN2' he2' hγ1 _ _ hy py
  have c2 := share_one (μ := μ) t1 hu hε hρ S1
  obtain ⟨y0, y1, -, yc, -⟩ := hy
  set c' := cc (nOf τ₁ τu τε ρ μ) (eOf τ₁ τε) y
  have hsy : 0 < 1-y := by linarith
  have A2 := E.hA_eq 1 le_rfl (by norm_num)
  have al := E.hα_lt 1 le_rfl (by norm_num)
  have S2 := E.hSOC 1 le_rfl (by norm_num)
  norm_num at al S2
  have yA := S1.hlamA
  have hl2 : 0 < E.lam 1 := by
    have h1 : 0 < E.A 1 := by
      rw [S1.hA]; exact Real.sqrt_pos.mpr (by positivity)
    have : 0 < E.lam 1*E.A 1 := by rw [yA]; exact y0
    exact (pos_iff_pos_of_mul_pos this).mpr h1
  have m1 : μ*E.lam 1*E.α 1 = y - c' := by rw [← yA, A2, ← c2]; ring
  have P : 0 < γ-(1-γ)*μ*E.lam 1*E.h 1 := (pos_iff_pos_of_mul_pos S2).mp (by positivity)
  rw [c2] at al
  have k1 : 2*(y-c')*(γ-(1-γ)*μ*E.lam 1*E.h 1) = (1-c')*(γ-2*(1-γ)*μ*E.lam 1*E.h 1) := by
    rw [← m1, al]
    generalize γ-2*(1-γ)*μ*E.lam 1*E.h 1 = n
    generalize γ-(1-γ)*μ*E.lam 1*E.h 1 = d at P
    field_simp
  -- `μ lam₂ h₁`
  have k2 : μ*E.lam 1*((1-E.lam 1*E.A 1)*(γ*E.α 1+(1-γ)*E.h 1*(1-E.lam 1*E.A 1)))
      = γ*(1-y)*(1-c')/2 := by
    rw [yA]
    linear_combination (1-y)*γ*m1 + (1-y)/2*k1
  set h := (1-E.lam 1*E.A 1)*(γ*E.α 1+(1-γ)*E.h 1*(1-E.lam 1*E.A 1)) with hh
  have sx := Real.sq_sqrt hx0.le
  have sy := Real.sq_sqrt y0.le
  have ssy := Real.sq_sqrt hsy.le
  have py0 := Real.sqrt_pos.mpr y0
  have px0 := Real.sqrt_pos.mpr hx0
  have psy := Real.sqrt_pos.mpr hsy
  have lr : l₁*(√y*√(1-y)) = E.lam 1*√x := by
    have q1 := R1.lam_sq hθ hu
    have q2 := S1.lam_sq t1 hu
    have : (l₁*(√y*√(1-y)))^2 = (E.lam 1*√x)^2 := by
      rw [mul_pow, mul_pow, mul_pow, sx, sy, ssy, q1, q2, R1.hτ₁]; field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).mp this
  have hc' : 0 < 1-c' := by linarith
  have hq : μ*l₁*h*√y = γ*√x*√(1-y)*(1-c')/2 := by
    have : μ*l₁*h*√y*(E.lam 1*√(1-y)) = γ*√x*√(1-y)*(1-c')/2*(E.lam 1*√(1-y)) := by
      calc _ = (l₁*(√y*√(1-y)))*(μ*E.lam 1*h) := by ring
        _ = _ := by rw [lr, k2]; linear_combination -(E.lam 1*√x*γ*(1-c')/2)*ssy
    exact mul_right_cancel₀ (by positivity) this
  have hq0 : 0 < μ*l₁*h := by
    have : 0 < μ*l₁*h*√y := by rw [hq]; positivity
    exact (pos_iff_pos_of_mul_pos this).mpr py0
  refine lift_round hθ hγ hγ1 R1 hl₁ r1 E rfl hq0 (by rw [hN, he]; exact hc1)
    (by rw [hN, he]; exact hdom) ?_
  rw [hN, he]
  have : (γ^2*(1+cc N e x-2*x))*√y = ((1-γ^2)*(2*(1-x)*(μ*l₁*h)))*√y := by
    linear_combination γ*hG - 2*(1-γ^2)*(1-x)*hq
  exact mul_right_cancel₀ py0.ne' this

end MVT2
