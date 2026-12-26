import XW.Statement

/-!
Rules for the partial derivatives and for the generator, and the maximum principle.
-/

open Filter Topology

namespace XW

lemma pos_open : IsOpen pos := isOpen_lt continuous_const continuous_snd
lemma pos_nhds {p : ℝ × ℝ} (hp : p ∈ pos) : pos ∈ 𝓝 p := pos_open.mem_nhds hp

variable {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- `f` is twice continuously differentiable near `p`. -/
abbrev C2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop := ContDiffAt ℝ 2 f p

lemma C2.diff (h : C2 f p) : DifferentiableAt ℝ f p := h.differentiableAt (by norm_num)
lemma C2.ev (h : C2 f p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
  filter_upwards [h.eventually (by simp)] with q hq using hq.differentiableAt (by norm_num)
lemma C2.fderiv1 (h : C2 f p) : ContDiffAt ℝ 1 (fderiv ℝ f) p := h.fderiv_right (by norm_num)
lemma C2.dy (h : C2 f p) : DifferentiableAt ℝ (Dy f) p :=
  (h.fderiv1.clm_apply contDiffAt_const).differentiableAt (by norm_num)
lemma C2.dw (h : C2 f p) : DifferentiableAt ℝ (DW f) p :=
  (h.fderiv1.clm_apply contDiffAt_const).differentiableAt (by norm_num)

lemma Dy_congr (h : f =ᶠ[𝓝 p] g) : Dy f p = Dy g p := by unfold Dy; rw [h.fderiv_eq]
lemma DW_congr (h : f =ᶠ[𝓝 p] g) : DW f p = DW g p := by unfold DW; rw [h.fderiv_eq]

lemma Dy_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Dy (fun q => f q + g q) p = Dy f p + Dy g p := by
  unfold Dy; rw [fderiv_fun_add hf hg]; rfl
lemma DW_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DW (fun q => f q + g q) p = DW f p + DW g p := by
  unfold DW; rw [fderiv_fun_add hf hg]; rfl
lemma Dy_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Dy (fun q => f q * g q) p = f p*Dy g p + g p*Dy f p := by
  unfold Dy; rw [fderiv_fun_mul hf hg]; rfl
lemma DW_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DW (fun q => f q * g q) p = f p*DW g p + g p*DW f p := by
  unfold DW; rw [fderiv_fun_mul hf hg]; rfl

/-- Functions of `y` alone and of `W` alone. -/
lemma Dy_fst {h : ℝ → ℝ} {h' : ℝ} (H : HasDerivAt h h' p.1) : Dy (fun q => h q.1) p = h' := by
  have := (H.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).fderiv
  unfold Dy; erw [this]; simp
lemma DW_fst {h : ℝ → ℝ} {h' : ℝ} (H : HasDerivAt h h' p.1) : DW (fun q => h q.1) p = 0 := by
  have := (H.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).fderiv
  unfold DW; erw [this]; simp
lemma Dy_snd {h : ℝ → ℝ} {h' : ℝ} (H : HasDerivAt h h' p.2) : Dy (fun q => h q.2) p = 0 := by
  have := (H.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).fderiv
  unfold Dy; erw [this]; simp
lemma DW_snd {h : ℝ → ℝ} {h' : ℝ} (H : HasDerivAt h h' p.2) : DW (fun q => h q.2) p = h' := by
  have := (H.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).fderiv
  unfold DW; erw [this]; simp
lemma Dy_const (c : ℝ) : Dy (fun _ => c) p = 0 := by unfold Dy; simp
lemma DW_const (c : ℝ) : DW (fun _ => c) p = 0 := by unfold DW; simp

section gen
variable (P : Par) (X : ℝ × ℝ → ℝ)

/-- Loadings of `f(y, W)` on `dz_D` and `dz_y`. -/
noncomputable def vD (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := DW f p*(X p*sD P X p)
noncomputable def vy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P.σy*Dy f p + DW f p*(X p*sy P X p)

lemma gen_add (hf : C2 f p) (hg : C2 g p) :
    gen P X (fun q => f q + g q) p = gen P X f p + gen P X g p := by
  have e1 : Dy (fun q => f q + g q) =ᶠ[𝓝 p] fun q => Dy f q + Dy g q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using Dy_add h1 h2
  have e2 : DW (fun q => f q + g q) =ᶠ[𝓝 p] fun q => DW f q + DW g q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using DW_add h1 h2
  unfold gen
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2,
    Dy_add hf.dy hg.dy, DW_add hf.dy hg.dy, DW_add hf.dw hg.dw]
  ring

/-- The product rule of Ito. -/
lemma gen_mul (hf : C2 f p) (hg : C2 g p) :
    gen P X (fun q => f q * g q) p = f p*gen P X g p + g p*gen P X f p
      + (vD P X f p*vD P X g p + vy P X f p*vy P X g p) := by
  have e1 : Dy (fun q => f q * g q) =ᶠ[𝓝 p] fun q => f q*Dy g q + g q*Dy f q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using Dy_mul h1 h2
  have e2 : DW (fun q => f q * g q) =ᶠ[𝓝 p] fun q => f q*DW g q + g q*DW f q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using DW_mul h1 h2
  unfold gen
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2,
    Dy_add (hf.diff.fun_mul hg.dy) (hg.diff.fun_mul hf.dy),
    DW_add (hf.diff.fun_mul hg.dy) (hg.diff.fun_mul hf.dy),
    DW_add (hf.diff.fun_mul hg.dw) (hg.diff.fun_mul hf.dw),
    Dy_mul hf.diff hg.dy, Dy_mul hg.diff hf.dy, DW_mul hf.diff hg.dy, DW_mul hg.diff hf.dy,
    DW_mul hf.diff hg.dw, DW_mul hg.diff hf.dw]
  unfold vD vy
  ring

lemma gen_const (c : ℝ) : gen P X (fun _ => c) p = 0 := by
  have e1 : Dy (fun _ : ℝ × ℝ => c) = fun _ => 0 := funext fun q => Dy_const c
  have e2 : DW (fun _ : ℝ × ℝ => c) = fun _ => 0 := funext fun q => DW_const c
  unfold gen; rw [e1, e2, Dy_const, DW_const]; ring

lemma gen_cmul (c : ℝ) (hf : C2 f p) : gen P X (fun q => c * f q) p = c*gen P X f p := by
  rw [gen_mul P X contDiffAt_const hf, gen_const]
  unfold vD vy; rw [Dy_const, DW_const]; ring

/-- The generator on a function of `y` alone. -/
lemma gen_fst {h h' h'' : ℝ → ℝ} (H : ∀ y, HasDerivAt h (h' y) y)
    (H' : ∀ y, HasDerivAt h' (h'' y) y) :
    gen P X (fun q => h q.1) p = -(P.lam*p.1)*h' p.1 + P.σy^2/2*h'' p.1 := by
  have e1 : Dy (fun q : ℝ × ℝ => h q.1) = fun q => h' q.1 := funext fun q => Dy_fst (H q.1)
  have e2 : DW (fun q : ℝ × ℝ => h q.1) = fun _ => 0 := funext fun q => DW_fst (H q.1)
  unfold gen; rw [e1, e2, DW_const, Dy_fst (H' p.1), DW_fst (H' p.1)]; ring

/-- The generator on a function of `W` alone. -/
lemma gen_snd {h h' : ℝ → ℝ} {h'' : ℝ} (H : ∀ᶠ w in 𝓝 p.2, HasDerivAt h (h' w) w)
    (H' : HasDerivAt h' h'' p.2) :
    gen P X (fun q => h q.2) p = p.2*(P.r - P.ρ + sharpe2 P X p)*h' p.2
      + ((X p*sD P X p)^2 + (X p*sy P X p)^2)/2*h'' := by
  have H2 := continuous_snd.continuousAt.eventually H
  have e1 : Dy (fun q : ℝ × ℝ => h q.2) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [H2] with q hq using Dy_snd hq
  have e2 : DW (fun q : ℝ × ℝ => h q.2) =ᶠ[𝓝 p] fun q => h' q.2 := by
    filter_upwards [H2] with q hq using DW_snd hq
  unfold gen
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2, Dy_const, DW_const,
    DW_snd H']
  ring

/-- At a local maximum of `f` the first derivatives vanish and the second-order part is not
positive. -/
lemma second_order_max (hf : C2 f p) (hm : IsLocalMax f p) :
    Dy f p = 0 ∧ DW f p = 0 ∧
      ∀ a b : ℝ, a^2*Dy (Dy f) p + 2*(a*b)*DW (Dy f) p + b^2*DW (DW f) p ≤ 0 := by
  have h0 := hm.fderiv_eq_zero
  refine ⟨by unfold Dy; rw [h0]; rfl, by unfold DW; rw [h0]; rfl, fun a b => ?_⟩
  set D2 := fderiv ℝ (fderiv ℝ f) p with hD2
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p := hf.fderiv1.differentiableAt (by norm_num)
  have ap : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ f q v) p w = D2 w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp [hD2]
  have syD : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have e11 : Dy (Dy f) p = D2 (1, 0) (1, 0) := ap _ _
  have e12 : DW (Dy f) p = D2 (0, 1) (1, 0) := ap _ _
  have e22 : DW (DW f) p = D2 (0, 1) (0, 1) := ap _ _
  have hv : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  have key : a^2*Dy (Dy f) p + 2*(a*b)*DW (Dy f) p + b^2*DW (DW f) p = D2 (a, b) (a, b) := by
    rw [e11, e12, e22, hv]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    rw [syD]; ring
  rw [key]
  set v : ℝ × ℝ := (a, b)
  let c : ℝ → ℝ × ℝ := fun t => p + t • v
  have hc : ∀ t, HasDerivAt c v t := fun t => by
    have h1 := ((hasDerivAt_id t).smul_const v).const_add p
    rw [one_smul] at h1; exact h1
  have hc0 : c 0 = p := by simp [c]
  have ct : Tendsto c (𝓝 0) (𝓝 p) := by
    have := (hc 0).continuousAt.tendsto; rwa [hc0] at this
  have d1 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun t => f (c t)) (fderiv ℝ f (c t) v) t := by
    filter_upwards [ct.eventually hf.ev] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hc t)
  have d2 : HasDerivAt (fun t => fderiv ℝ f (c t) v) (D2 v v) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ f) D2 (c 0) := by rw [hc0]; exact hd.hasFDerivAt
    simpa using (h1.comp_hasDerivAt (0:ℝ) (hc 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  by_contra hh
  have hpos : 0 < D2 v v := not_le.mp hh
  have e : deriv (fun t => f (c t)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (c t) v := by
    filter_upwards [d1] with t ht using ht.deriv
  have dd : deriv (deriv (fun t => f (c t))) 0 = D2 v v := by rw [e.deriv_eq, d2.deriv]
  have d0 : deriv (fun t => f (c t)) 0 = 0 := by rw [e.eq_of_nhds, hc0, h0]; rfl
  have hmin := isLocalMin_of_deriv_deriv_pos (by rw [dd]; exact hpos) d0
    d1.self_of_nhds.continuousAt
  have hmax : ∀ᶠ t in 𝓝 (0:ℝ), f (c t) ≤ f (c 0) := by
    rw [hc0]; exact ct.eventually hm
  have hconst : (fun t => f (c t)) =ᶠ[𝓝 0] fun _ => f (c 0) := by
    filter_upwards [hmin, hmax] with t h1 h2 using le_antisymm h2 h1
  have : deriv (deriv (fun t => f (c t))) 0 = 0 := by
    have h1 : deriv (fun t => f (c t)) =ᶠ[𝓝 0] fun _ => 0 := by
      have := hconst.deriv
      simpa using this
    rw [h1.deriv_eq]; simp
  linarith

lemma gen_le_zero_of_max (hf : C2 f p) (hm : IsLocalMax f p) : gen P X f p ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := second_order_max hf hm
  have a := h3 P.σy (X p*sy P X p)
  have b := h3 0 (X p*sD P X p)
  unfold gen; rw [h1, h2]; nlinarith

end gen

end XW
